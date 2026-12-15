import OMAStatements.S_mo_439695
import Mathlib

/-!
# Reduction of the three real pair orders problem to almost simple groups

The solvable case holds even for ordinary pair orders and without the oddness
assumptions. Quotients by normal subgroups of order prime to pqr preserve the
pair orders, and a triple order lifts. An abelian normal subgroup divisible by
p has a characteristic Sylow subgroup of order p. Its centralizer contains the
two pair witnesses involving p. Its index is prime to qr, so the third pair
witness centralizes it as well.

In a remaining counterexample, every nontrivial normal subgroup meets at
least one selected prime. Two disjoint normal subgroups must meet distinct
primes. Conjugating the witnesses for the pairs involving the third prime
aligns their Sylow subgroups for that prime, yielding a commuting triple.

A minimal normal subgroup S is characteristically simple. A prime occurring
just once in its order makes it simple: the elements of that prime order
generate S, while the largest normal subgroup of order prime to it is trivial.
The centralizer of S intersects S in an abelian normal subgroup, so the
disjoint-subgroup argument makes the centralizer trivial. The remaining cases
are S itself and proper almost simple extensions of S.
-/

namespace OMA.R_mo_439695_R1

open OMA.S_mo_439695

variable {G : Type} [Group G] [Fintype G]

private lemma factor_once {p m k : ℕ} (h : ¬ p^2 ∣ m*k) (hm : p ∣ m) : ¬ p ∣ k := by
  intro hk
  exact h (pow_two p ▸ Nat.mul_dvd_mul hm hk)

private lemma no_quot_prime (N : Subgroup G) [N.Normal] {p : ℕ}
    (hp : DividesOnce G p) (hN : p ∣ Nat.card N) : ¬ p ∣ Nat.card (G ⧸ N) := by
  apply factor_once (m:=Nat.card N) _ hN
  rw [Nat.mul_comm,← N.card_eq_card_quotient_mul_card_subgroup,Nat.card_eq_fintype_card]
  exact hp.2

omit [Fintype G] in
private lemma mem_of_coprime_quotient (N : Subgroup G) [N.Normal] (x : G)
    (hc : (orderOf x).Coprime (Nat.card (G ⧸ N))) : x ∈ N := by
  apply (QuotientGroup.eq_one_iff x).mp
  apply orderOf_eq_one_iff.mp
  exact (hc.coprime_dvd_left (orderOf_map_dvd (QuotientGroup.mk' N) x)).eq_one_of_dvd
    (orderOf_dvd_natCard _)

omit [Fintype G] in
private lemma order_in (N : Subgroup G) {x : G} (hx : x ∈ N) : orderOf x ∣ Nat.card N := by
  let y : N := ⟨x,hx⟩
  exact (orderOf_injective N.subtype Subtype.val_injective y) ▸ orderOf_dvd_natCard y

private lemma pair_centralizes (P : Subgroup G) [P.Normal] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (ho : DividesOnce G p) (hc : Nat.card P = p)
    {x : G} (hx : orderOf x = p*q) : x ∈ Subgroup.centralizer (P : Set G) := by
  have he : orderOf (x^q) = p := by
    rw [orderOf_pow_of_dvd hq.ne_zero (hx ▸ dvd_mul_left _ _),hx,Nat.mul_div_cancel _ hq.pos]
  have hm : x^q ∈ P := mem_of_coprime_quotient P _ (he ▸ hp.coprime_iff_not_dvd.mpr
    (no_quot_prime P ho (hc ▸ dvd_refl p)))
  have heq : Subgroup.zpowers (x^q) = P := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
    (by rw [Nat.card_zpowers,he,hc])
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  rw [← heq] at hz
  obtain ⟨k,rfl⟩ := hz
  exact (((Commute.refl x).pow_left q).zpow_left k).eq

/-- A normal subgroup of order p forces the triple order. No reality assumption is needed. -/
theorem normal_prime_case (P : Subgroup G) [P.Normal] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (hc : Nat.card P = p) (a b c : G) (ha : orderOf a = p*q)
    (hb : orderOf b = q*r) (hc' : orderOf c = p*r) :
    ∃ g : G, orderOf g = p*q*r := by
  let C := Subgroup.centralizer (P : Set G)
  have haC : a ∈ C := pair_centralizes P hp hq op hc ha
  have hcC : c ∈ C := pair_centralizes P hp hr op hc hc'
  have hqC : q ∣ Nat.card C := (dvd_mul_left q p).trans (ha ▸ order_in C haC)
  have hrC : r ∣ Nat.card C := (dvd_mul_left r p).trans (hc' ▸ order_in C hcC)
  have hbC : b ∈ C := mem_of_coprime_quotient C b (hb ▸
    (hq.coprime_iff_not_dvd.mpr (no_quot_prime C oq hqC)).mul_left
    (hr.coprime_iff_not_dvd.mpr (no_quot_prime C orr hrC)))
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=P) p (by rw [hc])
  have hz' : orderOf (z.val : G) = p := (orderOf_injective P.subtype Subtype.val_injective z).trans hz
  have hcomm : Commute (z.val : G) b := Subgroup.mem_centralizer_iff.mp hbC _ z.property
  refine ⟨z.val*b,?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime, hz',hb,Nat.mul_assoc]
  rw [hz',hb]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).mul_right
    (hp.coprime_iff_not_dvd.mpr (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)))

omit [Fintype G] in
private lemma quotient_order (N : Subgroup G) [N.Normal] (x : G)
    (hc : (orderOf x).Coprime (Nat.card N)) : orderOf (QuotientGroup.mk' N x) = orderOf x := by
  let k := orderOf (QuotientGroup.mk' N x)
  apply Nat.dvd_antisymm (orderOf_map_dvd _ _)
  apply orderOf_dvd_of_pow_eq_one
  change x^k = 1
  have hx : x^k ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (x^k) = 1
    rw [map_pow]; exact pow_orderOf_eq_one _
  exact orderOf_eq_one_iff.mp ((hc.coprime_dvd_left (orderOf_pow_dvd k)).eq_one_of_dvd (order_in N hx))

private lemma lift_order (N : Subgroup G) [N.Normal] {k : ℕ}
    (h : ∃ z : G ⧸ N, orderOf z = k) : ∃ x : G, orderOf x = k := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
  exact ⟨_,orderOf_pow_orderOf_div (orderOf_pos x).ne' (hz ▸ orderOf_map_dvd (QuotientGroup.mk' N) x)⟩

private lemma prime_normal_in_abelian (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    {p : ℕ} (hp : p.Prime) (ho : DividesOnce G p) (hd : p ∣ Nat.card N) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S : Sylow p N := default
  let T : Subgroup N := S.toSubgroup
  have ht : T.Normal := Subgroup.normal_of_isMulCommutative T
  let : T.Characteristic := S.characteristic_of_normal ht
  refine ⟨T.map N.subtype, inferInstance, ?_⟩
  rw [Subgroup.card_map_of_injective Subtype.val_injective]
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp S.isPGroup'
  change Nat.card S.toSubgroup = p
  rw [hk]
  have hdiv := S.dvd_card_of_dvd_card hd
  have hsub := S.toSubgroup.card_subgroup_dvd_card.trans N.card_subgroup_dvd_card
  rw [hk] at hdiv hsub
  rcases k with _ | _ | k
  · simp [hp.not_dvd_one] at hdiv
  · simp
  · exfalso
    apply ho.2
    rw [← Nat.card_eq_fintype_card]
    exact (pow_dvd_pow p (by omega : 2 ≤ k+2)).trans hsub

private lemma abelian_meeting_case (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p)
    (hm : p ∣ Nat.card N ∨ q ∣ Nat.card N ∨ r ∣ Nat.card N) :
    ∃ g : G, orderOf g = p*q*r := by
  rcases hm with h | h | h
  · obtain ⟨P,hP,hcP⟩ := prime_normal_in_abelian N hp op h
    exact normal_prime_case P hp hq hr hpq hrp.symm op oq orr hcP a b c ha hb (hc.trans (Nat.mul_comm ..))
  · obtain ⟨P,hP,hcP⟩ := prime_normal_in_abelian N hq oq h
    obtain ⟨g,hg⟩ := normal_prime_case P hq hr hp hqr hpq.symm oq orr op hcP b c a hb hc (ha.trans (Nat.mul_comm ..))
    exact ⟨g,by rw [hg]; ac_rfl⟩
  · obtain ⟨P,hP,hcP⟩ := prime_normal_in_abelian N hr orr h
    obtain ⟨g,hg⟩ := normal_prime_case P hr hp hq hrp hqr.symm orr op oq hcP c a b hc ha (hb.trans (Nat.mul_comm ..))
    exact ⟨g,by rw [hg]; ac_rfl⟩

private lemma once_quotient (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] {p : ℕ} (hp : p.Prime)
    (ho : DividesOnce G p) (hn : ¬ p ∣ Nat.card N) : DividesOnce (G ⧸ N) p := by
  have hd : p ∣ Nat.card G := by simpa using ho.1
  rw [N.card_eq_card_quotient_mul_card_subgroup] at hd
  constructor
  · rw [← Nat.card_eq_fintype_card]
    exact (hp.dvd_mul.mp hd).resolve_right hn
  · rw [← Nat.card_eq_fintype_card]
    exact fun h => ho.2 (by simpa using h.trans N.card_quotient_dvd_card)

private lemma abelian_normal_of_solvable (K : Type) [Group K] [Group.IsSolvable K] [Nontrivial K] :
    ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N := by
  classical
  obtain ⟨hex⟩ := ‹Group.IsSolvable K›
  let t := Nat.find hex
  have ht : derivedSeries K t = ⊥ := Nat.find_spec hex
  have hpos : t ≠ 0 := by
    intro h
    rw [h,derivedSeries_zero] at ht
    exact top_ne_bot ht
  let N := derivedSeries K (t-1)
  have hn : N ≠ ⊥ := Nat.find_min hex (show t-1 < t by omega)
  refine ⟨N, inferInstance, hn,Subgroup.commutator_self_eq_bot_iff.mp ?_⟩
  change ⁅derivedSeries K (t-1),derivedSeries K (t-1)⁆ = ⊥
  rw [← derivedSeries_succ,show t-1+1=t by omega,ht]

private lemma quotient_descent {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p)
    (finish : ∀ (K : Type) [Group K] [Fintype K] (f : G →* K), Function.Surjective f →
      DividesOnce K p → DividesOnce K q → DividesOnce K r →
      orderOf (f a) = p*q → orderOf (f b) = q*r → orderOf (f c) = r*p →
      (∀ N : Subgroup K, N.Normal → N ≠ ⊥ → p ∣ Nat.card N ∨ q ∣ Nat.card N ∨ r ∣ Nat.card N) →
      (∀ N : Subgroup K, N.Normal → N ≠ ⊥ → ¬ IsMulCommutative N) →
      ∃ z : K, orderOf z = p*q*r) :
    ∃ g : G, orderOf g = p*q*r := by
  classical
  suffices aux : ∀ m (K : Type) [Group K] [Fintype K] (f : G →* K),
      Nat.card K = m → Function.Surjective f → DividesOnce K p → DividesOnce K q → DividesOnce K r →
      orderOf (f a) = p*q → orderOf (f b) = q*r → orderOf (f c) = r*p →
      ∃ z : K, orderOf z = p*q*r by
    exact aux _ G (MonoidHom.id G) rfl Function.surjective_id op oq orr ha hb hc
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ _ f hm hf op' oq' or' ha' hb' hc'
    by_cases small : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ ¬ p ∣ Nat.card N ∧ ¬ q ∣ Nat.card N ∧ ¬ r ∣ Nat.card N
    · obtain ⟨N,hN,hn,hnp,hnq,hnr⟩ := small
      let : Fintype (K ⧸ N) := Fintype.ofFinite _
      let π := QuotientGroup.mk' N
      have less : Nat.card (K ⧸ N) < m := by
        rw [← hm,N.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hn)
      have qp := hp.coprime_iff_not_dvd.mpr hnp
      have qq := hq.coprime_iff_not_dvd.mpr hnq
      have qr := hr.coprime_iff_not_dvd.mpr hnr
      apply lift_order N
      exact ih _ less (K ⧸ N) (π.comp f) rfl ((QuotientGroup.mk'_surjective N).comp hf)
        (once_quotient N hp op' hnp) (once_quotient N hq oq' hnq) (once_quotient N hr or' hnr)
        ((quotient_order N (f a) (ha' ▸ qp.mul_left qq)).trans ha')
        ((quotient_order N (f b) (hb' ▸ qq.mul_left qr)).trans hb')
        ((quotient_order N (f c) (hc' ▸ qr.mul_left qp)).trans hc')
    · have meet (N : Subgroup K) (hN : N.Normal) (hn : N ≠ ⊥) :
          p ∣ Nat.card N ∨ q ∣ Nat.card N ∨ r ∣ Nat.card N := by
        by_contra! h
        exact small ⟨N,hN,hn,h⟩
      by_cases ab : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N
      · obtain ⟨N,hN,hn,hcomm⟩ := ab
        exact abelian_meeting_case N hp hq hr hpq hqr hrp op' oq' or' _ _ _ ha' hb' hc' (meet N hN hn)
      · exact finish K f hf op' oq' or' ha' hb' hc' meet (fun N hN hn hcomm => ab ⟨N,hN,hn,hcomm⟩)

/-- Three pair orders force the triple order in every finite solvable group
under the three multiplicity-one hypotheses. -/
theorem solvable_case [Group.IsSolvable G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p) :
    ∃ g : G, orderOf g = p*q*r := by
  apply quotient_descent hp hq hr hpq hqr hrp op oq orr a b c ha hb hc
  intro K _ _ f hf op' _ _ _ _ _ _ noab
  let : Group.IsSolvable K := Group.isSolvable_of_surjective hf
  have hcard : 1 < Nat.card K := lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd Nat.card_pos (by simpa using op'.1))
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨N,hN,hn,hab⟩ := abelian_normal_of_solvable K
  exact (noab N hN hn hab).elim

private lemma align_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (orr : DividesOnce G r)
    (Z : Sylow r G) (a : G) (ha : orderOf a = r*p) :
    ∃ x : G, orderOf x = p ∧ x ∈ Subgroup.centralizer (Z : Set G) := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  have hu : orderOf (a^p) = r := by
    rw [orderOf_pow_of_dvd hp.ne_zero (ha ▸ dvd_mul_left _ _),ha,Nat.mul_div_cancel _ hp.pos]
  have hv : orderOf (a^r) = p := by
    rw [orderOf_pow_of_dvd hr.ne_zero (ha ▸ dvd_mul_right _ _),ha,Nat.mul_comm,Nat.mul_div_cancel _ hr.pos]
  let T := Subgroup.zpowers (a^p)
  have hT : Nat.card T = r := (Nat.card_zpowers _).trans hu
  have hi : ¬ r ∣ T.index := factor_once (m:=Nat.card T)
    (by rw [T.card_mul_index,Nat.card_eq_fintype_card]; exact orr.2) (hT ▸ dvd_refl r)
  let R := (IsPGroup.of_card (show Nat.card T = r^1 by simpa using hT)).toSylow hi
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G R Z
  let e := MulAut.conj g
  refine ⟨e (a^r), (orderOf_injective e.toMonoidHom e.injective _).trans hv, ?_⟩
  rw [← hg]
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  change z ∈ T.map e.toMonoidHom at hz
  obtain ⟨w,⟨k,rfl⟩,rfl⟩ := hz
  exact ((((Commute.refl a).pow_pow p r).zpow_left k).map e.toMonoidHom).eq

private lemma in_normal {p : ℕ} (hp : p.Prime) (op : DividesOnce G p)
    (N : Subgroup G) [N.Normal] (hN : p ∣ Nat.card N) {x : G} (hx : orderOf x = p) : x ∈ N :=
  mem_of_coprime_quotient N x (hx ▸ hp.coprime_iff_not_dvd.mpr (no_quot_prime N op hN))

private lemma distinct_support {p : ℕ} (hp : p.Prime) (op : DividesOnce G p)
    (A B : Subgroup G) [A.Normal] [B.Normal] (hd : Disjoint A B)
    (ha : p ∣ Nat.card A) (hb : p ∣ Nat.card B) : False := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=G) p (by simpa using op.1)
  have he := Subgroup.disjoint_def.mp hd (in_normal hp op A ha hx) (in_normal hp op B hb hx)
  rw [he,orderOf_one] at hx
  exact hp.ne_one hx.symm

/-- Two commuting normal subgroups supporting distinct selected primes force the triple order. -/
theorem commuting_normals_case {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (A B : Subgroup G) [A.Normal] [B.Normal] (hAB : A ≤ Subgroup.centralizer (B : Set G))
    (hA : p ∣ Nat.card A) (hB : q ∣ Nat.card B)
    (b c : G) (hb : orderOf b = q*r) (hc : orderOf c = r*p) :
    ∃ g : G, orderOf g = p*q*r := by
  classical
  let : Fact r.Prime := ⟨hr⟩
  let Z : Sylow r G := default
  obtain ⟨x,hx,hxZ⟩ := align_pair hp hr orr Z c hc
  obtain ⟨y,hy,hyZ⟩ := align_pair hq hr orr Z b (hb.trans (Nat.mul_comm ..))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=Z.toSubgroup) r
    (Z.dvd_card_of_dvd_card (by simpa using orr.1))
  have hz' : orderOf (z.val : G) = r := (orderOf_injective Z.toSubgroup.subtype Subtype.val_injective z).trans hz
  have hyx : Commute y x := Subgroup.mem_centralizer_iff.mp (hAB (in_normal hp op A hA hx)) _ (in_normal hq oq B hB hy)
  have hzx : Commute (z.val : G) x := Subgroup.mem_centralizer_iff.mp hxZ _ z.property
  have hzy : Commute (z.val : G) y := Subgroup.mem_centralizer_iff.mp hyZ _ z.property
  have cop {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (hne : i ≠ j) : i.Coprime j :=
    hi.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hi hj).mp h))
  have hxy : orderOf (x*y) = p*q := by
    rw [hyx.symm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx,hy]; exact cop hp hq hpq),hx,hy]
  refine ⟨x*y*z.val, ?_⟩
  rw [(hzx.mul_right hzy).symm.orderOf_mul_eq_mul_orderOf_of_coprime (by
    rw [hxy,hz']; exact (cop hp hr hrp.symm).mul_left (cop hq hr hqr)),hxy,hz']

/-- A finite characteristically simple group with a prime occurring exactly once
in its order is simple. The prime-to-p core and the subgroup generated by the
elements of order p are characteristic. -/
theorem simple_of_once {p : ℕ} (hp : p.Prime) (op : DividesOnce G p)
    (hchar : ∀ N : Subgroup G, N.Characteristic → N = ⊥ ∨ N = ⊤) : IsSimpleGroup G := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=G) p (by simpa using op.1)
  have hx1 : x ≠ 1 := by
    intro h
    rw [h,orderOf_one] at hx
    exact hp.ne_one hx.symm
  let E := Subgroup.closure {x : G | orderOf x = p}
  have charE : E.Characteristic := Subgroup.characteristic_iff_map_le.mpr (by
    intro e
    apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    intro y hy
    exact Subgroup.subset_closure ((orderOf_injective e.toMonoidHom e.injective y).trans hy))
  have hEt : E = ⊤ := (hchar E charE).resolve_left (by
    intro h
    have hxE : x ∈ E := Subgroup.subset_closure hx
    exact hx1 (h ▸ hxE : x ∈ (⊥ : Subgroup G)))
  let S : Set (Subgroup G) := {N | N.Normal ∧ ¬ p ∣ Nat.card N}
  obtain ⟨A,hmax⟩ := S.toFinite.exists_maximal (show S.Nonempty from
    ⟨⊥,inferInstance,by simpa using hp.not_dvd_one⟩)
  obtain ⟨hAN,hA⟩ := hmax.1
  have largest (B : Subgroup G) (hBN : B.Normal) (hB : ¬ p ∣ Nat.card B) : B ≤ A := by
    have he : Nat.card (A ⊔ B : Subgroup G) = Nat.card B * B.relIndex A := by
      rw [← A.relIndex_sup_right B]
      exact ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show B ≤ A ⊔ B from le_sup_right)).toEquiv) ▸ (B.subgroupOf (A ⊔ B)).card_mul_index).symm
    apply le_trans le_sup_right (hmax.2 (show (A ⊔ B) ∈ S from ⟨inferInstance,?_⟩) le_sup_left)
    rw [he]
    exact fun h => ((hp.dvd_mul.mp h).elim hB fun h' => hA (h'.trans (B.relIndex_dvd_card A)))
  have charA : A.Characteristic := Subgroup.characteristic_iff_map_le.mpr (by
    intro e
    exact largest _ (hAN.map _ e.surjective) (by rwa [Subgroup.card_map_of_injective e.injective]))
  have hAb : A = ⊥ := (hchar A charA).resolve_right (by
    intro h
    apply hA
    simpa [h] using op.1)
  have : Nontrivial G := ⟨⟨x,1,hx1⟩⟩
  refine ⟨fun N hN => ?_⟩
  by_cases hn : p ∣ Nat.card N
  · right
    apply top_unique
    rw [← hEt]
    exact (Subgroup.closure_le _).mpr (fun _ hy => in_normal hp op N hn hy)
  · exact Or.inl (le_bot_iff.mp (hAb ▸ largest N hN hn))

private lemma disjoint_case {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p)
    (A B : Subgroup G) [A.Normal] [B.Normal] (hd : Disjoint A B)
    (hA : p ∣ Nat.card A ∨ q ∣ Nat.card A ∨ r ∣ Nat.card A)
    (hB : p ∣ Nat.card B ∨ q ∣ Nat.card B ∨ r ∣ Nat.card B) :
    ∃ g : G, orderOf g = p*q*r := by
  have hAB := Subgroup.commutator_eq_bot_iff_le_centralizer.mp (Subgroup.commutator_eq_bot_of_disjoint hd)
  have hBA := Subgroup.commutator_eq_bot_iff_le_centralizer.mp (Subgroup.commutator_eq_bot_of_disjoint hd.symm)
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
  · exact (distinct_support hp op A B hd hA hB).elim
  · exact commuting_normals_case hp hq hr hpq hqr hrp op oq orr
      A B hAB hA hB b c hb hc
  · obtain ⟨g,hg⟩ := commuting_normals_case hr hp hq hrp hpq hqr orr op oq
      B A hBA hB hA a b ha hb
    exact ⟨g,by rw [hg]; ac_rfl⟩
  · exact commuting_normals_case hp hq hr hpq hqr hrp op oq orr
      B A hBA hB hA b c hb hc
  · exact (distinct_support hq oq A B hd hA hB).elim
  · obtain ⟨g,hg⟩ := commuting_normals_case hq hr hp hqr hrp hpq oq orr op
      A B hAB hA hB c a hc ha
    exact ⟨g,by rw [hg]; ac_rfl⟩
  · obtain ⟨g,hg⟩ := commuting_normals_case hr hp hq hrp hpq hqr orr op oq
      A B hAB hA hB a b ha hb
    exact ⟨g,by rw [hg]; ac_rfl⟩
  · obtain ⟨g,hg⟩ := commuting_normals_case hq hr hp hqr hrp hpq oq orr op
      B A hBA hB hA c a hc ha
    exact ⟨g,by rw [hg]; ac_rfl⟩
  · exact (distinct_support hr orr A B hd hA hB).elim

private lemma simple_normal_of_residual {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (op : DividesOnce G p) (oq : DividesOnce G q) (orr : DividesOnce G r)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p)
    (meet : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → p ∣ Nat.card N ∨ q ∣ Nat.card N ∨ r ∣ Nat.card N)
    (noab : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ¬ IsMulCommutative N)
    (bad : ¬ ∃ g : G, orderOf g = p*q*r) :
    ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      Subgroup.centralizer (N : Set G) = ⊥ ∧ (p ∣ Nat.card N ∨ q ∣ Nat.card N ∨ r ∣ Nat.card N) := by
  classical
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos (by simpa using op.1)))
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hmin⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  obtain ⟨hN,hn⟩ := hmin.1
  have hchar (T : Subgroup N) (ht : T.Characteristic) : T = ⊥ ∨ T = ⊤ := by
    let P := T.map N.subtype
    by_cases h : P = ⊥
    · left
      apply Subgroup.map_injective N.subtype_injective
      simpa using h
    · right
      have he : P = N := le_antisymm (Subgroup.map_subtype_le (H:=N) T) (hmin.2 (show P ∈ S from ⟨inferInstance,h⟩) (Subgroup.map_subtype_le (H:=N) T))
      apply Subgroup.map_injective N.subtype_injective
      rwa [← MonoidHom.range_eq_map,N.range_subtype]
  have hmeet := meet N hN hn
  have simple {s : ℕ} (hs : s.Prime) (os : DividesOnce G s) (hd : s ∣ Nat.card N) : IsSimpleGroup N := by
    apply simple_of_once hs _ hchar
    exact ⟨by simpa using hd, fun h => os.2 (by simpa using (show s^2 ∣ Nat.card N by simpa using h).trans N.card_subgroup_dvd_card)⟩
  have hs : IsSimpleGroup N := hmeet.elim (simple hp op) (fun h => h.elim (simple hq oq) (simple hr orr))
  refine ⟨N,hN,hs,noab N hN hn,?_,hmeet⟩
  let C := Subgroup.centralizer (N : Set G)
  change C = ⊥
  by_contra hC
  have hab : IsMulCommutative (N ⊓ C : Subgroup G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mp (le_trans inf_le_right
      (Subgroup.centralizer_le (show ((N ⊓ C : Subgroup G) : Set G) ⊆ N from inf_le_left)))
  have hd : Disjoint N C := disjoint_iff.mpr (by
    by_contra h
    exact noab _ inferInstance h hab)
  exact bad (disjoint_case hp hq hr hpq hqr hrp op oq orr a b c ha hb hc N C hd hmeet
    (meet C inferInstance hC))

omit [Fintype G] in
private lemma map_real {K : Type} [Group K] (f : G →* K) {a : G} (h : IsReal a) : IsReal (f a) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨f u, by simpa using congrArg f hu⟩

/-- The problem for finite nonabelian simple groups. -/
def H1 : Prop :=
    ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
      IsSimpleGroup G → ¬ IsMulCommutative G →
      p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
      DividesOnce G p → DividesOnce G q → DividesOnce G r →
      (∃ a : G, orderOf a = p * q ∧ IsReal a) →
      (∃ b : G, orderOf b = q * r ∧ IsReal b) →
      (∃ c : G, orderOf c = r * p ∧ IsReal c) →
      ∃ g : G, orderOf g = p * q * r

/-- The problem for proper almost simple extensions, with a selected prime in the socle. -/
def H2 : Prop :=
    ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ) (S : Subgroup G),
      S.Normal → S ≠ ⊤ → IsSimpleGroup S → ¬ IsMulCommutative S →
      Subgroup.centralizer (S : Set G) = ⊥ → (p ∣ Nat.card S ∨ q ∣ Nat.card S ∨ r ∣ Nat.card S) →
      p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
      DividesOnce G p → DividesOnce G q → DividesOnce G r →
      (∃ a : G, orderOf a = p * q ∧ IsReal a) →
      (∃ b : G, orderOf b = q * r ∧ IsReal b) →
      (∃ c : G, orderOf c = r * p ∧ IsReal c) →
      ∃ g : G, orderOf g = p * q * r

theorem main : H1 → H2 → type_of% @OMA.S_mo_439695.main := by
  classical
  intro hsimple hext G _ _ p q r hp hq hr podd qodd rodd hpq hqr hrp op oq orr
    ⟨a,ha,ar⟩ ⟨b,hb,br⟩ ⟨c,hc,cr⟩
  apply quotient_descent hp hq hr hpq hqr hrp op oq orr a b c ha hb hc
  intro K _ _ f _ op' oq' or' ha' hb' hc' meet noab
  by_contra bad
  obtain ⟨S,hS,hs,hn,hC,hdiv⟩ := simple_normal_of_residual hp hq hr hpq hqr hrp op' oq' or'
    _ _ _ ha' hb' hc' meet noab bad
  have A := And.intro ha' (map_real f ar)
  have B := And.intro hb' (map_real f br)
  have C := And.intro hc' (map_real f cr)
  apply bad
  by_cases ht : S = ⊤
  · subst S
    have hsK : IsSimpleGroup K := Subgroup.topEquiv.symm.isSimpleGroup
    have hnK : ¬ IsMulCommutative K := fun h => hn (by infer_instance)
    exact hsimple K p q r hsK hnK hp hq hr podd qodd rodd hpq hqr hrp op' oq' or'
      ⟨_,A⟩ ⟨_,B⟩ ⟨_,C⟩
  · exact hext K p q r S hS ht hs hn hC hdiv hp hq hr podd qodd rodd hpq hqr hrp op' oq' or'
      ⟨_,A⟩ ⟨_,B⟩ ⟨_,C⟩

end OMA.R_mo_439695_R1
