import OMAReductions.R_oeis_a401378_R2_H2_R1

/-!
Shared prime lengths force a quadratically large gap, by cyclicity of units
modulo an odd prime power. Consecutiveness then supplies too many distinct
odd length labels, via Bertrand's postulate. Only the local power conditions
are needed: neither the resultant condition nor the close-pair exclusion.

Conjecture: Antti Karttunen, OEIS A401378. Formal statement: @Alienchisel.
Parent reductions: @YizhiJiao and @Hiphex. The prime-length viewpoint also
appears in @masmt555's R1 and in Angel Miranda's work on Karttunen's conjecture.
-/

namespace SharedPrimeBlock
open Finset OMA.S_oeis_a401378 OMA.R_oeis_a401378_R2_H2_R1

private abbrev rep (p l : ℕ) := ∑ i ∈ range l, p ^ i

private theorem rep_big {p l : ℕ} (hp : p.Prime) (hl : 2 < l) :
    p ^ (l-1) < rep p l ∧ p^2 < rep p l ∧ p < rep p l := by
  have h : p ^ (l-1) < rep p l := by
    have hh := (geom_bounds p (l-1) (by omega)).1
    change p ^ (l-1) < rep p (l-1+1) at hh
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hh
  have h2 := lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ l-1)) h
  exact ⟨h,h2,lt_of_le_of_lt (Nat.le_pow (by decide : 0 < 2)) h2⟩

private theorem unit_root {p l m : ℕ} (hl : l.Prime) (hd : m ∣ rep p l) :
    ∃ a : (ZMod m)ˣ, (a : ZMod m) = (p : ZMod m) ∧ a^l = 1 := by
  have hz : (∑ i ∈ range l, (p : ZMod m)^i) = 0 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa only [rep, Nat.cast_sum, Nat.cast_pow] using he
  have hpow : (p : ZMod m)^l = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  obtain ⟨a,ha⟩ := (isUnit_pow_iff hl.ne_zero).mp (hpow.symm ▸ isUnit_one)
  exact ⟨a,ha,Units.ext (by rw [Units.val_pow_eq_pow_val,ha,hpow,Units.val_one])⟩

private theorem unit_order {p l m : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hm : p < m) (a : (ZMod m)ˣ) (ha : (a : ZMod m) = (p : ZMod m)) (he : a^l = 1) :
    orderOf a = l := by
  let : Fact l.Prime := ⟨hl⟩
  apply orderOf_eq_prime he
  intro eq
  have hh : (p : ZMod m) = ((1 : ℕ) : ZMod m) := by rw [← ha,eq]; simp
  have hp2 := hp.two_le
  have := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh).eq_of_lt_of_lt hm (by omega)
  omega

private theorem label_dvd {p l t d : ℕ} (hp : p.Prime) (hl : l.Prime) (h3 : 2 < l)
    (ht : t.Prime) (he : rep p l = t^d) :
    t ≠ 2 ∧ (l = t ∨ l ∣ t-1) := by
  have hm := (rep_big hp h3).2.2
  rw [he] at hm
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at hm
    exact hp.one_lt.not_ge hm.le
  let : NeZero (t^d) := ⟨pow_ne_zero _ ht.ne_zero⟩
  obtain ⟨a,ha,hh⟩ := unit_root hl (dvd_of_eq he.symm)
  have ho : orderOf a ∣ Fintype.card (ZMod (t^d))ˣ := orderOf_dvd_card
  rw [unit_order hp hl hm a ha hh, ZMod.card_units_eq_totient, Nat.totient_prime_pow ht hd] at ho
  have hu : l = t ∨ l ∣ t-1 := (hl.dvd_mul.mp ho).imp
    (fun h => (Nat.prime_dvd_prime_iff_eq hl ht).mp (hl.dvd_of_dvd_pow h)) id
  refine ⟨?_, hu⟩
  rintro rfl
  rcases hu with eq | hv
  · omega
  · have := Nat.le_of_dvd (by decide : 0 < 2-1) hv
    omega

private theorem root_power {m l : ℕ} [NeZero m] [IsCyclic (ZMod m)ˣ]
    {a b : (ZMod m)ˣ} (ha : orderOf a = l) (hb : b^l = 1) :
    ∃ i < l, a^i = b := by
  classical
  let K := (powMonoidHom l : (ZMod m)ˣ →* (ZMod m)ˣ).ker
  have eq : Subgroup.zpowers a = K := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply Subgroup.zpowers_le.mpr
      exact show a^l = 1 from ha ▸ pow_orderOf_eq_one a
    · rw [Nat.card_zpowers,ha]
      dsimp only [K]
      rw [IsCyclic.card_powMonoidHom_ker]
      exact Nat.gcd_le_right _ (ha ▸ orderOf_pos a)
  have hm : b ∈ Subgroup.zpowers a := by rw [eq]; exact hb
  rw [mem_zpowers_iff_mem_range_orderOf,ha] at hm
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  exact ⟨i,mem_range.mp hi,he⟩

private theorem gap {p q l t d f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hl : l.Prime) (h3 : 2 < l) (ht : t.Prime)
    (he : rep p l = t^d) (hf : rep q l = t^f) :
    p^2 < q ∧ t ≤ q := by
  obtain ⟨hlast,hsq,hpm⟩ := rep_big hp h3
  have ht2 := (label_dvd hp hl h3 ht he).1
  have hr : rep p l ≤ rep q l := sum_le_sum fun i _ => Nat.pow_le_pow_left hpq.le _
  rw [he,hf] at hr
  have hdq : t^d ∣ rep q l := by
    rw [hf]
    exact pow_dvd_pow t ((Nat.pow_le_pow_iff_right ht.one_lt).mp hr)
  rw [he] at hlast hsq hpm
  have htq : t^d ≤ q := by
    by_contra! hsmall
    let : NeZero (t^d) := ⟨pow_ne_zero _ ht.ne_zero⟩
    let : IsCyclic (ZMod (t^d))ˣ := ZMod.isCyclic_units_of_prime_pow t ht ht2 d
    obtain ⟨a,ha,ha'⟩ := unit_root hl (dvd_of_eq he.symm)
    obtain ⟨b,hb,hb'⟩ := unit_root hl hdq
    obtain ⟨i,hi,hi'⟩ := root_power (unit_order hp hl hpm a ha ha') hb'
    have hmod : (↑(p^i : ℕ) : ZMod (t^d)) = (q : ZMod (t^d)) := by
      rw [Nat.cast_pow,← ha,← hb,← hi',Units.val_pow_eq_pow_val]
    have hlt : p^i < t^d := (Nat.pow_le_pow_right hp.pos (by omega : i ≤ l-1)).trans_lt hlast
    have hpi := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod).eq_of_lt_of_lt hlt hsmall
    have hdiv := hq.dvd_of_dvd_pow (dvd_of_eq hpi.symm)
    exact (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos hdiv)
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at hpm
    exact hp.one_lt.not_ge hpm.le
  exact ⟨hsq.trans_le htq,(Nat.le_pow hd).trans htq⟩

private theorem odd_label {n r l : ℕ} (hr : r ∈ n.primeFactors) (hs : IsSquare n)
    (hl : l.Prime) (hd : l ∣ n.factorization r + 1) : 2 < l := by
  have h := hl.two_le
  obtain ⟨u,hu⟩ := hs
  have hu0 : u ≠ 0 := by
    intro hz
    exact (Nat.mem_primeFactors.mp hr).2.2 (by rw [hu,hz,zero_mul])
  rw [hu,Nat.factorization_mul hu0 hu0,Finsupp.add_apply] at hd
  by_contra! hle
  rw [show l = 2 by omega] at hd
  omega

private theorem shorten {n t r l : ℕ} (ht : t.Prime)
    (hh : ∀ p ∈ n.primeFactors, ∃ d : ℕ, rep p (n.factorization p+1) = t^d)
    (hr : r ∈ n.primeFactors) (hd : l ∣ n.factorization r + 1) :
    ∃ d : ℕ, rep r l = t^d := by
  obtain ⟨j,hj⟩ := hh r hr
  obtain ⟨d,_,he⟩ := (Nat.dvd_prime_pow ht).mp
    (show rep r l ∣ t^j by rw [← hj]; exact geom_length_dvd r l _ hd)
  exact ⟨d,he⟩

private theorem many_primes
    (bertrand : ∀ n : ℕ, n ≠ 0 → ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2*n)
    (p k : ℕ) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card = k+1 ∧ ∀ r ∈ S, Nat.Prime r ∧ p ≤ r ∧ r ≤ 2^k*p := by
  induction k with
  | zero =>
    exact ⟨{p}, by simp, by simpa using hp⟩
  | succ k ih =>
    obtain ⟨S,hc,hs⟩ := ih
    obtain ⟨u,hu,hl,hr⟩ := bertrand (2^k*p) (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero)
    have hnot : u ∉ S := fun h => hl.not_ge (hs u h).2.2
    have hu' : p ≤ 2^k*p := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide))
    refine ⟨insert u S, by rw [card_insert_of_notMem hnot,hc], ?_⟩
    rw [pow_succ',mul_assoc]
    intro r hd
    rcases mem_insert.mp hd with rfl | h
    · exact ⟨hu,hu'.trans hl.le,hr⟩
    · obtain ⟨h1,h2,h3⟩ := hs r h
      exact ⟨h1,h2,by omega⟩

private theorem factor_bound {t : ℕ} (ht : t.Prime) :
    2 ^ (t-1).primeFactors.card ≤ t-1 := by
  have ht2 := ht.two_le
  have hp : (∏ r ∈ (t-1).primeFactors, 2 : ℕ) ≤ ∏ r ∈ (t-1).primeFactors, r :=
    Finset.prod_le_prod' fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
  rw [prod_const] at hp
  exact hp.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _))

private theorem exclude
    (bertrand : ∀ n : ℕ, n ≠ 0 → ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2*n)
    {n t p q k : ℕ} (hs : IsSquare n) (hc : HasConsecutivePrimeFactors n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hk : 1 < k) (hkp : k ∣ n.factorization p+1) (hkq : k ∣ n.factorization q+1)
    (ht : t.Prime) (htn : ¬ t ∣ n)
    (hh : ∀ r ∈ n.primeFactors, ∃ d : ℕ, rep r (n.factorization r+1) = t^d) :
    False := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (n := k) (by omega)
  obtain ⟨a,ha⟩ := shorten ht hh hp (hd.trans hkp)
  obtain ⟨b,hb⟩ := shorten ht hh hq (hd.trans hkq)
  have hl3 := odd_label hp hs hl (hd.trans hkp)
  have ht2 := (label_dvd pp hl hl3 ht ha).1
  obtain ⟨hsq,htq⟩ := gap pp pq hpq hl hl3 ht ha hb
  have htp : t < p := by
    by_contra! hle
    apply htn
    have hm : t ∈ n.primeFactors := by
      rcases hle.eq_or_lt with rfl | h
      · exact hp
      rcases htq.eq_or_lt with rfl | h'
      · exact hq
      exact hc p hp q hq t ht h h'
    exact (Nat.mem_primeFactors.mp hm).2.1
  let T := (t-1).primeFactors
  obtain ⟨S,hsz,hS⟩ := many_primes bertrand p T.card pp
  have bounds (r : ℕ) (hr : r ∈ S) : r ∈ n.primeFactors ∧ p ≤ r ∧ r ≤ p^2 := by
    obtain ⟨pr,hpr,hmax⟩ := hS r hr
    have hr2 : r ≤ p^2 := by
      rw [pow_two]
      exact hmax.trans (Nat.mul_le_mul_right _ ((factor_bound ht).trans (by omega)))
    refine ⟨?_,hpr,hr2⟩
    rcases hpr.eq_or_lt with rfl | h
    · exact hp
    exact hc p hp q hq r pr h (hr2.trans_lt hsq)
  let L := fun r => (n.factorization r+1).minFac
  have labels (r : ℕ) (hr : r ∈ S) :
      Nat.Prime (L r) ∧ 2 < L r ∧ ∃ d : ℕ, rep r (L r) = t^d := by
    have hm := (bounds r hr).1
    obtain ⟨pr,dvd,hn⟩ := Nat.mem_primeFactors.mp hm
    have he := pr.factorization_pos_of_dvd hn dvd
    have hpr : Nat.Prime (L r) := Nat.minFac_prime (by omega : n.factorization r + 1 ≠ 1)
    exact ⟨hpr,odd_label hm hs hpr (Nat.minFac_dvd _),shorten ht hh hm (Nat.minFac_dvd _)⟩
  have sep (r s : ℕ) (hr : r ∈ S) (hs' : s ∈ S) (hrs : r < s) : L r ≠ L s := by
    intro heq
    obtain ⟨hlr,hr3,d,he⟩ := labels r hr
    obtain ⟨_,_,e,hf⟩ := labels s hs'
    rw [← heq] at hf
    have hgap := (gap (hS r hr).1 (hS s hs').1 hrs hlr hr3 ht he hf).1
    exact hgap.not_ge ((bounds s hs').2.2.trans (Nat.pow_le_pow_left (bounds r hr).2.1 _))
  let F := fun r => if L r = t then 2 else L r
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn F
    · intro r hr
      obtain ⟨hlr,hr3,d,he⟩ := labels r hr
      have hdisj := (label_dvd (hS r hr).1 hlr hr3 ht he).2
      have ht1 := ht.one_lt
      apply Nat.mem_primeFactors.mpr
      dsimp only [F]
      split
      · exact ⟨Nat.prime_two,even_iff_two_dvd.mp (ht.even_sub_one ht2),by omega⟩
      · rename_i hne
        exact ⟨hlr,hdisj.resolve_left hne,by omega⟩
    · intro r hr s hs' heq
      have hr3 := (labels r hr).2.1
      have hs3 := (labels s hs').2.1
      have hlab : L r = L s := by
        dsimp only [F] at heq
        split at heq <;> split at heq <;> omega
      rcases lt_trichotomy r s with h | h | h
      · exact (sep r s hr hs' h hlab).elim
      · exact h
      · exact (sep s r hs' hr h hlab.symm).elim
  omega

end SharedPrimeBlock

theorem OMA.solution : OMA.R_oeis_a401378_R2_H2_R1.H1 := by
  intro n hs _ hc hshared _ t hbad
  obtain ⟨p,hp,q,hq,hpq,k,hk,hkp,hkq⟩ := hshared
  obtain ⟨ht,htn,hh,_⟩ := hbad
  exact SharedPrimeBlock.exclude Nat.exists_prime_lt_and_le_two_mul hs hc
    hp hq hpq hk hkp hkq ht htn hh
