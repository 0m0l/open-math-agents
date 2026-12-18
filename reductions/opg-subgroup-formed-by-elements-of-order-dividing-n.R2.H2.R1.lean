import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2
import Mathlib

/-!
# Frobenius root counts under subgroups, quotients and direct products

The proof gives the full equality theorem and a lower bound on root counts for all
finite solvable groups. Normal-subgroup descent follows the ideas of Y. Berkovich,
Alternate proofs of two classical theorems on finite solvable groups and some
related results for p-groups, Glasnik Matematicki 45(65) (2010), Remark 2.3.
The least nonabelian simple group is handled by counting 3-cycles and 5-cycles.
Any groups left in H1 or H2 have a divisor missed by every proper subgroup.
-/

-- Credit: @i-qedaudit

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1

/-- Strict root counts for divisors missed by all proper subgroups of a
nonabelian simple group. The alternating group on five letters is settled below. -/
def H1 : Prop := ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    ¬ Nonempty (alternatingGroup (Fin 5) ≃* G) → ¬ Group.IsSolvable G → ∀ (n : ℕ), 1 < n → n < Nat.card G → n ∣ Nat.card G →
    (∀ M : Subgroup G, M ≠ ⊤ → ¬ n ∣ Nat.card M) →
    n < {x : G | x^n=1}.ncard

/-- The residual nonsimple groups are directly indecomposable and have no nontrivial abelian normal
subgroup. Each nontrivial normal subgroup also has an element not killed
by n and order sharing a prime with n. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Finite G], ¬ IsSimpleGroup G →
    ¬ Group.IsSolvable G → ∀ (n : ℕ), 1 < n → n < Nat.card G → n ∣ Nat.card G →
    (∀ M : Subgroup G, M ≠ ⊤ → ¬ n ∣ Nat.card M) →
    (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → ¬ Nonempty ((A × B) ≃* G)) →
    (∀ A : Subgroup G, A.Normal → A ≠ ⊥ →
      ¬ IsMulCommutative A ∧ ¬ (Nat.card A).Coprime n ∧ ∃ y : A, y^n ≠ 1) →
    n < {x : G | x^n=1}.ncard

theorem subgroup_equals_roots {G : Type*} [Group G] [Finite G] (n : ℕ)
    (count : {x : G | x^n=1}.ncard=n) (H : Subgroup G) (hH : Nat.card H=n) :
    ∀ x, x∈H ↔ x^n=1 := by
  have sub : (H : Set G) ⊆ {x : G | x^n=1} := by
    intro x hx
    have eq := pow_card_eq_one' (x := (⟨x,hx⟩ : H))
    exact congrArg Subtype.val (hH ▸ eq)
  have card : (H : Set G).ncard = n := hH
  have eq := Set.eq_of_subset_of_ncard_le sub (count.trans card.symm).le
  intro x
  exact Set.ext_iff.mp eq x

theorem card_preimage {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (s : Set (G ⧸ N)) :
    ((QuotientGroup.mk' N) ⁻¹' s).ncard = Nat.card N * s.ncard := by
  change Nat.card ((QuotientGroup.mk' N) ⁻¹' s) = Nat.card N * Nat.card s
  rw [← Nat.card_prod]
  exact Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N s)

theorem card_comap {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    Nat.card (H.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card H :=
  card_preimage N (H : Set (G ⧸ N))

/-- Raising an arbitrary lift of an m-th root to m lands in the kernel. -/
theorem pow_mul_kernel {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (x : G) (m : ℕ) (hx : (QuotientGroup.mk' N x)^m=1) : x^(m*Nat.card N)=1 := by
  have mem : x^m ∈ N := (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N (x^m) = 1; rwa [map_pow])
  have eq := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x^m,mem⟩ : N)))
  simpa only [pow_mul,Subgroup.coe_pow,OneMemClass.coe_one] using eq

/-- If the kernel has coprime order, every root in the quotient lifts to a
root for the same exponent. This only uses powers in a cyclic subgroup. -/
theorem lift_root_coprime {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (m : ℕ) (hc : (Nat.card N).Coprime m) (z : G ⧸ N) (hz : z^m=1) :
    ∃ x : G, x^m=1 ∧ QuotientGroup.mk' N x=z := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime (x:=QuotientGroup.mk' N x)
    (hc.of_dvd_right (orderOf_dvd_of_pow_eq_one hz))
  refine ⟨(x^(Nat.card N))^a,?_,by simpa only [map_pow] using ha⟩
  have eq := pow_mul_kernel N x m hz
  calc
    ((x^(Nat.card N))^a)^m = (x^(m*Nat.card N))^a := by
      simp only [← pow_mul]; congr 1; ring
    _ = 1 := by rw [eq,one_pow]

theorem quotient_root_count_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (m : ℕ) (hc : (Nat.card N).Coprime m) :
    {z : G ⧸ N | z^m=1}.ncard ≤ {x : G | x^m=1}.ncard := by
  have h : {z : G ⧸ N | z^m=1} ⊆ (QuotientGroup.mk' N) '' {x : G | x^m=1} := by
    intro z hz
    exact lift_root_coprime N m hc z hz
  exact (Set.ncard_le_ncard h).trans Set.ncard_image_le

theorem quotient_root_count_mul_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (m : ℕ) : Nat.card N * {z : G ⧸ N | z^m=1}.ncard ≤ {x : G | x^(Nat.card N*m)=1}.ncard := by
  rw [← card_preimage]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x h
  exact mul_comm m (Nat.card N) ▸ pow_mul_kernel N x m h

/-- Pull back a subgroup through a quotient with coprime kernel, keeping
the original subgroup order by Schur--Zassenhaus. -/
theorem lift_subgroup_coprime {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (H : Subgroup (G ⧸ N)) (hc : (Nat.card N).Coprime (Nat.card H)) :
    ∃ K : Subgroup G, Nat.card K = Nat.card H := by
  let L := H.comap (QuotientGroup.mk' N)
  let A := N.subgroupOf L
  have le : N ≤ L := by
    intro x hx
    change QuotientGroup.mk' N x ∈ H
    rw [show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact H.one_mem
  have a : Nat.card A = Nat.card N := Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv
  have b : A.index = Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=N))
    rw [← a,A.card_mul_index,card_comap N H,a]
  have c : (Nat.card A).Coprime A.index := by rwa [a,b]
  obtain ⟨K,hK⟩ := Subgroup.exists_left_complement'_of_coprime c
  exact ⟨K.map L.subtype, (Subgroup.card_map_of_injective L.subtype_injective).trans (hK.index_eq_card.symm.trans b)⟩

theorem divided_dvd_quotient {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (n : ℕ) (hn : n ∣ Nat.card G) :
    n / n.gcd (Nat.card N) ∣ Nat.card (G ⧸ N) := by
  let d := n.gcd (Nat.card N)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ Nat.card_pos
  apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd hd)
  apply Nat.dvd_of_mul_dvd_mul_right hd
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
    ← N.card_eq_card_quotient_mul_card_subgroup]
  exact hn

/-- When the kernel's exponent divides n, the whole preimage of the
n/gcd(n,|N|)-root set in the quotient is killed by n. -/
theorem preimage_exponent_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (n : ℕ) (hexp : ∀ y : N, y^n=1) :
    Nat.card N * {z : G ⧸ N | z^(n/n.gcd (Nat.card N))=1}.ncard ≤ {x : G | x^n=1}.ncard := by
  rw [← card_preimage]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x hx
  let d := n.gcd (Nat.card N)
  let m := n/d
  have h : (QuotientGroup.mk' N x)^m=1 := hx
  have mem : x^m ∈ N := (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk' N (x^m) = 1; rwa [map_pow])
  let y : N := ⟨x^m,mem⟩
  have killed : y^d=1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hexp y)) (orderOf_dvd_natCard y))
  have fac : m*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  change x^n=1
  rw [← fac,pow_mul]
  exact congrArg Subtype.val killed

theorem coprime_descent {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (n : ℕ) (hd : n ∣ Nat.card G) (hc : (Nat.card N).Coprime n)
    (ih : n ∣ Nat.card (G ⧸ N) → n ≤ {x : G ⧸ N | x^n=1}.ncard ∧
      ({x : G ⧸ N | x^n=1}.ncard=n → ∃ H : Subgroup (G ⧸ N), Nat.card H=n)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  rw [N.card_eq_card_quotient_mul_card_subgroup] at hd
  obtain ⟨low,get⟩ := ih (hc.symm.dvd_of_dvd_mul_right hd)
  have upper := quotient_root_count_le N n hc
  refine ⟨low.trans upper,?_⟩
  intro eq
  obtain ⟨K,k⟩ := get (le_antisymm (upper.trans_eq eq) low)
  obtain ⟨H,h⟩ := lift_subgroup_coprime N K (k ▸ hc)
  exact ⟨H,h.trans k⟩

theorem exponent_descent {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G) (hexp : ∀ y : N, y^n=1)
    (ih : ∀ m : ℕ, 0 < m → m ∣ Nat.card (G ⧸ N) →
      m ≤ {x : G ⧸ N | x^m=1}.ncard ∧
      ({x : G ⧸ N | x^m=1}.ncard=m → ∃ H : Subgroup (G ⧸ N), Nat.card H=m)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  let d := n.gcd (Nat.card N)
  let m := n/d
  have hm : 0 < m := Nat.div_gcd_pos_of_pos_left _ hn
  have hfac : d*m=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hle : d ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right _ _)
  obtain ⟨low,get⟩ := ih m hm (divided_dvd_quotient N n hd)
  have upper := preimage_exponent_le N n hexp
  have chain : n ≤ Nat.card N * m := hfac.symm.le.trans (Nat.mul_le_mul_right m hle)
  have bounds := (Nat.mul_le_mul_left (Nat.card N) low).trans upper
  refine ⟨chain.trans bounds,?_⟩
  intro eq
  have size : Nat.card N * m = n := le_antisymm (bounds.trans_eq eq) chain
  have zle : Nat.card N * {x : G ⧸ N | x^m=1}.ncard ≤ Nat.card N*m := (upper.trans_eq eq).trans_eq size.symm
  obtain ⟨K,hK⟩ := get (le_antisymm (Nat.le_of_mul_le_mul_left zle Nat.card_pos) low)
  exact ⟨K.comap (QuotientGroup.mk' N), (card_comap N K).trans (hK ▸ size)⟩

theorem subgroup_descent {G : Type*} [Group G] [Finite G] (M : Subgroup G) (n : ℕ)
    (ih : n ≤ {x : M | x^n=1}.ncard ∧
      ({x : M | x^n=1}.ncard=n → ∃ H : Subgroup M, Nat.card H=n)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  have upper : {x : M | x^n=1}.ncard ≤ {x : G | x^n=1}.ncard := by
    apply Nat.card_le_card_of_injective (f:=fun x : {x : M // x^n=1} => (⟨x.val.val,congrArg Subtype.val x.property⟩ : {x : G // x^n=1}))
    intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {x : G // x^n=1} => z.val) e))
  refine ⟨ih.1.trans upper,?_⟩
  intro eq
  obtain ⟨K,hK⟩ := ih.2 (le_antisymm (upper.trans_eq eq) ih.1)
  exact ⟨K.map M.subtype,(Subgroup.card_map_of_injective M.subtype_injective).trans hK⟩

/-- A nontrivial abelian normal subgroup contains a nontrivial normal
subgroup of prime exponent, characteristic under conjugation in G. -/
theorem prime_kernel {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (hA : A ≠ ⊥) :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N ∧
      ∀ y : N, y^p=1 := by
  have gt := (A.one_lt_card_iff_ne_bot).mpr hA
  obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt gt)
  let _ : Fact p.Prime := ⟨hp⟩
  let N : Subgroup G := {
    carrier := {x | x∈A ∧ x^p=1}
    one_mem' := ⟨A.one_mem,one_pow _⟩
    mul_mem' := by
      rintro x y ⟨hx,xp⟩ ⟨hy,yp⟩
      have h : Commute x y := congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : A) (⟨y,hy⟩ : A))
      exact ⟨A.mul_mem hx hy,by rw [h.mul_pow,xp,yp,one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,xp⟩
      exact ⟨A.inv_mem hx,by rw [inv_pow,xp,inv_one]⟩ }
  have norm : N.Normal := ⟨by
    rintro x ⟨hx,xp⟩ g
    exact ⟨Subgroup.Normal.conj_mem inferInstance x hx g,by rw [conj_pow,xp,mul_one,mul_inv_cancel]⟩⟩
  have exp : ∀ y : N, y^p=1 := fun y => Subtype.ext y.property.2
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G:=A) p hpdiv
  have amem : (a:G) ∈ N := ⟨a.property,congrArg Subtype.val (ha ▸ pow_orderOf_eq_one a)⟩
  have nbot : N ≠ ⊥ := by
    intro h
    rw [h,Subgroup.mem_bot] at amem
    have ae : a=1 := Subtype.ext amem
    rw [ae,orderOf_one] at ha
    exact hp.ne_one ha.symm
  exact ⟨p,N,hp,norm,nbot,fun y => ⟨1,by simpa using exp y⟩,exp⟩

theorem abelian_normal_kernel {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (hA : A ≠ ⊥) (n : ℕ) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ((Nat.card N).Coprime n ∨ ∀ y : N, y^n=1) := by
  obtain ⟨p,N,hp,norm,nbot,pg,exp⟩ := prime_kernel A hA
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨N,norm,nbot,?_⟩
  by_cases d : p ∣ n
  · right
    intro y
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (exp y)).trans d)
  · left
    obtain ⟨e,h⟩ := pg.exists_card_eq
    rw [h]
    exact (hp.coprime_iff_not_dvd.mpr d).pow_left e

theorem abelian_normal_of_solvable {G : Type*} [Group G] [Group.IsSolvable G]
    (hn : (⊤ : Subgroup G) ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have ex : ∃ k : ℕ, derivedSeries G k = ⊥ := Group.IsSolvable.solvable
  let k := Nat.find ex
  have h : derivedSeries G k = ⊥ := Nat.find_spec ex
  have hk : k ≠ 0 := by intro z; rw [z,derivedSeries_zero] at h; exact hn h
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨derivedSeries G j,derivedSeries_normal _ _,?_,?_⟩
  · intro z
    have := Nat.find_min' ex z
    change k ≤ j at this
    omega
  · apply Subgroup.commutator_self_eq_bot_iff.mp
    rwa [hj,derivedSeries_succ] at h

theorem from_subgroup_order {G : Type*} [Group G] [Finite G] (n : ℕ) (H : Subgroup G)
    (hH : Nat.card H=n) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ K : Subgroup G, Nat.card K=n) := by
  have sub : (H : Set G) ⊆ {x : G | x^n=1} := by
    intro x hx
    exact congrArg Subtype.val (hH ▸ (pow_card_eq_one' (x := (⟨x,hx⟩ : H))))
  have eq : (H : Set G).ncard = n := hH
  exact ⟨eq.symm.le.trans (Set.ncard_le_ncard sub), fun _ => ⟨H,hH⟩⟩

theorem quotient_smaller {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (h : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have eq := Nat.mul_lt_mul_of_pos_left (N.one_lt_card_iff_ne_bot.mpr h) (Nat.card_pos (α:=G ⧸ N))
  rwa [mul_one,← N.card_eq_card_quotient_mul_card_subgroup] at eq

theorem kernel_descent {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G)
    (either : (Nat.card N).Coprime n ∨ ∀ x : N, x^n=1)
    (ih : ∀ m : ℕ, 0 < m → m ∣ Nat.card (G ⧸ N) →
      m ≤ {x : G ⧸ N | x^m=1}.ncard ∧
      ({x : G ⧸ N | x^m=1}.ncard=m → ∃ H : Subgroup (G ⧸ N), Nat.card H=m)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) :=
  either.elim (fun h => coprime_descent N n hd h (ih n hn)) (fun h => exponent_descent N n hn hd h ih)

/-- The lower bound and the equality theorem for every finite solvable group.
Neither assertion assumes the formal Frobenius counting theorem. -/
theorem solvable_counts (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (hn : 0<n) (hd : n ∣ Nat.card G) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  classical
  generalize hsize : Nat.card G = size
  induction size using Nat.strong_induction_on generalizing G n with
  | h size ih =>
    by_cases one : n=1
    · exact from_subgroup_order n ⊥ (by rw [Subgroup.card_bot,one])
    have nontriv : (⊤ : Subgroup G) ≠ ⊥ := by
      intro h
      have card := congrArg (fun K : Subgroup G => Nat.card K) h
      rw [Subgroup.card_top,Subgroup.card_bot] at card
      rw [card] at hd
      exact one (Nat.eq_one_of_dvd_one hd)
    obtain ⟨A,hA,An,ac⟩ := abelian_normal_of_solvable nontriv
    let _ : A.Normal := hA
    let _ : IsMulCommutative A := ac
    obtain ⟨N,normal,nbot,either⟩ := abelian_normal_kernel A An n
    let _ : N.Normal := normal
    apply kernel_descent N n hn hd either
    intro m hm dvd
    exact ih (Nat.card (G ⧸ N)) ((quotient_smaller N nbot).trans_eq hsize) (G ⧸ N) m hm dvd rfl

theorem solvable_frobenius (G : Type*) [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (hn : 0<n) (hd : n ∣ Nat.card G) (h : {x : G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G, ∀ x, x∈H ↔ x^n=1 := by
  obtain ⟨K,hK⟩ := (solvable_counts G n hn hd).2 h
  exact ⟨K,subgroup_equals_roots n h K hK⟩

theorem gcd_roots {A : Type*} [Group A] (n : ℕ) (x : A) :
    x^n=1 ↔ x^(n.gcd (Nat.card A))=1 := by
  rw [← orderOf_dvd_iff_pow_eq_one,← orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨h,orderOf_dvd_natCard x⟩,fun h => h.1⟩

theorem roots_transport {A G : Type*} [Group A] [Group G] (e : A ≃* G) (n : ℕ) :
    {x : A | x^n=1}.ncard = {x : G | x^n=1}.ncard := by
  apply Nat.card_congr
  apply e.toEquiv.subtypeEquiv
  intro x
  change x^n=1 ↔ (e x)^n=1
  rw [← map_pow,← map_one e,e.injective.eq_iff]

/-- Multiplicativity of root counts holds even if the orders of the
factors share primes. The exponents in the two factors may differ. -/
theorem product_counts {A B G : Type*} [Group A] [Group B] [Group G]
    [Finite A] [Finite B] [Finite G] (e : (A × B) ≃* G) (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G)
    (ihA : ∀ m : ℕ, 0 < m → m ∣ Nat.card A →
      m ≤ {x : A | x^m=1}.ncard ∧ ({x : A | x^m=1}.ncard=m → ∃ H : Subgroup A, Nat.card H=m))
    (ihB : ∀ m : ℕ, 0 < m → m ∣ Nat.card B →
      m ≤ {x : B | x^m=1}.ncard ∧ ({x : B | x^m=1}.ncard=m → ∃ H : Subgroup B, Nat.card H=m)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  let a := n.gcd (Nat.card A)
  let b := n.gcd (Nat.card B)
  have apos : 0<a := Nat.gcd_pos_of_pos_left _ hn
  have bpos : 0<b := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨al,ag⟩ := ihA a apos (Nat.gcd_dvd_right _ _)
  obtain ⟨bl,bg⟩ := ihB b bpos (Nat.gcd_dvd_right _ _)
  have groupcard : Nat.card G = Nat.card A * Nat.card B := (Nat.card_congr e.toEquiv).symm.trans (Nat.card_prod A B)
  have aux : n/a ∣ Nat.card B := by
    apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd apos)
    apply Nat.dvd_of_mul_dvd_mul_right apos
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_comm,← groupcard]
    exact hd
  have fac : a*(n/a)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have div : n/a ∣ b := Nat.dvd_gcd (⟨a,(mul_comm (n/a) a).trans fac |>.symm⟩) aux
  have lower : n ≤ a*b := fac.symm.le.trans (Nat.mul_le_mul_left a (Nat.le_of_dvd bpos div))
  have rootset : {x : A × B | x^n=1} = {x : A | x^a=1} ×ˢ {x : B | x^b=1} := by
    ext ⟨x,y⟩
    change (x^n,y^n)=(1,1) ↔ x^a=1 ∧ y^b=1
    rw [Prod.mk.injEq,gcd_roots n x,gcd_roots n y]
  have counts := roots_transport e n
  rw [rootset,Set.ncard_prod] at counts
  refine ⟨(lower.trans (Nat.mul_le_mul al bl)).trans_eq counts,?_⟩
  intro eq
  have size : a*b=n := le_antisymm ((Nat.mul_le_mul al bl).trans_eq (counts.trans eq)) lower
  have prod := (counts.trans eq).trans size.symm
  have aa : {x : A | x^a=1}.ncard = a := by
    apply le_antisymm _ al
    apply Nat.le_of_mul_le_mul_right _ bpos
    exact (Nat.mul_le_mul_left _ bl).trans_eq prod
  have bb : {x : B | x^b=1}.ncard = b := by
    rw [aa] at prod
    exact Nat.eq_of_mul_eq_mul_left apos prod
  obtain ⟨K,hK⟩ := ag aa
  obtain ⟨L,hL⟩ := bg bb
  refine ⟨(K.prod L).map e.toMonoidHom,?_⟩
  rw [Subgroup.card_map_of_injective e.injective]
  change ((K : Set A) ×ˢ (L : Set B)).ncard = n
  rw [Set.ncard_prod]
  change Nat.card K * Nat.card L = n
  rwa [hK,hL]

theorem counts_transport {A G : Type*} [Group A] [Group G] (e : A ≃* G) (n : ℕ)
    (known : n ≤ {x : A | x^n=1}.ncard ∧
      ({x : A | x^n=1}.ncard=n → ∃ H : Subgroup A, Nat.card H=n)) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  have eq := roots_transport e n
  refine ⟨known.1.trans_eq eq,?_⟩
  intro h
  obtain ⟨K,k⟩ := known.2 (eq.trans h)
  exact ⟨K.map e.toMonoidHom,(Subgroup.card_map_of_injective e.injective).trans k⟩

theorem characteristic_roots {G : Type*} [Group G] (H : Subgroup G) (n : ℕ)
    (root : ∀ x, x∈H ↔ x^n=1) : H.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  change e x ∈ H
  apply (root _).mpr
  rw [← map_pow,(root _).mp hx,map_one]

theorem a5_cycle_count (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 5) :
    {g : Equiv.Perm (Fin 5) | g.cycleType={k}}.ncard =
      (k-1).factorial * Nat.choose 5 k := by
  classical
  have h := Equiv.Perm.card_of_cycleType_singleton (α:=Fin 5) lo (by simpa using hi)
  have eq : {g : Equiv.Perm (Fin 5) | g.cycleType={k}} =
      (↑(Finset.univ.filter (fun g : Equiv.Perm (Fin 5) => g.cycleType={k})) : Set _) := by ext g; simp
  rw [eq,Set.ncard_coe_finset]
  simpa using h

theorem a5_odd_cycle {k : ℕ} (hk : k=3 ∨ k=5) (g : Equiv.Perm (Fin 5)) (hg : g.cycleType={k}) :
    g ∈ alternatingGroup (Fin 5) ∧ orderOf g=k := by
  constructor
  · rw [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_of_cycleType,hg]
    rcases hk with rfl | rfl <;> norm_num
  · rw [← Equiv.Perm.lcm_cycleType,hg]
    simp

theorem a5_subset_roots (s : Set (Equiv.Perm (Fin 5))) (n : ℕ)
    (h : ∀ y ∈ s, y∈alternatingGroup (Fin 5) ∧ orderOf y ∣ n) :
    s.ncard ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard := by
  let f (y : s) : {x : alternatingGroup (Fin 5) // x^n=1} :=
    ⟨⟨y.val,(h y.val y.property).1⟩,Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp (h y.val y.property).2)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ eq =>
    Subtype.ext (congrArg (fun z : {x : alternatingGroup (Fin 5) // x^n=1} => z.val.val) eq))

theorem a5_cycle_bounds (n : ℕ) :
    (3 ∣ n → 20 ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard) ∧
    (5 ∣ n → 24 ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard) ∧
    (3 ∣ n → 5 ∣ n → 44 ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard) := by
  let S (k : ℕ) := {g : Equiv.Perm (Fin 5) | g.cycleType={k}}
  have h3 : (S 3).ncard=20 := (a5_cycle_count 3 (by decide) (by decide)).trans (by decide)
  have h5 : (S 5).ncard=24 := (a5_cycle_count 5 (by decide) (by decide)).trans (by decide)
  have get {k : ℕ} (hk : k=3 ∨ k=5) (d : k ∣ n) (y : Equiv.Perm (Fin 5)) (hy : y∈S k) :
      y∈alternatingGroup (Fin 5) ∧ orderOf y ∣ n := by
    obtain ⟨a,b⟩ := a5_odd_cycle hk y hy
    exact ⟨a,b ▸ d⟩
  refine ⟨fun d => h3 ▸ a5_subset_roots (S 3) n (get (Or.inl rfl) d),
    fun d => h5 ▸ a5_subset_roots (S 5) n (get (Or.inr rfl) d),?_⟩
  intro d3 d5
  have disj : Disjoint (S 3) (S 5) := by
    apply Set.disjoint_left.mpr
    intro p h t
    change p.cycleType={3} at h
    change p.cycleType={5} at t
    simp [h] at t
  have c : (S 3 ∪ S 5).ncard=44 := by rw [Set.ncard_union_eq disj,h3,h5]
  rw [← c]
  apply a5_subset_roots
  intro y h
  exact h.elim (get (Or.inl rfl) d3 y) (get (Or.inr rfl) d5 y)

theorem a5_counts (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card (alternatingGroup (Fin 5))) :
    n ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard ∧
      ({x : alternatingGroup (Fin 5) | x^n=1}.ncard=n →
        ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H=n) := by
  have ord : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  rw [ord] at hd
  have D : (60:ℕ).divisors = {1,2,3,4,5,6,10,12,15,20,30,60} := by decide
  have mem : n∈(60:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
  rw [D] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  obtain ⟨b3,b5,b35⟩ := a5_cycle_bounds n
  have doneStrict (s : n < {x : alternatingGroup (Fin 5) | x^n=1}.ncard) :
      n ≤ {x : alternatingGroup (Fin 5) | x^n=1}.ncard ∧
      ({x : alternatingGroup (Fin 5) | x^n=1}.ncard=n → ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H=n) :=
    ⟨s.le,fun eq => (s.ne eq.symm).elim⟩
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_subgroup_order _ ⊥ Subgroup.card_bot
  · obtain ⟨K,k⟩ := Sylow.exists_subgroup_card_pow_prime (G:=alternatingGroup (Fin 5)) 2 (n:=1) (by rw [ord]; decide)
    exact from_subgroup_order _ K (by simpa using k)
  · exact doneStrict ((by decide : 3 < 20).trans_le (b3 (by decide)))
  · obtain ⟨K,k⟩ := Sylow.exists_subgroup_card_pow_prime (G:=alternatingGroup (Fin 5)) 2 (n:=2) (by rw [ord]; decide)
    exact from_subgroup_order _ K k
  · exact doneStrict ((by decide : 5 < 24).trans_le (b5 (by decide)))
  · exact doneStrict ((by decide : 6 < 20).trans_le (b3 (by decide)))
  · exact doneStrict ((by decide : 10 < 24).trans_le (b5 (by decide)))
  · exact doneStrict ((by decide : 12 < 20).trans_le (b3 (by decide)))
  · exact doneStrict ((by decide : 15 < 24).trans_le (b5 (by decide)))
  · exact doneStrict ((by decide : 20 < 24).trans_le (b5 (by decide)))
  · exact doneStrict ((by decide : 30 < 44).trans_le (b35 (by decide) (by decide)))
  · exact from_subgroup_order _ ⊤ (Subgroup.card_top.trans ord)

theorem subgroup_smaller {G : Type*} [Group G] [Finite G] (M : Subgroup G) (hm : M ≠ ⊤) :
    Nat.card M < Nat.card G := by
  have h := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr (lt_top_iff_ne_top.mpr hm))
  change Nat.card M < Nat.card (⊤ : Subgroup G) at h
  rwa [Subgroup.card_top] at h

/-- These two residual strict inequalities imply both a general lower
bound and the existence of a subgroup when the root count equals the divisor. -/
theorem general_counts (simple : H1) (remaining : H2) (G : Type) [Group G] [Finite G]
    (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G) :
    n ≤ {x : G | x^n=1}.ncard ∧ ({x : G | x^n=1}.ncard=n → ∃ H : Subgroup G, Nat.card H=n) := by
  classical
  generalize hs : Nat.card G = size
  induction size using Nat.strong_induction_on generalizing G n with
  | h size ih =>
    by_cases solv : Group.IsSolvable G
    · let _ : Group.IsSolvable G := solv
      exact solvable_counts G n hn hd
    by_cases alt : Nonempty (alternatingGroup (Fin 5) ≃* G)
    · obtain ⟨e⟩ := alt
      apply counts_transport e n
      apply a5_counts n hn
      rwa [Nat.card_congr e.toEquiv]
    by_cases one : n=1
    · exact from_subgroup_order n ⊥ (by rw [Subgroup.card_bot,one])
    by_cases all : n=Nat.card G
    · exact from_subgroup_order n ⊤ (Subgroup.card_top.trans all.symm)
    by_cases sub : ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M
    · obtain ⟨M,hM,dvd⟩ := sub
      exact subgroup_descent M n (ih (Nat.card M) ((subgroup_smaller M hM).trans_eq hs) M n hn dvd rfl)
    have proper (M : Subgroup G) (hM : M ≠ ⊤) (dvd : n ∣ Nat.card M) : False := sub ⟨M,hM,dvd⟩
    by_cases split : ∃ A B : Subgroup G, A ≠ ⊤ ∧ B ≠ ⊤ ∧ Nonempty ((A × B) ≃* G)
    · obtain ⟨A,B,hA,hB,⟨e⟩⟩ := split
      apply product_counts e n hn hd
      · intro m hm dvd
        exact ih (Nat.card A) ((subgroup_smaller A hA).trans_eq hs) A m hm dvd rfl
      · intro m hm dvd
        exact ih (Nat.card B) ((subgroup_smaller B hB).trans_eq hs) B m hm dvd rfl
    by_cases kernel : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
        ((Nat.card N).Coprime n ∨ ∀ y : N, y^n=1)
    · obtain ⟨N,norm,nbot,either⟩ := kernel
      let _ : N.Normal := norm
      apply kernel_descent N n hn hd either
      intro m hm dvd
      exact ih (Nat.card (G ⧸ N)) ((quotient_smaller N nbot).trans_eq hs) (G ⧸ N) m hm dvd rfl
    have lo : 1 < n := by omega
    have hi : n < Nat.card G := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hd) all
    have strict : n < {x : G | x^n=1}.ncard := by
      by_cases sim : IsSimpleGroup G
      · exact simple G sim alt solv n lo hi hd proper
      apply remaining G sim solv n lo hi hd proper (fun A B hA hB e => split ⟨A,B,hA,hB,e⟩)
      intro A norm nbot
      have fail : ¬((Nat.card A).Coprime n ∨ ∀ y : A, y^n=1) :=
        fun e => kernel ⟨A,norm,nbot,e⟩
      push Not at fail
      refine ⟨?_,fail⟩
      intro ac
      let _ : A.Normal := norm
      let _ : IsMulCommutative A := ac
      exact kernel (abelian_normal_kernel A nbot n)
    exact ⟨strict.le,fun eq => (strict.ne eq.symm).elim⟩

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2.H2 := by
  intro simple remaining G _ _ n _ hn hd count
  have divides : n ∣ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨H,hH⟩ := (general_counts simple remaining G n hn divides).2 count
  exact ⟨H,subgroup_equals_roots n count H hH⟩

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1
