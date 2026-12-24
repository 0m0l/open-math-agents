import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1
import Mathlib

/-!
# Class sizes divisible by the square of a prime in almost simple groups

Let `A` have a nonabelian simple normal subgroup `T` with trivial centralizer, and let `p ≥ 5` be
a prime divisor of `|T|` with `p ^ 2 ∣ |A|`. We want a class size of `A` divisible by `p ^ 2`.
This file reduces the claim to two statements on simple groups.

* `H1`: if `p` divides `|S|` exactly once, then automorphisms of `S` of order `p` are inner.
* `H2`: the claim for simple groups that are not alternating, have order divisible by `p ^ 2` and
  have two subgroups of order `p` that are not conjugate.

Both are consequences of the classification of finite simple groups. `H2` also follows from the
existence of blocks of defect zero, see A. Granville and K. Ono, Defect zero p-blocks for finite
simple groups, Trans. Amer. Math. Soc. 348 (1996), 331-347.

What is proved here:

* `commutes_of_class`: if no class size is divisible by `p ^ 2`, then every element commutes with
  an element of order `p`.
* `central_of_one_class`: if in addition all subgroups of order `p` are conjugate, then the
  elements of order `p` are central, because a finite group is not covered by the conjugates of a
  proper subgroup.
* `alternating_class`: the claim for the alternating groups, by a cycle of odd length `m` or
  `m - 1`.
* `main`: the passage from the almost simple group to its socle.

Credit: @bigdegenenergy
-/

open Subgroup OMA.R_mo_209953_R1_H1_R1_H2_R1

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H1_R1

/-- If every element commutes with an element of order `p`, and all subgroups of order `p` are
conjugate, then the elements of order `p` are central. -/
theorem central_of_one_class {G : Type} [Group G] [Finite G] {p : ℕ}
    (hcov : ∀ x : G, ∃ y : G, orderOf y = p ∧ y * x = x * y)
    (hconj : ∀ y z : G, orderOf y = p → orderOf z = p → ∃ g : G, g * y * g⁻¹ ∈ zpowers z)
    (z : G) (hz : orderOf z = p) : z ∈ center G := by
  have htop : centralizer {z} = ⊤ := by
    apply OMA.R_mo_209953_R1_H1_R1.eq_top_of_conjugates_cover
    intro x
    obtain ⟨y, hy, hyx⟩ := hcov x
    obtain ⟨g, hg⟩ := hconj y z hy hz
    refine ⟨g, ?_⟩
    have ho : orderOf (g * y * g⁻¹) = p := by
      rw [← hy]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective y
    have heq : zpowers (g * y * g⁻¹) = zpowers z := by
      apply Subgroup.eq_of_le_of_card_ge (zpowers_le_of_mem hg)
      rw [Nat.card_zpowers, Nat.card_zpowers, ho, hz]
    have hzm : z ∈ zpowers (g * y * g⁻¹) := heq ▸ mem_zpowers z
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzm
    have hcomm : Commute (g * y * g⁻¹) (g * x * g⁻¹) := by
      change g * y * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * y * g⁻¹)
      calc g * y * g⁻¹ * (g * x * g⁻¹) = g * (y * x) * g⁻¹ := by group
        _ = g * (x * y) * g⁻¹ := by rw [hyx]
        _ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have h := hcomm.zpow_left k
    rw [hk] at h
    exact h.eq.symm
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ centralizer {z} := htop ▸ Subgroup.mem_top g
  exact Subgroup.mem_centralizer_singleton_iff.mp hg

/-- If `p ^ 2` divides the group order but not the class size of `x`, then `x` commutes with an
element of order `p`. -/
theorem commutes_of_class {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : p ^ 2 ∣ Nat.card G) (x : G) (hx : ¬ p ^ 2 ∣ (conjugatesOf x).ncard) :
    ∃ y : G, orderOf y = p ∧ y * x = x * y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ Nat.card (centralizer {x}) := by
    by_contra h
    apply hx
    rw [← class_mul_centralizer x] at hG
    exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)).dvd_of_dvd_mul_right
      hG
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hd
  refine ⟨y, by rw [Subgroup.orderOf_coe]; exact hy, ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp y.2

/-- A group whose order is divisible by `p` exactly once has one class of subgroups of order `p`. -/
theorem conj_of_sylow_prime {T : Type} [Group T] [Finite T] {p : ℕ} (hp : p.Prime)
    (hT : p ∣ Nat.card T) (hT2 : ¬ p ^ 2 ∣ Nat.card T) (y z : T) (hy : orderOf y = p)
    (hz : orderOf z = p) : ∃ g : T, g * y * g⁻¹ ∈ zpowers z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf : (Nat.card T).factorization p = 1 := by
    apply le_antisymm
    · by_contra! h
      exact hT2 ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
    · exact hp.factorization_pos_of_dvd Nat.card_pos.ne' hT
  let P : Sylow p T := Sylow.ofCard (zpowers y) (by rw [Nat.card_zpowers, hy, hf, pow_one])
  let Q : Sylow p T := Sylow.ofCard (zpowers z) (by rw [Nat.card_zpowers, hz, hf, pow_one])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq T P Q
  refine ⟨g, ?_⟩
  have h1 : y ∈ P := (mem_zpowers y : y ∈ zpowers y)
  have h2 : g * y * g⁻¹ ∈ g • P :=
    Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) (P : Subgroup T) h1
  rw [hg] at h2
  exact h2

/-- For a prime `p ≥ 5` with `p ^ 2` dividing the order of an alternating group, the class of a
cycle of odd length `m` or `m - 1` has size divisible by `p ^ 2`. -/
theorem alternating_class {m p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ^ 2 ∣ Nat.card (alternatingGroup (Fin m))) :
    ∃ x : alternatingGroup (Fin m), p ^ 2 ∣ (conjugatesOf x).ncard := by
  classical
  have hdvd : Nat.card (alternatingGroup (Fin m)) ∣ m.factorial := by
    have := (alternatingGroup (Fin m)).card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hm : 2 * p ≤ m := by
    by_contra! h
    rcases Nat.lt_or_ge m p with h1 | h1
    · have h2 : p ∣ m.factorial := (dvd_pow_self p two_ne_zero).trans (hd.trans hdvd)
      have := hp.dvd_factorial.mp h2
      omega
    · exact sq_not_dvd_factorial hp h1 h (hd.trans hdvd)
  have hsq : ∀ k, 2 * p ≤ k → p ^ 2 ∣ k.factorial := by
    intro k hk
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial hk)
    rw [two_mul, pow_two]
    exact (mul_dvd_mul (Nat.dvd_factorial hp.pos le_rfl) (Nat.dvd_factorial hp.pos le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add p p)
  obtain ⟨l, N, hl, hodd, hlm, hlN, hN⟩ : ∃ l N : ℕ, 2 ≤ l ∧ Odd l ∧ (l = m ∨ l + 1 = m) ∧
      l * N = m.factorial ∧ p ^ 2 ∣ N := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨c, hc⟩ := he
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      refine ⟨k + 1, (k + 2) * k.factorial, by omega, ⟨c - 1, by omega⟩, Or.inr rfl, ?_, ?_⟩
      · rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      · rcases hm.eq_or_lt with h | h
        · rw [← h, pow_two]
          exact mul_dvd_mul (dvd_mul_left p 2) (Nat.dvd_factorial hp.pos (by omega))
        · exact (hsq k (by omega)).mul_left _
    · obtain ⟨c, hc⟩ := ho
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ⟨k + 1, k.factorial, by omega, ⟨c, hc⟩, Or.inl rfl, (Nat.factorial_succ k).symm,
        hsq k (by omega)⟩
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin m) (m := {l})).mpr (by
    simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.mem_singleton, forall_eq]
    omega)
  have hsign : g ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simp only [Multiset.sum_singleton, Multiset.card_singleton]
    exact (hodd.add_odd odd_one).neg_one_pow
  have hcg : Nat.card (centralizer {g}) = l := by
    rw [Equiv.Perm.nat_card_centralizer, hg]
    have : (m - l).factorial = 1 := by
      rcases hlm with h | h
      · rw [h, Nat.sub_self]; rfl
      · rw [← h, Nat.add_sub_cancel_left]; rfl
    simp [this]
  let x : alternatingGroup (Fin m) := ⟨g, hsign⟩
  refine ⟨x, ?_⟩
  have hcx : Nat.card (centralizer {x}) ∣ l := by
    rw [← hcg, ← cent_sub]
    exact Subgroup.card_comap_dvd_of_injective _ _ (Subgroup.subtype_injective _)
  obtain ⟨c, hc⟩ := hcx
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin m)
  rw [Nat.card_perm, Nat.card_fin, ← hlN, ← class_mul_centralizer x] at h2
  have hpos : 0 < Nat.card (centralizer {x}) := Nat.card_pos
  have h3 : 2 * (conjugatesOf x).ncard = c * N := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 2 * (conjugatesOf x).ncard * Nat.card (centralizer {x})
        = l * N := by rw [← h2]; ring
      _ = c * N * Nat.card (centralizer {x}) := by
          conv_lhs => rw [hc]
          ring
  have h4 : p ^ 2 ∣ 2 * (conjugatesOf x).ncard := h3 ▸ hN.mul_left c
  refine (Nat.Coprime.pow_left 2 ?_).dvd_of_dvd_mul_left h4
  exact (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)

/-- **Outer automorphisms.** Let `S` be a nonabelian finite simple group whose order is divisible
by the prime `p ≥ 5` exactly once, such that each element of `S` is fixed by some automorphism of
order `p`. Then every automorphism of `S` of order `p` is inner. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → p ∣ Nat.card S → ¬ p ^ 2 ∣ Nat.card S →
      (∀ s : S, ∃ b : MulAut S, orderOf b = p ∧ b s = s) →
        ∀ a : MulAut S, orderOf a = p → ∃ s : S, MulAut.conj s = a

/-- **Simple groups.** Let `S` be a nonabelian finite simple group that is not alternating, let
`p ≥ 5` be a prime with `p ^ 2 ∣ |S|`, and let `S` have two subgroups of order `p` that are not
conjugate. Then some class size of `S` is divisible by `p ^ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → (∀ m : ℕ, IsEmpty (S ≃* alternatingGroup (Fin m))) →
      p ^ 2 ∣ Nat.card S →
        (∃ a b : S, orderOf a = p ∧ orderOf b = p ∧ ∀ g : S, g * a * g⁻¹ ∉ zpowers b) →
          ∃ s : S, p ^ 2 ∣ (conjugatesOf s).ncard

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hp hp5 A _ _ T hT hS hnc hcent hpT hpA
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hno
  have hcov : ∀ x : A, ∃ y : A, orderOf y = p ∧ y * x = x * y :=
    fun x => commutes_of_class hp hpA x (hno x)
  have hnoT : ∀ t : T, ¬ p ^ 2 ∣ (conjugatesOf t).ncard := fun t h =>
    hno t (h.trans (section_class_dvd T hT.isSubnormal T (MonoidHom.id T)
      Function.surjective_id t))
  by_cases hT2 : p ^ 2 ∣ Nat.card T
  · have hna : ∀ m : ℕ, IsEmpty (T ≃* alternatingGroup (Fin m)) := by
      intro m
      refine ⟨fun e => ?_⟩
      obtain ⟨x, hx⟩ := alternating_class (m := m) hp hp5 (Nat.card_congr e.toEquiv ▸ hT2)
      apply hnoT (e.symm x)
      have := section_class_dvd (⊤ : Subgroup T) Subgroup.IsSubnormal.top
        (alternatingGroup (Fin m)) (e.toMonoidHom.comp (Subgroup.subtype ⊤))
        (fun y => ⟨⟨e.symm y, Subgroup.mem_top _⟩, by simp⟩) ⟨e.symm x, Subgroup.mem_top _⟩
      refine hx.trans ?_
      simpa using this
    have hncl : ∃ a b : T, orderOf a = p ∧ orderOf b = p ∧ ∀ g : T, g * a * g⁻¹ ∉ zpowers b := by
      by_contra! hall
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpT
      have hzc := central_of_one_class (fun x => commutes_of_class hp hT2 x (hnoT x))
        (fun a b ha hb => hall a b ha hb) z hz
      rcases (inferInstance : (center T).Normal).eq_bot_or_eq_top with hb | ht
      · rw [hb, Subgroup.mem_bot] at hzc
        rw [hzc, orderOf_one] at hz
        exact hp.one_lt.ne hz
      · apply hnc
        refine ⟨⟨fun a b => ?_⟩⟩
        exact (Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b : b ∈ center T) a)
    obtain ⟨s, hs⟩ := h2 p hp hp5 T hnc hna hT2 hncl
    exact hnoT s hs
  · -- the kernel of the action on `T` is trivial
    have hinj : Function.Injective (MulAut.conjNormal : A →* MulAut T) := by
      rw [injective_iff_map_eq_one]
      intro a ha
      have : a ∈ centralizer (T : Set A) := by
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        have h := congrArg Subtype.val (DFunLike.congr_fun ha (⟨t, ht⟩ : T))
        rw [MulAut.conjNormal_apply] at h
        change a * t * a⁻¹ = t at h
        exact (mul_inv_eq_iff_eq_mul.mp h).symm
      rwa [hcent, Subgroup.mem_bot] at this
    have hord : ∀ a : A, orderOf (MulAut.conjNormal a : MulAut T) = orderOf a :=
      fun a => orderOf_injective _ hinj a
    have hfix : ∀ t : T, ∃ b : MulAut T, orderOf b = p ∧ b t = t := by
      intro t
      obtain ⟨y, hy, hyt⟩ := hcov t
      refine ⟨MulAut.conjNormal y, (hord y).trans hy, Subtype.ext ?_⟩
      rw [MulAut.conjNormal_apply, hyt, mul_inv_cancel_right]
    have hinner := h1 p hp hp5 T hnc hpT hT2 hfix
    -- all elements of order `p` lie in `T`
    have hmem : ∀ a : A, orderOf a = p → a ∈ T := by
      intro a ha
      obtain ⟨s, hs⟩ := hinner (MulAut.conjNormal a) ((hord a).trans ha)
      rw [← MulAut.conjNormal_val] at hs
      rw [← hinj hs]
      exact s.2
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpT
    have hz' : orderOf (z : A) = p := by rw [Subgroup.orderOf_coe]; exact hz
    have hzc := central_of_one_class hcov (by
      intro a b ha hb
      obtain ⟨g, hg⟩ := conj_of_sylow_prime hp hpT hT2 ⟨a, hmem a ha⟩ ⟨b, hmem b hb⟩
        (by rw [← Subgroup.orderOf_coe]; exact ha) (by rw [← Subgroup.orderOf_coe]; exact hb)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine ⟨g, Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩⟩
      simpa using congrArg Subtype.val hk) (z : A) hz'
    have : (z : A) ∈ centralizer (T : Set A) := Subgroup.center_le_centralizer _ hzc
    rw [hcent, Subgroup.mem_bot] at this
    rw [this, orderOf_one] at hz'
    exact hp.one_lt.ne hz'

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H1_R1
