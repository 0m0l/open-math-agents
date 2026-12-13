import OMAStatements.S_mo_344563
import Mathlib

open OMA.S_mo_344563 Polynomial

theorem OMA.mo344563_coeff1_mul (p q : ℂ[X]) (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) :
    (p * q).coeff 1 = 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [hp, hq]

noncomputable def OMA.mo344563_S : Subalgebra ℂ ℂ[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := fun {p q} hp hq => OMA.mo344563_coeff1_mul p q hp hq
  add_mem' := fun {p q} hp hq => by simp only [Set.mem_setOf_eq, coeff_add] at *; simp [hp, hq]
  algebraMap_mem' := fun c => by simp [Polynomial.algebraMap_apply, coeff_C]

theorem OMA.mo344563_mem (p : ℂ[X]) :
    p ∈ imageRing (X ^ 2) (X ^ 4) (X ^ 3) ↔ p.coeff 1 = 0 := by
  constructor
  · intro hp
    have hle : imageRing (X ^ 2 : ℂ[X]) (X ^ 4) (X ^ 3) ≤ OMA.mo344563_S := by
      apply Algebra.adjoin_le
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> simp [OMA.mo344563_S, coeff_X_pow]
    exact hle hp
  · intro hp
    have h2 : (X ^ 2 : ℂ[X]) ∈ imageRing (X ^ 2) (X ^ 4) (X ^ 3) :=
      Algebra.subset_adjoin (by simp)
    have h3 : (X ^ 3 : ℂ[X]) ∈ imageRing (X ^ 2) (X ^ 4) (X ^ 3) :=
      Algebra.subset_adjoin (by simp)
    have hmon : ∀ n : ℕ, n ≠ 1 → (X ^ n : ℂ[X]) ∈ imageRing (X ^ 2) (X ^ 4) (X ^ 3) := by
      intro n hn
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, ← two_mul, pow_mul]
        exact Subalgebra.pow_mem _ h2 m
      · have hm1 : 1 ≤ m := by omega
        rw [show n = 3 + 2 * (m - 1) by omega, pow_add, pow_mul]
        exact Subalgebra.mul_mem _ h3 (Subalgebra.pow_mem _ h2 _)
    rw [p.as_sum_support_C_mul_X_pow]
    apply Subalgebra.sum_mem
    intro n _
    by_cases hn : n = 1
    · subst hn; rw [hp, C_0, zero_mul]; exact Subalgebra.zero_mem _
    · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hmon n hn)

theorem OMA.mo344563_arc (x y z : ℂ[X]) (hxyz : x * y = z ^ 2) (hx : x.coeff 0 = 0)
    (hy : y.coeff 0 = 0) (hz : z.coeff 0 = 0) (hx0 : x ≠ 0) : arc x y z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Polynomial.coe_mul, ← Polynomial.coe_pow, hxyz]
  · rw [Polynomial.constantCoeff_coe, hx]
  · rw [Polynomial.constantCoeff_coe, hy]
  · rw [Polynomial.constantCoeff_coe, hz]
  · intro h
    apply hx0
    exact Polynomial.coe_eq_zero_iff.mp h

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  have htop : imageRing (X : ℂ[X]) X X = ⊤ := by
    unfold imageRing
    rw [Set.insert_eq_of_mem (by simp), Set.pair_eq_singleton]
    exact Polynomial.adjoin_X
  let A := imageRing (X ^ 2 : ℂ[X]) (X ^ 4) (X ^ 3)
  refine ⟨X, X, X, X ^ 2, X ^ 4, X ^ 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.mo344563_arc _ _ _ (by ring) (by simp) (by simp) (by simp) X_ne_zero
  · exact OMA.mo344563_arc _ _ _ (by ring) (by simp [coeff_X_pow]) (by simp [coeff_X_pow])
      (by simp [coeff_X_pow]) (pow_ne_zero _ X_ne_zero)
  · refine ⟨inferInstance, fun p => ?_, fun p => ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩⟩
    · have : p ∈ imageRing (X : ℂ[X]) X X := by rw [htop]; trivial
      exact isIntegral_algebraMap (x := (⟨p, this⟩ : imageRing (X : ℂ[X]) X X))
    · rw [htop, one_mul]; trivial
  · have hX : IsIntegral A (X : ℂ[X]) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨X ^ 2, (OMA.mo344563_mem _).2 (by simp [coeff_X_pow])⟩,
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr rfl
    refine ⟨inferInstance, fun p => ?_, fun p => ⟨X ^ 2, (OMA.mo344563_mem _).2 (by simp [coeff_X_pow]),
      pow_ne_zero _ X_ne_zero, ?_⟩⟩
    · have ha : p - C (p.coeff 1) * X ∈ A := (OMA.mo344563_mem _).2 (by simp [coeff_C_mul])
      have hc : C (p.coeff 1) ∈ A := Subalgebra.algebraMap_mem _ _
      have : p = algebraMap A ℂ[X] ⟨p - C (p.coeff 1) * X, ha⟩ +
          algebraMap A ℂ[X] ⟨C (p.coeff 1), hc⟩ * X := by
        show p = (p - C (p.coeff 1) * X) + C (p.coeff 1) * X
        ring
      rw [this]
      exact IsIntegral.add isIntegral_algebraMap (IsIntegral.mul isIntegral_algebraMap hX)
    · apply (OMA.mo344563_mem _).2
      rw [coeff_X_pow_mul']
      simp
  · unfold delta
    rw [htop, Algebra.top_toSubmodule]
    exact Module.finrank_zero_of_subsingleton (R := ℂ) (M := ℂ[X] ⧸ (⊤ : Submodule ℂ ℂ[X]))
  · unfold delta
    have hker : A.toSubmodule = LinearMap.ker (Polynomial.lcoeff ℂ 1) := by
      ext p
      rw [LinearMap.mem_ker, Polynomial.lcoeff_apply, ← OMA.mo344563_mem]
      rfl
    have hsurj : Function.Surjective (Polynomial.lcoeff ℂ 1) := fun c =>
      ⟨C c * X, by simp [coeff_C_mul]⟩
    rw [(Submodule.quotEquivOfEq _ _ hker).finrank_eq,
      (LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq, Module.finrank_self]
