import OMAStatements.S_mo_270375
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open OMA.S_mo_270375 Matrix

private lemma map_sum_anti {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ))
    (hadd : ∀ u v, g (u + v) = g u + g v) (hzero : g 0 = 0)
    {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℂ) :
    g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]

theorem OMA.solution : type_of% @OMA.S_mo_270375.main := by
  intro n g hadd hsmul hinner
  have hzero : g 0 = 0 := by
    have h := hsmul 0 0
    simpa using h
  let U : Matrix (Fin n) (Fin n) ℂ := fun i j => g (Pi.single j (1 : ℂ)) i
  have hrep : ∀ v : Fin n → ℂ, g v = U *ᵥ (star v) := by
    intro v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum_anti g hadd hzero]
    ext i
    simp only [Finset.sum_apply, hsmul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Pi.star_apply, U]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hUhU : Uᴴ * U = 1 := by
    ext j k
    have hjk : hermInner (g (Pi.single j (1 : ℂ))) (g (Pi.single k (1 : ℂ))) =
        hermInner (Pi.single k (1 : ℂ)) (Pi.single j (1 : ℂ)) :=
      hinner _ _
    simp only [Matrix.one_apply, U]
    change hermInner (g (Pi.single j (1 : ℂ))) (g (Pi.single k (1 : ℂ))) = if j = k then 1 else 0
    rw [hjk]
    simp only [hermInner, Pi.single_apply]
    by_cases h : j = k
    · subst h
      simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hik : i = k
      · subst hik
        simp [Ne.symm h]
      · simp [hik]
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hUhU
  have huniq : ∀ U' : Matrix (Fin n) (Fin n) ℂ, (∀ v, g v = U' *ᵥ (star v)) → U' = U := by
    intro U' hU'
    ext i j
    have h1 := congrFun (hU' (Pi.single j (1 : ℂ))) i
    have hstar : star (Pi.single j (1 : ℂ) : Fin n → ℂ) = Pi.single j (1 : ℂ) := by
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [hstar] at h1
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1.symm
  refine ⟨⟨U, ⟨hUhU, hUUh, hrep⟩, fun U' ⟨_, _, hU'⟩ => huniq U' hU'⟩, ?_⟩
  intro hg2
  have horth : ∀ v, hermInner v (g v) = 0 := by
    intro v
    have h1 : hermInner (g (g v)) (g v) = hermInner v (g v) := hinner (g v) v
    rw [hg2 v] at h1
    have hneg : hermInner (-v) (g v) = -hermInner v (g v) := by
      simp [hermInner, Finset.sum_neg_distrib]
    rw [hneg] at h1
    have h2 : (2 : ℂ) * hermInner v (g v) = 0 := by
      calc
        (2 : ℂ) * hermInner v (g v) = hermInner v (g v) + hermInner v (g v) := by ring
        _ = hermInner v (g v) + (-hermInner v (g v)) := by rw [h1]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hUskew : Uᵀ = -U := by
    have hUUstar : U * U.map star = -1 := by
      ext i j
      have h1 := congrFun (hg2 (Pi.single j (1 : ℂ))) i
      rw [hrep (g (Pi.single j (1 : ℂ))), hrep (Pi.single j (1 : ℂ))] at h1
      have hstar : star (Pi.single j (1 : ℂ) : Fin n → ℂ) = Pi.single j (1 : ℂ) := by
        ext k
        by_cases hk : k = j <;> simp [hk]
      rw [hstar] at h1
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply,
        Pi.neg_apply, Pi.single_apply, mulVec, dotProduct, Pi.star_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 ⊢
      exact h1
    have h2 : U.map star = -Uᴴ := by
      calc
        U.map star = 1 * U.map star := (Matrix.one_mul _).symm
        _ = (Uᴴ * U) * U.map star := by rw [hUhU]
        _ = Uᴴ * (U * U.map star) := Matrix.mul_assoc _ _ _
        _ = Uᴴ * (-1) := by rw [hUUstar]
        _ = -Uᴴ := by simp
    ext i j
    have h3 := congrArg star (congrFun (congrFun h2 j) i)
    simp only [Matrix.map_apply, star_star, Matrix.neg_apply, Matrix.conjTranspose_apply,
      star_neg, Matrix.transpose_apply] at h3 ⊢
    exact h3
  refine ⟨horth, fun U' hU' => by rw [huniq U' hU']; exact hUskew, ?_⟩
  have hdet_ne : U.det ≠ 0 := by
    intro h0
    have h1 : (Uᴴ * U).det = 1 := by rw [hUhU, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdet_eq : U.det = (-1 : ℂ) ^ n * U.det := by
    calc
      U.det = Uᵀ.det := (Matrix.det_transpose U).symm
      _ = (-U).det := by rw [hUskew]
      _ = (-1 : ℂ) ^ n * U.det := by simp [Matrix.det_neg]
  have hpow : (-1 : ℂ) ^ n = 1 := by
    have hmul : (-1 : ℂ) ^ n * U.det = 1 * U.det := by rw [one_mul]; exact hdet_eq.symm
    exact mul_right_cancel₀ hdet_ne hmul
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hpow
  have h2 : (2 : ℂ) = 0 := by
    calc
      (2 : ℂ) = 1 - (-1 : ℂ) := by norm_num
      _ = 1 - 1 := by rw [hpow]
      _ = 0 := sub_self 1
  exact two_ne_zero h2
