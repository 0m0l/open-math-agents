import FormalConjectures.GreensOpenProblems.«100»

/-! Permutation matrices embed `Sym(n)` into `U(n)` with Hilbert-Schmidt distance matching Hamming distance. -/

namespace OMA.G100

private def pm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if σ j = i then 1 else 0

private def pu {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨pm σ, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, pm]
    rw [Finset.sum_eq_single (σ j)]
    · by_cases h : i = j <;> simp [h, σ.injective.eq_iff, Matrix.one_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · simp⟩

private lemma pu_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : pu (σ * τ) = pu σ * pu τ := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change pm (σ * τ) i j = (pm σ * pm τ) i j
  simp only [pm, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [if_true, mul_one]; congr
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private lemma pu_one {n : ℕ} : pu (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext (Matrix.ext fun i j => by simp [pu, pm, Matrix.one_apply, eq_comm])

private lemma sum_norm_sq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, ‖pm σ i j - pm τ i j‖ ^ 2 = 2 * (hammingDist (⇑σ) (⇑τ) : ℝ) := by
  have hd : (hammingDist (⇑σ) (⇑τ) : ℝ) = ∑ j, if σ j ≠ τ j then (1 : ℝ) else 0 := by
    unfold hammingDist; rw [Finset.sum_boole]
  rw [Finset.sum_comm, hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j = τ j
  · simp [pm, h]
  · have ht : ∀ i, ‖pm σ i j - pm τ i j‖ ^ 2 =
        (if σ j = i then (1 : ℝ) else 0) + (if τ j = i then 1 else 0) := fun i => by
      by_cases h1 : σ j = i <;> by_cases h2 : τ j = i <;> simp_all [pm]
    simp [ht, Finset.sum_add_distrib, h]; norm_num

end OMA.G100

open OMA.G100 Green100 in
theorem OMA.solution : type_of% @Green100.green_100.variants.sofic_isHyperlinear := by
  intro G _ hG F ε hε
  obtain ⟨n, θ, h1, h2, h3⟩ := hG F (ε ^ 2 / 2) (by positivity)
  have hd (σ τ : Equiv.Perm (Fin n)) :
      hsDist (pu σ) (pu τ) = Real.sqrt (2 * hammingDistNorm σ τ) := by
    simp [hsDist, hammingDistNorm, pu, sum_norm_sq, mul_div_assoc]
  refine ⟨n, fun g => pu (θ g),
    fun g hg h hh hgh => by rw [← pu_mul, hd, Real.sqrt_lt' hε]; linarith [h1 g hg h hh hgh],
    fun h1F => by rw [← pu_one, hd, Real.sqrt_lt' hε]; linarith [h2 h1F],
    fun x hx y hy hxy => by rw [hd, Real.le_sqrt' (by norm_num)]; linarith [h3 x hx y hy hxy]⟩
