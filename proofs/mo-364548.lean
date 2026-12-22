import OMAStatements.S_mo_364548

open OMA.S_mo_364548
open scoped BigOperators

namespace OMA.P_mo_364548

private theorem trace_zero_of_involution {d : ℕ} (u z : End d)
    (hu : u * u = 1) (hz : u * z = -(z * u)) :
    Matrix.trace z = 0 := by
  have h : Matrix.trace z = -Matrix.trace z := calc
    _ = Matrix.trace ((z * u) * u) := by rw [mul_assoc, hu, mul_one]
    _ = Matrix.trace (u * (z * u)) := Matrix.trace_mul_comm _ _
    _ = -Matrix.trace z := by
      rw [← mul_assoc, hz, neg_mul, mul_assoc, hu, mul_one, Matrix.trace_neg]
  linear_combination (1 / 2 : ℂ) * h

private theorem lower_blade {n d : ℕ} (c : Fin n → End d) (g b : End d)
    (hgrade : g * g = 1)
    (hsq : ∀ j, c j * c j = -1)
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (hodd : ∀ j, g * c j = -(c j * g))
    (hb : ∀ j, c j * b = (g * b * g) * c j)
    (s : Finset (Fin n)) (j : Fin n) (hj : j ∉ s) :
    supertrace g (blade c s * b) = 0 := by
  let u := g * c j
  have hrev : ∀ i, c i * g = -(g * c i) := by
    intro i
    rw [hodd, neg_neg]
  have hu : u * u = 1 := calc
    _ = g * (c j * g) * c j := by dsimp [u]; simp only [mul_assoc]
    _ = -((g * g) * (c j * c j)) := by rw [hrev]; noncomm_ring
    _ = 1 := by rw [hgrade, hsq, one_mul, neg_neg]
  have hug : u * g = -(g * u) := by
    dsimp [u]
    rw [mul_assoc, hrev, mul_neg]
  have hub : Commute u b := by
    show (g * c j) * b = b * (g * c j)
    calc
      _ = g * ((g * b * g) * c j) := by rw [mul_assoc, hb]
      _ = (g * g) * (b * (g * c j)) := by simp only [mul_assoc]
      _ = _ := by rw [hgrade, one_mul]
  have huw : Commute u (blade c s) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hji : j ≠ i := fun h => hj (h ▸ (Finset.mem_sort _).mp hi)
    show (g * c j) * c i = c i * (g * c j)
    calc
      _ = g * (-(c i * c j)) := by rw [mul_assoc, hanti j i hji]
      _ = -(g * c i) * c j := by rw [mul_neg, ← mul_assoc, neg_mul]
      _ = _ := by rw [hodd, neg_neg, mul_assoc]
  have hux : Commute u (blade c s * b) := huw.mul_right hub
  unfold supertrace
  apply trace_zero_of_involution u _ hu
  calc
    _ = (u * g) * (blade c s * b) := (mul_assoc _ _ _).symm
    _ = -((g * u) * (blade c s * b)) := by rw [hug, neg_mul]
    _ = -((g * (blade c s * b)) * u) := by
      rw [mul_assoc g u, hux.eq, ← mul_assoc]

private theorem normalization (m : ℕ) :
    (-2 * Complex.I) ^ m * (2 : ℂ)⁻¹ ^ m * Complex.I ^ m = 1 := by
  have h : (-2 * Complex.I) * (2 : ℂ)⁻¹ * Complex.I = 1 := by
    calc
      _ = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq, neg_neg]
  rw [← mul_pow, ← mul_pow, h, one_pow]

theorem formula : type_of% @OMA.S_mo_364548.main := by
  intro m d c g b hgrade hsq hanti hodd hb a
  have hsum :
      supertrace g (cliffordAction c a * b) =
        a Finset.univ * supertrace g (blade c Finset.univ * b) := by
    simp only [supertrace, cliffordAction, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    apply Finset.sum_eq_single Finset.univ
    · intro s _ hs
      obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
        by_contra! h
        exact hs (Finset.eq_univ_of_forall h)
      change a s * supertrace g (blade c s * b) = 0
      rw [lower_blade c g b hgrade hsq hanti hodd hb s j hj, mul_zero]
    · simp
  rw [hsum]
  simp only [berezin, relativeSupertrace, chirality, supertrace, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  calc
    _ = ((-2 * Complex.I) ^ m * (2 : ℂ)⁻¹ ^ m * Complex.I ^ m) *
          (a Finset.univ * Matrix.trace (g * (blade c Finset.univ * b))) := by
      rw [normalization, one_mul]
    _ = _ := by ring

end OMA.P_mo_364548

theorem OMA.solution : type_of% @OMA.S_mo_364548.main :=
  OMA.P_mo_364548.formula
