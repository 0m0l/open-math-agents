import OMAStatements.S_mo_40802
open OMA.S_mo_40802 Matrix

private lemma g {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v u : n → R)
    (hv : A.mulVec v = 0) (hu : vecMul u A = 0) (huv : u ⬝ᵥ v = 1)
    (hdet : IsUnit (A + vecMulVec v u).det) :
    IsGroupInverse A ((A + vecMulVec v u)⁻¹ - vecMulVec v u) ∧
    ∀ Y, IsGroupInverse A Y → Y = (A + vecMulVec v u)⁻¹ - vecMulVec v u := by
  set E := vecMulVec v u
  set B := A + E
  set X := B⁻¹ - E
  have hAE : A * E = 0 := by rw [mul_vecMulVec, hv]; ext; simp
  have hEA : E * A = 0 := by rw [vecMulVec_mul, hu]; ext; simp
  have hEE : E * E = E := by
    ext i j
    simp only [E, mul_apply, vecMulVec_apply]
    have : ∑ k, v i * u k * (v k * u j) = v i * (∑ k, u k * v k) * u j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, show ∑ k, u k * v k = 1 from huv, mul_one]
  have h1 := mul_nonsing_inv B hdet
  have h2 := nonsing_inv_mul B hdet
  have hBE : B * E = E := by simp [B, add_mul, hAE, hEE]
  have hEB : E * B = E := by simp [B, mul_add, hEA, hEE]
  have hB'E : B⁻¹ * E = E := by rw [← hBE, ← mul_assoc, h2, one_mul, hBE]
  have hEB' : E * B⁻¹ = E := by rw [← hEB, mul_assoc, h1, mul_one, hEB]
  have hA : A = B - E := by simp [B]
  have hAX : A * X = 1 - E := by rw [hA]; simp [X, sub_mul, mul_sub, h1, hBE, hEB', hEE]
  have hXA : X * A = 1 - E := by rw [hA]; simp [X, sub_mul, mul_sub, h2, hB'E, hEB, hEE]
  have hAXA : A * X * A = A := by simp [hAX, sub_mul, hEA]
  have hXAX : X * A * X = X := by rw [mul_assoc, hAX]; simp [X, mul_sub, sub_mul, hB'E, hEE]
  have hC : A * X = X * A := hAX.trans hXA.symm
  refine ⟨⟨hAXA, hXAX, hC⟩, fun Y ⟨hAYA, hYAY, hAY⟩ => ?_⟩
  have h : A * X = A * Y := by
    rw [← hAYA, hAY, mul_assoc, mul_assoc, hC, ← mul_assoc A, hAXA, ← hAY, hAYA]
  calc Y = Y * A * Y := hYAY.symm
    _ = A * X * Y := by rw [← hAY, h]
    _ = X * (A * Y) := by rw [hC, mul_assoc]
    _ = X * (A * X) := by rw [← h]
    _ = X := by rw [← mul_assoc, hXAX]

private lemma d {n K : Type} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (v u : n → K)
    (hker : ∀ x, A.mulVec x = 0 → ∃ c : K, x = c • v)
    (hu : vecMul u A = 0) (huv : u ⬝ᵥ v = 1) :
    IsUnit (A + vecMulVec v u).det := by
  rw [isUnit_iff_ne_zero]; intro h0
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr h0
  simp only [add_mulVec, vecMulVec_mulVec] at hx
  have hux : u ⬝ᵥ x = 0 := by
    have := congr_arg (u ⬝ᵥ ·) hx
    simpa [dotProduct_mulVec, hu, huv] using this
  simp [hux] at hx
  obtain ⟨c, rfl⟩ := hker x hx
  simp [huv] at hux
  simp [hux] at hx0

theorem OMA.solution : type_of% @OMA.S_mo_40802.main :=
  ⟨fun _ _ _ _ _ => g,
   fun _ _ _ _ _ A v u _ => d A v u,
   fun _ P lam v u hv hu huv hker => by
     have hAv : (lam • (1 : Matrix _ _ ℝ) - P).mulVec v = 0 := by simp [sub_mulVec, smul_mulVec, one_mulVec, hv]
     have huA : vecMul u (lam • 1 - P) = 0 := by simp [vecMul_sub, vecMul_smul, vecMul_one, hu]
     have hk : ∀ x, (lam • (1 : Matrix _ _ ℝ) - P).mulVec x = 0 → ∃ c : ℝ, x = c • v :=
       fun x hx => hker x (by simpa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm] using hx)
     have hd := d _ _ _ hk huA huv
     exact ⟨hd, g _ _ _ hAv huA huv hd⟩⟩
