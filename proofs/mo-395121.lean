import OMAStatements.S_mo_395121
import Mathlib

namespace W395121
open Filter Topology OMA.S_mo_395121
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker

lemma sylv_inj {n : ℕ} (S X : Mat n) (hS : 0 ≤ S) (hdet : S.det ≠ 0)
    (h : S * X + X * S = 0) : X = 0 := by
  obtain ⟨P, hPdef⟩ : ∃ P : Mat n, P = CFC.sqrt S := ⟨_, rfl⟩
  have hPP : P * P = S := by rw [hPdef]; exact CFC.sqrt_mul_sqrt_self S hS
  have hPsa : star P = P := by
    rw [hPdef]; exact (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq
  have hPT : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose]; exact hPsa
  have e1 : (P * X)ᴴ * (P * X) = Xᴴ * (S * X) := by
    rw [Matrix.conjTranspose_mul, hPT, ← hPP]
    simp only [Matrix.mul_assoc]
  have e2 : ((X * P)ᴴ * (X * P)).trace = (Xᴴ * (X * S)).trace := by
    rw [Matrix.conjTranspose_mul, hPT, Matrix.mul_assoc, Matrix.trace_mul_comm, ← hPP]
    simp only [Matrix.mul_assoc]
  have h1 : ((P * X)ᴴ * (P * X)).trace + ((X * P)ᴴ * (X * P)).trace = 0 := by
    rw [e1, e2, ← Matrix.trace_add, ← Matrix.mul_add, h, Matrix.mul_zero, Matrix.trace_zero]
  have n1 : 0 ≤ ((P * X)ᴴ * (P * X)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (P * X)).trace_nonneg
  have n2 : 0 ≤ ((X * P)ᴴ * (X * P)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (X * P)).trace_nonneg
  have z1 : ((P * X)ᴴ * (P * X)).trace = 0 := by linarith
  have hPX : P * X = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp z1
  have hSX : S * X = 0 := by rw [← hPP, Matrix.mul_assoc, hPX, Matrix.mul_zero]
  calc X = S⁻¹ * S * X := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, hSX, Matrix.mul_zero]

lemma ksum_vec {n : ℕ} (S X : Mat n) :
    kroneckerSum S *ᵥ X.vec = (S * X + X * S).vec := by
  unfold kroneckerSum
  rw [Matrix.add_mulVec]
  have a := Matrix.kronecker_mulVec_vec S X (1 : Mat n)
  have b := Matrix.kronecker_mulVec_vec (1 : Mat n) X Sᵀ
  rw [a, b]
  simp [Matrix.vec_add]

lemma solve_spec {n : ℕ} (S G : Mat n) (hS : 0 ≤ S) (hdet : S.det ≠ 0) :
    S * solve S G + solve S G * S = G := by
  have hinj : Function.Injective (kroneckerSum S).mulVec := by
    intro x y hxy
    have hw : kroneckerSum S *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
    have hWvec : (Matrix.of fun i j : Fin n => (x - y) (j, i) : Mat n).vec = x - y := by
      ext ⟨a, b⟩; rfl
    rw [← hWvec, ksum_vec] at hw
    have hW0 : S * (Matrix.of fun i j : Fin n => (x - y) (j, i) : Mat n) +
        (Matrix.of fun i j : Fin n => (x - y) (j, i) : Mat n) * S = 0 := by
      ext i j; exact congrFun hw (j, i)
    have hW := sylv_inj S _ hS hdet hW0
    have hxy0 : x - y = 0 := by
      rw [← hWvec, hW]; ext ⟨a, b⟩; rfl
    exact sub_eq_zero.mp hxy0
  have hunit : IsUnit (kroneckerSum S) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hH : (solve S G).vec = (kroneckerSum S)⁻¹ *ᵥ G.vec := by
    ext ⟨a, b⟩; rfl
  have h2 : kroneckerSum S *ᵥ (solve S G).vec = G.vec := by
    rw [hH, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  rw [ksum_vec] at h2
  ext i j
  exact congrFun h2 (j, i)

lemma gram_expand {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    gram (A + t • E) = gram A + t • (Eᵀ * A + Aᵀ * E) + (t * t) • (Eᵀ * E) := by
  unfold gram
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  abel

lemma hasDeriv_B {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0) :
    HasDerivAt (fun t : ℝ => (gram (A + t • E))⁻¹)
      (-((gram A)⁻¹ * (Eᵀ * A + Aᵀ * E) * (gram A)⁻¹)) 0 := by
  have hMd : HasDerivAt (fun t : ℝ => gram (A + t • E)) (Eᵀ * A + Aᵀ * E) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (Eᵀ * A + Aᵀ * E))
        ((1 : ℝ) • (Eᵀ * A + Aᵀ * E)) 0 := (hasDerivAt_id' (0 : ℝ)).smul_const _
    have h2 : HasDerivAt (fun t : ℝ => (t * t) • (Eᵀ * E))
        (((1 : ℝ) * 0 + 0 * 1) • (Eᵀ * E)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).smul_const _
    have h3 := ((hasDerivAt_const (0 : ℝ) (gram A)).add h1).add h2
    have e : (fun t : ℝ => gram (A + t • E)) =
        fun t => gram A + t • (Eᵀ * A + Aᵀ * E) + (t * t) • (Eᵀ * E) :=
      funext (gram_expand A E)
    rw [e]
    have h3' : HasDerivAt (fun t : ℝ => OMA.S_mo_395121.gram A + t • (Eᵀ * A + Aᵀ * E) +
        (t * t) • (Eᵀ * E))
        (0 + (1 : ℝ) • (Eᵀ * A + Aᵀ * E) + ((1 : ℝ) * 0 + 0 * 1) • (Eᵀ * E)) 0 := h3
    have e3 : (0 + (1 : ℝ) • (Eᵀ * A + Aᵀ * E) + ((1 : ℝ) * 0 + 0 * 1) • (Eᵀ * E)) =
        Eᵀ * A + Aᵀ * E := by simp
    rw [e3] at h3'
    exact h3'
  have hu : IsUnit (gram A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  obtain ⟨u, hu'⟩ := hu
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hM0 : gram (A + (0 : ℝ) • E) = ↑u := by rw [zero_smul, add_zero, hu']
  have hinv' : HasFDerivAt Ring.inverse
      (-((ContinuousLinearMap.mulLeftRight ℝ (Mat n)) ↑u⁻¹) ↑u⁻¹)
      ((fun t : ℝ => gram (A + t • E)) 0) := by
    show HasFDerivAt _ _ (gram (A + (0 : ℝ) • E))
    rw [hM0]
    exact hinv
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv' hMd
  have e2 : (fun t : ℝ => (gram (A + t • E))⁻¹) =
      Ring.inverse ∘ fun t : ℝ => gram (A + t • E) := by
    funext t
    simp [Matrix.nonsing_inv_eq_ringInverse]
  have e3 : (-((ContinuousLinearMap.mulLeftRight ℝ (Mat n)) ↑u⁻¹) ↑u⁻¹) (Eᵀ * A + Aᵀ * E) =
      -((OMA.S_mo_395121.gram A)⁻¹ * (Eᵀ * A + Aᵀ * E) * (OMA.S_mo_395121.gram A)⁻¹) := by
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.coe_units_inv, hu']
  rw [e3] at hcomp
  rw [e2]
  exact hcomp

lemma inv_gram_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ (gram X)⁻¹ := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.inv h)

lemma root_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : root X * root X = (gram X)⁻¹ :=
  CFC.sqrt_mul_sqrt_self _ (inv_gram_nonneg X)

lemma root_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ root X := CFC.sqrt_nonneg _

lemma root_det {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (h : (gram X).det ≠ 0) :
    (root X).det ≠ 0 := by
  intro h0
  have h1 : (root X * root X).det = ((gram X)⁻¹).det := by rw [root_sq]
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h1
  exact h (inv_eq_zero.mp h1.symm)

noncomputable def Top {n : ℕ} (S R : Mat n) : Mat n →L[ℝ] Mat n :=
  ContinuousLinearMap.mul ℝ (Mat n) S + (ContinuousLinearMap.mul ℝ (Mat n)).flip R

lemma Top_apply {n : ℕ} (S R X : Mat n) : Top S R X = S * X + X * R := rfl

lemma Top_cont {n : ℕ} (S : Mat n) : Continuous (fun R : Mat n => Top S R) :=
  continuous_const.add (ContinuousLinearMap.mul ℝ (Mat n)).flip.continuous

lemma main_gen {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0)
    (D : Mat n) :
    HasDerivAt (fun t : ℝ => root (A + t • E) * D * root (A + t • E))
      (solve (root A) (-((gram A)⁻¹ * (Eᵀ * A + Aᵀ * E) * (gram A)⁻¹)) * D * root A +
        root A * D * solve (root A) (-((gram A)⁻¹ * (Eᵀ * A + Aᵀ * E) * (gram A)⁻¹))) 0 := by
  obtain ⟨G, hG⟩ : ∃ G : Mat n, G = -((gram A)⁻¹ * (Eᵀ * A + Aᵀ * E) * (gram A)⁻¹) :=
    ⟨_, rfl⟩
  rw [← hG]
  have hBd : HasDerivAt (fun t : ℝ => (gram (A + t • E))⁻¹) G 0 := by
    rw [hG]; exact hasDeriv_B A E hA
  have hS0 : 0 ≤ root A := root_nonneg A
  have hSdet := root_det A hA
  have hH := solve_spec (root A) G hS0 hSdet
  obtain ⟨H, hHdef⟩ : ∃ H : Mat n, H = solve (root A) G := ⟨_, rfl⟩
  rw [← hHdef] at hH ⊢
  have hA0 : A + (0 : ℝ) • E = A := by rw [zero_smul, add_zero]
  have hRcont : Tendsto (fun t : ℝ => root (A + t • E)) (𝓝 0) (𝓝 (root A)) := by
    have hBc : Tendsto (fun t : ℝ => (gram (A + t • E))⁻¹) (𝓝 0) (𝓝 ((gram A)⁻¹)) := by
      have h := hBd.continuousAt.tendsto
      simp only [hA0] at h
      exact h
    have h1 : Tendsto (fun t : ℝ => (gram (A + t • E))⁻¹) (𝓝 0)
        (𝓝[{a : Mat n | 0 ≤ a}] ((gram A)⁻¹)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hBc, Eventually.of_forall (fun t => inv_gram_nonneg _)⟩
    have h2 := (CFC.continuousOn_sqrt ((gram A)⁻¹) (inv_gram_nonneg A)).tendsto
    exact h2.comp h1
  have hRd : HasDerivAt (fun t : ℝ => root (A + t • E)) H 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hTc : Tendsto (fun t : ℝ => Top (root A) (root (A + t • E))) (𝓝 0)
        (𝓝 (Top (root A) (root A))) := ((Top_cont (root A)).tendsto (root A)).comp hRcont
    have hinj : Function.Injective (Top (root A) (root A)) := by
      rw [injective_iff_map_eq_zero]
      intro X hX
      rw [Top_apply] at hX
      exact sylv_inj (root A) X hS0 hSdet hX
    have hunit : IsUnit (Top (root A) (root A)) :=
      ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj,
        (LinearMap.injective_iff_surjective
          (f := (Top (root A) (root A)).toLinearMap)).mp hinj⟩
    obtain ⟨u, hu⟩ := hunit
    have hinvc : Tendsto (fun t : ℝ => Ring.inverse (Top (root A) (root (A + t • E)))) (𝓝 0)
        (𝓝 (Ring.inverse (Top (root A) (root A)))) := by
      have h := NormedRing.inverse_continuousAt (R := Mat n →L[ℝ] Mat n) u
      rw [hu] at h
      exact h.tendsto.comp hTc
    have hop : {x : Mat n →L[ℝ] Mat n | IsUnit x} ∈ 𝓝 (Top (root A) (root A)) :=
      (Units.isOpen (R := Mat n →L[ℝ] Mat n)).mem_nhds (by rw [← hu]; exact u.isUnit)
    have hunits : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (Top (root A) (root (A + t • E))) := hTc hop
    have hslope : ∀ t : ℝ, Top (root A) (root (A + t • E))
        (slope (fun t : ℝ => root (A + t • E)) 0 t) =
        slope (fun t : ℝ => (gram (A + t • E))⁻¹) 0 t := by
      intro t
      rw [slope_def_module, slope_def_module, map_smul]
      congr 1
      rw [Top_apply]
      simp only [hA0]
      rw [← root_sq (A + t • E), ← root_sq A]
      noncomm_ring
    have hQ := hasDerivAt_iff_tendsto_slope.mp hBd
    have hlim : Tendsto (fun t : ℝ => Ring.inverse (Top (root A) (root (A + t • E)))
        (slope (fun t : ℝ => (gram (A + t • E))⁻¹) 0 t)) (𝓝[≠] 0)
        (𝓝 (Ring.inverse (Top (root A) (root A)) G)) := by
      have hinvc' : Tendsto (fun t : ℝ => Ring.inverse (Top (root A) (root (A + t • E))))
          (𝓝[≠] 0) (𝓝 (Ring.inverse (Top (root A) (root A)))) :=
        hinvc.mono_left nhdsWithin_le_nhds
      have hc : Continuous fun p : (Mat n →L[ℝ] Mat n) × Mat n => p.1 p.2 :=
        isBoundedBilinearMap_apply.continuous
      exact (hc.tendsto (Ring.inverse (Top (root A) (root A)), G)).comp
        (hinvc'.prodMk_nhds hQ)
    have hHval : Ring.inverse (Top (root A) (root A)) G = H := by
      have h1 : Top (root A) (root A) H = G := by rw [Top_apply]; exact hH
      rw [← h1, ← ContinuousLinearMap.mul_apply,
        Ring.inverse_mul_cancel _ (by rw [← hu]; exact u.isUnit)]
      rfl
    rw [hHval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hunits.filter_mono nhdsWithin_le_nhds] with t ht
    rw [← hslope t, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ ht]
    rfl
  have h := (hRd.mul_const D).mul hRd
  simp only [hA0] at h
  exact h

end W395121

theorem OMA.solution : type_of% @OMA.S_mo_395121.main := by
  intro m n A hA d i j
  exact W395121.main_gen A (Matrix.single i j (1 : ℝ)) hA (Matrix.diagonal d)
