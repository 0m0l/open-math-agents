import OMAStatements.S_mo_294597
import Mathlib


theorem Y294597_sq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (u v : A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = 0) : CFC.sqrt u * v = 0 := by
  have h1 : star (CFC.sqrt u * v) * (CFC.sqrt u * v) = 0 := by
    rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg u)).star_eq,
      (IsSelfAdjoint.of_nonneg hv).star_eq]
    calc v * CFC.sqrt u * (CFC.sqrt u * v) = v * (CFC.sqrt u * CFC.sqrt u * v) := by
          simp only [mul_assoc]
      _ = v * (u * v) := by rw [CFC.sqrt_mul_sqrt_self u hu]
      _ = 0 := by rw [huv, mul_zero]
  exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 h1

theorem Y294597_star0 {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (u v : A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = 0) : v * u = 0 := by
  have := congrArg star huv
  rw [star_mul, (IsSelfAdjoint.of_nonneg hu).star_eq, (IsSelfAdjoint.of_nonneg hv).star_eq,
    star_zero] at this
  exact this

open scoped CStarAlgebra ComplexOrder Matrix in
theorem Y294597_part2 {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A]
    [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] (φ : A →CP B)
    (hPO : OMA.S_mo_294597.PreservesOrthogonality φ) (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) :
    ∃ R : Matrix (Fin 1) (Fin 2) B, R * Rᴴ = !![φ (a + b)] ∧ Rᴴ * R = !![φ a, 0; 0, φ b] := by
  have hx : 0 ≤ φ a := map_nonneg φ ha
  have hy : 0 ≤ φ b := map_nonneg φ hb
  have hxy : φ a * φ b = 0 := hPO a b ha hb hab
  set x := φ a
  set y := φ b
  set s := CFC.sqrt x
  set t := CFC.sqrt y
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg x
  have ht0 : 0 ≤ t := CFC.sqrt_nonneg y
  have hs : star s = s := (IsSelfAdjoint.of_nonneg hs0).star_eq
  have ht : star t = t := (IsSelfAdjoint.of_nonneg ht0).star_eq
  have hss : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have htt : t * t = y := CFC.sqrt_mul_sqrt_self y hy
  have h1 : s * y = 0 := Y294597_sq x y hx hy hxy
  have h2 : y * s = 0 := Y294597_star0 s y hs0 hy h1
  have h3 : t * s = 0 := Y294597_sq y s hy hs0 h2
  have h4 : s * t = 0 := Y294597_star0 t s ht0 hs0 h3
  refine ⟨!![s, t], ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hs, ht, hss, htt,
      map_add, x, y]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hs, ht, hss, htt, h3, h4]

open scoped CStarAlgebra ComplexOrder in
noncomputable def Y294597_phi : (ℂ × ℂ) →CP ℂ where
  toFun x := (1 / 2 : ℂ) * (x.1 + x.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  map_cstarMatrix_nonneg' k M hM := by
    have h1 : 0 ≤ M.map (NonUnitalStarAlgHom.fst ℂ ℂ ℂ) :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ k M hM
    have h2 : 0 ≤ M.map (NonUnitalStarAlgHom.snd ℂ ℂ ℂ) :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ k M hM
    have heq : M.map (fun x : ℂ × ℂ => (1 / 2 : ℂ) * (x.1 + x.2)) =
        (1 / 2 : ℝ) • (M.map (NonUnitalStarAlgHom.fst ℂ ℂ ℂ) +
          M.map (NonUnitalStarAlgHom.snd ℂ ℂ ℂ)) := by
      ext i j
      simp [CStarMatrix.map]
      change 2⁻¹ * ((M i j).1 + (M i j).2) = 2⁻¹ * (M i j).1 + 2⁻¹ * (M i j).2
      ring
    show 0 ≤ M.map (fun x : ℂ × ℂ => (1 / 2 : ℂ) * (x.1 + x.2))
    rw [heq]
    exact smul_nonneg (by norm_num) (add_nonneg h1 h2)

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ _ _ φ
    refine ⟨?_, ?_⟩
    · intro m n X Y
      rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ)]
    · intro hPO a b ha hb hab
      exact Y294597_part2 φ hPO a b ha hb hab
  · refine ⟨Y294597_phi, ?_, ?_⟩
    · intro x
      show ‖(1 / 2 : ℂ) * (x.1 + x.2)‖ ≤ ‖x‖
      rw [norm_mul, Prod.norm_def]
      have h1 := norm_add_le x.1 x.2
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [h3]
      have := le_max_left ‖x.1‖ ‖x.2‖
      have := le_max_right ‖x.1‖ ‖x.2‖
      nlinarith
    · intro H
      have h := H ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ)) (by simp [Prod.le_def])
        (by simp [Prod.le_def]) (by ext <;> simp)
      have : (1 / 2 : ℂ) * (1 + 0) * ((1 / 2 : ℂ) * (0 + 1)) = 0 := h
      norm_num at this
