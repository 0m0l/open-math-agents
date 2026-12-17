import OMAStatements.S_mo_418855
import Mathlib

-- ===== LabA =====
open OMA.S_mo_418855
open Matrix

namespace LabA

/-- The set of radii whose infimum is `succMin d L i`. -/
def radii (d : ℕ) (L : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) : Set ℝ :=
  {r : ℝ | ∃ v : Fin i → EuclideanSpace ℝ (Fin d),
    (∀ j, v j ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r}

theorem succMin_eq (d : ℕ) (L : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    succMin d L i = sInf (radii d L i) := rfl

/-- If `B * A = 1` then the operator of `B` is a left inverse of the operator of `A`. -/
theorem T_leftInverse (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) (hBA : B * A = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x) = x := by
  have h := map_mul (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) B A
  rw [hBA, map_one] at h
  have h2 := congrArg
    (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f x) h
  simpa using h2.symm

/-- If `A * H = G * γ` with `γ` an integer matrix, the operator of `A` maps `H ℤ^d` into `G ℤ^d`. -/
theorem lattice_map (d : ℕ) (A G H : Matrix (Fin d) (Fin d) ℝ) (γ : Matrix (Fin d) (Fin d) ℤ)
    (hA : A * H = G * γ.map (Int.castRingHom ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ lattice d H) :
    toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x ∈ lattice d G := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨γ *ᵥ n, ?_⟩
  have key : (γ.map (Int.castRingHom ℝ)) *ᵥ (fun j => (n j : ℝ))
      = fun j => (((γ *ᵥ n) j : ℤ) : ℝ) := by
    funext k
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) γ n k).symm
  rw [toEuclideanCLM_toLp, Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec, key]

/-- Transport of an admissible radius along an injective matrix operator. -/
theorem radii_transport (d i : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) (hBA : B * A = 1)
    (L L' : Set (EuclideanSpace ℝ (Fin d)))
    (hmap : ∀ x ∈ L, toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A x ∈ L')
    (r : ℝ) (hr : r ∈ radii d L i) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ * r ∈ radii d L' i := by
  obtain ⟨v, hvL, hvli, hvr⟩ := hr
  refine ⟨fun j => toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (v j),
    fun j => hmap _ (hvL j), ?_, fun j => ?_⟩
  · have hinj : Function.Injective (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) :=
      Function.LeftInverse.injective (T_leftInverse d A B hBA)
    exact hvli.map_injOn (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).toLinearMap hinj.injOn
  · calc ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (v j)‖
        ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ * ‖v j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ * r :=
          mul_le_mul_of_nonneg_left (hvr j) (norm_nonneg _)

theorem radii_nonneg (d i : ℕ) (hi : 1 ≤ i) (L : Set (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (hr : r ∈ radii d L i) : 0 ≤ r := by
  obtain ⟨v, _, _, hvr⟩ := hr
  exact le_trans (norm_nonneg _) (hvr ⟨0, hi⟩)

theorem radii_bddBelow (d i : ℕ) (hi : 1 ≤ i) (L : Set (EuclideanSpace ℝ (Fin d))) :
    BddBelow (radii d L i) :=
  ⟨0, fun r hr => radii_nonneg d i hi L r hr⟩

theorem succMin_nonneg (d i : ℕ) (hi : 1 ≤ i) (L : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ succMin d L i :=
  Real.sInf_nonneg (fun r hr => radii_nonneg d i hi L r hr)

/-- The standard basis vectors show that `1` is an admissible radius for `ℤ^d`. -/
theorem one_mem_radii (d i : ℕ) (hid : i ≤ d) :
    (1 : ℝ) ∈ radii d (lattice d (1 : Matrix (Fin d) (Fin d) ℝ)) i := by
  refine ⟨fun j => EuclideanSpace.single (Fin.castLE hid j) (1 : ℝ), fun j => ?_, ?_, fun j => ?_⟩
  · refine ⟨Pi.single (Fin.castLE hid j) 1, ?_⟩
    ext k
    simp [Pi.single_apply]
  · have hc : LinearIndependent ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) ∘ Fin.castLE hid) :=
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent.comp _
        (Fin.castLE_injective hid)
    have he : (fun j : Fin i => EuclideanSpace.single (Fin.castLE hid j) (1 : ℝ))
        = (EuclideanSpace.basisFun (Fin d) ℝ) ∘ Fin.castLE hid := by
      funext j
      simp
    rw [he]
    exact hc
  · simp

theorem radii_nonempty (d i : ℕ) (hid : i ≤ d) (G B : Matrix (Fin d) (Fin d) ℝ)
    (hBG : B * G = 1) : (radii d (lattice d G) i).Nonempty := by
  have hmap : ∀ x ∈ lattice d (1 : Matrix (Fin d) (Fin d) ℝ),
      toEuclideanCLM (n := Fin d) (𝕜 := ℝ) G x ∈ lattice d G := by
    intro x hx
    refine lattice_map d G G 1 1 ?_ x hx
    simp
  exact ⟨_, radii_transport d i G B hBG _ _ hmap 1 (one_mem_radii d i hid)⟩

theorem sInf_le_mul (S S' : Set ℝ) (c : ℝ) (hc : 0 ≤ c) (hne : S.Nonempty) (hb' : BddBelow S')
    (h : ∀ r ∈ S, c * r ∈ S') : sInf S' ≤ c * sInf S := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · obtain ⟨r, hr⟩ := hne
    have h0 := h r hr
    rw [← hc0, zero_mul] at h0
    rw [← hc0, zero_mul]
    exact csInf_le hb' h0
  · have h1 : sInf S' / c ≤ sInf S := by
      apply le_csInf hne
      intro r hr
      rw [div_le_iff₀' hcpos]
      exact csInf_le hb' (h r hr)
    rw [div_le_iff₀' hcpos] at h1
    exact h1

theorem one_le_max_norm (d : ℕ) (hd : 1 ≤ d) (A B : Matrix (Fin d) (Fin d) ℝ) (hBA : B * A = 1) :
    1 ≤ max ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ := by
  have hx1 : ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp
  have h1 : ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ * (‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖
        * ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖) := by
    calc ‖(EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖
        = ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
            (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)))‖ := by
          rw [T_leftInverse d A B hBA]
      _ ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
            (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  rw [hx1, mul_one] at h1
  by_contra hlt
  have hlt' := not_le.mp hlt
  have ha := lt_of_le_of_lt (le_max_left _ _) hlt'
  have hb := lt_of_le_of_lt (le_max_right _ _) hlt'
  have h3 : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖
      ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hb.le
  linarith

/-- The distortion is nonnegative in positive dimension, so `rho` is an infimum of a family
bounded below by `0` (common lemma L4 of the plan). -/
theorem distortion_nonneg (d : ℕ) (hd : 1 ≤ d) (x : SpecialLinearGroup (Fin d) ℝ) :
    0 ≤ distortion d x := by
  unfold distortion
  exact Real.log_nonneg (one_le_max_norm d hd _ _ (congrArg Subtype.val (inv_mul_cancel x)))

theorem log_bound (a b c₁ c₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ c₁ * b) (h2 : b ≤ c₂ * a)
    (hc : 1 ≤ max c₁ c₂) : |Real.log a - Real.log b| ≤ Real.log (max c₁ c₂) := by
  rcases ha.eq_or_lt with ha0 | hapos
  · have hb0 : b = 0 := by
      rw [← ha0, mul_zero] at h2
      exact le_antisymm h2 hb
    rw [← ha0, hb0]
    simp only [Real.log_zero, sub_zero, abs_zero]
    exact Real.log_nonneg hc
  · have hbpos : 0 < b := by
      rcases hb.eq_or_lt with hb0 | hbpos
      · rw [← hb0, mul_zero] at h1
        linarith
      · exact hbpos
    have hc1 : 0 < c₁ := by
      by_contra hneg
      linarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) hb]
    have hc2 : 0 < c₂ := by
      by_contra hneg
      linarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) ha]
    rw [abs_le]
    constructor
    · have e1 : Real.log b ≤ Real.log (c₂ * a) := Real.log_le_log hbpos h2
      rw [Real.log_mul hc2.ne' hapos.ne'] at e1
      have e2 : Real.log c₂ ≤ Real.log (max c₁ c₂) := Real.log_le_log hc2 (le_max_right _ _)
      linarith
    · have e1 : Real.log a ≤ Real.log (c₁ * b) := Real.log_le_log hapos h1
      rw [Real.log_mul hc1.ne' hbpos.ne'] at e1
      have e2 : Real.log c₁ ≤ Real.log (max c₁ c₂) := Real.log_le_log hc1 (le_max_left _ _)
      linarith

/-- The bound for one fixed `γ`, with `y = g (h γ)⁻¹` described by two group identities. -/
theorem bound_of_gamma (d i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d)
    (g h y : SpecialLinearGroup (Fin d) ℝ) (γ γ' : SpecialLinearGroup (Fin d) ℤ)
    (h1 : y * h = g * SpecialLinearGroup.map (Int.castRingHom ℝ) γ')
    (h2 : y⁻¹ * g = h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ) :
    |Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
        - Real.log (succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i)| ≤ distortion d y := by
  have e1 : (y : Matrix (Fin d) (Fin d) ℝ) * (h : Matrix (Fin d) (Fin d) ℝ)
      = (g : Matrix (Fin d) (Fin d) ℝ)
        * (γ' : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℝ) :=
    congrArg Subtype.val h1
  have e2 : ((y⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
        * (g : Matrix (Fin d) (Fin d) ℝ)
      = (h : Matrix (Fin d) (Fin d) ℝ)
        * (γ : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℝ) :=
    congrArg Subtype.val h2
  have i1 : ((y⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      * (y : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel y)
  have i2 : (y : Matrix (Fin d) (Fin d) ℝ)
      * ((y⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel y)
  have ig : ((g⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      * (g : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have ih : ((h⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      * (h : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel h)
  have b1 : succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i
      ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (y : Matrix (Fin d) (Fin d) ℝ)‖
        * succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i := by
    rw [succMin_eq, succMin_eq]
    exact sInf_le_mul _ _ _ (norm_nonneg _) (radii_nonempty d i hid _ _ ih)
      (radii_bddBelow d i hi _)
      (fun r hr => radii_transport d i _ _ i1 _ _
        (fun x hx => lattice_map d _ _ _ _ e1 x hx) r hr)
  have b2 : succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i
      ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((y⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖
        * succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i := by
    rw [succMin_eq, succMin_eq]
    exact sInf_le_mul _ _ _ (norm_nonneg _) (radii_nonempty d i hid _ _ ig)
      (radii_bddBelow d i hi _)
      (fun r hr => radii_transport d i _ _ i2 _ _
        (fun x hx => lattice_map d _ _ _ _ e2 x hx) r hr)
  have hmax := one_le_max_norm d (le_trans hi hid) (y : Matrix (Fin d) (Fin d) ℝ)
    ((y⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) i1
  unfold distortion
  exact log_bound _ _ _ _ (succMin_nonneg d i hi _) (succMin_nonneg d i hi _) b1 b2 hmax

theorem clause1 : ∀ (d i : ℕ), 1 ≤ i → i ≤ d → ∀ g h : SpecialLinearGroup (Fin d) ℝ,
      |Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
        - Real.log (succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i)| ≤ rho d g h := by
  intro d i hi hid g h
  unfold rho
  apply le_ciInf
  intro γ
  apply bound_of_gamma d i hi hid g h _ γ γ⁻¹
  · rw [map_inv]
    group
  · group

end LabA

-- ===== LabB =====
namespace LabB

open OMA.S_mo_418855
open Matrix

theorem one_le_max_of_one_le_mul {a b : ℝ} (ha : 0 ≤ a) (h : 1 ≤ a * b) :
    1 ≤ max a b := by
  by_contra hlt
  rw [not_le] at hlt
  have ha1 : a < 1 := lt_of_le_of_lt (le_max_left a b) hlt
  have hb1 : b < 1 := lt_of_le_of_lt (le_max_right a b) hlt
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb1.le)]

theorem one_le_norm_mul (d : ℕ) (hd : 0 < d) (A B : Matrix (Fin d) (Fin d) ℝ) (h : A * B = 1) :
    1 ≤ ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ * ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h2 := norm_mul_le (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
  rw [← map_mul, h, map_one, norm_one] at h2
  exact h2

theorem distortion_nonneg (d : ℕ) (hd : 0 < d) (x : SpecialLinearGroup (Fin d) ℝ) :
    0 ≤ distortion d x := by
  unfold distortion
  apply Real.log_nonneg
  apply one_le_max_of_one_le_mul (norm_nonneg _)
  apply one_le_norm_mul d hd
  exact congrArg (fun y : SpecialLinearGroup (Fin d) ℝ => (y : Matrix (Fin d) (Fin d) ℝ))
    (mul_inv_cancel x)

theorem rho_nonneg (d : ℕ) (hd : 0 < d) (g h : SpecialLinearGroup (Fin d) ℝ) : 0 ≤ rho d g h :=
  Real.iInf_nonneg fun _ => distortion_nonneg d hd _

/-- The diagonal weights `t, 1/t, 1, ..., 1`. -/
noncomputable def wt (k : ℕ) (t : ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons t (Fin.cons t⁻¹ (fun _ => 1))

theorem wt_zero (k : ℕ) (t : ℝ) : wt k t 0 = t := by
  simp [wt]

theorem prod_wt (k : ℕ) (t : ℝ) (ht : t ≠ 0) : ∏ j, wt k t j = 1 := by
  simp [wt, Fin.prod_cons, ht]

theorem wt_mul_wt (k : ℕ) (t : ℝ) (ht : t ≠ 0) (j : Fin (k + 2)) :
    wt k t j * wt k t⁻¹ j = 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wt, ht]
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp [wt, ht]
    · simp [wt]

theorem abs_wt_le (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (j : Fin (k + 2)) :
    |wt k t j| ≤ t ∧ |wt k t⁻¹ j| ≤ t := by
  have h0 : 0 < t := by linarith
  have hinv0 : 0 < t⁻¹ := inv_pos.mpr h0
  have hinv : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ ht).trans ht
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [wt, Fin.cons_zero]
    rw [abs_of_pos h0, abs_of_pos hinv0]
    exact ⟨le_rfl, hinv⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [wt, Fin.cons_succ, Fin.cons_zero, inv_inv]
      rw [abs_of_pos h0, abs_of_pos hinv0]
      exact ⟨hinv, le_rfl⟩
    · simp only [wt, Fin.cons_succ, abs_one]
      exact ⟨ht, ht⟩

/-- The diagonal element `diag(t, 1/t, 1, ..., 1)` of the special linear group. -/
noncomputable def dg (k : ℕ) (t : ℝ) (ht : t ≠ 0) : SpecialLinearGroup (Fin (k + 2)) ℝ :=
  ⟨diagonal (wt k t), by rw [det_diagonal]; exact prod_wt k t ht⟩

theorem coe_dg (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    ((dg k t ht : SpecialLinearGroup (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
      = diagonal (wt k t) := rfl

theorem diag_mul_diag (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    diagonal (wt k t) * diagonal (wt k t⁻¹) = (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact wt_mul_wt k t ht j

theorem dg_inv (k : ℕ) (t : ℝ) (ht : t ≠ 0) :
    (dg k t ht)⁻¹ = dg k t⁻¹ (inv_ne_zero ht) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  exact diag_mul_diag k t ht

theorem norm_T_diagonal (d : ℕ) (w : Fin d → ℝ) :
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (diagonal w)‖ = ‖w‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM (diagonal w)).trans (Matrix.l2_opNorm_diagonal w)

theorem norm_T_wt_le (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ‖toEuclideanCLM (n := Fin (k + 2)) (𝕜 := ℝ) (diagonal (wt k t))‖ ≤ t ∧
    ‖toEuclideanCLM (n := Fin (k + 2)) (𝕜 := ℝ) (diagonal (wt k t⁻¹))‖ ≤ t := by
  rw [norm_T_diagonal, norm_T_diagonal]
  have h0 : (0 : ℝ) ≤ t := by linarith
  constructor
  · refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (abs_wt_le k t ht j).1
  · refine (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (abs_wt_le k t ht j).2

theorem distortion_dg_le (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (ht0 : t ≠ 0) :
    distortion (k + 2) (dg k t ht0) ≤ Real.log t := by
  unfold distortion
  rw [dg_inv, coe_dg, coe_dg]
  have h := norm_T_wt_le k t ht
  have h1 := one_le_max_of_one_le_mul (norm_nonneg _)
    (one_le_norm_mul (k + 2) (by omega) _ _ (diag_mul_diag k t ht0))
  exact Real.log_le_log (by linarith) (max_le h.1 h.2)

theorem rho_dg_le (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (ht0 : t ≠ 0) :
    rho (k + 2) (dg k t ht0) 1 ≤ Real.log t := by
  have hbdd : BddBelow (Set.range fun γ : SpecialLinearGroup (Fin (k + 2)) ℤ =>
      distortion (k + 2) (dg k t ht0 * (1 * SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨γ, rfl⟩
    exact distortion_nonneg (k + 2) (by omega) _
  have h2 : dg k t ht0 * (1 * SpecialLinearGroup.map (Int.castRingHom ℝ)
      (1 : SpecialLinearGroup (Fin (k + 2)) ℤ))⁻¹ = dg k t ht0 := by
    rw [map_one, one_mul, inv_one, mul_one]
  have h1 : (⨅ γ : SpecialLinearGroup (Fin (k + 2)) ℤ,
      distortion (k + 2) (dg k t ht0 * (1 * SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹))
      ≤ distortion (k + 2) (dg k t ht0 * (1 * SpecialLinearGroup.map (Int.castRingHom ℝ)
        (1 : SpecialLinearGroup (Fin (k + 2)) ℤ))⁻¹) := ciInf_le hbdd 1
  rw [h2] at h1
  exact h1.trans (distortion_dg_le k t ht ht0)

theorem intSingle (d : ℕ) (j : Fin d) :
    (fun i => (((Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)) = Pi.single j (1 : ℝ) := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Column `j` of `A`, as the lattice vector `A e_j`. -/
noncomputable def col (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A.mulVec (fun i => (((Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)))

theorem col_mem (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    col d A j ∈ lattice d A :=
  ⟨Pi.single j 1, rfl⟩

theorem col_eq (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    col d A j = toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  rw [EuclideanSpace.basisFun_apply, col, intSingle]
  rfl

theorem col_linearIndependent (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) (h : B * A = 1) :
    LinearIndependent ℝ (col d A) := by
  have h3 : toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B * toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A = 1 := by
    rw [← map_mul, h, map_one]
  have hinj : Function.Injective (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) := by
    apply Function.LeftInverse.injective
      (g := fun x => toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B x)
    intro x
    have h4 := congrArg (fun f => f x) h3
    simpa using h4
  have hb := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent
  have h2 := hb.map' (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  have h5 : col d A = (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).toLinearMap ∘
      (EuclideanSpace.basisFun (Fin d) ℝ) := by
    funext j
    exact col_eq d A j
  rw [h5]
  exact h2

theorem succMin_one_le (d : ℕ) (hd : 0 < d) :
    succMin d (lattice d (1 : Matrix (Fin d) (Fin d) ℝ)) d ≤ 1 := by
  unfold succMin
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, -, -, hv⟩
    exact (norm_nonneg _).trans (hv ⟨0, hd⟩)
  · refine ⟨col d 1, fun j => col_mem d 1 j, col_linearIndependent d 1 1 (one_mul 1),
      fun j => ?_⟩
    rw [col_eq, map_one]
    exact ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j).le

theorem le_succMin_diag (k : ℕ) (t : ℝ) (ht : 0 < t) :
    t ≤ succMin (k + 2) (lattice (k + 2) (diagonal (wt k t))) (k + 2) := by
  unfold succMin
  apply le_csInf
  · refine ⟨∑ j, ‖col (k + 2) (diagonal (wt k t)) j‖, col (k + 2) (diagonal (wt k t)),
      fun j => col_mem _ _ j, col_linearIndependent _ _ (diagonal (wt k t⁻¹)) ?_, fun j => ?_⟩
    · have h := diag_mul_diag k t⁻¹ (inv_ne_zero ht.ne')
      rwa [inv_inv] at h
    · exact Finset.single_le_sum (f := fun j => ‖col (k + 2) (diagonal (wt k t)) j‖)
        (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  · rintro r ⟨v, hmem, hli, hr⟩
    have hex : ∃ j, (v j) 0 ≠ 0 := by
      by_contra hne
      have hall : ∀ j, (v j) 0 = 0 := fun j => by
        by_contra hj
        exact hne ⟨j, hj⟩
      have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank' (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      let K : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) :=
        { carrier := {x | x 0 = 0}
          add_mem' := by
            intro a b ha hb
            have ha' : a 0 = 0 := ha
            have hb' : b 0 = 0 := hb
            show (a + b) 0 = 0
            rw [PiLp.add_apply, ha', hb', add_zero]
          zero_mem' := by
            show (0 : EuclideanSpace ℝ (Fin (k + 2))) 0 = 0
            rw [PiLp.zero_apply]
          smul_mem' := by
            intro c x hx
            have hx' : x 0 = 0 := hx
            show (c • x) 0 = 0
            rw [PiLp.smul_apply, hx', smul_zero] }
      have hle : Submodule.span ℝ (Set.range v) ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hall j
      have hmemK : EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ) ∈ K :=
        hle (hspan ▸ Submodule.mem_top)
      have h10 : (EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)) 0 = 0 := hmemK
      simp at h10
    obtain ⟨j, hj⟩ := hex
    obtain ⟨n, hn⟩ := hmem j
    have hcoord : (v j) 0 = t * (n 0 : ℝ) := by
      rw [hn]
      show (diagonal (wt k t) *ᵥ fun i => (n i : ℝ)) 0 = t * (n 0 : ℝ)
      rw [mulVec_diagonal, wt_zero]
    have hn0 : n 0 ≠ 0 := by
      intro h0
      apply hj
      rw [hcoord, h0]
      simp
    have h1 : (1 : ℝ) ≤ |(n 0 : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |n 0| := Int.one_le_abs hn0
      exact_mod_cast h2
    have h3 : t ≤ |(v j) 0| := by
      rw [hcoord, abs_mul, abs_of_pos ht]
      nlinarith
    have h4 : ‖(v j) 0‖ ≤ ‖v j‖ := PiLp.norm_apply_le (v j) 0
    rw [Real.norm_eq_abs] at h4
    exact h3.trans (h4.trans (hr j))

theorem clause2 : ∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, ∃ g h : SpecialLinearGroup (Fin d) ℝ,
      C * rho d g h < |succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) d
        - succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) d| := by
  intro d hd C
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max C 0 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hCc : C ≤ c := by rw [hc]; exact le_max_left _ _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * c + 2 := ⟨_, rfl⟩
  have hs1 : 1 < s := by rw [hs]; linarith
  have ht1 : 1 ≤ s ^ 2 := by nlinarith
  have htpos : 0 < s ^ 2 := by nlinarith
  have ht0 : s ^ 2 ≠ 0 := htpos.ne'
  refine ⟨dg k (s ^ 2) ht0, 1, ?_⟩
  have hrho0 : 0 ≤ rho (k + 2) (dg k (s ^ 2) ht0) 1 := rho_nonneg (k + 2) (by omega) _ _
  have hrho : rho (k + 2) (dg k (s ^ 2) ht0) 1 ≤ Real.log (s ^ 2) := rho_dg_le k (s ^ 2) ht1 ht0
  have hlog : Real.log (s ^ 2) ≤ 2 * (s - 1) := by
    rw [Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    push_cast
    linarith
  have hlam1 : succMin (k + 2) (lattice (k + 2)
      ((1 : SpecialLinearGroup (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (k + 2)
      ≤ 1 := by
    exact succMin_one_le (k + 2) (by omega)
  have hlamg : s ^ 2 ≤ succMin (k + 2) (lattice (k + 2)
      ((dg k (s ^ 2) ht0 : SpecialLinearGroup (Fin (k + 2)) ℝ) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (k + 2) := by
    exact le_succMin_diag k (s ^ 2) htpos
  have h1 : C * rho (k + 2) (dg k (s ^ 2) ht0) 1 ≤ c * (2 * (s - 1)) :=
    (mul_le_mul_of_nonneg_right hCc hrho0).trans
      (mul_le_mul_of_nonneg_left (hrho.trans hlog) hc0)
  have h2 : c * (2 * (s - 1)) < s ^ 2 - 1 := by
    rw [hs]
    nlinarith
  have h3 : s ^ 2 - 1 ≤ succMin (k + 2) (lattice (k + 2)
      ((dg k (s ^ 2) ht0 : SpecialLinearGroup (Fin (k + 2)) ℝ) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (k + 2)
      - succMin (k + 2) (lattice (k + 2)
      ((1 : SpecialLinearGroup (Fin (k + 2)) ℝ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)) (k + 2) := by
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (h3.trans (le_abs_self _))

end LabB

theorem OMA.solution : type_of% @OMA.S_mo_418855.main :=
  ⟨LabA.clause1, LabB.clause2⟩
