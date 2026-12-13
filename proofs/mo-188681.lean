import OMAStatements.S_mo_188681

open OMA.S_mo_188681

namespace OMA.P_mo_188681

open scoped Matrix

/-! ### 1. The family of 3-dimensional subspaces in C^6 -/

def Wsub (v : Fin 3 → ℂ) : Submodule ℂ (Fin 6 → ℂ) where
  carrier := { x |
    v 0 * x 3 - v 2 * x 2 = 0 ∧
    v 0 * x 4 + v 1 * x 2 = 0 ∧
    v 0 * x 5 + v 2 * x 0 - v 1 * x 1 = 0 ∧
    v 1 * x 3 + v 2 * x 4 = 0 }
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply]; linear_combination hx1 + hy1
    · simp only [Pi.add_apply]; linear_combination hx2 + hy2
    · simp only [Pi.add_apply]; linear_combination hx3 + hy3
    · simp only [Pi.add_apply]; linear_combination hx4 + hy4
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx1
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx2
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx3
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx4

lemma Wsub_smul (v : Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) : Wsub (c • v) = Wsub v := by
  ext x
  simp only [Wsub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨mul_left_cancel₀ hc ?_, mul_left_cancel₀ hc ?_, mul_left_cancel₀ hc ?_,
      mul_left_cancel₀ hc ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination c * h1
    · linear_combination c * h2
    · linear_combination c * h3
    · linear_combination c * h4

noncomputable def equiv0 (v : Fin 3 → ℂ) (hv0 : v 0 ≠ 0) : (Fin 3 → ℂ) ≃ₗ[ℂ] Wsub v where
  toFun y := ⟨![y 0, y 1, y 2, (v 2 / v 0) * y 2, -(v 1 / v 0) * y 2,
      (v 1 * y 1 - v 2 * y 0) / v 0], by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv0]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv0]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv0]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv0]; ring⟩
  invFun x := ![x.1 0, x.1 1, x.1 2]
  map_add' y z := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  map_smul' c y := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨x, h1, h2, h3, h4⟩
    apply Subtype.ext; ext i; fin_cases i
    · simp
    · simp
    · simp
    · change (v 2 / v 0) * x 2 = x 3
      field_simp [hv0]; linear_combination -h1
    · change -(v 1 / v 0) * x 2 = x 4
      field_simp [hv0]; linear_combination -h2
    · change (v 1 * x 1 - v 2 * x 0) / v 0 = x 5
      field_simp [hv0]; linear_combination -h3

noncomputable def equiv1 (v : Fin 3 → ℂ) (hv0 : v 0 = 0) (hv1 : v 1 ≠ 0) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] Wsub v where
  toFun y := ⟨![y 0, (v 2 / v 1) * y 0, 0, -(v 2 / v 1) * y 1, y 1, y 2], by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hv0]
    · simp [hv0]
    · simp only [hv0, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv1]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv1]; ring⟩
  invFun x := ![x.1 0, x.1 4, x.1 5]
  map_add' y z := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  map_smul' c y := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨x, h1, h2, h3, h4⟩
    rw [hv0, zero_mul, zero_add] at h2 h3
    apply Subtype.ext; ext i; fin_cases i
    · simp
    · change (v 2 / v 1) * x 0 = x 1
      field_simp [hv1]; linear_combination h3
    · change (0 : ℂ) = x 2
      exact (mul_eq_zero.mp h2).resolve_left hv1 |>.symm
    · change -(v 2 / v 1) * x 4 = x 3
      field_simp [hv1]; linear_combination -h4
    · simp
    · simp

noncomputable def equiv2 (v : Fin 3 → ℂ) (hv0 : v 0 = 0) (hv2 : v 2 ≠ 0) :
    (Fin 3 → ℂ) ≃ₗ[ℂ] Wsub v where
  toFun y := ⟨![(v 1 / v 2) * y 0, y 0, 0, y 1, -(v 1 / v 2) * y 1, y 2], by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hv0]
    · simp [hv0]
    · simp only [hv0, zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv2]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hv2]; ring⟩
  invFun x := ![x.1 1, x.1 3, x.1 5]
  map_add' y z := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  map_smul' c y := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨x, h1, h2, h3, h4⟩
    rw [hv0, zero_mul, zero_sub] at h1
    rw [hv0, zero_mul, zero_add] at h3
    apply Subtype.ext; ext i; fin_cases i
    · change (v 1 / v 2) * x 1 = x 0
      field_simp [hv2]; linear_combination -h3
    · simp
    · change (0 : ℂ) = x 2
      have h1' : v 2 * x 2 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h1').resolve_left hv2 |>.symm
    · simp
    · change -(v 1 / v 2) * x 3 = x 4
      field_simp [hv2]; linear_combination -h4
    · simp

lemma vec3_ne_zero_cases {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    v 0 ≠ 0 ∨ (v 0 = 0 ∧ v 1 ≠ 0) ∨ (v 0 = 0 ∧ v 2 ≠ 0) := by
  by_cases h0 : v 0 ≠ 0
  · exact Or.inl h0
  · push_neg at h0
    by_cases h1 : v 1 ≠ 0
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · push_neg at h1
      by_cases h2 : v 2 ≠ 0
      · exact Or.inr (Or.inr ⟨h0, h2⟩)
      · push_neg at h2
        exfalso
        apply hv
        ext i; fin_cases i <;> assumption

lemma finrank_Wsub {v : Fin 3 → ℂ} (hv : v ≠ 0) : Module.finrank ℂ (Wsub v) = 3 := by
  rcases vec3_ne_zero_cases hv with h0 | ⟨h0, h1⟩ | ⟨h0, h2⟩
  · rw [← (equiv0 v h0).finrank_eq, Module.finrank_fin_fun]
  · rw [← (equiv1 v h0 h1).finrank_eq, Module.finrank_fin_fun]
  · rw [← (equiv2 v h0 h2).finrank_eq, Module.finrank_fin_fun]

def Wpt (v : Fin 3 → ℂ) (hv : v ≠ 0) : Grassmannian ℂ 3 6 :=
  ⟨Wsub v, finrank_Wsub hv⟩

lemma Wpt_smul (v : Fin 3 → ℂ) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    Wpt (c • v) (smul_ne_zero hc hv) = Wpt v hv := by
  apply Subtype.ext
  exact Wsub_smul v hc

def Xset : Set (Grassmannian ℂ 3 6) :=
  { W | ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), W = Wpt v hv }

/-! ### 2. Base-point-free, pairwise intersecting, no containing hyperplane -/

lemma v100_ne : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := by
  intro h; have := congrFun h 0; norm_num at this

lemma v110_ne : (![1, 1, 0] : Fin 3 → ℂ) ≠ 0 := by
  intro h; have := congrFun h 0; norm_num at this

lemma v101_ne : (![1, 0, 1] : Fin 3 → ℂ) ≠ 0 := by
  intro h; have := congrFun h 0; norm_num at this

lemma Xset_base_point_free : (⨅ W ∈ Xset, W.1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), x ∈ Wsub v := fun v hv => by
    have hle : (⨅ W ∈ Xset, W.1) ≤ Wsub v := iInf₂_le (Wpt v hv) ⟨v, hv, rfl⟩
    exact hle hx
  rcases hmem ![1, 0, 0] v100_ne with ⟨a1, a2, a3, _⟩
  rcases hmem ![1, 1, 0] v110_ne with ⟨_, b2, b3, _⟩
  rcases hmem ![1, 0, 1] v101_ne with ⟨_, _, c3, _⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a1 a2 a3 b2 b3 c3
  ext i; fin_cases i
  · change x 0 = 0; linear_combination c3 - a3
  · change x 1 = 0; linear_combination a3 - b3
  · change x 2 = 0; linear_combination b2 - a2
  · change x 3 = 0; linear_combination a1
  · change x 4 = 0; linear_combination a2
  · change x 5 = 0; linear_combination a3

lemma Xset_pairwise_inter : ∀ W₁ ∈ Xset, ∀ W₂ ∈ Xset, W₁.1 ⊓ W₂.1 ≠ ⊥ := by
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hbot
  change Wsub v₁ ⊓ Wsub v₂ = ⊥ at hbot
  by_cases h1 : v₁ 0 = 0
  · by_cases h2 : v₂ 0 = 0
    · have hx : (![0, 0, 0, 0, 0, 1] : Fin 6 → ℂ) ∈ Wsub v₁ ⊓ Wsub v₂ := by
        constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2]
      rw [hbot, Submodule.mem_bot] at hx
      have := congrFun hx 5
      simp at this
    · let x : Fin 6 → ℂ := ![v₁ 1, v₁ 2, 0, 0, 0, (v₂ 1 * v₁ 2 - v₂ 2 * v₁ 1) / v₂ 0]
      have hx : x ∈ Wsub v₁ ⊓ Wsub v₂ := by
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp [x, h1]
          · simp [x, h1]
          · simp [x, h1]; ring
          · simp [x]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp [x]
          · simp [x]
          · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            field_simp [h2]; ring
          · simp [x]
      rw [hbot, Submodule.mem_bot] at hx
      apply hv₁
      ext i; fin_cases i
      · exact h1
      · simpa [x] using congrFun hx 0
      · simpa [x] using congrFun hx 1
  · by_cases h2 : v₂ 0 = 0
    · let x : Fin 6 → ℂ := ![v₂ 1, v₂ 2, 0, 0, 0, (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) / v₁ 0]
      have hx : x ∈ Wsub v₁ ⊓ Wsub v₂ := by
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp [x]
          · simp [x]
          · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            field_simp [h1]; ring
          · simp [x]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp [x, h2]
          · simp [x, h2]
          · simp [x, h2]; ring
          · simp [x]
      rw [hbot, Submodule.mem_bot] at hx
      apply hv₂
      ext i; fin_cases i
      · exact h2
      · simpa [x] using congrFun hx 0
      · simpa [x] using congrFun hx 1
    · let u : ℂ := v₁ 1 / v₁ 0 - v₂ 1 / v₂ 0
      let w : ℂ := v₁ 2 / v₁ 0 - v₂ 2 / v₂ 0
      by_cases huw : u = 0 ∧ w = 0
      · rcases huw with ⟨hu, hw⟩
        have hrel : v₂ = (v₂ 0 / v₁ 0) • v₁ := by
          ext i; fin_cases i
          · simp [div_mul_cancel₀ _ h1]
          · change v₂ 1 = (v₂ 0 / v₁ 0) * v₁ 1
            have : v₁ 1 / v₁ 0 = v₂ 1 / v₂ 0 := sub_eq_zero.mp hu
            field_simp [h1, h2] at this ⊢; linear_combination -this
          · change v₂ 2 = (v₂ 0 / v₁ 0) * v₁ 2
            have : v₁ 2 / v₁ 0 = v₂ 2 / v₂ 0 := sub_eq_zero.mp hw
            field_simp [h1, h2] at this ⊢; linear_combination -this
        have heq : Wsub v₂ = Wsub v₁ := by
          rw [hrel, Wsub_smul v₁ (div_ne_zero h2 h1)]
        rw [heq, inf_idem] at hbot
        have hfr := finrank_Wsub hv₁
        rw [hbot, finrank_bot] at hfr
        omega
      · let x : Fin 6 → ℂ := ![u, w, 0, 0, 0, (v₁ 1 * w - v₁ 2 * u) / v₁ 0]
        have hx : x ∈ Wsub v₁ ⊓ Wsub v₂ := by
          constructor
          · refine ⟨?_, ?_, ?_, ?_⟩
            · simp [x]
            · simp [x]
            · simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              field_simp [h1]; ring
            · simp [x]
          · refine ⟨?_, ?_, ?_, ?_⟩
            · simp [x]
            · simp [x]
            · simp only [x, u, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              field_simp [h1, h2]; ring
            · simp [x]
        rw [hbot, Submodule.mem_bot] at hx
        apply huw
        exact ⟨by simpa [x] using congrFun hx 0, by simpa [x] using congrFun hx 1⟩

lemma Xset_no_hyperplane :
    ¬ ∃ H : Submodule ℂ (Fin 6 → ℂ), Module.finrank ℂ H = 5 ∧ ∀ W ∈ Xset, W.1 ≤ H := by
  rintro ⟨H, hHfr, hHle⟩
  have h100 : Wsub ![1, 0, 0] ≤ H := hHle (Wpt ![1, 0, 0] v100_ne) ⟨![1, 0, 0], v100_ne, rfl⟩
  have h110 : Wsub ![1, 1, 0] ≤ H := hHle (Wpt ![1, 1, 0] v110_ne) ⟨![1, 1, 0], v110_ne, rfl⟩
  have h101 : Wsub ![1, 0, 1] ≤ H := hHle (Wpt ![1, 0, 1] v101_ne) ⟨![1, 0, 1], v101_ne, rfl⟩
  have he0 : Pi.single (0 : Fin 6) (1 : ℂ) ∈ H :=
    h100 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he1 : Pi.single (1 : Fin 6) (1 : ℂ) ∈ H :=
    h100 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he2 : Pi.single (2 : Fin 6) (1 : ℂ) ∈ H :=
    h100 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he23 : Pi.single (2 : Fin 6) (1 : ℂ) + Pi.single (3 : Fin 6) (1 : ℂ) ∈ H :=
    h101 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he3 : Pi.single (3 : Fin 6) (1 : ℂ) ∈ H := by
    have := H.sub_mem he23 he2; simpa using this
  have he24 : Pi.single (2 : Fin 6) (1 : ℂ) - Pi.single (4 : Fin 6) (1 : ℂ) ∈ H :=
    h110 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he4 : Pi.single (4 : Fin 6) (1 : ℂ) ∈ H := by
    have := H.sub_mem he2 he24; simpa using this
  have he15 : Pi.single (1 : Fin 6) (1 : ℂ) + Pi.single (5 : Fin 6) (1 : ℂ) ∈ H :=
    h110 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)
  have he5 : Pi.single (5 : Fin 6) (1 : ℂ) ∈ H := by
    have := H.sub_mem he15 he1; simpa using this
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin 6, x i • Pi.single i (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem H fun i _ => H.smul_mem (x i) ?_
    fin_cases i
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
  rw [htop, finrank_top, Module.finrank_fin_fun] at hHfr
  omega

/-! ### 3. Plucker coordinates and the Veronese parametrization -/

def mkIdx (a b c : Fin 6) (hab : a < b) (hbc : b < c) : PluckerIdx 3 6 :=
  ⟨![a, b, c], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lt_trans hab hbc]⟩

def I012 : PluckerIdx 3 6 := mkIdx 0 1 2 (by decide) (by decide)
def I013 : PluckerIdx 3 6 := mkIdx 0 1 3 (by decide) (by decide)
def I014 : PluckerIdx 3 6 := mkIdx 0 1 4 (by decide) (by decide)
def I015 : PluckerIdx 3 6 := mkIdx 0 1 5 (by decide) (by decide)
def I023 : PluckerIdx 3 6 := mkIdx 0 2 3 (by decide) (by decide)
def I024 : PluckerIdx 3 6 := mkIdx 0 2 4 (by decide) (by decide)
def I025 : PluckerIdx 3 6 := mkIdx 0 2 5 (by decide) (by decide)
def I034 : PluckerIdx 3 6 := mkIdx 0 3 4 (by decide) (by decide)
def I035 : PluckerIdx 3 6 := mkIdx 0 3 5 (by decide) (by decide)
def I045 : PluckerIdx 3 6 := mkIdx 0 4 5 (by decide) (by decide)
def I123 : PluckerIdx 3 6 := mkIdx 1 2 3 (by decide) (by decide)
def I124 : PluckerIdx 3 6 := mkIdx 1 2 4 (by decide) (by decide)
def I125 : PluckerIdx 3 6 := mkIdx 1 2 5 (by decide) (by decide)
def I134 : PluckerIdx 3 6 := mkIdx 1 3 4 (by decide) (by decide)
def I135 : PluckerIdx 3 6 := mkIdx 1 3 5 (by decide) (by decide)
def I145 : PluckerIdx 3 6 := mkIdx 1 4 5 (by decide) (by decide)
def I234 : PluckerIdx 3 6 := mkIdx 2 3 4 (by decide) (by decide)
def I235 : PluckerIdx 3 6 := mkIdx 2 3 5 (by decide) (by decide)
def I245 : PluckerIdx 3 6 := mkIdx 2 4 5 (by decide) (by decide)
def I345 : PluckerIdx 3 6 := mkIdx 3 4 5 (by decide) (by decide)

def veroneseVec (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) : ℂ :=
  match I.1 0, I.1 1, I.1 2 with
  | 0, 1, 2 => v 0 * v 0
  | 0, 1, 3 => v 0 * v 2
  | 0, 1, 4 => -(v 0 * v 1)
  | 0, 2, 5 => -(v 0 * v 1)
  | 1, 2, 5 => -(v 0 * v 2)
  | 0, 3, 5 => -(v 1 * v 2)
  | 0, 4, 5 => v 1 * v 1
  | 1, 3, 5 => -(v 2 * v 2)
  | 1, 4, 5 => v 1 * v 2
  | _, _, _ => 0

lemma eval_smul_of_isHomogeneous {ι : Type*} [Fintype ι] {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (c • x) f = c ^ d * MvPolynomial.eval x f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    have hcoeff : MvPolynomial.coeff m f ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hprod : ∏ i : ι, (c • x) i ^ m i = c ^ d * ∏ i : ι, x i ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

lemma eval_rep_mk_eq_zero_iff {ι : Type*} [Fintype ι] {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) {p : ι → ℂ} (hp : p ≠ 0) :
    MvPolynomial.eval (Projectivization.mk ℂ p hp).rep f = 0 ↔ MvPolynomial.eval p f = 0 := by
  rcases Projectivization.exists_smul_eq_mk_rep ℂ p hp with ⟨a, ha⟩
  rw [← ha]
  have hsmul : (a • p : ι → ℂ) = (a : ℂ) • p := rfl
  rw [hsmul, eval_smul_of_isHomogeneous hf (a : ℂ) p]
  simp [Units.ne_zero]

lemma pluckerVec_eq_smul_of_basis (W : Grassmannian ℂ 3 6) (u : Module.Basis (Fin 3) ℂ W.1) :
    ∃ c : ℂ, c ≠ 0 ∧
      pluckerVec W = c • (fun I : PluckerIdx 3 6 => Matrix.det (fun i j => (u i).1 (I.1 j))) := by
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  let C : Matrix (Fin 3) (Fin 3) ℂ := fun i k => u.repr (b i) k
  let D : Matrix (Fin 3) (Fin 3) ℂ := fun k l => b.repr (u k) l
  have hCD : C * D = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin 3, u.repr (b i) k • u k = b i := u.sum_repr (b i)
    have hrepr := congrArg (fun z => b.repr z l) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    simpa [C, D, eq_comm] using hrepr
  have hdet_ne : C.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hCD
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
    exact zero_ne_one this
  refine ⟨C.det, hdet_ne, ?_⟩
  ext I
  simp only [pluckerVec, b, Pi.smul_apply, smul_eq_mul]
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun k j => (u k).1 (I.1 j)
  have hmat : (fun i j => (b i).1 (I.1 j)) = C * M := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : b i = ∑ k : Fin 3, C i k • u k := (u.sum_repr (b i)).symm
    have := congrArg (fun z : W.1 => z.1 (I.1 j)) hsum
    simpa [M] using this
  rw [hmat, Matrix.det_mul]

lemma pluckerIdx_cases (I : PluckerIdx 3 6) :
    I = I012 ∨ I = I013 ∨ I = I014 ∨ I = I015 ∨ I = I023 ∨
    I = I024 ∨ I = I025 ∨ I = I034 ∨ I = I035 ∨ I = I045 ∨
    I = I123 ∨ I = I124 ∨ I = I125 ∨ I = I134 ∨ I = I135 ∨
    I = I145 ∨ I = I234 ∨ I = I235 ∨ I = I245 ∨ I = I345 := by
  rcases I with ⟨f, hf⟩
  have h01 : f 0 < f 1 := hf (by decide)
  have h12 : f 1 < f 2 := hf (by decide)
  have hmk : ∀ a b c hab hbc, f 0 = a → f 1 = b → f 2 = c →
      (⟨f, hf⟩ : PluckerIdx 3 6) = mkIdx a b c hab hbc := by
    intro a b c hab hbc h0 h1 h2
    apply Subtype.ext; ext k; fin_cases k <;> simp [mkIdx, h0, h1, h2]
  generalize ha : f 0 = a at h01
  generalize hb : f 1 = b at h01 h12
  generalize hc : f 2 = c at h12
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | (exfalso; revert h01 h12; decide)
    | (simp only [I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
        I123, I124, I125, I134, I135, I145, I234, I235, I245, I345]
       repeat first | (left; exact hmk _ _ _ _ _ ha hb hc) | right
       try exact hmk _ _ _ _ _ ha hb hc)

lemma pluckerVec_Wpt_0 (v : Fin 3 → ℂ) (hv : v ≠ 0) (h0 : v 0 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pluckerVec (Wpt v hv) = c • veroneseVec v := by
  let u : Module.Basis (Fin 3) ℂ (Wsub v) := (Pi.basisFun ℂ (Fin 3)).map (equiv0 v h0)
  have hu0 : (u 0).1 = ![1, 0, 0, 0, 0, -v 2 / v 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv0]
  have hu1 : (u 1).1 = ![0, 1, 0, 0, 0, v 1 / v 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv0]
  have hu2 : (u 2).1 = ![0, 0, 1, v 2 / v 0, -(v 1 / v 0), 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv0]
  rcases pluckerVec_eq_smul_of_basis (Wpt v hv) u with ⟨c, hc, hpl⟩
  refine ⟨c / (v 0 * v 0), div_ne_zero hc (mul_ne_zero h0 h0), ?_⟩
  rw [hpl]
  ext I
  simp only [Pi.smul_apply, smul_eq_mul]
  have hdet : Matrix.det (fun i j => (u i).1 (I.1 j)) = veroneseVec v I / (v 0 * v 0) := by
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine (Matrix.det_fin_three _).trans ?_
      simp [hu0, hu1, hu2, veroneseVec,
        I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
        I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx]
      try field_simp [h0]
      try ring
  calc c * Matrix.det (fun i j => (u i).1 (I.1 j))
      = c * (veroneseVec v I / (v 0 * v 0)) := congrArg (c * ·) hdet
    _ = c / (v 0 * v 0) * veroneseVec v I := by ring

lemma pluckerVec_Wpt_1 (v : Fin 3 → ℂ) (hv : v ≠ 0) (h0 : v 0 = 0) (h1 : v 1 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pluckerVec (Wpt v hv) = c • veroneseVec v := by
  let u : Module.Basis (Fin 3) ℂ (Wsub v) := (Pi.basisFun ℂ (Fin 3)).map (equiv1 v h0 h1)
  have hu0 : (u 0).1 = ![1, v 2 / v 1, 0, 0, 0, 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv1]
  have hu1 : (u 1).1 = ![0, 0, 0, -(v 2 / v 1), 1, 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv1]
  have hu2 : (u 2).1 = ![0, 0, 0, 0, 0, 1] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv1]
  rcases pluckerVec_eq_smul_of_basis (Wpt v hv) u with ⟨c, hc, hpl⟩
  refine ⟨c / (v 1 * v 1), div_ne_zero hc (mul_ne_zero h1 h1), ?_⟩
  rw [hpl]
  ext I
  simp only [Pi.smul_apply, smul_eq_mul]
  have hdet : Matrix.det (fun i j => (u i).1 (I.1 j)) = veroneseVec v I / (v 1 * v 1) := by
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine (Matrix.det_fin_three _).trans ?_
      simp [hu0, hu1, hu2, veroneseVec,
        I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
        I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx, h0]
      try field_simp [h1]
      try ring
  calc c * Matrix.det (fun i j => (u i).1 (I.1 j))
      = c * (veroneseVec v I / (v 1 * v 1)) := congrArg (c * ·) hdet
    _ = c / (v 1 * v 1) * veroneseVec v I := by ring

lemma pluckerVec_Wpt_2 (v : Fin 3 → ℂ) (hv : v ≠ 0) (h0 : v 0 = 0) (h2 : v 2 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pluckerVec (Wpt v hv) = c • veroneseVec v := by
  let u : Module.Basis (Fin 3) ℂ (Wsub v) := (Pi.basisFun ℂ (Fin 3)).map (equiv2 v h0 h2)
  have hu0 : (u 0).1 = ![v 1 / v 2, 1, 0, 0, 0, 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv2]
  have hu1 : (u 1).1 = ![0, 0, 0, 1, -(v 1 / v 2), 0] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv2]
  have hu2 : (u 2).1 = ![0, 0, 0, 0, 0, 1] := by
    dsimp only [u]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j; fin_cases j <;> simp [equiv2]
  rcases pluckerVec_eq_smul_of_basis (Wpt v hv) u with ⟨c, hc, hpl⟩
  refine ⟨-(c / (v 2 * v 2)), neg_ne_zero.mpr (div_ne_zero hc (mul_ne_zero h2 h2)), ?_⟩
  rw [hpl]
  ext I
  simp only [Pi.smul_apply, smul_eq_mul]
  have hdet : Matrix.det (fun i j => (u i).1 (I.1 j)) = -(veroneseVec v I / (v 2 * v 2)) := by
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine (Matrix.det_fin_three _).trans ?_
      simp [hu0, hu1, hu2, veroneseVec,
        I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
        I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx, h0]
      try field_simp [h2]
      try ring
  calc c * Matrix.det (fun i j => (u i).1 (I.1 j))
      = c * -(veroneseVec v I / (v 2 * v 2)) := congrArg (c * ·) hdet
    _ = -(c / (v 2 * v 2)) * veroneseVec v I := by ring

lemma pluckerVec_Wpt (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pluckerVec (Wpt v hv) = c • veroneseVec v := by
  rcases vec3_ne_zero_cases hv with h0 | ⟨h0, h1⟩ | ⟨h0, h2⟩
  · exact pluckerVec_Wpt_0 v hv h0
  · exact pluckerVec_Wpt_1 v hv h0 h1
  · exact pluckerVec_Wpt_2 v hv h0 h2

/-! ### 4. Recovering W from its Plucker coordinates -/

lemma basis_with_id_cols (W : Grassmannian ℂ 3 6) (I : PluckerIdx 3 6)
    (hI : pluckerVec W I ≠ 0) :
    ∃ (u : Module.Basis (Fin 3) ℂ W.1),
      ∀ i j : Fin 3, (u i).1 (I.1 j) = if i = j then 1 else 0 := by
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (b i).1 (I.1 j)
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hI
  let Ainv : Matrix (Fin 3) (Fin 3) ℂ := A⁻¹
  have hmul_right : Ainv * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hmul_left : A * Ainv = 1 := Matrix.mul_nonsing_inv A hAdet
  let e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearEquiv.ofLinear (Matrix.toLin' Ainv.transpose) (Matrix.toLin' A.transpose)
      (LinearMap.ext fun v => by
        simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul_left])
      (LinearMap.ext fun v => by
        simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul_right])
  let u : Module.Basis (Fin 3) ℂ W.1 := b.map (b.equivFun.trans (e.trans b.equivFun.symm))
  refine ⟨u, ?_⟩
  intro i j
  have hui : u i = ∑ k : Fin 3, Ainv i k • b k := by
    simp only [u, Module.Basis.map_apply, LinearEquiv.trans_apply, Module.Basis.equivFun_self]
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  have hval := congrArg (fun z : W.1 => z.1 (I.1 j)) hui
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  rw [hval]
  have hmul_ij := congrFun (congrFun hmul_right i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul_ij
  exact hmul_ij

lemma eq_Wpt_of_pluckerVec_eq_smul (W : Grassmannian ℂ 3 6) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (c : ℂ) (hc : c ≠ 0) (hpl : pluckerVec W = c • veroneseVec v) :
    W = Wpt v hv := by
  have hle_eq : W.1 ≤ Wsub v → W = Wpt v hv := by
    intro hle
    apply Subtype.ext
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [W.2, (Wpt v hv).2])
  rcases vec3_ne_zero_cases hv with h0 | ⟨h0, h1⟩ | ⟨h0, h2⟩
  · have hI : pluckerVec W I012 ≠ 0 := by
      rw [hpl, Pi.smul_apply, smul_eq_mul]
      simp [veroneseVec, I012, mkIdx, hc, h0]
    rcases basis_with_id_cols W I012 hI with ⟨u, hu⟩
    rcases pluckerVec_eq_smul_of_basis W u with ⟨c', hc', hpl'⟩
    have hratio : ∀ J : PluckerIdx 3 6,
        Matrix.det (fun i j => (u i).1 (J.1 j)) = veroneseVec v J / (v 0 * v 0) := by
      have h012 : c * (v 0 * v 0) = c' := by
        have h1' := congrFun hpl I012
        have h2' := congrFun hpl' I012
        have hd : Matrix.det (fun i j => (u i).1 (I012.1 j)) = 1 := by
          have : (fun i j => (u i).1 (I012.1 j)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext i j; simp [hu i j, Matrix.one_apply]
          rw [this, Matrix.det_one]
        simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
        rw [hd, mul_one] at h2'
        rw [h2'] at h1'
        simp only [veroneseVec, I012, mkIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1'
        exact h1'.symm
      intro J
      have h1' := congrFun hpl J
      have h2' := congrFun hpl' J
      simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
      apply mul_left_cancel₀ hc'
      rw [← h2', h1', ← h012]
      field_simp [h0]
    have hu00 : (u 0).1 0 = 1 := by simpa [I012, mkIdx] using hu 0 0
    have hu01 : (u 0).1 1 = 0 := by simpa [I012, mkIdx] using hu 0 1
    have hu02 : (u 0).1 2 = 0 := by simpa [I012, mkIdx] using hu 0 2
    have hu10 : (u 1).1 0 = 0 := by simpa [I012, mkIdx] using hu 1 0
    have hu11 : (u 1).1 1 = 1 := by simpa [I012, mkIdx] using hu 1 1
    have hu12 : (u 1).1 2 = 0 := by simpa [I012, mkIdx] using hu 1 2
    have hu20 : (u 2).1 0 = 0 := by simpa [I012, mkIdx] using hu 2 0
    have hu21 : (u 2).1 1 = 0 := by simpa [I012, mkIdx] using hu 2 1
    have hu22 : (u 2).1 2 = 1 := by simpa [I012, mkIdx] using hu 2 2
    have h013 := (Matrix.det_fin_three _).symm.trans (hratio I013)
    have h014 := (Matrix.det_fin_three _).symm.trans (hratio I014)
    have h015 := (Matrix.det_fin_three _).symm.trans (hratio I015)
    have h023 := (Matrix.det_fin_three _).symm.trans (hratio I023)
    have h024 := (Matrix.det_fin_three _).symm.trans (hratio I024)
    have h025 := (Matrix.det_fin_three _).symm.trans (hratio I025)
    have h123 := (Matrix.det_fin_three _).symm.trans (hratio I123)
    have h124 := (Matrix.det_fin_three _).symm.trans (hratio I124)
    have h125 := (Matrix.det_fin_three _).symm.trans (hratio I125)
    simp [veroneseVec, I013, I014, I015, I023, I024, I025,
      I123, I124, I125, mkIdx, hu00, hu01, hu02, hu10, hu11, hu12, hu20, hu21, hu22] at h013 h014 h015 h023 h024 h025 h123 h124 h125
    have h0_mem : (u 0).1 ∈ Wsub v := by
      have a3 : (u 0).1 3 = 0 := h123
      have a4 : (u 0).1 4 = 0 := h124
      have a5 : (u 0).1 5 = -(v 0 * v 2) / (v 0 * v 0) := by linear_combination h125
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hu02, a3]
      · simp [hu02, a4]
      · simp only [hu00, hu01, a5]; field_simp [h0]; ring
      · simp [a3, a4]
    have h1_mem : (u 1).1 ∈ Wsub v := by
      have a3 : (u 1).1 3 = 0 := h023
      have a4 : (u 1).1 4 = 0 := h024
      have a5 : (u 1).1 5 = (v 0 * v 1) / (v 0 * v 0) := by linear_combination -h025
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hu12, a3]
      · simp [hu12, a4]
      · simp only [hu10, hu11, a5]; field_simp [h0]; ring
      · simp [a3, a4]
    have h2_mem : (u 2).1 ∈ Wsub v := by
      have a3 : (u 2).1 3 = (v 0 * v 2) / (v 0 * v 0) := by linear_combination h013
      have a4 : (u 2).1 4 = -(v 0 * v 1) / (v 0 * v 0) := by linear_combination h014
      have a5 : (u 2).1 5 = 0 := h015
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hu22, a3]; field_simp [h0]; ring
      · simp only [hu22, a4]; field_simp [h0]; ring
      · simp [hu20, hu21, a5]
      · simp only [a3, a4]; field_simp [h0]; ring
    apply hle_eq
    intro x hx
    have hsum : (⟨x, hx⟩ : W.1) = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • u i := (u.sum_repr ⟨x, hx⟩).symm
    have hx' : x = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • (u i).1 := by
      have h1' := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1'
    rw [hx']
    refine Submodule.sum_mem (Wsub v) fun i _ => (Wsub v).smul_mem _ ?_
    fin_cases i
    · exact h0_mem
    · exact h1_mem
    · exact h2_mem
  · have hI : pluckerVec W I045 ≠ 0 := by
      rw [hpl, Pi.smul_apply, smul_eq_mul]
      simp [veroneseVec, I045, mkIdx, hc, h1]
    rcases basis_with_id_cols W I045 hI with ⟨u, hu⟩
    rcases pluckerVec_eq_smul_of_basis W u with ⟨c', hc', hpl'⟩
    have hratio : ∀ J : PluckerIdx 3 6,
        Matrix.det (fun i j => (u i).1 (J.1 j)) = veroneseVec v J / (v 1 * v 1) := by
      have h045 : c * (v 1 * v 1) = c' := by
        have h1' := congrFun hpl I045
        have h2' := congrFun hpl' I045
        have hd : Matrix.det (fun i j => (u i).1 (I045.1 j)) = 1 := by
          have : (fun i j => (u i).1 (I045.1 j)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext i j; simp [hu i j, Matrix.one_apply]
          rw [this, Matrix.det_one]
        simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
        rw [hd, mul_one] at h2'
        rw [h2'] at h1'
        simp only [veroneseVec, I045, mkIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1'
        exact h1'.symm
      intro J
      have h1' := congrFun hpl J
      have h2' := congrFun hpl' J
      simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
      apply mul_left_cancel₀ hc'
      rw [← h2', h1', ← h045]
      field_simp [h1]
    have hu00 : (u 0).1 0 = 1 := by simpa [I045, mkIdx] using hu 0 0
    have hu04 : (u 0).1 4 = 0 := by simpa [I045, mkIdx] using hu 0 1
    have hu05 : (u 0).1 5 = 0 := by simpa [I045, mkIdx] using hu 0 2
    have hu10 : (u 1).1 0 = 0 := by simpa [I045, mkIdx] using hu 1 0
    have hu14 : (u 1).1 4 = 1 := by simpa [I045, mkIdx] using hu 1 1
    have hu15 : (u 1).1 5 = 0 := by simpa [I045, mkIdx] using hu 1 2
    have hu20 : (u 2).1 0 = 0 := by simpa [I045, mkIdx] using hu 2 0
    have hu24 : (u 2).1 4 = 0 := by simpa [I045, mkIdx] using hu 2 1
    have hu25 : (u 2).1 5 = 1 := by simpa [I045, mkIdx] using hu 2 2
    have h014 := (Matrix.det_fin_three _).symm.trans (hratio I014)
    have h015 := (Matrix.det_fin_three _).symm.trans (hratio I015)
    have h145 := (Matrix.det_fin_three _).symm.trans (hratio I145)
    have h024 := (Matrix.det_fin_three _).symm.trans (hratio I024)
    have h025 := (Matrix.det_fin_three _).symm.trans (hratio I025)
    have h245 := (Matrix.det_fin_three _).symm.trans (hratio I245)
    have h034 := (Matrix.det_fin_three _).symm.trans (hratio I034)
    have h035 := (Matrix.det_fin_three _).symm.trans (hratio I035)
    have h345 := (Matrix.det_fin_three _).symm.trans (hratio I345)
    simp [veroneseVec, I014, I015, I145, I024, I025, I245,
      I034, I035, I345, mkIdx, hu00, hu04, hu05, hu10, hu14, hu15, hu20, hu24, hu25, h0] at h014 h015 h145 h024 h025 h245 h034 h035 h345
    have h0_mem : (u 0).1 ∈ Wsub v := by
      have a1 : (u 0).1 1 = (v 1 * v 2) / (v 1 * v 1) := h145
      have a2 : (u 0).1 2 = 0 := h245
      have a3 : (u 0).1 3 = 0 := h345
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp only [h0, hu00, a1]; field_simp [h1]; ring
      · simp [hu04, a3]
    have h1_mem : (u 1).1 ∈ Wsub v := by
      have a1 : (u 1).1 1 = 0 := h015
      have a2 : (u 1).1 2 = 0 := h025
      have a3 : (u 1).1 3 = -(v 1 * v 2) / (v 1 * v 1) := h035
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp [h0, hu10, a1]
      · simp only [hu14, a3]; field_simp [h1]; ring
    have h2_mem : (u 2).1 ∈ Wsub v := by
      have a1 : (u 2).1 1 = 0 := h014
      have a2 : (u 2).1 2 = 0 := h024
      have a3 : (u 2).1 3 = 0 := h034
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp [h0, hu20, a1]
      · simp [hu24, a3]
    apply hle_eq
    intro x hx
    have hsum : (⟨x, hx⟩ : W.1) = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • u i := (u.sum_repr ⟨x, hx⟩).symm
    have hx' : x = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • (u i).1 := by
      have h1' := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1'
    rw [hx']
    refine Submodule.sum_mem (Wsub v) fun i _ => (Wsub v).smul_mem _ ?_
    fin_cases i
    · exact h0_mem
    · exact h1_mem
    · exact h2_mem
  · have hI : pluckerVec W I135 ≠ 0 := by
      rw [hpl, Pi.smul_apply, smul_eq_mul]
      simp [veroneseVec, I135, mkIdx, hc, h2]
    rcases basis_with_id_cols W I135 hI with ⟨u, hu⟩
    rcases pluckerVec_eq_smul_of_basis W u with ⟨c', hc', hpl'⟩
    have hratio : ∀ J : PluckerIdx 3 6,
        Matrix.det (fun i j => (u i).1 (J.1 j)) = -(veroneseVec v J / (v 2 * v 2)) := by
      have h135 : c * -(v 2 * v 2) = c' := by
        have h1' := congrFun hpl I135
        have h2' := congrFun hpl' I135
        have hd : Matrix.det (fun i j => (u i).1 (I135.1 j)) = 1 := by
          have : (fun i j => (u i).1 (I135.1 j)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext i j; simp [hu i j, Matrix.one_apply]
          rw [this, Matrix.det_one]
        simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
        rw [hd, mul_one] at h2'
        rw [h2'] at h1'
        simp only [veroneseVec, I135, mkIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h1'
        exact h1'.symm
      intro J
      have h1' := congrFun hpl J
      have h2' := congrFun hpl' J
      simp only [Pi.smul_apply, smul_eq_mul] at h1' h2'
      apply mul_left_cancel₀ hc'
      rw [← h2', h1', ← h135]
      field_simp [h2]
    have hu01 : (u 0).1 1 = 1 := by simpa [I135, mkIdx] using hu 0 0
    have hu03 : (u 0).1 3 = 0 := by simpa [I135, mkIdx] using hu 0 1
    have hu05 : (u 0).1 5 = 0 := by simpa [I135, mkIdx] using hu 0 2
    have hu11 : (u 1).1 1 = 0 := by simpa [I135, mkIdx] using hu 1 0
    have hu13 : (u 1).1 3 = 1 := by simpa [I135, mkIdx] using hu 1 1
    have hu15 : (u 1).1 5 = 0 := by simpa [I135, mkIdx] using hu 1 2
    have hu21 : (u 2).1 1 = 0 := by simpa [I135, mkIdx] using hu 2 0
    have hu23 : (u 2).1 3 = 0 := by simpa [I135, mkIdx] using hu 2 1
    have hu25 : (u 2).1 5 = 1 := by simpa [I135, mkIdx] using hu 2 2
    have h013 := (Matrix.det_fin_three _).symm.trans (hratio I013)
    have h015 := (Matrix.det_fin_three _).symm.trans (hratio I015)
    have h035 := (Matrix.det_fin_three _).symm.trans (hratio I035)
    have h123 := (Matrix.det_fin_three _).symm.trans (hratio I123)
    have h125 := (Matrix.det_fin_three _).symm.trans (hratio I125)
    have h235 := (Matrix.det_fin_three _).symm.trans (hratio I235)
    have h134 := (Matrix.det_fin_three _).symm.trans (hratio I134)
    have h145 := (Matrix.det_fin_three _).symm.trans (hratio I145)
    have h345 := (Matrix.det_fin_three _).symm.trans (hratio I345)
    simp [veroneseVec, I013, I015, I035, I123, I125, I235,
      I134, I145, I345, mkIdx, hu01, hu03, hu05, hu11, hu13, hu15, hu21, hu23, hu25, h0] at h013 h015 h035 h123 h125 h235 h134 h145 h345
    have h0_mem : (u 0).1 ∈ Wsub v := by
      have a0 : (u 0).1 0 = (v 1 * v 2) / (v 2 * v 2) := by linear_combination h035
      have a2 : (u 0).1 2 = 0 := h235
      have a4 : (u 0).1 4 = 0 := h345
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp only [h0, hu01, a0]; field_simp [h2]; ring
      · simp [hu03, a4]
    have h1_mem : (u 1).1 ∈ Wsub v := by
      have a0 : (u 1).1 0 = 0 := h015
      have a2 : (u 1).1 2 = 0 := h125
      have a4 : (u 1).1 4 = -((v 1 * v 2) / (v 2 * v 2)) := h145
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp [h0, hu11, a0]
      · simp only [hu13, a4]; field_simp [h2]; ring
    have h2_mem : (u 2).1 ∈ Wsub v := by
      have a0 : (u 2).1 0 = 0 := h013
      have a2 : (u 2).1 2 = 0 := h123
      have a4 : (u 2).1 4 = 0 := h134
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h0, a2]
      · simp [h0, a2]
      · simp [h0, hu21, a0]
      · simp [hu23, a4]
    apply hle_eq
    intro x hx
    have hsum : (⟨x, hx⟩ : W.1) = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • u i := (u.sum_repr ⟨x, hx⟩).symm
    have hx' : x = ∑ i : Fin 3, u.repr ⟨x, hx⟩ i • (u i).1 := by
      have h1' := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1'
    rw [hx']
    refine Submodule.sum_mem (Wsub v) fun i _ => (Wsub v).smul_mem _ ?_
    fin_cases i
    · exact h0_mem
    · exact h1_mem
    · exact h2_mem

/-! ### 5. Xset is Zariski-closed in Gr(3, 6) -/

def veroneseEqs : Set (MvPolynomial (PluckerIdx 3 6) ℂ) :=
  { MvPolynomial.X I015, MvPolynomial.X I023, MvPolynomial.X I024,
    MvPolynomial.X I034, MvPolynomial.X I123, MvPolynomial.X I124,
    MvPolynomial.X I134, MvPolynomial.X I234, MvPolynomial.X I235,
    MvPolynomial.X I245, MvPolynomial.X I345,
    MvPolynomial.X I014 - MvPolynomial.X I025,
    MvPolynomial.X I013 + MvPolynomial.X I125,
    MvPolynomial.X I035 + MvPolynomial.X I145,
    MvPolynomial.X I012 * MvPolynomial.X I045 - MvPolynomial.X I014 * MvPolynomial.X I014,
    -(MvPolynomial.X I012 * MvPolynomial.X I135) - MvPolynomial.X I013 * MvPolynomial.X I013,
    -(MvPolynomial.X I045 * MvPolynomial.X I135) - MvPolynomial.X I145 * MvPolynomial.X I145,
    MvPolynomial.X I012 * MvPolynomial.X I145 + MvPolynomial.X I014 * MvPolynomial.X I013,
    MvPolynomial.X I014 * MvPolynomial.X I135 - MvPolynomial.X I013 * MvPolynomial.X I145,
    MvPolynomial.X I013 * MvPolynomial.X I045 + MvPolynomial.X I014 * MvPolynomial.X I145 }

lemma veroneseEqs_hom : ∀ f ∈ veroneseEqs, ∃ d : ℕ, MvPolynomial.IsHomogeneous f d := by
  have h1 : ∀ I : PluckerIdx 3 6,
      MvPolynomial.IsHomogeneous (MvPolynomial.X I : MvPolynomial (PluckerIdx 3 6) ℂ) 1 :=
    fun I => MvPolynomial.isHomogeneous_X ℂ I
  have h2 : ∀ I J : PluckerIdx 3 6,
      MvPolynomial.IsHomogeneous
        (MvPolynomial.X I * MvPolynomial.X J : MvPolynomial (PluckerIdx 3 6) ℂ) 2 :=
    fun I J => (h1 I).mul (h1 J)
  intro f hf
  simp only [veroneseEqs, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, h1 _⟩
  · exact ⟨1, (h1 _).sub (h1 _)⟩
  · exact ⟨1, (h1 _).add (h1 _)⟩
  · exact ⟨1, (h1 _).add (h1 _)⟩
  · exact ⟨2, (h2 _ _).sub (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).neg.sub (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).neg.sub (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).add (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).sub (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).add (h2 _ _)⟩

lemma eval_veroneseEqs_veroneseVec (v : Fin 3 → ℂ) :
    ∀ f ∈ veroneseEqs, MvPolynomial.eval (veroneseVec v) f = 0 := by
  intro f hf
  simp only [veroneseEqs, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [map_sub, map_add, map_mul, map_neg, MvPolynomial.eval_X]
    simp [veroneseVec, I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
      I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx]
    try ring

lemma exists_veroneseVec_of_eval_veroneseEqs {p : PluckerIdx 3 6 → ℂ} (hp : p ≠ 0)
    (heq : ∀ f ∈ veroneseEqs, MvPolynomial.eval p f = 0) :
    ∃ (v : Fin 3 → ℂ), v ≠ 0 ∧ p = veroneseVec v := by
  have hmem : ∀ f, f ∈ veroneseEqs → MvPolynomial.eval p f = 0 := heq
  have h015 : p I015 = 0 := by
    have := hmem (MvPolynomial.X I015) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h023 : p I023 = 0 := by
    have := hmem (MvPolynomial.X I023) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h024 : p I024 = 0 := by
    have := hmem (MvPolynomial.X I024) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h034 : p I034 = 0 := by
    have := hmem (MvPolynomial.X I034) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h123 : p I123 = 0 := by
    have := hmem (MvPolynomial.X I123) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h124 : p I124 = 0 := by
    have := hmem (MvPolynomial.X I124) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h134 : p I134 = 0 := by
    have := hmem (MvPolynomial.X I134) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h234 : p I234 = 0 := by
    have := hmem (MvPolynomial.X I234) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h235 : p I235 = 0 := by
    have := hmem (MvPolynomial.X I235) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h245 : p I245 = 0 := by
    have := hmem (MvPolynomial.X I245) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have h345 : p I345 = 0 := by
    have := hmem (MvPolynomial.X I345) (by simp [veroneseEqs]); rwa [MvPolynomial.eval_X] at this
  have hl1 : p I014 - p I025 = 0 := by
    have := hmem (MvPolynomial.X I014 - MvPolynomial.X I025) (by simp [veroneseEqs])
    simp only [map_sub, MvPolynomial.eval_X] at this; exact this
  have hl2 : p I013 + p I125 = 0 := by
    have := hmem (MvPolynomial.X I013 + MvPolynomial.X I125) (by simp [veroneseEqs])
    simp only [map_add, MvPolynomial.eval_X] at this; exact this
  have hl3 : p I035 + p I145 = 0 := by
    have := hmem (MvPolynomial.X I035 + MvPolynomial.X I145) (by simp [veroneseEqs])
    simp only [map_add, MvPolynomial.eval_X] at this; exact this
  have hq1 : p I012 * p I045 - p I014 * p I014 = 0 := by
    have := hmem (MvPolynomial.X I012 * MvPolynomial.X I045 - MvPolynomial.X I014 * MvPolynomial.X I014) (by simp [veroneseEqs])
    simp only [map_sub, map_mul, MvPolynomial.eval_X] at this; exact this
  have hq2 : -(p I012 * p I135) - p I013 * p I013 = 0 := by
    have := hmem (-(MvPolynomial.X I012 * MvPolynomial.X I135) - MvPolynomial.X I013 * MvPolynomial.X I013) (by simp [veroneseEqs])
    simp only [map_sub, map_neg, map_mul, MvPolynomial.eval_X] at this; exact this
  have hq3 : -(p I045 * p I135) - p I145 * p I145 = 0 := by
    have := hmem (-(MvPolynomial.X I045 * MvPolynomial.X I135) - MvPolynomial.X I145 * MvPolynomial.X I145) (by simp [veroneseEqs])
    simp only [map_sub, map_neg, map_mul, MvPolynomial.eval_X] at this; exact this
  have hq4 : p I012 * p I145 + p I014 * p I013 = 0 := by
    have := hmem (MvPolynomial.X I012 * MvPolynomial.X I145 + MvPolynomial.X I014 * MvPolynomial.X I013) (by simp [veroneseEqs])
    simp only [map_add, map_mul, MvPolynomial.eval_X] at this; exact this
  have hq5 : p I014 * p I135 - p I013 * p I145 = 0 := by
    have := hmem (MvPolynomial.X I014 * MvPolynomial.X I135 - MvPolynomial.X I013 * MvPolynomial.X I145) (by simp [veroneseEqs])
    simp only [map_sub, map_mul, MvPolynomial.eval_X] at this; exact this
  have hq6 : p I013 * p I045 + p I014 * p I145 = 0 := by
    have := hmem (MvPolynomial.X I013 * MvPolynomial.X I045 + MvPolynomial.X I014 * MvPolynomial.X I145) (by simp [veroneseEqs])
    simp only [map_add, map_mul, MvPolynomial.eval_X] at this; exact this
  have hdiag : p I012 ≠ 0 ∨ p I045 ≠ 0 ∨ p I135 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨d1, d2, d3⟩
    have e014 : p I014 = 0 := by
      have : p I014 * p I014 = 0 := by linear_combination -hq1 + d1 * p I045
      exact mul_self_eq_zero.mp this
    have e013 : p I013 = 0 := by
      have : p I013 * p I013 = 0 := by linear_combination -hq2 - d1 * p I135
      exact mul_self_eq_zero.mp this
    have e145 : p I145 = 0 := by
      have : p I145 * p I145 = 0 := by linear_combination -hq3 - d2 * p I135
      exact mul_self_eq_zero.mp this
    apply hp
    ext I
    simp only [Pi.zero_apply]
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact d1 | exact d2 | exact d3 | exact e014 | exact e013 | exact e145
      | exact h015 | exact h023 | exact h024 | exact h034 | exact h123 | exact h124
      | exact h134 | exact h234 | exact h235 | exact h245 | exact h345
      | linear_combination -hl1 + e014
      | linear_combination hl2 - e013
      | linear_combination hl3 - e145
  have hbuild : ∀ (v : Fin 3 → ℂ),
      p I012 = v 0 * v 0 → p I013 = v 0 * v 2 → p I014 = -(v 0 * v 1) →
      p I045 = v 1 * v 1 → p I135 = -(v 2 * v 2) → p I145 = v 1 * v 2 →
      p = veroneseVec v := by
    intro v g1 g2 g3 g4 g5 g6
    have gl1 : p I025 = -(v 0 * v 1) := by linear_combination -hl1 + g3
    have gl2 : p I125 = -(v 0 * v 2) := by linear_combination hl2 - g2
    have gl3 : p I035 = -(v 1 * v 2) := by linear_combination hl3 - g6
    ext I
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
        | rw [g1] | rw [g2] | rw [g3] | rw [g4] | rw [g5] | rw [g6]
        | rw [gl1] | rw [gl2] | rw [gl3]
        | rw [h015] | rw [h023] | rw [h024] | rw [h034] | rw [h123] | rw [h124]
        | rw [h134] | rw [h234] | rw [h235] | rw [h245] | rw [h345]
      simp [veroneseVec, I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
        I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx]
  rcases hdiag with d1 | d2 | d3
  · rcases IsAlgClosed.exists_pow_nat_eq (p I012) (by norm_num : 0 < 2) with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at ht; exact d1 ht.symm
    let v : Fin 3 → ℂ := ![t, -p I014 / t, p I013 / t]
    refine ⟨v, fun h => ht0 (by simpa [v] using congrFun h 0), hbuild v ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v]; linear_combination -ht
    · simp [v]; field_simp [ht0]
    · simp [v]; field_simp [ht0]
    · simp [v]; field_simp [ht0]; linear_combination p I045 * ht + hq1
    · simp [v]; field_simp [ht0]; linear_combination p I135 * ht - hq2
    · simp [v]; field_simp [ht0]; linear_combination p I145 * ht + hq4
  · rcases IsAlgClosed.exists_pow_nat_eq (p I045) (by norm_num : 0 < 2) with ⟨a, ha⟩
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at ha; exact d2 ha.symm
    let v : Fin 3 → ℂ := ![-p I014 / a, a, p I145 / a]
    refine ⟨v, fun h => ha0 (by simpa [v] using congrFun h 1), hbuild v ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v]; field_simp [ha0]; linear_combination p I012 * ha + hq1
    · simp [v]; field_simp [ha0]; linear_combination p I013 * ha + hq6
    · simp [v]; field_simp [ha0]
    · simp [v]; linear_combination -ha
    · simp [v]; field_simp [ha0]; linear_combination p I135 * ha - hq3
    · simp [v]; field_simp [ha0]
  · rcases IsAlgClosed.exists_pow_nat_eq (-p I135) (by norm_num : 0 < 2) with ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      intro h; rw [h, zero_pow (by norm_num)] at hb; exact d3 (neg_eq_zero.mp hb.symm)
    let v : Fin 3 → ℂ := ![p I013 / b, p I145 / b, b]
    refine ⟨v, fun h => hb0 (by simpa [v] using congrFun h 2), hbuild v ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v]; field_simp [hb0]; linear_combination p I012 * hb + hq2
    · simp [v]; field_simp [hb0]
    · simp [v]; field_simp [hb0]; linear_combination p I014 * hb - hq5
    · simp [v]; field_simp [hb0]; linear_combination p I045 * hb + hq3
    · simp [v]; linear_combination hb
    · simp [v]; field_simp [hb0]

lemma isClosed_grassmannian_iff (T : Set (Grassmannian ℂ 3 6)) :
    IsClosed T ↔ ∃ S : Set (MvPolynomial (PluckerIdx 3 6) ℂ),
      (∀ f ∈ S, ∃ d : ℕ, MvPolynomial.IsHomogeneous f d) ∧
      T = { W | ∀ f ∈ S, MvPolynomial.eval (pluckerMap ℂ 3 6 W).rep f = 0 } := by
  let : TopologicalSpace (Projectivization ℂ (PluckerIdx 3 6 → ℂ)) :=
    projZariskiTopology ℂ (PluckerIdx 3 6)
  have h : IsClosed T ↔ ∃ Z : Set (Projectivization ℂ (PluckerIdx 3 6 → ℂ)),
      IsClosed Z ∧ pluckerMap ℂ 3 6 ⁻¹' Z = T := isClosed_induced_iff
  rw [h]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have h1 : IsProjZariskiClosed ℂ (PluckerIdx 3 6) Zᶜᶜ := hZ.isOpen_compl
    rw [compl_compl] at h1
    rcases h1 with ⟨S, hShom, rfl⟩
    exact ⟨S, hShom, rfl⟩
  · rintro ⟨S, hShom, rfl⟩
    refine ⟨{ p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0 }, ⟨?_⟩, rfl⟩
    have h1 : IsProjZariskiClosed ℂ (PluckerIdx 3 6)
        ({ p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0 })ᶜᶜ := by
      rw [compl_compl]
      exact ⟨S, hShom, rfl⟩
    exact h1

lemma exists_smul_pluckerVec_eq_rep (W : Grassmannian ℂ 3 6) :
    ∃ a : ℂˣ, (a : ℂ) • pluckerVec W = (pluckerMap ℂ 3 6 W).rep := by
  unfold pluckerMap
  rcases Projectivization.exists_smul_eq_mk_rep ℂ (pluckerVec W) _ with ⟨a, ha⟩
  exact ⟨a, ha⟩

lemma Xset_isClosed : IsClosed Xset := by
  rw [isClosed_grassmannian_iff]
  refine ⟨veroneseEqs, veroneseEqs_hom, ?_⟩
  ext W
  simp only [Set.mem_ofPred_eq, Xset]
  constructor
  · rintro ⟨v, hv, rfl⟩ f hf
    rcases veroneseEqs_hom f hf with ⟨d, hd⟩
    rcases pluckerVec_Wpt v hv with ⟨c, hc, hpl⟩
    rcases exists_smul_pluckerVec_eq_rep (Wpt v hv) with ⟨a, ha⟩
    rw [← ha, hpl, eval_smul_of_isHomogeneous hd (a : ℂ),
      eval_smul_of_isHomogeneous hd c (veroneseVec v),
      eval_veroneseEqs_veroneseVec v f hf, mul_zero, mul_zero]
  · intro hW
    have hrep_ne : (pluckerMap ℂ 3 6 W).rep ≠ 0 := Projectivization.rep_nonzero _
    rcases exists_veroneseVec_of_eval_veroneseEqs hrep_ne hW with ⟨v, hv, hrep⟩
    rcases exists_smul_pluckerVec_eq_rep W with ⟨a, ha⟩
    have hpl : pluckerVec W = ((a⁻¹ : ℂˣ) : ℂ) • veroneseVec v := by
      rw [← hrep, ← ha, smul_smul]
      simp
    exact ⟨v, hv, eq_Wpt_of_pluckerVec_eq_smul W v hv _ (Units.ne_zero _) hpl⟩

/-! ### 6. Pullbacks and irreducibility of Xset -/

noncomputable def veronesePullback :
    MvPolynomial (PluckerIdx 3 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval fun I =>
    match I.1 0, I.1 1, I.1 2 with
    | 0, 1, 2 => MvPolynomial.X 0 * MvPolynomial.X 0
    | 0, 1, 3 => MvPolynomial.X 0 * MvPolynomial.X 2
    | 0, 1, 4 => -(MvPolynomial.X 0 * MvPolynomial.X 1)
    | 0, 2, 5 => -(MvPolynomial.X 0 * MvPolynomial.X 1)
    | 1, 2, 5 => -(MvPolynomial.X 0 * MvPolynomial.X 2)
    | 0, 3, 5 => -(MvPolynomial.X 1 * MvPolynomial.X 2)
    | 0, 4, 5 => MvPolynomial.X 1 * MvPolynomial.X 1
    | 1, 3, 5 => -(MvPolynomial.X 2 * MvPolynomial.X 2)
    | 1, 4, 5 => MvPolynomial.X 1 * MvPolynomial.X 2
    | _, _, _ => 0

lemma eval_veronesePullback (f : MvPolynomial (PluckerIdx 3 6) ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (veronesePullback f) = MvPolynomial.eval (veroneseVec v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [veronesePullback]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p I hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [veronesePullback, MvPolynomial.aeval_X, MvPolynomial.eval_X, veroneseVec]
    rcases pluckerIdx_cases I with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [I012, I013, I014, I015, I023, I024, I025, I034, I035, I045,
      I123, I124, I125, I134, I135, I145, I234, I235, I245, I345, mkIdx]

lemma eval_pluckerMap_Wpt_eq_zero_iff {f : MvPolynomial (PluckerIdx 3 6) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    MvPolynomial.eval (pluckerMap ℂ 3 6 (Wpt v hv)).rep f = 0 ↔
      MvPolynomial.eval v (veronesePullback f) = 0 := by
  rcases pluckerVec_Wpt v hv with ⟨c, hc, hpl⟩
  rcases exists_smul_pluckerVec_eq_rep (Wpt v hv) with ⟨a, ha⟩
  rw [← ha, hpl, eval_smul_of_isHomogeneous hf (a : ℂ),
    eval_smul_of_isHomogeneous hf c (veroneseVec v),
    mul_eq_zero, or_iff_right (pow_ne_zero d (Units.ne_zero a)),
    mul_eq_zero, or_iff_right (pow_ne_zero d hc), eval_veronesePullback]

lemma Xset_isIrreducible : IsIrreducible Xset := by
  refine ⟨⟨Wpt ![1, 0, 0] v100_ne, ⟨![1, 0, 0], v100_ne, rfl⟩⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
  have hC₁ : IsClosed U₁ᶜ := hU₁.isClosed_compl
  have hC₂ : IsClosed U₂ᶜ := hU₂.isClosed_compl
  rw [isClosed_grassmannian_iff] at hC₁ hC₂
  rcases hC₁ with ⟨S₁, hS₁hom, hZ₁⟩
  rcases hC₂ with ⟨S₂, hS₂hom, hZ₂⟩
  rcases hne₁ with ⟨W₁, ⟨v₁, hv₁, rfl⟩, hW₁⟩
  rcases hne₂ with ⟨W₂, ⟨v₂, hv₂, rfl⟩, hW₂⟩
  have hnot₁ : Wpt v₁ hv₁ ∉ { W | ∀ f ∈ S₁, MvPolynomial.eval (pluckerMap ℂ 3 6 W).rep f = 0 } := by
    rw [← hZ₁]; simp [hW₁]
  have hnot₂ : Wpt v₂ hv₂ ∉ { W | ∀ f ∈ S₂, MvPolynomial.eval (pluckerMap ℂ 3 6 W).rep f = 0 } := by
    rw [← hZ₂]; simp [hW₂]
  simp only [Set.mem_ofPred_eq, not_forall] at hnot₁ hnot₂
  rcases hnot₁ with ⟨f₁, hf₁, hne_f₁⟩
  rcases hnot₂ with ⟨f₂, hf₂, hne_f₂⟩
  rcases hS₁hom f₁ hf₁ with ⟨d₁, hd₁⟩
  rcases hS₂hom f₂ hf₂ with ⟨d₂, hd₂⟩
  have hP₁ : veronesePullback f₁ ≠ 0 := by
    intro h0
    apply hne_f₁
    rw [eval_pluckerMap_Wpt_eq_zero_iff hd₁ v₁ hv₁, h0, map_zero]
  have hP₂ : veronesePullback f₂ ≠ 0 := by
    intro h0
    apply hne_f₂
    rw [eval_pluckerMap_Wpt_eq_zero_iff hd₂ v₂ hv₂, h0, map_zero]
  have hprod : veronesePullback f₁ * veronesePullback f₂ * MvPolynomial.X 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP₁ hP₂) (MvPolynomial.X_ne_zero 0)
  have hex : ∃ v : Fin 3 → ℂ,
      MvPolynomial.eval v (veronesePullback f₁ * veronesePullback f₂ * MvPolynomial.X 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (MvPolynomial.funext fun v => by simp [hall v])
  rcases hex with ⟨v, hv_eval⟩
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv_eval
  rcases hv_eval with ⟨⟨he₁, he₂⟩, hv0⟩
  have hv : v ≠ 0 := fun h => hv0 (by simpa using congrFun h 0)
  refine ⟨Wpt v hv, ⟨v, hv, rfl⟩, ?_, ?_⟩
  · by_contra hmem
    have hmem' : Wpt v hv ∈ U₁ᶜ := hmem
    rw [hZ₁] at hmem'
    exact he₁ ((eval_pluckerMap_Wpt_eq_zero_iff hd₁ v hv).mp (hmem' f₁ hf₁))
  · by_contra hmem
    have hmem' : Wpt v hv ∈ U₂ᶜ := hmem
    rw [hZ₂] at hmem'
    exact he₂ ((eval_pluckerMap_Wpt_eq_zero_iff hd₂ v hv).mp (hmem' f₂ hf₂))

/-! ### 7. Topological Krull dimension of Xset is 2 -/

lemma closed_in_Xset_iff (C : Set Xset) :
    IsClosed C ↔ ∃ S : Set (MvPolynomial (PluckerIdx 3 6) ℂ),
      (∀ f ∈ S, ∃ d : ℕ, MvPolynomial.IsHomogeneous f d) ∧
      C = { W : Xset | ∀ f ∈ S, MvPolynomial.eval (pluckerMap ℂ 3 6 W.1).rep f = 0 } := by
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [isClosed_grassmannian_iff] at hT
    rcases hT with ⟨S, hShom, rfl⟩
    exact ⟨S, hShom, rfl⟩
  · rintro ⟨S, hShom, rfl⟩
    refine ⟨{ W | ∀ f ∈ S, MvPolynomial.eval (pluckerMap ℂ 3 6 W).rep f = 0 }, ?_, rfl⟩
    rw [isClosed_grassmannian_iff]
    exact ⟨S, hShom, rfl⟩

-- Lower bound: 2 <= topologicalKrullDim Xset

def C0_set : Set Xset := { ⟨Wpt ![1, 0, 0] v100_ne, ⟨![1, 0, 0], v100_ne, rfl⟩⟩ }

def C1_set : Set Xset :=
  { W : Xset | ∃ (t a : ℂ) (h : ![t, a, 0] ≠ 0), W.1 = Wpt ![t, a, 0] h }

lemma C0_isClosed : IsClosed C0_set := by
  rw [closed_in_Xset_iff]
  refine ⟨{ MvPolynomial.X I045, MvPolynomial.X I135 }, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · ext ⟨W, ⟨v, hv, rfl⟩⟩
    simp only [C0_set, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' : Wpt v hv = Wpt ![1, 0, 0] v100_ne := congrArg Subtype.val h
      rw [h']
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · rw [eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) _ v100_ne,
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I045, mkIdx]
      · rw [eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) _ v100_ne,
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I135, mkIdx]
    · intro h
      have h1 : veroneseVec v I045 = 0 := by
        have := (eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I045) v hv).mp
          (h (MvPolynomial.X I045) (by simp))
        rwa [eval_veronesePullback, MvPolynomial.eval_X] at this
      have h2 : veroneseVec v I135 = 0 := by
        have := (eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I135) v hv).mp
          (h (MvPolynomial.X I135) (by simp))
        rwa [eval_veronesePullback, MvPolynomial.eval_X] at this
      simp only [veroneseVec, I045, I135, mkIdx,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_eq_zero, mul_self_eq_zero] at h1 h2
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv; ext i; fin_cases i <;> assumption
      have hv_eq : v = v 0 • ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [h1, h2]
      apply Subtype.ext
      apply Subtype.ext
      change Wsub v = Wsub ![1, 0, 0]
      rw [hv_eq, Wsub_smul _ hv0]

lemma C1_isClosed : IsClosed C1_set := by
  rw [closed_in_Xset_iff]
  refine ⟨{ MvPolynomial.X I135 }, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · ext ⟨W, ⟨v, hv, rfl⟩⟩
    simp only [C1_set, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    rw [eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) v hv,
      eval_veronesePullback, MvPolynomial.eval_X]
    simp only [veroneseVec, I135, mkIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_eq_zero, mul_self_eq_zero]
    constructor
    · rintro ⟨t, a, hta, heq⟩
      have h1 : MvPolynomial.eval (pluckerMap ℂ 3 6 (Wpt ![t, a, 0] hta)).rep
          (MvPolynomial.X I135) = 0 := by
        rw [eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) _ hta,
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I135, mkIdx]
      rw [← heq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) v hv,
        eval_veronesePullback, MvPolynomial.eval_X] at h1
      simpa [veroneseVec, I135, mkIdx] using h1
    · intro hv2
      have hveq : v = ![v 0, v 1, 0] := by
        ext i; fin_cases i <;> simp [hv2]
      have hta : (![v 0, v 1, 0] : Fin 3 → ℂ) ≠ 0 := by rwa [← hveq]
      refine ⟨v 0, v 1, hta, ?_⟩
      apply Subtype.ext
      change Wsub v = Wsub ![v 0, v 1, 0]
      exact congrArg Wsub hveq

noncomputable def linePullback :
    MvPolynomial (PluckerIdx 3 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]).comp veronesePullback

lemma eval_linePullback (f : MvPolynomial (PluckerIdx 3 6) ℂ) (t a : ℂ) :
    MvPolynomial.eval ![t, a] (linePullback f) =
      MvPolynomial.eval ![t, a, 0] (veronesePullback f) := by
  simp only [linePullback, AlgHom.coe_comp, Function.comp_apply]
  induction (veronesePullback f) using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

lemma C1_isIrreducible : IsIrreducible C1_set := by
  refine ⟨⟨⟨Wpt ![1, 0, 0] v100_ne, ⟨![1, 0, 0], v100_ne, rfl⟩⟩, ⟨1, 0, v100_ne, rfl⟩⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
  rw [← isClosed_compl_iff, closed_in_Xset_iff] at hU₁ hU₂
  rcases hU₁ with ⟨S₁, hS₁hom, hZ₁⟩
  rcases hU₂ with ⟨S₂, hS₂hom, hZ₂⟩
  rcases hne₁ with ⟨W₁, ⟨t₁, a₁, hta₁, hW₁eq⟩, hW₁⟩
  rcases hne₂ with ⟨W₂, ⟨t₂, a₂, hta₂, hW₂eq⟩, hW₂⟩
  have hnot₁ : W₁ ∉ U₁ᶜ := by simp [hW₁]
  have hnot₂ : W₂ ∉ U₂ᶜ := by simp [hW₂]
  rw [hZ₁] at hnot₁; rw [hZ₂] at hnot₂
  simp only [Set.mem_ofPred_eq, not_forall] at hnot₁ hnot₂
  rcases hnot₁ with ⟨f₁, hf₁, hne_f₁⟩
  rcases hnot₂ with ⟨f₂, hf₂, hne_f₂⟩
  rcases hS₁hom f₁ hf₁ with ⟨d₁, hd₁⟩
  rcases hS₂hom f₂ hf₂ with ⟨d₂, hd₂⟩
  have hP₁ : linePullback f₁ ≠ 0 := by
    intro h0
    apply hne_f₁
    rw [hW₁eq, eval_pluckerMap_Wpt_eq_zero_iff hd₁ _ hta₁, ← eval_linePullback, h0, map_zero]
  have hP₂ : linePullback f₂ ≠ 0 := by
    intro h0
    apply hne_f₂
    rw [hW₂eq, eval_pluckerMap_Wpt_eq_zero_iff hd₂ _ hta₂, ← eval_linePullback, h0, map_zero]
  have hprod : linePullback f₁ * linePullback f₂ * MvPolynomial.X 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP₁ hP₂) (MvPolynomial.X_ne_zero 0)
  have hex : ∃ y : Fin 2 → ℂ,
      MvPolynomial.eval y (linePullback f₁ * linePullback f₂ * MvPolynomial.X 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (MvPolynomial.funext fun y => by simp [hall y])
  rcases hex with ⟨y, hy⟩
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hy
  rcases hy with ⟨⟨he₁, he₂⟩, hy0⟩
  have hy_eq : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  rw [hy_eq, eval_linePullback] at he₁ he₂
  have hta : (![y 0, y 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h => hy0 (by simpa using congrFun h 0)
  let W : Xset := ⟨Wpt ![y 0, y 1, 0] hta, ⟨![y 0, y 1, 0], hta, rfl⟩⟩
  refine ⟨W, ⟨y 0, y 1, hta, rfl⟩, ?_, ?_⟩
  · by_contra hmem
    have hmem' : W ∈ U₁ᶜ := hmem
    rw [hZ₁] at hmem'
    exact he₁ ((eval_pluckerMap_Wpt_eq_zero_iff hd₁ _ hta).mp (hmem' f₁ hf₁))
  · by_contra hmem
    have hmem' : W ∈ U₂ᶜ := hmem
    rw [hZ₂] at hmem'
    exact he₂ ((eval_pluckerMap_Wpt_eq_zero_iff hd₂ _ hta).mp (hmem' f₂ hf₂))

lemma two_le_krullDim_Xset : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Xset := by
  have huniv_irr : IsIrreducible (Set.univ : Set Xset) := by
    refine ⟨⟨⟨Wpt ![1, 0, 0] v100_ne, ⟨![1, 0, 0], v100_ne, rfl⟩⟩, trivial⟩, ?_⟩
    intro U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩
    rw [isOpen_induced_iff] at hU₁ hU₂
    rcases hU₁ with ⟨V₁, hV₁, rfl⟩
    rcases hU₂ with ⟨V₂, hV₂, rfl⟩
    rcases Xset_isIrreducible.2 V₁ V₂ hV₁ hV₂ ⟨x₁.1, x₁.2, hx₁⟩ ⟨x₂.1, x₂.2, hx₂⟩ with
      ⟨W, hWX, hWV₁, hWV₂⟩
    exact ⟨⟨W, hWX⟩, trivial, hWV₁, hWV₂⟩
  let ic0 : TopologicalSpace.IrreducibleCloseds Xset :=
    ⟨C0_set, isIrreducible_singleton, C0_isClosed⟩
  let ic1 : TopologicalSpace.IrreducibleCloseds Xset :=
    ⟨C1_set, C1_isIrreducible, C1_isClosed⟩
  let ic2 : TopologicalSpace.IrreducibleCloseds Xset :=
    ⟨Set.univ, huniv_irr, isClosed_univ⟩
  have h01 : ic0 < ic1 := by
    rw [lt_iff_le_and_ne]
    constructor
    · rintro W hW
      rw [show W = ⟨Wpt ![1, 0, 0] v100_ne, ⟨![1, 0, 0], v100_ne, rfl⟩⟩ from hW]
      exact ⟨1, 0, v100_ne, rfl⟩
    · intro heq
      have hmem : (⟨Wpt ![1, 1, 0] v110_ne, ⟨![1, 1, 0], v110_ne, rfl⟩⟩ : Xset) ∈ C1_set :=
        ⟨1, 1, v110_ne, rfl⟩
      have hmem0 : (⟨Wpt ![1, 1, 0] v110_ne, ⟨![1, 1, 0], v110_ne, rfl⟩⟩ : Xset) ∈ C0_set :=
        (SetLike.ext_iff.mp heq _).mpr hmem
      have hsub : Wsub ![1, 1, 0] = Wsub ![1, 0, 0] :=
        congrArg (fun z : Xset => z.1.1) hmem0
      have hx : Pi.single (2 : Fin 6) (1 : ℂ) ∈ Wsub ![1, 0, 0] := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      rw [← hsub] at hx
      rcases hx with ⟨_, h2, _, _⟩
      simp at h2
  have h12 : ic1 < ic2 := by
    rw [lt_iff_le_and_ne]
    constructor
    · intro W _; trivial
    · intro heq
      have hmem1 : (⟨Wpt ![1, 0, 1] v101_ne, ⟨![1, 0, 1], v101_ne, rfl⟩⟩ : Xset) ∈ C1_set :=
        (SetLike.ext_iff.mp heq _).mpr (Set.mem_univ _)
      rcases hmem1 with ⟨t, a, hta, hW⟩
      have hsub : Wsub ![1, 0, 1] = Wsub ![t, a, 0] := congrArg Subtype.val hW
      have hx : (Pi.single (2 : Fin 6) (1 : ℂ) + Pi.single (3 : Fin 6) (1 : ℂ)) ∈ Wsub ![1, 0, 1] := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      rw [hsub] at hx
      rcases hx with ⟨h1, h2, _, _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h1 h2
      norm_num at h1 h2
      exact hta (by ext i; fin_cases i <;> simp [h1, h2])
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds Xset) :=
    { length := 2
      toFun := ![ic0, ic1, ic2]
      step := fun i => by fin_cases i <;> simp [h01, h12] }
  simpa [topologicalKrullDim, s] using Order.LTSeries.length_le_krullDim s

-- Upper bound: topologicalKrullDim Xset <= 2

def chartVec (k : Fin 3) (y : Fin 2 → ℂ) : Fin 3 → ℂ :=
  match k with
  | 0 => ![1, y 0, y 1]
  | 1 => ![y 0, 1, y 1]
  | 2 => ![y 0, y 1, 1]

lemma chartVec_ne_zero (k : Fin 3) (y : Fin 2 → ℂ) : chartVec k y ≠ 0 := by
  fin_cases k
  · intro h; have := congrFun h 0; simp [chartVec] at this
  · intro h; have := congrFun h 1; simp [chartVec] at this
  · intro h; have := congrFun h 2; simp [chartVec] at this

def chartPt (k : Fin 3) (y : Fin 2 → ℂ) : Xset :=
  ⟨Wpt (chartVec k y) (chartVec_ne_zero k y), ⟨chartVec k y, chartVec_ne_zero k y, rfl⟩⟩

def chartIdx (k : Fin 3) : PluckerIdx 3 6 :=
  match k with
  | 0 => I012
  | 1 => I045
  | 2 => I135

def chartOpen (k : Fin 3) : Set Xset :=
  { W : Xset | MvPolynomial.eval (pluckerMap ℂ 3 6 W.1).rep (MvPolynomial.X (chartIdx k)) ≠ 0 }

lemma chartOpen_compl_isClosed (k : Fin 3) : IsClosed (chartOpen k)ᶜ := by
  rw [closed_in_Xset_iff]
  refine ⟨{ MvPolynomial.X (chartIdx k) }, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
  · ext W
    simp [chartOpen]

lemma mem_chartOpen_iff_exists_chartPt (k : Fin 3) (W : Xset) :
    W ∈ chartOpen k ↔ ∃ y : Fin 2 → ℂ, W = chartPt k y := by
  rcases W with ⟨W, ⟨v, hv, rfl⟩⟩
  simp only [chartOpen, Set.mem_ofPred_eq, ne_eq]
  rw [eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ (chartIdx k)) v hv,
    eval_veronesePullback, MvPolynomial.eval_X]
  fin_cases k
  · simp only [chartIdx, veroneseVec, I012, mkIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_self_eq_zero]
    constructor
    · intro hv0
      refine ⟨![v 1 / v 0, v 2 / v 0], ?_⟩
      apply Subtype.ext; apply Subtype.ext
      have hv_eq : v = v 0 • chartVec 0 ![v 1 / v 0, v 2 / v 0] := by
        ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ hv0]
      change Wsub v = Wsub (chartVec 0 ![v 1 / v 0, v 2 / v 0])
      calc Wsub v = Wsub (v 0 • chartVec 0 ![v 1 / v 0, v 2 / v 0]) := congrArg Wsub hv_eq
        _ = Wsub (chartVec 0 ![v 1 / v 0, v 2 / v 0]) := Wsub_smul _ hv0
    · rintro ⟨y, heq⟩
      have heq' : Wpt v hv = Wpt (chartVec 0 y) (chartVec_ne_zero 0 y) := congrArg Subtype.val heq
      have h1 : MvPolynomial.eval (pluckerMap ℂ 3 6 (Wpt (chartVec 0 y) (chartVec_ne_zero 0 y))).rep
          (MvPolynomial.X I012) ≠ 0 := by
        rw [ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I012),
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I012, mkIdx, chartVec]
      rw [← heq', ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I012),
        eval_veronesePullback, MvPolynomial.eval_X] at h1
      simpa [veroneseVec, I012, mkIdx] using h1
  · simp only [chartIdx, veroneseVec, I045, mkIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_self_eq_zero]
    constructor
    · intro hv1
      refine ⟨![v 0 / v 1, v 2 / v 1], ?_⟩
      apply Subtype.ext; apply Subtype.ext
      have hv_eq : v = v 1 • chartVec 1 ![v 0 / v 1, v 2 / v 1] := by
        ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ hv1]
      change Wsub v = Wsub (chartVec 1 ![v 0 / v 1, v 2 / v 1])
      calc Wsub v = Wsub (v 1 • chartVec 1 ![v 0 / v 1, v 2 / v 1]) := congrArg Wsub hv_eq
        _ = Wsub (chartVec 1 ![v 0 / v 1, v 2 / v 1]) := Wsub_smul _ hv1
    · rintro ⟨y, heq⟩
      have heq' : Wpt v hv = Wpt (chartVec 1 y) (chartVec_ne_zero 1 y) := congrArg Subtype.val heq
      have h1 : MvPolynomial.eval (pluckerMap ℂ 3 6 (Wpt (chartVec 1 y) (chartVec_ne_zero 1 y))).rep
          (MvPolynomial.X I045) ≠ 0 := by
        rw [ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I045),
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I045, mkIdx, chartVec]
      rw [← heq', ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I045),
        eval_veronesePullback, MvPolynomial.eval_X] at h1
      simpa [veroneseVec, I045, mkIdx] using h1
  · simp only [chartIdx, veroneseVec, I135, mkIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_eq_zero, mul_self_eq_zero]
    constructor
    · intro hv2
      refine ⟨![v 0 / v 2, v 1 / v 2], ?_⟩
      apply Subtype.ext; apply Subtype.ext
      have hv_eq : v = v 2 • chartVec 2 ![v 0 / v 2, v 1 / v 2] := by
        ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ hv2]
      change Wsub v = Wsub (chartVec 2 ![v 0 / v 2, v 1 / v 2])
      calc Wsub v = Wsub (v 2 • chartVec 2 ![v 0 / v 2, v 1 / v 2]) := congrArg Wsub hv_eq
        _ = Wsub (chartVec 2 ![v 0 / v 2, v 1 / v 2]) := Wsub_smul _ hv2
    · rintro ⟨y, heq⟩
      have heq' : Wpt v hv = Wpt (chartVec 2 y) (chartVec_ne_zero 2 y) := congrArg Subtype.val heq
      have h1 : MvPolynomial.eval (pluckerMap ℂ 3 6 (Wpt (chartVec 2 y) (chartVec_ne_zero 2 y))).rep
          (MvPolynomial.X I135) ≠ 0 := by
        rw [ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I135),
          eval_veronesePullback, MvPolynomial.eval_X]
        simp [veroneseVec, I135, mkIdx, chartVec]
      rw [← heq', ne_eq, eval_pluckerMap_Wpt_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ I135),
        eval_veronesePullback, MvPolynomial.eval_X] at h1
      simpa [veroneseVec, I135, mkIdx] using h1

lemma exists_chartOpen_mem (W : Xset) : ∃ k : Fin 3, W ∈ chartOpen k := by
  rcases W with ⟨W, ⟨v, hv, rfl⟩⟩
  rcases vec3_ne_zero_cases hv with h0 | ⟨_, h1⟩ | ⟨_, h2⟩
  · refine ⟨0, ?_⟩
    rw [mem_chartOpen_iff_exists_chartPt]
    refine ⟨![v 1 / v 0, v 2 / v 0], ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hv_eq : v = v 0 • chartVec 0 ![v 1 / v 0, v 2 / v 0] := by
      ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ h0]
    change Wsub v = Wsub _
    calc Wsub v = Wsub (v 0 • chartVec 0 ![v 1 / v 0, v 2 / v 0]) := congrArg Wsub hv_eq
      _ = Wsub _ := Wsub_smul _ h0
  · refine ⟨1, ?_⟩
    rw [mem_chartOpen_iff_exists_chartPt]
    refine ⟨![v 0 / v 1, v 2 / v 1], ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hv_eq : v = v 1 • chartVec 1 ![v 0 / v 1, v 2 / v 1] := by
      ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ h1]
    change Wsub v = Wsub _
    calc Wsub v = Wsub (v 1 • chartVec 1 ![v 0 / v 1, v 2 / v 1]) := congrArg Wsub hv_eq
      _ = Wsub _ := Wsub_smul _ h1
  · refine ⟨2, ?_⟩
    rw [mem_chartOpen_iff_exists_chartPt]
    refine ⟨![v 0 / v 2, v 1 / v 2], ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hv_eq : v = v 2 • chartVec 2 ![v 0 / v 2, v 1 / v 2] := by
      ext i; fin_cases i <;> simp [chartVec, mul_div_cancel₀ _ h2]
    change Wsub v = Wsub _
    calc Wsub v = Wsub (v 2 • chartVec 2 ![v 0 / v 2, v 1 / v 2]) := congrArg Wsub hv_eq
      _ = Wsub _ := Wsub_smul _ h2

noncomputable def chartPullback (k : Fin 3) :
    MvPolynomial (PluckerIdx 3 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  let g : Fin 3 → MvPolynomial (Fin 2) ℂ :=
    match k with
    | 0 => ![1, MvPolynomial.X 0, MvPolynomial.X 1]
    | 1 => ![MvPolynomial.X 0, 1, MvPolynomial.X 1]
    | 2 => ![MvPolynomial.X 0, MvPolynomial.X 1, 1]
  (MvPolynomial.aeval g).comp veronesePullback

lemma eval_chartPullback (k : Fin 3) (f : MvPolynomial (PluckerIdx 3 6) ℂ) (y : Fin 2 → ℂ) :
    MvPolynomial.eval y (chartPullback k f) =
      MvPolynomial.eval (chartVec k y) (veronesePullback f) := by
  simp only [chartPullback, AlgHom.coe_comp, Function.comp_apply]
  induction (veronesePullback f) using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases k <;> fin_cases i <;> simp [chartVec]

lemma exists_homog_of_chart (k : Fin 3) (f : MvPolynomial (Fin 2) ℂ) :
    ∃ (d : ℕ) (F : MvPolynomial (PluckerIdx 3 6) ℂ),
      F.IsHomogeneous d ∧
      ∀ y : Fin 2 → ℂ, MvPolynomial.eval (chartVec k y) (veronesePullback F) = MvPolynomial.eval y f := by
  let d := f.totalDegree
  let L0 : MvPolynomial (PluckerIdx 3 6) ℂ :=
    match k with
    | 0 => -MvPolynomial.X I014
    | 1 => -MvPolynomial.X I014
    | 2 => MvPolynomial.X I013
  let L1 : MvPolynomial (PluckerIdx 3 6) ℂ :=
    match k with
    | 0 => MvPolynomial.X I013
    | 1 => MvPolynomial.X I145
    | 2 => MvPolynomial.X I145
  let L2 : MvPolynomial (PluckerIdx 3 6) ℂ :=
    match k with
    | 0 => MvPolynomial.X I012
    | 1 => MvPolynomial.X I045
    | 2 => -MvPolynomial.X I135
  have hL0 : L0.IsHomogeneous 1 := by
    fin_cases k
    · exact (MvPolynomial.isHomogeneous_X ℂ _).neg
    · exact (MvPolynomial.isHomogeneous_X ℂ _).neg
    · exact MvPolynomial.isHomogeneous_X ℂ _
  have hL1 : L1.IsHomogeneous 1 := by
    fin_cases k <;> exact MvPolynomial.isHomogeneous_X ℂ _
  have hL2 : L2.IsHomogeneous 1 := by
    fin_cases k
    · exact MvPolynomial.isHomogeneous_X ℂ _
    · exact MvPolynomial.isHomogeneous_X ℂ _
    · exact (MvPolynomial.isHomogeneous_X ℂ _).neg
  let F : MvPolynomial (PluckerIdx 3 6) ℂ :=
    ∑ m ∈ f.support,
      MvPolynomial.C (MvPolynomial.coeff m f) * L0 ^ (m 0) * L1 ^ (m 1) * L2 ^ (d - (m 0 + m 1))
  refine ⟨d, F, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hle : m 0 + m 1 ≤ d := by
      have h1 : m.sum (fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    have hC : (MvPolynomial.C (MvPolynomial.coeff m f) : MvPolynomial (PluckerIdx 3 6) ℂ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hpow0 : (L0 ^ m 0).IsHomogeneous (1 * m 0) := hL0.pow (m 0)
    have hpow1 : (L1 ^ m 1).IsHomogeneous (1 * m 1) := hL1.pow (m 1)
    have hpow2 : (L2 ^ (d - (m 0 + m 1))).IsHomogeneous (1 * (d - (m 0 + m 1))) :=
      hL2.pow (d - (m 0 + m 1))
    have hmul := ((hC.mul hpow0).mul hpow1).mul hpow2
    have hdeg_eq : 0 + 1 * m 0 + 1 * m 1 + 1 * (d - (m 0 + m 1)) = d := by omega
    rwa [hdeg_eq] at hmul
  · intro y
    have he0 : MvPolynomial.eval (chartVec k y) (veronesePullback L0) = y 0 := by
      rw [eval_veronesePullback]
      fin_cases k
      · change MvPolynomial.eval (veroneseVec (chartVec 0 y)) (-MvPolynomial.X I014) = y 0
        rw [map_neg, MvPolynomial.eval_X]
        simp [chartVec, I014, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 1 y)) (-MvPolynomial.X I014) = y 0
        rw [map_neg, MvPolynomial.eval_X]
        simp [chartVec, I014, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 2 y)) (MvPolynomial.X I013) = y 0
        rw [MvPolynomial.eval_X]
        simp [chartVec, I013, mkIdx, veroneseVec]
    have he1 : MvPolynomial.eval (chartVec k y) (veronesePullback L1) = y 1 := by
      rw [eval_veronesePullback]
      fin_cases k
      · change MvPolynomial.eval (veroneseVec (chartVec 0 y)) (MvPolynomial.X I013) = y 1
        rw [MvPolynomial.eval_X]
        simp [chartVec, I013, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 1 y)) (MvPolynomial.X I145) = y 1
        rw [MvPolynomial.eval_X]
        simp [chartVec, I145, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 2 y)) (MvPolynomial.X I145) = y 1
        rw [MvPolynomial.eval_X]
        simp [chartVec, I145, mkIdx, veroneseVec]
    have he2 : MvPolynomial.eval (chartVec k y) (veronesePullback L2) = 1 := by
      rw [eval_veronesePullback]
      fin_cases k
      · change MvPolynomial.eval (veroneseVec (chartVec 0 y)) (MvPolynomial.X I012) = 1
        rw [MvPolynomial.eval_X]
        simp [chartVec, I012, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 1 y)) (MvPolynomial.X I045) = 1
        rw [MvPolynomial.eval_X]
        simp [chartVec, I045, mkIdx, veroneseVec]
      · change MvPolynomial.eval (veroneseVec (chartVec 2 y)) (-MvPolynomial.X I135) = 1
        rw [map_neg, MvPolynomial.eval_X]
        simp [chartVec, I135, mkIdx, veroneseVec]
    simp only [F, map_sum, map_mul, map_pow, he0, he1, he2, one_pow, mul_one]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two, mul_assoc]

def chartIdeal (k : Fin 3) (C : Set Xset) : Ideal (MvPolynomial (Fin 2) ℂ) where
  carrier := { f | ∀ y : Fin 2 → ℂ, chartPt k y ∈ C → MvPolynomial.eval y f = 0 }
  add_mem' := by
    intro f g hf hg y hy
    simp [hf y hy, hg y hy]
  zero_mem' := by
    intro y _; simp
  smul_mem' := by
    intro c f hf y hy
    simp [hf y hy]

lemma isPreirreducible_subset_union_of_isClosed {α : Type*} [TopologicalSpace α]
    {s a b : Set α} (hs : IsPreirreducible s) (ha : IsClosed a) (hb : IsClosed b)
    (hsub : s ⊆ a ∪ b) : s ⊆ a ∨ s ⊆ b := by
  by_contra h
  rw [not_or] at h
  rcases Set.not_subset.mp h.1 with ⟨x, hxs, hxa⟩
  rcases Set.not_subset.mp h.2 with ⟨y, hys, hyb⟩
  rcases hs aᶜ bᶜ ha.isOpen_compl hb.isOpen_compl ⟨x, hxs, hxa⟩ ⟨y, hys, hyb⟩ with
    ⟨z, hzs, hza, hzb⟩
  rcases hsub hzs with h1 | h2
  · exact hza h1
  · exact hzb h2

lemma chartIdeal_isPrime (k : Fin 3) (C : TopologicalSpace.IrreducibleCloseds Xset)
    (hne : ((C : Set Xset) ∩ chartOpen k).Nonempty) :
    (chartIdeal k (C : Set Xset)).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    rcases hne with ⟨W, hWC, hWU⟩
    rw [mem_chartOpen_iff_exists_chartPt] at hWU
    rcases hWU with ⟨y, rfl⟩
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ chartIdeal k (C : Set Xset) := by
      rw [htop]; trivial
    have := h1 y hWC
    simp at this
  · intro f g hfg
    rcases exists_homog_of_chart k f with ⟨df, F, hFhom, hFeval⟩
    rcases exists_homog_of_chart k g with ⟨dg, G, hGhom, hGeval⟩
    let ZF : Set Xset := { W | MvPolynomial.eval (pluckerMap ℂ 3 6 W.1).rep F = 0 }
    let ZG : Set Xset := { W | MvPolynomial.eval (pluckerMap ℂ 3 6 W.1).rep G = 0 }
    have hZF : IsClosed ZF := by
      rw [closed_in_Xset_iff]
      exact ⟨{F}, fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨df, hFhom⟩,
        by ext W; simp [ZF]⟩
    have hZG : IsClosed ZG := by
      rw [closed_in_Xset_iff]
      exact ⟨{G}, fun _ h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨dg, hGhom⟩,
        by ext W; simp [ZG]⟩
    have hcov : (C : Set Xset) ⊆ (chartOpen k)ᶜ ∪ (ZF ∪ ZG) := by
      intro W hWC
      by_cases hWU : W ∈ chartOpen k
      · right
        rw [mem_chartOpen_iff_exists_chartPt] at hWU
        rcases hWU with ⟨y, rfl⟩
        have h0 : MvPolynomial.eval y (f * g) = 0 := hfg y hWC
        rw [map_mul, mul_eq_zero] at h0
        rcases h0 with hf0 | hg0
        · left
          change MvPolynomial.eval
            (pluckerMap ℂ 3 6 (Wpt (chartVec k y) (chartVec_ne_zero k y))).rep F = 0
          rw [eval_pluckerMap_Wpt_eq_zero_iff hFhom, hFeval]; exact hf0
        · right
          change MvPolynomial.eval
            (pluckerMap ℂ 3 6 (Wpt (chartVec k y) (chartVec_ne_zero k y))).rep G = 0
          rw [eval_pluckerMap_Wpt_eq_zero_iff hGhom, hGeval]; exact hg0
      · exact Or.inl hWU
    have hsub := isPreirreducible_subset_union_of_isClosed C.isIrreducible.isPreirreducible
      (chartOpen_compl_isClosed k) (hZF.union hZG) hcov
    rcases hsub with hbad | hFG
    · exfalso
      rcases hne with ⟨W, hWC, hWU⟩
      exact hbad hWC hWU
    · rcases isPreirreducible_subset_union_of_isClosed C.isIrreducible.isPreirreducible
        hZF hZG hFG with hF | hG
      · left
        intro y hy
        have hW : chartPt k y ∈ ZF := hF hy
        rw [← hFeval y]
        exact (eval_pluckerMap_Wpt_eq_zero_iff hFhom (chartVec k y) (chartVec_ne_zero k y)).mp hW
      · right
        intro y hy
        have hW : chartPt k y ∈ ZG := hG hy
        rw [← hGeval y]
        exact (eval_pluckerMap_Wpt_eq_zero_iff hGhom (chartVec k y) (chartVec_ne_zero k y)).mp hW

lemma chartIdeal_strictAnti (k : Fin 3)
    {C₁ C₂ : TopologicalSpace.IrreducibleCloseds Xset}
    (hne₁ : ((C₁ : Set Xset) ∩ chartOpen k).Nonempty)
    (hlt : C₁ < C₂) :
    chartIdeal k (C₂ : Set Xset) < chartIdeal k (C₁ : Set Xset) := by
  have hle : chartIdeal k (C₂ : Set Xset) ≤ chartIdeal k (C₁ : Set Xset) :=
    fun f hf y hy => hf y (hlt.le hy)
  rw [lt_iff_le_and_ne]
  refine ⟨hle, fun heq => ?_⟩
  have hC₁ : IsClosed (C₁ : Set Xset) := C₁.isClosed
  rw [closed_in_Xset_iff] at hC₁
  rcases hC₁ with ⟨S₁, hS₁hom, hS₁eq⟩
  have hex : ∃ (W : Xset), W ∈ (C₂ : Set Xset) ∧ W ∈ chartOpen k ∧ W ∉ (C₁ : Set Xset) := by
    by_contra hall
    push Not at hall
    have hcov : (C₂ : Set Xset) ⊆ (chartOpen k)ᶜ ∪ (C₁ : Set Xset) := by
      intro W hW₂
      by_cases hWU : W ∈ chartOpen k
      · exact Or.inr (hall W hW₂ hWU)
      · exact Or.inl hWU
    rcases isPreirreducible_subset_union_of_isClosed C₂.isIrreducible.isPreirreducible
        (chartOpen_compl_isClosed k) C₁.isClosed hcov with hbad | hsub
    · rcases hne₁ with ⟨W, hW₁, hWU⟩
      exact hbad (hlt.le hW₁) hWU
    · exact hlt.ne (le_antisymm hlt.le hsub)
  rcases hex with ⟨W, hW₂, hWU, hW₁⟩
  rw [mem_chartOpen_iff_exists_chartPt] at hWU
  rcases hWU with ⟨y, rfl⟩
  rw [hS₁eq] at hW₁
  simp only [Set.mem_ofPred_eq, not_forall] at hW₁
  rcases hW₁ with ⟨F, hFS₁, hFne⟩
  rcases hS₁hom F hFS₁ with ⟨d, hd⟩
  let f : MvPolynomial (Fin 2) ℂ := chartPullback k F
  have hf₁ : f ∈ chartIdeal k (C₁ : Set Xset) := by
    intro y' hy'
    rw [hS₁eq] at hy'
    have h0 := hy' F hFS₁
    rw [eval_chartPullback]
    exact (eval_pluckerMap_Wpt_eq_zero_iff hd (chartVec k y') (chartVec_ne_zero k y')).mp h0
  have hf₂ : f ∉ chartIdeal k (C₂ : Set Xset) := by
    intro hmem
    have h0 := hmem y hW₂
    rw [eval_chartPullback] at h0
    exact hFne ((eval_pluckerMap_Wpt_eq_zero_iff hd (chartVec k y) (chartVec_ne_zero k y)).mpr h0)
  rw [heq] at hf₂
  exact hf₂ hf₁

lemma krullDim_Xset_le_two : topologicalKrullDim Xset ≤ (2 : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim]
  refine sSup_le ?_
  rintro _ ⟨s, rfl⟩
  rcases (s 0).isIrreducible.nonempty with ⟨x₀, hx₀⟩
  rcases exists_chartOpen_mem x₀ with ⟨k, hx₀U⟩
  have hne : ∀ i : Fin (s.length + 1), ((s i : Set Xset) ∩ chartOpen k).Nonempty := by
    intro i
    exact ⟨x₀, (LTSeries.strictMono s).monotone (Fin.zero_le i) hx₀, hx₀U⟩
  let t : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) :=
    { length := s.length
      toFun := fun i => ⟨chartIdeal k (s (Fin.rev i) : Set Xset),
        chartIdeal_isPrime k (s (Fin.rev i)) (hne (Fin.rev i))⟩
      step := fun i => by
        have hlt_rev : Fin.rev i.succ < Fin.rev i.castSucc := by
          rw [Fin.rev_lt_rev]
          exact Fin.castSucc_lt_succ
        exact chartIdeal_strictAnti k (hne (Fin.rev i.succ)) (LTSeries.strictMono s hlt_rev) }
  have hdim : (t.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 2) ℂ) :=
    Order.LTSeries.length_le_krullDim t
  have hring : ringKrullDim (MvPolynomial (Fin 2) ℂ) = (2 : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp
  rw [hring] at hdim
  exact hdim

lemma krullDim_Xset_eq_two : topologicalKrullDim Xset = (2 : WithBot ℕ∞) :=
  le_antisymm krullDim_Xset_le_two two_le_krullDim_Xset

end OMA.P_mo_188681

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188681.main) := by
  intro hmain
  have h := hmain ℂ 2 (by norm_num) OMA.P_mo_188681.Xset
    OMA.P_mo_188681.Xset_isClosed
    OMA.P_mo_188681.Xset_isIrreducible
    OMA.P_mo_188681.krullDim_Xset_eq_two
    OMA.P_mo_188681.Xset_base_point_free
    OMA.P_mo_188681.Xset_pairwise_inter
  exact OMA.P_mo_188681.Xset_no_hyperplane h
