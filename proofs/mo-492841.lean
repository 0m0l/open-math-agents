import OMAStatements.S_mo_492841

/-!
# Proof of MathOverflow 492841

We prove the three assertions of `OMA.S_mo_492841.main`:
1. `IsConnected (interior LatinCross)` by identifying `interior LatinCross` as the union of two
   overlapping open rectangles `(0, 1) × (-2, 2)` and `(-1, 2) × (0, 1)`.
2. `HasLatinCrossPartition 4 2` via the explicit 4-cross tiling of the 24 unit squares on
   `CubeSurface 2` (Abel et al. 2017, MathOverflow answer 518039).
3. `HasLatinCrossPartition 5 (Real.sqrt 5)` via the explicit 5-cross rotated-grid folding on
   `CubeSurface (Real.sqrt 5)` (Uehara and Liu, MathOverflow answer 518100).
-/

namespace OMA.P_mo_492841

open OMA.S_mo_492841

/-! ### Section 1: Geometry and connectedness of `interior LatinCross` -/

private def crossCell : Fin 6 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (1, 0)
  | 4 => (0, -1)
  | 5 => (0, -2)

private lemma mem_crossCells_iff (c : ℤ × ℤ) :
    c ∈ crossCells ↔ ∃ j : Fin 6, crossCell j = c := by
  constructor
  · intro hc
    simp only [crossCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  · rintro ⟨j, rfl⟩
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [crossCells, crossCell]

private lemma mem_latinCross_iff (q : ℝ × ℝ) :
    q ∈ LatinCross ↔ ∃ j : Fin 6, q ∈ UnitSquare (crossCell j) := by
  simp only [LatinCross, Set.mem_ofPred_eq, mem_crossCells_iff]
  constructor
  · rintro ⟨c, ⟨j, rfl⟩, hq⟩; exact ⟨j, hq⟩
  · rintro ⟨j, hq⟩; exact ⟨crossCell j, ⟨j, rfl⟩, hq⟩

private lemma isClosed_unitSquare (c : ℤ × ℤ) : IsClosed (UnitSquare c) := by
  have h : UnitSquare c =
      Set.Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Set.Icc (c.2 : ℝ) ((c.2 : ℝ) + 1) := by
    ext ⟨x, y⟩
    simp [UnitSquare, Set.mem_Icc]
    tauto
  rw [h]
  exact isClosed_Icc.prod isClosed_Icc

private def openCross : Set (ℝ × ℝ) :=
  (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-2 : ℝ) 2) ∪
  (Set.Ioo (-1 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1)

private lemma isOpen_openCross : IsOpen openCross :=
  (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)

private lemma openCross_subset_latinCross : openCross ⊆ LatinCross := by
  rintro ⟨x, y⟩ (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
  · dsimp only at hx0 hx1 hy0 hy1
    rw [mem_latinCross_iff]
    by_cases h1 : y ≤ -1
    · exact ⟨5, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · by_cases h2 : y ≤ 0
      · exact ⟨4, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · by_cases h3 : y ≤ 1
        · exact ⟨0, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · exact ⟨1, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · dsimp only at hx0 hx1 hy0 hy1
    rw [mem_latinCross_iff]
    by_cases h1 : x ≤ 0
    · exact ⟨2, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · by_cases h2 : x ≤ 1
      · exact ⟨0, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      · exact ⟨3, by simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma not_mem_latinCross_of_outside {x y : ℝ}
    (h : x < -1 ∨ 2 < x ∨ y < -2 ∨ 2 < y ∨
      (x < 0 ∧ y < 0) ∨ (x < 0 ∧ 1 < y) ∨ (1 < x ∧ y < 0) ∨ (1 < x ∧ 1 < y)) :
    (x, y) ∉ LatinCross := by
  rw [mem_latinCross_iff]
  rintro ⟨j, hq⟩
  fin_cases j <;> simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat] at hq <;>
    rcases h with h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

private lemma interior_latinCross_eq : interior LatinCross = openCross := by
  apply Set.Subset.antisymm
  · intro q hq
    rcases q with ⟨x, y⟩
    have hmem : (x, y) ∈ LatinCross := interior_subset hq
    have hnbhd : LatinCross ∈ nhds (x, y) := mem_interior_iff_mem_nhds.mp hq
    rw [Metric.mem_nhds_iff] at hnbhd
    rcases hnbhd with ⟨ε, hε, hball⟩
    have hpt : ∀ dx dy : ℝ, |dx| < ε / 2 → |dy| < ε / 2 → (x + dx, y + dy) ∈ LatinCross := by
      intro dx dy hdx hdy
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      simp only [add_sub_cancel_left]
      exact max_lt (lt_trans hdx (half_lt_self hε)) (lt_trans hdy (half_lt_self hε))
    set δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    have hδ2 : |δ| < ε / 2 := by rw [abs_of_pos hδ]; dsimp [δ]; linarith
    have hmδ2 : |-δ| < ε / 2 := by rw [abs_neg, abs_of_pos hδ]; dsimp [δ]; linarith
    have hz2 : |(0 : ℝ)| < ε / 2 := by simp; positivity
    have hxm1 : -1 < x := by
      by_contra hle; push Not at hle
      exact not_mem_latinCross_of_outside (Or.inl (by linarith)) (hpt (-δ) 0 hmδ2 hz2)
    have hx2 : x < 2 := by
      by_contra hle; push Not at hle
      exact not_mem_latinCross_of_outside (Or.inr (Or.inl (by linarith))) (hpt δ 0 hδ2 hz2)
    have hym2 : -2 < y := by
      by_contra hle; push Not at hle
      exact not_mem_latinCross_of_outside
        (Or.inr (Or.inr (Or.inl (by linarith)))) (hpt 0 (-δ) hz2 hmδ2)
    have hy2 : y < 2 := by
      by_contra hle; push Not at hle
      exact not_mem_latinCross_of_outside
        (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))) (hpt 0 δ hz2 hδ2)
    by_cases h01x : 0 < x ∧ x < 1
    · exact Or.inl ⟨⟨h01x.1, h01x.2⟩, ⟨hym2, hy2⟩⟩
    · refine Or.inr ⟨⟨hxm1, hx2⟩, ?_, ?_⟩
      · by_contra hle; push Not at hle
        by_cases hx0 : x ≤ 0
        · exact not_mem_latinCross_of_outside
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))))
            (hpt (-δ) (-δ) hmδ2 hmδ2)
        · have hx1 : 1 ≤ x := by push Not at hx0; by_contra h; exact h01x ⟨hx0, not_le.mp h⟩
          exact not_mem_latinCross_of_outside
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))))))
            (hpt δ (-δ) hδ2 hmδ2)
      · by_contra hle; push Not at hle
        by_cases hx0 : x ≤ 0
        · exact not_mem_latinCross_of_outside
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))))
            (hpt (-δ) δ hmδ2 hδ2)
        · have hx1 : 1 ≤ x := by push Not at hx0; by_contra h; exact h01x ⟨hx0, not_le.mp h⟩
          exact not_mem_latinCross_of_outside
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))))))
            (hpt δ δ hδ2 hδ2)
  · exact interior_maximal openCross_subset_latinCross isOpen_openCross

private theorem isConnected_interior_latinCross : IsConnected (interior LatinCross) := by
  rw [interior_latinCross_eq]
  have h1 : IsConnected (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-2 : ℝ) 2) :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))
  have h2 : IsConnected (Set.Ioo (-1 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))
  refine IsConnected.union ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), ?_, ?_⟩ h1 h2 <;>
    simp [Set.mem_prod, Set.mem_Ioo] <;> norm_num

private lemma not_int_of_mem_interior {q : ℝ × ℝ} (hq : q ∈ interior LatinCross) (a b : ℤ) :
    ¬ (q.1 = a ∧ q.2 = b) := by
  rw [interior_latinCross_eq] at hq
  rintro ⟨h1, h2⟩
  rcases hq with ⟨⟨hx0, hx1⟩, _⟩ | ⟨_, ⟨hy0, hy1⟩⟩
  · rw [h1] at hx0 hx1
    have h0 : (0 : ℤ) < a := by exact_mod_cast hx0
    have h1' : a < 1 := by exact_mod_cast hx1
    omega
  · rw [h2] at hy0 hy1
    have h0 : (0 : ℤ) < b := by exact_mod_cast hy0
    have h1' : b < 1 := by exact_mod_cast hy1
    omega

/-! ### Section 2: Cube face frames, `Fin 4` unit-square rotations, and `mkCrossMap` -/

private def v3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

private def faceO : Fin 6 → Fin 3 → ℝ
  | 0 => v3 0 0 0
  | 1 => v3 0 0 1
  | 2 => v3 0 0 0
  | 3 => v3 1 1 0
  | 4 => v3 1 0 0
  | 5 => v3 0 1 0

private def faceEx : Fin 6 → Fin 3 → ℝ
  | 0 => v3 0 1 0
  | 1 => v3 1 0 0
  | 2 => v3 1 0 0
  | 3 => v3 (-1) 0 0
  | 4 => v3 0 1 0
  | 5 => v3 0 (-1) 0

private def faceEy : Fin 6 → Fin 3 → ℝ
  | 0 => v3 1 0 0
  | 1 => v3 0 1 0
  | 2 => v3 0 0 1
  | 3 => v3 0 0 1
  | 4 => v3 0 0 1
  | 5 => v3 0 0 1

private def faceN : Fin 6 → Fin 3 → ℝ
  | 0 => v3 0 0 (-1)
  | 1 => v3 0 0 1
  | 2 => v3 0 (-1) 0
  | 3 => v3 0 1 0
  | 4 => v3 1 0 0
  | 5 => v3 (-1) 0 0

private def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private lemma sum_fin3_sq (p q : Fin 3 → ℝ) :
    ∑ i : Fin 3, (p i - q i) ^ 2 =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  simp [Fin.sum_univ_three]

private lemma frame_dist_sq (f : Fin 6) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ∑ i : Fin 3,
      ((faceO f i + a₁ * faceEx f i + b₁ * faceEy f i + c₁ * faceN f i) -
       (faceO f i + a₂ * faceEx f i + b₂ * faceEy f i + c₂ * faceN f i)) ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 := by
  fin_cases f <;> simp [Fin.sum_univ_three, faceO, faceEx, faceEy, faceN, v3] <;> ring

private lemma frame_mem_cubeSurface (f : Fin 6) (a b c : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 0)
    (hbd : a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 ∨ c = 0 ∨ c = -1) :
    (fun i => faceO f i + a * faceEx f i + b * faceEy f i + c * faceN f i) ∈ CubeSurface 1 := by
  fin_cases f <;>
    simp only [CubeSurface, Set.mem_ofPred_eq, faceO, faceEx, faceEy, faceN, v3] <;>
    refine ⟨fun i => by fin_cases i <;> dsimp only <;> exact ⟨by linarith, by linarith⟩, ?_⟩ <;>
    rcases hbd with h | h | h | h | h | h <;>
    first
    | exact ⟨0, Or.inl (by dsimp only; linarith)⟩
    | exact ⟨0, Or.inr (by dsimp only; linarith)⟩
    | exact ⟨1, Or.inl (by dsimp only; linarith)⟩
    | exact ⟨1, Or.inr (by dsimp only; linarith)⟩
    | exact ⟨2, Or.inl (by dsimp only; linarith)⟩
    | exact ⟨2, Or.inr (by dsimp only; linarith)⟩

private lemma cubeSurface_smul {s : ℝ} (hs : 0 < s) {p : Fin 3 → ℝ} :
    (fun i => s * p i) ∈ CubeSurface s ↔ p ∈ CubeSurface 1 := by
  simp only [CubeSurface, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, ⟨i, hi⟩⟩
    refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
    · have hj := h1 j
      exact ⟨nonneg_of_mul_nonneg_right hj.1 hs,
        le_of_mul_le_mul_left (by linarith : s * p j ≤ s * 1) hs⟩
    · rcases hi with hi | hi
      · left; exact (mul_eq_zero.mp hi).resolve_left hs.ne'
      · right; exact mul_left_cancel₀ hs.ne' (by linarith)
  · rintro ⟨h1, ⟨i, hi⟩⟩
    refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
    · have hj := h1 j
      exact ⟨mul_nonneg hs.le hj.1, by nlinarith⟩
    · rcases hi with hi | hi
      · left; simp [hi]
      · right; simp [hi]

private lemma cubeFace_smul {s : ℝ} (hs : 0 < s) (f : Fin 6) {p : Fin 3 → ℝ} :
    (fun i => s * p i) ∈ CubeFace s f ↔ p ∈ CubeFace 1 f := by
  simp only [CubeFace, Set.mem_ofPred_eq, cubeSurface_smul hs]
  fin_cases f <;> simp [hs.ne']

private lemma cubeFace_of_cubeSurface {s : ℝ} {p : Fin 3 → ℝ} (hp : p ∈ CubeSurface s) :
    ∃ f : Fin 6, p ∈ CubeFace s f := by
  rcases hp.2 with ⟨i, hi⟩
  fin_cases i
  · rcases hi with h | h
    · exact ⟨5, hp, h⟩
    · exact ⟨4, hp, h⟩
  · rcases hi with h | h
    · exact ⟨2, hp, h⟩
    · exact ⟨3, hp, h⟩
  · rcases hi with h | h
    · exact ⟨0, hp, h⟩
    · exact ⟨1, hp, h⟩

private lemma frame_reconstruct (f : Fin 6) {p : Fin 3 → ℝ} (hp : p ∈ CubeFace 1 f) :
    (fun i => faceO f i + dot3 (fun k => p k - faceO f k) (faceEx f) * faceEx f i +
      dot3 (fun k => p k - faceO f k) (faceEy f) * faceEy f i) = p := by
  rcases hp with ⟨_, hf⟩
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  fin_cases f <;> rcases hi with rfl | rfl | rfl <;>
    simp only [faceO, faceEx, faceEy, dot3, v3] at hf ⊢ <;> linarith

private lemma face_coords_bounds (f : Fin 6) {p : Fin 3 → ℝ} (hp : p ∈ CubeFace 1 f) :
    0 ≤ dot3 (fun k => p k - faceO f k) (faceEx f) ∧
    dot3 (fun k => p k - faceO f k) (faceEx f) ≤ 1 ∧
    0 ≤ dot3 (fun k => p k - faceO f k) (faceEy f) ∧
    dot3 (fun k => p k - faceO f k) (faceEy f) ≤ 1 := by
  rcases hp with ⟨⟨hb, _⟩, _⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  fin_cases f <;> simp only [faceO, faceEx, faceEy, dot3, v3] <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private def applyRot : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | 0, q => (q.1, q.2)
  | 1, q => (1 - q.2, q.1)
  | 2, q => (1 - q.1, 1 - q.2)
  | 3, q => (q.2, 1 - q.1)

private lemma continuous_applyRot (r : Fin 4) : Continuous (applyRot r) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl | rfl
  · exact continuous_fst.prodMk continuous_snd
  · exact (continuous_const.sub continuous_snd).prodMk continuous_fst
  · exact (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  · exact continuous_snd.prodMk (continuous_const.sub continuous_fst)

private lemma applyRot_add (r₁ r₂ : Fin 4) (q : ℝ × ℝ) :
    applyRot r₁ (applyRot r₂ q) = applyRot (r₁ + r₂) q := by
  fin_cases r₁ <;> fin_cases r₂ <;> ext <;> simp [applyRot] <;> ring

private lemma applyRot_zero (q : ℝ × ℝ) : applyRot 0 q = q := by
  ext <;> rfl

private lemma applyRot_neg_cancel (r : Fin 4) (q : ℝ × ℝ) :
    applyRot r (applyRot (-r) q) = q := by
  rw [applyRot_add, add_neg_cancel, applyRot_zero]

private lemma applyRot_neg_zero (q : ℝ × ℝ) : applyRot (-(0 : Fin 4)) q = (q.1, q.2) := rfl
private lemma applyRot_neg_one (q : ℝ × ℝ) : applyRot (-(1 : Fin 4)) q = (q.2, 1 - q.1) := rfl
private lemma applyRot_neg_two (q : ℝ × ℝ) : applyRot (-(2 : Fin 4)) q = (1 - q.1, 1 - q.2) := rfl
private lemma applyRot_neg_three (q : ℝ × ℝ) : applyRot (-(3 : Fin 4)) q = (1 - q.2, q.1) := rfl

private lemma applyRot_cancel_neg (r : Fin 4) (q : ℝ × ℝ) :
    applyRot (-r) (applyRot r q) = q := by
  rw [applyRot_add, neg_add_cancel, applyRot_zero]

private lemma applyRot_dist_sq (r : Fin 4) (q₁ q₂ : ℝ × ℝ) :
    ((applyRot r q₁).1 - (applyRot r q₂).1) ^ 2 + ((applyRot r q₁).2 - (applyRot r q₂).2) ^ 2 =
      (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2 := by
  fin_cases r <;> simp [applyRot] <;> ring

private lemma applyRot_mem_unit (r : Fin 4) {q : ℝ × ℝ}
    (h1 : 0 ≤ q.1) (h2 : q.1 ≤ 1) (h3 : 0 ≤ q.2) (h4 : q.2 ≤ 1) :
    0 ≤ (applyRot r q).1 ∧ (applyRot r q).1 ≤ 1 ∧
    0 ≤ (applyRot r q).2 ∧ (applyRot r q).2 ≤ 1 := by
  fin_cases r <;> simp only [applyRot] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma applyRot_not_corner (r : Fin 4) {q : ℝ × ℝ}
    (hnc : ¬ ((q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = 0 ∨ q.2 = 1))) :
    ¬ (((applyRot r q).1 = 0 ∨ (applyRot r q).1 = 1) ∧
       ((applyRot r q).2 = 0 ∨ (applyRot r q).2 = 1)) := by
  fin_cases r <;> simp only [applyRot] <;> rintro ⟨h1 | h1, h2 | h2⟩ <;> apply hnc
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩
  · exact ⟨Or.inr h1, Or.inl h2⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩
  · exact ⟨Or.inl h2, Or.inr (by linarith)⟩
  · exact ⟨Or.inr h2, Or.inr (by linarith)⟩
  · exact ⟨Or.inl h2, Or.inl (by linarith)⟩
  · exact ⟨Or.inr h2, Or.inl (by linarith)⟩
  · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
  · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
  · exact ⟨Or.inr (by linarith), Or.inl h1⟩
  · exact ⟨Or.inl (by linarith), Or.inl h1⟩
  · exact ⟨Or.inr (by linarith), Or.inr h1⟩
  · exact ⟨Or.inl (by linarith), Or.inr h1⟩

/-! Generic piecewise map on `LatinCross` built from 6 cell maps `M : Fin 6 → ℝ × ℝ → Fin 3 → ℝ`. -/

private noncomputable def mkCrossMap (M : Fin 6 → ℝ × ℝ → Fin 3 → ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  if q.1 < 0 then M 2 (q.1 + 1, q.2)
  else if 1 < q.1 then M 3 (q.1 - 1, q.2)
  else if 1 < q.2 then M 1 (q.1, q.2 - 1)
  else if q.2 < -1 then M 5 (q.1, q.2 + 2)
  else if q.2 < 0 then M 4 (q.1, q.2 + 1)
  else M 0 (q.1, q.2)

private def EdgesGlue (M : Fin 6 → ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → M 0 (z, 1) = M 1 (z, 0)) ∧
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → M 0 (0, z) = M 2 (1, z)) ∧
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → M 0 (1, z) = M 3 (0, z)) ∧
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → M 0 (z, 0) = M 4 (z, 1)) ∧
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → M 4 (z, 0) = M 5 (z, 1))

private lemma mkCrossMap_eq_on_cell {M : Fin 6 → ℝ × ℝ → Fin 3 → ℝ} (hglue : EdgesGlue M)
    (j : Fin 6) {q : ℝ × ℝ} (hq : q ∈ UnitSquare (crossCell j)) :
    mkCrossMap M q = M j (q.1 - (crossCell j).1, q.2 - (crossCell j).2) := by
  rcases hglue with ⟨h01, h02, h03, h04, h45⟩
  rcases q with ⟨x, y⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [UnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one,
      Int.cast_neg, Int.cast_ofNat, zero_add, sub_zero, sub_neg_eq_add] at hq ⊢ <;>
    rcases hq with ⟨hx0, hx1, hy0, hy1⟩
  · -- j = 0: x ∈ [0, 1], y ∈ [0, 1]
    simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1, not_lt.mpr hy1,
      show ¬ (y < -1) by linarith, not_lt.mpr hy0, ↓reduceIte]
  · -- j = 1: x ∈ [0, 1], y ∈ [1, 2]
    by_cases h : 1 < y
    · simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1, h, ↓reduceIte]
    · have hy : y = 1 := by linarith
      subst hy
      simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1, lt_irrefl,
        show ¬ ((1 : ℝ) < -1) by norm_num, show ¬ ((1 : ℝ) < 0) by norm_num,
        ↓reduceIte, sub_self]
      exact h01 x hx0 hx1
  · -- j = 2: x ∈ [-1, 0], y ∈ [0, 1]
    by_cases h : x < 0
    · simp only [mkCrossMap, h, ↓reduceIte]
    · have hx : x = 0 := by linarith
      subst hx
      simp only [mkCrossMap, lt_irrefl, show ¬ ((1 : ℝ) < 0) by norm_num, not_lt.mpr hy1,
        show ¬ (y < -1) by linarith, not_lt.mpr hy0, ↓reduceIte, zero_add]
      exact h02 y hy0 hy1
  · -- j = 3: x ∈ [1, 2], y ∈ [0, 1]
    by_cases h : 1 < x
    · simp only [mkCrossMap, show ¬ (x < 0) by linarith, h, ↓reduceIte]
    · have hx : x = 1 := by linarith
      subst hx
      simp only [mkCrossMap, show ¬ ((1 : ℝ) < 0) by norm_num, lt_irrefl, not_lt.mpr hy1,
        show ¬ (y < -1) by linarith, not_lt.mpr hy0, ↓reduceIte, sub_self]
      exact h03 y hy0 hy1
  · -- j = 4: x ∈ [0, 1], y ∈ [-1, 0]
    by_cases h : y < 0
    · simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1,
        show ¬ (1 < y) by linarith, not_lt.mpr hy0, h, ↓reduceIte]
    · have hy : y = 0 := by linarith
      subst hy
      simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1, show ¬ ((1 : ℝ) < 0) by norm_num,
        show ¬ ((0 : ℝ) < -1) by norm_num, lt_irrefl, ↓reduceIte, zero_add]
      exact h04 x hx0 hx1
  · -- j = 5: x ∈ [0, 1], y ∈ [-2, -1]
    by_cases h : y < -1
    · simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1,
        show ¬ (1 < y) by linarith, h, ↓reduceIte]
    · have hy : y = -1 := by linarith
      subst hy
      simp only [mkCrossMap, not_lt.mpr hx0, not_lt.mpr hx1, show ¬ ((1 : ℝ) < -1) by norm_num,
        lt_irrefl, show (-1 : ℝ) < 0 by norm_num, ↓reduceIte]
      have h1 : (-1 : ℝ) + 1 = 0 := by norm_num
      have h2 : (-1 : ℝ) + 2 = 1 := by norm_num
      rw [h1, h2]
      exact h45 x hx0 hx1

private lemma continuousOn_mkCrossMap {M : Fin 6 → ℝ × ℝ → Fin 3 → ℝ}
    (hglue : EdgesGlue M) (hcont : ∀ j : Fin 6, Continuous (M j)) :
    ContinuousOn (mkCrossMap M) LatinCross := by
  have hcell : ∀ j : Fin 6, ContinuousOn (mkCrossMap M) (UnitSquare (crossCell j)) := by
    intro j
    have hfun : Continuous (fun q : ℝ × ℝ => M j (q.1 - (crossCell j).1, q.2 - (crossCell j).2)) :=
      (hcont j).comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))
    exact hfun.continuousOn.congr (fun q hq => mkCrossMap_eq_on_cell hglue j hq)
  have hU : LatinCross =
      UnitSquare (crossCell 0) ∪ (UnitSquare (crossCell 1) ∪ (UnitSquare (crossCell 2) ∪
      (UnitSquare (crossCell 3) ∪ (UnitSquare (crossCell 4) ∪ UnitSquare (crossCell 5))))) := by
    ext q
    rw [mem_latinCross_iff]
    simp only [Set.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
      rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hj]
    · rintro (h | h | h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
  rw [hU]
  have hc := isClosed_unitSquare
  exact (hcell 0).union_of_isClosed
    ((hcell 1).union_of_isClosed
      ((hcell 2).union_of_isClosed
        ((hcell 3).union_of_isClosed
          ((hcell 4).union_of_isClosed (hcell 5) (hc _) (hc _))
          (hc _) ((hc _).union (hc _)))
        (hc _) ((hc _).union ((hc _).union (hc _))))
      (hc _) ((hc _).union ((hc _).union ((hc _).union (hc _)))))
    (hc _) ((hc _).union ((hc _).union ((hc _).union ((hc _).union (hc _)))))

/-! ### Section 3: The `n = 4` Latin-cross partition of `CubeSurface 2` -/

private def cellMap4 (f : Fin 6) (ix iy : Fin 2) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => 2 * faceO f i + ((ix.val : ℝ) + q.1) * faceEx f i + ((iy.val : ℝ) + q.2) * faceEy f i

private lemma continuous_cellMap4 (f : Fin 6) (ix iy : Fin 2) : Continuous (cellMap4 f ix iy) := by
  apply continuous_pi
  intro i
  dsimp [cellMap4]
  fun_prop

private lemma cellMap4_mem_cubeSurface (f : Fin 6) (ix iy : Fin 2) {q : ℝ × ℝ}
    (h1 : 0 ≤ q.1) (h2 : q.1 ≤ 1) (h3 : 0 ≤ q.2) (h4 : q.2 ≤ 1) :
    cellMap4 f ix iy q ∈ CubeSurface 2 := by
  have hunit : (fun i => faceO f i + (((ix.val : ℝ) + q.1) / 2) * faceEx f i +
      (((iy.val : ℝ) + q.2) / 2) * faceEy f i + 0 * faceN f i) ∈ CubeSurface 1 := by
    refine frame_mem_cubeSurface f _ _ 0 ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · have : (0 : ℝ) ≤ ix.val := Nat.cast_nonneg _; linarith
    · have : (ix.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ix.isLt
      linarith
    · have : (0 : ℝ) ≤ iy.val := Nat.cast_nonneg _; linarith
    · have : (iy.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ iy.isLt
      linarith
  have hscaled := (cubeSurface_smul (s := 2) (by norm_num)).mpr hunit
  convert hscaled using 1
  funext i
  simp [cellMap4]
  ring

private lemma cellMap4_dist_sq (f : Fin 6) (ix iy : Fin 2) (q₁ q₂ : ℝ × ℝ) :
    ∑ i : Fin 3, (cellMap4 f ix iy q₁ i - cellMap4 f ix iy q₂ i) ^ 2 =
      (q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2 := by
  have h := frame_dist_sq f ((ix.val : ℝ) + q₁.1) ((iy.val : ℝ) + q₁.2) 0
    ((ix.val : ℝ) + q₂.1) ((iy.val : ℝ) + q₂.2) 0
  have hlin : ∀ i : Fin 3,
      cellMap4 f ix iy q₁ i - cellMap4 f ix iy q₂ i =
        (faceO f i + ((ix.val : ℝ) + q₁.1) * faceEx f i + ((iy.val : ℝ) + q₁.2) * faceEy f i +
          0 * faceN f i) -
        (faceO f i + ((ix.val : ℝ) + q₂.1) * faceEx f i + ((iy.val : ℝ) + q₂.2) * faceEy f i +
          0 * faceN f i) := by
    intro i; simp [cellMap4]; ring
  simp_rw [hlin, h]
  ring

private def cross4 : Fin 4 → Fin 6 → Fin 6 × Fin 2 × Fin 2 × Fin 4
  | 0, 0 => (0, 0, 0, 0)
  | 0, 1 => (0, 0, 1, 0)
  | 0, 2 => (2, 0, 0, 3)
  | 0, 3 => (0, 1, 0, 0)
  | 0, 4 => (5, 1, 0, 2)
  | 0, 5 => (5, 1, 1, 2)
  | 1, 0 => (3, 0, 0, 3)
  | 1, 1 => (3, 1, 0, 3)
  | 1, 2 => (3, 0, 1, 3)
  | 1, 3 => (0, 1, 1, 2)
  | 1, 4 => (4, 1, 0, 3)
  | 1, 5 => (4, 0, 0, 3)
  | 2, 0 => (1, 0, 1, 3)
  | 2, 1 => (1, 1, 1, 3)
  | 2, 2 => (3, 1, 1, 1)
  | 2, 3 => (1, 0, 0, 3)
  | 2, 4 => (5, 0, 1, 0)
  | 2, 5 => (5, 0, 0, 0)
  | 3, 0 => (2, 1, 1, 1)
  | 3, 1 => (2, 0, 1, 1)
  | 3, 2 => (2, 1, 0, 1)
  | 3, 3 => (1, 1, 0, 1)
  | 3, 4 => (4, 0, 1, 1)
  | 3, 5 => (4, 1, 1, 1)

private def inv4 : Fin 6 → Fin 2 → Fin 2 → Fin 4 × Fin 6 × Fin 4
  | 0, 0, 0 => (0, 0, 0)
  | 0, 0, 1 => (0, 1, 0)
  | 0, 1, 0 => (0, 3, 0)
  | 0, 1, 1 => (1, 3, 2)
  | 1, 0, 0 => (2, 3, 3)
  | 1, 0, 1 => (2, 0, 3)
  | 1, 1, 0 => (3, 3, 1)
  | 1, 1, 1 => (2, 1, 3)
  | 2, 0, 0 => (0, 2, 3)
  | 2, 0, 1 => (3, 1, 1)
  | 2, 1, 0 => (3, 2, 1)
  | 2, 1, 1 => (3, 0, 1)
  | 3, 0, 0 => (1, 0, 3)
  | 3, 0, 1 => (1, 2, 3)
  | 3, 1, 0 => (1, 1, 3)
  | 3, 1, 1 => (2, 2, 1)
  | 4, 0, 0 => (1, 5, 3)
  | 4, 0, 1 => (3, 4, 1)
  | 4, 1, 0 => (1, 4, 3)
  | 4, 1, 1 => (3, 5, 1)
  | 5, 0, 0 => (2, 5, 0)
  | 5, 0, 1 => (2, 4, 0)
  | 5, 1, 0 => (0, 4, 2)
  | 5, 1, 1 => (0, 5, 2)

private lemma cross4_inv4 (f : Fin 6) (ix iy : Fin 2) :
    cross4 (inv4 f ix iy).1 (inv4 f ix iy).2.1 = (f, ix, iy, (inv4 f ix iy).2.2) := by
  revert f ix iy; decide

private lemma inv4_cross4 (k : Fin 4) (j : Fin 6) :
    inv4 (cross4 k j).1 (cross4 k j).2.1 (cross4 k j).2.2.1 = (k, j, (cross4 k j).2.2.2) := by
  revert k j; decide

private def cellM4 (k : Fin 4) (j : Fin 6) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let (f, ix, iy, r) := cross4 k j
  cellMap4 f ix iy (applyRot r q)

private noncomputable def phi4 (k : Fin 4) : ℝ × ℝ → Fin 3 → ℝ :=
  mkCrossMap (cellM4 k)

private lemma edgesGlue_cellM4 (k : Fin 4) : EdgesGlue (cellM4 k) := by
  fin_cases k <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro z _ _; funext i; fin_cases i <;>
      simp [cellM4, cross4, cellMap4, applyRot, faceO, faceEx, faceEy, v3] <;> ring)

private lemma isFlatFolding_phi4 (k : Fin 4) : IsFlatFolding 2 (phi4 k) := by
  have hglue := edgesGlue_cellM4 k
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [mem_latinCross_iff] at hq
    rcases hq with ⟨j, hqj⟩
    rw [phi4, mkCrossMap_eq_on_cell hglue j hqj]
    rcases hqj with ⟨hx0, hx1, hy0, hy1⟩
    have hrot := applyRot_mem_unit (cross4 k j).2.2.2
      (q := (q.1 - (crossCell j).1, q.2 - (crossCell j).2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact cellMap4_mem_cubeSurface _ _ _ hrot.1 hrot.2.1 hrot.2.2.1 hrot.2.2.2
  · exact continuousOn_mkCrossMap hglue (fun j =>
      (continuous_cellMap4 _ _ _).comp (continuous_applyRot _))
  · intro c hc f q₁ hq₁ q₂ hq₂ _ _
    rw [mem_crossCells_iff] at hc
    rcases hc with ⟨j, rfl⟩
    rw [phi4, mkCrossMap_eq_on_cell hglue j hq₁, mkCrossMap_eq_on_cell hglue j hq₂]
    dsimp [cellM4]
    rw [cellMap4_dist_sq, applyRot_dist_sq]
    ring

private lemma cover_phi4 : (⋃ k : Fin 4, phi4 k '' LatinCross) = CubeSurface 2 := by
  apply Set.Subset.antisymm
  · rintro p ⟨_, ⟨k, rfl⟩, q, hq, rfl⟩
    exact (isFlatFolding_phi4 k).1 q hq
  · intro p hp
    have hp1 : (fun i => (1 / 2 : ℝ) * p i) ∈ CubeSurface 1 := by
      have h := (cubeSurface_smul (s := 2) (by norm_num) (p := fun i => (1 / 2 : ℝ) * p i)).mp
      apply h
      convert hp using 1
      funext i; ring
    rcases cubeFace_of_cubeSurface hp1 with ⟨f, hf⟩
    set u := 2 * dot3 (fun i => (1 / 2 : ℝ) * p i - faceO f i) (faceEx f)
    set v := 2 * dot3 (fun i => (1 / 2 : ℝ) * p i - faceO f i) (faceEy f)
    have hbd := face_coords_bounds f hf
    have hu0 : 0 ≤ u := by linarith
    have hu2 : u ≤ 2 := by linarith
    have hv0 : 0 ≤ v := by linarith
    have hv2 : v ≤ 2 := by linarith
    set ix : Fin 2 := if u ≤ 1 then 0 else 1
    set iy : Fin 2 := if v ≤ 1 then 0 else 1
    set s : ℝ := u - (ix.val : ℝ)
    set t : ℝ := v - (iy.val : ℝ)
    have hs0 : 0 ≤ s := by dsimp [s, ix]; split_ifs <;> simp <;> linarith
    have hs1 : s ≤ 1 := by dsimp [s, ix]; split_ifs <;> simp <;> linarith
    have ht0 : 0 ≤ t := by dsimp [t, iy]; split_ifs <;> simp <;> linarith
    have ht1 : t ≤ 1 := by dsimp [t, iy]; split_ifs <;> simp <;> linarith
    rcases hinv4 : inv4 f ix iy with ⟨k, j, r⟩
    have hci : cross4 k j = (f, ix, iy, r) := by
      have h := cross4_inv4 f ix iy; rw [hinv4] at h; exact h
    set w := applyRot (-r) (s, t)
    set q : ℝ × ℝ := ((crossCell j).1 + w.1, (crossCell j).2 + w.2)
    have hw := applyRot_mem_unit (-r) (q := (s, t)) hs0 hs1 ht0 ht1
    have hqj : q ∈ UnitSquare (crossCell j) := by
      simp [UnitSquare, q]
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
    refine Set.mem_iUnion.mpr ⟨k, q, (mem_latinCross_iff q).mpr ⟨j, hqj⟩, ?_⟩
    rw [phi4, mkCrossMap_eq_on_cell (edgesGlue_cellM4 k) j hqj]
    have hsub : (q.1 - (crossCell j).1, q.2 - (crossCell j).2) = w := by
      ext <;> simp [q]
    rw [hsub]
    dsimp [cellM4]
    rw [hci]
    dsimp only
    rw [applyRot_neg_cancel]
    have hrec := frame_reconstruct f hf
    funext i
    have hri := congrFun hrec i
    dsimp [cellMap4, s, t]
    have hsu : (ix.val : ℝ) + (u - (ix.val : ℝ)) = u := by ring
    have htv : (iy.val : ℝ) + (v - (iy.val : ℝ)) = v := by ring
    rw [hsu, htv]
    dsimp [u, v]
    linarith

/-! Interior uniqueness for `n = 4`: split `interior LatinCross` into 6 open cells + 5 open edges. -/

private def OpenUnitSquare (c : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (c.1 : ℝ) < q.1 ∧ q.1 < (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) < q.2 ∧ q.2 < (c.2 : ℝ) + 1}

private def internalEdgePt : Fin 5 → ℝ → ℝ × ℝ
  | 0, z => (z, 1)
  | 1, z => (0, z)
  | 2, z => (1, z)
  | 3, z => (z, 0)
  | 4, z => (z, -1)

private lemma interior_latinCross_decomp {q : ℝ × ℝ} (hq : q ∈ interior LatinCross) :
    (∃ j : Fin 6, q ∈ OpenUnitSquare (crossCell j)) ∨
    (∃ e : Fin 5, ∃ z : ℝ, 0 < z ∧ z < 1 ∧ q = internalEdgePt e z) := by
  rw [interior_latinCross_eq] at hq
  rcases q with ⟨x, y⟩
  rcases hq with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  · by_cases hy_m1 : y < -1
    · exact Or.inl ⟨5, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · by_cases hyeq_m1 : y = -1
      · exact Or.inr ⟨4, x, hx0, hx1, by simp [internalEdgePt, hyeq_m1]⟩
      · by_cases hy_0 : y < 0
        · have hy_gt : -1 < y := lt_of_le_of_ne (not_lt.mp hy_m1) (Ne.symm hyeq_m1)
          exact Or.inl ⟨4, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · by_cases hyeq_0 : y = 0
          · exact Or.inr ⟨3, x, hx0, hx1, by simp [internalEdgePt, hyeq_0]⟩
          · by_cases hy_1 : y < 1
            · have hy_gt : 0 < y := lt_of_le_of_ne (not_lt.mp hy_0) (Ne.symm hyeq_0)
              exact Or.inl ⟨0, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
            · by_cases hyeq_1 : y = 1
              · exact Or.inr ⟨0, x, hx0, hx1, by simp [internalEdgePt, hyeq_1]⟩
              · have hy_gt : 1 < y := lt_of_le_of_ne (not_lt.mp hy_1) (Ne.symm hyeq_1)
                exact Or.inl ⟨1, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · by_cases hx_0 : x < 0
    · exact Or.inl ⟨2, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · by_cases hxeq_0 : x = 0
      · exact Or.inr ⟨1, y, hy0, hy1, by simp [internalEdgePt, hxeq_0]⟩
      · by_cases hx_1 : x < 1
        · have hx_gt : 0 < x := lt_of_le_of_ne (not_lt.mp hx_0) (Ne.symm hxeq_0)
          exact Or.inl ⟨0, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
        · by_cases hxeq_1 : x = 1
          · exact Or.inr ⟨2, y, hy0, hy1, by simp [internalEdgePt, hxeq_1]⟩
          · have hx_gt : 1 < x := lt_of_le_of_ne (not_lt.mp hx_1) (Ne.symm hxeq_1)
            exact Or.inl ⟨3, by simp only [OpenUnitSquare, crossCell, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private def isGridInt (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = 2

private lemma not_isGridInt_of_Ioo_01 {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ¬ isGridInt x := by
  rintro (h | h | h) <;> linarith

private lemma not_isGridInt_of_Ioo_12 {x : ℝ} (h0 : 1 < x) (h1 : x < 2) : ¬ isGridInt x := by
  rintro (h | h | h) <;> linarith

private lemma fin2_add_Ioo_not_gridInt (a : Fin 2) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ isGridInt ((a.val : ℝ) + s) := by
  fin_cases a <;> rintro (h | h | h) <;> simp at h <;> linarith

private lemma fin2_sub_Ioo_not_gridInt (a : Fin 2) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ isGridInt (2 - ((a.val : ℝ) + s)) := by
  fin_cases a <;> rintro (h | h | h) <;> simp at h <;> linarith

private lemma open_cell_gridInt (f : Fin 6) (ix iy : Fin 2) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    match f with
    | 0 => ¬ isGridInt (cellMap4 f ix iy (s, t) 0) ∧ ¬ isGridInt (cellMap4 f ix iy (s, t) 1) ∧
           cellMap4 f ix iy (s, t) 2 = 0
    | 1 => ¬ isGridInt (cellMap4 f ix iy (s, t) 0) ∧ ¬ isGridInt (cellMap4 f ix iy (s, t) 1) ∧
           cellMap4 f ix iy (s, t) 2 = 2
    | 2 => ¬ isGridInt (cellMap4 f ix iy (s, t) 0) ∧ cellMap4 f ix iy (s, t) 1 = 0 ∧
           ¬ isGridInt (cellMap4 f ix iy (s, t) 2)
    | 3 => ¬ isGridInt (cellMap4 f ix iy (s, t) 0) ∧ cellMap4 f ix iy (s, t) 1 = 2 ∧
           ¬ isGridInt (cellMap4 f ix iy (s, t) 2)
    | 4 => cellMap4 f ix iy (s, t) 0 = 2 ∧ ¬ isGridInt (cellMap4 f ix iy (s, t) 1) ∧
           ¬ isGridInt (cellMap4 f ix iy (s, t) 2)
    | 5 => cellMap4 f ix iy (s, t) 0 = 0 ∧ ¬ isGridInt (cellMap4 f ix iy (s, t) 1) ∧
           ¬ isGridInt (cellMap4 f ix iy (s, t) 2) := by
  have hx := fin2_add_Ioo_not_gridInt ix hs0 hs1
  have hy := fin2_add_Ioo_not_gridInt iy ht0 ht1
  have hxs := fin2_sub_Ioo_not_gridInt ix hs0 hs1
  fin_cases f <;>
    simp only [cellMap4, faceO, faceEx, faceEy, v3,
      zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add, mul_neg] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact hx
    | exact hy
    | (norm_num; done)
    | (convert hxs using 2; ring)

private lemma fin2_add_Ioo_inj {a b : Fin 2} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : (a.val : ℝ) + s = (b.val : ℝ) + t) : a = b ∧ s = t := by
  fin_cases a <;> fin_cases b <;> simp at heq ⊢
  · exact heq
  · exfalso; linarith
  · exfalso; linarith
  · exact heq

private lemma cellMap4_open_inj {f₁ f₂ : Fin 6} {ix₁ iy₁ ix₂ iy₂ : Fin 2}
    {s₁ t₁ s₂ t₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1)
    (hs₂0 : 0 < s₂) (hs₂1 : s₂ < 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < 1)
    (heq : cellMap4 f₁ ix₁ iy₁ (s₁, t₁) = cellMap4 f₂ ix₂ iy₂ (s₂, t₂)) :
    f₁ = f₂ ∧ ix₁ = ix₂ ∧ iy₁ = iy₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have hix₁0 : (0 : ℝ) ≤ ix₁.val := Nat.cast_nonneg _
  have hix₁1 : (ix₁.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ix₁.isLt
  have hiy₁0 : (0 : ℝ) ≤ iy₁.val := Nat.cast_nonneg _
  have hiy₁1 : (iy₁.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ iy₁.isLt
  have hix₂0 : (0 : ℝ) ≤ ix₂.val := Nat.cast_nonneg _
  have hix₂1 : (ix₂.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ix₂.isLt
  have hiy₂0 : (0 : ℝ) ≤ iy₂.val := Nat.cast_nonneg _
  have hiy₂1 : (iy₂.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ iy₂.isLt
  have hf : f₁ = f₂ := by
    fin_cases f₁ <;> fin_cases f₂ <;>
      simp only [cellMap4, faceO, faceEx, faceEy, v3] at h0 h1 h2
    all_goals first | rfl | (exfalso; linarith)
  subst hf
  have hxy : (ix₁.val : ℝ) + s₁ = (ix₂.val : ℝ) + s₂ ∧
             (iy₁.val : ℝ) + t₁ = (iy₂.val : ℝ) + t₂ := by
    fin_cases f₁ <;>
      simp only [cellMap4, faceO, faceEx, faceEy, v3] at h0 h1 h2 <;>
      exact ⟨by linarith, by linarith⟩
  rcases fin2_add_Ioo_inj hs₁0 hs₁1 hs₂0 hs₂1 hxy.1 with ⟨hix, hs⟩
  rcases fin2_add_Ioo_inj ht₁0 ht₁1 ht₂0 ht₂1 hxy.2 with ⟨hiy, ht⟩
  exact ⟨rfl, hix, hiy, hs, ht⟩

private def intToFin3 : ℤ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

private def segSpec4 (k : Fin 4) (e : Fin 5) : Fin 3 × Fin 2 × Fin 3 × Fin 3 × Bool :=
  let (j, p0, p1) : Fin 6 × (ℤ × ℤ) × (ℤ × ℤ) := match e with
    | 0 => (0, (0, 1), (1, 1))
    | 1 => (0, (0, 0), (0, 1))
    | 2 => (0, (1, 0), (1, 1))
    | 3 => (0, (0, 0), (1, 0))
    | 4 => (4, (0, 0), (1, 0))
  let (f, ix, iy, r) := cross4 k j
  let rotZ (rr : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ := match rr with
    | 0 => p
    | 1 => (1 - p.2, p.1)
    | 2 => (1 - p.1, 1 - p.2)
    | 3 => (p.2, 1 - p.1)
  let q0 := rotZ r p0
  let q1 := rotZ r p1
  let pt (q : ℤ × ℤ) : ℤ × ℤ × ℤ :=
    let u : ℤ := ix.val + q.1
    let v : ℤ := iy.val + q.2
    match f with
    | 0 => (v, u, 0)
    | 1 => (u, v, 2)
    | 2 => (u, 0, v)
    | 3 => (2 - u, 2, v)
    | 4 => (2, u, v)
    | 5 => (0, 2 - u, v)
  let a := pt q0
  let b := pt q1
  if a.1 ≠ b.1 then
    let lo : Fin 2 := if min a.1 b.1 == 0 then 0 else 1
    (0, lo, intToFin3 a.2.1, intToFin3 a.2.2, decide (a.1 < b.1))
  else if a.2.1 ≠ b.2.1 then
    let lo : Fin 2 := if min a.2.1 b.2.1 == 0 then 0 else 1
    (1, lo, intToFin3 a.1, intToFin3 a.2.2, decide (a.2.1 < b.2.1))
  else
    let lo : Fin 2 := if min a.2.2 b.2.2 == 0 then 0 else 1
    (2, lo, intToFin3 a.1, intToFin3 a.2.1, decide (a.2.2 < b.2.2))

private def segId4 (k : Fin 4) (e : Fin 5) : Fin 3 × Fin 2 × Fin 3 × Fin 3 :=
  let (ax, lo, c1, c2, _) := segSpec4 k e
  (ax, lo, c1, c2)

private lemma segId4_inj : ∀ k₁ k₂ : Fin 4, ∀ e₁ e₂ : Fin 5,
    segId4 k₁ e₁ = segId4 k₂ e₂ → k₁ = k₂ ∧ e₁ = e₂ := by
  decide

private def evalSeg (spec : Fin 3 × Fin 2 × Fin 3 × Fin 3 × Bool) (z : ℝ) : Fin 3 → ℝ :=
  let (ax, lo, c1, c2, inc) := spec
  let t : ℝ := if inc then (lo.val : ℝ) + z else (lo.val : ℝ) + 1 - z
  match ax with
  | 0 => v3 t (c1.val : ℝ) (c2.val : ℝ)
  | 1 => v3 (c1.val : ℝ) t (c2.val : ℝ)
  | 2 => v3 (c1.val : ℝ) (c2.val : ℝ) t

private lemma phi4_internalEdge_eq (k : Fin 4) (e : Fin 5) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    phi4 k (internalEdgePt e z) = evalSeg (segSpec4 k e) z := by
  have hmem : ∀ e' : Fin 5, internalEdgePt e' z ∈
      UnitSquare (crossCell (if e' = 4 then 4 else 0)) := by
    intro e'
    fin_cases e' <;> simp [internalEdgePt, UnitSquare, crossCell] <;> exact ⟨hz0.le, hz1.le⟩
  have hq := hmem e
  rw [phi4, mkCrossMap_eq_on_cell (edgesGlue_cellM4 k) (if e = 4 then 4 else 0) hq]
  fin_cases k <;> fin_cases e <;>
    (funext i; fin_cases i <;>
      simp [internalEdgePt, crossCell, cellM4, cross4, cellMap4, applyRot,
        faceO, faceEx, faceEy, v3, evalSeg, segSpec4, intToFin3] <;>
      first | rfl | ring)

private lemma evalSeg_not_open_cell (spec : Fin 3 × Fin 2 × Fin 3 × Fin 3 × Bool)
    (f : Fin 6) (ix iy : Fin 2) {z s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    evalSeg spec z ≠ cellMap4 f ix iy (s, t) := by
  intro heq
  rcases spec with ⟨ax, lo, c1, c2, inc⟩
  have hc1 : isGridInt (c1.val : ℝ) := by fin_cases c1 <;> simp [isGridInt]
  have hc2 : isGridInt (c2.val : ℝ) := by fin_cases c2 <;> simp [isGridInt]
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have g := open_cell_gridInt f ix iy hs0 hs1 ht0 ht1
  fin_cases ax <;> fin_cases f <;>
    simp only [evalSeg, v3] at h0 h1 h2
  all_goals first
    | (exact g.1 (h0 ▸ hc1))
    | (exact g.1 (h0 ▸ hc2))
    | (exact g.2.1 (h1 ▸ hc1))
    | (exact g.2.1 (h1 ▸ hc2))
    | (exact g.2.2 (h2 ▸ hc1))
    | (exact g.2.2 (h2 ▸ hc2))

private lemma evalSeg_eq_imp {ax₁ ax₂ : Fin 3} {lo₁ lo₂ : Fin 2} {c1₁ c2₁ c1₂ c2₂ : Fin 3}
    {inc₁ inc₂ : Bool} {z₁ z₂ : ℝ}
    (hz₁0 : 0 < z₁) (hz₁1 : z₁ < 1) (hz₂0 : 0 < z₂) (hz₂1 : z₂ < 1)
    (heq : evalSeg (ax₁, lo₁, c1₁, c2₁, inc₁) z₁ = evalSeg (ax₂, lo₂, c1₂, c2₂, inc₂) z₂) :
    (ax₁, lo₁, c1₁, c2₁) = (ax₂, lo₂, c1₂, c2₂) ∧
    (inc₁ = inc₂ → z₁ = z₂) := by
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have ht_not_int : ∀ (lo : Fin 2) (inc : Bool) (z : ℝ), 0 < z → z < 1 →
      ¬ isGridInt (if inc then (lo.val : ℝ) + z else (lo.val : ℝ) + 1 - z) := by
    intro lo inc z h0' h1'
    fin_cases lo <;> cases inc <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, Bool.false_eq_true, ↓reduceIte] <;>
      rintro (h | h | h) <;> linarith
  have hc_int : ∀ c : Fin 3, isGridInt (c.val : ℝ) := by
    intro c; fin_cases c <;> simp [isGridInt]
  have hax : ax₁ = ax₂ := by
    fin_cases ax₁ <;> fin_cases ax₂ <;> simp only [evalSeg, v3] at h0 h1 h2
    all_goals first
      | rfl
      | (exfalso; exact ht_not_int lo₁ inc₁ z₁ hz₁0 hz₁1 (h0 ▸ hc_int _))
      | (exfalso; exact ht_not_int lo₁ inc₁ z₁ hz₁0 hz₁1 (h1 ▸ hc_int _))
      | (exfalso; exact ht_not_int lo₁ inc₁ z₁ hz₁0 hz₁1 (h2 ▸ hc_int _))
  subst hax
  have hcast3 : ∀ a b : Fin 3, (a.val : ℝ) = (b.val : ℝ) → a = b := by
    intro a b h; exact Fin.ext (Nat.cast_injective h)
  have hteq : (if inc₁ then (lo₁.val : ℝ) + z₁ else (lo₁.val : ℝ) + 1 - z₁) =
      (if inc₂ then (lo₂.val : ℝ) + z₂ else (lo₂.val : ℝ) + 1 - z₂) ∧
      c1₁ = c1₂ ∧ c2₁ = c2₂ := by
    fin_cases ax₁ <;> simp only [evalSeg, v3] at h0 h1 h2
    · exact ⟨h0, hcast3 _ _ h1, hcast3 _ _ h2⟩
    · exact ⟨h1, hcast3 _ _ h0, hcast3 _ _ h2⟩
    · exact ⟨h2, hcast3 _ _ h0, hcast3 _ _ h1⟩
  rcases hteq with ⟨ht, hc1, hc2⟩
  subst hc1; subst hc2
  have hlo : lo₁ = lo₂ := by
    fin_cases lo₁ <;> fin_cases lo₂ <;> cases inc₁ <;> cases inc₂ <;>
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Bool.false_eq_true, ↓reduceIte] at ht
    all_goals first | rfl | (exfalso; linarith)
  subst hlo
  refine ⟨rfl, ?_⟩
  intro hinc; subst hinc
  cases inc₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> linarith

private lemma open_applyRot_bounds (r : Fin 4) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (applyRot r (s, t)).1 ∧ (applyRot r (s, t)).1 < 1 ∧
    0 < (applyRot r (s, t)).2 ∧ (applyRot r (s, t)).2 < 1 := by
  fin_cases r <;> simp only [applyRot] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hasLatinCrossPartition_4 : HasLatinCrossPartition 4 2 := by
  refine ⟨phi4, isFlatFolding_phi4, cover_phi4, ?_⟩
  intro k₁ k₂ q₁ hq₁ q₂ hq₂ heq
  rcases interior_latinCross_decomp hq₁ with ⟨j₁, hj₁⟩ | ⟨e₁, z₁, hz₁0, hz₁1, rfl⟩
  · have hq₁c : q₁ ∈ UnitSquare (crossCell j₁) :=
      ⟨hj₁.1.le, hj₁.2.1.le, hj₁.2.2.1.le, hj₁.2.2.2.le⟩
    rw [phi4, mkCrossMap_eq_on_cell (edgesGlue_cellM4 k₁) j₁ hq₁c] at heq
    set w₁ := applyRot (cross4 k₁ j₁).2.2.2 (q₁.1 - (crossCell j₁).1, q₁.2 - (crossCell j₁).2)
    have hw₁ := open_applyRot_bounds (cross4 k₁ j₁).2.2.2
      (s := q₁.1 - (crossCell j₁).1) (t := q₁.2 - (crossCell j₁).2)
      (by linarith [hj₁.1]) (by linarith [hj₁.2.1])
      (by linarith [hj₁.2.2.1]) (by linarith [hj₁.2.2.2])
    rcases interior_latinCross_decomp hq₂ with ⟨j₂, hj₂⟩ | ⟨e₂, z₂, hz₂0, hz₂1, rfl⟩
    · have hq₂c : q₂ ∈ UnitSquare (crossCell j₂) :=
        ⟨hj₂.1.le, hj₂.2.1.le, hj₂.2.2.1.le, hj₂.2.2.2.le⟩
      rw [phi4, mkCrossMap_eq_on_cell (edgesGlue_cellM4 k₂) j₂ hq₂c] at heq
      set w₂ := applyRot (cross4 k₂ j₂).2.2.2 (q₂.1 - (crossCell j₂).1, q₂.2 - (crossCell j₂).2)
      have hw₂ := open_applyRot_bounds (cross4 k₂ j₂).2.2.2
        (s := q₂.1 - (crossCell j₂).1) (t := q₂.2 - (crossCell j₂).2)
        (by linarith [hj₂.1]) (by linarith [hj₂.2.1])
        (by linarith [hj₂.2.2.1]) (by linarith [hj₂.2.2.2])
      dsimp only [cellM4] at heq
      have hres := cellMap4_open_inj hw₁.1 hw₁.2.1 hw₁.2.2.1 hw₁.2.2.2
        hw₂.1 hw₂.2.1 hw₂.2.2.1 hw₂.2.2.2 heq
      rcases hres with ⟨hf, hix, hiy, hs, ht⟩
      have hinv1 := inv4_cross4 k₁ j₁
      have hinv2 := inv4_cross4 k₂ j₂
      rw [hf, hix, hiy] at hinv1
      rw [hinv2] at hinv1
      have hk : k₁ = k₂ := by simpa using (congrArg Prod.fst hinv1).symm
      have hj : j₁ = j₂ := by simpa using (congrArg (fun x => x.2.1) hinv1).symm
      subst hk; subst hj
      have hw : w₁ = w₂ := Prod.ext hs ht
      have hsub := congrArg (applyRot (-(cross4 k₁ j₁).2.2.2)) hw
      dsimp only [w₁, w₂] at hsub
      rw [applyRot_cancel_neg, applyRot_cancel_neg] at hsub
      refine ⟨rfl, Prod.ext ?_ ?_⟩
      · have := congrArg Prod.fst hsub; dsimp at this; linarith
      · have := congrArg Prod.snd hsub; dsimp at this; linarith
    · rw [phi4_internalEdge_eq k₂ e₂ hz₂0 hz₂1] at heq
      exact False.elim (evalSeg_not_open_cell (segSpec4 k₂ e₂) _ _ _
        hw₁.1 hw₁.2.1 hw₁.2.2.1 hw₁.2.2.2 heq.symm)
  · rw [phi4_internalEdge_eq k₁ e₁ hz₁0 hz₁1] at heq
    rcases interior_latinCross_decomp hq₂ with ⟨j₂, hj₂⟩ | ⟨e₂, z₂, hz₂0, hz₂1, rfl⟩
    · have hq₂c : q₂ ∈ UnitSquare (crossCell j₂) :=
        ⟨hj₂.1.le, hj₂.2.1.le, hj₂.2.2.1.le, hj₂.2.2.2.le⟩
      rw [phi4, mkCrossMap_eq_on_cell (edgesGlue_cellM4 k₂) j₂ hq₂c] at heq
      have hw₂ := open_applyRot_bounds (cross4 k₂ j₂).2.2.2
        (s := q₂.1 - (crossCell j₂).1) (t := q₂.2 - (crossCell j₂).2)
        (by linarith [hj₂.1]) (by linarith [hj₂.2.1])
        (by linarith [hj₂.2.2.1]) (by linarith [hj₂.2.2.2])
      exact False.elim (evalSeg_not_open_cell (segSpec4 k₁ e₁) _ _ _
        hw₂.1 hw₂.2.1 hw₂.2.2.1 hw₂.2.2.2 heq)
    · rw [phi4_internalEdge_eq k₂ e₂ hz₂0 hz₂1] at heq
      have hseg := evalSeg_eq_imp hz₁0 hz₁1 hz₂0 hz₂1 heq
      have hid : segId4 k₁ e₁ = segId4 k₂ e₂ := hseg.1
      rcases segId4_inj k₁ k₂ e₁ e₂ hid with ⟨rfl, rfl⟩
      have hz : z₁ = z₂ := hseg.2 rfl
      exact ⟨rfl, by rw [hz]⟩

/-! ### Section 4: The `n = 5` Latin-cross partition of `CubeSurface (Real.sqrt 5)` -/

private def sq5 : Fin 5 → ℤ × ℤ
  | 0 => (-1, 1)
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 4 => (1, 1)

private noncomputable def cellMap5Unit (f : Fin 6) (m : Fin 5) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let x : ℝ := (sq5 m).1 + q.1
  let y : ℝ := (sq5 m).2 + q.2
  let u : ℝ := (2 * x + y) / 5
  let v : ℝ := (-x + 2 * y) / 5
  match m with
  | 0 => fun i => faceO f i + max u 0 * faceEx f i + v * faceEy f i + min u 0 * faceN f i
  | 1 => fun i => faceO f i + u * faceEx f i + max v 0 * faceEy f i + min v 0 * faceN f i
  | 2 => fun i => faceO f i + u * faceEx f i + v * faceEy f i
  | 3 => fun i => faceO f i + u * faceEx f i + min v 1 * faceEy f i + min (1 - v) 0 * faceN f i
  | 4 => fun i => faceO f i + min u 1 * faceEx f i + v * faceEy f i + min (1 - u) 0 * faceN f i

private lemma continuous_cellMap5Unit (f : Fin 6) (m : Fin 5) :
    Continuous (cellMap5Unit f m) := by
  apply continuous_pi
  intro i
  fin_cases m <;> dsimp [cellMap5Unit] <;> fun_prop

private lemma cellMap5Unit_mem_cubeSurface (f : Fin 6) (m : Fin 5) {q : ℝ × ℝ}
    (h1 : 0 ≤ q.1) (h2 : q.1 ≤ 1) (h3 : 0 ≤ q.2) (h4 : q.2 ≤ 1) :
    cellMap5Unit f m q ∈ CubeSurface 1 := by
  fin_cases m
  · -- m = 0: (-1, 1), u ∈ [-1/5, 2/5], v ∈ [2/5, 1]
    simp only [cellMap5Unit, sq5, Int.cast_neg, Int.cast_one]
    refine frame_mem_cubeSurface f _ _ _ (le_max_right _ _)
      (max_le (by linarith) (by norm_num)) (by linarith) (by linarith)
      (le_min (by linarith) (by norm_num)) (min_le_right _ _) ?_
    by_cases hu : (2 * (-1 + q.1) + (1 + q.2)) / 5 ≤ 0
    · left; exact max_eq_right hu
    · right; right; right; right; left; exact min_eq_right (le_of_not_ge hu)
  · -- m = 1: (0, 0), u ∈ [0, 3/5], v ∈ [-1/5, 2/5]
    simp only [cellMap5Unit, sq5, Int.cast_zero]
    refine frame_mem_cubeSurface f _ _ _ (by linarith) (by linarith)
      (le_max_right _ _) (max_le (by linarith) (by norm_num))
      (le_min (by linarith) (by norm_num)) (min_le_right _ _) ?_
    by_cases hv : (-(0 + q.1) + 2 * (0 + q.2)) / 5 ≤ 0
    · right; right; left; exact max_eq_right hv
    · right; right; right; right; left; exact min_eq_right (le_of_not_ge hv)
  · -- m = 2: (0, 1), u ∈ [1/5, 4/5], v ∈ [1/5, 4/5]
    have h := frame_mem_cubeSurface f
      ((2 * (0 + q.1) + (1 + q.2)) / 5) ((-(0 + q.1) + 2 * (1 + q.2)) / 5) 0
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    convert h using 1
    funext i; simp [cellMap5Unit, sq5]
  · -- m = 3: (0, 2), u ∈ [2/5, 1], v ∈ [3/5, 6/5]
    simp only [cellMap5Unit, sq5, Int.cast_zero, Int.cast_ofNat]
    refine frame_mem_cubeSurface f _ _ _ (by linarith) (by linarith)
      (le_min (by linarith) (by norm_num)) (min_le_right _ _)
      (le_min (by linarith) (by norm_num)) (min_le_right _ _) ?_
    by_cases hv : 1 ≤ (-(0 + q.1) + 2 * (2 + q.2)) / 5
    · right; right; right; left; exact min_eq_right hv
    · right; right; right; right; left; exact min_eq_right (by linarith)
  · -- m = 4: (1, 1), u ∈ [3/5, 6/5], v ∈ [0, 3/5]
    simp only [cellMap5Unit, sq5, Int.cast_one]
    refine frame_mem_cubeSurface f _ _ _
      (le_min (by linarith) (by norm_num)) (min_le_right _ _)
      (by linarith) (by linarith)
      (le_min (by linarith) (by norm_num)) (min_le_right _ _) ?_
    by_cases hu : 1 ≤ (2 * (1 + q.1) + (1 + q.2)) / 5
    · right; left; exact min_eq_right hu
    · right; right; right; right; left; exact min_eq_right (by linarith)

private def localFaceTag : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 2
  | 2, 0 => 4 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 3 | 2, 5 => 2
  | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 3
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 4 | 5, 1 => 5 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0

private lemma localFaceTag_spec (f₀ f : Fin 6) (a b c : ℝ)
    (hp : (fun i => faceO f₀ i + a * faceEx f₀ i + b * faceEy f₀ i + c * faceN f₀ i) ∈ CubeFace 1 f) :
    match localFaceTag f₀ f with
    | 0 => c = 0
    | 1 => c = -1
    | 2 => a = 0
    | 3 => a = 1
    | 4 => b = 0
    | 5 => b = 1 := by
  rcases hp with ⟨_, hf⟩
  fin_cases f₀ <;> fin_cases f <;>
    simp only [localFaceTag, faceO, faceEx, faceEy, faceN, v3] at hf ⊢ <;> linarith

private lemma cellMap5Unit_dist_sq_on_face (f₀ f : Fin 6) (m : Fin 5) {q₁ q₂ : ℝ × ℝ}
    (hq₁ : 0 ≤ q₁.1 ∧ q₁.1 ≤ 1 ∧ 0 ≤ q₁.2 ∧ q₁.2 ≤ 1)
    (hq₂ : 0 ≤ q₂.1 ∧ q₂.1 ≤ 1 ∧ 0 ≤ q₂.2 ∧ q₂.2 ≤ 1)
    (hf₁ : cellMap5Unit f₀ m q₁ ∈ CubeFace 1 f)
    (hf₂ : cellMap5Unit f₀ m q₂ ∈ CubeFace 1 f) :
    ∑ i : Fin 3, (cellMap5Unit f₀ m q₁ i - cellMap5Unit f₀ m q₂ i) ^ 2 =
      ((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) / 5 := by
  have h1 := localFaceTag_spec f₀ f
  fin_cases m
  · -- m = 0
    simp only [cellMap5Unit, sq5, Int.cast_neg, Int.cast_one] at hf₁ hf₂ ⊢
    set u₁ := (2 * (-1 + q₁.1) + (1 + q₁.2)) / 5
    set v₁ := (-(-1 + q₁.1) + 2 * (1 + q₁.2)) / 5
    set u₂ := (2 * (-1 + q₂.1) + (1 + q₂.2)) / 5
    set v₂ := (-(-1 + q₂.1) + 2 * (1 + q₂.2)) / 5
    have t1 := h1 (max u₁ 0) v₁ (min u₁ 0) hf₁
    have t2 := h1 (max u₂ 0) v₂ (min u₂ 0) hf₂
    rw [frame_dist_sq]
    generalize htag : localFaceTag f₀ f = tag at t1 t2
    fin_cases tag <;> dsimp only at t1 t2
    · have hu₁ : 0 ≤ u₁ := by simpa [min_eq_right_iff] using t1
      have hu₂ : 0 ≤ u₂ := by simpa [min_eq_right_iff] using t2
      rw [max_eq_left hu₁, max_eq_left hu₂, min_eq_right hu₁, min_eq_right hu₂]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : -1 / 5 ≤ u₁ := by dsimp [u₁]; linarith
      have : min u₁ 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · have hu₁ : u₁ ≤ 0 := by simpa [max_eq_right_iff] using t1
      have hu₂ : u₂ ≤ 0 := by simpa [max_eq_right_iff] using t2
      rw [max_eq_right hu₁, max_eq_right hu₂, min_eq_left hu₁, min_eq_left hu₂]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : u₁ ≤ 2 / 5 := by dsimp [u₁]; linarith
      have : max u₁ 0 ≤ 2 / 5 := max_le this (by norm_num); linarith
    · exfalso; dsimp [v₁] at t1; linarith
    · have hq1e : q₁.1 = 0 ∧ q₁.2 = 1 := by dsimp [v₁] at t1; constructor <;> linarith
      have hq2e : q₂.1 = 0 ∧ q₂.2 = 1 := by dsimp [v₂] at t2; constructor <;> linarith
      have h12 : q₁ = q₂ := Prod.ext (by linarith) (by linarith)
      subst h12; simp [u₁, u₂, v₁, v₂]
  · -- m = 1
    simp only [cellMap5Unit, sq5, Int.cast_zero] at hf₁ hf₂ ⊢
    set u₁ := (2 * (0 + q₁.1) + (0 + q₁.2)) / 5
    set v₁ := (-(0 + q₁.1) + 2 * (0 + q₁.2)) / 5
    set u₂ := (2 * (0 + q₂.1) + (0 + q₂.2)) / 5
    set v₂ := (-(0 + q₂.1) + 2 * (0 + q₂.2)) / 5
    have t1 := h1 u₁ (max v₁ 0) (min v₁ 0) hf₁
    have t2 := h1 u₂ (max v₂ 0) (min v₂ 0) hf₂
    rw [frame_dist_sq]
    generalize htag : localFaceTag f₀ f = tag at t1 t2
    fin_cases tag <;> dsimp only at t1 t2
    · have hv₁ : 0 ≤ v₁ := by simpa [min_eq_right_iff] using t1
      have hv₂ : 0 ≤ v₂ := by simpa [min_eq_right_iff] using t2
      rw [max_eq_left hv₁, max_eq_left hv₂, min_eq_right hv₁, min_eq_right hv₂]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : -1 / 5 ≤ v₁ := by dsimp [v₁]; linarith
      have : min v₁ 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · have hq1e : q₁.1 = 0 ∧ q₁.2 = 0 := by dsimp [u₁] at t1; constructor <;> linarith
      have hq2e : q₂.1 = 0 ∧ q₂.2 = 0 := by dsimp [u₂] at t2; constructor <;> linarith
      have h12 : q₁ = q₂ := Prod.ext (by linarith) (by linarith)
      subst h12; simp [u₁, u₂, v₁, v₂]
    · exfalso; dsimp [u₁] at t1; linarith
    · have hv₁ : v₁ ≤ 0 := by simpa [max_eq_right_iff] using t1
      have hv₂ : v₂ ≤ 0 := by simpa [max_eq_right_iff] using t2
      rw [max_eq_right hv₁, max_eq_right hv₂, min_eq_left hv₁, min_eq_left hv₂]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : v₁ ≤ 2 / 5 := by dsimp [v₁]; linarith
      have : max v₁ 0 ≤ 2 / 5 := max_le this (by norm_num); linarith
  · -- m = 2: flat everywhere
    simp only [cellMap5Unit, sq5, Int.cast_zero, Int.cast_one]
    have h := frame_dist_sq f₀
      ((2 * (0 + q₁.1) + (1 + q₁.2)) / 5) ((-(0 + q₁.1) + 2 * (1 + q₁.2)) / 5) 0
      ((2 * (0 + q₂.1) + (1 + q₂.2)) / 5) ((-(0 + q₂.1) + 2 * (1 + q₂.2)) / 5) 0
    simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    rw [h]; ring
  · -- m = 3
    simp only [cellMap5Unit, sq5, Int.cast_zero, Int.cast_ofNat] at hf₁ hf₂ ⊢
    set u₁ := (2 * (0 + q₁.1) + (2 + q₁.2)) / 5
    set v₁ := (-(0 + q₁.1) + 2 * (2 + q₁.2)) / 5
    set u₂ := (2 * (0 + q₂.1) + (2 + q₂.2)) / 5
    set v₂ := (-(0 + q₂.1) + 2 * (2 + q₂.2)) / 5
    have t1 := h1 u₁ (min v₁ 1) (min (1 - v₁) 0) hf₁
    have t2 := h1 u₂ (min v₂ 1) (min (1 - v₂) 0) hf₂
    rw [frame_dist_sq]
    generalize htag : localFaceTag f₀ f = tag at t1 t2
    fin_cases tag <;> dsimp only at t1 t2
    · have hv₁ : v₁ ≤ 1 := by
        have h' : 0 ≤ 1 - v₁ := by simpa [min_eq_right_iff] using t1
        linarith
      have hv₂ : v₂ ≤ 1 := by
        have h' : 0 ≤ 1 - v₂ := by simpa [min_eq_right_iff] using t2
        linarith
      rw [min_eq_left hv₁, min_eq_left hv₂, min_eq_right (by linarith : (0 : ℝ) ≤ 1 - v₁),
        min_eq_right (by linarith : (0 : ℝ) ≤ 1 - v₂)]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : -1 / 5 ≤ 1 - v₁ := by dsimp [v₁]; linarith
      have : min (1 - v₁) 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · exfalso; dsimp [u₁] at t1; linarith
    · have hq1e : q₁.1 = 1 ∧ q₁.2 = 1 := by dsimp [u₁] at t1; constructor <;> linarith
      have hq2e : q₂.1 = 1 ∧ q₂.2 = 1 := by dsimp [u₂] at t2; constructor <;> linarith
      have h12 : q₁ = q₂ := Prod.ext (by linarith) (by linarith)
      subst h12; simp [u₁, u₂, v₁, v₂]
    · exfalso; have : 3 / 5 ≤ v₁ := by dsimp [v₁]; linarith
      have : min v₁ 1 ≥ 3 / 5 := le_min this (by norm_num); linarith
    · have hv₁ : 1 ≤ v₁ := by simpa [min_eq_right_iff] using t1
      have hv₂ : 1 ≤ v₂ := by simpa [min_eq_right_iff] using t2
      rw [min_eq_right hv₁, min_eq_right hv₂, min_eq_left (by linarith : 1 - v₁ ≤ 0),
        min_eq_left (by linarith : 1 - v₂ ≤ 0)]
      dsimp [u₁, v₁, u₂, v₂]; ring
  · -- m = 4
    simp only [cellMap5Unit, sq5, Int.cast_one] at hf₁ hf₂ ⊢
    set u₁ := (2 * (1 + q₁.1) + (1 + q₁.2)) / 5
    set v₁ := (-(1 + q₁.1) + 2 * (1 + q₁.2)) / 5
    set u₂ := (2 * (1 + q₂.1) + (1 + q₂.2)) / 5
    set v₂ := (-(1 + q₂.1) + 2 * (1 + q₂.2)) / 5
    have t1 := h1 (min u₁ 1) v₁ (min (1 - u₁) 0) hf₁
    have t2 := h1 (min u₂ 1) v₂ (min (1 - u₂) 0) hf₂
    rw [frame_dist_sq]
    generalize htag : localFaceTag f₀ f = tag at t1 t2
    fin_cases tag <;> dsimp only at t1 t2
    · have hu₁ : u₁ ≤ 1 := by
        have h' : 0 ≤ 1 - u₁ := by simpa [min_eq_right_iff] using t1
        linarith
      have hu₂ : u₂ ≤ 1 := by
        have h' : 0 ≤ 1 - u₂ := by simpa [min_eq_right_iff] using t2
        linarith
      rw [min_eq_left hu₁, min_eq_left hu₂, min_eq_right (by linarith : (0 : ℝ) ≤ 1 - u₁),
        min_eq_right (by linarith : (0 : ℝ) ≤ 1 - u₂)]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · exfalso; have : -1 / 5 ≤ 1 - u₁ := by dsimp [u₁]; linarith
      have : min (1 - u₁) 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · exfalso; have : 3 / 5 ≤ u₁ := by dsimp [u₁]; linarith
      have : min u₁ 1 ≥ 3 / 5 := le_min this (by norm_num); linarith
    · have hu₁ : 1 ≤ u₁ := by simpa [min_eq_right_iff] using t1
      have hu₂ : 1 ≤ u₂ := by simpa [min_eq_right_iff] using t2
      rw [min_eq_right hu₁, min_eq_right hu₂, min_eq_left (by linarith : 1 - u₁ ≤ 0),
        min_eq_left (by linarith : 1 - u₂ ≤ 0)]
      dsimp [u₁, v₁, u₂, v₂]; ring
    · have hq1e : q₁.1 = 1 ∧ q₁.2 = 0 := by dsimp [v₁] at t1; constructor <;> linarith
      have hq2e : q₂.1 = 1 ∧ q₂.2 = 0 := by dsimp [v₂] at t2; constructor <;> linarith
      have h12 : q₁ = q₂ := Prod.ext (by linarith) (by linarith)
      subst h12; simp [u₁, u₂, v₁, v₂]
    · exfalso; dsimp [v₁] at t1; linarith

private def cross5 : Fin 5 → Fin 6 → Fin 6 × Fin 5 × Fin 4
  | 0, 0 => (0, 0, 0)
  | 0, 1 => (4, 1, 0)
  | 0, 2 => (2, 4, 3)
  | 0, 3 => (0, 2, 0)
  | 0, 4 => (2, 1, 3)
  | 0, 5 => (5, 4, 3)
  | 1, 0 => (3, 4, 1)
  | 1, 1 => (3, 2, 1)
  | 1, 2 => (0, 4, 0)
  | 1, 3 => (5, 0, 1)
  | 1, 4 => (5, 1, 1)
  | 1, 5 => (0, 1, 3)
  | 2, 0 => (4, 4, 2)
  | 2, 1 => (0, 3, 2)
  | 2, 2 => (3, 1, 2)
  | 2, 3 => (4, 2, 2)
  | 2, 4 => (3, 0, 2)
  | 2, 5 => (1, 3, 0)
  | 3, 0 => (5, 3, 3)
  | 3, 1 => (2, 0, 3)
  | 3, 2 => (1, 1, 2)
  | 3, 3 => (5, 2, 3)
  | 3, 4 => (1, 0, 2)
  | 3, 5 => (3, 3, 0)
  | 4, 0 => (1, 4, 0)
  | 4, 1 => (4, 3, 3)
  | 4, 2 => (1, 2, 0)
  | 4, 3 => (4, 0, 3)
  | 4, 4 => (2, 3, 0)
  | 4, 5 => (2, 2, 0)

private def inv5 : Fin 6 → Fin 5 → Fin 5 × Fin 6 × Fin 4
  | 0, 0 => (0, 0, 0)
  | 0, 1 => (1, 5, 3)
  | 0, 2 => (0, 3, 0)
  | 0, 3 => (2, 1, 2)
  | 0, 4 => (1, 2, 0)
  | 1, 0 => (3, 4, 2)
  | 1, 1 => (3, 2, 2)
  | 1, 2 => (4, 2, 0)
  | 1, 3 => (2, 5, 0)
  | 1, 4 => (4, 0, 0)
  | 2, 0 => (3, 1, 3)
  | 2, 1 => (0, 4, 3)
  | 2, 2 => (4, 5, 0)
  | 2, 3 => (4, 4, 0)
  | 2, 4 => (0, 2, 3)
  | 3, 0 => (2, 4, 2)
  | 3, 1 => (2, 2, 2)
  | 3, 2 => (1, 1, 1)
  | 3, 3 => (3, 5, 0)
  | 3, 4 => (1, 0, 1)
  | 4, 0 => (4, 3, 3)
  | 4, 1 => (0, 1, 0)
  | 4, 2 => (2, 3, 2)
  | 4, 3 => (4, 1, 3)
  | 4, 4 => (2, 0, 2)
  | 5, 0 => (1, 3, 1)
  | 5, 1 => (1, 4, 1)
  | 5, 2 => (3, 3, 3)
  | 5, 3 => (3, 0, 3)
  | 5, 4 => (0, 5, 3)

private lemma cross5_inv5 (f : Fin 6) (m : Fin 5) :
    cross5 (inv5 f m).1 (inv5 f m).2.1 = (f, m, (inv5 f m).2.2) := by
  revert f m; decide

private lemma inv5_cross5 (k : Fin 5) (j : Fin 6) :
    inv5 (cross5 k j).1 (cross5 k j).2.1 = (k, j, (cross5 k j).2.2) := by
  revert k j; decide

private noncomputable def cellM5Unit (k : Fin 5) (j : Fin 6) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let (f, m, r) := cross5 k j
  cellMap5Unit f m (applyRot r q)

private noncomputable def phi5Unit (k : Fin 5) : ℝ × ℝ → Fin 3 → ℝ :=
  mkCrossMap (cellM5Unit k)

private noncomputable def phi5 (k : Fin 5) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => Real.sqrt 5 * phi5Unit k q i

private noncomputable def flat5 (f : Fin 6) (m : Fin 5) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let x : ℝ := (sq5 m).1 + q.1
  let y : ℝ := (sq5 m).2 + q.2
  let u : ℝ := (2 * x + y) / 5
  let v : ℝ := (-x + 2 * y) / 5
  fun i => faceO f i + u * faceEx f i + v * faceEy f i

private noncomputable def fold5 (f : Fin 6) (m : Fin 5) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let x : ℝ := (sq5 m).1 + q.1
  let y : ℝ := (sq5 m).2 + q.2
  let u : ℝ := (2 * x + y) / 5
  let v : ℝ := (-x + 2 * y) / 5
  match m with
  | 0 => fun i => faceO f i + v * faceEy f i + u * faceN f i
  | 1 => fun i => faceO f i + u * faceEx f i + v * faceN f i
  | 2 => fun i => faceO f i + u * faceEx f i + v * faceEy f i
  | 3 => fun i => faceO f i + u * faceEx f i + faceEy f i + (1 - v) * faceN f i
  | 4 => fun i => faceO f i + faceEx f i + v * faceEy f i + (1 - u) * faceN f i

private lemma cellMap5Unit_eq_flat (f : Fin 6) (m : Fin 5) (q : ℝ × ℝ)
    (h : match m with
      | 0 => 0 ≤ (2 * (-1 + q.1) + (1 + q.2)) / 5
      | 1 => 0 ≤ (-(0 + q.1) + 2 * (0 + q.2)) / 5
      | 2 => True
      | 3 => (-(0 + q.1) + 2 * (2 + q.2)) / 5 ≤ 1
      | 4 => (2 * (1 + q.1) + (1 + q.2)) / 5 ≤ 1) :
    cellMap5Unit f m q = flat5 f m q := by
  fin_cases m <;> dsimp only at h <;> funext i <;>
    simp only [cellMap5Unit, flat5, sq5, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  · rw [max_eq_left h, min_eq_right h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring
  · have h' : (0 : ℝ) ≤ 1 - (-(0 + q.1) + 2 * (2 + q.2)) / 5 := by linarith
    rw [min_eq_left h, min_eq_right h']; ring
  · have h' : (0 : ℝ) ≤ 1 - (2 * (1 + q.1) + (1 + q.2)) / 5 := by linarith
    rw [min_eq_left h, min_eq_right h']; ring

private lemma cellMap5Unit_eq_fold (f : Fin 6) (m : Fin 5) (q : ℝ × ℝ)
    (h : match m with
      | 0 => (2 * (-1 + q.1) + (1 + q.2)) / 5 ≤ 0
      | 1 => (-(0 + q.1) + 2 * (0 + q.2)) / 5 ≤ 0
      | 2 => True
      | 3 => 1 ≤ (-(0 + q.1) + 2 * (2 + q.2)) / 5
      | 4 => 1 ≤ (2 * (1 + q.1) + (1 + q.2)) / 5) :
    cellMap5Unit f m q = fold5 f m q := by
  fin_cases m <;> dsimp only at h <;> funext i <;>
    simp only [cellMap5Unit, fold5, sq5, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_right h, min_eq_left h]; ring
  · have h' : 1 - (-(0 + q.1) + 2 * (2 + q.2)) / 5 ≤ 0 := by linarith
    rw [min_eq_right h, min_eq_left h']; ring
  · have h' : 1 - (2 * (1 + q.1) + (1 + q.2)) / 5 ≤ 0 := by linarith
    rw [min_eq_right h, min_eq_left h']; ring

private def v3Z (a b c : ℤ) : Fin 3 → ℤ
  | 0 => a | 1 => b | 2 => c

private def faceOZ : Fin 6 → Fin 3 → ℤ
  | 0 => v3Z 0 0 0 | 1 => v3Z 0 0 1 | 2 => v3Z 0 0 0
  | 3 => v3Z 1 1 0 | 4 => v3Z 1 0 0 | 5 => v3Z 0 1 0

private def faceExZ : Fin 6 → Fin 3 → ℤ
  | 0 => v3Z 0 1 0 | 1 => v3Z 1 0 0 | 2 => v3Z 1 0 0
  | 3 => v3Z (-1) 0 0 | 4 => v3Z 0 1 0 | 5 => v3Z 0 (-1) 0

private def faceEyZ : Fin 6 → Fin 3 → ℤ
  | 0 => v3Z 1 0 0 | 1 => v3Z 0 1 0 | 2 => v3Z 0 0 1
  | 3 => v3Z 0 0 1 | 4 => v3Z 0 0 1 | 5 => v3Z 0 0 1

private def faceNZ : Fin 6 → Fin 3 → ℤ
  | 0 => v3Z 0 0 (-1) | 1 => v3Z 0 0 1 | 2 => v3Z 0 (-1) 0
  | 3 => v3Z 0 1 0 | 4 => v3Z 1 0 0 | 5 => v3Z (-1) 0 0

private lemma faceOZ_cast (f : Fin 6) (i : Fin 3) : (faceOZ f i : ℝ) = faceO f i := by
  fin_cases f <;> fin_cases i <;> simp [faceOZ, faceO, v3Z, v3]

private lemma faceExZ_cast (f : Fin 6) (i : Fin 3) : (faceExZ f i : ℝ) = faceEx f i := by
  fin_cases f <;> fin_cases i <;> simp [faceExZ, faceEx, v3Z, v3]

private lemma faceEyZ_cast (f : Fin 6) (i : Fin 3) : (faceEyZ f i : ℝ) = faceEy f i := by
  fin_cases f <;> fin_cases i <;> simp [faceEyZ, faceEy, v3Z, v3]

private lemma faceNZ_cast (f : Fin 6) (i : Fin 3) : (faceNZ f i : ℝ) = faceN f i := by
  fin_cases f <;> fin_cases i <;> simp [faceNZ, faceN, v3Z, v3]

private def rotAffZ (r : Fin 4) (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (x0, x1, x2, y0, y1, y2) := a
  match r with
  | 0 => (x0, x1, x2, y0, y1, y2)
  | 1 => (1 - y0, -y1, -y2, x0, x1, x2)
  | 2 => (1 - x0, -x1, -x2, 1 - y0, -y1, -y2)
  | 3 => (y0, y1, y2, 1 - x0, -x1, -x2)

private lemma rotAffZ_spec (r : Fin 4) (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u v : ℝ) :
    applyRot r ((a.1 : ℝ) + a.2.1 * u + a.2.2.1 * v,
                (a.2.2.2.1 : ℝ) + a.2.2.2.2.1 * u + a.2.2.2.2.2 * v) =
      (((rotAffZ r a).1 : ℝ) + (rotAffZ r a).2.1 * u + (rotAffZ r a).2.2.1 * v,
       ((rotAffZ r a).2.2.2.1 : ℝ) + (rotAffZ r a).2.2.2.2.1 * u + (rotAffZ r a).2.2.2.2.2 * v) := by
  rcases a with ⟨x0, x1, x2, y0, y1, y2⟩
  fin_cases r <;> ext <;> simp [rotAffZ, applyRot] <;> ring

private def foldSignAffZ (m : Fin 5) (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (x0, x1, x2, y0, y1, y2) := a
  let X0 := (sq5 m).1 + x0
  let Y0 := (sq5 m).2 + y0
  match m with
  | 0 => (2 * X0 + Y0, 2 * x1 + y1, 2 * x2 + y2)
  | 1 => (-X0 + 2 * Y0, -x1 + 2 * y1, -x2 + 2 * y2)
  | 2 => (1, 0, 0)
  | 3 => (5 - (-X0 + 2 * Y0), -(-x1 + 2 * y1), -(-x2 + 2 * y2))
  | 4 => (5 - (2 * X0 + Y0), -(2 * x1 + y1), -(2 * x2 + y2))

private def eval5AffZ (f : Fin 6) (m : Fin 5) (folded : Bool)
    (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (i : Fin 3) : ℤ × ℤ × ℤ :=
  let (x0, x1, x2, y0, y1, y2) := a
  let ox := faceOZ f i
  let exi := faceExZ f i
  let eyi := faceEyZ f i
  let ni := faceNZ f i
  let X0 := (sq5 m).1 + x0
  let Y0 := (sq5 m).2 + y0
  let U0 := 2 * X0 + Y0
  let U1 := 2 * x1 + y1
  let U2 := 2 * x2 + y2
  let V0 := -X0 + 2 * Y0
  let V1 := -x1 + 2 * y1
  let V2 := -x2 + 2 * y2
  if !folded then
    (5 * ox + U0 * exi + V0 * eyi, U1 * exi + V1 * eyi, U2 * exi + V2 * eyi)
  else match m with
  | 0 => (5 * ox + V0 * eyi + U0 * ni, V1 * eyi + U1 * ni, V2 * eyi + U2 * ni)
  | 1 => (5 * ox + U0 * exi + V0 * ni, U1 * exi + V1 * ni, U2 * exi + V2 * ni)
  | 2 => (5 * ox + U0 * exi + V0 * eyi, U1 * exi + V1 * eyi, U2 * exi + V2 * eyi)
  | 3 => (5 * ox + U0 * exi + 5 * eyi + (5 - V0) * ni, U1 * exi - V1 * ni, U2 * exi - V2 * ni)
  | 4 => (5 * ox + 5 * exi + V0 * eyi + (5 - U0) * ni, V1 * eyi - U1 * ni, V2 * eyi - U2 * ni)

private lemma eval5AffZ_spec (f : Fin 6) (m : Fin 5) (folded : Bool)
    (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u v : ℝ) (i : Fin 3) :
    let q : ℝ × ℝ := ((a.1 : ℝ) + a.2.1 * u + a.2.2.1 * v,
                      (a.2.2.2.1 : ℝ) + a.2.2.2.2.1 * u + a.2.2.2.2.2 * v)
    5 * (if folded then fold5 f m q i else flat5 f m q i) =
      ((eval5AffZ f m folded a i).1 : ℝ) +
      ((eval5AffZ f m folded a i).2.1 : ℝ) * u +
      ((eval5AffZ f m folded a i).2.2 : ℝ) * v := by
  rcases a with ⟨x0, x1, x2, y0, y1, y2⟩
  cases folded <;> fin_cases m <;>
    simp only [eval5AffZ, flat5, fold5, sq5, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, ← faceOZ_cast, ← faceExZ_cast, ← faceEyZ_cast, ← faceNZ_cast] <;>
    push_cast <;> ring

private lemma cellMap5Unit_eq_of_foldSign (f : Fin 6) (m : Fin 5) (folded : Bool)
    (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (u v : ℝ)
    (hsign : if folded then
        ((foldSignAffZ m a).1 : ℝ) + (foldSignAffZ m a).2.1 * u + (foldSignAffZ m a).2.2 * v ≤ 0
      else
        0 ≤ ((foldSignAffZ m a).1 : ℝ) + (foldSignAffZ m a).2.1 * u + (foldSignAffZ m a).2.2 * v) :
    let q : ℝ × ℝ := ((a.1 : ℝ) + a.2.1 * u + a.2.2.1 * v,
                      (a.2.2.2.1 : ℝ) + a.2.2.2.2.1 * u + a.2.2.2.2.2 * v)
    cellMap5Unit f m q = if folded then fold5 f m q else flat5 f m q := by
  rcases a with ⟨x0, x1, x2, y0, y1, y2⟩
  cases folded
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢
    apply cellMap5Unit_eq_flat
    fin_cases m <;> dsimp only [foldSignAffZ, sq5] at hsign ⊢ <;>
      first | trivial | (push_cast at hsign; linarith)
  · simp only [↓reduceIte] at hsign ⊢
    apply cellMap5Unit_eq_fold
    fin_cases m <;> dsimp only [foldSignAffZ, sq5] at hsign ⊢ <;>
      first | trivial | (push_cast at hsign; linarith)

private def edge5Spec : Fin 5 → (Fin 6 × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) × (Fin 6 × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))
  | 0 => ((0, (0, 1, 0, 1, 0, 0)), (1, (0, 1, 0, 0, 0, 0)))
  | 1 => ((0, (0, 0, 0, 0, 1, 0)), (2, (1, 0, 0, 0, 1, 0)))
  | 2 => ((0, (1, 0, 0, 0, 1, 0)), (3, (0, 0, 0, 0, 1, 0)))
  | 3 => ((0, (0, 1, 0, 0, 0, 0)), (4, (0, 1, 0, 1, 0, 0)))
  | 4 => ((4, (0, 1, 0, 0, 0, 0)), (5, (0, 1, 0, 1, 0, 0)))

private def halfFoldBool (m : Fin 5) (a : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (hiHalf : Bool) : Bool :=
  let (s0, s1, _) := foldSignAffZ m a
  let lo2 : ℤ := if hiHalf then 1 else 0
  let hi2 : ℤ := if hiHalf then 2 else 1
  decide (2 * s0 + lo2 * s1 ≤ 0 ∧ 2 * s0 + hi2 * s1 ≤ 0)

private lemma edgesGlue5_check :
    ∀ (k : Fin 5) (e : Fin 5) (hiHalf : Bool),
      let ((j1, a1), (j2, a2)) := edge5Spec e
      let (f1, m1, r1) := cross5 k j1
      let (f2, m2, r2) := cross5 k j2
      let b1 := rotAffZ r1 a1
      let b2 := rotAffZ r2 a2
      let fl1 := halfFoldBool m1 b1 hiHalf
      let fl2 := halfFoldBool m2 b2 hiHalf
      let (s10, s11, s12) := foldSignAffZ m1 b1
      let (s20, s21, s22) := foldSignAffZ m2 b2
      let lo2 : ℤ := if hiHalf then 1 else 0
      let hi2 : ℤ := if hiHalf then 2 else 1
      s12 = 0 ∧ s22 = 0 ∧
      (if fl1 then 2 * s10 + lo2 * s11 ≤ 0 ∧ 2 * s10 + hi2 * s11 ≤ 0
       else 0 ≤ 2 * s10 + lo2 * s11 ∧ 0 ≤ 2 * s10 + hi2 * s11) ∧
      (if fl2 then 2 * s20 + lo2 * s21 ≤ 0 ∧ 2 * s20 + hi2 * s21 ≤ 0
       else 0 ≤ 2 * s20 + lo2 * s21 ∧ 0 ≤ 2 * s20 + hi2 * s21) ∧
      ∀ i : Fin 3, eval5AffZ f1 m1 fl1 b1 i = eval5AffZ f2 m2 fl2 b2 i := by
  decide

private lemma lin_interval_sign {s0 s1 : ℤ} {z : ℝ} (hiHalf : Bool)
    (hz : if hiHalf then (1 / 2 : ℝ) ≤ z ∧ z ≤ 1 else 0 ≤ z ∧ z ≤ 1 / 2) :
    let lo2 : ℤ := if hiHalf then 1 else 0
    let hi2 : ℤ := if hiHalf then 2 else 1
    ((2 * s0 + lo2 * s1 ≤ 0 ∧ 2 * s0 + hi2 * s1 ≤ 0) → (s0 : ℝ) + s1 * z ≤ 0) ∧
    ((0 ≤ 2 * s0 + lo2 * s1 ∧ 0 ≤ 2 * s0 + hi2 * s1) → 0 ≤ (s0 : ℝ) + s1 * z) := by
  cases hiHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢ <;>
    constructor <;> rintro ⟨h1, h2⟩
  · have h1r : ((2 * s0 + 0 * s1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2r : ((2 * s0 + 1 * s1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast at h1r h2r; nlinarith
  · have h1r : (0 : ℝ) ≤ ((2 * s0 + 0 * s1 : ℤ) : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) ≤ ((2 * s0 + 1 * s1 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1r h2r; nlinarith
  · have h1r : ((2 * s0 + 1 * s1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2r : ((2 * s0 + 2 * s1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast at h1r h2r; nlinarith
  · have h1r : (0 : ℝ) ≤ ((2 * s0 + 1 * s1 : ℤ) : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) ≤ ((2 * s0 + 2 * s1 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1r h2r; nlinarith

private lemma edgesGlue_cellM5Unit_edge (k : Fin 5) (e : Fin 5) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let ((j1, a1), (j2, a2)) := edge5Spec e
    let (x10, x11, _, y10, y11, _) := a1
    let (x20, x21, _, y20, y21, _) := a2
    cellM5Unit k j1 ((x10 : ℝ) + x11 * z, (y10 : ℝ) + y11 * z) =
      cellM5Unit k j2 ((x20 : ℝ) + x21 * z, (y20 : ℝ) + y21 * z) := by
  rcases hsp : edge5Spec e with ⟨⟨j1, x10, x11, x12, y10, y11, y12⟩, ⟨j2, x20, x21, x22, y20, y21, y22⟩⟩
  have h12 : x12 = 0 ∧ y12 = 0 ∧ x22 = 0 ∧ y22 = 0 := by
    fin_cases e <;> simp [edge5Spec] at hsp <;> rcases hsp with ⟨⟨_, _, _, rfl, _, _, rfl⟩, ⟨_, _, _, rfl, _, _, rfl⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rcases h12 with ⟨rfl, rfl, rfl, rfl⟩
  have hhalf : (0 ≤ z ∧ z ≤ 1 / 2) ∨ (1 / 2 ≤ z ∧ z ≤ 1) := by
    by_cases h : z ≤ 1 / 2
    · exact Or.inl ⟨hz0, h⟩
    · exact Or.inr ⟨le_of_not_ge h, hz1⟩
  have hrun : ∀ hiHalf : Bool,
      (if hiHalf then (1 / 2 : ℝ) ≤ z ∧ z ≤ 1 else 0 ≤ z ∧ z ≤ 1 / 2) →
      cellM5Unit k j1 ((x10 : ℝ) + x11 * z, (y10 : ℝ) + y11 * z) =
        cellM5Unit k j2 ((x20 : ℝ) + x21 * z, (y20 : ℝ) + y21 * z) := by
    intro hiHalf hz
    have hchk := edgesGlue5_check k e hiHalf
    rw [hsp] at hchk
    dsimp only at hchk
    rcases hc1 : cross5 k j1 with ⟨f1, m1, r1⟩
    rcases hc2 : cross5 k j2 with ⟨f2, m2, r2⟩
    rw [hc1, hc2] at hchk
    dsimp only at hchk
    rcases hchk with ⟨hs12, hs22, hcond1, hcond2, heval⟩
    dsimp only [cellM5Unit]
    rw [hc1, hc2]
    dsimp only
    have hr1 := rotAffZ_spec r1 (x10, x11, 0, y10, y11, 0) z 0
    have hr2 := rotAffZ_spec r2 (x20, x21, 0, y20, y21, 0) z 0
    set b1 := rotAffZ r1 (x10, x11, 0, y10, y11, 0)
    set b2 := rotAffZ r2 (x20, x21, 0, y20, y21, 0)
    have hq1 : ((x10 : ℝ) + x11 * z, (y10 : ℝ) + y11 * z) =
        (((x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).1 : ℝ) +
          (x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).2.1 * z +
          (x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).2.2.1 * 0,
         ((x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).2.2.2.1 : ℝ) +
          (x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).2.2.2.2.1 * z +
          (x10, x11, (0 : ℤ), y10, y11, (0 : ℤ)).2.2.2.2.2 * 0) := by
      ext <;> simp
    have hq2 : ((x20 : ℝ) + x21 * z, (y20 : ℝ) + y21 * z) =
        (((x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).1 : ℝ) +
          (x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).2.1 * z +
          (x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).2.2.1 * 0,
         ((x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).2.2.2.1 : ℝ) +
          (x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).2.2.2.2.1 * z +
          (x20, x21, (0 : ℤ), y20, y21, (0 : ℤ)).2.2.2.2.2 * 0) := by
      ext <;> simp
    rw [hq1, hq2, hr1, hr2]
    set fl1 := halfFoldBool m1 b1 hiHalf
    set fl2 := halfFoldBool m2 b2 hiHalf
    have hsign1 : if fl1 then
        ((foldSignAffZ m1 b1).1 : ℝ) + (foldSignAffZ m1 b1).2.1 * z + (foldSignAffZ m1 b1).2.2 * 0 ≤ 0
      else
        0 ≤ ((foldSignAffZ m1 b1).1 : ℝ) + (foldSignAffZ m1 b1).2.1 * z + (foldSignAffZ m1 b1).2.2 * 0 := by
      rcases hfs : foldSignAffZ m1 b1 with ⟨s0, s1, s2⟩
      rw [hfs] at hs12 hcond1
      dsimp only at hs12 hcond1 ⊢
      subst hs12
      simp only [Int.cast_zero, mul_zero, add_zero]
      have hl := lin_interval_sign (s0 := s0) (s1 := s1) hiHalf hz
      by_cases hfl : fl1 = true <;> simp only [hfl, ↓reduceIte, Bool.false_eq_true] at hcond1 ⊢
      · exact hl.1 hcond1
      · exact hl.2 hcond1
    have hsign2 : if fl2 then
        ((foldSignAffZ m2 b2).1 : ℝ) + (foldSignAffZ m2 b2).2.1 * z + (foldSignAffZ m2 b2).2.2 * 0 ≤ 0
      else
        0 ≤ ((foldSignAffZ m2 b2).1 : ℝ) + (foldSignAffZ m2 b2).2.1 * z + (foldSignAffZ m2 b2).2.2 * 0 := by
      rcases hfs : foldSignAffZ m2 b2 with ⟨s0, s1, s2⟩
      rw [hfs] at hs22 hcond2
      dsimp only at hs22 hcond2 ⊢
      subst hs22
      simp only [Int.cast_zero, mul_zero, add_zero]
      have hl := lin_interval_sign (s0 := s0) (s1 := s1) hiHalf hz
      by_cases hfl : fl2 = true <;> simp only [hfl, ↓reduceIte, Bool.false_eq_true] at hcond2 ⊢
      · exact hl.1 hcond2
      · exact hl.2 hcond2
    have hm1 := cellMap5Unit_eq_of_foldSign f1 m1 fl1 b1 z 0 hsign1
    have hm2 := cellMap5Unit_eq_of_foldSign f2 m2 fl2 b2 z 0 hsign2
    dsimp only at hm1 hm2
    rw [hm1, hm2]
    funext i
    have he1 := eval5AffZ_spec f1 m1 fl1 b1 z 0 i
    have he2 := eval5AffZ_spec f2 m2 fl2 b2 z 0 i
    have hEq := heval i
    dsimp only at he1 he2
    rw [hEq] at he1
    have h5 := he1.trans he2.symm
    by_cases hfl1 : fl1 = true <;> by_cases hfl2 : fl2 = true <;>
      simp only [hfl1, hfl2, ↓reduceIte, Bool.false_eq_true] at h5 ⊢ <;> linarith
  rcases hhalf with h | h
  · exact hrun false h
  · exact hrun true h

private lemma edgesGlue_cellM5Unit (k : Fin 5) : EdgesGlue (cellM5Unit k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz0 hz1; simpa [edge5Spec] using edgesGlue_cellM5Unit_edge k 0 z hz0 hz1
  · intro z hz0 hz1; simpa [edge5Spec] using edgesGlue_cellM5Unit_edge k 1 z hz0 hz1
  · intro z hz0 hz1; simpa [edge5Spec] using edgesGlue_cellM5Unit_edge k 2 z hz0 hz1
  · intro z hz0 hz1; simpa [edge5Spec] using edgesGlue_cellM5Unit_edge k 3 z hz0 hz1
  · intro z hz0 hz1; simpa [edge5Spec] using edgesGlue_cellM5Unit_edge k 4 z hz0 hz1

private lemma isFlatFolding_phi5 (k : Fin 5) : IsFlatFolding (Real.sqrt 5) (phi5 k) := by
  have hglue := edgesGlue_cellM5Unit k
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change (fun i => Real.sqrt 5 * phi5Unit k q i) ∈ CubeSurface (Real.sqrt 5)
    rw [cubeSurface_smul hs5]
    rw [mem_latinCross_iff] at hq
    rcases hq with ⟨j, hqj⟩
    rw [phi5Unit, mkCrossMap_eq_on_cell hglue j hqj]
    rcases hqj with ⟨hx0, hx1, hy0, hy1⟩
    have hrot := applyRot_mem_unit (cross5 k j).2.2
      (q := (q.1 - (crossCell j).1, q.2 - (crossCell j).2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact cellMap5Unit_mem_cubeSurface _ _ hrot.1 hrot.2.1 hrot.2.2.1 hrot.2.2.2
  · have hcu : ContinuousOn (phi5Unit k) LatinCross :=
      continuousOn_mkCrossMap hglue (fun j =>
        (continuous_cellMap5Unit _ _).comp (continuous_applyRot _))
    rw [continuousOn_pi]
    intro i
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hcu)
  · intro c hc f q₁ hq₁ q₂ hq₂ hf₁ hf₂
    rw [mem_crossCells_iff] at hc
    rcases hc with ⟨j, rfl⟩
    change (fun i => Real.sqrt 5 * phi5Unit k q₁ i) ∈ CubeFace (Real.sqrt 5) f at hf₁
    change (fun i => Real.sqrt 5 * phi5Unit k q₂ i) ∈ CubeFace (Real.sqrt 5) f at hf₂
    rw [cubeFace_smul hs5] at hf₁ hf₂
    rw [phi5Unit, mkCrossMap_eq_on_cell hglue j hq₁] at hf₁
    rw [phi5Unit, mkCrossMap_eq_on_cell hglue j hq₂] at hf₂
    have hstep : ∀ i : Fin 3, (phi5 k q₁ i - phi5 k q₂ i) ^ 2 =
        5 * (phi5Unit k q₁ i - phi5Unit k q₂ i) ^ 2 := by
      intro i
      dsimp [phi5]
      have : (Real.sqrt 5 * phi5Unit k q₁ i - Real.sqrt 5 * phi5Unit k q₂ i) ^ 2 =
          (Real.sqrt 5) ^ 2 * (phi5Unit k q₁ i - phi5Unit k q₂ i) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]
    simp_rw [hstep, ← Finset.mul_sum]
    rw [phi5Unit, mkCrossMap_eq_on_cell hglue j hq₁, mkCrossMap_eq_on_cell hglue j hq₂]
    dsimp [cellM5Unit] at hf₁ hf₂ ⊢
    rcases hq₁ with ⟨hx₁0, hx₁1, hy₁0, hy₁1⟩
    rcases hq₂ with ⟨hx₂0, hx₂1, hy₂0, hy₂1⟩
    have hr₁ := applyRot_mem_unit (cross5 k j).2.2
      (q := (q₁.1 - (crossCell j).1, q₁.2 - (crossCell j).2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hr₂ := applyRot_mem_unit (cross5 k j).2.2
      (q := (q₂.1 - (crossCell j).1, q₂.2 - (crossCell j).2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [cellMap5Unit_dist_sq_on_face _ f _ hr₁ hr₂ hf₁ hf₂, applyRot_dist_sq]
    ring

/-! The 3×3 rotated grid on each face `f` for `n = 5` covering and interior uniqueness. -/

private def box5 : Fin 6 → Fin 3 → Fin 3 → Fin 6 × Fin 5 × Fin 4
  | 0, 0, 0 => (2, 1, 1)
  | 0, 0, 1 => (0, 0, 0)
  | 0, 0, 2 => (4, 1, 0)
  | 0, 1, 0 => (0, 1, 0)
  | 0, 1, 1 => (0, 2, 0)
  | 0, 1, 2 => (0, 3, 0)
  | 0, 2, 0 => (5, 1, 2)
  | 0, 2, 1 => (0, 4, 0)
  | 0, 2, 2 => (3, 1, 3)
  | 1, 0, 0 => (5, 3, 3)
  | 1, 0, 1 => (1, 0, 0)
  | 1, 0, 2 => (3, 3, 2)
  | 1, 1, 0 => (1, 1, 0)
  | 1, 1, 1 => (1, 2, 0)
  | 1, 1, 2 => (1, 3, 0)
  | 1, 2, 0 => (2, 3, 0)
  | 1, 2, 1 => (1, 4, 0)
  | 1, 2, 2 => (4, 3, 1)
  | 2, 0, 0 => (5, 4, 0)
  | 2, 0, 1 => (2, 0, 0)
  | 2, 0, 2 => (1, 1, 0)
  | 2, 1, 0 => (2, 1, 0)
  | 2, 1, 1 => (2, 2, 0)
  | 2, 1, 2 => (2, 3, 0)
  | 2, 2, 0 => (0, 0, 3)
  | 2, 2, 1 => (2, 4, 0)
  | 2, 2, 2 => (4, 0, 0)
  | 3, 0, 0 => (4, 4, 0)
  | 3, 0, 1 => (3, 0, 0)
  | 3, 0, 2 => (1, 3, 2)
  | 3, 1, 0 => (3, 1, 0)
  | 3, 1, 1 => (3, 2, 0)
  | 3, 1, 2 => (3, 3, 0)
  | 3, 2, 0 => (0, 4, 1)
  | 3, 2, 1 => (3, 4, 0)
  | 3, 2, 2 => (5, 0, 0)
  | 4, 0, 0 => (2, 4, 0)
  | 4, 0, 1 => (4, 0, 0)
  | 4, 0, 2 => (1, 4, 3)
  | 4, 1, 0 => (4, 1, 0)
  | 4, 1, 1 => (4, 2, 0)
  | 4, 1, 2 => (4, 3, 0)
  | 4, 2, 0 => (0, 3, 0)
  | 4, 2, 1 => (4, 4, 0)
  | 4, 2, 2 => (3, 0, 0)
  | 5, 0, 0 => (3, 4, 0)
  | 5, 0, 1 => (5, 0, 0)
  | 5, 0, 2 => (1, 0, 1)
  | 5, 1, 0 => (5, 1, 0)
  | 5, 1, 1 => (5, 2, 0)
  | 5, 1, 2 => (5, 3, 0)
  | 5, 2, 0 => (0, 1, 2)
  | 5, 2, 1 => (5, 4, 0)
  | 5, 2, 2 => (2, 0, 0)

private def faceXY (f : Fin 6) (p : Fin 3 → ℝ) : ℝ × ℝ :=
  let u := dot3 (fun k => p k - faceO f k) (faceEx f)
  let v := dot3 (fun k => p k - faceO f k) (faceEy f)
  (2 * u - v, u + 2 * v)

private lemma box5_covers_check :
    ∀ (f : Fin 6) (bx by_ : Fin 3),
      let (f₀, m, r_adj) := box5 f bx by_
      let folded : Bool := decide (bx ≠ 1 ∧ by_ ≠ 1)
      let aff := rotAffZ (-r_adj) (1 - (bx.val : ℤ), 2, -1, -(by_.val : ℤ), 1, 2)
      let (s0, s1, s2) := foldSignAffZ m aff
      (if folded then s0 ≤ 0 ∧ s0 + s1 ≤ 0 ∧ s0 + s2 ≤ 0 ∧ s0 + s1 + s2 ≤ 0
       else 0 ≤ s0 ∧ 0 ≤ s0 + s1 ∧ 0 ≤ s0 + s2 ∧ 0 ≤ s0 + s1 + s2) ∧
      ∀ i : Fin 3, eval5AffZ f₀ m folded aff i = (5 * faceOZ f i, 5 * faceExZ f i, 5 * faceEyZ f i) := by
  decide

private lemma aff2_unit_sign {s0 s1 s2 : ℤ} {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ((s0 ≤ 0 ∧ s0 + s1 ≤ 0 ∧ s0 + s2 ≤ 0 ∧ s0 + s1 + s2 ≤ 0) →
      (s0 : ℝ) + s1 * u + s2 * v ≤ 0) ∧
    ((0 ≤ s0 ∧ 0 ≤ s0 + s1 ∧ 0 ≤ s0 + s2 ∧ 0 ≤ s0 + s1 + s2) →
      0 ≤ (s0 : ℝ) + s1 * u + s2 * v) := by
  have hcomb : (s0 : ℝ) + s1 * u + s2 * v =
      (1 - u) * ((1 - v) * s0 + v * (s0 + s2)) +
      u * ((1 - v) * (s0 + s1) + v * (s0 + s1 + s2)) := by ring
  constructor <;> rintro ⟨h00, h10, h01, h11⟩ <;> rw [hcomb]
  · have r00 : (s0 : ℝ) ≤ 0 := by exact_mod_cast h00
    have r10 : (s0 : ℝ) + s1 ≤ 0 := by exact_mod_cast h10
    have r01 : (s0 : ℝ) + s2 ≤ 0 := by exact_mod_cast h01
    have r11 : (s0 : ℝ) + s1 + s2 ≤ 0 := by exact_mod_cast h11
    have hA : (1 - v) * (s0 : ℝ) + v * ((s0 : ℝ) + s2) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) r00)
        (mul_nonpos_of_nonneg_of_nonpos hv0 r01)
    have hB : (1 - v) * ((s0 : ℝ) + s1) + v * ((s0 : ℝ) + s1 + s2) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) r10)
        (mul_nonpos_of_nonneg_of_nonpos hv0 r11)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hA)
      (mul_nonpos_of_nonneg_of_nonpos hu0 hB)
  · have r00 : (0 : ℝ) ≤ s0 := by exact_mod_cast h00
    have r10 : (0 : ℝ) ≤ s0 + s1 := by exact_mod_cast h10
    have r01 : (0 : ℝ) ≤ s0 + s2 := by exact_mod_cast h01
    have r11 : (0 : ℝ) ≤ s0 + s1 + s2 := by exact_mod_cast h11
    have hA : 0 ≤ (1 - v) * (s0 : ℝ) + v * ((s0 : ℝ) + s2) :=
      add_nonneg (mul_nonneg (by linarith) r00) (mul_nonneg hv0 r01)
    have hB : 0 ≤ (1 - v) * ((s0 : ℝ) + s1) + v * ((s0 : ℝ) + s1 + s2) :=
      add_nonneg (mul_nonneg (by linarith) r10) (mul_nonneg hv0 r11)
    exact add_nonneg (mul_nonneg (by linarith) hA) (mul_nonneg hu0 hB)

private lemma box5_covers_point (f : Fin 6) (bx by_ : Fin 3) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (_hx0 : (bx.val : ℝ) - 1 ≤ 2 * u - v) (_hx1 : 2 * u - v ≤ (bx.val : ℝ))
    (_hy0 : (by_.val : ℝ) ≤ u + 2 * v) (_hy1 : u + 2 * v ≤ (by_.val : ℝ) + 1) :
    cellMap5Unit (box5 f bx by_).1 (box5 f bx by_).2.1
      (applyRot (-(box5 f bx by_).2.2) (2 * u - v - ((bx.val : ℝ) - 1), u + 2 * v - (by_.val : ℝ))) =
      fun i => faceO f i + u * faceEx f i + v * faceEy f i := by
  have hchk := box5_covers_check f bx by_
  rcases hbox : box5 f bx by_ with ⟨f₀, m, r_adj⟩
  rw [hbox] at hchk
  dsimp only at hchk ⊢
  rcases hchk with ⟨hcond, heval⟩
  set folded : Bool := decide (bx ≠ 1 ∧ by_ ≠ 1)
  set aff0 : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (1 - (bx.val : ℤ), 2, -1, -(by_.val : ℤ), 1, 2)
  set aff := rotAffZ (-r_adj) aff0
  have hrot := rotAffZ_spec (-r_adj) aff0 u v
  have hin : (2 * u - v - ((bx.val : ℝ) - 1), u + 2 * v - (by_.val : ℝ)) =
      ((aff0.1 : ℝ) + aff0.2.1 * u + aff0.2.2.1 * v,
       (aff0.2.2.2.1 : ℝ) + aff0.2.2.2.2.1 * u + aff0.2.2.2.2.2 * v) := by
    ext <;> dsimp [aff0] <;> push_cast <;> ring
  rw [hin, hrot]
  have hsign : if folded then
      ((foldSignAffZ m aff).1 : ℝ) + (foldSignAffZ m aff).2.1 * u + (foldSignAffZ m aff).2.2 * v ≤ 0
    else
      0 ≤ ((foldSignAffZ m aff).1 : ℝ) + (foldSignAffZ m aff).2.1 * u + (foldSignAffZ m aff).2.2 * v := by
    rcases hfs : foldSignAffZ m aff with ⟨s0, s1, s2⟩
    rw [hfs] at hcond
    dsimp only at hcond ⊢
    have h2 := aff2_unit_sign (s0 := s0) (s1 := s1) (s2 := s2) hu0 hu1 hv0 hv1
    by_cases hfl : folded = true <;> simp only [hfl, ↓reduceIte, Bool.false_eq_true] at hcond ⊢
    · exact h2.1 hcond
    · exact h2.2 hcond
  have hm := cellMap5Unit_eq_of_foldSign f₀ m folded aff u v hsign
  dsimp only at hm
  rw [hm]
  funext i
  have he := eval5AffZ_spec f₀ m folded aff u v i
  have hEq := heval i
  dsimp only at he
  rw [hEq] at he
  dsimp only at he
  by_cases hfl : folded = true <;>
    simp only [hfl, ↓reduceIte, Bool.false_eq_true] at he ⊢ <;>
    (push_cast at he; rw [faceOZ_cast, faceExZ_cast, faceEyZ_cast] at he; linarith)

private lemma cover_phi5 : (⋃ k : Fin 5, phi5 k '' LatinCross) = CubeSurface (Real.sqrt 5) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  apply Set.Subset.antisymm
  · rintro p ⟨_, ⟨k, rfl⟩, q, hq, rfl⟩
    exact (isFlatFolding_phi5 k).1 q hq
  · intro p hp
    set p1 : Fin 3 → ℝ := fun i => (Real.sqrt 5)⁻¹ * p i
    have hp1 : p1 ∈ CubeSurface 1 := by
      rw [← cubeSurface_smul hs5]
      convert hp using 1
      funext i; dsimp [p1]; field_simp
    rcases cubeFace_of_cubeSurface hp1 with ⟨f, hf⟩
    set u := dot3 (fun i => p1 i - faceO f i) (faceEx f)
    set v := dot3 (fun i => p1 i - faceO f i) (faceEy f)
    have hbd := face_coords_bounds f hf
    set X := 2 * u - v
    set Y := u + 2 * v
    set bx : Fin 3 := if X ≤ 0 then 0 else if X ≤ 1 then 1 else 2
    set by_ : Fin 3 := if Y ≤ 1 then 0 else if Y ≤ 2 then 1 else 2
    have hx0 : (bx.val : ℝ) - 1 ≤ X := by
      dsimp [bx, X]; split_ifs <;> simp <;> linarith
    have hx1 : X ≤ (bx.val : ℝ) := by
      dsimp [bx, X]; split_ifs <;> simp <;> linarith
    have hy0 : (by_.val : ℝ) ≤ Y := by
      dsimp [by_, Y]; split_ifs <;> simp <;> linarith
    have hy1 : Y ≤ (by_.val : ℝ) + 1 := by
      dsimp [by_, Y]; split_ifs <;> simp <;> linarith
    rcases hbox5 : box5 f bx by_ with ⟨f₀, m, r_adj⟩
    rcases hinv5 : inv5 f₀ m with ⟨k, j, r⟩
    have hci : cross5 k j = (f₀, m, r) := by
      have h := cross5_inv5 f₀ m; rw [hinv5] at h; exact h
    set st := applyRot (-r_adj) (X - ((bx.val : ℝ) - 1), Y - (by_.val : ℝ))
    set w := applyRot (-r) st
    set q : ℝ × ℝ := ((crossCell j).1 + w.1, (crossCell j).2 + w.2)
    have hst := applyRot_mem_unit (-r_adj)
      (q := (X - ((bx.val : ℝ) - 1), Y - (by_.val : ℝ)))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hw := applyRot_mem_unit (-r) hst.1 hst.2.1 hst.2.2.1 hst.2.2.2
    have hqj : q ∈ UnitSquare (crossCell j) := by
      simp [UnitSquare, q]
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
    refine Set.mem_iUnion.mpr ⟨k, q, (mem_latinCross_iff q).mpr ⟨j, hqj⟩, ?_⟩
    have hunit : phi5Unit k q = p1 := by
      rw [phi5Unit, mkCrossMap_eq_on_cell (edgesGlue_cellM5Unit k) j hqj]
      have hsub : (q.1 - (crossCell j).1, q.2 - (crossCell j).2) = w := by
        ext <;> simp [q]
      rw [hsub]
      dsimp [cellM5Unit]
      rw [hci]
      dsimp only
      rw [applyRot_neg_cancel]
      have hcov := box5_covers_point f bx by_ hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2 hx0 hx1 hy0 hy1
      rw [hbox5] at hcov
      dsimp only at hcov
      rw [hcov, frame_reconstruct f hf]
    funext i
    dsimp [phi5]
    rw [hunit]
    dsimp [p1]
    field_simp

/-! Interior uniqueness for `n = 5` via the 3×3 face grid and 72 adjacent box pairs. -/

private def foldAdjFace : Fin 6 → Fin 5 → Fin 6
  | 0, 0 => 2 | 0, 1 => 5 | 0, 2 => 0 | 0, 3 => 4 | 0, 4 => 3
  | 1, 0 => 5 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 4
  | 2, 0 => 5 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 4
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 3 | 3, 3 => 1 | 3, 4 => 5
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 4 | 4, 3 => 1 | 4, 4 => 3
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 2

private def foldBoxIdx : Fin 6 → Fin 5 → Fin 3 × Fin 3 × Fin 4
  | 0, 0 => (2, 0, 3)
  | 0, 1 => (2, 0, 2)
  | 0, 2 => (1, 1, 0)
  | 0, 3 => (2, 0, 0)
  | 0, 4 => (2, 0, 1)
  | 1, 0 => (0, 2, 1)
  | 1, 1 => (0, 2, 0)
  | 1, 2 => (1, 1, 0)
  | 1, 3 => (0, 2, 2)
  | 1, 4 => (0, 2, 3)
  | 2, 0 => (2, 2, 0)
  | 2, 1 => (0, 0, 1)
  | 2, 2 => (1, 1, 0)
  | 2, 3 => (2, 0, 0)
  | 2, 4 => (0, 0, 0)
  | 3, 0 => (2, 2, 0)
  | 3, 1 => (2, 2, 3)
  | 3, 2 => (1, 1, 0)
  | 3, 3 => (0, 2, 2)
  | 3, 4 => (0, 0, 0)
  | 4, 0 => (2, 2, 0)
  | 4, 1 => (0, 2, 0)
  | 4, 2 => (1, 1, 0)
  | 4, 3 => (2, 2, 1)
  | 4, 4 => (0, 0, 0)
  | 5, 0 => (2, 2, 0)
  | 5, 1 => (2, 0, 2)
  | 5, 2 => (1, 1, 0)
  | 5, 3 => (0, 0, 3)
  | 5, 4 => (0, 0, 0)

private lemma box5_foldBoxIdx (f₀ : Fin 6) (m : Fin 5) :
    box5 (foldAdjFace f₀ m) (foldBoxIdx f₀ m).1 (foldBoxIdx f₀ m).2.1 =
      (f₀, m, (foldBoxIdx f₀ m).2.2) := by
  revert f₀ m; decide

private def mainBoxIdx : Fin 5 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (2, 1)

private lemma box5_mainBoxIdx (f₀ : Fin 6) (m : Fin 5) :
    box5 f₀ (mainBoxIdx m).1 (mainBoxIdx m).2 = (f₀, m, 0) := by
  revert f₀ m; decide

private lemma localFaceTag_eq_zero (f₀ f : Fin 6) (h : localFaceTag f₀ f = 0) : f = f₀ := by
  revert h; fin_cases f₀ <;> fin_cases f <;> decide

private lemma localFaceTag_foldAdj (f₀ f : Fin 6) (m : Fin 5)
    (h : localFaceTag f₀ f = match m with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 3) :
    f = foldAdjFace f₀ m := by
  revert h; fin_cases f₀ <;> fin_cases f <;> fin_cases m <;> decide

private lemma faceXY_flat (f₀ : Fin 6) (u v : ℝ) :
    faceXY f₀ (fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i) =
      (2 * u - v, u + 2 * v) := by
  fin_cases f₀ <;> ext <;> simp [faceXY, dot3, faceO, faceEx, faceEy, v3] <;> ring

private lemma faceXY_folded_check :
    ∀ (f₀ : Fin 6) (m : Fin 5),
      let f := foldAdjFace f₀ m
      let (bx, by_, r_adj) := foldBoxIdx f₀ m
      let c0 := eval5AffZ f₀ m true (0, 1, 0, 0, 0, 1) 0
      let c1 := eval5AffZ f₀ m true (0, 1, 0, 0, 0, 1) 1
      let c2 := eval5AffZ f₀ m true (0, 1, 0, 0, 0, 1) 2
      let u0 := (c0.1 - 5 * faceOZ f 0) * faceExZ f 0 + (c1.1 - 5 * faceOZ f 1) * faceExZ f 1 + (c2.1 - 5 * faceOZ f 2) * faceExZ f 2
      let u1 := c0.2.1 * faceExZ f 0 + c1.2.1 * faceExZ f 1 + c2.2.1 * faceExZ f 2
      let u2 := c0.2.2 * faceExZ f 0 + c1.2.2 * faceExZ f 1 + c2.2.2 * faceExZ f 2
      let v0 := (c0.1 - 5 * faceOZ f 0) * faceEyZ f 0 + (c1.1 - 5 * faceOZ f 1) * faceEyZ f 1 + (c2.1 - 5 * faceOZ f 2) * faceEyZ f 2
      let v1 := c0.2.1 * faceEyZ f 0 + c1.2.1 * faceEyZ f 1 + c2.2.1 * faceEyZ f 2
      let v2 := c0.2.2 * faceEyZ f 0 + c1.2.2 * faceEyZ f 1 + c2.2.2 * faceEyZ f 2
      let (rx0, rx1, rx2, ry0, ry1, ry2) := rotAffZ r_adj (0, 1, 0, 0, 0, 1)
      (2 * u0 - v0, 2 * u1 - v1, 2 * u2 - v2) = (5 * ((bx.val : ℤ) - 1 + rx0), 5 * rx1, 5 * rx2) ∧
      (u0 + 2 * v0, u1 + 2 * v1, u2 + 2 * v2) = (5 * ((by_.val : ℤ) + ry0), 5 * ry1, 5 * ry2) := by
  decide

private lemma faceXY_folded (f₀ : Fin 6) (m : Fin 5) (q : ℝ × ℝ)
    (hcond : match m with
      | 0 => (2 * (-1 + q.1) + (1 + q.2)) / 5 ≤ 0
      | 1 => (-(0 + q.1) + 2 * (0 + q.2)) / 5 ≤ 0
      | 2 => True
      | 3 => 1 ≤ (-(0 + q.1) + 2 * (2 + q.2)) / 5
      | 4 => 1 ≤ (2 * (1 + q.1) + (1 + q.2)) / 5) :
    faceXY (foldAdjFace f₀ m) (cellMap5Unit f₀ m q) =
      (((foldBoxIdx f₀ m).1.val : ℝ) - 1 + (applyRot (foldBoxIdx f₀ m).2.2 q).1,
       ((foldBoxIdx f₀ m).2.1.val : ℝ) + (applyRot (foldBoxIdx f₀ m).2.2 q).2) := by
  rw [cellMap5Unit_eq_fold f₀ m q hcond]
  have hchk := faceXY_folded_check f₀ m
  set f := foldAdjFace f₀ m
  rcases hfb : foldBoxIdx f₀ m with ⟨bx, by_, r_adj⟩
  rw [hfb] at hchk
  dsimp only at hchk ⊢
  rcases hchk with ⟨hX, hY⟩
  have hq : q = ((0 : ℤ) + (1 : ℤ) * q.1 + (0 : ℤ) * q.2, (0 : ℤ) + (0 : ℤ) * q.1 + (1 : ℤ) * q.2) := by
    ext <;> simp
  have he0 := eval5AffZ_spec f₀ m true (0, 1, 0, 0, 0, 1) q.1 q.2 0
  have he1 := eval5AffZ_spec f₀ m true (0, 1, 0, 0, 0, 1) q.1 q.2 1
  have he2 := eval5AffZ_spec f₀ m true (0, 1, 0, 0, 0, 1) q.1 q.2 2
  simp only [↓reduceIte, ← hq] at he0 he1 he2
  have hrot := rotAffZ_spec r_adj (0, 1, 0, 0, 0, 1) q.1 q.2
  simp only [← hq] at hrot
  rcases hrotZ : rotAffZ r_adj (0, 1, 0, 0, 0, 1) with ⟨rx0, rx1, rx2, ry0, ry1, ry2⟩
  rw [hrotZ] at hrot hX hY
  dsimp only at hrot hX hY
  rw [hrot]
  have hX1 := congrArg Prod.fst hX
  have hX2 := congrArg (fun p => p.2.1) hX
  have hX3 := congrArg (fun p => p.2.2) hX
  have hY1 := congrArg Prod.fst hY
  have hY2 := congrArg (fun p => p.2.1) hY
  have hY3 := congrArg (fun p => p.2.2) hY
  have rX1 := congrArg (Int.cast (R := ℝ)) hX1
  have rX2 := congrArg (Int.cast (R := ℝ)) hX2
  have rX3 := congrArg (Int.cast (R := ℝ)) hX3
  have rY1 := congrArg (Int.cast (R := ℝ)) hY1
  have rY2 := congrArg (Int.cast (R := ℝ)) hY2
  have rY3 := congrArg (Int.cast (R := ℝ)) hY3
  push_cast at rX1 rX2 rX3 rY1 rY2 rY3
  ext
  · simp only [faceXY, dot3, ← faceOZ_cast, ← faceExZ_cast, ← faceEyZ_cast]
    linear_combination (1 / 5 : ℝ) * (rX1 + rX2 * q.1 + rX3 * q.2)
      + (1 / 5 : ℝ) * ((2 * (faceExZ f 0 : ℝ) - (faceEyZ f 0 : ℝ)) * he0
        + (2 * (faceExZ f 1 : ℝ) - (faceEyZ f 1 : ℝ)) * he1
        + (2 * (faceExZ f 2 : ℝ) - (faceEyZ f 2 : ℝ)) * he2)
  · simp only [faceXY, dot3, ← faceOZ_cast, ← faceExZ_cast, ← faceEyZ_cast]
    linear_combination (1 / 5 : ℝ) * (rY1 + rY2 * q.1 + rY3 * q.2)
      + (1 / 5 : ℝ) * (((faceExZ f 0 : ℝ) + 2 * (faceEyZ f 0 : ℝ)) * he0
        + ((faceExZ f 1 : ℝ) + 2 * (faceEyZ f 1 : ℝ)) * he1
        + ((faceExZ f 2 : ℝ) + 2 * (faceEyZ f 2 : ℝ)) * he2)

private lemma cellMap5Unit_locate (f₀ f : Fin 6) (m : Fin 5) {q : ℝ × ℝ}
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1)
    (hnc : ¬ ((q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = 0 ∨ q.2 = 1)))
    (hf : cellMap5Unit f₀ m q ∈ CubeFace 1 f) :
    ∃ bx by_ : Fin 3, ∃ r_adj : Fin 4,
      box5 f bx by_ = (f₀, m, r_adj) ∧
      faceXY f (cellMap5Unit f₀ m q) =
        ((bx.val : ℝ) - 1 + (applyRot r_adj q).1, (by_.val : ℝ) + (applyRot r_adj q).2) := by
  have hspec := localFaceTag_spec f₀ f
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · -- m = 0
    simp only [cellMap5Unit, sq5, Int.cast_neg, Int.cast_one] at hf
    set u := (2 * (-1 + q.1) + (1 + q.2)) / 5
    set v := (-(-1 + q.1) + 2 * (1 + q.2)) / 5
    have ht := hspec (max u 0) v (min u 0) hf
    generalize htag : localFaceTag f₀ f = tag at ht
    fin_cases tag <;> dsimp only at ht
    · have hfeq := localFaceTag_eq_zero f₀ f htag
      subst f
      have hu : 0 ≤ u := by simpa [min_eq_right_iff] using ht
      refine ⟨0, 1, 0, box5_mainBoxIdx f₀ 0, ?_⟩
      rw [cellMap5Unit_eq_flat f₀ 0 q hu]
      have hflat : flat5 f₀ 0 q = fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i := by
        funext i; simp only [flat5, sq5, Int.cast_neg, Int.cast_one, u, v]
      rw [hflat, faceXY_flat]
      ext <;> simp [applyRot, u, v] <;> ring
    · exfalso; have : -1 / 5 ≤ u := by dsimp [u]; linarith
      have : min u 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · have hfeq := localFaceTag_foldAdj f₀ f 0 htag
      subst f
      have hu : u ≤ 0 := by simpa [max_eq_right_iff] using ht
      refine ⟨(foldBoxIdx f₀ 0).1, (foldBoxIdx f₀ 0).2.1, (foldBoxIdx f₀ 0).2.2,
        box5_foldBoxIdx f₀ 0, faceXY_folded f₀ 0 q hu⟩
    · exfalso; have : u ≤ 2 / 5 := by dsimp [u]; linarith
      have : max u 0 ≤ 2 / 5 := max_le this (by norm_num); linarith
    · exfalso; dsimp [v] at ht; linarith
    · exfalso; dsimp [v] at ht
      exact hnc ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  · -- m = 1
    simp only [cellMap5Unit, sq5, Int.cast_zero] at hf
    set u := (2 * (0 + q.1) + (0 + q.2)) / 5
    set v := (-(0 + q.1) + 2 * (0 + q.2)) / 5
    have ht := hspec u (max v 0) (min v 0) hf
    generalize htag : localFaceTag f₀ f = tag at ht
    fin_cases tag <;> dsimp only at ht
    · have hfeq := localFaceTag_eq_zero f₀ f htag
      subst f
      have hv : 0 ≤ v := by simpa [min_eq_right_iff] using ht
      refine ⟨1, 0, 0, box5_mainBoxIdx f₀ 1, ?_⟩
      rw [cellMap5Unit_eq_flat f₀ 1 q hv]
      have hflat : flat5 f₀ 1 q = fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i := by
        funext i; simp only [flat5, sq5, Int.cast_zero, u, v]
      rw [hflat, faceXY_flat]
      ext <;> simp [applyRot, u, v] <;> ring
    · exfalso; have : -1 / 5 ≤ v := by dsimp [v]; linarith
      have : min v 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · exfalso; dsimp [u] at ht
      exact hnc ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exfalso; dsimp [u] at ht; linarith
    · have hfeq := localFaceTag_foldAdj f₀ f 1 htag
      subst f
      have hv : v ≤ 0 := by simpa [max_eq_right_iff] using ht
      refine ⟨(foldBoxIdx f₀ 1).1, (foldBoxIdx f₀ 1).2.1, (foldBoxIdx f₀ 1).2.2,
        box5_foldBoxIdx f₀ 1, faceXY_folded f₀ 1 q hv⟩
    · exfalso; have : v ≤ 2 / 5 := by dsimp [v]; linarith
      have : max v 0 ≤ 2 / 5 := max_le this (by norm_num); linarith
  · -- m = 2
    set u := (2 * (0 + q.1) + (1 + q.2)) / 5
    set v := (-(0 + q.1) + 2 * (1 + q.2)) / 5
    have hf' : (fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i + 0 * faceN f₀ i) ∈
        CubeFace 1 f := by
      convert hf using 1; funext i; simp [cellMap5Unit, sq5, u, v]
    have ht := hspec u v 0 hf'
    generalize htag : localFaceTag f₀ f = tag at ht
    fin_cases tag <;> dsimp only at ht
    · have hfeq := localFaceTag_eq_zero f₀ f htag
      subst f
      refine ⟨1, 1, 0, box5_mainBoxIdx f₀ 2, ?_⟩
      have hflat : cellMap5Unit f₀ 2 q = fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i := by
        funext i; simp only [cellMap5Unit, sq5, Int.cast_zero, Int.cast_one, u, v]
      rw [hflat, faceXY_flat]
      ext <;> simp [applyRot, u, v] <;> ring
    · exfalso; norm_num at ht
    · exfalso; dsimp [u] at ht; linarith
    · exfalso; dsimp [u] at ht; linarith
    · exfalso; dsimp [v] at ht; linarith
    · exfalso; dsimp [v] at ht; linarith
  · -- m = 3
    simp only [cellMap5Unit, sq5, Int.cast_zero, Int.cast_ofNat] at hf
    set u := (2 * (0 + q.1) + (2 + q.2)) / 5
    set v := (-(0 + q.1) + 2 * (2 + q.2)) / 5
    have ht := hspec u (min v 1) (min (1 - v) 0) hf
    generalize htag : localFaceTag f₀ f = tag at ht
    fin_cases tag <;> dsimp only at ht
    · have hfeq := localFaceTag_eq_zero f₀ f htag
      subst f
      have hv : v ≤ 1 := by
        have h' : 0 ≤ 1 - v := by simpa [min_eq_right_iff] using ht
        linarith
      refine ⟨1, 2, 0, box5_mainBoxIdx f₀ 3, ?_⟩
      rw [cellMap5Unit_eq_flat f₀ 3 q hv]
      have hflat : flat5 f₀ 3 q = fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i := by
        funext i; simp only [flat5, sq5, Int.cast_zero, Int.cast_ofNat, u, v]
      rw [hflat, faceXY_flat]
      ext <;> simp [applyRot, u, v] <;> ring
    · exfalso; have : -1 / 5 ≤ 1 - v := by dsimp [v]; linarith
      have : min (1 - v) 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · exfalso; dsimp [u] at ht; linarith
    · exfalso; dsimp [u] at ht
      exact hnc ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
    · exfalso; have : 3 / 5 ≤ v := by dsimp [v]; linarith
      have : min v 1 ≥ 3 / 5 := le_min this (by norm_num); linarith
    · have hfeq := localFaceTag_foldAdj f₀ f 3 htag
      subst f
      have hv : 1 ≤ v := by simpa [min_eq_right_iff] using ht
      refine ⟨(foldBoxIdx f₀ 3).1, (foldBoxIdx f₀ 3).2.1, (foldBoxIdx f₀ 3).2.2,
        box5_foldBoxIdx f₀ 3, faceXY_folded f₀ 3 q hv⟩
  · -- m = 4
    simp only [cellMap5Unit, sq5, Int.cast_one] at hf
    set u := (2 * (1 + q.1) + (1 + q.2)) / 5
    set v := (-(1 + q.1) + 2 * (1 + q.2)) / 5
    have ht := hspec (min u 1) v (min (1 - u) 0) hf
    generalize htag : localFaceTag f₀ f = tag at ht
    fin_cases tag <;> dsimp only at ht
    · have hfeq := localFaceTag_eq_zero f₀ f htag
      subst f
      have hu : u ≤ 1 := by
        have h' : 0 ≤ 1 - u := by simpa [min_eq_right_iff] using ht
        linarith
      refine ⟨2, 1, 0, box5_mainBoxIdx f₀ 4, ?_⟩
      rw [cellMap5Unit_eq_flat f₀ 4 q hu]
      have hflat : flat5 f₀ 4 q = fun i => faceO f₀ i + u * faceEx f₀ i + v * faceEy f₀ i := by
        funext i; simp only [flat5, sq5, Int.cast_one, u, v]
      rw [hflat, faceXY_flat]
      ext <;> simp [applyRot, u, v] <;> ring
    · exfalso; have : -1 / 5 ≤ 1 - u := by dsimp [u]; linarith
      have : min (1 - u) 0 ≥ -1 / 5 := le_min this (by norm_num); linarith
    · exfalso; have : 3 / 5 ≤ u := by dsimp [u]; linarith
      have : min u 1 ≥ 3 / 5 := le_min this (by norm_num); linarith
    · have hfeq := localFaceTag_foldAdj f₀ f 4 htag
      subst f
      have hu : 1 ≤ u := by simpa [min_eq_right_iff] using ht
      refine ⟨(foldBoxIdx f₀ 4).1, (foldBoxIdx f₀ 4).2.1, (foldBoxIdx f₀ 4).2.2,
        box5_foldBoxIdx f₀ 4, faceXY_folded f₀ 4 q hu⟩
    · exfalso; dsimp [v] at ht
      exact hnc ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
    · exfalso; dsimp [v] at ht; linarith

private def boxCross5 (f : Fin 6) (bx by_ : Fin 3) : Fin 5 × Fin 6 × Fin 4 :=
  let (f₀, m, r_adj) := box5 f bx by_
  let (k, j, r) := inv5 f₀ m
  (k, j, r_adj + r)

private def sidePt : Fin 4 → ℝ → ℝ × ℝ
  | 0, z => (1, z)
  | 1, z => (0, z)
  | 2, z => (z, 1)
  | 3, z => (z, 0)

private def rotAffine (r : Fin 4) (ax ay dx dy : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  match r with
  | 0 => (ax, ay, dx, dy)
  | 1 => (1 - ay, ax, -dy, dx)
  | 2 => (1 - ax, 1 - ay, -dx, -dy)
  | 3 => (ay, 1 - ax, dy, -dx)

private def sideEdgeTuple (j : Fin 6) (R : Fin 4) (side : Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  let (ax0, ay0, dx0, dy0) : ℤ × ℤ × ℤ × ℤ := match side with
    | 0 => (1, 0, 0, 1)
    | 1 => (0, 0, 0, 1)
    | 2 => (0, 1, 1, 0)
    | 3 => (0, 0, 1, 0)
  let (ax, ay, dx, dy) := rotAffine (-R) ax0 ay0 dx0 dy0
  ((crossCell j).1 + ax, (crossCell j).2 + ay, dx, dy)

private def sideInInt (j : Fin 6) (R : Fin 4) (side : Fin 4) : Bool :=
  let (ax, ay, dx, dy) := sideEdgeTuple j R side
  let mx := 2 * ax + dx
  let my := 2 * ay + dy
  ((0 < mx && mx < 2) && (-4 < my && my < 4)) ||
  ((-2 < mx && mx < 4) && (0 < my && my < 2))

private lemma fin4_neg_0 : -(0 : Fin 4) = 0 := rfl
private lemma fin4_neg_1 : -(1 : Fin 4) = 3 := rfl
private lemma fin4_neg_2 : -(2 : Fin 4) = 2 := rfl
private lemma fin4_neg_3 : -(3 : Fin 4) = 1 := rfl

private lemma sideEdgeTuple_spec (j : Fin 6) (R : Fin 4) (side : Fin 4) (z : ℝ) :
    (((crossCell j).1 : ℝ) + (applyRot (-R) (sidePt side z)).1,
     ((crossCell j).2 : ℝ) + (applyRot (-R) (sidePt side z)).2) =
      (((sideEdgeTuple j R side).1 : ℝ) + ((sideEdgeTuple j R side).2.2.1 : ℝ) * z,
       ((sideEdgeTuple j R side).2.1 : ℝ) + ((sideEdgeTuple j R side).2.2.2 : ℝ) * z) := by
  have hR : R = 0 ∨ R = 1 ∨ R = 2 ∨ R = 3 := by fin_cases R <;> simp
  have hS : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by fin_cases side <;> simp
  rcases hR with rfl | rfl | rfl | rfl <;> rcases hS with rfl | rfl | rfl | rfl <;>
    ext <;> simp [sideEdgeTuple, rotAffine, applyRot, sidePt,
      fin4_neg_1, fin4_neg_2, fin4_neg_3] <;> ring

private lemma int_seg_bounds {a d L U : ℤ} {z : ℝ}
    (hd : d = -1 ∨ d = 0 ∨ d = 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hL : (L : ℝ) < (a : ℝ) + (d : ℝ) * z) (hU : (a : ℝ) + (d : ℝ) * z < (U : ℝ)) :
    2 * L < 2 * a + d ∧ 2 * a + d < 2 * U := by
  rcases hd with rfl | rfl | rfl <;>
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_one_mul, zero_mul, one_mul,
      add_zero] at hL hU
  · have h1 : (L : ℝ) < a := by linarith
    have h2 : (a : ℝ) - 1 < U := by linarith
    have h1z : L < a := by exact_mod_cast h1
    have h2z : a - 1 < U := by exact_mod_cast h2
    omega
  · have h1z : L < a := by exact_mod_cast hL
    have h2z : a < U := by exact_mod_cast hU
    omega
  · have h1 : (L : ℝ) < a + 1 := by linarith
    have h2 : (a : ℝ) < U := by linarith
    have h1z : L < a + 1 := by exact_mod_cast h1
    have h2z : a < U := by exact_mod_cast h2
    omega

private lemma sideEdgeTuple_dir_unit (j : Fin 6) (R : Fin 4) (side : Fin 4) :
    ((sideEdgeTuple j R side).2.2.1 = -1 ∨ (sideEdgeTuple j R side).2.2.1 = 0 ∨
      (sideEdgeTuple j R side).2.2.1 = 1) ∧
    ((sideEdgeTuple j R side).2.2.2 = -1 ∨ (sideEdgeTuple j R side).2.2.2 = 0 ∨
      (sideEdgeTuple j R side).2.2.2 = 1) := by
  revert j R side; decide

private lemma sideInInt_of_mem_interior (j : Fin 6) (R : Fin 4) (side : Fin 4) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hmem : (((crossCell j).1 : ℝ) + (applyRot (-R) (sidePt side z)).1,
             ((crossCell j).2 : ℝ) + (applyRot (-R) (sidePt side z)).2) ∈ interior LatinCross) :
    sideInInt j R side = true := by
  rw [interior_latinCross_eq] at hmem
  have hspec := sideEdgeTuple_spec j R side z
  have hdir := sideEdgeTuple_dir_unit j R side
  rw [hspec] at hmem
  rcases htup : sideEdgeTuple j R side with ⟨ax, ay, dx, dy⟩
  rw [htup] at hmem hdir
  dsimp only [sideInInt]
  rw [htup]
  dsimp only at hmem hdir ⊢
  rcases hmem with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  · have hx := int_seg_bounds hdir.1 hz0 hz1 (L := 0) (U := 1) (by simpa using hx0) (by simpa using hx1)
    have hy := int_seg_bounds hdir.2 hz0 hz1 (L := -2) (U := 2) (by simpa using hy0) (by simpa using hy1)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hx := int_seg_bounds hdir.1 hz0 hz1 (L := -1) (U := 2) (by simpa using hx0) (by simpa using hx1)
    have hy := int_seg_bounds hdir.2 hz0 hz1 (L := 0) (U := 1) (by simpa using hy0) (by simpa using hy1)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma adj_vert_compat :
    ∀ (f : Fin 6) (bx : Fin 2) (by_ : Fin 3),
      sideInInt (boxCross5 f ⟨bx.val, by omega⟩ by_).2.1
        (boxCross5 f ⟨bx.val, by omega⟩ by_).2.2 0 = true →
      (boxCross5 f ⟨bx.val, by omega⟩ by_).1 =
        (boxCross5 f ⟨bx.val + 1, by omega⟩ by_).1 ∧
      sideEdgeTuple (boxCross5 f ⟨bx.val, by omega⟩ by_).2.1
        (boxCross5 f ⟨bx.val, by omega⟩ by_).2.2 0 =
      sideEdgeTuple (boxCross5 f ⟨bx.val + 1, by omega⟩ by_).2.1
        (boxCross5 f ⟨bx.val + 1, by omega⟩ by_).2.2 1 := by
  decide

private lemma adj_horiz_compat :
    ∀ (f : Fin 6) (bx : Fin 3) (by_ : Fin 2),
      sideInInt (boxCross5 f bx ⟨by_.val, by omega⟩).2.1
        (boxCross5 f bx ⟨by_.val, by omega⟩).2.2 2 = true →
      (boxCross5 f bx ⟨by_.val, by omega⟩).1 =
        (boxCross5 f bx ⟨by_.val + 1, by omega⟩).1 ∧
      sideEdgeTuple (boxCross5 f bx ⟨by_.val, by omega⟩).2.1
        (boxCross5 f bx ⟨by_.val, by omega⟩).2.2 2 =
      sideEdgeTuple (boxCross5 f bx ⟨by_.val + 1, by omega⟩).2.1
        (boxCross5 f bx ⟨by_.val + 1, by omega⟩).2.2 3 := by
  decide

private lemma locate_interior5 {k : Fin 5} {q : ℝ × ℝ} (hq : q ∈ interior LatinCross)
    {f : Fin 6} (hf : phi5Unit k q ∈ CubeFace 1 f) :
    ∃ bx by_ : Fin 3,
      (boxCross5 f bx by_).1 = k ∧
      (bx.val : ℝ) - 1 ≤ (faceXY f (phi5Unit k q)).1 ∧
      (faceXY f (phi5Unit k q)).1 ≤ (bx.val : ℝ) ∧
      (by_.val : ℝ) ≤ (faceXY f (phi5Unit k q)).2 ∧
      (faceXY f (phi5Unit k q)).2 ≤ (by_.val : ℝ) + 1 ∧
      ¬ ((((faceXY f (phi5Unit k q)).1 - ((bx.val : ℝ) - 1) = 0 ∨
           (faceXY f (phi5Unit k q)).1 - ((bx.val : ℝ) - 1) = 1)) ∧
         (((faceXY f (phi5Unit k q)).2 - (by_.val : ℝ) = 0 ∨
           (faceXY f (phi5Unit k q)).2 - (by_.val : ℝ) = 1))) ∧
      q = ((crossCell (boxCross5 f bx by_).2.1).1 + (applyRot (-(boxCross5 f bx by_).2.2)
            ((faceXY f (phi5Unit k q)).1 - ((bx.val : ℝ) - 1),
             (faceXY f (phi5Unit k q)).2 - (by_.val : ℝ))).1,
           (crossCell (boxCross5 f bx by_).2.1).2 + (applyRot (-(boxCross5 f bx by_).2.2)
            ((faceXY f (phi5Unit k q)).1 - ((bx.val : ℝ) - 1),
             (faceXY f (phi5Unit k q)).2 - (by_.val : ℝ))).2) := by
  have hmem : q ∈ LatinCross := interior_subset hq
  rw [mem_latinCross_iff] at hmem
  rcases hmem with ⟨j, hqj⟩
  have hphi : phi5Unit k q = cellM5Unit k j (q.1 - (crossCell j).1, q.2 - (crossCell j).2) :=
    mkCrossMap_eq_on_cell (edgesGlue_cellM5Unit k) j hqj
  rw [hphi] at hf ⊢
  rcases hcj : cross5 k j with ⟨f₀, m, r⟩
  have hinv := inv5_cross5 k j
  rw [hcj] at hinv
  dsimp only at hinv
  dsimp only [cellM5Unit] at hf ⊢
  rw [hcj] at hf ⊢
  dsimp only at hf ⊢
  set st := applyRot r (q.1 - (crossCell j).1, q.2 - (crossCell j).2)
  have hst : 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 :=
    applyRot_mem_unit r (by linarith [hqj.1]) (by linarith [hqj.2.1])
      (by linarith [hqj.2.2.1]) (by linarith [hqj.2.2.2])
  have hnc_raw : ¬ (((q.1 - (crossCell j).1 = 0 ∨ q.1 - (crossCell j).1 = 1)) ∧
                    ((q.2 - (crossCell j).2 = 0 ∨ q.2 - (crossCell j).2 = 1))) := by
    rintro ⟨hx | hx, hy | hy⟩
    · exact not_int_of_mem_interior hq (crossCell j).1 (crossCell j).2
        ⟨by linarith, by linarith⟩
    · exact not_int_of_mem_interior hq (crossCell j).1 ((crossCell j).2 + 1)
        ⟨by linarith, by push_cast; linarith⟩
    · exact not_int_of_mem_interior hq ((crossCell j).1 + 1) (crossCell j).2
        ⟨by push_cast; linarith, by linarith⟩
    · exact not_int_of_mem_interior hq ((crossCell j).1 + 1) ((crossCell j).2 + 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hnc_st : ¬ ((st.1 = 0 ∨ st.1 = 1) ∧ (st.2 = 0 ∨ st.2 = 1)) :=
    applyRot_not_corner r hnc_raw
  rcases cellMap5Unit_locate f₀ f m hst hnc_st hf with ⟨bx, by_, r_adj, hbox, hxy⟩
  refine ⟨bx, by_, ?_⟩
  have hbc : boxCross5 f bx by_ = (k, j, r_adj + r) := by
    simp [boxCross5, hbox, hinv]
  rw [hbc]
  dsimp only
  have hrot_xy := applyRot_mem_unit r_adj hst.1 hst.2.1 hst.2.2.1 hst.2.2.2
  have hnc_xy := applyRot_not_corner r_adj hnc_st
  have hdx : (faceXY f (cellMap5Unit f₀ m st)).1 - ((bx.val : ℝ) - 1) = (applyRot r_adj st).1 := by
    rw [hxy]; dsimp; ring
  have hdy : (faceXY f (cellMap5Unit f₀ m st)).2 - (by_.val : ℝ) = (applyRot r_adj st).2 := by
    rw [hxy]; dsimp; ring
  refine ⟨rfl, by linarith [hrot_xy.1], by linarith [hrot_xy.2.1],
    by linarith [hrot_xy.2.2.1], by linarith [hrot_xy.2.2.2], ?_, ?_⟩
  · rw [hdx, hdy]; exact hnc_xy
  · have hpair : ((faceXY f (cellMap5Unit f₀ m st)).1 - ((bx.val : ℝ) - 1),
                  (faceXY f (cellMap5Unit f₀ m st)).2 - (by_.val : ℝ)) =
        applyRot (r_adj + r) (q.1 - (crossCell j).1, q.2 - (crossCell j).2) := by
      ext
      · rw [hdx, ← applyRot_add]
      · rw [hdy, ← applyRot_add]
    rw [hpair, applyRot_cancel_neg]
    ext <;> dsimp <;> ring

private theorem hasLatinCrossPartition_5 : HasLatinCrossPartition 5 (Real.sqrt 5) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨phi5, isFlatFolding_phi5, cover_phi5, ?_⟩
  intro k₁ k₂ q₁ hq₁ q₂ hq₂ heq
  have hunit_eq : phi5Unit k₁ q₁ = phi5Unit k₂ q₂ := by
    funext i
    exact mul_left_cancel₀ hs5.ne' (congrFun heq i)
  set p := phi5Unit k₁ q₁
  have hp : p ∈ CubeSurface 1 := by
    rw [← cubeSurface_smul hs5]
    exact (isFlatFolding_phi5 k₁).1 q₁ (interior_subset hq₁)
  rcases cubeFace_of_cubeSurface hp with ⟨f, hf⟩
  have hf1 : phi5Unit k₁ q₁ ∈ CubeFace 1 f := hf
  have hf2 : phi5Unit k₂ q₂ ∈ CubeFace 1 f := hunit_eq ▸ hf
  rcases locate_interior5 hq₁ hf1 with ⟨bx₁, by₁, hk₁, hx₁0, hx₁1, hy₁0, hy₁1, hnc₁, hq₁eq⟩
  rcases locate_interior5 hq₂ hf2 with ⟨bx₂, by₂, hk₂, hx₂0, hx₂1, hy₂0, hy₂1, hnc₂, hq₂eq⟩
  rw [← hunit_eq] at hx₂0 hx₂1 hy₂0 hy₂1 hnc₂ hq₂eq
  set X := (faceXY f p).1
  set Y := (faceXY f p).2
  -- First rule out both bx₁ ≠ bx₂ and by₁ ≠ by₂ (would force a corner of box 1)
  have hnotboth : ¬ (bx₁ ≠ bx₂ ∧ by₁ ≠ by₂) := by
    rintro ⟨hbx, hby⟩
    apply hnc₁
    constructor
    · by_cases hlt : bx₁.val < bx₂.val
      · right
        have hle : (bx₁.val : ℝ) + 1 ≤ bx₂.val := by exact_mod_cast hlt
        linarith
      · left
        have hgt : bx₂.val < bx₁.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hbx.symm)
        have hle : (bx₂.val : ℝ) + 1 ≤ bx₁.val := by exact_mod_cast hgt
        linarith
    · by_cases hlt : by₁.val < by₂.val
      · right
        have hle : (by₁.val : ℝ) + 1 ≤ by₂.val := by exact_mod_cast hlt
        linarith
      · left
        have hgt : by₂.val < by₁.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hby.symm)
        have hle : (by₂.val : ℝ) + 1 ≤ by₁.val := by exact_mod_cast hgt
        linarith
  by_cases hbx : bx₁ = bx₂
  · subst hbx
    by_cases hby : by₁ = by₂
    · subst hby
      exact ⟨hk₁.symm.trans hk₂, hq₁eq.trans hq₂eq.symm⟩
    · -- Horizontal adjacent boxes: bx₁ = bx₂, by₁ ≠ by₂
      have hadj : ∀ (a b : Fin 3), a.val + 1 = b.val →
          ∀ (qA qB : ℝ × ℝ) (kA kB : Fin 5),
            qA ∈ interior LatinCross →
            (boxCross5 f bx₁ a).1 = kA → (boxCross5 f bx₁ b).1 = kB →
            (a.val : ℝ) ≤ Y → Y ≤ (a.val : ℝ) + 1 →
            (b.val : ℝ) ≤ Y → Y ≤ (b.val : ℝ) + 1 →
            ¬ ((X - ((bx₁.val : ℝ) - 1) = 0 ∨ X - ((bx₁.val : ℝ) - 1) = 1) ∧
               (Y - (a.val : ℝ) = 0 ∨ Y - (a.val : ℝ) = 1)) →
            qA = ((crossCell (boxCross5 f bx₁ a).2.1).1 +
                  (applyRot (-(boxCross5 f bx₁ a).2.2) (X - ((bx₁.val : ℝ) - 1), Y - (a.val : ℝ))).1,
                  (crossCell (boxCross5 f bx₁ a).2.1).2 +
                  (applyRot (-(boxCross5 f bx₁ a).2.2) (X - ((bx₁.val : ℝ) - 1), Y - (a.val : ℝ))).2) →
            qB = ((crossCell (boxCross5 f bx₁ b).2.1).1 +
                  (applyRot (-(boxCross5 f bx₁ b).2.2) (X - ((bx₁.val : ℝ) - 1), Y - (b.val : ℝ))).1,
                  (crossCell (boxCross5 f bx₁ b).2.1).2 +
                  (applyRot (-(boxCross5 f bx₁ b).2.2) (X - ((bx₁.val : ℝ) - 1), Y - (b.val : ℝ))).2) →
            kA = kB ∧ qA = qB := by
        intro a b hab qA qB kA kB hqA hkA hkB hya0 hya1 hyb0 hyb1 hncA hqAeq hqBeq
        have ha2 : a.val < 2 := by omega
        have haeq : a = ⟨a.val, by omega⟩ := rfl
        have hbeq : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab.symm
        have hY : Y = (a.val : ℝ) + 1 := by
          have : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
          linarith
        set z := X - ((bx₁.val : ℝ) - 1)
        have hz0 : 0 < z := lt_of_le_of_ne (by linarith) (fun h => hncA ⟨Or.inl h.symm, Or.inr (by linarith)⟩)
        have hz1 : z < 1 := lt_of_le_of_ne (by linarith) (fun h => hncA ⟨Or.inr h, Or.inr (by linarith)⟩)
        have hYa : Y - (a.val : ℝ) = 1 := by linarith
        have hYb : Y - (b.val : ℝ) = 0 := by
          have : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
          linarith
        rw [hYa] at hqAeq
        rw [hYb] at hqBeq
        have hqA' : qA = ((crossCell (boxCross5 f bx₁ a).2.1).1 +
            (applyRot (-(boxCross5 f bx₁ a).2.2) (sidePt 2 z)).1,
            (crossCell (boxCross5 f bx₁ a).2.1).2 +
            (applyRot (-(boxCross5 f bx₁ a).2.2) (sidePt 2 z)).2) := hqAeq
        have hqB' : qB = ((crossCell (boxCross5 f bx₁ b).2.1).1 +
            (applyRot (-(boxCross5 f bx₁ b).2.2) (sidePt 3 z)).1,
            (crossCell (boxCross5 f bx₁ b).2.1).2 +
            (applyRot (-(boxCross5 f bx₁ b).2.2) (sidePt 3 z)).2) := hqBeq
        have hint : sideInInt (boxCross5 f bx₁ a).2.1 (boxCross5 f bx₁ a).2.2 2 = true :=
          sideInInt_of_mem_interior _ _ 2 hz0 hz1 (hqA' ▸ hqA)
        have hcompat := adj_horiz_compat f bx₁ ⟨a.val, ha2⟩
        dsimp only at hcompat
        rw [← haeq, ← hbeq] at hcompat
        rcases hcompat hint with ⟨hkeq, htup⟩
        refine ⟨hkA.symm.trans (hkeq.trans hkB), ?_⟩
        rw [hqA', hqB', sideEdgeTuple_spec, sideEdgeTuple_spec, htup]
      have hdiff : by₁.val + 1 = by₂.val ∨ by₂.val + 1 = by₁.val := by
        have h1 : by₁.val ≠ by₂.val := Fin.val_ne_of_ne hby
        have h2 : ¬ (by₁.val + 2 ≤ by₂.val) := by
          intro h
          have h' : (by₁.val : ℝ) + 2 ≤ by₂.val := by exact_mod_cast h
          linarith
        have h3 : ¬ (by₂.val + 2 ≤ by₁.val) := by
          intro h
          have h' : (by₂.val : ℝ) + 2 ≤ by₁.val := by exact_mod_cast h
          linarith
        omega
      rcases hdiff with h | h
      · exact hadj by₁ by₂ h q₁ q₂ k₁ k₂ hq₁ hk₁ hk₂ hy₁0 hy₁1 hy₂0 hy₂1 hnc₁ hq₁eq hq₂eq
      · have res := hadj by₂ by₁ h q₂ q₁ k₂ k₁ hq₂ hk₂ hk₁ hy₂0 hy₂1 hy₁0 hy₁1 hnc₂ hq₂eq hq₁eq
        exact ⟨res.1.symm, res.2.symm⟩
  · -- Vertical adjacent boxes: bx₁ ≠ bx₂, so by₁ = by₂
    have hby : by₁ = by₂ := by
      by_contra hne; exact hnotboth ⟨hbx, hne⟩
    subst hby
    have hadj : ∀ (a b : Fin 3), a.val + 1 = b.val →
        ∀ (qA qB : ℝ × ℝ) (kA kB : Fin 5),
          qA ∈ interior LatinCross →
          (boxCross5 f a by₁).1 = kA → (boxCross5 f b by₁).1 = kB →
          (a.val : ℝ) - 1 ≤ X → X ≤ (a.val : ℝ) →
          (b.val : ℝ) - 1 ≤ X → X ≤ (b.val : ℝ) →
          ¬ ((X - ((a.val : ℝ) - 1) = 0 ∨ X - ((a.val : ℝ) - 1) = 1) ∧
             (Y - (by₁.val : ℝ) = 0 ∨ Y - (by₁.val : ℝ) = 1)) →
          qA = ((crossCell (boxCross5 f a by₁).2.1).1 +
                (applyRot (-(boxCross5 f a by₁).2.2) (X - ((a.val : ℝ) - 1), Y - (by₁.val : ℝ))).1,
                (crossCell (boxCross5 f a by₁).2.1).2 +
                (applyRot (-(boxCross5 f a by₁).2.2) (X - ((a.val : ℝ) - 1), Y - (by₁.val : ℝ))).2) →
          qB = ((crossCell (boxCross5 f b by₁).2.1).1 +
                (applyRot (-(boxCross5 f b by₁).2.2) (X - ((b.val : ℝ) - 1), Y - (by₁.val : ℝ))).1,
                (crossCell (boxCross5 f b by₁).2.1).2 +
                (applyRot (-(boxCross5 f b by₁).2.2) (X - ((b.val : ℝ) - 1), Y - (by₁.val : ℝ))).2) →
          kA = kB ∧ qA = qB := by
      intro a b hab qA qB kA kB hqA hkA hkB hxa0 hxa1 hxb0 hxb1 hncA hqAeq hqBeq
      have ha2 : a.val < 2 := by omega
      have haeq : a = ⟨a.val, by omega⟩ := rfl
      have hbeq : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab.symm
      have hX : X = (a.val : ℝ) := by
        have : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
        linarith
      set z := Y - (by₁.val : ℝ)
      have hz0 : 0 < z := lt_of_le_of_ne (by linarith) (fun h => hncA ⟨Or.inr (by linarith), Or.inl h.symm⟩)
      have hz1 : z < 1 := lt_of_le_of_ne (by linarith) (fun h => hncA ⟨Or.inr (by linarith), Or.inr h⟩)
      have hXa : X - ((a.val : ℝ) - 1) = 1 := by linarith
      have hXb : X - ((b.val : ℝ) - 1) = 0 := by
        have : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
        linarith
      rw [hXa] at hqAeq
      rw [hXb] at hqBeq
      have hqA' : qA = ((crossCell (boxCross5 f a by₁).2.1).1 +
          (applyRot (-(boxCross5 f a by₁).2.2) (sidePt 0 z)).1,
          (crossCell (boxCross5 f a by₁).2.1).2 +
          (applyRot (-(boxCross5 f a by₁).2.2) (sidePt 0 z)).2) := hqAeq
      have hqB' : qB = ((crossCell (boxCross5 f b by₁).2.1).1 +
          (applyRot (-(boxCross5 f b by₁).2.2) (sidePt 1 z)).1,
          (crossCell (boxCross5 f b by₁).2.1).2 +
          (applyRot (-(boxCross5 f b by₁).2.2) (sidePt 1 z)).2) := hqBeq
      have hint : sideInInt (boxCross5 f a by₁).2.1 (boxCross5 f a by₁).2.2 0 = true :=
        sideInInt_of_mem_interior _ _ 0 hz0 hz1 (hqA' ▸ hqA)
      have hcompat := adj_vert_compat f ⟨a.val, ha2⟩ by₁
      dsimp only at hcompat
      rw [← haeq, ← hbeq] at hcompat
      rcases hcompat hint with ⟨hkeq, htup⟩
      refine ⟨hkA.symm.trans (hkeq.trans hkB), ?_⟩
      rw [hqA', hqB', sideEdgeTuple_spec, sideEdgeTuple_spec, htup]
    have hdiff : bx₁.val + 1 = bx₂.val ∨ bx₂.val + 1 = bx₁.val := by
      have h1 : bx₁.val ≠ bx₂.val := Fin.val_ne_of_ne hbx
      have h2 : ¬ (bx₁.val + 2 ≤ bx₂.val) := by
        intro h
        have h' : (bx₁.val : ℝ) + 2 ≤ bx₂.val := by exact_mod_cast h
        linarith
      have h3 : ¬ (bx₂.val + 2 ≤ bx₁.val) := by
        intro h
        have h' : (bx₂.val : ℝ) + 2 ≤ bx₁.val := by exact_mod_cast h
        linarith
      omega
    rcases hdiff with h | h
    · exact hadj bx₁ bx₂ h q₁ q₂ k₁ k₂ hq₁ hk₁ hk₂ hx₁0 hx₁1 hx₂0 hx₂1 hnc₁ hq₁eq hq₂eq
    · have res := hadj bx₂ bx₁ h q₂ q₁ k₂ k₁ hq₂ hk₂ hk₁ hx₂0 hx₂1 hx₁0 hx₁1 hnc₂ hq₂eq hq₁eq
      exact ⟨res.1.symm, res.2.symm⟩

end OMA.P_mo_492841

theorem OMA.solution : type_of% @OMA.S_mo_492841.main := by
  exact ⟨OMA.P_mo_492841.isConnected_interior_latinCross,
    OMA.P_mo_492841.hasLatinCrossPartition_4,
    OMA.P_mo_492841.hasLatinCrossPartition_5⟩
