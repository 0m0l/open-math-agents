import OMAReductions.R_arxiv_2606_22614_R2
import Mathlib

-- Step proof arxiv-2606.22614.R2.H1: Canonical Core Expansion Bijection
-- Credit: @sshg-oss

namespace OMA.P_arxiv_2606_22614_R2_H1

open scoped BigOperators

/-! ### 1. 与 R2 保持定义完全一致的基础对象及 ZMod 3 局部引理 -/

private def adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

private def isExtremum {m n : ℕ} (color : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) : Prop :=
  ∀ v w, adjacent u v → adjacent u w → color v = color w

private noncomputable def extremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u =>
    ∀ v w, adjacent u v → adjacent u w → color v = color w).card

private noncomputable def degreeCount (d m n : ℕ) : ℕ :=
  Nat.card {color : Fin m × Fin n → ZMod 3 //
    (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
    (∀ u v, adjacent u v → color u ≠ color v) ∧ extremumCount color = d}

private def isCore {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧
  (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
  (∀ u v, adjacent u v → color u ≠ color v) ∧
  (∀ i : Fin m, 0 < i.val → i.val + 1 < m → ∃ j : Fin n, isExtremum color (i, j)) ∧
  (∀ j : Fin n, 0 < j.val → j.val + 1 < n → ∃ i : Fin m, isExtremum color (i, j))

private noncomputable def unifRowGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (m - 1) =>
    ∀ c₁ c₂ : Fin n,
      color (⟨i.val + 1, by omega⟩, c₁) - color (⟨i.val, by omega⟩, c₁) =
      color (⟨i.val + 1, by omega⟩, c₂) - color (⟨i.val, by omega⟩, c₂)).card

private noncomputable def unifColGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n - 1) =>
    ∀ r₁ r₂ : Fin m,
      color (r₁, ⟨j.val + 1, by omega⟩) - color (r₁, ⟨j.val, by omega⟩) =
      color (r₂, ⟨j.val + 1, by omega⟩) - color (r₂, ⟨j.val, by omega⟩)).card

private noncomputable def coreCount (d w₁ w₂ gR gC : ℕ) : ℕ :=
  Nat.card {color : Fin w₁ × Fin w₂ → ZMod 3 //
    isCore color ∧ extremumCount color = d ∧
    unifRowGaps color = gR ∧ unifColGaps color = gC}

private def gapMult (w g m : ℕ) : ℕ :=
  match g with
  | 0 => if m = w then 1 else 0
  | k + 1 => if w ≤ m then Nat.choose (m - w + k) k else 0

private def IsProper {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Prop :=
  ∀ u v, adjacent u v → c u ≠ c v

private def IsAnchored {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Prop :=
  ∀ u, u.1.val = 0 → u.2.val = 0 → c u = 0

private def HasNoInertRows {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Prop :=
  ∀ i : Fin m, 0 < i.val → i.val + 1 < m → ∃ j : Fin n, isExtremum c (i, j)

private def HasNoInertCols {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Prop :=
  ∀ j : Fin n, 0 < j.val → j.val + 1 < n → ∃ i : Fin m, isExtremum c (i, j)

private def isUnifColGap {m n : ℕ} (c : Fin m × Fin n → ZMod 3) (j : Fin (n - 1)) : Prop :=
  ∀ r₁ r₂ : Fin m,
    c (r₁, ⟨j.val + 1, by omega⟩) - c (r₁, ⟨j.val, by omega⟩) =
    c (r₂, ⟨j.val + 1, by omega⟩) - c (r₂, ⟨j.val, by omega⟩)

private def isUnifRowGap {m n : ℕ} (c : Fin m × Fin n → ZMod 3) (i : Fin (m - 1)) : Prop :=
  ∀ c₁ c₂ : Fin n,
    c (⟨i.val + 1, by omega⟩, c₁) - c (⟨i.val, by omega⟩, c₁) =
    c (⟨i.val + 1, by omega⟩, c₂) - c (⟨i.val, by omega⟩, c₂)

/-- ZMod 3 中非零元的相反数不等于自身。 -/
private lemma zmod3_neg_ne_self {x : ZMod 3} (h : x ≠ 0) : -x ≠ x := by
  have hdec : ∀ x : ZMod 3, x ≠ 0 → -x ≠ x := by decide
  exact hdec x h

/-- ZMod 3 中三个两两不同的元素必成等差步长。 -/
private lemma zmod3_three_diff_eq {a b c : ZMod 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : c - b = b - a := by
  have hdec : ∀ a b c : ZMod 3, a ≠ b ∧ b ≠ c ∧ a ≠ c → c - b = b - a := by decide
  exact hdec a b c ⟨hab, hbc, hac⟩

/-- ZMod 3 中 2×2 合法方格强制对角色。 -/
private lemma zmod3_tri_force {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    d = a := by
  have hdec : ∀ a b c d : ZMod 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d → d = a := by decide
  exact hdec a b c d ⟨hab, hac, hbc, hbd, hcd⟩

/-- ZMod 3 错排刚性：两相邻行上三个横邻均两两异色时，两行的横向步长必然相同！ -/
private lemma zmod3_derangement_const {a₁ b₁ e₁ a₂ b₂ e₂ : ZMod 3}
    (h1 : a₁ ≠ b₁) (h2 : b₁ ≠ e₁) (h3 : a₁ ≠ e₁)
    (h4 : a₂ ≠ b₂) (h5 : b₂ ≠ e₂) (h6 : a₂ ≠ e₂)
    (h7 : a₁ ≠ a₂) (h8 : b₁ ≠ b₂) (h9 : e₁ ≠ e₂) :
    b₂ - a₂ = b₁ - a₁ := by
  -- 平移减去 a₁ 后仅剩 5 个 ZMod 3 变量，243 种情形瞬间由 decide 证毕
  have hdec : ∀ x y u v w : ZMod 3,
      0 ≠ x ∧ x ≠ y ∧ 0 ≠ y ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ 0 ≠ u ∧ x ≠ v ∧ y ≠ w →
      v - u = x := by decide
  have h0 := hdec (b₁ - a₁) (e₁ - a₁) (a₂ - a₁) (b₂ - a₁) (e₂ - a₁)
    ⟨by intro h; exact h1 (sub_eq_zero.mp h.symm).symm,
     by intro h; exact h2 (sub_left_inj.mp h),
     by intro h; exact h3 (sub_eq_zero.mp h.symm).symm,
     by intro h; exact h4 (sub_left_inj.mp h),
     by intro h; exact h5 (sub_left_inj.mp h),
     by intro h; exact h6 (sub_left_inj.mp h),
     by intro h; exact h7 (sub_eq_zero.mp h.symm).symm,
     by intro h; exact h8 (sub_left_inj.mp h),
     by intro h; exact h9 (sub_left_inj.mp h)⟩
  simpa [sub_sub_sub_cancel_right] using h0

/-! ### 2. 邻接关系、转置、行翻转与边界极值存在性 -/

private lemma adj_symm {m n : ℕ} {u v : Fin m × Fin n} (h : adjacent u v) : adjacent v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h2.symm, Or.inr h1⟩
  · exact Or.inr ⟨h2.symm, Or.inl h1⟩

private lemma adj_right {m n : ℕ} (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    adjacent (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

private lemma adj_left {m n : ℕ} (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    adjacent (i, ⟨j + 1, hj⟩) (i, ⟨j, by omega⟩) :=
  Or.inl ⟨rfl, Or.inr rfl⟩

private lemma adj_down {m n : ℕ} {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    adjacent (⟨i, by omega⟩, j) (⟨i + 1, hi⟩, j) :=
  Or.inr ⟨rfl, Or.inl rfl⟩

private lemma adj_up {m n : ℕ} {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    adjacent (⟨i + 1, hi⟩, j) (⟨i, by omega⟩, j) :=
  Or.inr ⟨rfl, Or.inr rfl⟩

private lemma proper_horiz {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    c (i, ⟨j, by omega⟩) ≠ c (i, ⟨j + 1, hj⟩) :=
  hc _ _ (adj_right i hj)

private lemma proper_vert {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    c (⟨i, by omega⟩, j) ≠ c (⟨i + 1, hi⟩, j) :=
  hc _ _ (adj_down hi j)

private def transposeColor {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Fin n × Fin m → ZMod 3 :=
  fun u => c (u.2, u.1)

private def flipRowColor {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Fin m × Fin n → ZMod 3 :=
  fun u => c (u.1.rev, u.2)

private lemma adjacent_swap_iff {m n : ℕ} (u v : Fin n × Fin m) :
    adjacent u v ↔ adjacent (u.2, u.1) (v.2, v.1) := by
  simp [adjacent, or_comm]

private lemma adjacent_flipRow_iff {m n : ℕ} (u v : Fin m × Fin n) :
    adjacent u v ↔ adjacent (u.1.rev, u.2) (v.1.rev, v.2) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h2, h1 | h1⟩)
    · exact Or.inl ⟨congrArg Fin.rev h1, h2⟩
    · refine Or.inr ⟨h2, Or.inr ?_⟩
      simp only [Fin.val_rev]; omega
    · refine Or.inr ⟨h2, Or.inl ?_⟩
      simp only [Fin.val_rev]; omega
  · rintro (⟨h1, h2⟩ | ⟨h2, h1 | h1⟩)
    · exact Or.inl ⟨Fin.rev_injective h1, h2⟩
    · refine Or.inr ⟨h2, Or.inr ?_⟩
      simp only [Fin.val_rev] at h1; omega
    · refine Or.inr ⟨h2, Or.inl ?_⟩
      simp only [Fin.val_rev] at h1; omega

private lemma isProper_transpose {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    IsProper (transposeColor c) := fun _ _ h => hc _ _ ((adjacent_swap_iff _ _).mp h)

private lemma isProper_flipRow {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    IsProper (flipRowColor c) := fun _ _ h => hc _ _ ((adjacent_flipRow_iff _ _).mp h)

private lemma isAnchored_transpose_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    IsAnchored (transposeColor c) ↔ IsAnchored c := by
  constructor
  · intro h u h1 h2; exact h (u.2, u.1) h2 h1
  · intro h u h1 h2; exact h (u.2, u.1) h2 h1

private lemma isExtremum_transpose_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) (u : Fin n × Fin m) :
    isExtremum (transposeColor c) u ↔ isExtremum c (u.2, u.1) := by
  constructor
  · intro h v w hv hw
    exact h (v.2, v.1) (w.2, w.1) ((adjacent_swap_iff _ _).mpr hv) ((adjacent_swap_iff _ _).mpr hw)
  · intro h v w hv hw
    exact h (v.2, v.1) (w.2, w.1) ((adjacent_swap_iff _ _).mp hv) ((adjacent_swap_iff _ _).mp hw)

private lemma isExtremum_flipRow_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) :
    isExtremum (flipRowColor c) u ↔ isExtremum c (u.1.rev, u.2) := by
  constructor
  · intro h v w hv hw
    have hv' : adjacent u (v.1.rev, v.2) := by rw [adjacent_flipRow_iff]; simpa using hv
    have hw' : adjacent u (w.1.rev, w.2) := by rw [adjacent_flipRow_iff]; simpa using hw
    simpa [flipRowColor] using h (v.1.rev, v.2) (w.1.rev, w.2) hv' hw'
  · intro h v w hv hw
    exact h (v.1.rev, v.2) (w.1.rev, w.2) ((adjacent_flipRow_iff _ _).mp hv) ((adjacent_flipRow_iff _ _).mp hw)

private lemma extremumCount_transpose {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    extremumCount (transposeColor c) = extremumCount c := by
  classical
  unfold extremumCount
  refine Finset.card_bij (fun u _ => (u.2, u.1)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (isExtremum_transpose_iff c u).mp hu.2⟩
  · intro _ _ _ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨(v.2, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (isExtremum_transpose_iff c (v.2, v.1)).mpr hv.2

private lemma unifRowGaps_transpose {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    unifRowGaps (transposeColor c) = unifColGaps c := by
  classical
  rfl

private lemma unifColGaps_transpose {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    unifColGaps (transposeColor c) = unifRowGaps c := by
  classical
  rfl

private lemma hasNoInertRows_transpose_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    HasNoInertRows (transposeColor c) ↔ HasNoInertCols c := by
  constructor
  · intro h j hj1 hj2
    obtain ⟨i, hi⟩ := h j hj1 hj2
    exact ⟨i, (isExtremum_transpose_iff c (j, i)).mp hi⟩
  · intro h j hj1 hj2
    obtain ⟨i, hi⟩ := h j hj1 hj2
    exact ⟨i, (isExtremum_transpose_iff c (j, i)).mpr hi⟩

private lemma hasNoInertCols_transpose_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    HasNoInertCols (transposeColor c) ↔ HasNoInertRows c := by
  constructor
  · intro h i hi1 hi2
    obtain ⟨j, hj⟩ := h i hi1 hi2
    exact ⟨j, (isExtremum_transpose_iff c (j, i)).mp hj⟩
  · intro h i hi1 hi2
    obtain ⟨j, hj⟩ := h i hi1 hi2
    exact ⟨j, (isExtremum_transpose_iff c (j, i)).mpr hj⟩

private lemma isExtremum_two_nbrs {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    {u v₁ v₂ : Fin m × Fin n} (hv₁ : adjacent u v₁) (hv₂ : adjacent u v₂)
    (hall : ∀ w, adjacent u w → w = v₁ ∨ w = v₂) :
    isExtremum c u ↔ c v₁ = c v₂ := by
  constructor
  · intro h; exact h v₁ v₂ hv₁ hv₂
  · intro heq w₁ w₂ hw₁ hw₂
    rcases hall w₁ hw₁ with rfl | rfl <;> rcases hall w₂ hw₂ with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl

private lemma isExtremum_three_nbrs {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    {u v₁ v₂ v₃ : Fin m × Fin n}
    (hv₁ : adjacent u v₁) (hv₂ : adjacent u v₂) (hv₃ : adjacent u v₃)
    (hall : ∀ w, adjacent u w → w = v₁ ∨ w = v₂ ∨ w = v₃) :
    isExtremum c u ↔ (c v₁ = c v₃ ∧ c v₂ = c v₃) := by
  constructor
  · intro h; exact ⟨h v₁ v₃ hv₁ hv₃, h v₂ v₃ hv₂ hv₃⟩
  · rintro ⟨h13, h23⟩ w₁ w₂ hw₁ hw₂
    have hf : ∀ w, adjacent u w → c w = c v₃ := by
      intro w hw
      rcases hall w hw with rfl | rfl | rfl
      · exact h13
      · exact h23
      · rfl
    rw [hf w₁ hw₁, hf w₂ hw₂]

/-- 顶行必然至少包含一个极值点。 -/
private lemma top_row_has_ext {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∃ j : Fin n, isExtremum c (⟨0, by omega⟩, j) := by
  by_contra hno
  push Not at hno
  have h00_ne : c (⟨0, by omega⟩, ⟨1, by omega⟩) ≠ c (⟨1, by omega⟩, ⟨0, by omega⟩) := by
    intro heq
    apply hno ⟨0, by omega⟩
    refine (isExtremum_two_nbrs c (adj_right ⟨0, by omega⟩ (by omega))
      (adj_down (by omega) ⟨0, by omega⟩) ?_).mpr heq
    intro w hw
    rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega)))
    · dsimp at h2; omega
    · exact Or.inr (Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm)
    · dsimp at h1; omega
  have hind : ∀ j : ℕ, (hj : j + 1 < n) →
      c (⟨1, by omega⟩, ⟨j + 1, hj⟩) = c (⟨0, by omega⟩, ⟨j, by omega⟩) ∧
      c (⟨0, by omega⟩, ⟨j + 1, hj⟩) ≠ c (⟨1, by omega⟩, ⟨j, by omega⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, h00_ne⟩
      exact zmod3_tri_force
        (proper_horiz hc ⟨0, by omega⟩ hj)
        (proper_vert hc (by omega) ⟨0, by omega⟩)
        h00_ne
        (proper_vert hc (by omega) ⟨1, hj⟩)
        (proper_horiz hc ⟨1, by omega⟩ hj)
    | succ k ih =>
      intro hj
      obtain ⟨hprev_eq, _⟩ := ih (by omega)
      have hne_lr : c (⟨0, by omega⟩, ⟨k + 2, hj⟩) ≠ c (⟨0, by omega⟩, ⟨k, by omega⟩) := by
        intro heq
        apply hno ⟨k + 1, by omega⟩
        refine (isExtremum_three_nbrs c
          (adj_left ⟨0, by omega⟩ (show k + 1 < n by omega))
          (adj_right ⟨0, by omega⟩ hj)
          (adj_down (by omega) ⟨k + 1, by omega⟩) ?_).mpr ⟨hprev_eq.symm, heq.trans hprev_eq.symm⟩
        intro w hw
        rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · exact Or.inr (Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))))
        · exact Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega)))
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm))
        · dsimp at h1; omega
      have hne_diag : c (⟨0, by omega⟩, ⟨k + 2, hj⟩) ≠ c (⟨1, by omega⟩, ⟨k + 1, by omega⟩) := by
        rw [hprev_eq]; exact hne_lr
      refine ⟨?_, hne_diag⟩
      exact zmod3_tri_force
        (proper_horiz hc ⟨0, by omega⟩ hj)
        (proper_vert hc (by omega) ⟨k + 1, by omega⟩)
        hne_diag
        (proper_vert hc (by omega) ⟨k + 2, hj⟩)
        (proper_horiz hc ⟨1, by omega⟩ hj)
  obtain ⟨hlast, _⟩ := hind (n - 2) (by omega)
  have hlast' : c (⟨0, by omega⟩, ⟨n - 2, by omega⟩) = c (⟨1, by omega⟩, ⟨n - 1, by omega⟩) := by
    have hfin : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by show n - 2 + 1 = n - 1; omega)
    rw [hfin] at hlast
    exact hlast.symm
  apply hno ⟨n - 1, by omega⟩
  have hadjL : adjacent ((⟨0, by omega⟩ : Fin m), (⟨n - 1, by omega⟩ : Fin n))
      ((⟨0, by omega⟩ : Fin m), (⟨n - 2, by omega⟩ : Fin n)) :=
    Or.inl ⟨rfl, Or.inr (by show n - 2 + 1 = n - 1; omega)⟩
  refine (isExtremum_two_nbrs c hadjL (adj_down (by omega) ⟨n - 1, by omega⟩) ?_).mpr hlast'
  intro w hw
  rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · dsimp at h2; omega
  · exact Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega)))
  · exact Or.inr (Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm)
  · dsimp at h1; omega

private lemma bot_row_has_ext {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∃ j : Fin n, isExtremum c (⟨m - 1, by omega⟩, j) := by
  obtain ⟨j, hj⟩ := top_row_has_ext hm hn (isProper_flipRow hc)
  refine ⟨j, ?_⟩
  rw [isExtremum_flipRow_iff] at hj
  convert hj using 2
  ext; simp [Fin.val_rev]

private lemma left_col_has_ext {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∃ i : Fin m, isExtremum c (i, ⟨0, by omega⟩) := by
  obtain ⟨i, hi⟩ := top_row_has_ext hn hm (isProper_transpose hc)
  exact ⟨i, (isExtremum_transpose_iff c _).mp hi⟩

private lemma right_col_has_ext {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∃ i : Fin m, isExtremum c (i, ⟨n - 1, by omega⟩) := by
  obtain ⟨i, hi⟩ := bot_row_has_ext hn hm (isProper_transpose hc)
  exact ⟨i, (isExtremum_transpose_iff c _).mp hi⟩

/-! ### 3. 惰性内列刚性定理 -/

/-- 向下传播矛盾：若在某行 i₀ 处左右邻居同色且下邻与左右邻居异色，
    且内部列 j 在所有行上均无极值，则在底行导出极值矛盾。 -/
private lemma inert_col_down_contra {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    {j : ℕ} (hj0 : 0 < j) (hjn : j + 1 < n)
    (hinert : ∀ i : Fin m, ¬ isExtremum c (i, ⟨j, by omega⟩))
    {i₀ : ℕ} (hi₀ : i₀ + 1 < m)
    (heq₀ : c (⟨i₀, by omega⟩, ⟨j - 1, by omega⟩) = c (⟨i₀, by omega⟩, ⟨j + 1, hjn⟩))
    (hne₀ : c (⟨i₀ + 1, hi₀⟩, ⟨j, by omega⟩) ≠ c (⟨i₀, by omega⟩, ⟨j - 1, by omega⟩)) :
    False := by
  -- 向下归纳证明：对所有 k（i₀ + k + 1 < m），下一行的左右邻都等于当前中心色
  have hstep : ∀ k : ℕ, (hk : i₀ + k + 1 < m) →
      c (⟨i₀ + k + 1, hk⟩, ⟨j - 1, by omega⟩) = c (⟨i₀ + k, by omega⟩, ⟨j, by omega⟩) ∧
      c (⟨i₀ + k + 1, hk⟩, ⟨j + 1, hjn⟩) = c (⟨i₀ + k, by omega⟩, ⟨j, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hL : c (⟨i₀ + 1, hk⟩, ⟨j - 1, by omega⟩) = c (⟨i₀, by omega⟩, ⟨j, by omega⟩) := by
        have hph := proper_horiz hc ⟨i₀, by omega⟩ (show j - 1 + 1 < n by omega)
        have hfin : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (by show j - 1 + 1 = j; omega)
        rw [hfin] at hph
        have hph2 := proper_horiz hc ⟨i₀ + 1, hk⟩ (show j - 1 + 1 < n by omega)
        rw [hfin] at hph2
        exact zmod3_tri_force hph.symm
          (proper_vert hc hk ⟨j, by omega⟩)
          hne₀.symm
          (proper_vert hc hk ⟨j - 1, by omega⟩)
          hph2.symm
      have hR : c (⟨i₀ + 1, hk⟩, ⟨j + 1, hjn⟩) = c (⟨i₀, by omega⟩, ⟨j, by omega⟩) := by
        exact zmod3_tri_force
          (proper_horiz hc ⟨i₀, by omega⟩ hjn)
          (proper_vert hc hk ⟨j, by omega⟩)
          (by rw [← heq₀]; exact hne₀.symm)
          (proper_vert hc hk ⟨j + 1, hjn⟩)
          (proper_horiz hc ⟨i₀ + 1, hk⟩ hjn)
      exact ⟨hL, hR⟩
    | succ k ih =>
      intro hk
      obtain ⟨hprevL, hprevR⟩ := ih (by omega)
      -- 在 (i₀ + k + 1, j) 处：上邻、左邻、右邻全同色，由非极值得下邻异色！
      have hdown_ne : c (⟨i₀ + k + 2, hk⟩, ⟨j, by omega⟩) ≠
          c (⟨i₀ + k, by omega⟩, ⟨j, by omega⟩) := by
        intro heqD
        apply hinert ⟨i₀ + k + 1, by omega⟩
        intro v w hv hw
        have hf : ∀ u, adjacent ((⟨i₀ + k + 1, by omega⟩ : Fin m), (⟨j, by omega⟩ : Fin n)) u →
            c u = c (⟨i₀ + k, by omega⟩, ⟨j, by omega⟩) := by
          intro u hu
          rcases hu with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · have hu_eq : u = (⟨i₀ + k + 1, by omega⟩, ⟨j + 1, hjn⟩) :=
              Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
            rw [hu_eq]; exact hprevR
          · have hu_eq : u = (⟨i₀ + k + 1, by omega⟩, ⟨j - 1, by omega⟩) :=
              Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
            rw [hu_eq]; exact hprevL
          · have hu_eq : u = (⟨i₀ + k + 2, hk⟩, ⟨j, by omega⟩) :=
              Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
            rw [hu_eq]; exact heqD
          · have hu_eq : u = (⟨i₀ + k, by omega⟩, ⟨j, by omega⟩) :=
              Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
            rw [hu_eq]
        rw [hf v hv, hf w hw]
      have hL : c (⟨i₀ + (k + 1) + 1, hk⟩, ⟨j - 1, by omega⟩) =
          c (⟨i₀ + (k + 1), by omega⟩, ⟨j, by omega⟩) := by
        have hph := proper_horiz hc ⟨i₀ + k + 1, by omega⟩ (show j - 1 + 1 < n by omega)
        have hfin : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (by show j - 1 + 1 = j; omega)
        rw [hfin] at hph
        have hph2 := proper_horiz hc ⟨i₀ + k + 2, hk⟩ (show j - 1 + 1 < n by omega)
        rw [hfin] at hph2
        exact zmod3_tri_force hph.symm
          (proper_vert hc hk ⟨j, by omega⟩)
          (by rw [hprevL]; exact hdown_ne.symm)
          (proper_vert hc hk ⟨j - 1, by omega⟩)
          hph2.symm
      have hR : c (⟨i₀ + (k + 1) + 1, hk⟩, ⟨j + 1, hjn⟩) =
          c (⟨i₀ + (k + 1), by omega⟩, ⟨j, by omega⟩) := by
        exact zmod3_tri_force
          (proper_horiz hc ⟨i₀ + k + 1, by omega⟩ hjn)
          (proper_vert hc hk ⟨j, by omega⟩)
          (by rw [hprevR]; exact hdown_ne.symm)
          (proper_vert hc hk ⟨j + 1, hjn⟩)
          (proper_horiz hc ⟨i₀ + k + 2, hk⟩ hjn)
      exact ⟨hL, hR⟩
  -- 在底行 m - 1 处，上邻、左邻、右邻全同色，导出极值矛盾！
  obtain ⟨hbotL, hbotR⟩ := hstep (m - 1 - i₀ - 1) (by omega)
  apply hinert ⟨m - 1, by omega⟩
  intro v w hv hw
  have hfin1 : (⟨i₀ + (m - 1 - i₀ - 1) + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by show i₀ + (m - 1 - i₀ - 1) + 1 = m - 1; omega)
  have hfin0 : (⟨i₀ + (m - 1 - i₀ - 1), by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
    Fin.ext (by show i₀ + (m - 1 - i₀ - 1) = m - 2; omega)
  rw [hfin1, hfin0] at hbotL hbotR
  have hf : ∀ u, adjacent ((⟨m - 1, by omega⟩ : Fin m), (⟨j, by omega⟩ : Fin n)) u →
      c u = c (⟨m - 2, by omega⟩, ⟨j, by omega⟩) := by
    intro u hu
    rcases hu with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have hu_eq : u = (⟨m - 1, by omega⟩, ⟨j + 1, hjn⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      rw [hu_eq]; exact hbotR
    · have hu_eq : u = (⟨m - 1, by omega⟩, ⟨j - 1, by omega⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      rw [hu_eq]; exact hbotL
    · dsimp at h1; omega
    · have hu_eq : u = (⟨m - 2, by omega⟩, ⟨j, by omega⟩) :=
        Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
      rw [hu_eq]
  rw [hf v hv, hf w hw]

/-- 惰性内列上任意一行的左右邻居必然异色。 -/
private lemma inert_col_lr_ne {m n : ℕ} (_hm : 2 ≤ m) {c : Fin m × Fin n → ZMod 3}
    (hc : IsProper c) {j : ℕ} (hj0 : 0 < j) (hjn : j + 1 < n)
    (hinert : ∀ i : Fin m, ¬ isExtremum c (i, ⟨j, by omega⟩)) (i : Fin m) :
    c (i, ⟨j - 1, by omega⟩) ≠ c (i, ⟨j + 1, hjn⟩) := by
  intro heq
  -- 若存在下邻且下邻与左邻异色，直接向下矛盾
  by_cases hdown : ∃ h : i.val + 1 < m, c (⟨i.val + 1, h⟩, ⟨j, by omega⟩) ≠ c (i, ⟨j - 1, by omega⟩)
  · obtain ⟨hi, hne⟩ := hdown
    exact inert_col_down_contra hc hj0 hjn hinert hi (by simpa [Fin.eta] using heq)
      (by simpa [Fin.eta] using hne)
  · -- 若存在上邻且上邻与左邻异色，行翻转后向下矛盾
    by_cases hup : ∃ h : 0 < i.val, c (⟨i.val - 1, by omega⟩, ⟨j, by omega⟩) ≠ c (i, ⟨j - 1, by omega⟩)
    · obtain ⟨hi, hne⟩ := hup
      have hinert' : ∀ r : Fin m, ¬ isExtremum (flipRowColor c) (r, ⟨j, by omega⟩) := by
        intro r hr
        exact hinert r.rev ((isExtremum_flipRow_iff c (r, ⟨j, by omega⟩)).mp hr)
      have hrev_i : (i.rev).val + 1 < m := by simp [Fin.val_rev]; omega
      have hfin_rev : (⟨(i.rev).val, by omega⟩ : Fin m).rev = i := by
        ext; simp [Fin.val_rev]; omega
      have hfin_rev1 : (⟨(i.rev).val + 1, hrev_i⟩ : Fin m).rev = ⟨i.val - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have h1 : flipRowColor c (⟨(i.rev).val, by omega⟩, ⟨j - 1, by omega⟩) =
          flipRowColor c (⟨(i.rev).val, by omega⟩, ⟨j + 1, hjn⟩) := by
        show c ((⟨(i.rev).val, by omega⟩ : Fin m).rev, ⟨j - 1, by omega⟩) =
          c ((⟨(i.rev).val, by omega⟩ : Fin m).rev, ⟨j + 1, hjn⟩)
        rw [hfin_rev]; exact heq
      have h2 : flipRowColor c (⟨(i.rev).val + 1, hrev_i⟩, ⟨j, by omega⟩) ≠
          flipRowColor c (⟨(i.rev).val, by omega⟩, ⟨j - 1, by omega⟩) := by
        show c ((⟨(i.rev).val + 1, hrev_i⟩ : Fin m).rev, ⟨j, by omega⟩) ≠
          c ((⟨(i.rev).val, by omega⟩ : Fin m).rev, ⟨j - 1, by omega⟩)
        rw [hfin_rev, hfin_rev1]; exact hne
      exact inert_col_down_contra (isProper_flipRow hc) hj0 hjn hinert' hrev_i h1 h2
    · -- 否则所有存在的上下邻均与左右邻同色 => (i, j) 是极值，矛盾！
      apply hinert i
      intro v w hv hw
      have hf : ∀ u, adjacent (i, (⟨j, by omega⟩ : Fin n)) u → c u = c (i, ⟨j - 1, by omega⟩) := by
        intro u hu
        rcases hu with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · have hu_eq : u = (i, ⟨j + 1, hjn⟩) :=
            Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
          rw [hu_eq]; exact heq.symm
        · have hu_eq : u = (i, ⟨j - 1, by omega⟩) :=
            Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
          rw [hu_eq]
        · have hi : i.val + 1 < m := by dsimp at h1; omega
          have hu_eq : u = (⟨i.val + 1, hi⟩, ⟨j, by omega⟩) :=
            Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
          rw [hu_eq]
          by_contra hne
          exact hdown ⟨hi, hne⟩
        · have hi : 0 < i.val := by dsimp at h1; omega
          have hu_eq : u = (⟨i.val - 1, by omega⟩, ⟨j, by omega⟩) :=
            Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
          rw [hu_eq]
          by_contra hne
          exact hup ⟨hi, hne⟩
      rw [hf v hv, hf w hw]

/-- 惰性内列刚性定理：若内部列 j 无任何极值，则左右两个列间隙都是一致的且色差相等！ -/
private lemma inert_col_rigid {m n : ℕ} (hm : 2 ≤ m) {c : Fin m × Fin n → ZMod 3}
    (hc : IsProper c) {j : ℕ} (hj0 : 0 < j) (hjn : j + 1 < n)
    (hinert : ∀ i : Fin m, ¬ isExtremum c (i, ⟨j, by omega⟩)) :
    ∀ i : Fin m,
      c (i, ⟨j, by omega⟩) - c (i, ⟨j - 1, by omega⟩) =
        c (⟨0, by omega⟩, ⟨j, by omega⟩) - c (⟨0, by omega⟩, ⟨j - 1, by omega⟩) ∧
      c (i, ⟨j + 1, hjn⟩) - c (i, ⟨j, by omega⟩) =
        c (⟨0, by omega⟩, ⟨j, by omega⟩) - c (⟨0, by omega⟩, ⟨j - 1, by omega⟩) := by
  have hfin : (⟨j - 1 + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
    Fin.ext (by show j - 1 + 1 = j; omega)
  have hrow_eq : ∀ i : Fin m,
      c (i, ⟨j + 1, hjn⟩) - c (i, ⟨j, by omega⟩) =
      c (i, ⟨j, by omega⟩) - c (i, ⟨j - 1, by omega⟩) := by
    intro i
    have h1 := proper_horiz hc i (show j - 1 + 1 < n by omega)
    rw [hfin] at h1
    exact zmod3_three_diff_eq h1 (proper_horiz hc i hjn) (inert_col_lr_ne hm hc hj0 hjn hinert i)
  have hadj_const : ∀ r : ℕ, (hr : r + 1 < m) →
      c (⟨r + 1, hr⟩, ⟨j, by omega⟩) - c (⟨r + 1, hr⟩, ⟨j - 1, by omega⟩) =
      c (⟨r, by omega⟩, ⟨j, by omega⟩) - c (⟨r, by omega⟩, ⟨j - 1, by omega⟩) := by
    intro r hr
    have h1 := proper_horiz hc ⟨r, by omega⟩ (show j - 1 + 1 < n by omega); rw [hfin] at h1
    have h4 := proper_horiz hc ⟨r + 1, hr⟩ (show j - 1 + 1 < n by omega); rw [hfin] at h4
    exact zmod3_derangement_const h1 (proper_horiz hc ⟨r, by omega⟩ hjn)
      (inert_col_lr_ne hm hc hj0 hjn hinert ⟨r, by omega⟩)
      h4 (proper_horiz hc ⟨r + 1, hr⟩ hjn)
      (inert_col_lr_ne hm hc hj0 hjn hinert ⟨r + 1, hr⟩)
      (proper_vert hc hr ⟨j - 1, by omega⟩)
      (proper_vert hc hr ⟨j, by omega⟩)
      (proper_vert hc hr ⟨j + 1, hjn⟩)
  have hall : ∀ r : ℕ, (hr : r < m) →
      c (⟨r, hr⟩, ⟨j, by omega⟩) - c (⟨r, hr⟩, ⟨j - 1, by omega⟩) =
      c (⟨0, by omega⟩, ⟨j, by omega⟩) - c (⟨0, by omega⟩, ⟨j - 1, by omega⟩) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ k ih =>
      intro hr
      rw [hadj_const k hr, ih (by omega)]
  intro i
  have h1 : c (i, ⟨j, by omega⟩) - c (i, ⟨j - 1, by omega⟩) =
      c (⟨0, by omega⟩, ⟨j, by omega⟩) - c (⟨0, by omega⟩, ⟨j - 1, by omega⟩) := by
    simpa [Fin.eta] using hall i.val i.isLt
  exact ⟨h1, (hrow_eq i).trans h1⟩

/-! ### 4. 弱合成计数引理：Nat.card (弱合成向量) = gapMult -/

/-- 曲棍球棒恒等式：∑_{i=0}^r choose(i + k, k) = choose(r + k + 1, k + 1)。 -/
private lemma sum_choose_hockey (k : ℕ) :
    ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), Nat.choose (i + k) k = Nat.choose (r + k + 1) (k + 1)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, sum_choose_hockey k r]
    have h1 : r + 1 + k + 1 = (r + k + 1) + 1 := by omega
    have h2 : r + 1 + k = r + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (r + k + 1) k, add_comm]

/-- 长度为 k+1、和为 r 的非负整数向量个数为 choose(r + k, k)。 -/
private lemma natCard_comp_fin :
    ∀ (k r : ℕ), Nat.card {f : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), f i = r} = Nat.choose (r + k) k
  | 0, r => by
    have heq : {f : Fin 1 → ℕ // ∑ i : Fin 1, f i = r} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => r, by simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simpa using hf.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq]
    simp
  | k + 1, r => by
    -- 按最后一个分量 f(last) ∈ range (r + 1) 拆分成 Sigma 类型
    let T := Σ j : Fin (r + 1), {g : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), g i = r - j.val}
    have hfinT : ∀ j : Fin (r + 1),
        Finite {g : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), g i = r - j.val} := by
      intro j
      refine Finite.of_injective (fun x => (fun i => (⟨x.1 i, by
        have hle : x.1 i ≤ ∑ t : Fin (k + 1), x.1 t :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩ : Fin (r + 1)))) ?_
      intro x y h
      ext i
      exact congrArg Fin.val (congrFun h i)
    have heq : {f : Fin (k + 2) → ℕ // ∑ i : Fin (k + 2), f i = r} ≃ T :=
      { toFun := fun ⟨f, hf⟩ =>
          have hlast : f (Fin.last (k + 1)) ≤ r := by
            have hle : f (Fin.last (k + 1)) ≤ ∑ i : Fin (k + 2), f i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (k + 1)))
            omega
          ⟨⟨f (Fin.last (k + 1)), by omega⟩,
           ⟨fun i => f i.castSucc, by
             rw [Fin.sum_univ_castSucc] at hf
             dsimp only
             omega⟩⟩
        invFun := fun ⟨j, ⟨g, hg⟩⟩ =>
          ⟨Fin.snoc g j.val, by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro t; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨j, ⟨g, hg⟩⟩ => by
          have hsig : ∀ (j' : Fin (r + 1)) (g' : {g : Fin (k + 1) → ℕ // ∑ i, g i = r - j'.val}),
              j' = j → (∀ i, g'.1 i = g i) → (⟨j', g'⟩ : T) = ⟨j, ⟨g, hg⟩⟩ := by
            rintro _ ⟨g', _⟩ rfl hgf
            congr 1; apply Subtype.ext; funext i; exact hgf i
          exact hsig _ _ (by ext; simp [Fin.snoc_last]) (fun i => by simp [Fin.snoc_castSucc]) }
    rw [Nat.card_congr heq]
    have hcard_sigma : Nat.card T =
        ∑ j : Fin (r + 1), Nat.card {g : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), g i = r - j.val} := by
      let _ : ∀ j : Fin (r + 1), Fintype {g : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), g i = r - j.val} :=
        fun j => Fintype.ofFinite _
      simp [T, Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [hcard_sigma]
    have hsum : (∑ j : Fin (r + 1), Nat.choose (r - j.val + k) k) =
        ∑ i ∈ Finset.range (r + 1), Nat.choose (i + k) k := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Nat.choose (r - j + k) k)]
      refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    calc
      ∑ j : Fin (r + 1), Nat.card {g : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), g i = r - j.val}
          = ∑ j : Fin (r + 1), Nat.choose (r - j.val + k) k :=
            Finset.sum_congr rfl fun j _ => natCard_comp_fin k (r - j.val)
      _ = ∑ i ∈ Finset.range (r + 1), Nat.choose (i + k) k := hsum
      _ = Nat.choose (r + k + 1) (k + 1) := sum_choose_hockey k r

/-- 支集限定在给定间隙集合 S 内的展开向量个数等于 gapMult w S.card n。 -/
private lemma natCard_gapVec (w n : ℕ) (S : Finset (Fin (w - 1))) :
    Nat.card {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ S) ∧ w + ∑ t : Fin (w - 1), b t = n} =
      gapMult w S.card n := by
  classical
  cases hcard : S.card with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    unfold gapMult
    by_cases hnw : n = w
    · subst hnw
      simp only [if_true]
      have heq : {b : Fin (n - 1) → ℕ // (∀ t, 0 < b t → t ∈ (∅ : Finset (Fin (n - 1)))) ∧
          n + ∑ t : Fin (n - 1), b t = n} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => 0, by simp⟩
          left_inv := fun ⟨b, hb1, _⟩ => by
            ext t
            change 0 = b t
            by_contra hne
            exact Finset.notMem_empty t (hb1 t (Nat.pos_of_ne_zero (Ne.symm hne)))
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq]; simp
    · simp only [if_neg hnw]
      have hemp : IsEmpty {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ (∅ : Finset (Fin (w - 1)))) ∧
          w + ∑ t : Fin (w - 1), b t = n} := by
        refine ⟨fun ⟨b, hb1, hb2⟩ => ?_⟩
        have hb0 : ∀ t, b t = 0 := fun t => by
          by_contra hne
          exact Finset.notMem_empty t (hb1 t (Nat.pos_of_ne_zero hne))
        simp [hb0] at hb2
        exact hnw hb2.symm
      let _ : Fintype {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ (∅ : Finset (Fin (w - 1)))) ∧
          w + ∑ t : Fin (w - 1), b t = n} := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  | succ k =>
    unfold gapMult
    by_cases hle : w ≤ n
    · simp only [if_pos hle]
      let emb : Fin (k + 1) ↪o Fin (w - 1) := S.orderEmbOfFin hcard
      have heq : {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ S) ∧ w + ∑ t : Fin (w - 1), b t = n} ≃
          {f : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), f i = n - w} :=
        { toFun := fun ⟨b, hb1, hb2⟩ =>
            ⟨fun i => b (emb i), by
              have hsumS : ∑ t : Fin (w - 1), b t = ∑ t ∈ S, b t := by
                symm
                refine Finset.sum_subset (Finset.subset_univ S) ?_
                intro t _ ht
                by_contra hne
                exact ht (hb1 t (Nat.pos_of_ne_zero hne))
              have hsumEmb : ∑ i : Fin (k + 1), b (emb i) = ∑ t ∈ S, b t := by
                refine Finset.sum_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
                · intro i _; exact Finset.orderEmbOfFin_mem S hcard i
                · intro i₁ _ i₂ _ h; exact emb.injective h
                · intro t ht
                  have hmem : t ∈ Set.range emb := by
                    rw [Finset.range_orderEmbOfFin S hcard]; exact ht
                  rcases hmem with ⟨i, hi⟩
                  exact ⟨i, Finset.mem_univ i, hi⟩
                · intro _ _; rfl
              rw [hsumEmb, ← hsumS]
              omega⟩
          invFun := fun ⟨f, hf⟩ =>
            ⟨fun t => if ht : t ∈ S then
                f (Classical.choose (show ∃ i, emb i = t by
                  have hmem : t ∈ Set.range emb := by
                    rw [Finset.range_orderEmbOfFin S hcard]; exact ht
                  exact hmem))
              else 0,
             ⟨fun t ht => by
                by_contra hnot
                simp [hnot] at ht,
              by
                have hsum : ∑ t : Fin (w - 1),
                    (if ht : t ∈ S then
                      f (Classical.choose (show ∃ i, emb i = t by
                        have hmem : t ∈ Set.range emb := by
                          rw [Finset.range_orderEmbOfFin S hcard]; exact ht
                        exact hmem))
                    else 0) = ∑ i : Fin (k + 1), f i := by
                  rw [← Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => by simp [ht])]
                  symm
                  refine Finset.sum_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
                  · intro i _; exact Finset.orderEmbOfFin_mem S hcard i
                  · intro i₁ _ i₂ _ h; exact emb.injective h
                  · intro t ht
                    have hmem : t ∈ Set.range emb := by
                      rw [Finset.range_orderEmbOfFin S hcard]; exact ht
                    rcases hmem with ⟨i, hi⟩
                    exact ⟨i, Finset.mem_univ i, hi⟩
                  · intro i _
                    have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S hcard i
                    simp only [dif_pos hm]
                    congr 1
                    exact (emb.injective (Classical.choose_spec (show ∃ j, emb j = emb i from ⟨i, rfl⟩))).symm
                rw [hsum]
                omega⟩⟩
          left_inv := fun ⟨b, hb1, _⟩ => by
            ext t
            by_cases ht : t ∈ S
            · simp only [dif_pos ht]
              exact congrArg b (Classical.choose_spec (show ∃ i, emb i = t by
                have hmem : t ∈ Set.range emb := by
                  rw [Finset.range_orderEmbOfFin S hcard]; exact ht
                exact hmem))
            · simp only [dif_neg ht]
              symm
              by_contra hne
              exact ht (hb1 t (Nat.pos_of_ne_zero hne))
          right_inv := fun ⟨f, _⟩ => by
            ext i
            have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S hcard i
            simp only [dif_pos hm]
            congr 1
            exact emb.injective (Classical.choose_spec (show ∃ j, emb j = emb i from ⟨i, rfl⟩)) }
      rw [Nat.card_congr heq]
      exact natCard_comp_fin k (n - w)
    · simp only [if_neg hle]
      have hemp : IsEmpty {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ S) ∧
          w + ∑ t : Fin (w - 1), b t = n} :=
        ⟨fun ⟨_, _, hb2⟩ => by omega⟩
      let _ : Fintype {b : Fin (w - 1) → ℕ // (∀ t, 0 < b t → t ∈ S) ∧
          w + ∑ t : Fin (w - 1), b t = n} := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

/-! ### 5. 列压缩 colCore 与列展开 colExpand 的显式双射 -/

/-- 染色 c 的活跃列集合：包含首尾两列以及所有含至少一个极值点的列。 -/
private noncomputable def activeCols {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n =>
    j.val = 0 ∨ j.val + 1 = n ∨ ∃ i : Fin m, isExtremum c (i, j)

private lemma two_le_card_activeCols {m n : ℕ} (hn : 2 ≤ n) (c : Fin m × Fin n → ZMod 3) :
    2 ≤ (activeCols c).card := by
  classical
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ activeCols c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have h1 : (⟨n - 1, by omega⟩ : Fin n) ∈ activeCols c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by show n - 1 + 1 = n; omega))⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsub : ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ activeCols c := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ (activeCols c).card := Finset.card_le_card hsub

/-- 合法染色的活跃列总数不超过其极值总数 d。 -/
private lemma card_activeCols_le_extremumCount {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    (activeCols c).card ≤ extremumCount c := by
  classical
  have hex : ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCols c → isExtremum c (i, j) := by
    intro j
    by_cases hj : j ∈ activeCols c
    · have hprop := (Finset.mem_filter.mp hj).2
      rcases hprop with h0 | hn1 | ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := left_col_has_ext hm hn hc
        exact ⟨i, fun _ => by convert hi using 2; ext; exact h0⟩
      · obtain ⟨i, hi⟩ := right_col_has_ext hm hn hc
        exact ⟨i, fun _ => by convert hi using 2; ext; dsimp; omega⟩
      · exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hj⟩
  choose f hf using hex
  unfold extremumCount
  refine Finset.card_le_card_of_injOn (fun j => (f j, j)) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe] at hj ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf j hj⟩
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).2

/-- 活跃列嵌入的首尾端点分别为 0 和 n - 1。 -/
private lemma activeCols_emb_zero {m n : ℕ} (hn : 2 ≤ n) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) :
    ((activeCols c).orderEmbOfFin hw ⟨0, by
      have := two_le_card_activeCols hn c; omega⟩).val = 0 := by
  classical
  let q := (activeCols c).orderEmbOfFin hw
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ activeCols c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hrange : (⟨0, by omega⟩ : Fin n) ∈ Set.range q := by
    rw [Finset.range_orderEmbOfFin (activeCols c) hw]; exact h0mem
  rcases hrange with ⟨t, ht⟩
  have hle : q ⟨0, by have := two_le_card_activeCols hn c; omega⟩ ≤ q t :=
    q.monotone (show (0 : ℕ) ≤ t.val from Nat.zero_le _)
  rw [ht] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma activeCols_emb_last {m n : ℕ} (hn : 2 ≤ n) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) :
    ((activeCols c).orderEmbOfFin hw ⟨w - 1, by
      have := two_le_card_activeCols hn c; omega⟩).val = n - 1 := by
  classical
  let q := (activeCols c).orderEmbOfFin hw
  have h1mem : (⟨n - 1, by omega⟩ : Fin n) ∈ activeCols c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by show n - 1 + 1 = n; omega))⟩
  have hrange : (⟨n - 1, by omega⟩ : Fin n) ∈ Set.range q := by
    rw [Finset.range_orderEmbOfFin (activeCols c) hw]; exact h1mem
  rcases hrange with ⟨t, ht⟩
  have hle : q t ≤ q ⟨w - 1, by have := two_le_card_activeCols hn c; omega⟩ := by
    apply q.monotone
    show t.val ≤ w - 1
    omega
  rw [ht] at hle
  have hlt : ((activeCols c).orderEmbOfFin hw ⟨w - 1, by have := two_le_card_activeCols hn c; omega⟩).val < n :=
    ((activeCols c).orderEmbOfFin hw ⟨w - 1, by have := two_le_card_activeCols hn c; omega⟩).isLt
  have h0 : n - 1 ≤ ((activeCols c).orderEmbOfFin hw ⟨w - 1, by have := two_le_card_activeCols hn c; omega⟩).val :=
    hle
  omega

/-- 任意夹在相邻两活跃列 q(t) 与 q(t+1) 之间的列必为惰性内列。 -/
private lemma between_activeCols_inert {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w)
    (t : Fin (w - 1)) {j : ℕ}
    (hj1 : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val < j)
    (hj2 : j < ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val) :
    0 < j ∧ j + 1 < n ∧ ∀ i : Fin m, ¬ isExtremum c (i, ⟨j, by omega⟩) := by
  classical
  let q := (activeCols c).orderEmbOfFin hw
  have hlt_n : j + 1 < n := by
    have := (q ⟨t.val + 1, by omega⟩).isLt
    omega
  refine ⟨by omega, hlt_n, ?_⟩
  intro i hi
  have hmem : (⟨j, by omega⟩ : Fin n) ∈ activeCols c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨i, hi⟩)⟩
  have hrange : (⟨j, by omega⟩ : Fin n) ∈ Set.range q := by
    rw [Finset.range_orderEmbOfFin (activeCols c) hw]; exact hmem
  rcases hrange with ⟨s, hs⟩
  have hlt1 : (⟨t.val, by omega⟩ : Fin w) < s := by
    rw [← q.lt_iff_lt, hs]
    exact hj1
  have hlt2 : s < ⟨t.val + 1, by omega⟩ := by
    rw [← q.lt_iff_lt, hs]
    exact hj2
  have h1 : t.val < s.val := hlt1
  have h2 : s.val < t.val + 1 := hlt2
  omega

/-- 沿连续惰性段从 q(t) 到 q(t+1) 的水平增量完全恒定。 -/
private lemma activeCols_gap_linear {m n : ℕ} (hm : 2 ≤ m)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    {w : ℕ} (hw : (activeCols c).card = w) (t : Fin (w - 1))
    (hgap : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1 <
            ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val) :
    (∀ (i : Fin m) (r : ℕ)
      (hr : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + r + 1 ≤
            ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val),
      c (i, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + r + 1, by
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
      c (i, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + r, by
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) =
      c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
      c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩)) ∧
    (∀ (i : Fin m) (r : ℕ)
      (hr : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + r ≤
            ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val),
      c (i, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + r, by
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) =
      c (i, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩) +
        (r : ZMod 3) *
        (c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
          have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
         c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩))) := by
  set q := (activeCols c).orderEmbOfFin hw
  set q0 := (q ⟨t.val, by omega⟩).val
  set q1 := (q ⟨t.val + 1, by omega⟩).val
  have hq1_lt : q1 < n := (q ⟨t.val + 1, by omega⟩).isLt
  have hq0_lt : q0 < n := (q ⟨t.val, by omega⟩).isLt
  set σ := c (⟨0, by omega⟩, ⟨q0 + 1, by omega⟩) - c (⟨0, by omega⟩, q ⟨t.val, by omega⟩)
  have hstep : ∀ (r : ℕ) (hr : q0 + r + 1 ≤ q1) (i : Fin m),
      c (i, ⟨q0 + r + 1, by omega⟩) - c (i, ⟨q0 + r, by omega⟩) = σ := by
    intro r
    induction r with
    | zero =>
      intro _ i
      obtain ⟨hj0, hjn, hinert⟩ := between_activeCols_inert c hw t (j := q0 + 1)
        (by change q0 < q0 + 1; omega) (by change q0 + 1 < q1; omega)
      have hrig := inert_col_rigid hm hc hj0 hjn hinert i
      have hfin0 : (⟨q0 + 1 - 1, by omega⟩ : Fin n) = q ⟨t.val, by omega⟩ :=
        Fin.ext (by show q0 + 1 - 1 = q0; omega)
      have hfin0' : (⟨q0 + 0, by omega⟩ : Fin n) = q ⟨t.val, by omega⟩ :=
        Fin.ext (by show q0 + 0 = q0; omega)
      have hfin1 : (⟨q0 + 0 + 1, by omega⟩ : Fin n) = ⟨q0 + 1, by omega⟩ :=
        Fin.ext (by show q0 + 0 + 1 = q0 + 1; omega)
      have h0 := hrig.1
      rw [hfin0] at h0
      rw [hfin1, hfin0']
      exact h0
    | succ r ih =>
      intro hr i
      have hprev := ih (by omega) ⟨0, by omega⟩
      obtain ⟨hj0, hjn, hinert⟩ := between_activeCols_inert c hw t (j := q0 + r + 1)
        (by change q0 < q0 + r + 1; omega) (by change q0 + r + 1 < q1; omega)
      have hrig := inert_col_rigid hm hc hj0 hjn hinert i
      have hfin0 : (⟨q0 + r + 1 - 1, by omega⟩ : Fin n) = ⟨q0 + r, by omega⟩ :=
        Fin.ext (by show q0 + r + 1 - 1 = q0 + r; omega)
      have hfin1 : (⟨q0 + r + 1, by omega⟩ : Fin n) = ⟨q0 + (r + 1), by omega⟩ :=
        Fin.ext (by show q0 + r + 1 = q0 + (r + 1); omega)
      have hfin2 : (⟨q0 + r + 1 + 1, hjn⟩ : Fin n) = ⟨q0 + (r + 1) + 1, by omega⟩ :=
        Fin.ext (by show q0 + r + 1 + 1 = q0 + (r + 1) + 1; omega)
      have h1 := hrig.2
      rw [hfin0, hfin2] at h1
      rw [← hfin1, h1, hprev]
  refine ⟨fun i r hr => hstep r hr i, ?_⟩
  intro i r
  induction r with
  | zero =>
    intro _
    have hfin0 : (⟨q0 + 0, by omega⟩ : Fin n) = q ⟨t.val, by omega⟩ :=
      Fin.ext (by show q0 + 0 = q0; omega)
    rw [hfin0]; simp [q]
  | succ r ih =>
    intro hr
    have hr' : q0 + (r + 1) ≤ q1 := hr
    have h1 := hstep r (by omega) i
    have h2 := ih (by change q0 + r ≤ q1; omega)
    have hfin : (⟨q0 + (r + 1), by omega⟩ : Fin n) = ⟨q0 + r + 1, by omega⟩ :=
      Fin.ext (by show q0 + (r + 1) = q0 + r + 1; omega)
    rw [hfin]
    have h3 : c (i, ⟨q0 + r + 1, by omega⟩) = σ + c (i, ⟨q0 + r, by omega⟩) := eq_add_of_sub_eq h1
    rw [h3, h2]
    push_cast
    ring

/-- 给定展开向量 b，第 t 个活跃列在展开后网格中的坐标 p(t) = t + ∑_{s < t} b(s)。 -/
private def colPos {w : ℕ} (b : Fin (w - 1) → ℕ) (t : ℕ) : ℕ :=
  t + ∑ s ∈ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t), b s

private lemma colPos_zero {w : ℕ} (b : Fin (w - 1) → ℕ) : colPos b 0 = 0 := by
  simp [colPos]

private lemma colPos_succ {w : ℕ} (b : Fin (w - 1) → ℕ) {t : ℕ} (ht : t < w - 1) :
    colPos b (t + 1) = colPos b t + b ⟨t, ht⟩ + 1 := by
  unfold colPos
  have hfilt : Finset.univ.filter (fun s : Fin (w - 1) => s.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin (w - 1) => s.val < t)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : s.val = t
      · left; exact Fin.ext he
      · right; omega
    · rintro (rfl | h)
      · dsimp; omega
      · omega
  have hnot : (⟨t, ht⟩ : Fin (w - 1)) ∉ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]
  omega

private lemma colPos_last {w n : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    colPos b (w - 1) = n - 1 := by
  unfold colPos
  have hfilt : Finset.univ.filter (fun s : Fin (w - 1) => s.val < w - 1) = Finset.univ := by
    ext s; simp
  rw [hfilt]
  omega

private lemma colPos_strictMono {w : ℕ} (b : Fin (w - 1) → ℕ) {t₁ t₂ : ℕ}
    (h12 : t₁ < t₂) (h2 : t₂ < w) :
    colPos b t₁ < colPos b t₂ := by
  induction t₂ with
  | zero => omega
  | succ k ih =>
    rw [colPos_succ b (by omega)]
    by_cases he : t₁ = k
    · subst he; omega
    · have := ih (by omega) (by omega); omega

private lemma colPos_mono {w : ℕ} (b : Fin (w - 1) → ℕ) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2 : t₂ < w) :
    colPos b t₁ ≤ colPos b t₂ := by
  by_cases he : t₁ = t₂
  · subst he; exact le_refl _
  · exact Nat.le_of_lt (colPos_strictMono b (by omega) h2)

/-- 给定展开后的列坐标 j < n，定位它所属的活跃列编号 t = max { t : Fin w | colPos b t ≤ j }。 -/
private def locateCol {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ) (j : ℕ) : Fin w :=
  (Finset.univ.filter (fun t : Fin w => colPos b t.val ≤ j)).max'
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colPos_zero]⟩⟩

private lemma colPos_locateCol_le {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ) (j : ℕ) :
    colPos b (locateCol hw b j).val ≤ j := by
  have hmem := Finset.max'_mem
    (Finset.univ.filter (fun t : Fin w => colPos b t.val ≤ j))
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colPos_zero]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lt_colPos_locateCol_succ {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ) (j : ℕ)
    (hlt : (locateCol hw b j).val + 1 < w) :
    j < colPos b ((locateCol hw b j).val + 1) := by
  by_contra hle
  push Not at hle
  have hmem : (⟨(locateCol hw b j).val + 1, hlt⟩ : Fin w) ∈
      Finset.univ.filter (fun t : Fin w => colPos b t.val ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  have hmax := Finset.le_max'
    (Finset.univ.filter (fun t : Fin w => colPos b t.val ≤ j))
    ⟨(locateCol hw b j).val + 1, hlt⟩ hmem
  have hval : (locateCol hw b j).val + 1 ≤ (locateCol hw b j).val := hmax
  omega

private lemma locateCol_eq_of_bounds {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ)
    (t : Fin w) (j : ℕ) (hlo : colPos b t.val ≤ j)
    (hhi : t.val + 1 < w → j < colPos b (t.val + 1)) :
    locateCol hw b j = t := by
  have hmem : t ∈ Finset.univ.filter (fun s : Fin w => colPos b s.val ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
  have hge : t ≤ locateCol hw b j := Finset.le_max' _ t hmem
  have hle : locateCol hw b j ≤ t := by
    by_contra hgt
    have hlt : t.val + 1 ≤ (locateCol hw b j).val := by
      have : t < locateCol hw b j := lt_of_not_ge hgt
      exact this
    have ht1 : t.val + 1 < w := by omega
    have h1 := colPos_mono b hlt (locateCol hw b j).isLt
    have h2 := colPos_locateCol_le hw b j
    have h3 := hhi ht1
    omega
  exact le_antisymm hle hge

private lemma locateCol_colPos {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ) (t : Fin w) :
    locateCol hw b (colPos b t.val) = t := by
  refine locateCol_eq_of_bounds hw b t (colPos b t.val) (le_refl _) ?_
  intro ht1
  exact colPos_strictMono b (by omega) ht1

private lemma locateCol_offset {w : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ)
    (t : Fin (w - 1)) {r : ℕ} (hr : r ≤ b t) :
    locateCol hw b (colPos b t.val + r) = ⟨t.val, by omega⟩ := by
  refine locateCol_eq_of_bounds hw b ⟨t.val, by omega⟩ (colPos b t.val + r) (by dsimp; omega) ?_
  intro _
  dsimp only
  rw [colPos_succ b t.isLt]
  simp only [Fin.eta]
  omega

private lemma locateCol_lt_pred {w n : ℕ} (hw : 2 ≤ w) (b : Fin (w - 1) → ℕ)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) {j : ℕ} (hj : j + 1 < n) :
    (locateCol hw b j).val + 1 < w := by
  by_contra hge
  have hlast : (locateCol hw b j).val = w - 1 := by omega
  have h1 := colPos_locateCol_le hw b j
  rw [hlast, colPos_last hw b hsum] at h1
  omega

/-- 累积列偏移量 colShift(t) = ∑_{s < t} b(s) * (K(0, s+1) - K(0, s))。 -/
private def colShift {m w : ℕ} (hm : 2 ≤ m) (K : Fin m × Fin w → ZMod 3)
    (b : Fin (w - 1) → ℕ) (t : ℕ) : ZMod 3 :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t),
    (b s : ZMod 3) * (K (⟨0, by omega⟩, ⟨s.val + 1, by omega⟩) - K (⟨0, by omega⟩, ⟨s.val, by omega⟩))

private lemma colShift_zero {m w : ℕ} (hm : 2 ≤ m) (K : Fin m × Fin w → ZMod 3)
    (b : Fin (w - 1) → ℕ) : colShift hm K b 0 = 0 := by
  simp [colShift]

private lemma colShift_succ {m w : ℕ} (hm : 2 ≤ m) (K : Fin m × Fin w → ZMod 3)
    (b : Fin (w - 1) → ℕ) {t : ℕ} (ht : t < w - 1) :
    colShift hm K b (t + 1) = colShift hm K b t +
      (b ⟨t, ht⟩ : ZMod 3) * (K (⟨0, by omega⟩, ⟨t + 1, by omega⟩) - K (⟨0, by omega⟩, ⟨t, by omega⟩)) := by
  unfold colShift
  have hfilt : Finset.univ.filter (fun s : Fin (w - 1) => s.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin (w - 1) => s.val < t)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : s.val = t
      · left; exact Fin.ext he
      · right; omega
    · rintro (rfl | h)
      · dsimp; omega
      · omega
  have hnot : (⟨t, ht⟩ : Fin (w - 1)) ∉ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t) := by
    simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- 沿一致列间隙将列核心 K 按向量 b 展开成 m × n 染色。 -/
private def colExpand {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ) : Fin m × Fin n → ZMod 3 :=
  fun u =>
    let t := locateCol hw b u.2.val
    let r := u.2.val - colPos b t.val
    if ht : t.val + 1 < w then
      K (u.1, t) + colShift hm K b t.val +
        (r : ZMod 3) * (K (⟨0, by omega⟩, ⟨t.val + 1, ht⟩) - K (⟨0, by omega⟩, t))
    else
      K (u.1, t) + colShift hm K b t.val

/-- 在活跃列坐标 colPos b t 处，colExpand 的精确值就是 K(i, t) + colShift(t)。 -/
private lemma colExpand_at_colPos {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ)
    (i : Fin m) (t : Fin w) (hp : colPos b t.val < n) :
    colExpand hm hw K b (i, ⟨colPos b t.val, hp⟩) = K (i, t) + colShift hm K b t.val := by
  unfold colExpand
  have hloc : locateCol hw b (colPos b t.val) = t := locateCol_colPos hw b t
  dsimp only
  rw [hloc]
  split_ifs <;> simp

/-- colExpand 的同列纵向色差与原核 K 完全一致。 -/
private lemma colExpand_vdiff {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ)
    (i₁ i₂ : Fin m) (j : Fin n) :
    colExpand hm hw K b (i₁, j) - colExpand hm hw K b (i₂, j) =
      K (i₁, locateCol hw b j.val) - K (i₂, locateCol hw b j.val) := by
  unfold colExpand
  dsimp only
  split_ifs <;> ring

/-- colExpand 的统一横向色差公式：对任意 j + 1 < n，横向步差等于 K(i, t+1) - K(i, t)！ -/
private lemma colExpand_hdiff {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n)
    (i : Fin m) {j : ℕ} (hj : j + 1 < n) {t : Fin w} (ht : t.val + 1 < w)
    (hloc : locateCol hw b j = t) :
    colExpand hm hw K b (i, (⟨j + 1, hj⟩ : Fin n)) -
      colExpand hm hw K b (i, (⟨j, by omega⟩ : Fin n)) =
    K (i, ⟨t.val + 1, ht⟩) - K (i, t) := by
  have hlo : colPos b t.val ≤ j := by rw [← hloc]; exact colPos_locateCol_le hw b j
  have hhi : j < colPos b (t.val + 1) := by
    rw [← hloc]; exact lt_colPos_locateCol_succ hw b j (by rw [hloc]; exact ht)
  rw [colPos_succ b (by omega)] at hhi
  let r := j - colPos b t.val
  by_cases hr_lt : r < b ⟨t.val, by omega⟩
  · -- 同段内部移动：j + 1 仍落在 t 段内，且 b t > 0 故 t 是一致列间隙
    have hloc1 : locateCol hw b (j + 1) = t := by
      have heq : j + 1 = colPos b t.val + (r + 1) := by omega
      rw [heq]
      exact Fin.ext (congrArg Fin.val (locateCol_offset hw b ⟨t.val, by omega⟩ (show r + 1 ≤ b ⟨t.val, by omega⟩ by omega)))
    have hunif := hsupp ⟨t.val, by omega⟩ (by omega) ⟨0, by omega⟩ i
    unfold colExpand
    dsimp only
    rw [hloc1, hloc]
    simp only [dif_pos ht]
    have hsub : j + 1 - colPos b t.val = (j - colPos b t.val) + 1 := by omega
    rw [hsub]
    push_cast
    have hfin : (⟨t.val, by omega⟩ : Fin w) = t := Fin.eta t _
    rw [hfin] at hunif
    rw [← hunif]
    ring
  · -- 跨段进入下一个活跃列 colPos b (t + 1)
    have hreq : r = b ⟨t.val, by omega⟩ := by omega
    have hj1 : j + 1 = colPos b (t.val + 1) := by rw [colPos_succ b (by omega)]; omega
    have hp1 : colPos b (t.val + 1) < n := by omega
    have hval1 : colExpand hm hw K b (i, (⟨j + 1, hj⟩ : Fin n)) =
        K (i, ⟨t.val + 1, ht⟩) + colShift hm K b (t.val + 1) := by
      have hfin : (⟨j + 1, hj⟩ : Fin n) = ⟨colPos b (t.val + 1), hp1⟩ := Fin.ext hj1
      rw [hfin]
      exact colExpand_at_colPos hm hw K b i ⟨t.val + 1, ht⟩ hp1
    rw [hval1, colShift_succ hm K b (show t.val < w - 1 by omega)]
    unfold colExpand
    dsimp only
    rw [hloc, dif_pos ht]
    have hreq' : j - colPos b t.val = b ⟨t.val, by omega⟩ := hreq
    rw [hreq']
    have hfin : (⟨t.val, by omega⟩ : Fin w) = t := Fin.eta t _
    rw [hfin]
    ring

private lemma colExpand_anchored {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hanch : IsAnchored K) (b : Fin (w - 1) → ℕ) :
    IsAnchored (colExpand hm hw K b : Fin m × Fin n → ZMod 3) := by
  intro u h1 h2
  have hfin : u = (⟨0, by omega⟩, ⟨colPos b 0, by simp [colPos_zero]; omega⟩) :=
    Prod.ext (Fin.ext h1) (Fin.ext (by simp [colPos_zero]; exact h2))
  rw [hfin, colExpand_at_colPos hm hw K b ⟨0, by omega⟩ ⟨0, by omega⟩ (by simp [colPos_zero]; omega)]
  rw [colShift_zero, add_zero]
  exact hanch _ rfl rfl

private lemma colExpand_proper {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    IsProper (colExpand hm hw K b : Fin m × Fin n → ZMod 3) := by
  intro u v huv
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · -- 水平向右 u -> v
    have hj : u.2.val + 1 < n := by omega
    have hv : v = (u.1, ⟨u.2.val + 1, hj⟩) := Prod.ext h1.symm (Fin.ext (by show v.2.val = u.2.val + 1; omega))
    rw [hv]
    intro heq
    have ht := locateCol_lt_pred hw b hsum hj
    have hdiff := colExpand_hdiff hm hw K b hsupp hsum u.1 hj ht rfl
    have hsub0 : colExpand hm hw K b (u.1, (⟨u.2.val + 1, hj⟩ : Fin n)) -
        colExpand hm hw K b (u.1, (⟨u.2.val, by omega⟩ : Fin n)) = 0 := by
      simpa [Fin.eta] using sub_eq_zero.mpr heq.symm
    rw [hsub0] at hdiff
    have hne := proper_horiz hK u.1 ht
    have hfin : (⟨(locateCol hw b u.2.val).val, by omega⟩ : Fin w) = locateCol hw b u.2.val := Fin.eta _ _
    rw [hfin] at hne
    exact hne (sub_eq_zero.mp hdiff.symm).symm
  · -- 水平向左 v -> u
    have hj : v.2.val + 1 < n := by omega
    have hu : u = (v.1, ⟨v.2.val + 1, hj⟩) := Prod.ext h1 (Fin.ext (by show u.2.val = v.2.val + 1; omega))
    rw [hu]
    intro heq
    have ht := locateCol_lt_pred hw b hsum hj
    have hdiff := colExpand_hdiff hm hw K b hsupp hsum v.1 hj ht rfl
    have hsub0 : colExpand hm hw K b (v.1, (⟨v.2.val + 1, hj⟩ : Fin n)) -
        colExpand hm hw K b (v.1, (⟨v.2.val, by omega⟩ : Fin n)) = 0 := by
      simpa [Fin.eta] using sub_eq_zero.mpr heq
    rw [hsub0] at hdiff
    have hne := proper_horiz hK v.1 ht
    have hfin : (⟨(locateCol hw b v.2.val).val, by omega⟩ : Fin w) = locateCol hw b v.2.val := Fin.eta _ _
    rw [hfin] at hne
    exact hne (sub_eq_zero.mp hdiff.symm).symm
  · -- 垂直向下
    have hi : u.1.val + 1 < m := by omega
    have hv : v = (⟨u.1.val + 1, hi⟩, u.2) := Prod.ext (Fin.ext (by show v.1.val = u.1.val + 1; omega)) h2.symm
    rw [hv]
    intro heq
    have hdiff := colExpand_vdiff hm hw K b ⟨u.1.val + 1, hi⟩ u.1 u.2
    rw [← heq, sub_self] at hdiff
    have hne := proper_vert hK hi (locateCol hw b u.2.val)
    have hfin : (⟨u.1.val, by omega⟩ : Fin m) = u.1 := Fin.eta u.1 _
    rw [hfin] at hne
    exact hne (sub_eq_zero.mp hdiff.symm).symm
  · -- 垂直向上
    have hi : v.1.val + 1 < m := by omega
    have hu : u = (⟨v.1.val + 1, hi⟩, v.2) := Prod.ext (Fin.ext (by show u.1.val = v.1.val + 1; omega)) h2
    rw [hu]
    intro heq
    have hdiff := colExpand_vdiff hm hw K b ⟨v.1.val + 1, hi⟩ v.1 v.2
    rw [heq, sub_self] at hdiff
    have hne := proper_vert hK hi (locateCol hw b v.2.val)
    have hfin : (⟨v.1.val, by omega⟩ : Fin m) = v.1 := Fin.eta v.1 _
    rw [hfin] at hne
    exact hne (sub_eq_zero.mp hdiff.symm).symm

/-- 非活跃列坐标（j 不等于任何 colPos b t）上的点绝非极值。 -/
private lemma colExpand_not_ext_off_colPos {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n)
    (i : Fin m) (j : Fin n) (hoff : colPos b (locateCol hw b j.val).val < j.val) :
    ¬ isExtremum (colExpand hm hw K b : Fin m × Fin n → ZMod 3) (i, j) := by
  set t := locateCol hw b j.val with ht_def
  have ht : t.val + 1 < w := by
    by_contra hge
    have hlast : t.val = w - 1 := by omega
    rw [hlast, colPos_last hw b hsum] at hoff
    have hlt := j.isLt
    omega
  have hj1 : j.val + 1 < n := by
    have hhi : j.val < colPos b (t.val + 1) := lt_colPos_locateCol_succ hw b j.val ht
    have hle := colPos_mono b (show t.val + 1 ≤ w - 1 by omega) (by omega)
    rw [colPos_last hw b hsum] at hle
    have hn2 : 2 ≤ n := by omega
    omega
  have hloc_prev : locateCol hw b (j.val - 1) = t := by
    have hhi : j.val < colPos b (t.val + 1) := lt_colPos_locateCol_succ hw b j.val ht
    exact locateCol_eq_of_bounds hw b t (j.val - 1) (by omega) (fun _ => by omega)
  have hR := colExpand_hdiff hm hw K b hsupp hsum i hj1 ht ht_def.symm
  have hL := colExpand_hdiff hm hw K b hsupp hsum i (show j.val - 1 + 1 < n by omega) ht hloc_prev
  have hfin_j : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val - 1 + 1 = j.val; omega)
  have hfin_j0 : (⟨j.val, by omega⟩ : Fin n) = j := Fin.eta j _
  rw [hfin_j] at hL
  rw [hfin_j0] at hR
  intro hext
  let jprev : Fin n := ⟨j.val - 1, by omega⟩
  let jnext : Fin n := ⟨j.val + 1, hj1⟩
  have hadjL : adjacent (i, j) (i, jprev) :=
    Or.inl ⟨rfl, Or.inr (by show j.val - 1 + 1 = j.val; omega)⟩
  have hadjR : adjacent (i, j) (i, jnext) :=
    Or.inl ⟨rfl, Or.inl rfl⟩
  have heq := hext _ _ hadjL hadjR
  set Δ := K (i, ⟨t.val + 1, ht⟩) - K (i, t)
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hne := proper_horiz hK i ht
    have hfin : (⟨t.val, by omega⟩ : Fin w) = t := Fin.eta t _
    rw [hfin] at hne
    exact hne (sub_eq_zero.mp h0).symm
  have hneg : -Δ = Δ := by
    calc
      -Δ = -(colExpand hm hw K b (i, j) - colExpand hm hw K b (i, jprev)) := by rw [hL]
      _ = colExpand hm hw K b (i, jprev) - colExpand hm hw K b (i, j) := by ring
      _ = colExpand hm hw K b (i, jnext) - colExpand hm hw K b (i, j) := by rw [heq]
      _ = Δ := hR
  exact zmod3_neg_ne_self hΔ_ne hneg

/-- 在活跃列坐标 colPos b t 处，colExpand 的局部极值状态与 K 在 t 处完全等价！ -/
private lemma colExpand_ext_at_colPos_iff {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n)
    (i : Fin m) (t : Fin w) (hp : colPos b t.val < n) :
    isExtremum (colExpand hm hw K b : Fin m × Fin n → ZMod 3) (i, ⟨colPos b t.val, hp⟩) ↔
      isExtremum K (i, t) := by
  set j : Fin n := ⟨colPos b t.val, hp⟩
  have hloc_j : locateCol hw b j.val = t := locateCol_colPos hw b t
  -- 证明两个点相邻邻居的色差集合完全一一对应
  have hdir1 : ∀ v : Fin m × Fin n, adjacent (i, j) v →
      ∃ v' : Fin m × Fin w, adjacent (i, t) v' ∧
        colExpand hm hw K b v - colExpand hm hw K b (i, j) = K v' - K (i, t) := by
    intro v hv
    rcases hv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · -- 右邻
      have hj1 : j.val + 1 < n := by dsimp at h2; omega
      have ht1 : t.val + 1 < w := by
        rw [← hloc_j]; exact locateCol_lt_pred hw b hsum hj1
      have hv_eq : v = (i, ⟨j.val + 1, hj1⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      refine ⟨(i, ⟨t.val + 1, ht1⟩), Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [hv_eq]
      have hdiff := colExpand_hdiff hm hw K b hsupp hsum i hj1 ht1 hloc_j
      have hfin_j : (⟨j.val, by omega⟩ : Fin n) = j := Fin.eta j _
      rw [hfin_j] at hdiff
      exact hdiff
    · -- 左邻
      have ht0 : 0 < t.val := by
        by_contra h0
        have h0' : t.val = 0 := by omega
        have hj0 : j.val = 0 := by dsimp [j]; rw [h0', colPos_zero]
        dsimp at h2; omega
      have hj0 : 0 < j.val := by dsimp at h2; omega
      have hv_eq : v = (i, ⟨j.val - 1, by omega⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      have hloc_prev : locateCol hw b (j.val - 1) = ⟨t.val - 1, by omega⟩ := by
        have hj_eq : j.val - 1 = colPos b (t.val - 1) + b ⟨t.val - 1, by omega⟩ := by
          have hs := colPos_succ b (show t.val - 1 < w - 1 by omega)
          have hfin : t.val - 1 + 1 = t.val := by omega
          rw [hfin] at hs
          dsimp [j]; omega
        rw [hj_eq]
        exact locateCol_offset hw b ⟨t.val - 1, by omega⟩ (le_refl _)
      refine ⟨(i, ⟨t.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by show t.val - 1 + 1 = t.val; omega)⟩, ?_⟩
      rw [hv_eq]
      have hdiff := colExpand_hdiff hm hw K b hsupp hsum i (show j.val - 1 + 1 < n by omega)
        (t := ⟨t.val - 1, by omega⟩) (by show t.val - 1 + 1 < w; omega) hloc_prev
      have hfin_j : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val - 1 + 1 = j.val; omega)
      have hfin_t : (⟨(⟨t.val - 1, by omega⟩ : Fin w).val + 1, by show t.val - 1 + 1 < w; omega⟩ : Fin w) = t :=
        Fin.ext (by show t.val - 1 + 1 = t.val; omega)
      rw [hfin_j, hfin_t] at hdiff
      let jprev : Fin n := ⟨j.val - 1, by omega⟩
      calc
        colExpand hm hw K b (i, jprev) - colExpand hm hw K b (i, j)
            = -(colExpand hm hw K b (i, j) - colExpand hm hw K b (i, jprev)) := by ring
        _ = -(K (i, t) - K (i, ⟨t.val - 1, by omega⟩)) := by rw [hdiff]
        _ = K (i, ⟨t.val - 1, by omega⟩) - K (i, t) := by ring
    · -- 下邻
      have hi1 : i.val + 1 < m := by dsimp at h1; omega
      have hv_eq : v = (⟨i.val + 1, hi1⟩, j) :=
        Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
      refine ⟨(⟨i.val + 1, hi1⟩, t), Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [hv_eq, colExpand_vdiff, hloc_j]
    · -- 上邻
      have hi0 : 0 < i.val := by dsimp at h1; omega
      have hv_eq : v = (⟨i.val - 1, by omega⟩, j) :=
        Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
      refine ⟨(⟨i.val - 1, by omega⟩, t), Or.inr ⟨rfl, Or.inr (by show i.val - 1 + 1 = i.val; omega)⟩, ?_⟩
      rw [hv_eq, colExpand_vdiff, hloc_j]
  have hdir2 : ∀ v' : Fin m × Fin w, adjacent (i, t) v' →
      ∃ v : Fin m × Fin n, adjacent (i, j) v ∧
        colExpand hm hw K b v - colExpand hm hw K b (i, j) = K v' - K (i, t) := by
    intro v' hv'
    rcases hv' with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · -- 右邻
      have ht1 : t.val + 1 < w := by dsimp at h2; omega
      have hj1 : j.val + 1 < n := by
        have hlt := colPos_strictMono b (show t.val < t.val + 1 by omega) ht1
        have hle := colPos_mono b (show t.val + 1 ≤ w - 1 by omega) (by omega)
        rw [colPos_last hw b hsum] at hle
        dsimp [j]; omega
      have hv'_eq : v' = (i, ⟨t.val + 1, ht1⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      refine ⟨(i, ⟨j.val + 1, hj1⟩), Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [hv'_eq]
      have hdiff := colExpand_hdiff hm hw K b hsupp hsum i hj1 ht1 hloc_j
      have hfin_j : (⟨j.val, by omega⟩ : Fin n) = j := Fin.eta j _
      rw [hfin_j] at hdiff
      exact hdiff
    · -- 左邻
      have ht0 : 0 < t.val := by dsimp at h2; omega
      have hj0 : 0 < j.val := by
        have hlt := colPos_strictMono b ht0 t.isLt
        rw [colPos_zero] at hlt
        dsimp [j]; exact hlt
      have hv'_eq : v' = (i, ⟨t.val - 1, by omega⟩) :=
        Prod.ext h1.symm (Fin.ext (by dsimp at h2 ⊢; omega))
      have hloc_prev : locateCol hw b (j.val - 1) = ⟨t.val - 1, by omega⟩ := by
        have hj_eq : j.val - 1 = colPos b (t.val - 1) + b ⟨t.val - 1, by omega⟩ := by
          have hs := colPos_succ b (show t.val - 1 < w - 1 by omega)
          have hfin : t.val - 1 + 1 = t.val := by omega
          rw [hfin] at hs
          dsimp [j]; omega
        rw [hj_eq]
        exact locateCol_offset hw b ⟨t.val - 1, by omega⟩ (le_refl _)
      refine ⟨(i, ⟨j.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by show j.val - 1 + 1 = j.val; omega)⟩, ?_⟩
      rw [hv'_eq]
      have hdiff := colExpand_hdiff hm hw K b hsupp hsum i (show j.val - 1 + 1 < n by omega)
        (t := ⟨t.val - 1, by omega⟩) (by show t.val - 1 + 1 < w; omega) hloc_prev
      have hfin_j : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val - 1 + 1 = j.val; omega)
      have hfin_t : (⟨(⟨t.val - 1, by omega⟩ : Fin w).val + 1, by show t.val - 1 + 1 < w; omega⟩ : Fin w) = t :=
        Fin.ext (by show t.val - 1 + 1 = t.val; omega)
      rw [hfin_j, hfin_t] at hdiff
      let jprev : Fin n := ⟨j.val - 1, by omega⟩
      calc
        colExpand hm hw K b (i, jprev) - colExpand hm hw K b (i, j)
            = -(colExpand hm hw K b (i, j) - colExpand hm hw K b (i, jprev)) := by ring
        _ = -(K (i, t) - K (i, ⟨t.val - 1, by omega⟩)) := by rw [hdiff]
        _ = K (i, ⟨t.val - 1, by omega⟩) - K (i, t) := by ring
    · -- 下邻
      have hi1 : i.val + 1 < m := by dsimp at h1; omega
      have hv'_eq : v' = (⟨i.val + 1, hi1⟩, t) :=
        Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
      refine ⟨(⟨i.val + 1, hi1⟩, j), Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
      rw [hv'_eq, colExpand_vdiff, hloc_j]
    · -- 上邻
      have hi0 : 0 < i.val := by dsimp at h1; omega
      have hv'_eq : v' = (⟨i.val - 1, by omega⟩, t) :=
        Prod.ext (Fin.ext (by dsimp at h1 ⊢; omega)) h2.symm
      refine ⟨(⟨i.val - 1, by omega⟩, j), Or.inr ⟨rfl, Or.inr (by show i.val - 1 + 1 = i.val; omega)⟩, ?_⟩
      rw [hv'_eq, colExpand_vdiff, hloc_j]
  constructor
  · intro hext u₁' u₂' hu₁' hu₂'
    obtain ⟨u₁, hu₁, hdu₁⟩ := hdir2 u₁' hu₁'
    obtain ⟨u₂, hu₂, hdu₂⟩ := hdir2 u₂' hu₂'
    have hEq := hext u₁ u₂ hu₁ hu₂
    have hsub : K u₁' - K (i, t) = K u₂' - K (i, t) := by rw [← hdu₁, ← hdu₂, hEq]
    exact sub_left_inj.mp hsub
  · intro hext u₁ u₂ hu₁ hu₂
    obtain ⟨u₁', hu₁', hdu₁⟩ := hdir1 u₁ hu₁
    obtain ⟨u₂', hu₂', hdu₂⟩ := hdir1 u₂ hu₂
    have hEq := hext u₁' u₂' hu₁' hu₂'
    have hsub : colExpand hm hw K b u₁ - colExpand hm hw K b (i, j) =
        colExpand hm hw K b u₂ - colExpand hm hw K b (i, j) := by
      rw [hdu₁, hdu₂]; exact congrArg (fun x => x - K (i, t)) hEq
    exact sub_left_inj.mp hsub

/-- colExpand 的活跃列集合恰好是 { colPos b t | t : Fin w }！ -/
private lemma activeCols_colExpand {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (hcore : HasNoInertCols K)
    (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    activeCols (colExpand hm hw K b : Fin m × Fin n → ZMod 3) =
      Finset.univ.image (fun t : Fin w => (⟨colPos b t.val, by
        have hle := colPos_mono b (show t.val ≤ w - 1 by omega) (by omega)
        rw [colPos_last hw b hsum] at hle; omega⟩ : Fin n)) := by
  classical
  ext j
  simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hj
    set t := locateCol hw b j.val
    have hle : colPos b t.val ≤ j.val := colPos_locateCol_le hw b j.val
    by_cases heq : colPos b t.val = j.val
    · exact ⟨t, Fin.ext heq⟩
    · have hoff : colPos b t.val < j.val := by omega
      rcases hj with h0 | hn1 | ⟨i, hi⟩
      · omega
      · exfalso
        have hlast_pos : colPos b (w - 1) = n - 1 := colPos_last hw b hsum
        have hloc_last : t = ⟨w - 1, by omega⟩ := by
          change locateCol hw b j.val = ⟨w - 1, by omega⟩
          rw [show j.val = colPos b (w - 1) by omega]
          exact locateCol_colPos hw b ⟨w - 1, by omega⟩
        rw [hloc_last] at hoff
        dsimp at hoff; omega
      · exfalso
        exact colExpand_not_ext_off_colPos hm hw hK b hsupp hsum i j hoff hi
  · rintro ⟨t, rfl⟩
    by_cases ht0 : t.val = 0
    · left; dsimp; rw [ht0, colPos_zero]
    · by_cases ht1 : t.val + 1 = w
      · right; left; dsimp
        have htv : t.val = w - 1 := by omega
        rw [htv, colPos_last hw b hsum]; omega
      · right; right
        obtain ⟨i, hi⟩ := hcore t (by omega) (by omega)
        refine ⟨i, (colExpand_ext_at_colPos_iff hm hw K b hsupp hsum i t _).mpr hi⟩

/-- colExpand 严格保持极值总数、无惰性内行与一致行间隙数！ -/
private lemma colExpand_extremumCount {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    extremumCount (colExpand hm hw K b : Fin m × Fin n → ZMod 3) = extremumCount K := by
  classical
  unfold extremumCount
  symm
  refine Finset.card_bij (fun u _ => (u.1, ⟨colPos b u.2.val, by
      have hle := colPos_mono b (show u.2.val ≤ w - 1 by omega) (by omega)
      rw [colPos_last hw b hsum] at hle; omega⟩)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (colExpand_ext_at_colPos_iff hm hw K b hsupp hsum u.1 u.2 _).mpr hu.2⟩
  · intro u₁ _ u₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hval : colPos b u₁.2.val = colPos b u₂.2.val := congrArg Fin.val h2
    have ht : u₁.2 = u₂.2 := by
      have h1' := locateCol_colPos hw b u₁.2
      have h2' := locateCol_colPos hw b u₂.2
      rw [hval] at h1'
      exact h1'.symm.trans h2'
    exact Prod.ext h1 ht
  · intro v hv
    rw [Finset.mem_filter] at hv
    set t := locateCol hw b v.2.val
    have hle : colPos b t.val ≤ v.2.val := colPos_locateCol_le hw b v.2.val
    have heq : colPos b t.val = v.2.val := by
      by_contra hne
      exact colExpand_not_ext_off_colPos hm hw hK b hsupp hsum v.1 v.2 (by change colPos b t.val < v.2.val; omega) hv.2
    refine ⟨(v.1, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hv2 : isExtremum (colExpand hm hw K b : Fin m × Fin n → ZMod 3)
          (v.1, ⟨colPos b t.val, by omega⟩) := by
        have hv_eq : (⟨colPos b t.val, by omega⟩ : Fin n) = v.2 := Fin.ext heq
        rw [hv_eq]
        exact hv.2
      exact (colExpand_ext_at_colPos_iff hm hw K b hsupp hsum v.1 t _).mp hv2
    · exact Prod.ext rfl (Fin.ext heq)

private lemma colExpand_hasNoInertRows_iff {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    HasNoInertRows (colExpand hm hw K b : Fin m × Fin n → ZMod 3) ↔ HasNoInertRows K := by
  constructor
  · intro h i hi1 hi2
    obtain ⟨j, hj⟩ := h i hi1 hi2
    set t := locateCol hw b j.val
    have hle : colPos b t.val ≤ j.val := colPos_locateCol_le hw b j.val
    have heq : colPos b t.val = j.val := by
      by_contra hne
      exact colExpand_not_ext_off_colPos hm hw hK b hsupp hsum i j (by change colPos b t.val < j.val; omega) hj
    have hj' : isExtremum (colExpand hm hw K b : Fin m × Fin n → ZMod 3)
        (i, ⟨colPos b t.val, by omega⟩) := by
      have hj_eq : (⟨colPos b t.val, by omega⟩ : Fin n) = j := Fin.ext heq
      rw [hj_eq]
      exact hj
    exact ⟨t, (colExpand_ext_at_colPos_iff hm hw K b hsupp hsum i t _).mp hj'⟩
  · intro h i hi1 hi2
    obtain ⟨t, ht⟩ := h i hi1 hi2
    have hp : colPos b t.val < n := by
      have hle := colPos_mono b (show t.val ≤ w - 1 by omega) (by omega)
      rw [colPos_last hw b hsum] at hle; omega
    exact ⟨⟨colPos b t.val, hp⟩, (colExpand_ext_at_colPos_iff hm hw K b hsupp hsum i t hp).mpr ht⟩

private lemma colExpand_unifRowGaps {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    (K : Fin m × Fin w → ZMod 3) (b : Fin (w - 1) → ℕ)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    unifRowGaps (colExpand hm hw K b : Fin m × Fin n → ZMod 3) = unifRowGaps K := by
  classical
  unfold unifRowGaps
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h t₁ t₂
    have hp1 : colPos b t₁.val < n := by
      have hle := colPos_mono b (show t₁.val ≤ w - 1 by omega) (by omega)
      rw [colPos_last hw b hsum] at hle; omega
    have hp2 : colPos b t₂.val < n := by
      have hle := colPos_mono b (show t₂.val ≤ w - 1 by omega) (by omega)
      rw [colPos_last hw b hsum] at hle; omega
    have h1 := h ⟨colPos b t₁.val, hp1⟩ ⟨colPos b t₂.val, hp2⟩
    rw [colExpand_vdiff, colExpand_vdiff, locateCol_colPos, locateCol_colPos] at h1
    exact h1
  · intro h c₁ c₂
    rw [colExpand_vdiff, colExpand_vdiff]
    exact h (locateCol hw b c₁.val) (locateCol hw b c₂.val)

/-- 从任意染色 c 提取列间隙向量 b(t) = q(t+1) - q(t) - 1。 -/
private noncomputable def colGapVec {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) : Fin (w - 1) → ℕ :=
  fun t =>
    ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val -
    ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val - 1

/-- colPos (colGapVec c) t 精确还原回活跃列位置 q(t)！ -/
private lemma colPos_colGapVec {m n : ℕ} (hn : 2 ≤ n) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) :
    ∀ t : ℕ, (ht : t < w) →
      colPos (colGapVec c hw) t = ((activeCols c).orderEmbOfFin hw ⟨t, ht⟩).val := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [colPos_zero, activeCols_emb_zero hn c hw]
  | succ k ih =>
    intro ht
    rw [colPos_succ (colGapVec c hw) (by omega), ih (by omega)]
    unfold colGapVec
    dsimp only
    have hlt : ((activeCols c).orderEmbOfFin hw ⟨k, by omega⟩).val <
        ((activeCols c).orderEmbOfFin hw ⟨k + 1, ht⟩).val :=
      ((activeCols c).orderEmbOfFin hw).strictMono (show (⟨k, by omega⟩ : Fin w) < ⟨k + 1, ht⟩ by
        show k < k + 1; omega)
    omega

private lemma sum_colGapVec {m n : ℕ} (hn : 2 ≤ n) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) :
    w + ∑ s : Fin (w - 1), colGapVec c hw s = n := by
  have hw2 : 2 ≤ w := by rw [← hw]; exact two_le_card_activeCols hn c
  have h1 := colPos_colGapVec hn c hw (w - 1) (by omega)
  rw [activeCols_emb_last hn c hw] at h1
  unfold colPos at h1
  have hfilt : Finset.univ.filter (fun s : Fin (w - 1) => s.val < w - 1) = Finset.univ := by
    ext s; simp
  rw [hfilt] at h1
  omega

/-- 从染色 c 提取累积列平移偏移量。 -/
private noncomputable def rawColShift {m n : ℕ} (hm : 2 ≤ m) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) (t : ℕ) : ZMod 3 :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t),
    if _h : ((activeCols c).orderEmbOfFin hw ⟨s.val, by omega⟩).val + 1 <
            ((activeCols c).orderEmbOfFin hw ⟨s.val + 1, by omega⟩).val then
      ((((activeCols c).orderEmbOfFin hw ⟨s.val + 1, by omega⟩).val -
        ((activeCols c).orderEmbOfFin hw ⟨s.val, by omega⟩).val - 1 : ℕ) : ZMod 3) *
        (c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨s.val, by omega⟩).val + 1, by
          have := ((activeCols c).orderEmbOfFin hw ⟨s.val + 1, by omega⟩).isLt; omega⟩) -
         c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨s.val, by omega⟩))
    else 0

private lemma rawColShift_zero {m n : ℕ} (hm : 2 ≤ m) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) : rawColShift hm c hw 0 = 0 := by
  simp [rawColShift]

private lemma rawColShift_succ {m n : ℕ} (hm : 2 ≤ m) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) {t : ℕ} (ht : t < w - 1) :
    rawColShift hm c hw (t + 1) = rawColShift hm c hw t +
      if _h : ((activeCols c).orderEmbOfFin hw ⟨t, by omega⟩).val + 1 <
              ((activeCols c).orderEmbOfFin hw ⟨t + 1, by omega⟩).val then
        ((((activeCols c).orderEmbOfFin hw ⟨t + 1, by omega⟩).val -
          ((activeCols c).orderEmbOfFin hw ⟨t, by omega⟩).val - 1 : ℕ) : ZMod 3) *
          (c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨t, by omega⟩).val + 1, by
            have := ((activeCols c).orderEmbOfFin hw ⟨t + 1, by omega⟩).isLt; omega⟩) -
           c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t, by omega⟩))
      else 0 := by
  unfold rawColShift
  have hfilt : Finset.univ.filter (fun s : Fin (w - 1) => s.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin (w - 1) => s.val < t)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : s.val = t
      · left; exact Fin.ext he
      · right; omega
    · rintro (rfl | h)
      · dsimp; omega
      · omega
  have hnot : (⟨t, ht⟩ : Fin (w - 1)) ∉ Finset.univ.filter (fun s : Fin (w - 1) => s.val < t) := by
    simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- 从染色 c 提取列压缩核心 colCore(c) : Fin m × Fin w → ZMod 3。 -/
private noncomputable def colCore {m n : ℕ} (hm : 2 ≤ m) (c : Fin m × Fin n → ZMod 3)
    {w : ℕ} (hw : (activeCols c).card = w) : Fin m × Fin w → ZMod 3 :=
  fun u => c (u.1, (activeCols c).orderEmbOfFin hw u.2) - rawColShift hm c hw u.2.val

/-- colCore 的相邻列横向色差公式：始终等于原染色在 q(t) 处的右步差！ -/
private lemma colCore_hdiff {m n : ℕ} (hm : 2 ≤ m) {c : Fin m × Fin n → ZMod 3}
    (hc : IsProper c) {w : ℕ} (hw : (activeCols c).card = w)
    (i : Fin m) (t : Fin (w - 1)) :
    colCore hm c hw (i, ⟨t.val + 1, by omega⟩) - colCore hm c hw (i, ⟨t.val, by omega⟩) =
      c (i, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
        have hlt : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val <
            ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val :=
          ((activeCols c).orderEmbOfFin hw).strictMono (show (⟨t.val, by omega⟩ : Fin w) < ⟨t.val + 1, by omega⟩ by
            show t.val < t.val + 1; omega)
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩) -
      c (i, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩) := by
  unfold colCore
  dsimp only
  rw [rawColShift_succ hm c hw t.isLt]
  set q := (activeCols c).orderEmbOfFin hw
  set q0 := (q ⟨t.val, by omega⟩).val
  set q1 := (q ⟨t.val + 1, by omega⟩).val
  have hlt : q0 < q1 :=
    q.strictMono (show (⟨t.val, by omega⟩ : Fin w) < ⟨t.val + 1, by omega⟩ by
      show t.val < t.val + 1; omega)
  have hq1_lt : q1 < n := (q ⟨t.val + 1, by omega⟩).isLt
  by_cases hgap : q0 + 1 < q1
  · rw [dif_pos hgap]
    obtain ⟨hstep, hlin⟩ := activeCols_gap_linear hm hc hw t hgap
    have hq1_eq := hlin i (q1 - q0) (by change q0 + (q1 - q0) ≤ q1; omega)
    have hfin1 : (⟨q0 + (q1 - q0), by omega⟩ : Fin n) = q ⟨t.val + 1, by omega⟩ :=
      Fin.ext (by show q0 + (q1 - q0) = q1; omega)
    rw [hfin1] at hq1_eq
    have hstep0 := hstep i 0 (by change q0 + 0 + 1 ≤ q1; omega)
    have hfin01 : (⟨q0 + 0 + 1, by omega⟩ : Fin n) = ⟨q0 + 1, by omega⟩ :=
      Fin.ext (by show q0 + 0 + 1 = q0 + 1; omega)
    have hfin00 : (⟨q0 + 0, by omega⟩ : Fin n) = q ⟨t.val, by omega⟩ :=
      Fin.ext (by show q0 + 0 = q0; omega)
    rw [hfin01, hfin00] at hstep0
    rw [hq1_eq, ← hstep0]
    have hnat : q1 - q0 = (q1 - q0 - 1) + 1 := by omega
    rw [hnat]
    push_cast
    ring
  · rw [dif_neg hgap]
    have hfin1 : q ⟨t.val + 1, by omega⟩ = ⟨q0 + 1, by omega⟩ :=
      Fin.ext (by show q1 = q0 + 1; omega)
    have hc1 : c (i, q ⟨t.val + 1, by omega⟩) = c (i, ⟨q0 + 1, by omega⟩) :=
      congrArg (fun x => c (i, x)) hfin1
    rw [hc1]
    ring

/-- colCore 的支撑性质：若 colGapVec c t > 0，则 t 必为 colCore c 的一致列间隙！ -/
private lemma colCore_supp {m n : ℕ} (hm : 2 ≤ m) {c : Fin m × Fin n → ZMod 3}
    (hc : IsProper c) {w : ℕ} (hw : (activeCols c).card = w)
    (t : Fin (w - 1)) (hpos : 0 < colGapVec c hw t) :
    isUnifColGap (colCore hm c hw) t := by
  intro r₁ r₂
  rw [colCore_hdiff hm hc hw r₁ t, colCore_hdiff hm hc hw r₂ t]
  have hgap : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1 <
      ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).val := by
    unfold colGapVec at hpos; omega
  obtain ⟨hstep, _⟩ := activeCols_gap_linear hm hc hw t hgap
  have h1 := hstep r₁ 0 (by omega)
  have h2 := hstep r₂ 0 (by omega)
  have hfin01 : (⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 0 + 1, by
      have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩ : Fin n) =
      ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
        have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩ :=
    Fin.ext (by simp)
  have hfin00 : (⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 0, by
      have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, by omega⟩).isLt; omega⟩ : Fin n) =
      (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩ :=
    Fin.ext (by simp)
  rw [hfin01, hfin00] at h1 h2
  exact h1.trans h2.symm

/-- 关键核心复原恒等式：colExpand (colCore c) (colGapVec c) = c！ -/
private lemma colExpand_colCore {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    {w : ℕ} (hw : (activeCols c).card = w) :
    colExpand hm (show 2 ≤ w by rw [← hw]; exact two_le_card_activeCols hn c)
      (colCore hm c hw) (colGapVec c hw) = c := by
  have hw2 : 2 ≤ w := by rw [← hw]; exact two_le_card_activeCols hn c
  -- 先证 colShift (colCore c) (colGapVec c) = rawColShift c
  have hshift : ∀ t : ℕ, t < w →
      colShift hm (colCore hm c hw) (colGapVec c hw) t = rawColShift hm c hw t := by
    intro t
    induction t with
    | zero => intro _; rw [colShift_zero, rawColShift_zero]
    | succ k ih =>
      intro hk
      rw [colShift_succ hm (colCore hm c hw) (colGapVec c hw) (by omega),
          rawColShift_succ hm c hw (by omega), ih (by omega)]
      congr 1
      by_cases hgap : ((activeCols c).orderEmbOfFin hw ⟨k, by omega⟩).val + 1 <
          ((activeCols c).orderEmbOfFin hw ⟨k + 1, hk⟩).val
      · rw [dif_pos hgap]
        rw [colCore_hdiff hm hc hw ⟨0, by omega⟩ ⟨k, by omega⟩]
        simp only [colGapVec]
      · rw [dif_neg hgap]
        have hb0 : colGapVec c hw ⟨k, by omega⟩ = 0 := by
          unfold colGapVec; dsimp; omega
        rw [hb0]; simp
  funext u
  rcases u with ⟨i, j⟩
  set b := colGapVec c hw
  set t := locateCol hw2 b j.val
  have hpos_t : colPos b t.val = ((activeCols c).orderEmbOfFin hw t).val := by
    simpa [Fin.eta] using colPos_colGapVec hn c hw t.val t.isLt
  have hle : colPos b t.val ≤ j.val := colPos_locateCol_le hw2 b j.val
  unfold colExpand
  dsimp only
  by_cases ht1 : t.val + 1 < w
  · rw [dif_pos ht1]
    rw [hshift t.val t.isLt]
    unfold colCore
    dsimp only
    by_cases hzero : j.val = colPos b t.val
    · have hj_eq : j = (activeCols c).orderEmbOfFin hw t := Fin.ext (by rw [hzero, hpos_t])
      have hsub0 : j.val - colPos b t.val = 0 := by omega
      have hc_eq : c (i, j) = c (i, (activeCols c).orderEmbOfFin hw t) :=
        congrArg (fun x => c (i, x)) hj_eq
      rw [hsub0, hc_eq]
      change c (i, (activeCols c).orderEmbOfFin hw t) - rawColShift hm c hw t.val +
          rawColShift hm c hw t.val + (0 : ℕ) * _ = c (i, (activeCols c).orderEmbOfFin hw t)
      simp
    · have hhi : j.val < colPos b (t.val + 1) := lt_colPos_locateCol_succ hw2 b j.val ht1
      have hpos_t1 : colPos b (t.val + 1) = ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩).val :=
        colPos_colGapVec hn c hw (t.val + 1) ht1
      have hgap : ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1 <
          ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩).val := by
        simp only [Fin.eta]; omega
      obtain ⟨_, hlin⟩ := activeCols_gap_linear hm hc hw ⟨t.val, by omega⟩ hgap
      have hlin_j := hlin i (j.val - colPos b t.val) (by simp only [Fin.eta]; omega)
      have hfin_j : (⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + (j.val - colPos b t.val),
          by have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩).isLt; simp only [Fin.eta]; omega⟩ : Fin n) = j :=
        Fin.ext (by show ((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + (j.val - colPos b t.val) = j.val; simp only [Fin.eta]; omega)
      rw [hfin_j] at hlin_j
      have hhd := colCore_hdiff hm hc hw ⟨0, by omega⟩ ⟨t.val, by omega⟩
      have hhd' : colCore hm c hw (⟨0, by omega⟩, ⟨t.val + 1, ht1⟩) - colCore hm c hw (⟨0, by omega⟩, t) =
          c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
            have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩).isLt; omega⟩) -
          c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩) := by
        simpa only [Fin.eta] using hhd
      have hhd'' : (c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩) -
          rawColShift hm c hw (t.val + 1)) -
          (c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw t) - rawColShift hm c hw t.val) =
          c (⟨0, by omega⟩, ⟨((activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩).val + 1, by
            have := ((activeCols c).orderEmbOfFin hw ⟨t.val + 1, ht1⟩).isLt; omega⟩) -
          c (⟨0, by omega⟩, (activeCols c).orderEmbOfFin hw ⟨t.val, by omega⟩) := hhd'
      rw [hhd'', hlin_j]
      simp only [Fin.eta]
      ring
  · rw [dif_neg ht1]
    rw [hshift t.val t.isLt]
    unfold colCore
    dsimp only
    have hlast : t.val = w - 1 := by omega
    have hlast_pos : colPos b t.val = n - 1 := by
      rw [hlast, colPos_last hw2 b (sum_colGapVec hn c hw)]
    have hj_eq : j = (activeCols c).orderEmbOfFin hw t := by
      ext; rw [← hpos_t]; omega
    have hc_eq : c (i, j) = c (i, (activeCols c).orderEmbOfFin hw t) :=
      congrArg (fun x => c (i, x)) hj_eq
    rw [hc_eq]
    ring

/-- colCore 的合法染色、定锚性与无惰性内列性质。 -/
private lemma colCore_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hanch : IsAnchored c) (hc : IsProper c)
    {w : ℕ} (hw : (activeCols c).card = w) :
    IsAnchored (colCore hm c hw) ∧ IsProper (colCore hm c hw) ∧
    HasNoInertCols (colCore hm c hw) := by
  classical
  have hw2 : 2 ≤ w := by rw [← hw]; exact two_le_card_activeCols hn c
  have hK_anch : IsAnchored (colCore hm c hw) := by
    intro u h1 h2
    unfold colCore
    rw [h2, rawColShift_zero, sub_zero]
    apply hanch _ h1
    have hfin : u.2 = ⟨0, by omega⟩ := Fin.ext h2
    rw [hfin]
    exact activeCols_emb_zero hn c hw
  have hK_prop : IsProper (colCore hm c hw) := by
    intro u v huv
    rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have ht1 : u.2.val + 1 < w := by omega
      have hv : v = (u.1, ⟨u.2.val + 1, ht1⟩) :=
        Prod.ext h1.symm (Fin.ext (by show v.2.val = u.2.val + 1; omega))
      rw [hv]
      intro heq
      have hdiff := colCore_hdiff hm hc hw u.1 ⟨u.2.val, by omega⟩
      have h0 : colCore hm c hw (u.1, ⟨u.2.val + 1, ht1⟩) -
          colCore hm c hw (u.1, ⟨u.2.val, by omega⟩) = 0 := by
        have hfin : (⟨u.2.val, by omega⟩ : Fin w) = u.2 := Fin.eta u.2 _
        rw [hfin, ← heq, sub_self]
      rw [h0] at hdiff
      have hne := proper_horiz hc u.1 (show ((activeCols c).orderEmbOfFin hw u.2).val + 1 < n by
        have hlt : ((activeCols c).orderEmbOfFin hw u.2).val <
            ((activeCols c).orderEmbOfFin hw ⟨u.2.val + 1, ht1⟩).val :=
          ((activeCols c).orderEmbOfFin hw).strictMono (show u.2 < ⟨u.2.val + 1, ht1⟩ by
            show u.2.val < u.2.val + 1; omega)
        have := ((activeCols c).orderEmbOfFin hw ⟨u.2.val + 1, ht1⟩).isLt; omega)
      simp only [Fin.eta] at hne hdiff
      exact hne (sub_eq_zero.mp hdiff.symm).symm
    · have ht1 : v.2.val + 1 < w := by omega
      have hu : u = (v.1, ⟨v.2.val + 1, ht1⟩) :=
        Prod.ext h1 (Fin.ext (by show u.2.val = v.2.val + 1; omega))
      rw [hu]
      intro heq
      have hdiff := colCore_hdiff hm hc hw v.1 ⟨v.2.val, by omega⟩
      have h0 : colCore hm c hw (v.1, ⟨v.2.val + 1, ht1⟩) -
          colCore hm c hw (v.1, ⟨v.2.val, by omega⟩) = 0 := by
        have hfin : (⟨v.2.val, by omega⟩ : Fin w) = v.2 := Fin.eta v.2 _
        rw [hfin, heq, sub_self]
      rw [h0] at hdiff
      have hne := proper_horiz hc v.1 (show ((activeCols c).orderEmbOfFin hw v.2).val + 1 < n by
        have hlt : ((activeCols c).orderEmbOfFin hw v.2).val <
            ((activeCols c).orderEmbOfFin hw ⟨v.2.val + 1, ht1⟩).val :=
          ((activeCols c).orderEmbOfFin hw).strictMono (show v.2 < ⟨v.2.val + 1, ht1⟩ by
            show v.2.val < v.2.val + 1; omega)
        have := ((activeCols c).orderEmbOfFin hw ⟨v.2.val + 1, ht1⟩).isLt; omega)
      simp only [Fin.eta] at hne hdiff
      exact hne (sub_eq_zero.mp hdiff.symm).symm
    · have hi1 : u.1.val + 1 < m := by omega
      have hv : v = (⟨u.1.val + 1, hi1⟩, u.2) :=
        Prod.ext (Fin.ext (by show v.1.val = u.1.val + 1; omega)) h2.symm
      rw [hv]
      intro heq
      unfold colCore at heq
      have heq' := sub_left_inj.mp heq
      have hne := proper_vert hc hi1 ((activeCols c).orderEmbOfFin hw u.2)
      simp only [Fin.eta] at hne
      exact hne heq'
    · have hi1 : v.1.val + 1 < m := by omega
      have hu : u = (⟨v.1.val + 1, hi1⟩, v.2) :=
        Prod.ext (Fin.ext (by show u.1.val = v.1.val + 1; omega)) h2
      rw [hu]
      intro heq
      unfold colCore at heq
      have heq' := sub_left_inj.mp heq
      have hne := proper_vert hc hi1 ((activeCols c).orderEmbOfFin hw v.2)
      simp only [Fin.eta] at hne
      exact hne heq'.symm
  have hK_cols : HasNoInertCols (colCore hm c hw) := by
    intro t ht0 ht1
    let q := (activeCols c).orderEmbOfFin hw
    have hmem : q t ∈ activeCols c := Finset.orderEmbOfFin_mem (activeCols c) hw t
    have hprop := (Finset.mem_filter.mp hmem).2
    have hq_gt0 : 0 < (q t).val := by
      have hlt : q ⟨0, by omega⟩ < q t := q.strictMono (show (⟨0, by omega⟩ : Fin w) < t by
        show 0 < t.val; omega)
      have h0 := activeCols_emb_zero hn c hw
      have hlt' : (q ⟨0, by omega⟩).val < (q t).val := hlt
      omega
    have hq_lt : (q t).val + 1 < n := by
      have hlt : q t < q ⟨w - 1, by omega⟩ := q.strictMono (show t < ⟨w - 1, by omega⟩ by
        show t.val < w - 1; omega)
      have h1 := activeCols_emb_last hn c hw
      have hlt' : (q t).val < (q ⟨w - 1, by omega⟩).val := hlt
      omega
    rcases hprop with h0 | hn1 | ⟨i, hi⟩
    · omega
    · omega
    · refine ⟨i, ?_⟩
      have hexp := colExpand_colCore hm hn hc hw
      have hpos : colPos (colGapVec c hw) t.val = (q t).val := colPos_colGapVec hn c hw t.val t.isLt
      have hi' : isExtremum (colExpand hm hw2 (colCore hm c hw) (colGapVec c hw) : Fin m × Fin n → ZMod 3)
          (i, ⟨colPos (colGapVec c hw) t.val, by omega⟩) := by
        rw [hexp]
        convert hi using 2
        exact Fin.ext hpos
      exact (colExpand_ext_at_colPos_iff hm hw2 (colCore hm c hw) (colGapVec c hw)
        (colCore_supp hm hc hw) (sum_colGapVec hn c hw) i t (by omega)).mp hi'
  exact ⟨hK_anch, hK_prop, hK_cols⟩

/-- 反向还原恒等式：对列展开再做 colCore 和 colGapVec，精确还原回 (K, b)！ -/
private lemma colCore_colExpand_eq {m w n : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {K : Fin m × Fin w → ZMod 3} (hK : IsProper K) (hcore : HasNoInertCols K)
    (b : Fin (w - 1) → ℕ)
    (hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
    (hsum : w + ∑ s : Fin (w - 1), b s = n) :
    let c : Fin m × Fin n → ZMod 3 := colExpand hm hw K b
    ∃ hw' : (activeCols c).card = w,
      colCore hm c hw' = K ∧ colGapVec c hw' = b := by
  classical
  let c : Fin m × Fin n → ZMod 3 := colExpand hm hw K b
  let f : Fin w ↪o Fin n :=
    ⟨⟨fun t => ⟨colPos b t.val, by
        have hle := colPos_mono b (show t.val ≤ w - 1 by omega) (by omega)
        rw [colPos_last hw b hsum] at hle; omega⟩,
      fun t₁ t₂ h => by
        have hv : colPos b t₁.val = colPos b t₂.val := congrArg Fin.val h
        have h1 := locateCol_colPos hw b t₁
        have h2 := locateCol_colPos hw b t₂
        rw [hv] at h1
        exact h1.symm.trans h2⟩,
     fun {t₁ t₂} => by
       constructor
       · intro h
         by_contra hlt
         have hgt : t₂.val < t₁.val := by
           have : t₂ < t₁ := lt_of_not_ge hlt
           exact this
         have hlt' := colPos_strictMono b hgt t₁.isLt
         have hle' : colPos b t₁.val ≤ colPos b t₂.val := h
         omega
       · intro h
         exact colPos_mono b h t₂.isLt⟩
  have hact : activeCols c = Finset.univ.image (fun t : Fin w => f t) :=
    activeCols_colExpand hm hw hK hcore b hsupp hsum
  have hw' : (activeCols c).card = w := by
    rw [hact, Finset.card_image_of_injective _ f.injective]
    simp
  -- 唯一单调嵌入相等：(activeCols c).orderEmbOfFin hw' = f
  have hemb : (activeCols c).orderEmbOfFin hw' = f := by
    have hrange_eq : Set.range ((activeCols c).orderEmbOfFin hw') = Set.range f := by
      rw [Finset.range_orderEmbOfFin (activeCols c) hw', hact]
      ext x; simp
    -- 两个值域相同的严格单调嵌入在 Fin w 上逐点相等（对下标做归纳）
    have hpt : ∀ k : ℕ, (hk : k < w) → (activeCols c).orderEmbOfFin hw' ⟨k, hk⟩ = f ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let g := (activeCols c).orderEmbOfFin hw'
        apply le_antisymm
        · by_contra hgt
          have hlt : f ⟨k, hk⟩ < g ⟨k, hk⟩ := lt_of_not_ge hgt
          have hmem : f ⟨k, hk⟩ ∈ Set.range g := by rw [hrange_eq]; exact ⟨⟨k, hk⟩, rfl⟩
          rcases hmem with ⟨s, hs⟩
          have hslt : s < ⟨k, hk⟩ := by rw [← g.lt_iff_lt, hs]; exact hlt
          have hsval : s.val < k := hslt
          have heq_s : g s = f s := by
            have := ih s.val hsval s.isLt
            simpa [g, Fin.eta] using this
          have hfs_lt : f s < f ⟨k, hk⟩ := f.strictMono hslt
          rw [← heq_s, hs] at hfs_lt
          exact lt_irrefl _ hfs_lt
        · by_contra hgt
          have hlt : g ⟨k, hk⟩ < f ⟨k, hk⟩ := lt_of_not_ge hgt
          have hmem : g ⟨k, hk⟩ ∈ Set.range f := by rw [← hrange_eq]; exact ⟨⟨k, hk⟩, rfl⟩
          rcases hmem with ⟨s, hs⟩
          have hslt : s < ⟨k, hk⟩ := by rw [← f.lt_iff_lt, hs]; exact hlt
          have hsval : s.val < k := hslt
          have heq_s : g s = f s := by
            have := ih s.val hsval s.isLt
            simpa [g, Fin.eta] using this
          have hgs_lt : g s < g ⟨k, hk⟩ := g.strictMono hslt
          rw [heq_s, hs] at hgs_lt
          exact lt_irrefl _ hgs_lt
    ext t
    exact congrArg Fin.val (hpt t.val t.isLt)
  have hb_eq : colGapVec c hw' = b := by
    funext t
    unfold colGapVec
    rw [hemb]
    change colPos b (t.val + 1) - colPos b t.val - 1 = b t
    rw [colPos_succ b t.isLt]
    simp only [Fin.eta]
    omega
  have hshift_eq : ∀ t : ℕ, t < w → rawColShift hm c hw' t = colShift hm K b t := by
    intro t
    induction t with
    | zero => intro _; rw [rawColShift_zero, colShift_zero]
    | succ k ih =>
      intro hk
      rw [rawColShift_succ hm c hw' (by omega), colShift_succ hm K b (by omega), ih (by omega)]
      congr 1
      have hq0 : ((activeCols c).orderEmbOfFin hw' ⟨k, by omega⟩).val = colPos b k := by
        rw [hemb]; rfl
      have hq1 : ((activeCols c).orderEmbOfFin hw' ⟨k + 1, hk⟩).val = colPos b (k + 1) := by
        rw [hemb]; rfl
      by_cases hgap : ((activeCols c).orderEmbOfFin hw' ⟨k, by omega⟩).val + 1 <
          ((activeCols c).orderEmbOfFin hw' ⟨k + 1, hk⟩).val
      · rw [dif_pos hgap]
        have hdiff_sub : ((activeCols c).orderEmbOfFin hw' ⟨k + 1, hk⟩).val -
            ((activeCols c).orderEmbOfFin hw' ⟨k, by omega⟩).val - 1 = b ⟨k, by omega⟩ := by
          rw [hq0, hq1, colPos_succ b (by omega)]; omega
        rw [hdiff_sub]
        congr 1
        have hloc : locateCol hw b ((activeCols c).orderEmbOfFin hw' ⟨k, by omega⟩).val = ⟨k, by omega⟩ := by
          rw [hq0]; exact locateCol_colPos hw b ⟨k, by omega⟩
        have hd := colExpand_hdiff hm hw K b hsupp hsum ⟨0, by omega⟩
          (show ((activeCols c).orderEmbOfFin hw' ⟨k, by omega⟩).val + 1 < n by
            have := ((activeCols c).orderEmbOfFin hw' ⟨k + 1, hk⟩).isLt; omega)
          (t := ⟨k, by omega⟩) (by show k + 1 < w; omega) hloc
        simpa [c, Fin.eta] using hd
      · rw [dif_neg hgap]
        have hb0 : b ⟨k, by omega⟩ = 0 := by
          rw [hq0, hq1, colPos_succ b (by omega)] at hgap
          omega
        rw [hb0]; simp
  have hK_eq : colCore hm c hw' = K := by
    funext ⟨i, t⟩
    unfold colCore
    dsimp only
    rw [hemb, hshift_eq t.val t.isLt]
    change colExpand hm hw K b (i, ⟨colPos b t.val, _⟩) - colShift hm K b t.val = K (i, t)
    rw [colExpand_at_colPos hm hw K b i t _]
    ring
  exact ⟨hw', hK_eq, hb_eq⟩

/-! ### 6. 单方向列展开计数主定理（带可保持的行谓词 P） -/

private theorem card_col_decomp {d m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (P : ∀ {w : ℕ}, (Fin m × Fin w → ZMod 3) → Prop)
    (hP_pres : ∀ {w : ℕ} (hw : 2 ≤ w) (K : Fin m × Fin w → ZMod 3)
      (_hK : IsProper K) (b : Fin (w - 1) → ℕ)
      (_hsupp : ∀ s : Fin (w - 1), 0 < b s → isUnifColGap K s)
      (_hsum : w + ∑ s : Fin (w - 1), b s = n),
      P (colExpand hm hw K b : Fin m × Fin n → ZMod 3) ↔ P K) :
    Nat.card {c : Fin m × Fin n → ZMod 3 //
      IsAnchored c ∧ IsProper c ∧ extremumCount c = d ∧ P c} =
    ∑ w₂ ∈ Finset.Icc 2 d,
      ∑ gC ∈ Finset.range w₂,
        Nat.card {K : Fin m × Fin w₂ → ZMod 3 //
          IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
          extremumCount K = d ∧ unifColGaps K = gC ∧ P K} * gapMult w₂ gC n := by
  classical
  -- 构造总 Sigma 类型：先选 (w₂, gC)，再选列核心 K，最后选展开向量 b
  let CoreType (w₂ gC : ℕ) := {K : Fin m × Fin w₂ → ZMod 3 //
    IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
    extremumCount K = d ∧ unifColGaps K = gC ∧ P K}
  let GapType (w₂ : ℕ) (K : Fin m × Fin w₂ → ZMod 3) :=
    {b : Fin (w₂ - 1) → ℕ //
      (∀ s : Fin (w₂ - 1), 0 < b s → isUnifColGap K s) ∧ w₂ + ∑ s : Fin (w₂ - 1), b s = n}
  -- 用紧凑的依赖 Sigma 类型，直接匹配 Finset.Icc 2 d 与 Finset.range w₂
  let R := Σ (w₂ : Finset.Icc 2 d), Σ (gC : Finset.range w₂.1),
    Σ (K : CoreType w₂.1 gC.1), GapType w₂.1 K.1
  have hfinGap : ∀ (w₂ : ℕ) (K : Fin m × Fin w₂ → ZMod 3), Finite (GapType w₂ K) := by
    intro w₂ K
    refine Finite.of_injective (fun x => (fun s => (⟨x.1 s, by
      have hle : x.1 s ≤ ∑ t : Fin (w₂ - 1), x.1 t :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      omega⟩ : Fin (n + 1)))) ?_
    intro x y h
    ext s; exact congrArg Fin.val (congrFun h s)
  have heq : {c : Fin m × Fin n → ZMod 3 //
      IsAnchored c ∧ IsProper c ∧ extremumCount c = d ∧ P c} ≃ R :=
    { toFun := fun ⟨c, hanch, hprop, hext, hPc⟩ =>
        let w₂ := (activeCols c).card
        have hw2_lo : 2 ≤ w₂ := two_le_card_activeCols hn c
        have hw2_hi : w₂ ≤ d := hext ▸ card_activeCols_le_extremumCount hm hn hprop
        let K := colCore hm c (rfl : (activeCols c).card = w₂)
        let b := colGapVec c (rfl : (activeCols c).card = w₂)
        have hKprops := colCore_properties hm hn hanch hprop (rfl : (activeCols c).card = w₂)
        have hsupp := colCore_supp hm hprop (rfl : (activeCols c).card = w₂)
        have hsum := sum_colGapVec hn c (rfl : (activeCols c).card = w₂)
        have hexp : colExpand hm hw2_lo K b = c := colExpand_colCore hm hn hprop rfl
        have hK_ext : extremumCount K = d := by
          rw [← colExpand_extremumCount hm hw2_lo hKprops.2.1 b hsupp hsum, hexp, hext]
        have hK_P : P K := by
          rw [← hP_pres hw2_lo K hKprops.2.1 b hsupp hsum, hexp]; exact hPc
        have hgC_lt : unifColGaps K < w₂ := by
          have hle : unifColGaps K ≤ (Finset.univ : Finset (Fin (w₂ - 1))).card := by
            unfold unifColGaps
            exact Finset.card_filter_le _ _
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        ⟨⟨w₂, Finset.mem_Icc.mpr ⟨hw2_lo, hw2_hi⟩⟩,
         ⟨unifColGaps K, Finset.mem_range.mpr hgC_lt⟩,
         ⟨K, hKprops.1, hKprops.2.1, hKprops.2.2, hK_ext, rfl, hK_P⟩,
         ⟨b, hsupp, hsum⟩⟩
      invFun := fun ⟨⟨w₂, hw₂⟩, ⟨gC, _⟩, ⟨K, hKanch, hKprop, _, hKext, _, hKP⟩, ⟨b, hsupp, hsum⟩⟩ =>
        have hw2_lo : 2 ≤ w₂ := (Finset.mem_Icc.mp hw₂).1
        ⟨colExpand hm hw2_lo K b,
         colExpand_anchored hm hw2_lo hKanch b,
         colExpand_proper hm hw2_lo hKprop b hsupp hsum,
         by rw [colExpand_extremumCount hm hw2_lo hKprop b hsupp hsum]; exact hKext,
         (hP_pres hw2_lo K hKprop b hsupp hsum).mpr hKP⟩
      left_inv := fun ⟨c, _, hprop, _, _⟩ => by
        apply Subtype.ext
        exact colExpand_colCore hm hn hprop rfl
      right_inv := fun ⟨⟨w₂, hw₂⟩, ⟨gC, hgC⟩, ⟨K, hKanch, hKprop, hKcols, hKext, hKgC, hKP⟩,
          ⟨b, hsupp, hsum⟩⟩ => by
        have hw2_lo : 2 ≤ w₂ := (Finset.mem_Icc.mp hw₂).1
        obtain ⟨hw', hKeq, hbeq⟩ := colCore_colExpand_eq hm hw2_lo hKprop hKcols b hsupp hsum
        set c : Fin m × Fin n → ZMod 3 := colExpand hm hw2_lo K b
        -- 依赖 Sigma 逐层相等证明：用一般化的辅助等式一次性消除依赖类型！
        have hstep : ∀ (w' : ℕ) (hw_eq : (activeCols c).card = w') (hw_eq2 : w' = w₂)
            (hw'_mem : w' ∈ Finset.Icc 2 d)
            (g' : ℕ) (hg'_eq : g' = gC) (hg'_mem : g' ∈ Finset.range w')
            (K' : CoreType w' g') (hK' : HEq K'.1 K)
            (b' : GapType w' K'.1) (hb' : HEq b'.1 b),
            (⟨⟨w', hw'_mem⟩, ⟨g', hg'_mem⟩, K', b'⟩ : R) =
              ⟨⟨w₂, hw₂⟩, ⟨gC, hgC⟩, ⟨K, hKanch, hKprop, hKcols, hKext, hKgC, hKP⟩, ⟨b, hsupp, hsum⟩⟩ := by
          rintro _ _ rfl _ _ rfl _ ⟨K', _⟩ hK' ⟨b', _⟩ hb'
          have hKe : K' = K := eq_of_heq hK'
          subst hKe
          have hbe : b' = b := eq_of_heq hb'
          subst hbe
          rfl
        have hw'c : (activeCols c).card = w₂ := hw'
        have hKeqc : colCore hm c hw'c = K := hKeq
        have hbeqc : colGapVec c hw'c = b := hbeq
        have hmain : ∀ (w' : ℕ) (heq_card : (activeCols c).card = w') (hw_eq : w' = w₂)
            (hKeq' : colCore hm c heq_card ≍ K) (hbeq' : colGapVec c heq_card ≍ b)
            (hg_eq : unifColGaps (colCore hm c heq_card) = gC)
            (hw'_mem : w' ∈ Finset.Icc 2 d)
            (hg'_mem : unifColGaps (colCore hm c heq_card) ∈ Finset.range w')
            (hK_p : IsAnchored (colCore hm c heq_card) ∧ IsProper (colCore hm c heq_card) ∧
              HasNoInertCols (colCore hm c heq_card) ∧ extremumCount (colCore hm c heq_card) = d ∧
              unifColGaps (colCore hm c heq_card) = unifColGaps (colCore hm c heq_card) ∧ P (colCore hm c heq_card))
            (hb_p : (∀ s : Fin (w' - 1), 0 < colGapVec c heq_card s → isUnifColGap (colCore hm c heq_card) s) ∧
              w' + ∑ s : Fin (w' - 1), colGapVec c heq_card s = n),
            (⟨⟨w', hw'_mem⟩, ⟨unifColGaps (colCore hm c heq_card), hg'_mem⟩,
              ⟨colCore hm c heq_card, hK_p⟩, ⟨colGapVec c heq_card, hb_p⟩⟩ : R) =
              ⟨⟨w₂, hw₂⟩, ⟨gC, hgC⟩, ⟨K, hKanch, hKprop, hKcols, hKext, hKgC, hKP⟩, ⟨b, hsupp, hsum⟩⟩ := by
          intro w' heq_card hw_eq
          subst hw_eq
          intro hKeq' hbeq' hg_eq hw'_mem hg'_mem hK_p hb_p
          have hKe : colCore hm c heq_card = K := eq_of_heq hKeq'
          have hbe : colGapVec c heq_card = b := eq_of_heq hbeq'
          exact hstep w' heq_card rfl hw'_mem _ hg_eq hg'_mem ⟨colCore hm c heq_card, hK_p⟩
            (heq_of_eq hKe) ⟨colGapVec c heq_card, hb_p⟩ (heq_of_eq hbe)
        have htrans_card : ∀ (w₁ w₂' : ℕ) (h1 : (activeCols c).card = w₁) (h2 : (activeCols c).card = w₂')
            (K' : Fin m × Fin w₂' → ZMod 3) (b' : Fin (w₂' - 1) → ℕ)
            (hK12 : colCore hm c h2 = K') (hb12 : colGapVec c h2 = b') (hg12 : unifColGaps K' = gC),
            colCore hm c h1 ≍ K' ∧ colGapVec c h1 ≍ b' ∧ unifColGaps (colCore hm c h1) = gC := by
          rintro _ _ rfl rfl _ _ rfl rfl rfl
          exact ⟨HEq.rfl, HEq.rfl, rfl⟩
        obtain ⟨hK_heq, hb_heq, hg_eq⟩ := htrans_card (activeCols c).card w₂ rfl hw'c K b hKeqc hbeqc hKgC
        exact hmain (activeCols c).card rfl hw'c hK_heq hb_heq hg_eq _ _ _ _ }
  rw [Nat.card_congr heq]
  -- 展开 Sigma 类型的 Nat.card 为嵌套 Finset.sum
  let _ : ∀ (w₂ : ℕ) (K : Fin m × Fin w₂ → ZMod 3), Fintype (GapType w₂ K) :=
    fun w₂ K => Fintype.ofFinite _
  let _ : ∀ (w₂ gC : ℕ), Fintype (CoreType w₂ gC) := fun _ _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Finset.sum_coe_sort (Finset.Icc 2 d) (fun w₂ =>
    Fintype.card (Σ (gC : Finset.range w₂), Σ (K : CoreType w₂ gC.1), GapType w₂ K.1))]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  rw [Fintype.card_sigma]
  rw [Finset.sum_coe_sort (Finset.range w₂) (fun gC =>
    Fintype.card (Σ (K : CoreType w₂ gC), GapType w₂ K.1))]
  refine Finset.sum_congr rfl fun gC _ => ?_
  rw [Fintype.card_sigma]
  have hinner : ∀ K : CoreType w₂ gC, Fintype.card (GapType w₂ K.1) = gapMult w₂ gC n := by
    intro K
    rw [← Nat.card_eq_fintype_card]
    let S : Finset (Fin (w₂ - 1)) := Finset.univ.filter (fun s : Fin (w₂ - 1) => isUnifColGap K.1 s)
    have hScard : S.card = gC := by
      have hS_eq : S.card = unifColGaps K.1 := by
        unfold unifColGaps
        dsimp only [S]
        congr 1; ext s
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h => ⟨Finset.mem_univ _, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩
      rw [hS_eq]
      exact K.2.2.2.2.2.1
    have hGapEq : Nat.card (GapType w₂ K.1) =
        Nat.card {b : Fin (w₂ - 1) → ℕ // (∀ t, 0 < b t → t ∈ S) ∧ w₂ + ∑ t : Fin (w₂ - 1), b t = n} := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1, fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1 t ht⟩, x.2.2⟩
          invFun := fun x => ⟨x.1, fun t ht => (Finset.mem_filter.mp (x.2.1 t ht)).2, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hGapEq, natCard_gapVec w₂ n S, hScard]
  calc
    ∑ K : CoreType w₂ gC, Fintype.card (GapType w₂ K.1)
        = ∑ _K : CoreType w₂ gC, gapMult w₂ gC n := Finset.sum_congr rfl fun K _ => hinner K
    _ = Fintype.card (CoreType w₂ gC) * gapMult w₂ gC n := by simp
    _ = Nat.card (CoreType w₂ gC) * gapMult w₂ gC n := by rw [Nat.card_eq_fintype_card]

/-! ### 7. 两次应用单方向列展开 + 转置，证毕 H1 -/

private theorem h1_proof :
    ∀ d m n : ℕ, 4 ≤ d → 2 ≤ m → 2 ≤ n →
      degreeCount d m n =
        ∑ w₁ ∈ Finset.Icc 2 d,
          ∑ w₂ ∈ Finset.Icc 2 d,
            ∑ gR ∈ Finset.range w₁,
              ∑ gC ∈ Finset.range w₂,
                coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n := by
  intro d m n _hm4 hm hn
  -- 第一步：对列做展开，得到关于 (w₂, gC) 的列核心和
  have hStep1 : degreeCount d m n =
      ∑ w₂ ∈ Finset.Icc 2 d,
        ∑ gC ∈ Finset.range w₂,
          Nat.card {K : Fin m × Fin w₂ → ZMod 3 //
            IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
            extremumCount K = d ∧ unifColGaps K = gC ∧ True} * gapMult w₂ gC n := by
    have hdeg : degreeCount d m n =
        Nat.card {c : Fin m × Fin n → ZMod 3 //
          IsAnchored c ∧ IsProper c ∧ extremumCount c = d ∧ True} := by
      unfold degreeCount
      refine Nat.card_congr
        { toFun := fun ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, h3, trivial⟩
          invFun := fun ⟨c, h1, h2, h3, _⟩ => ⟨c, h1, h2, h3⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [hdeg]
    exact card_col_decomp (d := d) hm hn (fun _ => True) (fun _ _ _ _ _ _ => Iff.rfl)
  -- 第二步：对每个 (w₂, gC)，转置后再做列展开（即压缩原染色之行！）
  have hStep2 : ∀ w₂ ∈ Finset.Icc 2 d, ∀ gC ∈ Finset.range w₂,
      Nat.card {K : Fin m × Fin w₂ → ZMod 3 //
        IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
        extremumCount K = d ∧ unifColGaps K = gC ∧ True} =
      ∑ w₁ ∈ Finset.Icc 2 d,
        ∑ gR ∈ Finset.range w₁,
          coreCount d w₁ w₂ gR gC * gapMult w₁ gR m := by
    intro w₂ hw₂ gC _
    have hw2_lo : 2 ≤ w₂ := (Finset.mem_Icc.mp hw₂).1
    -- 转置双射：Fin m × Fin w₂ 上的列核心 ≃ Fin w₂ × Fin m 上的行核心
    have htrans1 :
        Nat.card {K : Fin m × Fin w₂ → ZMod 3 //
          IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
          extremumCount K = d ∧ unifColGaps K = gC ∧ True} =
        Nat.card {K' : Fin w₂ × Fin m → ZMod 3 //
          IsAnchored K' ∧ IsProper K' ∧ extremumCount K' = d ∧
          (HasNoInertRows K' ∧ unifRowGaps K' = gC)} := by
      refine Nat.card_congr
        { toFun := fun x =>
            ⟨transposeColor x.1,
             (isAnchored_transpose_iff x.1).mpr x.2.1,
             isProper_transpose x.2.2.1,
             by rw [extremumCount_transpose]; exact x.2.2.2.2.1,
             (hasNoInertRows_transpose_iff x.1).mpr x.2.2.2.1,
             by rw [unifRowGaps_transpose]; exact x.2.2.2.2.2.1⟩
          invFun := fun x =>
            ⟨transposeColor x.1,
             (isAnchored_transpose_iff x.1).mpr x.2.1,
             isProper_transpose x.2.2.1,
             (hasNoInertCols_transpose_iff x.1).mpr x.2.2.2.2.1,
             by rw [extremumCount_transpose]; exact x.2.2.2.1,
             by rw [unifColGaps_transpose]; exact x.2.2.2.2.2,
             trivial⟩
          left_inv := fun _ => by apply Subtype.ext; funext ⟨i, j⟩; rfl
          right_inv := fun _ => by apply Subtype.ext; funext ⟨i, j⟩; rfl }
    rw [htrans1]
    -- 在 Fin w₂ × Fin m 上套用 card_col_decomp，保持 P(K') := HasNoInertRows K' ∧ unifRowGaps K' = gC
    have hdecomp := card_col_decomp (d := d) (m := w₂) (n := m) hw2_lo hm
      (fun K' => HasNoInertRows K' ∧ unifRowGaps K' = gC)
      (fun hw K hK b hsupp hsum => by
        rw [colExpand_hasNoInertRows_iff hw2_lo hw hK b hsupp hsum,
            colExpand_unifRowGaps hw2_lo hw K b hsum])
    rw [hdecomp]
    refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
    refine Finset.sum_congr rfl fun gR _ => ?_
    congr 1
    have hw1_lo : 2 ≤ w₁ := (Finset.mem_Icc.mp hw₁).1
    -- 再次转置回 Fin w₁ × Fin w₂，精确匹配 coreCount d w₁ w₂ gR gC
    unfold coreCount
    refine Nat.card_congr
      { toFun := fun x =>
          ⟨transposeColor x.1,
           ⟨hw1_lo, hw2_lo,
            (isAnchored_transpose_iff x.1).mpr x.2.1,
            isProper_transpose x.2.2.1,
            (hasNoInertRows_transpose_iff x.1).mpr x.2.2.2.1,
            (hasNoInertCols_transpose_iff x.1).mpr x.2.2.2.2.2.2.1⟩,
           by rw [extremumCount_transpose]; exact x.2.2.2.2.1,
           by rw [unifRowGaps_transpose]; exact x.2.2.2.2.2.1,
           by rw [unifColGaps_transpose]; exact x.2.2.2.2.2.2.2⟩
        invFun := fun x =>
          ⟨transposeColor x.1,
           (isAnchored_transpose_iff x.1).mpr x.2.1.2.2.1,
           isProper_transpose x.2.1.2.2.2.1,
           (hasNoInertCols_transpose_iff x.1).mpr x.2.1.2.2.2.2.1,
           by rw [extremumCount_transpose]; exact x.2.2.1,
           by rw [unifColGaps_transpose]; exact x.2.2.2.1,
           (hasNoInertRows_transpose_iff x.1).mpr x.2.1.2.2.2.2.2,
           by rw [unifRowGaps_transpose]; exact x.2.2.2.2⟩
        left_inv := fun _ => by apply Subtype.ext; funext ⟨i, j⟩; rfl
        right_inv := fun _ => by apply Subtype.ext; funext ⟨i, j⟩; rfl }
  -- 第三步：代入并交换四重有限和的顺序
  rw [hStep1]
  calc
    ∑ w₂ ∈ Finset.Icc 2 d,
      ∑ gC ∈ Finset.range w₂,
        Nat.card {K : Fin m × Fin w₂ → ZMod 3 //
          IsAnchored K ∧ IsProper K ∧ HasNoInertCols K ∧
          extremumCount K = d ∧ unifColGaps K = gC ∧ True} * gapMult w₂ gC n
        = ∑ w₂ ∈ Finset.Icc 2 d,
            ∑ gC ∈ Finset.range w₂,
              (∑ w₁ ∈ Finset.Icc 2 d,
                ∑ gR ∈ Finset.range w₁,
                  coreCount d w₁ w₂ gR gC * gapMult w₁ gR m) * gapMult w₂ gC n := by
          refine Finset.sum_congr rfl fun w₂ hw₂ => Finset.sum_congr rfl fun gC hgC => ?_
          rw [hStep2 w₂ hw₂ gC hgC]
    _ = ∑ w₂ ∈ Finset.Icc 2 d,
          ∑ gC ∈ Finset.range w₂,
            ∑ w₁ ∈ Finset.Icc 2 d,
              ∑ gR ∈ Finset.range w₁,
                coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n := by
          refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun gC _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ w₂ ∈ Finset.Icc 2 d,
          ∑ w₁ ∈ Finset.Icc 2 d,
            ∑ gC ∈ Finset.range w₂,
              ∑ gR ∈ Finset.range w₁,
                coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n := by
          refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_comm
    _ = ∑ w₁ ∈ Finset.Icc 2 d,
          ∑ w₂ ∈ Finset.Icc 2 d,
            ∑ gC ∈ Finset.range w₂,
              ∑ gR ∈ Finset.range w₁,
                coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n :=
          Finset.sum_comm
    _ = ∑ w₁ ∈ Finset.Icc 2 d,
          ∑ w₂ ∈ Finset.Icc 2 d,
            ∑ gR ∈ Finset.range w₁,
              ∑ gC ∈ Finset.range w₂,
                coreCount d w₁ w₂ gR gC * gapMult w₁ gR m * gapMult w₂ gC n := by
          refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => Finset.sum_comm

end OMA.P_arxiv_2606_22614_R2_H1

theorem OMA.solution : OMA.R_arxiv_2606_22614_R2.H1 :=
  OMA.P_arxiv_2606_22614_R2_H1.h1_proof
