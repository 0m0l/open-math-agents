import OMAReductions.R_arxiv_2606_22614_R2
import Mathlib

-- Step proof arxiv-2606.22614.R2.H2: Core Inequality I via Discrete Poincare-Hopf
-- Credit: @sshg-oss

namespace OMA.P_arxiv_2606_22614_R2_H2

open scoped BigOperators

/-- 与 R2 保持定义完全一致的四邻接关系。 -/
private def adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

/-- 与 R2 保持定义完全一致的局部极值判定。 -/
private def isExtremum {m n : ℕ} (color : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) : Prop :=
  ∀ v w, adjacent u v → adjacent u w → color v = color w

/-- 与 R2 保持定义完全一致的极值点总数。 -/
private noncomputable def extremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u =>
    ∀ v w, adjacent u v → adjacent u w → color v = color w).card

/-- 与 R2 保持定义完全一致的核心判定。 -/
private def isCore {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧
  (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
  (∀ u v, adjacent u v → color u ≠ color v) ∧
  (∀ i : Fin m, 0 < i.val → i.val + 1 < m → ∃ j : Fin n, isExtremum color (i, j)) ∧
  (∀ j : Fin n, 0 < j.val → j.val + 1 < n → ∃ i : Fin m, isExtremum color (i, j))

/-- 与 R2 保持定义完全一致的一致行间隙数。 -/
private noncomputable def unifRowGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (m - 1) =>
    ∀ c₁ c₂ : Fin n,
      color (⟨i.val + 1, by omega⟩, c₁) - color (⟨i.val, by omega⟩, c₁) =
      color (⟨i.val + 1, by omega⟩, c₂) - color (⟨i.val, by omega⟩, c₂)).card

/-- 与 R2 保持定义完全一致的一致列间隙数。 -/
private noncomputable def unifColGaps {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n - 1) =>
    ∀ r₁ r₂ : Fin m,
      color (r₁, ⟨j.val + 1, by omega⟩) - color (r₁, ⟨j.val, by omega⟩) =
      color (r₂, ⟨j.val + 1, by omega⟩) - color (r₂, ⟨j.val, by omega⟩)).card

/-- 与 R2 保持定义完全一致的核心计数。 -/
private noncomputable def coreCount (d w₁ w₂ gR gC : ℕ) : ℕ :=
  Nat.card {color : Fin w₁ × Fin w₂ → ZMod 3 //
    isCore color ∧ extremumCount color = d ∧
    unifRowGaps color = gR ∧ unifColGaps color = gC}

/-- 合法 3-染色判定。 -/
private def IsProper {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Prop :=
  ∀ u v, adjacent u v → c u ≠ c v

/-- ZMod 3 中有向步长：差为 1 对应 +1，否则对应 -1。 -/
private def stepZ (x y : ZMod 3) : ℤ :=
  if y - x = 1 then 1 else -1

/-! ### 1. ZMod 3 有限枚举局部恒等式（全部由 decide 一步证毕） -/

private lemma stepZ_abs_one (x y : ZMod 3) : stepZ x y = 1 ∨ stepZ x y = -1 := by
  revert x y; decide

private lemma stepZ_antisymm {x y : ZMod 3} (h : x ≠ y) : stepZ y x = -stepZ x y := by
  revert x y h; decide

private lemma stepZ_eq_of_ne_three {a b c : ZMod 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : stepZ a b = stepZ b c := by
  revert a b c hab hbc hac; decide

private lemma color_ne_of_stepZ_neg {x y z : ZMod 3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hs : stepZ x y = -stepZ x z) : y ≠ z := by
  revert x y z hxy hxz hs; decide

private lemma sq_step_comm {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    stepZ a b + stepZ b d = stepZ a c + stepZ c d := by
  revert a b c d hab hac hbd hcd; decide

private lemma sq_saddle_iff_vdiff {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (c - a ≠ d - b) ↔ (a = d ∧ b = c) := by
  revert a b c d hab hac hbd hcd; decide

private lemma sq_turns_identity {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (if b = c then 1 else 0) + (if a = d then 1 else 0) +
    (if a = d then 1 else 0) + (if b = c then 1 else 0) =
    2 + 2 * (if a = d ∧ b = c then 1 else 0) := by
  revert a b c d hab hac hbd hcd; decide

private lemma side_turns_identity {x l r m : ZMod 3}
    (hl : l ≠ x) (hr : r ≠ x) (hm : m ≠ x) :
    (if l = m then 1 else 0) + (if r = m then 1 else 0) +
    (if l = r ∧ l ≠ m then 1 else 0) =
    1 + (if l = m ∧ r = m then 1 else 0) := by
  revert x l r m hl hr hm; decide

private lemma int_turns_identity {x n e s w : ZMod 3}
    (hn : n ≠ x) (he : e ≠ x) (hs : s ≠ x) (hw : w ≠ x) :
    (if n = e then 1 else 0) + (if e = s then 1 else 0) +
    (if s = w then 1 else 0) + (if w = n then 1 else 0) +
    2 * (if n = s ∧ e = w ∧ n ≠ e then 1 else 0) =
    2 + 2 * (if n = e ∧ e = s ∧ s = w then 1 else 0) := by
  revert x n e s w hn he hs hw; decide

private lemma proper_tri_force {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    d = a := by
  have h : ∀ a b c d : ZMod 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d → d = a := by decide
  exact h a b c d ⟨hab, hac, hbc, hbd, hcd⟩

private lemma proper_next_eq {x y z w : ZMod 3}
    (hxy : x ≠ y) (hyz : y ≠ z) (hyw : y ≠ w) (hxz : x ≠ z) (hzw : z ≠ w) :
    w = x := by
  have h : ∀ x y z w : ZMod 3, x ≠ y ∧ y ≠ z ∧ y ≠ w ∧ x ≠ z ∧ z ≠ w → w = x := by decide
  exact h x y z w ⟨hxy, hyz, hyw, hxz, hzw⟩

/-! ### 2. 邻接关系与几何对称（转置、行翻转、列翻转） -/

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

private lemma adj_right_self {m n : ℕ} (u : Fin m × Fin n) (hj : u.2.val + 1 < n) :
    adjacent u (u.1, ⟨u.2.val + 1, hj⟩) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

private lemma adj_down_self {m n : ℕ} (u : Fin m × Fin n) (hi : u.1.val + 1 < m) :
    adjacent u (⟨u.1.val + 1, hi⟩, u.2) :=
  Or.inr ⟨rfl, Or.inl rfl⟩

private lemma adj_left_self {m n : ℕ} (u : Fin m × Fin n) (hj : 0 < u.2.val) :
    adjacent u (u.1, ⟨u.2.val - 1, by omega⟩) :=
  Or.inl ⟨rfl, Or.inr (by show u.2.val - 1 + 1 = u.2.val; omega)⟩

private lemma adj_up_self {m n : ℕ} (u : Fin m × Fin n) (hi : 0 < u.1.val) :
    adjacent u (⟨u.1.val - 1, by omega⟩, u.2) :=
  Or.inr ⟨rfl, Or.inr (by show u.1.val - 1 + 1 = u.1.val; omega)⟩

private lemma mk_eq_right {m n : ℕ} {u w : Fin m × Fin n} (h1 : u.1 = w.1)
    (h2 : u.2.val + 1 = w.2.val) (hj : u.2.val + 1 < n) :
    w = (u.1, ⟨u.2.val + 1, hj⟩) :=
  Prod.ext h1.symm (Fin.ext (by show w.2.val = u.2.val + 1; omega))

private lemma mk_eq_left {m n : ℕ} {u w : Fin m × Fin n} (h1 : u.1 = w.1)
    (h2 : w.2.val + 1 = u.2.val) (_hj : 0 < u.2.val) :
    w = (u.1, ⟨u.2.val - 1, by omega⟩) :=
  Prod.ext h1.symm (Fin.ext (by show w.2.val = u.2.val - 1; omega))

private lemma mk_eq_down {m n : ℕ} {u w : Fin m × Fin n} (h2 : u.2 = w.2)
    (h1 : u.1.val + 1 = w.1.val) (hi : u.1.val + 1 < m) :
    w = (⟨u.1.val + 1, hi⟩, u.2) :=
  Prod.ext (Fin.ext (by show w.1.val = u.1.val + 1; omega)) h2.symm

private lemma mk_eq_up {m n : ℕ} {u w : Fin m × Fin n} (h2 : u.2 = w.2)
    (h1 : w.1.val + 1 = u.1.val) (_hi : 0 < u.1.val) :
    w = (⟨u.1.val - 1, by omega⟩, u.2) :=
  Prod.ext (Fin.ext (by show w.1.val = u.1.val - 1; omega)) h2.symm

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

private def flipColColor {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : Fin m × Fin n → ZMod 3 :=
  fun u => c (u.1, u.2.rev)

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

private lemma adjacent_flipCol_iff {m n : ℕ} (u v : Fin m × Fin n) :
    adjacent u v ↔ adjacent (u.1, u.2.rev) (v.1, v.2.rev) := by
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h2, h1⟩)
    · refine Or.inl ⟨h1, Or.inr ?_⟩
      simp only [Fin.val_rev]; omega
    · refine Or.inl ⟨h1, Or.inl ?_⟩
      simp only [Fin.val_rev]; omega
    · exact Or.inr ⟨congrArg Fin.rev h2, h1⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h2, h1⟩)
    · refine Or.inl ⟨h1, Or.inr ?_⟩
      simp only [Fin.val_rev] at h2; omega
    · refine Or.inl ⟨h1, Or.inl ?_⟩
      simp only [Fin.val_rev] at h2; omega
    · exact Or.inr ⟨Fin.rev_injective h2, h1⟩

private lemma isProper_transpose {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    IsProper (transposeColor c) := fun _ _ h => hc _ _ ((adjacent_swap_iff _ _).mp h)

private lemma isProper_flipRow {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    IsProper (flipRowColor c) := fun _ _ h => hc _ _ ((adjacent_flipRow_iff _ _).mp h)

private lemma isProper_flipCol {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    IsProper (flipColColor c) := fun _ _ h => hc _ _ ((adjacent_flipCol_iff _ _).mp h)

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
    have hv' : adjacent u (v.1.rev, v.2) := by
      rw [adjacent_flipRow_iff]; simpa using hv
    have hw' : adjacent u (w.1.rev, w.2) := by
      rw [adjacent_flipRow_iff]; simpa using hw
    simpa [flipRowColor] using h (v.1.rev, v.2) (w.1.rev, w.2) hv' hw'
  · intro h v w hv hw
    exact h (v.1.rev, v.2) (w.1.rev, w.2) ((adjacent_flipRow_iff _ _).mp hv) ((adjacent_flipRow_iff _ _).mp hw)

private lemma isExtremum_flipCol_iff {m n : ℕ} (c : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) :
    isExtremum (flipColColor c) u ↔ isExtremum c (u.1, u.2.rev) := by
  constructor
  · intro h v w hv hw
    have hv' : adjacent u (v.1, v.2.rev) := by
      rw [adjacent_flipCol_iff]; simpa using hv
    have hw' : adjacent u (w.1, w.2.rev) := by
      rw [adjacent_flipCol_iff]; simpa using hw
    simpa [flipColColor] using h (v.1, v.2.rev) (w.1, w.2.rev) hv' hw'
  · intro h v w hv hw
    exact h (v.1, v.2.rev) (w.1, w.2.rev) ((adjacent_flipCol_iff _ _).mp hv) ((adjacent_flipCol_iff _ _).mp hw)

private lemma extremumCount_transpose {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    extremumCount (transposeColor c) = extremumCount c := by
  classical
  unfold extremumCount
  refine Finset.card_bij (fun u _ => (u.2, u.1)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (isExtremum_transpose_iff c u).mp hu.2⟩
  · intro u₁ _ u₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨(v.2, v.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (isExtremum_transpose_iff c (v.2, v.1)).mpr hv.2

private lemma extremumCount_flipCol {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    extremumCount (flipColColor c) = extremumCount c := by
  classical
  unfold extremumCount
  refine Finset.card_bij (fun u _ => (u.1, u.2.rev)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, (isExtremum_flipCol_iff c u).mp hu.2⟩
  · intro u₁ _ u₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (Fin.rev_injective h2)
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨(v.1, v.2.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rcases v with ⟨v1, v2⟩
      have hv2 : isExtremum c (v1, v2.rev.rev) := by
        simpa only [Fin.rev_rev, isExtremum] using hv.2
      exact (isExtremum_flipCol_iff c (v1, v2.rev)).mpr hv2
    · ext <;> simp

private lemma unifRowGaps_transpose {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    unifRowGaps (transposeColor c) = unifColGaps c := by
  classical
  rfl

/-! ### 3. 离散 Poincare-Hopf 恒等式 -/

/-- 顶点是否在矩形边界上（角点或边点）。 -/
private def isBdry {m n : ℕ} (u : Fin m × Fin n) : Prop :=
  u.1.val = 0 ∨ u.1.val + 1 = m ∨ u.2.val = 0 ∨ u.2.val + 1 = n

/-- 2×2 鞍点方格：对角同色且斜对角同色。 -/
private def isSaddleSq {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    (i : Fin (m - 1)) (j : Fin (n - 1)) : Prop :=
  c (⟨i.val, by omega⟩, ⟨j.val, by omega⟩) = c (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) ∧
  c (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩) = c (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)

/-- 鞍点方格总数 S。 -/
private noncomputable def saddleSqCount {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin (m - 1) × Fin (n - 1) => isSaddleSq c p.1 p.2).card

/-- 边界极值总数 d_bdry。 -/
private noncomputable def bdryExtCount {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : Fin m × Fin n => isExtremum c u ∧ isBdry u).card

/-- 单个 2×2 方格中的四个角拐点数。 -/
private def sqTurns {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    (i : Fin (m - 1)) (j : Fin (n - 1)) : ℕ :=
  let a := c (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
  let b := c (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)
  let d1 := c (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)
  let d2 := c (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
  (if b = d1 then 1 else 0) + (if a = d2 then 1 else 0) +
  (if a = d2 then 1 else 0) + (if b = d1 then 1 else 0)

/-- 顶点处四个象限的拐点指示函数之和。 -/
private def vertexTurns {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    (u : Fin m × Fin n) : ℕ :=
  let se := if h : u.1.val + 1 < m ∧ u.2.val + 1 < n then
      if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0
    else 0
  let sw := if h : u.1.val + 1 < m ∧ 0 < u.2.val then
      if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0
    else 0
  let ne := if h : 0 < u.1.val ∧ u.2.val + 1 < n then
      if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0
    else 0
  let nw := if h : 0 < u.1.val ∧ 0 < u.2.val then
      if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0
    else 0
  se + sw + ne + nw

/-- 顶点鞍点权：边鞍点记 1，内鞍点记 2，其余记 0。 -/
private def saddleWeight {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    (u : Fin m × Fin n) : ℕ :=
  if h : 0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n then
    let cN := c (⟨u.1.val - 1, by omega⟩, u.2)
    let cS := c (⟨u.1.val + 1, h.2.1⟩, u.2)
    let cW := c (u.1, ⟨u.2.val - 1, by omega⟩)
    let cE := c (u.1, ⟨u.2.val + 1, h.2.2.2⟩)
    if cN = cS ∧ cE = cW ∧ cN ≠ cE then 2 else 0
  else if h : (u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n then
    let cL := c (u.1, ⟨u.2.val - 1, by omega⟩)
    let cR := c (u.1, ⟨u.2.val + 1, h.2.2⟩)
    let cM := if h0 : u.1.val = 0 then
        if h1 : 1 < m then c (⟨1, h1⟩, u.2) else c u
      else c (⟨u.1.val - 1, by omega⟩, u.2)
    if cL = cR ∧ cL ≠ cM then 1 else 0
  else if h : 0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n) then
    let cU := c (⟨u.1.val - 1, by omega⟩, u.2)
    let cD := c (⟨u.1.val + 1, h.2.1⟩, u.2)
    let cM := if h0 : u.2.val = 0 then
        if h1 : 1 < n then c (u.1, ⟨1, h1⟩) else c u
      else c (u.1, ⟨u.2.val - 1, by omega⟩)
    if cU = cD ∧ cU ≠ cM then 1 else 0
  else 0

/-- 全部顶点鞍点权之和 b₃ + 2 s₄。 -/
private noncomputable def totalSaddleWeight {m n : ℕ} (c : Fin m × Fin n → ZMod 3) : ℕ :=
  ∑ u : Fin m × Fin n, saddleWeight c u

/-- 顶点基础权：角点 0，边点 1，内点 2。 -/
private def baseWeight {m n : ℕ} (u : Fin m × Fin n) : ℕ :=
  (if 0 < u.1.val ∧ u.1.val + 1 < m then 1 else 0) +
  (if 0 < u.2.val ∧ u.2.val + 1 < n then 1 else 0)

/-- 顶点极值权：边界极值记 1，内部极值记 2，非极值记 0。 -/
private noncomputable def extWeight {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    (u : Fin m × Fin n) : ℕ := by
  classical
  exact if isExtremum c u then (if isBdry u then 1 else 2) else 0

/-- 通用网格平移求和引理：将 (m-1)×(n-1) 上的求和等价转化为 m×n 上的截断求和。 -/
private lemma sum_shift_aux {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (f : Fin m × Fin n → ℕ) :
    (∑ p : Fin (m - 1) × Fin (n - 1),
      f (⟨p.1.val + a, by omega⟩, ⟨p.2.val + b, by omega⟩)) =
    (∑ u : Fin m × Fin n,
      if a ≤ u.1.val ∧ u.1.val + (1 - a) < m ∧ b ≤ u.2.val ∧ u.2.val + (1 - b) < n
      then f u else 0) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun p _ => (⟨p.1.val + a, by omega⟩, ⟨p.2.val + b, by omega⟩)) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · intro p₁ _ p₂ _ h
    have h1 := congrArg (fun x : Fin m × Fin n => x.1.val) h
    have h2 := congrArg (fun x : Fin m × Fin n => x.2.val) h
    dsimp only at h1 h2
    ext <;> omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨(⟨u.1.val - a, by omega⟩, ⟨u.2.val - b, by omega⟩), Finset.mem_univ _, ?_⟩
    ext <;> dsimp only <;> omega
  · intro _ _; rfl

/-- 按方格统计的总拐点数等于按顶点统计的总拐点数。 -/
private lemma sum_sqTurns_eq_sum_vertexTurns {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Fin m × Fin n → ZMod 3) :
    ∑ p : Fin (m - 1) × Fin (n - 1), sqTurns c p.1 p.2 =
      ∑ u : Fin m × Fin n, vertexTurns c u := by
  simp only [sqTurns, vertexTurns, Finset.sum_add_distrib]
  -- 四个象限分别套用 sum_shift_aux
  have hSE :
      (∑ p : Fin (m - 1) × Fin (n - 1),
        if c (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) =
           c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩) then 1 else 0) =
      (∑ u : Fin m × Fin n,
        if h : u.1.val + 1 < m ∧ u.2.val + 1 < n then
          if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0 else 0) := by
    let f : Fin m × Fin n → ℕ := fun u =>
      if h : u.1.val + 1 < m ∧ u.2.val + 1 < n then
        if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0 else 0
    have hs := sum_shift_aux hm hn 0 0 (by omega) (by omega) f
    refine Eq.trans ?_ (Eq.trans hs ?_)
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp : p.1.val + 1 < m ∧ p.2.val + 1 < n := ⟨by omega, by omega⟩
      simp [f, hp]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [f]
      split_ifs <;> first | rfl | omega
  have hSW :
      (∑ p : Fin (m - 1) × Fin (n - 1),
        if c (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) =
           c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) then 1 else 0) =
      (∑ u : Fin m × Fin n,
        if h : u.1.val + 1 < m ∧ 0 < u.2.val then
          if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0 else 0) := by
    let f : Fin m × Fin n → ℕ := fun u =>
      if h : u.1.val + 1 < m ∧ 0 < u.2.val then
        if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, h.1⟩, u.2) then 1 else 0 else 0
    have hs := sum_shift_aux hm hn 0 1 (by omega) (by omega) f
    refine Eq.trans ?_ (Eq.trans hs ?_)
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp : p.1.val + 1 < m ∧ 0 < p.2.val + 1 := ⟨by omega, by omega⟩
      simp [f, hp]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [f]
      split_ifs <;> first | rfl | omega
  have hNE :
      (∑ p : Fin (m - 1) × Fin (n - 1),
        if c (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) =
           c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) then 1 else 0) =
      (∑ u : Fin m × Fin n,
        if h : 0 < u.1.val ∧ u.2.val + 1 < n then
          if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0 else 0) := by
    let f : Fin m × Fin n → ℕ := fun u =>
      if h : 0 < u.1.val ∧ u.2.val + 1 < n then
        if c (u.1, ⟨u.2.val + 1, h.2⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0 else 0
    have hs := sum_shift_aux hm hn 1 0 (by omega) (by omega) f
    refine Eq.trans ?_ (Eq.trans hs ?_)
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp : 0 < p.1.val + 1 ∧ p.2.val + 1 < n := ⟨by omega, by omega⟩
      simp only [f, dif_pos hp, Nat.add_sub_cancel, Nat.add_zero]
      by_cases he : c (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) =
          c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
      · simp only [if_pos he, if_pos he.symm]
      · simp only [if_neg he, if_neg (Ne.symm he)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [f]
      split_ifs <;> first | rfl | omega
  have hNW :
      (∑ p : Fin (m - 1) × Fin (n - 1),
        if c (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) =
           c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩) then 1 else 0) =
      (∑ u : Fin m × Fin n,
        if h : 0 < u.1.val ∧ 0 < u.2.val then
          if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0 else 0) := by
    let f : Fin m × Fin n → ℕ := fun u =>
      if h : 0 < u.1.val ∧ 0 < u.2.val then
        if c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) then 1 else 0 else 0
    have hs := sum_shift_aux hm hn 1 1 (by omega) (by omega) f
    refine Eq.trans ?_ (Eq.trans hs ?_)
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp : 0 < p.1.val + 1 ∧ 0 < p.2.val + 1 := ⟨by omega, by omega⟩
      simp only [f, dif_pos hp, Nat.add_sub_cancel]
      by_cases he : c (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) =
          c (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩)
      · simp only [if_pos he, if_pos he.symm]
      · simp only [if_neg he, if_neg (Ne.symm he)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [f]
      split_ifs <;> first | rfl | omega
  rw [← hSE, ← hSW, ← hNE, ← hNW]

/-- 按方格统计总拐点数的精确值：2(m-1)(n-1) + 2S。 -/
private lemma sum_sqTurns_eq {m n : ℕ} {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∑ p : Fin (m - 1) × Fin (n - 1), sqTurns c p.1 p.2 =
      2 * (m - 1) * (n - 1) + 2 * saddleSqCount c := by
  classical
  have hpoint : ∀ p : Fin (m - 1) × Fin (n - 1),
      sqTurns c p.1 p.2 = 2 + 2 * (if isSaddleSq c p.1 p.2 then 1 else 0) := by
    intro p
    unfold sqTurns isSaddleSq
    have h := sq_turns_identity
      (proper_horiz hc ⟨p.1.val, by omega⟩ (by omega))
      (proper_vert hc (by omega) ⟨p.2.val, by omega⟩)
      (proper_vert hc (by omega) ⟨p.2.val + 1, by omega⟩)
      (proper_horiz hc ⟨p.1.val + 1, by omega⟩ (by omega))
    rw [h]
    split_ifs <;> rfl
  calc
    ∑ p : Fin (m - 1) × Fin (n - 1), sqTurns c p.1 p.2
        = ∑ p : Fin (m - 1) × Fin (n - 1), (2 + 2 * (if isSaddleSq c p.1 p.2 then 1 else 0)) :=
          Finset.sum_congr rfl fun p _ => hpoint p
    _ = (∑ _p : Fin (m - 1) × Fin (n - 1), 2) +
        2 * (∑ p : Fin (m - 1) × Fin (n - 1), if isSaddleSq c p.1 p.2 then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * (m - 1) * (n - 1) + 2 * saddleSqCount c := by
          simp [saddleSqCount, Finset.sum_boole]
          ring

/-- 基础权总和：2 + ∑ baseWeight = 2(m-1)(n-1)。 -/
private lemma sum_baseWeight {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    2 + ∑ u : Fin m × Fin n, baseWeight u = 2 * (m - 1) * (n - 1) := by
  have h1 : (Finset.univ.filter fun i : Fin m => 0 < i.val ∧ i.val + 1 < m).card = m - 2 := by
    have hbij : (Finset.univ.filter fun i : Fin m => 0 < i.val ∧ i.val + 1 < m).card =
        (Finset.univ : Finset (Fin (m - 2))).card := by
      symm
      refine Finset.card_bij (fun k _ => ⟨k.val + 1, by omega⟩) ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k₁ _ k₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
    simpa using hbij
  have h2 : (Finset.univ.filter fun j : Fin n => 0 < j.val ∧ j.val + 1 < n).card = n - 2 := by
    have hbij : (Finset.univ.filter fun j : Fin n => 0 < j.val ∧ j.val + 1 < n).card =
        (Finset.univ : Finset (Fin (n - 2))).card := by
      symm
      refine Finset.card_bij (fun k _ => ⟨k.val + 1, by omega⟩) ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k₁ _ k₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp; omega
    simpa using hbij
  have hA : (∑ i : Fin m, if 0 < i.val ∧ i.val + 1 < m then 1 else 0) = m - 2 := by
    simpa [Finset.sum_boole] using h1
  have hB : (∑ j : Fin n, if 0 < j.val ∧ j.val + 1 < n then 1 else 0) = n - 2 := by
    simpa [Finset.sum_boole] using h2
  have hsum : ∑ u : Fin m × Fin n, baseWeight u = (m - 2) * n + m * (n - 2) := by
    unfold baseWeight
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : (∑ x : Fin m, ∑ _y : Fin n, if 0 < x.val ∧ x.val + 1 < m then 1 else 0) = (m - 2) * n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.mul_sum, hA, mul_comm]
    have hR : (∑ _x : Fin m, ∑ y : Fin n, if 0 < y.val ∧ y.val + 1 < n then 1 else 0) = m * (n - 2) := by
      simp [hB]
    rw [hL, hR]
  rw [hsum]
  zify [hm, hn, show 1 ≤ m by omega, show 1 ≤ n by omega]
  ring

/-- 极值权总和与边界极值之和等于 2 * extremumCount。 -/
private lemma sum_extWeight_add_bdry {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    (∑ u : Fin m × Fin n, extWeight c u) + bdryExtCount c = 2 * extremumCount c := by
  classical
  have h1 : bdryExtCount c =
      ∑ u : Fin m × Fin n, if isExtremum c u ∧ isBdry u then 1 else 0 := by
    simp [bdryExtCount, Finset.sum_boole]
  have h2 : 2 * extremumCount c =
      ∑ u : Fin m × Fin n, if isExtremum c u then 2 else 0 := by
    have : extremumCount c = ∑ u : Fin m × Fin n, if isExtremum c u then 1 else 0 := by
      simp [extremumCount, isExtremum, Finset.sum_boole]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold extWeight
  by_cases he : isExtremum c u <;> by_cases hb : isBdry u <;> simp [he, hb]

/-! ### 4. 逐顶点局部恒等式：vertexTurns u + saddleWeight u = baseWeight u + extWeight u -/

/-- 辅助：判断 2 邻居点是否极值。 -/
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

/-- 辅助：判断 3 邻居点是否极值。 -/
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

/-- 辅助：判断 4 邻居内点是否极值。 -/
private lemma isExtremum_four_nbrs {m n : ℕ} (c : Fin m × Fin n → ZMod 3)
    {u vN vE vS vW : Fin m × Fin n}
    (hN : adjacent u vN) (hE : adjacent u vE) (hS : adjacent u vS) (hW : adjacent u vW)
    (hall : ∀ w, adjacent u w → w = vN ∨ w = vE ∨ w = vS ∨ w = vW) :
    isExtremum c u ↔ (c vN = c vE ∧ c vE = c vS ∧ c vS = c vW) := by
  constructor
  · intro h; exact ⟨h vN vE hN hE, h vE vS hE hS, h vS vW hS hW⟩
  · rintro ⟨hNE, hES, hSW⟩ w₁ w₂ hw₁ hw₂
    have hf : ∀ w, adjacent u w → c w = c vW := by
      intro w hw
      rcases hall w hw with rfl | rfl | rfl | rfl
      · rw [hNE, hES, hSW]
      · rw [hES, hSW]
      · exact hSW
      · rfl
    rw [hf w₁ hw₁, hf w₂ hw₂]

/-- 每个顶点处的局部 Poincare-Hopf 平衡恒等式。 -/
private lemma vertex_local_identity {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) (u : Fin m × Fin n) :
    vertexTurns c u + saddleWeight c u = baseWeight u + extWeight c u := by
  classical
  -- 分 9 种几何位置（内部、四条边、四个角）
  by_cases hi0 : u.1.val = 0
  · have him : u.1.val + 1 < m := by omega
    by_cases hj0 : u.2.val = 0
    · -- 左上角 (0, 0)
      have hjn : u.2.val + 1 < n := by omega
      have hb : isBdry u := Or.inl hi0
      have hext : isExtremum c u ↔
          c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val + 1, him⟩, u.2) := by
        apply isExtremum_two_nbrs c (adj_right_self u hjn) (adj_down_self u him)
        intro w hw
        rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · exact Or.inl (mk_eq_right h1 h2 hjn)
        · omega
        · exact Or.inr (mk_eq_down h2 h1 him)
        · omega
      simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
      have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
      have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
      have hc3 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)) := by omega
      have hse : u.1.val + 1 < m ∧ u.2.val + 1 < n := ⟨him, hjn⟩
      have hsw : ¬ (u.1.val + 1 < m ∧ 0 < u.2.val) := by omega
      have hne : ¬ (0 < u.1.val ∧ u.2.val + 1 < n) := by omega
      have hnw : ¬ (0 < u.1.val ∧ 0 < u.2.val) := by omega
      have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
      have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
      simp only [dif_neg hc1, dif_neg hc2, dif_neg hc3, dif_pos hse, dif_neg hsw, dif_neg hne,
        dif_neg hnw, if_neg hb1, if_neg hb2, Nat.add_zero, Nat.zero_add]
    · by_cases hjm : u.2.val + 1 = n
      · -- 右上角 (0, n - 1)
        have hjpos : 0 < u.2.val := by omega
        have hb : isBdry u := Or.inl hi0
        have hext : isExtremum c u ↔
            c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, him⟩, u.2) := by
          apply isExtremum_two_nbrs c (adj_left_self u hjpos) (adj_down him u.2)
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · omega
          · exact Or.inl (mk_eq_left h1 h2 hjpos)
          · exact Or.inr (mk_eq_down h2 h1 him)
          · omega
        simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
        have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc3 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)) := by omega
        have hse : ¬ (u.1.val + 1 < m ∧ u.2.val + 1 < n) := by omega
        have hsw : u.1.val + 1 < m ∧ 0 < u.2.val := ⟨him, hjpos⟩
        have hne : ¬ (0 < u.1.val ∧ u.2.val + 1 < n) := by omega
        have hnw : ¬ (0 < u.1.val ∧ 0 < u.2.val) := by omega
        have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
        have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        simp only [dif_neg hc1, dif_neg hc2, dif_neg hc3, dif_neg hse, dif_pos hsw, dif_neg hne,
          dif_neg hnw, if_neg hb1, if_neg hb2, Nat.add_zero, Nat.zero_add]
      · -- 上边内部点 (0, j), 0 < j < n - 1
        have hjpos : 0 < u.2.val := by omega
        have hjn : u.2.val + 1 < n := by omega
        have hb : isBdry u := Or.inl hi0
        have hext : isExtremum c u ↔
            (c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, him⟩, u.2) ∧
             c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val + 1, him⟩, u.2)) := by
          apply isExtremum_three_nbrs c (adj_left_self u hjpos) (adj_right u.1 hjn) (adj_down him u.2)
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · exact Or.inr (Or.inl (mk_eq_right h1 h2 hjn))
          · exact Or.inl (mk_eq_left h1 h2 hjpos)
          · exact Or.inr (Or.inr (mk_eq_down h2 h1 him))
          · omega
        simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
        have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc2 : (u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n :=
          ⟨Or.inl hi0, hjpos, hjn⟩
        have hse : u.1.val + 1 < m ∧ u.2.val + 1 < n := ⟨him, hjn⟩
        have hsw : u.1.val + 1 < m ∧ 0 < u.2.val := ⟨him, hjpos⟩
        have hne : ¬ (0 < u.1.val ∧ u.2.val + 1 < n) := by omega
        have hnw : ¬ (0 < u.1.val ∧ 0 < u.2.val) := by omega
        have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
        have hb2 : 0 < u.2.val ∧ u.2.val + 1 < n := ⟨hjpos, hjn⟩
        have hm1 : 1 < m := by omega
        have hfin : (⟨1, hm1⟩ : Fin m) = ⟨u.1.val + 1, him⟩ := Fin.ext (by show 1 = u.1.val + 1; omega)
        simp only [dif_neg hc1, dif_pos hc2, dif_pos hi0, dif_pos hm1, hfin,
          dif_pos hse, dif_pos hsw, dif_neg hne, dif_neg hnw, if_neg hb1, if_pos hb2,
          Nat.add_zero, Nat.zero_add]
        have hL := (hc _ _ (adj_left_self u hjpos)).symm
        have hR := (hc _ _ (adj_right u.1 hjn)).symm
        have hM := (hc _ _ (adj_down him u.2)).symm
        have hid := side_turns_identity hL hR hM
        omega
  · by_cases him : u.1.val + 1 = m
    · have hipos : 0 < u.1.val := by omega
      by_cases hj0 : u.2.val = 0
      · -- 左下角 (m - 1, 0)
        have hjn : u.2.val + 1 < n := by omega
        have hb : isBdry u := Or.inr (Or.inl him)
        have hext : isExtremum c u ↔
            c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) := by
          apply isExtremum_two_nbrs c (adj_right_self u hjn) (adj_up_self u hipos)
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · exact Or.inl (mk_eq_right h1 h2 hjn)
          · omega
          · omega
          · exact Or.inr (mk_eq_up h2 h1 hipos)
        simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
        have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc3 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)) := by omega
        have hse : ¬ (u.1.val + 1 < m ∧ u.2.val + 1 < n) := by omega
        have hsw : ¬ (u.1.val + 1 < m ∧ 0 < u.2.val) := by omega
        have hne : 0 < u.1.val ∧ u.2.val + 1 < n := ⟨hipos, hjn⟩
        have hnw : ¬ (0 < u.1.val ∧ 0 < u.2.val) := by omega
        have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
        have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        simp only [dif_neg hc1, dif_neg hc2, dif_neg hc3, dif_neg hse, dif_neg hsw, dif_pos hne,
          dif_neg hnw, if_neg hb1, if_neg hb2, Nat.add_zero, Nat.zero_add]
      · by_cases hjm : u.2.val + 1 = n
        · -- 右下角 (m - 1, n - 1)
          have hjpos : 0 < u.2.val := by omega
          have hb : isBdry u := Or.inr (Or.inl him)
          have hext : isExtremum c u ↔
              c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) := by
            apply isExtremum_two_nbrs c (adj_left_self u hjpos) (adj_up_self u hipos)
            intro w hw
            rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
            · omega
            · exact Or.inl (mk_eq_left h1 h2 hjpos)
            · omega
            · exact Or.inr (mk_eq_up h2 h1 hipos)
          simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
          have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          have hc3 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)) := by omega
          have hse : ¬ (u.1.val + 1 < m ∧ u.2.val + 1 < n) := by omega
          have hsw : ¬ (u.1.val + 1 < m ∧ 0 < u.2.val) := by omega
          have hne : ¬ (0 < u.1.val ∧ u.2.val + 1 < n) := by omega
          have hnw : 0 < u.1.val ∧ 0 < u.2.val := ⟨hipos, hjpos⟩
          have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
          have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          simp only [dif_neg hc1, dif_neg hc2, dif_neg hc3, dif_neg hse, dif_neg hsw, dif_neg hne,
            dif_pos hnw, if_neg hb1, if_neg hb2, Nat.add_zero, Nat.zero_add]
        · -- 下边内部点 (m - 1, j), 0 < j < n - 1
          have hjpos : 0 < u.2.val := by omega
          have hjn : u.2.val + 1 < n := by omega
          have hb : isBdry u := Or.inr (Or.inl him)
          have hext : isExtremum c u ↔
              (c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2) ∧
               c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val - 1, by omega⟩, u.2)) := by
            apply isExtremum_three_nbrs c (adj_left_self u hjpos) (adj_right u.1 hjn) (adj_up_self u hipos)
            intro w hw
            rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
            · exact Or.inr (Or.inl (mk_eq_right h1 h2 hjn))
            · exact Or.inl (mk_eq_left h1 h2 hjpos)
            · omega
            · exact Or.inr (Or.inr (mk_eq_up h2 h1 hipos))
          simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
          have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          have hc2 : (u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n :=
            ⟨Or.inr him, hjpos, hjn⟩
          have hse : ¬ (u.1.val + 1 < m ∧ u.2.val + 1 < n) := by omega
          have hsw : ¬ (u.1.val + 1 < m ∧ 0 < u.2.val) := by omega
          have hne : 0 < u.1.val ∧ u.2.val + 1 < n := ⟨hipos, hjn⟩
          have hnw : 0 < u.1.val ∧ 0 < u.2.val := ⟨hipos, hjpos⟩
          have hb1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m) := by omega
          have hb2 : 0 < u.2.val ∧ u.2.val + 1 < n := ⟨hjpos, hjn⟩
          simp only [dif_neg hc1, dif_pos hc2, dif_neg hi0,
            dif_neg hse, dif_neg hsw, dif_pos hne, dif_pos hnw, if_neg hb1, if_pos hb2,
            Nat.add_zero, Nat.zero_add]
          have hL := (hc _ _ (adj_left_self u hjpos)).symm
          have hR := (hc _ _ (adj_right u.1 hjn)).symm
          have hM := (hc _ _ (adj_up_self u hipos)).symm
          have hid := side_turns_identity hL hR hM
          omega
    · have hipos : 0 < u.1.val := by omega
      have hilt : u.1.val + 1 < m := by omega
      by_cases hj0 : u.2.val = 0
      · -- 左边内部点 (i, 0), 0 < i < m - 1
        have hjn : u.2.val + 1 < n := by omega
        have hb : isBdry u := Or.inr (Or.inr (Or.inl hj0))
        have hext : isExtremum c u ↔
            (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩) ∧
             c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩)) := by
          apply isExtremum_three_nbrs c (adj_up_self u hipos) (adj_down hilt u.2) (adj_right u.1 hjn)
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · exact Or.inr (Or.inr (mk_eq_right h1 h2 hjn))
          · omega
          · exact Or.inr (Or.inl (mk_eq_down h2 h1 hilt))
          · exact Or.inl (mk_eq_up h2 h1 hipos)
        simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
        have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hc3 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n) :=
          ⟨hipos, hilt, Or.inl hj0⟩
        have hse : u.1.val + 1 < m ∧ u.2.val + 1 < n := ⟨hilt, hjn⟩
        have hsw : ¬ (u.1.val + 1 < m ∧ 0 < u.2.val) := by omega
        have hne : 0 < u.1.val ∧ u.2.val + 1 < n := ⟨hipos, hjn⟩
        have hnw : ¬ (0 < u.1.val ∧ 0 < u.2.val) := by omega
        have hb1 : 0 < u.1.val ∧ u.1.val + 1 < m := ⟨hipos, hilt⟩
        have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
        have hn1 : 1 < n := by omega
        have hfin : (⟨1, hn1⟩ : Fin n) = ⟨u.2.val + 1, hjn⟩ := Fin.ext (by show 1 = u.2.val + 1; omega)
        simp only [dif_neg hc1, dif_neg hc2, dif_pos hc3, dif_pos hj0, dif_pos hn1, hfin,
          dif_pos hse, dif_neg hsw, dif_pos hne, dif_neg hnw, if_pos hb1, if_neg hb2,
          Nat.add_zero]
        have hU := (hc _ _ (adj_up_self u hipos)).symm
        have hD := (hc _ _ (adj_down hilt u.2)).symm
        have hM := (hc _ _ (adj_right u.1 hjn)).symm
        have hid := side_turns_identity hU hD hM
        have heq1 : (c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val + 1, hilt⟩, u.2)) ↔
            (c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩)) := eq_comm
        have heq2 : (c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val - 1, by omega⟩, u.2)) ↔
            (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩)) := eq_comm
        simp only [heq1, heq2]
        omega
      · by_cases hjm : u.2.val + 1 = n
        · -- 右边内部点 (i, n - 1), 0 < i < m - 1
          have hjpos : 0 < u.2.val := by omega
          have hb : isBdry u := Or.inr (Or.inr (Or.inr hjm))
          have hext : isExtremum c u ↔
              (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩) ∧
               c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩)) := by
            apply isExtremum_three_nbrs c (adj_up_self u hipos) (adj_down hilt u.2) (adj_left_self u hjpos)
            intro w hw
            rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
            · omega
            · exact Or.inr (Or.inr (mk_eq_left h1 h2 hjpos))
            · exact Or.inr (Or.inl (mk_eq_down h2 h1 hilt))
            · exact Or.inl (mk_eq_up h2 h1 hipos)
          simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hb, if_true, hext]
          have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          have hc3 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n) :=
            ⟨hipos, hilt, Or.inr hjm⟩
          have hse : ¬ (u.1.val + 1 < m ∧ u.2.val + 1 < n) := by omega
          have hsw : u.1.val + 1 < m ∧ 0 < u.2.val := ⟨hilt, hjpos⟩
          have hne : ¬ (0 < u.1.val ∧ u.2.val + 1 < n) := by omega
          have hnw : 0 < u.1.val ∧ 0 < u.2.val := ⟨hipos, hjpos⟩
          have hb1 : 0 < u.1.val ∧ u.1.val + 1 < m := ⟨hipos, hilt⟩
          have hb2 : ¬ (0 < u.2.val ∧ u.2.val + 1 < n) := by omega
          simp only [dif_neg hc1, dif_neg hc2, dif_pos hc3, dif_neg hj0,
            dif_neg hse, dif_pos hsw, dif_neg hne, dif_pos hnw, if_pos hb1, if_neg hb2,
            Nat.add_zero, Nat.zero_add]
          have hU := (hc _ _ (adj_up_self u hipos)).symm
          have hD := (hc _ _ (adj_down hilt u.2)).symm
          have hM := (hc _ _ (adj_left_self u hjpos)).symm
          have hid := side_turns_identity hU hD hM
          have heq1 : (c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, hilt⟩, u.2)) ↔
              (c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩)) := eq_comm
          have heq2 : (c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val - 1, by omega⟩, u.2)) ↔
              (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩)) := eq_comm
          simp only [heq1, heq2]
          omega
        · -- 严格内部点 (i, j)
          have hjpos : 0 < u.2.val := by omega
          have hjn : u.2.val + 1 < n := by omega
          have hnb : ¬ isBdry u := by unfold isBdry; omega
          have hext : isExtremum c u ↔
              (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩) ∧
               c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val + 1, hilt⟩, u.2) ∧
               c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩)) := by
            apply isExtremum_four_nbrs c (adj_up_self u hipos) (adj_right u.1 hjn)
              (adj_down hilt u.2) (adj_left_self u hjpos)
            intro w hw
            rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
            · exact Or.inr (Or.inl (mk_eq_right h1 h2 hjn))
            · exact Or.inr (Or.inr (Or.inr (mk_eq_left h1 h2 hjpos)))
            · exact Or.inr (Or.inr (Or.inl (mk_eq_down h2 h1 hilt)))
            · exact Or.inl (mk_eq_up h2 h1 hipos)
          simp only [vertexTurns, saddleWeight, baseWeight, extWeight, hnb, if_false, hext]
          have hc1 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n :=
            ⟨hipos, hilt, hjpos, hjn⟩
          have hse : u.1.val + 1 < m ∧ u.2.val + 1 < n := ⟨hilt, hjn⟩
          have hsw : u.1.val + 1 < m ∧ 0 < u.2.val := ⟨hilt, hjpos⟩
          have hne : 0 < u.1.val ∧ u.2.val + 1 < n := ⟨hipos, hjn⟩
          have hnw : 0 < u.1.val ∧ 0 < u.2.val := ⟨hipos, hjpos⟩
          have hb1 : 0 < u.1.val ∧ u.1.val + 1 < m := ⟨hipos, hilt⟩
          have hb2 : 0 < u.2.val ∧ u.2.val + 1 < n := ⟨hjpos, hjn⟩
          simp only [dif_pos hc1, dif_pos hse, dif_pos hsw, dif_pos hne, dif_pos hnw,
            if_pos hb1, if_pos hb2]
          have hN := (hc _ _ (adj_up_self u hipos)).symm
          have hE := (hc _ _ (adj_right u.1 hjn)).symm
          have hS := (hc _ _ (adj_down hilt u.2)).symm
          have hW := (hc _ _ (adj_left_self u hjpos)).symm
          have hid := int_turns_identity hN hE hS hW
          have heqSW : (c (u.1, ⟨u.2.val - 1, by omega⟩) = c (⟨u.1.val + 1, hilt⟩, u.2)) ↔
              (c (⟨u.1.val + 1, hilt⟩, u.2) = c (u.1, ⟨u.2.val - 1, by omega⟩)) := eq_comm
          have heqNE : (c (u.1, ⟨u.2.val + 1, hjn⟩) = c (⟨u.1.val - 1, by omega⟩, u.2)) ↔
              (c (⟨u.1.val - 1, by omega⟩, u.2) = c (u.1, ⟨u.2.val + 1, hjn⟩)) := eq_comm
          simp only [heqSW, heqNE]
          split_ifs at hid ⊢ <;> omega

/-- 全局离散 Poincare-Hopf 恒等式：2S + (b₃ + 2s₄) + d_bdry + 2 = 2d。 -/
private lemma poincare_hopf {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    2 * saddleSqCount c + totalSaddleWeight c + bdryExtCount c + 2 = 2 * extremumCount c := by
  have hsum :
      (∑ u : Fin m × Fin n, vertexTurns c u) + totalSaddleWeight c =
        (∑ u : Fin m × Fin n, baseWeight u) + (∑ u : Fin m × Fin n, extWeight c u) := by
    unfold totalSaddleWeight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => vertex_local_identity hm hn hc u
  have h1 := sum_sqTurns_eq_sum_vertexTurns hm hn c
  have h2 := sum_sqTurns_eq hc
  have h3 := sum_baseWeight hm hn
  have h4 := sum_extWeight_add_bdry c
  omega

/-! ### 5. 非一致行间隙下界：m - 1 ≤ S + g_R -/

/-- 每个非一致行间隙至少包含一个 2×2 鞍点方格。 -/
private lemma nonunif_row_has_saddle {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) (i : Fin (m - 1))
    (hnu : ¬ ∀ c₁ c₂ : Fin n,
      c (⟨i.val + 1, by omega⟩, c₁) - c (⟨i.val, by omega⟩, c₁) =
      c (⟨i.val + 1, by omega⟩, c₂) - c (⟨i.val, by omega⟩, c₂)) :
    ∃ j : Fin (n - 1), isSaddleSq c i j := by
  by_contra hno
  push Not at hno
  apply hnu
  -- 先证相邻列之间的纵向差全部相等
  have hadj : ∀ j : ℕ, (hj : j + 1 < n) →
      c (⟨i.val + 1, by omega⟩, ⟨j, by omega⟩) - c (⟨i.val, by omega⟩, ⟨j, by omega⟩) =
      c (⟨i.val + 1, by omega⟩, ⟨j + 1, hj⟩) - c (⟨i.val, by omega⟩, ⟨j + 1, hj⟩) := by
    intro j hj
    have hns := hno ⟨j, by omega⟩
    have hiff := sq_saddle_iff_vdiff
      (proper_horiz hc ⟨i.val, by omega⟩ hj)
      (proper_vert hc (by omega) ⟨j, by omega⟩)
      (proper_vert hc (by omega) ⟨j + 1, hj⟩)
      (proper_horiz hc ⟨i.val + 1, by omega⟩ hj)
    by_contra hne
    exact hns (hiff.mp hne)
  -- 归纳证所有列与第 0 列的纵向差相等
  have hall0 : ∀ k : ℕ, (hk : k < n) →
      c (⟨i.val + 1, by omega⟩, ⟨k, hk⟩) - c (⟨i.val, by omega⟩, ⟨k, hk⟩) =
      c (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩) - c (⟨i.val, by omega⟩, ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hadj k hk, ih (by omega)]
  intro c₁ c₂
  rw [hall0 c₁.val c₁.isLt, hall0 c₂.val c₂.isLt]

/-- m - 1 ≤ S + g_R。 -/
private lemma row_gaps_le_saddles_add_unif {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    m - 1 ≤ saddleSqCount c + unifRowGaps c := by
  classical
  let P : Fin (m - 1) → Prop := fun i =>
    ∀ c₁ c₂ : Fin n,
      c (⟨i.val + 1, by omega⟩, c₁) - c (⟨i.val, by omega⟩, c₁) =
      c (⟨i.val + 1, by omega⟩, c₂) - c (⟨i.val, by omega⟩, c₂)
  have hsplit : (Finset.univ.filter (fun i => ¬ P i)).card + unifRowGaps c = m - 1 := by
    unfold unifRowGaps
    have h : (Finset.univ.filter (fun i => ¬ P i)).card + (Finset.univ.filter P).card =
        (Finset.univ : Finset (Fin (m - 1))).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em (P i)).symm
    simpa [P] using h
  have hle : (Finset.univ.filter (fun i => ¬ P i)).card ≤ saddleSqCount c := by
    unfold saddleSqCount
    have hex : ∀ i : Fin (m - 1), ∃ j : Fin (n - 1), ¬ P i → isSaddleSq c i j := by
      intro i
      by_cases hp : P i
      · exact ⟨⟨0, by omega⟩, fun h => absurd hp h⟩
      · obtain ⟨j, hj⟩ := nonunif_row_has_saddle hm hn hc i hp
        exact ⟨j, fun _ => hj⟩
    choose f hf using hex
    refine Finset.card_le_card_of_injOn (fun i => (i, f i)) ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hf i hi.2⟩
    · intro _ _ _ _ heq
      exact (Prod.mk.inj heq).1
  omega

/-! ### 6. 四条边界各至少含一个极值点（d_bdry ≥ 2） -/

/-- 顶行（第 0 行）必然至少包含一个极值点。 -/
private lemma top_row_has_ext {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    ∃ j : Fin n, isExtremum c (⟨0, by omega⟩, j) := by
  by_contra hno
  push Not at hno
  -- (0, 0) 非极值 => c(0, 1) ≠ c(1, 0)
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
  -- 归纳：对所有 j + 1 < n，c(1, j + 1) = c(0, j) 且 c(0, j + 1) ≠ c(1, j)
  have hind : ∀ j : ℕ, (hj : j + 1 < n) →
      c (⟨1, by omega⟩, ⟨j + 1, hj⟩) = c (⟨0, by omega⟩, ⟨j, by omega⟩) ∧
      c (⟨0, by omega⟩, ⟨j + 1, hj⟩) ≠ c (⟨1, by omega⟩, ⟨j, by omega⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, h00_ne⟩
      exact proper_tri_force
        (proper_horiz hc ⟨0, by omega⟩ hj)
        (proper_vert hc (by omega) ⟨0, by omega⟩)
        h00_ne
        (proper_vert hc (by omega) ⟨1, hj⟩)
        (proper_horiz hc ⟨1, by omega⟩ hj)
    | succ k ih =>
      intro hj
      obtain ⟨hprev_eq, _⟩ := ih (by omega)
      -- 考察顶行内部点 (0, k + 1)：左邻 (0, k) 与下邻 (1, k + 1) 已同色！
      -- 因 (0, k + 1) 非极值，故右邻 (0, k + 2) 必与左邻 (0, k) 异色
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
      exact proper_tri_force
        (proper_horiz hc ⟨0, by omega⟩ hj)
        (proper_vert hc (by omega) ⟨k + 1, by omega⟩)
        hne_diag
        (proper_vert hc (by omega) ⟨k + 2, hj⟩)
        (proper_horiz hc ⟨1, by omega⟩ hj)
  -- 在右上角 (0, n - 1) 处，左邻 (0, n - 2) 与下邻 (1, n - 1) 同色，导出极值矛盾！
  obtain ⟨hlast, _⟩ := hind (n - 2) (by omega)
  have hlast' : c (⟨0, by omega⟩, ⟨n - 2, by omega⟩) = c (⟨1, by omega⟩, ⟨n - 1, by omega⟩) := by
    have hfin : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by show n - 2 + 1 = n - 1; omega)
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

/-- 边界极值数至少为 2。 -/
private lemma two_le_bdryExtCount {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) :
    2 ≤ bdryExtCount c := by
  classical
  obtain ⟨j₁, hj₁⟩ := top_row_has_ext hm hn hc
  obtain ⟨j₂, hj₂⟩ := bot_row_has_ext hm hn hc
  let u₁ : Fin m × Fin n := (⟨0, by omega⟩, j₁)
  let u₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, j₂)
  have hne : u₁ ≠ u₂ := by
    intro h
    have := congrArg (fun x : Fin m × Fin n => x.1.val) h
    dsimp [u₁, u₂] at this
    omega
  have hsub : ({u₁, u₂} : Finset (Fin m × Fin n)) ⊆
      Finset.univ.filter (fun u => isExtremum c u ∧ isBdry u) := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁, Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂, Or.inr (Or.inl (by dsimp [u₂]; omega))⟩
  calc
    2 = ({u₁, u₂} : Finset (Fin m × Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ bdryExtCount c := Finset.card_le_card hsub

/-! ### 7. 刚性定理：若 d_bdry = 2 且 totalSaddleWeight = 0，则 d ≤ 2 -/

/-- 辅助：水平翻转保持边界极值数与鞍点权之和。 -/
private lemma bdryExtCount_flipCol {m n : ℕ} (c : Fin m × Fin n → ZMod 3) :
    bdryExtCount (flipColColor c) = bdryExtCount c := by
  classical
  unfold bdryExtCount
  refine Finset.card_bij (fun u _ => (u.1, u.2.rev)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, (isExtremum_flipCol_iff c u).mp hu.2.1, ?_⟩
    rcases hu.2.2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (by simp [Fin.val_rev]; omega)))
    · exact Or.inr (Or.inr (Or.inl (by simp [Fin.val_rev]; omega)))
  · intro u₁ _ u₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (Fin.rev_injective h2)
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨(v.1, v.2.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by ext <;> simp⟩
    · have hv2 : isExtremum c ((v.1, v.2.rev).1, (v.1, v.2.rev).2.rev) := by
        simpa only [Fin.rev_rev] using hv.2.1
      exact (isExtremum_flipCol_iff c (v.1, v.2.rev)).mpr hv2
    · rcases hv.2.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by simp [Fin.val_rev]; omega)))
      · exact Or.inr (Or.inr (Or.inl (by simp [Fin.val_rev]; omega)))

/-- 整数高度函数提升：先沿第 0 行走到第 j 列，再沿第 j 列走到第 i 行。 -/
private def liftHeight {m n : ℕ} (hm : 2 ≤ m) (_hn : 2 ≤ n)
    (c : Fin m × Fin n → ZMod 3) (i : Fin m) (j : Fin n) : ℤ :=
  (∑ t : Fin j.val, stepZ (c (⟨0, by omega⟩, ⟨t.val, by omega⟩))
      (c (⟨0, by omega⟩, ⟨t.val + 1, by omega⟩))) +
  (∑ r : Fin i.val, stepZ (c (⟨r.val, by omega⟩, j))
      (c (⟨r.val + 1, by omega⟩, j)))

private lemma liftHeight_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Fin m × Fin n → ZMod 3) :
    liftHeight hm hn c ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
  simp [liftHeight]

private lemma liftHeight_down {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Fin m × Fin n → ZMod 3) {i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    liftHeight hm hn c ⟨i + 1, hi⟩ j =
      liftHeight hm hn c ⟨i, by omega⟩ j + stepZ (c (⟨i, by omega⟩, j)) (c (⟨i + 1, hi⟩, j)) := by
  unfold liftHeight
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

private lemma liftHeight_right {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    (i : Fin m) {j : ℕ} (hj : j + 1 < n) :
    liftHeight hm hn c i ⟨j + 1, hj⟩ =
      liftHeight hm hn c i ⟨j, by omega⟩ + stepZ (c (i, ⟨j, by omega⟩)) (c (i, ⟨j + 1, hj⟩)) := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero =>
    unfold liftHeight
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  | succ k ih =>
    rw [liftHeight_down hm hn c hiv ⟨j + 1, hj⟩,
        liftHeight_down hm hn c hiv ⟨j, by omega⟩,
        ih (by omega)]
    have hsq := sq_step_comm
      (proper_horiz hc ⟨k, by omega⟩ hj)
      (proper_vert hc hiv ⟨j, by omega⟩)
      (proper_vert hc hiv ⟨j + 1, hj⟩)
      (proper_horiz hc ⟨k + 1, hiv⟩ hj)
    linarith

/-- 高度函数满足 1-Lipschitz 性质（相对左上角与右下角）。 -/
private lemma liftHeight_abs_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) (i : Fin m) (j : Fin n) :
    -(i.val + j.val : ℤ) ≤ liftHeight hm hn c i j ∧
    liftHeight hm hn c i j ≤ (i.val + j.val : ℤ) := by
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  induction iv with
  | zero =>
    induction jv with
    | zero => simp [liftHeight_zero]
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      rw [liftHeight_right hm hn hc ⟨0, hiv⟩ hjv]
      rcases stepZ_abs_one (c (⟨0, hiv⟩, ⟨k, by omega⟩)) (c (⟨0, hiv⟩, ⟨k + 1, hjv⟩)) with h | h <;>
        rw [h] <;> dsimp only at hlo hhi ⊢ <;> push_cast <;> omega
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    rw [liftHeight_down hm hn c hiv ⟨jv, hjv⟩]
    rcases stepZ_abs_one (c (⟨k, by omega⟩, ⟨jv, hjv⟩)) (c (⟨k + 1, hiv⟩, ⟨jv, hjv⟩)) with h | h <;>
      rw [h] <;> dsimp only at hlo hhi ⊢ <;> push_cast <;> omega

private lemma liftHeight_diff_end_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) (i : Fin m) (j : Fin n) :
    -(((m - 1 - i.val : ℕ) + (n - 1 - j.val : ℕ) : ℕ) : ℤ) ≤
      liftHeight hm hn c ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ - liftHeight hm hn c i j ∧
    liftHeight hm hn c ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ - liftHeight hm hn c i j ≤
      (((m - 1 - i.val : ℕ) + (n - 1 - j.val : ℕ) : ℕ) : ℤ) := by
  -- 对步数 k = (m - 1 - i) + (n - 1 - j) 做归纳
  suffices ∀ s : ℕ, ∀ (i : Fin m) (j : Fin n),
      (m - 1 - i.val) + (n - 1 - j.val) = s →
      -(s : ℤ) ≤ liftHeight hm hn c ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ - liftHeight hm hn c i j ∧
      liftHeight hm hn c ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ - liftHeight hm hn c i j ≤ (s : ℤ) by
    exact this ((m - 1 - i.val) + (n - 1 - j.val)) i j rfl
  intro s
  induction s with
  | zero =>
    intro i j hs
    have hi : i = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
    have hj : j = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi, hj]
    simp
  | succ k ih =>
    intro i j hs
    by_cases hi : i.val + 1 < m
    · obtain ⟨hlo, hhi⟩ := ih ⟨i.val + 1, hi⟩ j (by dsimp; omega)
      rw [liftHeight_down hm hn c hi j] at hlo hhi
      simp only [Fin.eta] at hlo hhi
      rcases stepZ_abs_one (c (i, j)) (c (⟨i.val + 1, hi⟩, j)) with h | h <;>
        rw [h] at hlo hhi <;> push_cast <;> omega
    · have hj : j.val + 1 < n := by omega
      obtain ⟨hlo, hhi⟩ := ih i ⟨j.val + 1, hj⟩ (by dsimp; omega)
      rw [liftHeight_right hm hn hc i hj] at hlo hhi
      simp only [Fin.eta] at hlo hhi
      rcases stepZ_abs_one (c (i, j)) (c (i, ⟨j.val + 1, hj⟩)) with h | h <;>
        rw [h] at hlo hhi <;> push_cast <;> omega

/-- 当左上角与右下角为仅有的两个边界极值且无边界鞍点时，极值总数不超过 2。 -/
private lemma rigidity_diag_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    (honly : ∀ u : Fin m × Fin n, isBdry u → isExtremum c u →
      (u.1.val = 0 ∧ u.2.val = 0) ∨ (u.1.val + 1 = m ∧ u.2.val + 1 = n))
    (hsad : ∀ u : Fin m × Fin n, saddleWeight c u = 0) :
    extremumCount c ≤ 2 := by
  classical
  -- 令 s₀ 为第一步 (0, 0) -> (0, 1) 的高度增量
  let s₀ : ℤ := stepZ (c (⟨0, by omega⟩, ⟨0, by omega⟩)) (c (⟨0, by omega⟩, ⟨1, by omega⟩))
  -- 1. 顶行所有相邻水平步长均等于 s₀
  have htop_step : ∀ j : ℕ, (hj : j + 1 < n) →
      stepZ (c (⟨0, by omega⟩, ⟨j, by omega⟩)) (c (⟨0, by omega⟩, ⟨j + 1, hj⟩)) = s₀ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ k ih =>
      intro hj
      have hprev := ih (by omega)
      -- 在上边内部点 u = (0, k + 1) 处，既非极值也非边鞍点 => 左邻 ≠ 右邻
      let u : Fin m × Fin n := (⟨0, by omega⟩, ⟨k + 1, by omega⟩)
      have hne_ext : ¬ isExtremum c u := by
        intro he
        have := honly u (Or.inl rfl) he
        dsimp [u] at this; omega
      have hne_sad := hsad u
      have hLR : c (⟨0, by omega⟩, ⟨k, by omega⟩) ≠ c (⟨0, by omega⟩, ⟨k + 2, hj⟩) := by
        intro heq
        -- 若左邻 = 右邻，则与下邻比较必为极值或边鞍点
        by_cases hM : c (⟨0, by omega⟩, ⟨k, by omega⟩) = c (⟨1, by omega⟩, ⟨k + 1, by omega⟩)
        · apply hne_ext
          refine (isExtremum_three_nbrs c
            (adj_left ⟨0, by omega⟩ (show k + 1 < n by omega))
            (adj_right ⟨0, by omega⟩ hj)
            (adj_down (by omega) ⟨k + 1, by omega⟩) ?_).mpr ⟨hM, heq.symm.trans hM⟩
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · exact Or.inr (Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp [u] at h2 ⊢; omega))))
          · exact Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp [u] at h2 ⊢; omega)))
          · exact Or.inr (Or.inr (Prod.ext (Fin.ext (by dsimp [u] at h1 ⊢; omega)) h2.symm))
          · dsimp [u] at h1; omega
        · -- 否则为边鞍点，saddleWeight = 1 ≠ 0
          have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by
            dsimp [u]; omega
          have hc2 : (u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n := by
            dsimp [u]; exact ⟨Or.inl rfl, by omega, hj⟩
          have hu0 : u.1.val = 0 := rfl
          have hm1 : 1 < m := by omega
          simp only [saddleWeight, dif_neg hc1, dif_pos hc2, dif_pos hu0, dif_pos hm1] at hne_sad
          have hcond : c (u.1, ⟨u.2.val - 1, by omega⟩) = c (u.1, ⟨u.2.val + 1, hj⟩) ∧
              c (u.1, ⟨u.2.val - 1, by omega⟩) ≠ c (⟨1, hm1⟩, u.2) := by
            have h1 : (⟨u.2.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
              Fin.ext (by show u.2.val - 1 = k; dsimp [u])
            have h2 : (⟨u.2.val + 1, hj⟩ : Fin n) = ⟨k + 2, hj⟩ :=
              Fin.ext (by show u.2.val + 1 = k + 2; dsimp [u])
            rw [h1, h2]
            exact ⟨heq, hM⟩
          simp only [if_pos hcond] at hne_sad
          omega
      rw [← hprev]
      exact (stepZ_eq_of_ne_three
        (proper_horiz hc ⟨0, by omega⟩ (by omega))
        (proper_horiz hc ⟨0, by omega⟩ hj)
        hLR).symm
  -- 2. 右上角 (0, n - 1) 非极值 => 第一个向下步长等于 s₀
  have htr_step :
      stepZ (c (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) (c (⟨1, by omega⟩, ⟨n - 1, by omega⟩)) = s₀ := by
    let u : Fin m × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    have hne_ext : ¬ isExtremum c u := by
      intro he
      have := honly u (Or.inl rfl) he
      dsimp [u] at this; omega
    have hne_col : c (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ≠ c (⟨1, by omega⟩, ⟨n - 1, by omega⟩) := by
      intro heq
      apply hne_ext
      have hadjL : adjacent u (⟨0, by omega⟩, ⟨n - 2, by omega⟩) :=
        Or.inl ⟨rfl, Or.inr (by show n - 2 + 1 = n - 1; omega)⟩
      refine (isExtremum_two_nbrs c hadjL (adj_down (by omega) ⟨n - 1, by omega⟩) ?_).mpr heq
      intro w hw
      rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
      · dsimp [u] at h2; omega
      · exact Or.inl (Prod.ext h1.symm (Fin.ext (by dsimp [u] at h2 ⊢; omega)))
      · exact Or.inr (Prod.ext (Fin.ext (by dsimp [u] at h1 ⊢; omega)) h2.symm)
      · dsimp [u] at h1; omega
    have hlast := htop_step (n - 2) (by omega)
    have heq_fin : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by show n - 2 + 1 = n - 1; omega)
    rw [heq_fin] at hlast
    rw [← hlast]
    have hph : c (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ≠ c (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
      have h0 := proper_horiz hc ⟨0, by omega⟩ (show n - 2 + 1 < n by omega)
      rw [heq_fin] at h0
      exact h0
    exact (stepZ_eq_of_ne_three hph (proper_vert hc (by omega) ⟨n - 1, by omega⟩) hne_col).symm
  -- 3. 最右列所有向下步长均等于 s₀
  have hright_step : ∀ i : ℕ, (hi : i + 1 < m) →
      stepZ (c (⟨i, by omega⟩, ⟨n - 1, by omega⟩)) (c (⟨i + 1, hi⟩, ⟨n - 1, by omega⟩)) = s₀ := by
    intro i
    induction i with
    | zero => intro _; exact htr_step
    | succ k ih =>
      intro hi
      have hprev := ih (by omega)
      let u : Fin m × Fin n := (⟨k + 1, by omega⟩, ⟨n - 1, by omega⟩)
      have hne_ext : ¬ isExtremum c u := by
        intro he
        have := honly u (Or.inr (Or.inr (Or.inr (by dsimp [u]; omega)))) he
        dsimp [u] at this; omega
      have hne_sad := hsad u
      have hUD : c (⟨k, by omega⟩, ⟨n - 1, by omega⟩) ≠ c (⟨k + 2, hi⟩, ⟨n - 1, by omega⟩) := by
        intro heq
        by_cases hM : c (⟨k, by omega⟩, ⟨n - 1, by omega⟩) = c (⟨k + 1, by omega⟩, ⟨n - 2, by omega⟩)
        · apply hne_ext
          have hadjL : adjacent u (⟨k + 1, by omega⟩, ⟨n - 2, by omega⟩) :=
            Or.inl ⟨rfl, Or.inr (by show n - 2 + 1 = n - 1; omega)⟩
          refine (isExtremum_three_nbrs c
            (adj_up (show k + 1 < m by omega) ⟨n - 1, by omega⟩)
            (adj_down hi ⟨n - 1, by omega⟩)
            hadjL ?_).mpr ⟨hM, heq.symm.trans hM⟩
          intro w hw
          rcases hw with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · dsimp [u] at h2; omega
          · exact Or.inr (Or.inr (Prod.ext h1.symm (Fin.ext (by dsimp [u] at h2 ⊢; omega))))
          · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by dsimp [u] at h1 ⊢; omega)) h2.symm))
          · exact Or.inl (Prod.ext (Fin.ext (by dsimp [u] at h1 ⊢; omega)) h2.symm)
        · have hc1 : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by
            dsimp [u]; omega
          have hc2 : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) := by
            dsimp [u]; omega
          have hc3 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n) := by
            dsimp [u]; exact ⟨by omega, hi, Or.inr (by omega)⟩
          have hu0 : ¬ (u.2.val = 0) := by dsimp [u]; omega
          simp only [saddleWeight, dif_neg hc1, dif_neg hc2, dif_pos hc3, dif_neg hu0] at hne_sad
          have hcond : c (⟨u.1.val - 1, by omega⟩, u.2) = c (⟨u.1.val + 1, hi⟩, u.2) ∧
              c (⟨u.1.val - 1, by omega⟩, u.2) ≠ c (u.1, ⟨u.2.val - 1, by omega⟩) := by
            have hfin1 : (⟨u.1.val - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
              Fin.ext (by show u.1.val - 1 = k; dsimp [u])
            have hfin2 : (⟨u.1.val + 1, hi⟩ : Fin m) = ⟨k + 2, hi⟩ :=
              Fin.ext (by show u.1.val + 1 = k + 2; dsimp [u])
            have hfin3 : (⟨u.2.val - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
              Fin.ext (by show u.2.val - 1 = n - 2; dsimp [u]; omega)
            rw [hfin1, hfin2, hfin3]
            exact ⟨heq, hM⟩
          simp only [if_pos hcond] at hne_sad
          omega
      rw [← hprev]
      exact (stepZ_eq_of_ne_three
        (proper_vert hc (by omega) ⟨n - 1, by omega⟩)
        (proper_vert hc hi ⟨n - 1, by omega⟩)
        hUD).symm
  -- 4. 由此算出右下角总高度 liftHeight(m-1, n-1) = ((m-1)+(n-1)) * s₀
  have hEnd : liftHeight hm hn c ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      (((m - 1) + (n - 1) : ℕ) : ℤ) * s₀ := by
    unfold liftHeight
    have hS1 : (∑ t : Fin (n - 1), stepZ (c (⟨0, by omega⟩, ⟨t.val, by omega⟩))
        (c (⟨0, by omega⟩, ⟨t.val + 1, by omega⟩))) = ((n - 1 : ℕ) : ℤ) * s₀ := by
      calc
        _ = ∑ _t : Fin (n - 1), s₀ := Finset.sum_congr rfl fun t _ => htop_step t.val (by omega)
        _ = ((n - 1 : ℕ) : ℤ) * s₀ := by simp
    have hS2 : (∑ r : Fin (m - 1), stepZ (c (⟨r.val, by omega⟩, ⟨n - 1, by omega⟩))
        (c (⟨r.val + 1, by omega⟩, ⟨n - 1, by omega⟩))) = ((m - 1 : ℕ) : ℤ) * s₀ := by
      calc
        _ = ∑ _r : Fin (m - 1), s₀ := Finset.sum_congr rfl fun r _ => hright_step r.val (by omega)
        _ = ((m - 1 : ℕ) : ℤ) * s₀ := by simp
    rw [hS1, hS2]
    push_cast; ring
  -- 5. 由 1-Lipschitz 夹逼，整个网格每一点的高度均为 (i + j) * s₀
  have hAll : ∀ (i : Fin m) (j : Fin n),
      liftHeight hm hn c i j = ((i.val + j.val : ℕ) : ℤ) * s₀ := by
    intro i j
    obtain ⟨h1lo, h1hi⟩ := liftHeight_abs_le hm hn hc i j
    obtain ⟨h2lo, h2hi⟩ := liftHeight_diff_end_le hm hn hc i j
    rw [hEnd] at h2lo h2hi
    rcases stepZ_abs_one (c (⟨0, by omega⟩, ⟨0, by omega⟩)) (c (⟨0, by omega⟩, ⟨1, by omega⟩)) with hs | hs
    · change s₀ = 1 at hs
      rw [hs] at h2lo h2hi ⊢
      omega
    · change s₀ = -1 at hs
      rw [hs] at h2lo h2hi ⊢
      omega
  -- 6. 除 (0,0) 与 (m-1, n-1) 外的任意格点均有两个步长相反的邻居，故绝非极值！
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let cmn : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hsub : (Finset.univ.filter fun u : Fin m × Fin n =>
      ∀ v w, adjacent u v → adjacent u w → c v = c w) ⊆ {c00, cmn} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    by_contra hnot
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    -- 构造一个高度为 h(u) - s₀ 的邻居 v₁ 和一个高度为 h(u) + s₀ 的邻居 v₂
    have hv1 : ∃ v₁, adjacent u v₁ ∧ stepZ (c u) (c v₁) = -s₀ := by
      by_cases hi : 0 < u.1.val
      · refine ⟨(⟨u.1.val - 1, by omega⟩, u.2), adj_up_self u hi, ?_⟩
        have hd := liftHeight_down hm hn c (show u.1.val - 1 + 1 < m by omega) u.2
        have hfin : (⟨u.1.val - 1 + 1, by omega⟩ : Fin m) = u.1 :=
          Fin.ext (by show u.1.val - 1 + 1 = u.1.val; omega)
        rw [hfin, hAll, hAll] at hd
        have hst : stepZ (c (⟨u.1.val - 1, by omega⟩, u.2)) (c u) = s₀ := by
          have hnat : u.1.val + u.2.val = (u.1.val - 1 + u.2.val) + 1 := by omega
          rw [hnat] at hd
          push_cast at hd
          linarith
        rw [stepZ_antisymm (hc _ _ (adj_symm (adj_up_self u hi))), hst]
      · have hj : 0 < u.2.val := by
          by_contra h0
          apply hnot.1
          exact Prod.ext (Fin.ext (by show u.1.val = 0; omega)) (Fin.ext (by show u.2.val = 0; omega))
        refine ⟨(u.1, ⟨u.2.val - 1, by omega⟩), adj_left_self u hj, ?_⟩
        have hr := liftHeight_right hm hn hc u.1 (show u.2.val - 1 + 1 < n by omega)
        have hfin : (⟨u.2.val - 1 + 1, by omega⟩ : Fin n) = u.2 :=
          Fin.ext (by show u.2.val - 1 + 1 = u.2.val; omega)
        rw [hfin, hAll, hAll] at hr
        have hst : stepZ (c (u.1, ⟨u.2.val - 1, by omega⟩)) (c u) = s₀ := by
          have hnat : u.1.val + u.2.val = (u.1.val + (u.2.val - 1)) + 1 := by omega
          rw [hnat] at hr
          push_cast at hr
          linarith
        rw [stepZ_antisymm (hc _ _ (adj_symm (adj_left_self u hj))), hst]
    have hv2 : ∃ v₂, adjacent u v₂ ∧ stepZ (c u) (c v₂) = s₀ := by
      by_cases hi : u.1.val + 1 < m
      · refine ⟨(⟨u.1.val + 1, hi⟩, u.2), adj_down_self u hi, ?_⟩
        have hd := liftHeight_down hm hn c hi u.2
        simp only [Fin.eta] at hd
        rw [hAll, hAll] at hd
        have hnat : (u.1.val + 1) + u.2.val = (u.1.val + u.2.val) + 1 := by omega
        dsimp only at hd
        rw [hnat] at hd
        push_cast at hd
        linarith
      · have hj : u.2.val + 1 < n := by
          by_contra h0
          apply hnot.2
          exact Prod.ext (Fin.ext (by show u.1.val = m - 1; omega)) (Fin.ext (by show u.2.val = n - 1; omega))
        refine ⟨(u.1, ⟨u.2.val + 1, hj⟩), adj_right_self u hj, ?_⟩
        have hr := liftHeight_right hm hn hc u.1 hj
        simp only [Fin.eta] at hr
        rw [hAll, hAll] at hr
        have hnat : u.1.val + (u.2.val + 1) = (u.1.val + u.2.val) + 1 := by omega
        dsimp only at hr
        rw [hnat] at hr
        push_cast at hr
        linarith
    obtain ⟨v₁, hadj1, hs1⟩ := hv1
    obtain ⟨v₂, hadj2, hs2⟩ := hv2
    have hne_col := color_ne_of_stepZ_neg (hc u v₁ hadj1) (hc u v₂ hadj2) (by rw [hs1, hs2])
    exact hne_col (hu.2 v₁ v₂ hadj1 hadj2)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

/-- 水平翻转保持总鞍点权不变。 -/
private lemma saddleWeight_flipCol {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) :
    saddleWeight (flipColColor c) u = saddleWeight c (u.1, u.2.rev) := by
  have hrev : (u.2.rev).val = n - 1 - u.2.val := by rw [Fin.val_rev]; omega
  have h1iff : (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n) ↔
      (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < (u.2.rev).val ∧ (u.2.rev).val + 1 < n) := by omega
  have h2iff : ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n) ↔
      ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < (u.2.rev).val ∧ (u.2.rev).val + 1 < n) := by omega
  have h3iff : (0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)) ↔
      (0 < u.1.val ∧ u.1.val + 1 < m ∧ ((u.2.rev).val = 0 ∨ (u.2.rev).val + 1 = n)) := by omega
  unfold saddleWeight
  dsimp only
  by_cases h1 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < u.2.val ∧ u.2.val + 1 < n
  · have h1' := h1iff.mp h1
    simp only [dif_pos h1, dif_pos h1']
    refine if_congr ?_ rfl rfl
    dsimp only [flipColColor]
    have hL : c (u.1, (⟨u.2.val - 1, by omega⟩ : Fin n).rev) = c (u.1, ⟨(u.2.rev).val + 1, h1'.2.2.2⟩) :=
      congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
    have hR : c (u.1, (⟨u.2.val + 1, h1.2.2.2⟩ : Fin n).rev) = c (u.1, ⟨(u.2.rev).val - 1, by omega⟩) :=
      congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
    rw [hL, hR]
    constructor
    · rintro ⟨a, b, d⟩
      exact ⟨a, b.symm, by rw [← b]; exact d⟩
    · rintro ⟨a, b, d⟩
      exact ⟨a, b.symm, by rw [← b]; exact d⟩
  · have h1' : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ 0 < (u.2.rev).val ∧ (u.2.rev).val + 1 < n) :=
      fun x => h1 (h1iff.mpr x)
    simp only [dif_neg h1, dif_neg h1']
    by_cases h2 : (u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < u.2.val ∧ u.2.val + 1 < n
    · have h2' := h2iff.mp h2
      simp only [dif_pos h2, dif_pos h2']
      refine if_congr ?_ rfl rfl
      dsimp only [flipColColor]
      have hL : c (u.1, (⟨u.2.val - 1, by omega⟩ : Fin n).rev) = c (u.1, ⟨(u.2.rev).val + 1, h2'.2.2⟩) :=
        congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
      have hR : c (u.1, (⟨u.2.val + 1, h2.2.2⟩ : Fin n).rev) = c (u.1, ⟨(u.2.rev).val - 1, by omega⟩) :=
        congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
      rw [hL, hR]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨a.symm, by rw [← a]; exact b⟩
      · rintro ⟨a, b⟩
        exact ⟨a.symm, by rw [← a]; exact b⟩
    · have h2' : ¬ ((u.1.val = 0 ∨ u.1.val + 1 = m) ∧ 0 < (u.2.rev).val ∧ (u.2.rev).val + 1 < n) :=
        fun x => h2 (h2iff.mpr x)
      simp only [dif_neg h2, dif_neg h2']
      by_cases h3 : 0 < u.1.val ∧ u.1.val + 1 < m ∧ (u.2.val = 0 ∨ u.2.val + 1 = n)
      · have h3' := h3iff.mp h3
        simp only [dif_pos h3, dif_pos h3', flipColColor]
        by_cases hj0 : u.2.val = 0
        · have hj0' : ¬ ((u.2.rev).val = 0) := by omega
          have hn1 : 1 < n := by omega
          have hfin : c (u.1, (⟨1, hn1⟩ : Fin n).rev) = c (u.1, ⟨(u.2.rev).val - 1, by omega⟩) :=
            congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
          simp only [dif_pos hj0, dif_neg hj0', dif_pos hn1, hfin]
        · have hj0' : (u.2.rev).val = 0 := by omega
          have hn1 : 1 < n := by omega
          have hfin : c (u.1, (⟨u.2.val - 1, by omega⟩ : Fin n).rev) = c (u.1, ⟨1, hn1⟩) :=
            congrArg (fun x => c (u.1, x)) (Fin.ext (by simp [Fin.val_rev]; omega))
          simp only [dif_neg hj0, dif_pos hj0', dif_pos hn1, hfin]
      · have h3' : ¬ (0 < u.1.val ∧ u.1.val + 1 < m ∧ ((u.2.rev).val = 0 ∨ (u.2.rev).val + 1 = n)) :=
          fun x => h3 (h3iff.mpr x)
        simp only [dif_neg h3, dif_neg h3']

/-- 一般情况下的刚性定理：若 d_bdry = 2 且 totalSaddleWeight = 0，则 d ≤ 2。 -/
private lemma rigidity_two_bdry {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c)
    (hbdry : bdryExtCount c = 2) (hsad : totalSaddleWeight c = 0) :
    extremumCount c ≤ 2 := by
  classical
  have hsad0 : ∀ u : Fin m × Fin n, saddleWeight c u = 0 := by
    have := Finset.sum_eq_zero_iff.mp hsad
    exact fun u => this u (Finset.mem_univ u)
  -- 令 B 为全体边界极值集合（基数恰好为 2）
  let B : Finset (Fin m × Fin n) := Finset.univ.filter fun u => isExtremum c u ∧ isBdry u
  have hBcard : B.card = 2 := hbdry
  obtain ⟨jT, hjT⟩ := top_row_has_ext hm hn hc
  obtain ⟨jB, hjB⟩ := bot_row_has_ext hm hn hc
  obtain ⟨iL, hiL⟩ := left_col_has_ext hm hn hc
  obtain ⟨iR, hiR⟩ := right_col_has_ext hm hn hc
  let uT : Fin m × Fin n := (⟨0, by omega⟩, jT)
  let uB : Fin m × Fin n := (⟨m - 1, by omega⟩, jB)
  let uL : Fin m × Fin n := (iL, ⟨0, by omega⟩)
  let uR : Fin m × Fin n := (iR, ⟨n - 1, by omega⟩)
  have huT : uT ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT, Or.inl rfl⟩
  have huB : uB ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB, Or.inr (Or.inl (by dsimp [uB]; omega))⟩
  have huL : uL ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL, Or.inr (Or.inr (Or.inl rfl))⟩
  have huR : uR ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR, Or.inr (Or.inr (Or.inr (by dsimp [uR]; omega)))⟩
  have hTB_ne : uT ≠ uB := by
    intro h; have := congrArg (fun x : Fin m × Fin n => x.1.val) h; dsimp [uT, uB] at this; omega
  have hLR_ne : uL ≠ uR := by
    intro h; have := congrArg (fun x : Fin m × Fin n => x.2.val) h; dsimp [uL, uR] at this; omega
  have hBeq_TB : B = {uT, uB} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hTB_ne, hBcard]
  have hBeq_LR : B = {uL, uR} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hLR_ne, hBcard]
  -- 由 {uT, uB} = {uL, uR}，得到两类对角组合之一
  have huL_mem : uL ∈ ({uT, uB} : Finset (Fin m × Fin n)) := by rw [← hBeq_TB]; exact huL
  have huR_mem : uR ∈ ({uT, uB} : Finset (Fin m × Fin n)) := by rw [← hBeq_TB]; exact huR
  rw [Finset.mem_insert, Finset.mem_singleton] at huL_mem huR_mem
  rcases huL_mem with hLT | hLB
  · -- uL = uT => uT = (0, 0), 且 uR = uB => uB = (m-1, n-1)
    have hRB : uR = uB := by
      rcases huR_mem with hRT | hRB
      · exfalso; exact hLR_ne (hLT.trans hRT.symm)
      · exact hRB
    apply rigidity_diag_corners hm hn hc _ hsad0
    intro u hbu heu
    have huB_mem : u ∈ ({uT, uB} : Finset (Fin m × Fin n)) := by
      rw [← hBeq_TB]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu, hbu⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at huB_mem
    rcases huB_mem with rfl | rfl
    · left
      have h2 := congrArg (fun x : Fin m × Fin n => x.2.val) hLT
      dsimp [uL, uT] at h2
      exact ⟨rfl, h2.symm⟩
    · right
      have h2 := congrArg (fun x : Fin m × Fin n => x.2.val) hRB
      dsimp [uR, uB] at h2
      exact ⟨by dsimp [uB]; omega, by dsimp [uB]; omega⟩
  · -- uL = uB => uB = (m-1, 0), uR = uT => uT = (0, n-1)；水平翻转后归约到对角情形！
    have hRT : uR = uT := by
      rcases huR_mem with hRT | hRB
      · exact hRT
      · exfalso; exact hLR_ne (hLB.trans hRB.symm)
    rw [← extremumCount_flipCol c]
    apply rigidity_diag_corners hm hn (isProper_flipCol hc)
    · intro u hbu heu
      have heu' : isExtremum c (u.1, u.2.rev) := (isExtremum_flipCol_iff c u).mp heu
      have hbu' : isBdry (u.1, u.2.rev) := by
        rcases hbu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (by simp [Fin.val_rev]; omega)))
        · exact Or.inr (Or.inr (Or.inl (by simp [Fin.val_rev]; omega)))
      have hmem : (u.1, u.2.rev) ∈ ({uT, uB} : Finset (Fin m × Fin n)) := by
        rw [← hBeq_TB]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu', hbu'⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hrev := Fin.val_rev u.2
      rcases hmem with h1 | h2
      · left
        have hx := congrArg (fun x : Fin m × Fin n => x.1.val) h1
        have hy := congrArg (fun x : Fin m × Fin n => x.2.val) h1
        have hy2 := congrArg (fun x : Fin m × Fin n => x.2.val) hRT
        dsimp [uT, uR] at hx hy hy2
        exact ⟨hx, by omega⟩
      · right
        have hx := congrArg (fun x : Fin m × Fin n => x.1.val) h2
        have hy := congrArg (fun x : Fin m × Fin n => x.2.val) h2
        have hy2 := congrArg (fun x : Fin m × Fin n => x.2.val) hLB
        dsimp [uB, uL] at hx hy hy2
        exact ⟨by omega, by omega⟩
    · intro u
      rw [saddleWeight_flipCol hm hn c u]
      exact hsad0 _

/-! ### 8. 核心上界主定理与 H2 最终装配 -/

/-- 对任意合法 3-染色（m, n ≥ 2 且极值数 d ≥ 3），均有 m ≤ d - 2 + g_R。 -/
private theorem main_row_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : IsProper c) (hd : 3 ≤ extremumCount c) :
    m ≤ extremumCount c - 2 + unifRowGaps c := by
  have hPH := poincare_hopf hm hn hc
  have hGaps := row_gaps_le_saddles_add_unif hm hn hc
  have hBdry := two_le_bdryExtCount hm hn hc
  -- 证明 totalSaddleWeight c + bdryExtCount c ≥ 4
  have h4 : 4 ≤ totalSaddleWeight c + bdryExtCount c := by
    by_contra hlt
    push Not at hlt
    -- 由 hPH 知 totalSaddleWeight c + bdryExtCount c 为偶数
    have heven : Even (totalSaddleWeight c + bdryExtCount c) := by
      refine ⟨extremumCount c - saddleSqCount c - 1, ?_⟩
      omega
    rcases heven with ⟨k, hk⟩
    have hsum2 : totalSaddleWeight c + bdryExtCount c = 2 := by omega
    have hbdry2 : bdryExtCount c = 2 := by omega
    have hsad0 : totalSaddleWeight c = 0 := by omega
    have hle2 := rigidity_two_bdry hm hn hc hbdry2 hsad0
    omega
  omega

end OMA.P_arxiv_2606_22614_R2_H2

open OMA.P_arxiv_2606_22614_R2_H2

theorem OMA.solution : OMA.R_arxiv_2606_22614_R2.H2 := by
  intro d w₁ w₂ gR gC hd hne
  have hpos : 0 < Nat.card {color : Fin w₁ × Fin w₂ → ZMod 3 //
      isCore color ∧ extremumCount color = d ∧
      unifRowGaps color = gR ∧ unifColGaps color = gC} :=
    Nat.pos_of_ne_zero hne
  obtain ⟨c, hcore, hext, hgR, hgC⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨hw₁, hw₂, _, hprop, _, _⟩ := hcore
  constructor
  · have h1 := main_row_bound hw₁ hw₂ hprop (by omega : 3 ≤ extremumCount c)
    omega
  · have h2 := main_row_bound hw₂ hw₁ (isProper_transpose hprop)
      (by rw [extremumCount_transpose]; omega)
    rw [extremumCount_transpose, unifRowGaps_transpose] at h2
    omega
