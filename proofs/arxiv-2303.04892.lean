import OMAStatements.S_arxiv_2303_04892

namespace OMA.X_arxiv_2303_04892

open OMA.S_arxiv_2303_04892
open Filter

abbrev Mat := ℕ → ℕ → ℝ

def CutEq (n : ℕ) (A B : Mat) : Prop :=
  ∀ i j, i < n → j < n → A i j = B i j

def Shift (t : ℕ) (A : Mat) : Mat := fun i j => A (t + i) (t + j)

theorem red_succ_active (A : Mat) {t i j : ℕ} (hi : t < i) (hj : t < j) :
    red A (t + 1) i j = red A t i j - red A t i t * red A t t j / red A t t t := by
  simp [red, step, hi, hj]

theorem CutEq.symm {n : ℕ} {A B : Mat} (h : CutEq n A B) : CutEq n B A :=
  fun i j hi hj => (h i j hi hj).symm

theorem red_congr {n : ℕ} {A B : Mat} (h : CutEq n A B) {t i j : ℕ}
    (ht : t < n) (hi : i < n) (hj : j < n) : red A t i j = red B t i j := by
  induction t generalizing i j with
  | zero => exact h i j hi hj
  | succ t ih =>
      have ht' : t < n := by omega
      simp only [red, step]
      split
      · rw [ih ht' hi hj, ih ht' hi ht', ih ht' ht' hj, ih ht' ht' ht']
      · exact ih ht' hi hj

theorem shift_red (A : Mat) (b t : ℕ) :
    Shift b (red A (b + t)) = red (Shift b (red A b)) t := by
  induction t with
  | zero => simp [red]
  | succ t ih =>
      ext i j
      simp only [red, step, Shift]
      have hi : (b + t < b + i ∧ b + t < b + j) ↔ (t < i ∧ t < j) := by omega
      change (if b + t < b + i ∧ b + t < b + j then _ else _) = _
      have add_eq (x y : ℕ) : Nat.add x y = x + y := rfl
      simp only [hi, add_eq]
      have heq (u v : ℕ) := congrFun (congrFun ih u) v
      simp only [Shift] at heq
      rw [heq i j, heq i t, heq t j, heq t t]

theorem red_scaled (A : Mat) {c : ℝ} (hc : c ≠ 0) (t : ℕ) :
    red (fun i j => c * A i j) t = fun i j => c * red A t i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
      ext i j
      simp only [red, step, ih]
      split
      · by_cases hp : red A t t t = 0
        · simp [hp]
        · field_simp
      · rfl

def Block (b : ℕ) (Q U V W : Mat) : Mat := fun i j =>
  if i < b then
    if j < b then Q i j else U i (j - b)
  else
    if j < b then V (i - b) j else W (i - b) (j - b)

theorem block_red (b : ℕ) (d : ℝ) (Q V : Mat) (U W : ℕ → Mat)
    (hd : ∀ t < b, Q t t = d)
    (hupper : ∀ t j, t < j → j < b → Q t j = 0)
    (hu : ∀ t < b, ∀ i j, t < i → i < b →
      U (t + 1) i j = U t i j - Q i t * U t t j / d)
    (hw : ∀ t < b, ∀ i j, W (t + 1) i j = W t i j - V i t * U t t j / d)
    {t : ℕ} (ht : t ≤ b) {i j : ℕ} (hi : t ≤ i) (hj : t ≤ j) :
    red (Block b Q (U 0) V (W 0)) t i j = Block b Q (U t) V (W t) i j := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
      have htb : t < b := by omega
      have ht' : t ≤ b := by omega
      have hi' : t < i := by omega
      have hj' : t < j := by omega
      rw [red_succ_active _ hi' hj', ih ht' (by omega) (by omega),
        ih ht' (by omega) (le_refl _), ih ht' (le_refl _) (by omega),
        ih ht' (le_refl _) (le_refl _)]
      by_cases hib : i < b <;> by_cases hjb : j < b
      · simp [Block, hib, hjb, htb, hupper t j hj' hjb]
      · simpa [Block, hib, hjb, htb, hd t htb] using (hu t htb i (j - b) hi' hib).symm
      · simp [Block, hib, hjb, htb, hupper t j hj' hjb]
      · simpa [Block, hib, hjb, htb, hd t htb] using (hw t htb (i - b) (j - b)).symm

theorem block_prefix (b c : ℕ) {d : ℝ} (Q V : Mat) (U W : ℕ → Mat)
    (hd : ∀ t < b, Q t t = d)
    (hupper : ∀ t j, t < j → j < b → Q t j = 0)
    (hu : ∀ t < b, ∀ i j, t < i → i < b →
      U (t + 1) i j = U t i j - Q i t * U t t j / d)
    (hw : ∀ t < b, ∀ i j, W (t + 1) i j = W t i j - V i t * U t t j / d)
    (hQ : ∀ i j, i < b → j < b → |Q i j| ≤ |d|)
    (hU : ∀ t i j, t ≤ i → i < b → j < c → |U t i j| ≤ |d|)
    (hV : ∀ i j, i < c → j < b → |V i j| ≤ |d|)
    (hW : ∀ t < b, ∀ i j, i < c → j < c → |W t i j| ≤ |d|) :
    (∀ t < b, red (Block b Q (U 0) V (W 0)) t t t = d ∧
      ∀ i j, t ≤ i → i < b + c → t ≤ j → j < b + c →
        |red (Block b Q (U 0) V (W 0)) t i j| ≤ |d|) ∧
    Shift b (red (Block b Q (U 0) V (W 0)) b) = W b := by
  constructor
  · intro t ht
    have hr {i j : ℕ} := block_red b d Q V U W hd hupper hu hw (le_of_lt ht) (i := i) (j := j)
    refine ⟨?_, ?_⟩
    · rw [hr (le_refl _) (le_refl _)]
      simp [Block, ht, hd t ht]
    · intro i j hti hib htj hjb
      rw [hr hti htj]
      by_cases hi : i < b <;> by_cases hj : j < b
      · simpa [Block, hi, hj] using hQ i j hi hj
      · simpa [Block, hi, hj] using hU t i (j - b) hti hi (by omega)
      · simpa [Block, hi, hj] using hV (i - b) j (by omega) hj
      · simpa [Block, hi, hj] using hW t ht (i - b) (j - b) (by omega) (by omega)
  · ext i j
    simp only [Shift]
    rw [block_red b d Q V U W hd hupper hu hw (le_refl _) (by omega) (by omega)]
    simp [Block]

def Diag (d : ℝ) : Mat := fun i j => if i = j then d else 0

def Pre (b : ℕ) (d : ℝ) (U V W : Mat) : Mat := Block b (Diag d) U V W

theorem diagonal_prefix (b c : ℕ) (d : ℝ) (U V : Mat) (W : ℕ → Mat)
    (hw : ∀ t < b, ∀ i j, W (t + 1) i j = W t i j - V i t * U t j / d)
    (hU : ∀ i j, i < b → j < c → |U i j| ≤ |d|)
    (hV : ∀ i j, i < c → j < b → |V i j| ≤ |d|)
    (hW : ∀ t < b, ∀ i j, i < c → j < c → |W t i j| ≤ |d|) :
    (∀ t < b, red (Pre b d U V (W 0)) t t t = d ∧
      ∀ i j, t ≤ i → i < b + c → t ≤ j → j < b + c →
        |red (Pre b d U V (W 0)) t i j| ≤ |d|) ∧
    Shift b (red (Pre b d U V (W 0)) b) = W b := by
  unfold Pre
  refine block_prefix b c (Diag d) V (fun _ => U) W
    (by simp [Diag]) (fun t j ht _ => by simp [Diag, ne_of_lt ht]) ?_ hw ?_
    (fun _ _ _ _ hi hj => hU _ _ hi hj) hV hW
  · intro t ht i j hti hi
    simp [Diag, ne_of_gt hti]
  · intro i j hi hj
    by_cases h : i = j <;> simp [Diag, h]

def Prepends (b c : ℕ) (B A : Mat) : Prop :=
  (∀ t < b, red B t t t ≠ 0 ∧
    ∀ i j, t ≤ i → i < b + c → t ≤ j → j < b + c →
      |red B t i j| ≤ |red B t t t|) ∧
  Shift b (red B b) = A

theorem prepends_diag {b c : ℕ} {d : ℝ} {U V : Mat} {W : ℕ → Mat}
    (hd : d ≠ 0)
    (hw : ∀ t < b, ∀ i j, W (t + 1) i j = W t i j - V i t * U t j / d)
    (hU : ∀ i j, i < b → j < c → |U i j| ≤ |d|)
    (hV : ∀ i j, i < c → j < b → |V i j| ≤ |d|)
    (hW : ∀ t < b, ∀ i j, i < c → j < c → |W t i j| ≤ |d|) :
    Prepends b c (Pre b d U V (W 0)) (W b) := by
  obtain ⟨h, he⟩ := diagonal_prefix b c d U V W hw hU hV hW
  refine ⟨?_, he⟩
  intro t ht
  obtain ⟨hp, hz⟩ := h t ht
  rw [hp]
  exact ⟨hd, hz⟩

theorem prepends_isCP {b c : ℕ} {B A : Mat} (h : Prepends b c B A) (ha : IsCP c A) :
    IsCP (b + c) B := by
  intro t ht
  by_cases htb : t < b
  · exact h.1 t htb
  have heq (i j : ℕ) : red B (b + (t - b)) (b + i) (b + j) = red A (t - b) i j := by
    have he := shift_red B b (t - b)
    rw [h.2] at he
    exact congrFun (congrFun he i) j
  have hin : t - b < c := by omega
  obtain ⟨pn, pb⟩ := ha _ hin
  constructor
  · have hp := heq (t - b) (t - b)
    rw [Nat.add_sub_of_le (by omega : b ≤ t)] at hp
    rwa [hp]
  · intro i j hti hi htj hj
    have hv := pb (i-b) (j-b) (by omega) (by omega) (by omega) (by omega)
    rw [← heq, ← heq] at hv
    rwa [Nat.add_sub_of_le (by omega : b ≤ i), Nat.add_sub_of_le (by omega : b ≤ j),
      Nat.add_sub_of_le (by omega : b ≤ t)] at hv

theorem prepends_pivot {b c : ℕ} {B A : Mat} (h : Prepends b c B A) (t : ℕ) :
    red B (b + t) (b + t) (b + t) = red A t t t := by
  have he := shift_red B b t
  rw [h.2] at he
  exact congrFun (congrFun he t) t

theorem isCP_congr {n : ℕ} {A B : Mat} (he : CutEq n A B) (h : IsCP n A) : IsCP n B := by
  intro t ht
  obtain ⟨hp, hb⟩ := h t ht
  refine ⟨?_, ?_⟩
  · rwa [← red_congr he ht ht ht]
  · intro i j hti hi htj hj
    rw [← red_congr he ht hi hj, ← red_congr he ht ht ht]
    exact hb i j hti hi htj hj

theorem isCP_scaled {n : ℕ} {A : Mat} (h : IsCP n A) {c : ℝ} (hc : 0 < c) :
    IsCP n (fun i j => c * A i j) := by
  intro t ht
  obtain ⟨hp, hb⟩ := h t ht
  rw [red_scaled A hc.ne']
  refine ⟨mul_ne_zero hc.ne' hp, ?_⟩
  intro i j hti hi htj hj
  simpa only [abs_mul, abs_of_pos hc] using mul_le_mul_of_nonneg_left
    (hb i j hti hi htj hj) hc.le

def Neg4 (A : Mat) : Mat := fun i j => max (-(4 * A i j)) 0

def Pos4 (A : Mat) : Mat := fun i j => max (4 * A i j) 0

theorem part_nonneg (a : ℝ) : 0 ≤ max a 0 := le_max_right _ _

theorem part_le {a b : ℝ} (ha : a ≤ b) (hb : 0 ≤ b) : max a 0 ≤ b := max_le ha hb

theorem parts_diff (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- Two copies of this block let the final pivots subtract the negative part
of the input matrix from its positive part. -/
def DupDiag : Mat := fun i j => if i = j then 4 else if j < i then 2 else 0

theorem dupDiag_range (i j : ℕ) : 0 ≤ DupDiag i j ∧ DupDiag i j ≤ 4 := by
  unfold DupDiag
  split_ifs <;> norm_num

def DupU (t : ℕ) : Mat := fun i j => if j < t then 0 else DupDiag i j

def DupW (A : Mat) (t : ℕ) : Mat := fun i j => if j < t then 4 * A i j else Pos4 A i j

def CopyStage (m : ℕ) (A : Mat) : Mat := Block m DupDiag (DupU 0) (Neg4 A) (DupW A 0)

theorem copy_prepends {m : ℕ} {A : Mat} (hA : ∀ i j, i < m → j < m → |A i j| ≤ 1) :
    Prepends m m (CopyStage m A) (DupW A m) := by
  have hU : ∀ t < m, ∀ i j, t < i → i < m →
      DupU (t+1) i j = DupU t i j - DupDiag i t * DupU t t j / 4 := by
    intro t ht i j hti hi
    rcases lt_trichotomy j t with h | h | h
    · simp [DupU, h, show j < t + 1 by omega]
    · subst j
      simp [DupU, DupDiag, hti, hti.ne']
    · simp [DupU, DupDiag, not_lt.mpr h.le, show ¬ j < t+1 by omega, hti, hti.ne', h.ne]
  have hW : ∀ t < m, ∀ i j,
      DupW A (t+1) i j = DupW A t i j - Neg4 A i t * DupU t t j / 4 := by
    intro t ht i j
    rcases lt_trichotomy j t with h | h | h
    · simp [DupW, DupU, h, show j < t+1 by omega]
    · subst j
      simp only [DupW, DupU, DupDiag, Nat.lt_succ_self, lt_self_iff_false, if_true, if_false]
      have hh := parts_diff (4 * A i t)
      dsimp [Pos4, Neg4]
      linarith
    · simp [DupW, DupU, DupDiag, not_lt.mpr h.le, show ¬ j < t+1 by omega, h.ne]
  have hQ (i j : ℕ) (_ : i < m) (_ : j < m) : |DupDiag i j| ≤ |(4 : ℝ)| := by
    obtain ⟨hl, hu⟩ := dupDiag_range i j
    simpa [abs_of_nonneg hl] using hu
  have hUbound (t i j : ℕ) (_ : t ≤ i) (_ : i < m) (_ : j < m) :
      |DupU t i j| ≤ |(4 : ℝ)| := by
    obtain ⟨hl, hu⟩ := dupDiag_range i j
    by_cases h : j < t
    · norm_num [DupU, h]
    · simpa [DupU, h, abs_of_nonneg hl] using hu
  have hVbound (i j : ℕ) (hi : i < m) (hj : j < m) : |Neg4 A i j| ≤ |(4 : ℝ)| := by
    have ha := (abs_le.mp (hA i j hi hj)).1
    have h : 0 ≤ Neg4 A i j := part_nonneg _
    rw [abs_of_nonneg h, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact part_le (by linarith) (by norm_num)
  have hWbound (t : ℕ) (_ : t < m) (i j : ℕ) (hi : i < m) (hj : j < m) :
      |DupW A t i j| ≤ |(4 : ℝ)| := by
    have h := hA i j hi hj
    by_cases hb : j < t
    · simpa [DupW, hb, abs_mul] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
    · simp only [DupW, hb, if_false, Pos4, abs_of_nonneg (part_nonneg _)]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact part_le (by linarith [(abs_le.mp h).2]) (by norm_num)
  obtain ⟨hh, he⟩ := block_prefix m m (d := 4) DupDiag (Neg4 A) DupU (DupW A)
    (by simp [DupDiag]) (fun t j ht _ => by simp [DupDiag, ht.ne, not_lt.mpr ht.le])
    hU hW hQ hUbound hVbound hWbound
  refine ⟨?_, he⟩
  intro t ht
  obtain ⟨hp, hb⟩ := hh t ht
  unfold CopyStage
  rw [hp]
  exact ⟨by norm_num, hb⟩

noncomputable def Offset (d l u : ℝ) (A : Mat) : Mat :=
  Pre 1 d (fun _ _ => u) (fun _ _ => l) (fun i j => A i j + l * u / d)

theorem offset_prepends (n : ℕ) {d l u : ℝ} {A : Mat}
    (hd : d ≠ 0) (hl : |l| ≤ |d|) (hu : |u| ≤ |d|)
    (hA : ∀ i j, i < n → j < n → |A i j + l * u / d| ≤ |d|) :
    Prepends 1 n (Offset d l u A) A := by
  let W : ℕ → Mat := fun t i j => if t = 0 then A i j + l * u / d else A i j
  have hW : W 1 = A := by simp [W]
  rw [← hW]
  refine prepends_diag (W := W) hd ?_ (by intros; exact hu) (by intros; exact hl) ?_
  · intro t ht i j
    have he : t = 0 := by omega
    subst t
    simp [W]
  · intro t ht i j hi hj
    have he : t = 0 := by omega
    simpa [W, he] using hA i j hi hj

noncomputable def ShiftStage (m : ℕ) (A : Mat) : Mat := Offset 2 2 (-2) (CopyStage m A)

theorem copyStage_range {m : ℕ} {A : Mat} (hA : ∀ i j, i < m → j < m → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < m + m) (hj : j < m + m) :
    0 ≤ CopyStage m A i j ∧ CopyStage m A i j ≤ 4 := by
  by_cases hib : i < m <;> by_cases hjb : j < m
  · simpa [CopyStage, Block, hib, hjb] using dupDiag_range i j
  · simpa [CopyStage, Block, hib, hjb, DupU] using dupDiag_range i (j-m)
  · simp only [CopyStage, Block, hib, hjb, if_true, if_false, Neg4]
    have ha := (abs_le.mp (hA (i-m) j (by omega) hjb)).1
    exact ⟨part_nonneg _, part_le (by linarith) (by norm_num)⟩
  · simp only [CopyStage, Block, hib, hjb, if_false, DupW, Nat.not_lt_zero, Pos4]
    have ha := (abs_le.mp (hA (i-m) (j-m) (by omega) (by omega))).2
    exact ⟨part_nonneg _, part_le (by linarith) (by norm_num)⟩

theorem shift_prepends {m : ℕ} {A : Mat} (hA : ∀ i j, i < m → j < m → |A i j| ≤ 1) :
    Prepends 1 (m+m) (ShiftStage m A) (CopyStage m A) := by
  refine offset_prepends _ (by norm_num) (by norm_num) (by norm_num) ?_
  intro i j hi hj
  obtain ⟨hl, hu⟩ := copyStage_range hA hi hj
  rw [abs_le]
  constructor <;> linarith

theorem shift_apply {m : ℕ} {A : Mat} {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ShiftStage m A i j = CopyStage m A (i-1) (j-1) - 2 := by
  have hi' : ¬ i < 1 := by omega
  have hj' : ¬ j < 1 := by omega
  norm_num [ShiftStage, Offset, Pre, Block, hi', hj', sub_eq_add_neg]

theorem shift_column {m : ℕ} {A : Mat} {i : ℕ} (hi : 0 < i) : ShiftStage m A i 0 = 2 := by
  simp [ShiftStage, Offset, Pre, Block, show ¬ i < 1 by omega]

noncomputable def SplitU (m : ℕ) (A : Mat) : Mat := fun t j =>
  if j = 0 then 0 else max (-(ShiftStage m A (m + 1 + t) j)) 0

def SplitV (m : ℕ) : Mat := fun i t => if i = m + 1 + t then 2 else 0

noncomputable def SplitW (m : ℕ) (A : Mat) (t : ℕ) : Mat := fun i j =>
  if m + 1 + t ≤ i ∧ j ≠ 0 then max (ShiftStage m A i j) 0 else ShiftStage m A i j

noncomputable def SplitStage (m : ℕ) (A : Mat) : Mat :=
  Pre m 2 (SplitU m A) (SplitV m) (SplitW m A 0)

theorem split_update (m : ℕ) (A : Mat) (t i j : ℕ) :
    SplitW m A (t+1) i j = SplitW m A t i j - SplitV m i t * SplitU m A t j / 2 := by
  by_cases hi : i = m + 1 + t
  · subst i
    by_cases hj : j = 0
    · simp [SplitW, SplitU, hj]
    · have hn : ¬ m + 1 + (t + 1) ≤ m + 1 + t := by omega
      simp [SplitW, SplitU, SplitV, hn, hj]
  · have he : m + 1 + (t + 1) ≤ i ↔ m + 1 + t ≤ i := by omega
    simp [SplitW, SplitU, SplitV, hi, he]

theorem shift_range {m : ℕ} {A : Mat} (hA : ∀ i j, i < m → j < m → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < 1+(m+m)) (hj : j < 1+(m+m)) : |ShiftStage m A i j| ≤ 2 := by
  rcases Nat.eq_zero_or_pos i with hi₀ | hi₀
  · subst i
    by_cases h : j = 0
    · norm_num [h, ShiftStage, Offset, Pre, Block, Diag]
    · norm_num [ShiftStage, Offset, Pre, Block, Diag, show ¬ j < 1 by omega]
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · rw [shift_column hi₀]
    norm_num
  rw [shift_apply hi₀ hj₀, abs_le]
  obtain ⟨hl, hu⟩ := copyStage_range hA (i := i-1) (j := j-1) (by omega) (by omega)
  constructor <;> linarith

theorem split_prepends {m : ℕ} {A : Mat} (hA : ∀ i j, i < m → j < m → |A i j| ≤ 1) :
    Prepends m (1+(m+m)) (SplitStage m A) (SplitW m A m) := by
  refine prepends_diag (by norm_num) (fun t _ i j => split_update m A t i j) ?_ ?_ ?_
  · intro i j hi hj
    have h := (abs_le.mp (shift_range hA (i := m+1+i) (j := j) (by omega) hj)).1
    unfold SplitU
    by_cases h₀ : j = 0
    · norm_num [h₀]
    · rw [if_neg h₀, abs_of_nonneg (part_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact part_le (by linarith) (by norm_num)
  · intro i j hi hj
    unfold SplitV
    split <;> norm_num
  · intro t ht i j hi hj
    have hh := shift_range hA hi hj
    unfold SplitW
    split
    · rw [abs_of_nonneg (part_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact part_le (abs_le.mp hh).2 (by norm_num)
    · simpa using hh

theorem split_tail (m : ℕ) (A : Mat) : CutEq (1+(m+m)) (SplitW m A m) (ShiftStage m A) := by
  intro i j hi hj
  simp [SplitW, show ¬ m + 1 + m ≤ i by omega]

def Two (p : Prop) [Decidable p] : ℝ := if p then 2 else 0

theorem two_bounds (p : Prop) [Decidable p] : 0 ≤ Two p ∧ Two p ≤ 2 := by
  unfold Two
  split <;> norm_num

theorem two_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : Two p ≤ Two q := by
  by_cases hp : p
  · simp [Two, hp, h hp]
  · simpa [Two, hp] using (two_bounds q).1

theorem two_mul (p q : Prop) [Decidable p] [Decidable q] : Two p * Two q / 2 = Two (p ∧ q) := by
  unfold Two
  by_cases hp : p <;> by_cases hq : q <;> norm_num [hp, hq]

theorem two_remove (t s : ℕ) (p : Prop) [Decidable p] :
    Two (t+1 ≤ s ∧ p) = Two (t ≤ s ∧ p) - Two (s = t ∧ p) := by
  unfold Two
  rcases lt_trichotomy t s with h | rfl | h
  · simp [h.le, h.ne', show t+1 ≤ s by omega]
  · simp [show ¬t+1 ≤ t by omega]
  · simp [not_le.mpr h, h.ne, show ¬t+1 ≤ s by omega]

abbrev Row (k i : ℕ) : Prop := 2*k+1 ≤ i ∧ i < 4*k+1
abbrev Col (k j : ℕ) : Prop := 2*k+1 ≤ j
def RowIndex (k i : ℕ) : ℕ := i-(2*k+1)
def ColIndex (k j : ℕ) : ℕ := (j-(2*k+1)) % (2*k)

abbrev Narrow (k i j : ℕ) : Prop :=
  Row k i ∧ Col k j ∧ RowIndex k i % k < ColIndex k j % k

abbrev Cross (k i j : ℕ) : Prop :=
  Row k i ∧ Col k j ∧ RowIndex k i < k ∧ k ≤ ColIndex k j

abbrev ShiftRow (k i j : ℕ) : Prop := i = 2*k ∧ Col k j

/-- The first k pivots correct paired columns. The last two correct a cross block
and the row of the offset pivot. -/
def CoverU (k : ℕ) : Mat := fun t j =>
  if t < k then Two (Col k j ∧ ColIndex k j % k = t)
  else if t = k then Two (Col k j ∧ k ≤ ColIndex k j)
  else Two (Col k j)

def CoverV (k : ℕ) : Mat := fun i t =>
  if t < k then Two (Row k i ∧ RowIndex k i % k < t)
  else if t = k then Two (Row k i ∧ RowIndex k i < k)
  else Two (i = 2*k)

noncomputable def CoverW (k : ℕ) (A : Mat) (t : ℕ) : Mat := fun i j =>
  SplitStage (2*k) A i j + Two (t ≤ ColIndex k j % k ∧ Narrow k i j) +
    Two (t ≤ k ∧ Cross k i j) + Two (t ≤ k+1 ∧ ShiftRow k i j)

noncomputable def CoverStage (k : ℕ) (A : Mat) : Mat :=
  Pre (k+2) 2 (CoverU k) (CoverV k) (CoverW k A 0)

theorem cover_update {k : ℕ} (hk : 0 < k) (A : Mat) {t : ℕ} (ht : t < k+2) (i j : ℕ) :
    CoverW k A (t+1) i j = CoverW k A t i j - CoverV k i t * CoverU k t j / 2 := by
  unfold CoverW
  rw [two_remove t (ColIndex k j % k), two_remove t k, two_remove t (k+1)]
  have hres : ColIndex k j % k < k := Nat.mod_lt _ hk
  have hremove :
      Two (ColIndex k j % k = t ∧ Narrow k i j) + Two (k = t ∧ Cross k i j) +
        Two (k+1 = t ∧ ShiftRow k i j) = CoverV k i t * CoverU k t j / 2 := by
    rcases lt_trichotomy t k with h | rfl | h
    · have hn1 : k ≠ t := by omega
      have hn2 : k+1 ≠ t := by omega
      unfold CoverV CoverU
      simp only [h, if_true, two_mul, hn1, hn2, false_and]
      by_cases he : ColIndex k j % k = t <;> simp [Two, he, and_assoc, and_left_comm, and_comm]
    · have hf : ¬ t+1 = t := by omega
      simp only [CoverV, CoverU, lt_self_iff_false, if_false, if_true, hres.ne, hf, false_and]
      rw [two_mul]
      have he : (Row t i ∧ RowIndex t i < t) ∧ (Col t j ∧ t ≤ ColIndex t j) ↔ Cross t i j := by
        change _ ↔ Row t i ∧ Col t j ∧ RowIndex t i < t ∧ t ≤ ColIndex t j
        tauto
      simp only [Two, true_and, if_false, zero_add, add_zero, he]
    · have he : t = k+1 := by omega
      subst t
      have hlt : ¬ k+1 < k := by omega
      have hne : k+1 ≠ k := by omega
      have hr : ColIndex k j % k ≠ k+1 := by omega
      simp only [CoverV, CoverU, hlt, hne, hr, hne.symm, if_false, false_and]
      rw [two_mul]
      simp only [Two, true_and, if_false, zero_add, ShiftRow]
  linarith only [hremove]

theorem coverU_range (k i j : ℕ) : 0 ≤ CoverU k i j ∧ CoverU k i j ≤ 2 := by
  unfold CoverU
  split_ifs <;> exact two_bounds _

theorem coverV_range (k i j : ℕ) : 0 ≤ CoverV k i j ∧ CoverV k i j ≤ 2 := by
  unfold CoverV
  split_ifs <;> exact two_bounds _

theorem split_rowcol {k : ℕ} {A : Mat} {i j : ℕ} (hi : Row k i) (hj : Col k j) (hjmax : j < 6*k+1) :
    SplitStage (2*k) A i j = DupDiag (RowIndex k i) (ColIndex k j) - 2 := by
  have hi₀ : ¬ i < 2*k := by omega
  have hj₀ : ¬ j < 2*k := by omega
  have hstep : ¬ 2*k + 1 + 0 ≤ i - 2*k := by omega
  have hi₁ : 0 < i - 2*k := by omega
  have hj₁ : 0 < j - 2*k := by omega
  have hn : i-2*k-1 = RowIndex k i := by unfold RowIndex; omega
  have hm : j-2*k-1 = j-(2*k+1) := by omega
  have hir : RowIndex k i < 2*k := by unfold RowIndex; omega
  simp only [SplitStage, Pre, Block, hi₀, hj₀, if_false, SplitW, hstep, false_and]
  rw [shift_apply hi₁ hj₁, hn, hm]
  unfold CopyStage Block ColIndex
  by_cases h : j-(2*k+1) < 2*k
  · simp [hir, h, Nat.mod_eq_of_lt h]
  · have hn : (j-(2*k+1)) % (2*k) = j-(2*k+1)-2*k := by
      by_cases hb : j-(2*k+1)-2*k < 2*k
      · conv_lhs => rw [show j-(2*k+1) = (j-(2*k+1)-2*k)+2*k by omega]
        simpa using Nat.mod_eq_of_lt hb
      · omega
    simp [hir, h, DupU, hn]

theorem cover_cell_bounds {k r s : ℕ} (hr : r < 2*k) (hs : s < 2*k) :
    0 ≤ DupDiag r s - 2 + Two (r % k < s % k) + Two (r < k ∧ k ≤ s) ∧
      DupDiag r s - 2 + Two (r % k < s % k) + Two (r < k ∧ k ≤ s) ≤ 2 := by
  have rem_right (x : ℕ) (hx : k ≤ x) (hx' : x < 2*k) : x % k = x-k := by
    conv_lhs => rw [show x = (x-k)+k by omega]
    simpa using Nat.mod_eq_of_lt (by omega : x-k < k)
  by_cases hrk : r < k <;> by_cases hsk : s < k
  · simp only [DupDiag, Two, Nat.mod_eq_of_lt hrk, Nat.mod_eq_of_lt hsk,
      hrk, not_le.mpr hsk, and_false, if_false]
    split_ifs <;> norm_num <;> omega
  · simp only [DupDiag, Two, Nat.mod_eq_of_lt hrk, rem_right s (by omega) hs,
      hrk, show k ≤ s by omega, and_self, if_true]
    split_ifs <;> norm_num <;> omega
  · simp only [DupDiag, Two, rem_right r (by omega) hr, Nat.mod_eq_of_lt hsk,
      hrk, false_and, if_false]
    split_ifs <;> norm_num <;> omega
  · simp only [DupDiag, Two, rem_right r (by omega) hr, rem_right s (by omega) hs,
      hrk, false_and, if_false]
    split_ifs <;> norm_num <;> omega

theorem split_first_range {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < 6*k+1) (hj : j < 6*k+1) :
    |SplitStage (2*k) A i j| ≤ 2 := by
  have h := ((split_prepends hA).1 0 (by omega)).2 i j (by omega) (by omega) (by omega) (by omega)
  have hlt : 0 < 2*k := by omega
  have hp : SplitStage (2*k) A 0 0 = 2 := by
    simp [SplitStage, Pre, Block, Diag, hlt]
  simpa [red, hp] using h

theorem split_shift_row {k : ℕ} {A : Mat} {i j : ℕ} (h : ShiftRow k i j) :
    SplitStage (2*k) A i j = -2 := by
  obtain ⟨rfl, hj⟩ := h
  have hj₀ : ¬ j < 2*k := by omega
  have hj₁ : ¬ j - 2*k < 1 := by omega
  simp [SplitStage, Pre, Block, hj₀, hj₁, SplitW, ShiftStage, Offset]

theorem split_other_nonnegative {k : ℕ} {A : Mat} {i j : ℕ}
    (hc : ¬ (Row k i ∧ Col k j)) (hs : ¬ ShiftRow k i j) :
    0 ≤ SplitStage (2*k) A i j := by
  by_cases hi : i < 2*k <;> by_cases hj : j < 2*k
  · simp only [SplitStage, Pre, Block, hi, hj, if_true, Diag]
    split <;> norm_num
  · simp only [SplitStage, Pre, Block, hi, hj, if_true, if_false, SplitU]
    split
    · rfl
    · exact part_nonneg _
  · simp only [SplitStage, Pre, Block, hi, hj, if_true, if_false, SplitV]
    split <;> norm_num
  · simp only [SplitStage, Pre, Block, hi, hj, if_false, SplitW]
    by_cases he : j = 2*k
    · have hj₀ : j - 2*k = 0 := by omega
      rw [hj₀]
      simp only [ne_eq, not_true_eq_false, and_false, if_false]
      by_cases he₀ : i = 2*k
      · simp [he₀, ShiftStage, Offset, Pre, Block, Diag]
      · rw [shift_column (by omega : 0 < i-2*k)]
        norm_num
    · have hc₀ : Col k j := by omega
      have hi₀ : i ≠ 2*k := fun h => hs ⟨h, hc₀⟩
      have hi₁ : 4*k+1 ≤ i := by
        by_contra h
        exact hc ⟨⟨by omega, by omega⟩, hc₀⟩
      rw [if_pos ⟨by omega, by omega⟩]
      exact part_nonneg _

theorem coverW_initial {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < 6*k+1) (hj : j < 6*k+1) :
    0 ≤ CoverW k A 0 i j ∧ CoverW k A 0 i j ≤ 2 := by
  simp only [CoverW, Nat.zero_le, true_and]
  by_cases hrc : Row k i ∧ Col k j
  · obtain ⟨hr, hc⟩ := hrc
    have hr' : RowIndex k i < 2*k := by unfold RowIndex; omega
    have hc' : ColIndex k j < 2*k := Nat.mod_lt _ (by omega)
    have hshift : ¬ ShiftRow k i j := fun h => by have := hr.1; have := h.1; omega
    rw [split_rowcol hr hc hj]
    have hxn : Narrow k i j ↔ RowIndex k i % k < ColIndex k j % k := by
      change (Row k i ∧ Col k j ∧ _) ↔ _
      exact ⟨fun h => h.2.2, fun h => ⟨hr, hc, h⟩⟩
    have hxc : Cross k i j ↔ RowIndex k i < k ∧ k ≤ ColIndex k j := by
      change (Row k i ∧ Col k j ∧ _) ↔ _
      exact ⟨fun h => h.2.2, fun h => ⟨hr, hc, h⟩⟩
    simpa only [Two, hxn, hxc, if_neg hshift, add_zero] using cover_cell_bounds hr' hc'
  · have hn : ¬ Narrow k i j := fun h => hrc ⟨h.1, h.2.1⟩
    have hx : ¬ Cross k i j := fun h => hrc ⟨h.1, h.2.1⟩
    by_cases hs : ShiftRow k i j
    · rw [split_shift_row hs]
      simp only [Two, if_neg hn, if_neg hx, if_pos hs]
      norm_num
    · simp only [Two, hn, hx, hs, if_false, add_zero]
      exact ⟨split_other_nonnegative hrc hs, (abs_le.mp (split_first_range hk hA hi hj)).2⟩

theorem coverW_bound {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1)
    (t : ℕ) {i j : ℕ} (hi : i < 6*k+1) (hj : j < 6*k+1) :
    |CoverW k A t i j| ≤ 2 := by
  rw [abs_le]
  have hl := (abs_le.mp (split_first_range hk hA hi hj)).1
  have hupper := (coverW_initial hk hA hi hj).2
  have h₁ := (two_bounds (t ≤ ColIndex k j % k ∧ Narrow k i j)).1
  have h₂ := (two_bounds (t ≤ k ∧ Cross k i j)).1
  have h₃ := (two_bounds (t ≤ k+1 ∧ ShiftRow k i j)).1
  have h₄ := two_mono (p := t ≤ ColIndex k j % k ∧ Narrow k i j)
    (q := 0 ≤ ColIndex k j % k ∧ Narrow k i j) (fun h => ⟨Nat.zero_le _, h.2⟩)
  have h₅ := two_mono (p := t ≤ k ∧ Cross k i j) (q := 0 ≤ k ∧ Cross k i j)
    (fun h => ⟨Nat.zero_le _, h.2⟩)
  have h₆ := two_mono (p := t ≤ k+1 ∧ ShiftRow k i j) (q := 0 ≤ k+1 ∧ ShiftRow k i j)
    (fun h => ⟨Nat.zero_le _, h.2⟩)
  dsimp only [CoverW] at hupper ⊢
  constructor <;> linarith

theorem cover_final {k : ℕ} (hk : 0 < k) (A : Mat) : CoverW k A (k+2) = SplitStage (2*k) A := by
  ext i j
  have h := Nat.mod_lt (ColIndex k j) hk
  simp [CoverW, Two, show ¬ k+2 ≤ ColIndex k j % k by omega,
    show ¬ k+2 ≤ k by omega, show ¬ k+2 ≤ k+1 by omega]

theorem cover_prepends {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1) :
    Prepends (k+2) (2*k+(1+(2*k+2*k))) (CoverStage k A) (SplitStage (2*k) A) := by
  rw [← cover_final hk A]
  refine prepends_diag (by norm_num) (fun _ ht _ _ => cover_update hk A ht _ _) ?_ ?_ ?_
  · intro i j _ _
    obtain ⟨hl, hu⟩ := coverU_range k i j
    simpa [abs_of_nonneg hl] using hu
  · intro i j _ _
    obtain ⟨hl, hu⟩ := coverV_range k i j
    simpa [abs_of_nonneg hl] using hu
  · intro t ht i j hi hj
    simpa using coverW_bound hk hA t (by omega : i < 6*k+1) (by omega : j < 6*k+1)

theorem coverStage_range {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < 7*k+3) (hj : j < 7*k+3) :
    0 ≤ CoverStage k A i j ∧ CoverStage k A i j ≤ 2 := by
  by_cases hib : i < k+2 <;> by_cases hjb : j < k+2
  · simp only [CoverStage, Pre, Block, hib, hjb, if_true, Diag]
    split <;> norm_num
  · simpa [CoverStage, Pre, Block, hib, hjb] using coverU_range k i (j-(k+2))
  · simpa [CoverStage, Pre, Block, hib, hjb] using coverV_range k (i-(k+2)) j
  · simpa only [CoverStage, Pre, Block, hib, hjb, if_false] using
      coverW_initial hk hA (i := i-(k+2)) (j := j-(k+2)) (by omega) (by omega)

/-- A unit pivot shifts the bounded nonnegative block into the interval [-1,1]. -/
noncomputable def Amplify (k : ℕ) (A : Mat) : Mat := Offset 1 1 (-1) (CoverStage k A)

theorem amplify_prepends {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1) :
    Prepends 1 (k+2+(2*k+(1+(2*k+2*k)))) (Amplify k A) (CoverStage k A) := by
  refine offset_prepends _ (by norm_num) (by norm_num) (by norm_num) ?_
  intro i j hi hj
  obtain ⟨hl, hu⟩ := coverStage_range hk hA (i := i) (j := j) (by omega) (by omega)
  rw [abs_le]
  constructor <;> linarith

theorem amplify_norm {k : ℕ} {A : Mat} (hk : 0 < k)
    (hA : ∀ i j, i < 2*k → j < 2*k → |A i j| ≤ 1)
    {i j : ℕ} (hi : i < 7*k+4) (hj : j < 7*k+4) :
    |Amplify k A i j| ≤ 1 := by
  by_cases hib : i < 1 <;> by_cases hjb : j < 1
  · have he : i = j := by omega
    norm_num [Amplify, Offset, Pre, Block, Diag, hib, hjb, he]
  · norm_num [Amplify, Offset, Pre, Block, hib, hjb]
  · norm_num [Amplify, Offset, Pre, Block, hib, hjb]
  · simp only [Amplify, Offset, Pre, Block, hib, hjb, if_false]
    obtain ⟨hl, hu⟩ := coverStage_range hk hA (i := i-1) (j := j-1) (by omega) (by omega)
    rw [abs_le]
    constructor <;> linarith


def Shows (n : ℕ) (A : Mat) (x : ℝ) : Prop :=
  IsCP n A ∧ ∃ t < n, x ≤ |red A t t t|

theorem shows_congr {n : ℕ} {A B : Mat} {x : ℝ} (he : CutEq n A B) (h : Shows n A x) :
    Shows n B x := by
  obtain ⟨hp, t, ht, hv⟩ := h
  exact ⟨isCP_congr he hp, t, ht, by rwa [← red_congr he ht ht ht]⟩

theorem shows_scaled {n : ℕ} {A : Mat} {x c : ℝ} (hc : 0 < c) (h : Shows n A x) :
    Shows n (fun i j => c * A i j) (c*x) := by
  obtain ⟨hp, t, ht, hv⟩ := h
  refine ⟨isCP_scaled hp hc, t, ht, ?_⟩
  rw [red_scaled A hc.ne', abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left hv hc.le

theorem prepends_shows {b c : ℕ} {B A : Mat} {x : ℝ} (h : Prepends b c B A) (ha : Shows c A x) :
    Shows (b+c) B x := by
  obtain ⟨hp, t, ht, hv⟩ := ha
  exact ⟨prepends_isCP h hp, b+t, by omega, by rwa [prepends_pivot h t]⟩

def Witness (n : ℕ) (A : Mat) (x : ℝ) : Prop :=
  (∀ i j, i < n → j < n → |A i j| ≤ 1) ∧ Shows n A x

theorem amplify_witness {k : ℕ} {A : Mat} {x : ℝ} (hk : 0 < k) (h : Witness (2*k) A x) :
    Witness (7*k+4) (Amplify k A) (4*x) := by
  obtain ⟨hn, hs⟩ := h
  have hcopy : CutEq (2*k) (fun i j => 4 * A i j) (DupW A (2*k)) := by
    intro i j hi hj
    simp [DupW, hj]
  have h₁ := shows_congr hcopy (shows_scaled (c := 4) (by norm_num) hs)
  have h₂ := prepends_shows (copy_prepends hn) h₁
  have h₃ := prepends_shows (shift_prepends hn) h₂
  have h₄ := prepends_shows (split_prepends hn) (shows_congr (split_tail (2*k) A).symm h₃)
  have h₅ := prepends_shows (cover_prepends hk hn) h₄
  have h₆ := prepends_shows (amplify_prepends hk hn) h₅
  exact ⟨fun i j hi hj => amplify_norm hk hn hi hj, by convert h₆ using 1; omega⟩

def Pad (m : ℕ) (d : ℝ) (A : Mat) : Mat := fun i j => if i < m ∧ j < m then A i j else Diag d i j

theorem pad_red (m : ℕ) (d : ℝ) (A : Mat) {t i j : ℕ} (hi : t ≤ i) (hj : t ≤ j) :
    red (Pad m d A) t i j = Pad m d (red A t) i j := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih =>
    have hit : t < i := by omega
    have hjt : t < j := by omega
    rw [red_succ_active _ hit hjt, ih (by omega) (by omega), ih (by omega) (le_refl _),
      ih (le_refl _) (by omega), ih (le_refl _) (le_refl _)]
    by_cases hib : i < m <;> by_cases hjb : j < m
    · have htb : t < m := by omega
      simp [Pad, hib, hjb, htb, red_succ_active _ hit hjt]
    · simp [Pad, hib, hjb, Diag, hjt.ne]
    · simp [Pad, hib, hjb, Diag, hit.ne']
    · simp [Pad, hib, hjb, Diag, hit.ne']

theorem pivot_floor (f : ℕ → ℝ) (n : ℕ) (hf : ∀ s < n, 0 < f s) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ s < n, d ≤ f s := by
  induction n with
  | zero => exact ⟨1, by norm_num, le_rfl, fun _ hs => (Nat.not_lt_zero _ hs).elim⟩
  | succ n ih =>
    obtain ⟨d, hd, hd₁, hd₂⟩ := ih (fun s hs => hf s (by omega))
    refine ⟨min d (f n), lt_min hd (hf n (by omega)), le_trans (min_le_left _ _) hd₁, ?_⟩
    intro s hs
    by_cases h : s < n
    · exact le_trans (min_le_left _ _) (hd₂ s h)
    · have hs' : s = n := by omega
      subst s
      exact min_le_right _ _

theorem pad_witness {m n : ℕ} {A : Mat} {x : ℝ} (hmn : m ≤ n) (h : Witness m A x) :
    ∃ B : Mat, Witness n B x := by
  obtain ⟨hn, hp, t, ht, hv⟩ := h
  obtain ⟨d, hd, hd₁, hd₂⟩ := pivot_floor (fun s => |red A s s s|) m
    (fun s hs => abs_pos.mpr (hp s hs).1)
  have diag_bound (i j : ℕ) : |Diag d i j| ≤ d := by
    by_cases h : i = j <;> simp [Diag, h, abs_of_pos hd, hd.le]
  refine ⟨Pad m d A, ?_, ?_, t, by omega, ?_⟩
  · intro i j hi hj
    unfold Pad
    split
    · rename_i h
      exact hn i j h.1 h.2
    · exact le_trans (diag_bound i j) hd₁
  · intro s hs
    by_cases hsm : s < m
    · obtain ⟨hpn, hpb⟩ := hp s hsm
      rw [pad_red m d A (le_refl _) (le_refl _)]
      simp only [Pad, hsm, and_self, if_true]
      refine ⟨hpn, ?_⟩
      intro i j hsi hi hsj hj
      rw [pad_red m d A hsi hsj]
      by_cases h : i < m ∧ j < m
      · simpa only [Pad, if_pos h] using hpb i j hsi h.1 hsj h.2
      · exact le_trans (by simpa only [Pad, h, if_false] using diag_bound i j) (hd₂ s hsm)
    · rw [pad_red m d A (le_refl _) (le_refl _)]
      simp only [Pad, hsm, and_self, if_false, Diag, if_true, abs_of_pos hd]
      refine ⟨hd.ne', ?_⟩
      intro i j hsi hi hsj hj
      rw [pad_red m d A hsi hsj]
      have hb : ¬ (i < m ∧ j < m) := by omega
      simpa only [Pad, hb, if_false] using diag_bound i j
  · rw [pad_red m d A (le_refl _) (le_refl _)]
    simpa [Pad, ht] using hv

theorem diag_red (t : ℕ) : red (Diag 1) t = Diag 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i j
    simp only [red, ih, step]
    split
    · rename_i h
      simp [Diag, h.1.ne']
    · rfl

theorem identity_witness (n : ℕ) (hn : 0 < n) : Witness n (Diag 1) 1 := by
  have hb i j : |Diag 1 i j| ≤ 1 := by
    by_cases h : i = j <;> norm_num [Diag, h]
  refine ⟨fun i j _ _ => hb i j, ?_, 0, hn, by norm_num [diag_red, Diag]⟩
  intro t _
  rw [diag_red]
  have hp : Diag 1 t t = 1 := by simp [Diag]
  rw [hp, abs_one]
  exact ⟨one_ne_zero, fun i j _ _ _ _ => hb i j⟩

/-- The even dimensions are padded to allow the next amplification. -/
def HalfDim : ℕ → ℕ
  | 0 => 12
  | s+1 => 7 * HalfDim s / 2 + 3

theorem halfDim_min (s : ℕ) : 12 ≤ HalfDim s := by
  induction s with
  | zero => decide
  | succ s ih => simp only [HalfDim]; omega

theorem halfDim_mono : StrictMono HalfDim := by
  apply strictMono_nat_of_lt_succ
  intro s
  have h := halfDim_min s
  simp only [HalfDim]
  omega

theorem halfDim_ge (s : ℕ) : s < HalfDim s := by
  induction s with
  | zero => decide
  | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (halfDim_mono (Nat.lt_succ_self s)))

theorem dim_bound (s : ℕ) : ((2 * HalfDim s : ℕ) : ℝ) ≤ 24 * (15/4 : ℝ)^s := by
  induction s with
  | zero => norm_num [HalfDim]
  | succ s ih =>
    have hl := halfDim_min s
    have hb : 4*(2*HalfDim (s+1)) ≤ 15*(2*HalfDim s) := by
      simp only [HalfDim]
      omega
    have hc : 4*((2*HalfDim (s+1) : ℕ) : ℝ) ≤ 15*((2*HalfDim s : ℕ) : ℝ) := by exact_mod_cast hb
    rw [pow_succ]
    linarith

theorem witnesses (s : ℕ) : ∃ A : Mat, Witness (2*HalfDim s) A ((4 : ℝ)^s) := by
  induction s with
  | zero => exact ⟨Diag 1, by simpa using identity_witness (2*HalfDim 0) (by decide)⟩
  | succ s ih =>
    obtain ⟨A, hA⟩ := ih
    have hk : 0 < HalfDim s := by have := halfDim_min s; omega
    have hm : 7 * HalfDim s + 4 ≤ 2 * HalfDim (s+1) := by
      simp only [HalfDim]
      omega
    obtain ⟨B, hB⟩ := pad_witness hm (amplify_witness hk hA)
    exact ⟨B, by simpa only [pow_succ, mul_comm ((4 : ℝ)^s) 4] using hB⟩

def Initial (n : ℕ) (A : Mat) : Set ℝ := {x | ∃ i j : ℕ, i < n ∧ j < n ∧ x = |A i j|}
def Active (n : ℕ) (A : Mat) : Set ℝ :=
  {x | ∃ t i j : ℕ, t ≤ i ∧ t ≤ j ∧ i < n ∧ j < n ∧ x = |red A t i j|}

theorem initial_sup {n : ℕ} {A : Mat} (hn : 0 < n) (hA : IsCP n A) :
    sSup (Initial n A) = |A 0 0| := by
  have hin : |A 0 0| ∈ Initial n A := ⟨0, 0, hn, hn, rfl⟩
  have hub : |A 0 0| ∈ upperBounds (Initial n A) := by
    rintro _ ⟨i, j, hi, hj, rfl⟩
    exact (hA 0 hn).2 i j (Nat.zero_le _) hi (Nat.zero_le _) hj
  exact le_antisymm (csSup_le ⟨_, hin⟩ hub) (le_csSup ⟨_, hub⟩ hin)

theorem active_entry_bound {n : ℕ} {A : Mat} (hA : IsCP n A) {t i j : ℕ}
    (hti : t ≤ i) (hi : i < n) (htj : t ≤ j) (hj : j < n) :
    |red A t i j| ≤ (2 : ℝ)^t * |A 0 0| := by
  induction t generalizing i j with
  | zero =>
    simpa only [pow_zero, one_mul, red] using
      (hA 0 (by omega)).2 i j (Nat.zero_le _) hi (Nat.zero_le _) hj
  | succ t ih =>
    have ht : t < n := by omega
    obtain ⟨hpn, hb⟩ := hA t ht
    have hpp : 0 < |red A t t t| := abs_pos.mpr hpn
    have hmul :
        |red A t i t * red A t t j / red A t t t| ≤ |red A t t t| := by
      rw [abs_div, abs_mul, div_le_iff₀ hpp]
      exact mul_le_mul (hb i t (by omega) hi (by omega) ht) (hb t j (by omega) ht (by omega) hj)
        (abs_nonneg _) hpp.le
    have hij := ih (i := i) (j := j) (by omega) hi (by omega) hj
    have hp := ih (i := t) (j := t) (by omega) ht (by omega) ht
    rw [red_succ_active _ (by omega) (by omega), pow_succ]
    have htriangle := abs_sub_le (red A t i j) 0 (red A t i t * red A t t j / red A t t t)
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    linarith

theorem active_bdd {n : ℕ} {A : Mat} (hA : IsCP n A) :
    (2 : ℝ)^n * |A 0 0| ∈ upperBounds (Active n A) := by
  rintro _ ⟨t, i, j, hti, htj, hi, hj, rfl⟩
  refine le_trans (active_entry_bound hA hti hi htj hj) ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (abs_nonneg _)

theorem growth_bdd {n : ℕ} (hn : 0 < n) :
    BddAbove {g : ℝ | ∃ A : Mat, IsCP n A ∧ g = growth n A} := by
  refine ⟨(2 : ℝ)^n, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  change sSup (Active n A) / sSup (Initial n A) ≤ _
  have hp : 0 < |A 0 0| := abs_pos.mpr (hA 0 hn).1
  rw [initial_sup hn hA, div_le_iff₀ hp]
  exact csSup_le ⟨|A 0 0|, 0, 0, 0, le_rfl, le_rfl, hn, hn, rfl⟩ (active_bdd hA)

theorem witness_bound {n : ℕ} {A : Mat} {x : ℝ} (hx : 0 ≤ x) (h : Witness n A x) :
    x ≤ maxGrowth n := by
  obtain ⟨hb, hA, t, ht, ht'⟩ := h
  have hn : 0 < n := by omega
  have hg : x ≤ growth n A := by
    change x ≤ sSup (Active n A) / sSup (Initial n A)
    have hp : 0 < |A 0 0| := abs_pos.mpr (hA 0 hn).1
    rw [initial_sup hn hA, le_div_iff₀ hp]
    calc
      x * |A 0 0| ≤ x := mul_le_of_le_one_right hx (hb 0 0 hn hn)
      _ ≤ |red A t t t| := ht'
      _ ≤ sSup (Active n A) := le_csSup ⟨_, active_bdd hA⟩ ⟨t, t, t, le_rfl, le_rfl, ht, ht, rfl⟩
  exact le_trans hg (le_csSup (growth_bdd hn) ⟨A, hA, rfl⟩)

theorem eventually_growth : Tendsto (fun n : ℕ => maxGrowth n / (n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hpow : Tendsto (fun s : ℕ => (16/15 : ℝ)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (tendsto_atTop.1 hpow (90 * max M 0))
  apply eventually_atTop.2
  refine ⟨2*HalfDim S, ?_⟩
  intro n hn
  have hn₀ : 0 < n := by have := halfDim_min S; omega
  have hex : ∃ s : ℕ, n < 2*HalfDim (s+1) :=
    ⟨n, by have := halfDim_ge (n+1); omega⟩
  let s := Nat.find hex
  have hnext : n < 2*HalfDim (s+1) := Nat.find_spec hex
  have hprev : 2*HalfDim s ≤ n := by
    cases hs : s with
    | zero =>
      have h := halfDim_min S
      simpa [hs, HalfDim] using show 2*12 ≤ n by omega
    | succ r =>
      have hmin := Nat.find_min hex (show r < Nat.find hex by change r < s; omega)
      exact not_lt.mp (by simpa only [hs] using hmin)
  have hSs : S ≤ s := by
    by_contra! h
    have ht : HalfDim (s+1) ≤ HalfDim S := halfDim_mono.monotone (by omega)
    omega
  have hM := hS s hSs
  obtain ⟨A, hA⟩ := witnesses s
  obtain ⟨B, hB⟩ := pad_witness hprev hA
  have hG := witness_bound (by positivity : (0 : ℝ) ≤ 4^s) hB
  have hnb : (n : ℝ) ≤ 90 * (15/4 : ℝ)^s := by
    have hl : (n : ℝ) ≤ ((2 * HalfDim (s+1) : ℕ) : ℝ) := by exact_mod_cast hnext.le
    have hb := dim_bound (s+1)
    rw [pow_succ] at hb
    linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn₀
  apply (le_div_iff₀ hnp).2
  calc
    M * (n : ℝ) ≤ max M 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hnp.le
    _ ≤ max M 0 * (90 * (15/4 : ℝ)^s) := mul_le_mul_of_nonneg_left hnb (le_max_right _ _)
    _ = (90 * max M 0) * (15/4 : ℝ)^s := by ring
    _ ≤ (16/15 : ℝ)^s * (15/4 : ℝ)^s := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (4 : ℝ)^s := by rw [← mul_pow]; norm_num
    _ ≤ maxGrowth n := hG

end OMA.X_arxiv_2303_04892

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_04892.main :=
  OMA.X_arxiv_2303_04892.eventually_growth
