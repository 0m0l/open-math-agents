import OMAReductions.R_mo_444983_R1_H3_R1_H2_R1

/-!
Credit: @WahajAB.

Recover the later odd content moment from the deletion profile.

We express deletions as sums of falling-factorial minors. On paired
alternants, the first two shifted weight losses determine the response
at the next unmatched odd content. Translation of the occupied slots
leaves one adjacent-index resonance, with the coefficient below.
-/

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

/-- The empty shape padded to l+1 rows. -/
def ground (l : ℕ) (i : Fin (l+1)) : ℕ := l - i.val

def wt (b : Fin (l+1) → ℕ) : ℕ := ∑ i, b i

lemma wt_set (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (v : ℕ) :
    wt (Function.update b i v) + b i = wt b + v := by
  unfold wt
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ b (mem_univ i),
    Function.update_self]
  have e : ∑ j ∈ univ.erase i, Function.update b i v j =
      ∑ j ∈ univ.erase i, b j :=
    sum_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _
  rw [e]
  omega

lemma ground_anti (l : ℕ) : StrictAnti (ground l) := by
  intro i j h
  unfold ground
  omega

lemma anti_gap {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    {i j} (ij : i ≤ j) : b j + j.val ≤ b i + i.val := by
  have mon : Antitone (fun r => b r + r.val) := by
    rw [Fin.antitone_iff_succ_le]
    intro r
    have h := hb (show r.castSucc < r.succ from Fin.castSucc_lt_succ)
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  exact mon ij

lemma ground_le {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    (i : Fin (l+1)) : ground l i ≤ b i := by
  have h := anti_gap hb (Fin.le_last i)
  simp only [Fin.val_last] at h
  unfold ground
  omega

lemma ground_of_le {b : Fin (l+1) → ℕ} (hb : StrictAnti b)
    (hw : wt b ≤ wt (ground l)) : b = ground l := by
  funext i
  by_contra bad
  have h : wt (ground l) < wt b :=
    sum_lt_sum (fun i _ => ground_le hb i)
      ⟨i, mem_univ i, lt_of_le_of_ne (ground_le hb i) (Ne.symm bad)⟩
  exact h.not_ge hw

/-- An injection on l+1 nonnegative integers cannot beat 0,...,l. -/
lemma low_injective {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (hw : wt b ≤ wt (ground l)) :
    wt b = wt (ground l) ∧ ∀ i, b i ≤ l := by
  let S := univ.image b
  have sc : S.card = l+1 := by
    unfold S
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_fin]
  let t : Fin (l+1) → ℕ := fun i => S.orderEmbOfFin sc (Fin.rev i)
  have st : StrictAnti t := fun _ _ h =>
    (S.orderEmbOfFin sc).strictMono (Fin.rev_lt_rev.mpr h)
  have ti : univ.image t = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact orderEmbOfFin_mem _ _ _
    · rw [sc, card_image_of_injective _ st.injective, card_univ, Fintype.card_fin]
  have tw : wt t = wt b := by
    have h := congrArg (fun T : Finset ℕ => ∑ x ∈ T, x) ti
    change (∑ x ∈ univ.image t, x) = ∑ x ∈ univ.image b, x at h
    rw [sum_image st.injective.injOn, sum_image hb.injOn] at h
    exact h
  have tg := ground_of_le st (tw.trans_le hw)
  refine ⟨tw.symm.trans (congrArg wt tg), fun i => ?_⟩
  have h : b i ∈ S := mem_image_of_mem b (mem_univ i)
  rw [← ti, tg] at h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  rw [← e]
  exact Nat.sub_le ..

/-- The strict occupied levels of weight m above the ground. -/
noncomputable def states (l m : ℕ) : Finset (Fin (l+1) → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (l+1) => range (wt (ground l)+m+1))).filter
    (fun b => StrictAnti b ∧ wt b = wt (ground l) + m)

lemma mem_states (b : Fin (l+1) → ℕ) :
    b ∈ states l m ↔ StrictAnti b ∧ wt b = wt (ground l) + m := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),h⟩
  have e : b i ≤ wt b := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma wt_permutation {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (lo : ∀ i, b i ≤ l) : wt b = wt (ground l) := by
  have full (a : Fin (l+1) → ℕ) (inj : Function.Injective a)
      (ha : ∀ i, a i ≤ l) : univ.image a = range (l+1) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (ha j))
    · rw [card_range, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hg := (ground_anti l).injective
  have e := (full _ hb lo).trans (full _ hg (fun _ => Nat.sub_le ..)).symm
  have h := congrArg (fun T : Finset ℕ => ∑ x ∈ T, x) e
  rw [sum_image hb.injOn, sum_image hg.injOn] at h
  exact h

lemma hit_high {b : Fin (l+1) → ℕ} (hb : Function.Injective b)
    (sum : wt (ground l) < wt b) : ∃ i, l < b i := by
  by_contra! le
  exact sum.ne (wt_permutation hb le).symm

lemma states_top {b : Fin (l+1) → ℕ} (hb : b ∈ states l m)
    (hm : 0 < m) : l < b 0 := by
  obtain ⟨st,hw⟩ := (mem_states b).mp hb
  obtain ⟨i,hi⟩ := hit_high st.injective (by omega)
  exact hi.trans_le (st.antitone (Fin.zero_le i))

/-- An arbitrary rational matrix whose rows are indexed by occupied labels. -/
def alt (K : ℕ → Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) : ℚ :=
  (Matrix.of fun i j => K (b i) j).det

lemma alt_zero {b : Fin (l+1) → ℕ} (bad : ¬ Function.Injective b)
    (K : ℕ → Fin (l+1) → ℚ) : alt K b = 0 := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,e,h⟩ := bad
  apply Matrix.det_zero_of_row_eq h
  funext r
  simp [e]

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

/-- 1/(x-k)!, with value zero on negative differences. -/
def hit (x k : ℕ) : ℚ := if k ≤ x then (Nat.factorial (x-k) : ℚ)⁻¹ else 0

lemma hit_shift (x k : ℕ) :
    ((x : ℚ) - k) * hit x k = if x = 0 then 0 else hit (x-1) k := by
  rcases lt_trichotomy x k with h|rfl|h
  · simp [hit, not_le_of_gt h, show ¬ k ≤ x - 1 by omega]
  · by_cases hx : x = 0
    · simp [hx]
    · simp [hit, hx, show ¬ x ≤ x - 1 by omega]
  · have hx : x ≠ 0 := by omega
    rw [if_neg hx, hit, if_pos h.le, hit, if_pos (by omega : k ≤ x-1),
      show x-k = (x-1-k)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [← Nat.cast_sub h.le, show x-k = (x-1-k)+1 by omega]
    have hn : (((x-1-k+1 : ℕ) : ℚ)) ≠ 0 := by exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [_root_.mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

lemma hit_raise (x k : ℕ) : hit x (k+1) = ((x : ℚ) - k) * hit x k := by
  rw [hit_shift]
  by_cases h : x = 0
  · simp [h,hit]
  · rw [if_neg h]
    unfold hit
    simp only [show x - (k+1) = x-1-k by omega, show k+1 ≤ x ↔ k ≤ x-1 by omega]

def minor (x b : Fin (l+1) → ℕ) : ℚ := alt (fun k i => hit (x i) k) b

def dec (x : Fin (l+1) → ℕ) (i : Fin (l+1)) := Function.update x i (x i - 1)

lemma prod_step (x b : Fin (l+1) → ℕ) (σ : Equiv.Perm (Fin (l+1))) :
    ((wt x : ℚ) - wt b) * ∏ i, hit (x i) (b (σ i)) =
    ∑ i, if x i = 0 then 0 else ∏ j, hit (dec x i j) (b (σ j)) := by
  have w : (wt x : ℚ) - wt b = ∑ i, ((x i : ℚ) - b (σ i)) := by
    rw [sum_sub_distrib]
    unfold wt
    rw [Nat.cast_sum, Nat.cast_sum]
    exact congrArg ((∑ i, (x i : ℚ)) - ·) (Equiv.sum_comp σ (fun i => (b i : ℚ))).symm
  rw [w, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => hit (x j) (b (σ j))) (mem_univ i),
    ← mul_assoc, hit_shift]
  split
  · exact zero_mul _
  · rw [← mul_prod_erase univ (fun j => hit (dec x i j) (b (σ j))) (mem_univ i)]
    unfold dec
    rw [Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Discrete Euler identity, before restricting to legal removals. -/
theorem minor_step (x b : Fin (l+1) → ℕ) :
    ((wt x : ℚ) - wt b) * minor x b =
    ∑ i, if x i = 0 then 0 else minor (dec x i) b := by
  unfold minor alt
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [mul_sum]
  trans ∑ σ : Equiv.Perm (Fin (l+1)), ∑ i,
    ((Equiv.Perm.sign σ : ℤ) : ℚ) *
    (if x i = 0 then 0 else ∏ j, hit (dec x i j) (b (σ j)))
  · refine sum_congr rfl fun σ _ => ?_
    rw [← mul_sum, ← prod_step]
    ring
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i = 0 <;> simp [hi]

lemma terminal_match {x b : Fin (l+1) → ℕ} (sx : StrictAnti x)
    (sb : StrictAnti b) (hw : wt x ≤ wt b) (σ : Equiv.Perm (Fin (l+1)))
    (h : (∏ i, hit (x i) (b (σ i))) ≠ 0) : x = b ∧ σ = 1 := by
  have le (i) : b (σ i) ≤ x i := by
    by_contra e
    exact h (prod_eq_zero (mem_univ i) (by simp [hit,e]))
  have eq (i) : b (σ i) = x i := by
    by_contra ne
    have hs : ∑ j, b (σ j) < ∑ j, x j :=
      sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,lt_of_le_of_ne (le i) ne⟩
    rw [Equiv.sum_comp] at hs
    exact hs.not_ge hw
  have xb : x = b := by
    apply (sx.range_inj sb).mp
    rw [show x = b ∘ σ by funext i; exact (eq i).symm, Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  refine ⟨xb, ?_⟩
  apply Equiv.ext
  intro i
  exact sb.injective ((eq i).trans (congrFun xb i))

theorem terminal_value {x b : Fin (l+1) → ℕ} (sx : StrictAnti x)
    (sb : StrictAnti b) (hw : wt x ≤ wt b) :
    minor x b = if x = b then 1 else 0 := by
  unfold minor alt
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  by_cases e : x = b
  · subst b
    rw [if_pos rfl, sum_eq_single (1 : Equiv.Perm (Fin (l+1)))]
    · simp [hit]
    · intro σ _ ne
      exact mul_eq_zero_of_right _ (by
        by_contra hn
        exact ne (terminal_match sx sb hw σ hn).2)
    · simp
  · rw [if_neg e]
    refine sum_eq_zero fun σ _ => ?_
    exact mul_eq_zero_of_right _ (by
      by_contra hn
      exact e (terminal_match sx sb hw σ hn).1)

end YoungAlternant

/- Chain recurrences and removable rows, from our rank-two argument. -/
namespace YoungAlternant
open Finset YoungDiagram

def betaCorners (μ : YoungDiagram) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun i => μ.rowLen (i+1) < μ.rowLen i)

theorem betaCorners_mem {μ : YoungDiagram} {l i : ℕ} :
    i ∈ betaCorners μ l ↔ i < l ∧ μ.rowLen (i+1) < μ.rowLen i := by
  simp [betaCorners]

def betaCells (rowLen : ℕ → ℕ) (l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range l).sigma (fun i => range (rowLen i))

def betaContent (c : Σ _ : ℕ, ℕ) : ℚ := (c.2 : ℚ) - c.1

def betaCellPair : (Σ _ : ℕ, ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c => (c.1,c.2), by rintro ⟨i,j⟩ ⟨a,b⟩ h; simpa using h⟩

def boxContent (c : ℕ × ℕ) : ℚ := (c.2 : ℚ) - c.1

def boxPow (μ : YoungDiagram) (k : ℕ) : ℚ := ∑ c ∈ μ.cells, (boxContent c)^k

theorem betaCells_map (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0) :
    (betaCells μ.rowLen l).map betaCellPair = μ.cells := by
  ext ⟨i,j⟩
  simp only [mem_map,YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    change (a,b)=(i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (mem_sigma.mp hm).2 |> mem_range.mp
  · intro hj
    have hi : i < l := by
      by_contra! h
      have hs := μ.rowLen_anti l i h
      omega
    exact ⟨⟨i,j⟩, mem_sigma.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩

theorem betaCells_sum (μ : YoungDiagram) (l : ℕ) (hl : μ.rowLen l = 0)
    (f : ℚ → ℚ) :
    (∑ c ∈ betaCells μ.rowLen l, f (betaContent c)) = ∑ c ∈ μ.cells, f (boxContent c) := by
  rw [← betaCells_map μ l hl, sum_map]
  rfl

theorem betaCornerCell_mem {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (i, μ.rowLen i - 1) ∈ μ := by
  rw [mem_iff_lt_rowLen]
  omega

theorem betaCornerCell_maximal {μ : YoungDiagram} {i : ℕ}
    (hc : μ.rowLen (i+1) < μ.rowLen i) {c : ℕ × ℕ}
    (h : (i, μ.rowLen i - 1) ≤ c) (hm : c ∈ μ) : c = (i, μ.rowLen i - 1) := by
  obtain ⟨k,j⟩ := c
  have hi : i ≤ k := h.1
  have hj : μ.rowLen i - 1 ≤ j := h.2
  have hjk := mem_iff_lt_rowLen.mp hm
  have hk : k = i := by
    by_contra hh
    have hle := μ.rowLen_anti (i+1) k (by omega)
    omega
  subst k
  exact Prod.ext rfl (by change j = μ.rowLen i - 1; omega)

/-- The predecessor obtained by decrementing the last cell of a legal row. -/
def betaPred (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    YoungDiagram where
  cells := μ.cells.erase (i, μ.rowLen i - 1)
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe, Finset.mem_erase] at hb ⊢
    refine ⟨?_, μ.isLowerSet hab hb.2⟩
    intro he
    rw [he] at hab
    exact hb.1 (betaCornerCell_maximal hc hab hb.2)

theorem betaPred_rowLen (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen = Function.update μ.rowLen i (μ.rowLen i - 1) := by
  funext k
  have H (j : ℕ) : j < (betaPred μ i hc).rowLen k ↔
      j < Function.update μ.rowLen i (μ.rowLen i - 1) k := by
    rw [← mem_iff_lt_rowLen]
    change (k,j) ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ _
    rw [mem_erase, YoungDiagram.mem_cells, mem_iff_lt_rowLen]
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, ne_eq, Prod.mk.injEq, true_and]
      omega
    · simp [h]
  apply Nat.le_antisymm
  · by_contra! h
    exact (lt_irrefl _) ((H _).mp h)
  · by_contra! h
    exact (lt_irrefl _) ((H _).mpr h)

theorem betaPred_size (μ : YoungDiagram) (i : ℕ) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).cells.card + 1 = μ.cells.card := by
  have hm : (i, μ.rowLen i - 1) ∈ μ.cells := betaCornerCell_mem hc
  change (μ.cells.erase _).card + 1 = _
  exact Finset.card_erase_add_one hm

theorem betaPred_padding (μ : YoungDiagram) {l i : ℕ} (hl : μ.rowLen l = 0)
    (hi : i < l) (hc : μ.rowLen (i+1) < μ.rowLen i) :
    (betaPred μ i hc).rowLen l = 0 := by
  rw [betaPred_rowLen, Function.update_of_ne hi.ne', hl]

theorem betaPred_of_erase {μ ν : YoungDiagram} {i j : ℕ}
    (hm : (i,j) ∈ μ) (he : ν.cells = μ.cells.erase (i,j)) :
    μ.rowLen (i+1) < μ.rowLen i ∧ j = μ.rowLen i - 1 := by
  have hmj := mem_iff_lt_rowLen.mp hm
  have ha : (i,j) ∉ ν := by
    change (i,j) ∉ ν.cells
    rw [he]
    exact Finset.notMem_erase _ _
  have hx (k m : ℕ) (hik : i ≤ k) (hjm : j ≤ m) (hne : (k,m) ≠ (i,j)) :
      ¬ m < μ.rowLen k := by
    intro h
    have hb : (k,m) ∈ ν.cells := by
      rw [he, mem_erase]
      exact ⟨hne, mem_iff_lt_rowLen.mpr h⟩
    exact ha (ν.up_left_mem hik hjm hb)
  have h1 := hx (i+1) j (Nat.le_succ _) le_rfl
    (fun e => (Nat.succ_ne_self i) (congrArg Prod.fst e))
  have h2 := hx i (j+1) le_rfl (Nat.le_succ _)
    (fun e => (Nat.succ_ne_self j) (congrArg Prod.snd e))
  omega

/-- This subtype agrees definitionally with the earlier ErasesOne relation. -/
abbrev BetaPredecessors (μ : YoungDiagram) :=
  {ν : YoungDiagram // ∃ i j : ℕ, (i,j) ∈ μ ∧ ν.cells = μ.cells.erase (i,j)}

def betaCornerToPred (μ : YoungDiagram) (l : ℕ) (i : ↥(betaCorners μ l)) :
    BetaPredecessors μ :=
  ⟨betaPred μ i.1 (betaCorners_mem.mp i.2).2, i.1, μ.rowLen i.1 - 1,
    betaCornerCell_mem (betaCorners_mem.mp i.2).2, rfl⟩

theorem betaCornerToPred_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    Function.Bijective (betaCornerToPred μ l) := by
  constructor
  · intro a b he
    apply Subtype.ext
    by_contra hne
    have ha := (betaCorners_mem.mp a.2).2
    have hb := (betaCorners_mem.mp b.2).2
    have hr := congrArg (fun v : BetaPredecessors μ => v.1.rowLen a.1) he
    change (betaPred μ a.1 ha).rowLen a.1 = (betaPred μ b.1 hb).rowLen a.1 at hr
    rw [betaPred_rowLen, betaPred_rowLen, Function.update_self,
        Function.update_of_ne hne] at hr
    omega
  · rintro ⟨ν,i,j,hm,he⟩
    obtain ⟨hc,hj⟩ := betaPred_of_erase hm he
    have hi : i < l := by
      by_contra! hn
      have hle := μ.rowLen_anti l i hn
      omega
    refine ⟨⟨i,betaCorners_mem.mpr ⟨hi,hc⟩⟩, ?_⟩
    apply Subtype.ext
    change betaPred μ i hc = ν
    ext c
    change c ∈ μ.cells.erase (i, μ.rowLen i - 1) ↔ c ∈ ν.cells
    rw [he, hj]

noncomputable def betaPredEquiv (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) :
    ↥(betaCorners μ l) ≃ BetaPredecessors μ :=
  Equiv.ofBijective _ (betaCornerToPred_bijective μ hl)

def publishedDeletions (sh : YoungDiagram) (k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {p | p 0=sh ∧ ∀ i : Fin k,
    p i.succ≤p i.castSucc ∧ (p i.castSucc).cells.card=(p i.succ).cells.card+1}

theorem betaErases_iff_card_step (mu nu : YoungDiagram) :
    (∃ i j : ℕ, (i,j) ∈ mu ∧ nu.cells = mu.cells.erase (i,j)) ↔ nu ≤ mu ∧ mu.cells.card = nu.cells.card+1 := by
  classical
  constructor
  · rintro ⟨i,j,hm,he⟩
    have hm' : (i,j) ∈ mu.cells := hm
    constructor
    · apply cells_subset_iff.mp
      rw [he]
      exact Finset.erase_subset _ _
    · rw [he,Finset.card_erase_of_mem hm']
      have hh := Finset.card_pos.mpr ⟨_,hm'⟩
      omega
  · rintro ⟨hle,hc⟩
    have hs := cells_subset_iff.mpr hle
    have one : (mu.cells \ nu.cells).card=1 := by
      rw [Finset.card_sdiff_of_subset hs,hc]
      omega
    obtain ⟨⟨i,j⟩,he⟩ := Finset.card_eq_one.mp one
    have mem : (i,j)∈mu.cells \ nu.cells := by rw [he]; simp
    refine ⟨i,j,(Finset.mem_sdiff.mp mem).1,?_⟩
    ext z
    rw [Finset.mem_erase]
    refine ⟨fun hz=>⟨?_,hs hz⟩, ?_⟩
    · rintro rfl
      exact (Finset.mem_sdiff.mp mem).2 hz
    · rintro ⟨hn,hm⟩
      by_contra hw
      have hd : z∈mu.cells \ nu.cells := Finset.mem_sdiff.mpr ⟨hm,hw⟩
      rw [he] at hd
      exact hn (Finset.mem_singleton.mp hd)

def betaDown (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : μ.rowLen (i+1) < μ.rowLen i then betaPred μ i h else μ

theorem betaDown_eq {μ : YoungDiagram} {i : ℕ} (hc : μ.rowLen (i+1) < μ.rowLen i) :
    betaDown μ i = betaPred μ i hc := dif_pos hc

theorem betaDown_size {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    (betaDown μ i).cells.card + 1 = μ.cells.card := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2]
  exact betaPred_size _ _ _

theorem betaDown_step {μ : YoungDiagram} {l i : ℕ} (hi : i ∈ betaCorners μ l) :
    betaDown μ i ≤ μ ∧ μ.cells.card = (betaDown μ i).cells.card + 1 := by
  rw [betaDown_eq (betaCorners_mem.mp hi).2, ← betaErases_iff_card_step]
  exact ⟨i, μ.rowLen i - 1, betaCornerCell_mem (betaCorners_mem.mp hi).2, rfl⟩

theorem betaDown_eq_pred (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0)
    (i : ↥(betaCorners μ l)) :
    betaDown μ i.1 = (betaPredEquiv μ hl i).1 :=
  betaDown_eq (betaCorners_mem.mp i.2).2

def betaConsDeletion (μ : YoungDiagram) (l k : ℕ) :
    (Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k) →
      publishedDeletions μ (k+1) := fun q =>
  ⟨Fin.cons (α := fun _ => YoungDiagram) μ q.2.1, Fin.cons_zero _ _, by
    intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,q.2.2.1]
      exact betaDown_step q.1.2
    | succ j =>
      rw [Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ]
      exact q.2.2.2 j⟩

theorem betaConsDeletion_bijective (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    Function.Bijective (betaConsDeletion μ l k) := by
  constructor
  · rintro ⟨a,p⟩ ⟨b,q⟩ he
    have hpq : p.val = q.val := by
      funext j
      have h := congrArg (fun t : publishedDeletions μ (k+1) => t.1 j.succ) he
      simpa only [betaConsDeletion,Fin.cons_succ] using h
    have hab : a = b := by
      apply (betaPredEquiv μ hl).injective
      apply Subtype.ext
      rw [← betaDown_eq_pred, ← betaDown_eq_pred, ← p.2.1, ← q.2.1, hpq]
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext hpq)
  · intro p
    have hstep := p.2.2 0
    rw [Fin.castSucc_zero,p.2.1,← betaErases_iff_card_step] at hstep
    obtain ⟨a,ha⟩ := (betaPredEquiv μ hl).surjective ⟨_,hstep⟩
    have hzero : p.1 (0 : Fin (k+1)).succ = betaDown μ a.1 := by
      rw [betaDown_eq_pred μ hl a,ha]
    let q : publishedDeletions (betaDown μ a.1) k :=
      ⟨fun j => p.1 j.succ,hzero,fun j => p.2.2 j.succ⟩
    refine ⟨⟨a,q⟩,?_⟩
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero =>
      simpa only [betaConsDeletion,Fin.cons_zero] using p.2.1.symm
    | succ j =>
      simp only [betaConsDeletion,Fin.cons_succ,q]

noncomputable def betaDeletionEquiv (μ : YoungDiagram) {l : ℕ}
    (hl : μ.rowLen l = 0) (k : ℕ) :
    publishedDeletions μ (k+1) ≃
      Σ i : ↥(betaCorners μ l), publishedDeletions (betaDown μ i.1) k :=
  (Equiv.ofBijective _ (betaConsDeletion_bijective μ hl k)).symm

theorem young_card_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  unfold YoungDiagram.transpose
  simp

theorem young_boxPow_transpose (μ : YoungDiagram) (k : ℕ) :
    boxPow μ.transpose k = (-1:ℚ)^k * boxPow μ k := by
  unfold boxPow YoungDiagram.transpose
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply]
  have h (c : ℕ × ℕ) : boxContent ((Equiv.prodComm ℕ ℕ) c) = (-1:ℚ)*boxContent c := by
    rcases c with ⟨i,j⟩
    simp [boxContent,Equiv.prodComm_apply]
  simp_rw [h, mul_pow, Finset.mul_sum]

theorem transpose_published_mem (μ : YoungDiagram) (k : ℕ) (p : Fin (k+1) → YoungDiagram) :
    (fun i => (p i).transpose) ∈ publishedDeletions μ.transpose k ↔
     p ∈ publishedDeletions μ k := by
  change ((p 0).transpose = μ.transpose ∧ ∀ i : Fin k,
    (p i.succ).transpose ≤ (p i.castSucc).transpose ∧
      (p i.castSucc).transpose.cells.card=(p i.succ).transpose.cells.card+1) ↔ _
  simp only [YoungDiagram.transpose_eq_iff,YoungDiagram.transpose_le_iff,
    young_card_transpose,publishedDeletions,Set.mem_ofPred_eq]

noncomputable def published_transpose_equiv (μ : YoungDiagram) (k : ℕ) :
    publishedDeletions μ k ≃ publishedDeletions μ.transpose k where
  toFun p := ⟨fun i => (p.1 i).transpose,(transpose_published_mem _ _ _).mpr p.2⟩
  invFun p := ⟨fun i => (p.1 i).transpose,by
    simpa only [YoungDiagram.transpose_transpose] using
      (transpose_published_mem μ.transpose k p.1).mpr p.2⟩
  left_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)
  right_inv p := Subtype.ext (funext fun i => YoungDiagram.transpose_transpose _)

theorem publishedDeletions_transpose (μ : YoungDiagram) (k : ℕ) :
    (publishedDeletions μ.transpose k).ncard = (publishedDeletions μ k).ncard :=
  (Nat.card_congr (published_transpose_equiv μ k)).symm

theorem betaPadding_col (μ : YoungDiagram) : μ.rowLen (μ.colLen 0) = 0 := by
  by_contra h
  have hm : (μ.colLen 0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  exact lt_irrefl _ (mem_iff_lt_colLen.mp hm)

theorem betaPadding_card (μ : YoungDiagram) : μ.rowLen μ.cells.card = 0 := by
  have h : μ.colLen 0 ≤ μ.cells.card := by
    rw [μ.colLen_eq_card]
    exact card_le_card (filter_subset _ _)
  exact Nat.eq_zero_of_le_zero ((μ.rowLen_anti _ _ h).trans (betaPadding_col μ).le)

/-- Exactly the unrestricted finite chain count in the triangular transform. -/
noncomputable def betaCount (μ : YoungDiagram) (k : ℕ) : ℚ :=
  (publishedDeletions μ k).ncard

abbrev betaDeletion_unique (μ : YoungDiagram) : Unique (publishedDeletions μ 0) where
  default := ⟨fun _ => μ, rfl, fun i => Fin.elim0 i⟩
  uniq p := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact p.2.1

theorem betaDeletion_finite (μ : YoungDiagram) (k : ℕ) : Finite (publishedDeletions μ k) := by
  induction k generalizing μ with
  | zero =>
    let _ := betaDeletion_unique μ
    infer_instance
  | succ k ih =>
    let _ (i : ↥(betaCorners μ (μ.colLen 0))) :
        Finite (publishedDeletions (betaDown μ i.1) k) := ih _
    exact Finite.of_equiv _ (betaDeletionEquiv μ (betaPadding_col μ) k).symm

theorem betaCount_zero (μ : YoungDiagram) : betaCount μ 0 = 1 := by
  let _ := betaDeletion_unique μ
  change (Nat.card (publishedDeletions μ 0) : ℚ) = 1
  rw [Nat.card_unique, Nat.cast_one]

theorem betaCount_step (μ : YoungDiagram) {l : ℕ} (hl : μ.rowLen l = 0) (k : ℕ) :
    betaCount μ (k+1) = ∑ i ∈ betaCorners μ l, betaCount (betaDown μ i) k := by
  let _ (i : ↥(betaCorners μ l)) : Finite (publishedDeletions (betaDown μ i.1) k) :=
    betaDeletion_finite _ _
  change (Nat.card (publishedDeletions μ (k+1)) : ℚ) = _
  rw [Nat.card_congr (betaDeletionEquiv μ hl k), Nat.card_sigma, Nat.cast_sum]
  exact sum_coe_sort (betaCorners μ l) (fun i => betaCount (betaDown μ i) k)

theorem betaCount_positive (μ : YoungDiagram) (k : ℕ) (hk : μ.cells.card = k) :
    0 < betaCount μ k := by
  induction k generalizing μ with
  | zero => rw [betaCount_zero]; exact zero_lt_one
  | succ k ih =>
    have cp : 0 < μ.colLen 0 := by
      obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp (by omega : 0 < μ.cells.card)
      exact mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) h)
    let i := μ.colLen 0 - 1
    have h : i < μ.colLen 0 := by unfold i; omega
    have hi : i ∈ betaCorners μ (μ.colLen 0) := by
      rw [betaCorners_mem]
      refine ⟨h,?_⟩
      rw [show i+1 = μ.colLen 0 by unfold i; omega, betaPadding_col]
      exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
    rw [betaCount_step μ (betaPadding_col μ)]
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    exact ⟨i,hi,ih _ (by have := betaDown_size hi; omega)⟩

variable {l m : ℕ}

def nodes (D : YoungDiagram) (l : ℕ) (i : Fin (l+1)) : ℕ :=
  D.rowLen i + ground l i

lemma nodes_strict (D : YoungDiagram) (l : ℕ) : StrictAnti (nodes D l) := by
  intro i j h
  unfold nodes
  exact Nat.add_lt_add_of_le_of_lt (D.rowLen_anti i j h.le) (ground_anti l h)

lemma nodes_wt (D : YoungDiagram) (h : D.rowLen (l+1) = 0) :
    wt (nodes D l) = wt (ground l) + D.cells.card := by
  have e := congrArg Finset.card (betaCells_map D _ h)
  simp only [betaCells, card_map, card_sigma, card_range] at e
  unfold wt nodes
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range D.rowLen, e, add_comm]

lemma nodes_down (D : YoungDiagram) (i : Fin (l+1))
    (h : D.rowLen (i.val+1) < D.rowLen i) :
    nodes (betaDown D i) l = dec (nodes D l) i := by
  funext j
  unfold dec nodes
  rw [betaDown_eq h, betaPred_rowLen]
  by_cases e : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
    omega
  · rw [Function.update_of_ne e, Function.update_of_ne (show j.val ≠ i.val from e ∘ Fin.ext)]

theorem minor_corners (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (b : Fin (l+1) → ℕ) :
    ((wt (nodes D l) : ℚ) - wt b) * minor (nodes D l) b =
    ∑ i ∈ betaCorners D (l+1), minor (nodes (betaDown D i) l) b := by
  rw [minor_step, betaCorners, sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D.rowLen (i.val+1) < D.rowLen i
  · have hpos : nodes D l i ≠ 0 := by unfold nodes; omega
    rw [if_pos h, if_neg hpos, nodes_down D i h]
  rw [if_neg h]
  split
  · rfl
  · next hn =>
    have same : D.rowLen (i.val+1) = D.rowLen i :=
      le_antisymm (D.rowLen_anti _ _ (Nat.le_succ _)) (not_lt.mp h)
    have il : i.val < l := by
      by_contra ni
      rw [show i.val + 1 = l+1 by omega, hl] at same
      unfold nodes ground at hn
      omega
    let j : Fin (l+1) := ⟨i.val+1,by omega⟩
    have jv : j.val = i.val+1 := rfl
    have ne : j ≠ i := by omega
    have e : dec (nodes D l) i j = dec (nodes D l) i i := by
      unfold dec nodes ground
      rw [Function.update_of_ne ne, Function.update_self, jv, same]
      omega
    apply Matrix.det_zero_of_column_eq ne
    intro k
    simp [e]

noncomputable def total (D : YoungDiagram) (l m : ℕ) : ℚ :=
  ∑ b ∈ states l m, minor (nodes D l) b

lemma total_terminal (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hm : D.cells.card = m) : total D l m = 1 := by
  have sc : nodes D l ∈ states l m :=
    (mem_states _).mpr ⟨nodes_strict _ _, by rw [nodes_wt D hl, hm]⟩
  unfold total
  rw [sum_eq_single_of_mem _ sc]
  · rw [terminal_value (nodes_strict _ _) (nodes_strict _ _) le_rfl, if_pos rfl]
  · intro b hb hn
    obtain ⟨st,eq⟩ := (mem_states _).mp hb
    rw [terminal_value (nodes_strict _ _) st (by rw [eq,nodes_wt D hl,hm]), if_neg (Ne.symm hn)]

lemma total_too_high (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hm : D.cells.card < m) : total D l m = 0 := by
  refine sum_eq_zero fun b hb => ?_
  obtain ⟨st,eq⟩ := (mem_states _).mp hb
  have w : wt (nodes D l) < wt b := by rw [nodes_wt D hl,eq]; omega
  rw [terminal_value (nodes_strict _ _) st w.le, if_neg (ne_of_apply_ne wt w.ne)]

lemma total_step (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (r : ℕ)
    (hm : D.cells.card = m + r) :
    (r : ℚ) * total D l m = ∑ i ∈ betaCorners D (l+1), total (betaDown D i) l m := by
  unfold total
  rw [mul_sum, sum_comm (s := betaCorners D (l+1))]
  refine sum_congr rfl fun b hb => ?_
  have eq := ((mem_states _).mp hb).2
  rw [← minor_corners D hl, nodes_wt D hl, hm, eq]
  push_cast
  ring

/-- The factorial-scaled determinant sum counts the published chains.
This has no dependence on a normalized dimension or a hook-length formula. -/
theorem chain_total (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (r : ℕ)
    (hm : D.cells.card = m + r) :
    betaCount D r = (Nat.factorial r : ℚ) * total D l m := by
  induction r generalizing D with
  | zero =>
    simpa only [betaCount_zero, Nat.factorial_zero, Nat.cast_one, one_mul] using
      (total_terminal D hl (m:=m) hm).symm
  | succ r ih =>
    rw [betaCount_step D hl, Nat.factorial_succ, Nat.cast_mul, mul_comm ((r+1:ℕ) : ℚ),
      mul_assoc, total_step D hl _ hm, mul_sum]
    refine sum_congr rfl fun i hi => ih _ ?_ ?_
    · have co := betaCorners_mem.mp hi
      rw [betaDown_eq co.2]
      exact betaPred_padding D hl co.1 co.2
    · have e := betaDown_size hi
      omega

theorem ground_total (D : YoungDiagram) (l : ℕ) :
    total D l 0 = minor (nodes D l) (ground l) := by
  unfold total
  rw [sum_eq_single_of_mem (ground l) ((mem_states _).mpr ⟨ground_anti _,rfl⟩)]
  intro b hb hn
  obtain ⟨st,w⟩ := (mem_states _).mp hb
  exact (hn (ground_of_le st w.le)).elim

theorem ground_pos (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) :
    0 < minor (nodes D l) (ground l) := by
  have p := betaCount_positive D _ rfl
  rw [chain_total D hl D.cells.card (m := 0) (zero_add _).symm, ground_total] at p
  exact pos_of_mul_pos_right p (Nat.cast_nonneg _)

theorem total_of_profile (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r) (m : ℕ) :
    total D l m = total E l m := by
  by_cases hm : D.cells.card < m
  · rw [total_too_high D hl hm, total_too_high E hl' (hn ▸ hm)]
  let r := D.cells.card - m
  have size : D.cells.card = m + r := by unfold r; omega
  have e := g r (by omega)
  rw [chain_total D hl r size, chain_total E hl' r (hn.symm.trans size)] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) e

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

lemma shift_pow (D : YoungDiagram) (t : ℚ) (k : ℕ) :
    ∑ c ∈ D.cells, (boxContent c+t)^k =
      ∑ i ∈ range (k+1), boxPow D i * t^(k-i) * k.choose i := by
  simp_rw [add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold boxPow
  rw [sum_mul, sum_mul]

def diagonalSum (D : YoungDiagram) (k : ℕ) : ℤ :=
  ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^k

lemma diagonal_cast (D : YoungDiagram) (k : ℕ) :
    (diagonalSum D k : ℚ) = boxPow D k := by
  unfold diagonalSum boxPow boxContent
  push_cast
  rfl

lemma diagonal_transpose (D : YoungDiagram) (k : ℕ) :
    diagonalSum D.transpose k = (-1 : ℤ)^k * diagonalSum D k := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, diagonal_cast, diagonal_cast,
    young_boxPow_transpose]

end YoungAlternant

namespace YoungAlternant

open Finset Matrix

variable {l m : ℕ}

/-- The plain alternant and the power sums on arbitrary rational inputs. -/
def pure (x : Fin (l+1) → ℚ) := alt (fun k i => x i ^ k)
def moment (x : Fin (l+1) → ℚ) (a : ℕ) := ∑ i, x i ^ a
def place (b : Fin (l+1) → ℕ) (i : Fin (l+1)) (a : ℕ) :=
  Function.update b i (b i+a)

lemma pure_swap (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (i j : Fin (l+1))
    (ij : i ≠ j) : pure x (b ∘ Equiv.swap i j) = -pure x b := by
  have h := Matrix.det_permute (Equiv.swap i j)
    (Matrix.of fun t z => x z ^ b t)
  rw [Equiv.Perm.sign_swap ij] at h
  simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using! h

lemma pure_raise (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (a : ℕ) :
    moment x a * pure x b = ∑ i, pure x (place b i a) := by
  have part (σ : Equiv.Perm (Fin (l+1))) (i : Fin (l+1)) :
      x i ^ a * ∏ j, x j ^ b (σ j) = ∏ j, x j ^ place b (σ i) a (σ j) := by
    rw [← mul_prod_erase univ (fun j => x j ^ b (σ j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => x j ^ place b (σ i) a (σ j)) (mem_univ i),
      ← mul_assoc]
    simp only [place,Function.update_self,pow_add]
    rw [mul_comm (x i ^ a)]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (σ.injective.ne (mem_erase.mp hj).1)]
  unfold pure alt
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [mul_sum, sum_comm (s:=univ) (t:=univ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum, mul_left_comm, ← Equiv.sum_comp σ (fun i => ∏ j, x j ^ place b i a (σ j))]
  unfold moment
  rw [sum_mul]
  exact congrArg (_ * ·) (sum_congr rfl fun i _ => part σ i)

lemma ground_twice (l : ℕ) : 2 * (wt (ground l) : ℚ) = (l+1:ℚ) * l := by
  have e : 2 * wt (ground l) = (l+1)*l := by
    have t (i : Fin (l+1)) : ground l i + ground l (Fin.revPerm i) = l := by
      change l - i.val + (l - (Fin.rev i).val) = l
      rw [Fin.val_rev]
      omega
    unfold wt
    rw [two_mul]
    calc
      _ = ∑ i, (ground l i + ground l (Fin.revPerm i)) := by
        rw [sum_add_distrib,Equiv.sum_comp]
      _ = _ := by simp only [t,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact_mod_cast e

/-- The antisymmetric two-row cancellation kernel: pair all splits of the total. -/
def divideRows (b : Fin (l+1) → ℕ) (i j : Fin (l+1)) (s : ℕ) :=
  Function.update (Function.update b i s) j (b i+b j-s)

lemma all_splits (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (i j : Fin (l+1))
    (ij : i ≠ j) :
    ∑ u ∈ range (b i+b j+1), pure x (divideRows b i j u) = 0 := by
  let f := fun u => pure x (divideRows b i j u)
  let N := b i + b j + 1
  have e (u : ℕ) (hu : u ∈ range N) : f (N-1-u) = - f u := by
    have lt := mem_range.mp hu
    unfold f
    rw [← pure_swap x _ _ _ ij]
    apply congrArg (pure x)
    funext k
    by_cases ki : k = i
    · subst k; simp [divideRows,ij,N]
    by_cases kj : k = j
    · subst k
      simp only [Function.comp_apply,Equiv.swap_apply_right,divideRows,
        Function.update_self,Function.update_of_ne ij]
      unfold N at *
      omega
    simp [divideRows,ki,kj, Equiv.swap_apply_of_ne_of_ne ki kj]
  have t : (∑ u ∈ range N, f u) = -(∑ u ∈ range N, f u) := by
    calc
      _ = ∑ u ∈ range N, f (N-1-u) := (sum_range_reflect f N).symm
      _ = _ := by rw [sum_congr rfl e,sum_neg_distrib]
  change ∑ u ∈ range N, f u = 0
  linear_combination t / 2

def distribute (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (i j : Fin (l+1)) :=
  ∑ u ∈ range (b i), pure x (place (Function.update b i u) j (b i-u))

lemma cancel_pair (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (i j : Fin (l+1))
    (ij : i ≠ j) :
    distribute x b i j + distribute x b j i = -pure x b := by
  let f := fun u => pure x (divideRows b i j u)
  have s : (∑ u ∈ range (b i), f u) = distribute x b i j := by
    refine sum_congr rfl fun u hu => ?_
    have lt := mem_range.mp hu
    unfold f divideRows place
    rw [Function.update_of_ne ij.symm, show b i+b j-u=b j+(b i-u) by omega]
  have t : (∑ u ∈ range (b j), f (b i+1+u)) = distribute x b j i := by
    rw [← sum_range_reflect (fun u => f (b i+1+u)) (b j)]
    refine sum_congr rfl fun u hu => ?_
    have lt := mem_range.mp hu
    unfold f divideRows place
    rw [Function.update_of_ne ij, Function.update_comm ij]
    rw [show b i+1+(b j-1-u)=b i+(b j-u) by omega,
      show b i+b j-(b i+(b j-u))=u by omega]
  have q : f (b i) = pure x b := by
    unfold f divideRows
    rw [show b i+b j-b i=b j by omega, Function.update_eq_self, Function.update_eq_self]
  have r : (∑ u ∈ range (b i+1+b j), f u) = 0 := by
    rw [show b i+1+b j=b i+b j+1 by omega]
    exact all_splits _ _ _ _ ij
  rw [sum_range_add, sum_range_succ, s, t, q] at r
  linear_combination r

lemma distribute_self (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) (i : Fin (l+1)) :
    distribute x b i i = b i * pure x b := by
  have e (u : ℕ) (hu : u ∈ range (b i)) :
      pure x (place (Function.update b i u) i (b i-u)) = pure x b := by
    have lt := mem_range.mp hu
    unfold place
    rw [Function.update_self, show u+(b i-u)=b i by omega,
      Function.update_idem, Function.update_eq_self]
  unfold distribute
  rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]

/-- Homogeneous Euler recurrence using only row collisions.
There is no sorting or derivative assumption on the label list. -/
theorem pure_euler (x : Fin (l+1) → ℚ) (b : Fin (l+1) → ℕ) :
    ((wt b : ℚ) - wt (ground l)) * pure x b =
      ∑ i, ∑ u ∈ range (b i), moment x (b i-u) * pure x (Function.update b i u) := by
  have e (i j : Fin (l+1)) : distribute x b i j + distribute x b j i =
      (if j = i then (2*(b i:ℚ)+1)*pure x b else 0) - pure x b := by
    by_cases h : i = j
    · subst j; rw [distribute_self, if_pos rfl]; ring
    · rw [cancel_pair x b i j h, if_neg (Ne.symm h), zero_sub]
  have z (i : Fin (l+1)) :
      (∑ j, (distribute x b i j + distribute x b j i)) = (2*(b i:ℚ)-l)*pure x b := by
    rw [sum_congr rfl (fun j _ => e i j),sum_sub_distrib]
    simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    ring
  have h := sum_congr (s₁:=univ) rfl fun i _ => z i
  rw [←sum_mul, sum_sub_distrib, ←mul_sum, ←Nat.cast_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,←ground_twice l] at h
  simp only [sum_add_distrib] at h
  rw [sum_comm (f:=fun i j => distribute x b j i)] at h
  unfold wt at *
  simp only [pure_raise]
  simp_rw [sum_comm (s:=range _) (t:=univ)]
  unfold distribute at h
  linear_combination -h / 2

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l m N : ℕ}

abbrev Labels (l : ℕ) := Fin (l+1) → ℕ
abbrev Shock (l : ℕ) := ℕ × Fin (l+1)
def fall (b : Labels l) (u : Shock l) := Function.update b u.2 (b u.2 - (u.1+1))
def moveTerm (u : Shock l) (F : Labels l → ℚ) (b : Labels l) : ℚ :=
  if u.1 < b u.2 then F (fall b u) else 0

lemma fall_wt {b : Labels l} {u : Shock l} (h : u.1 < b u.2) :
    wt (fall b u) + (u.1+1) = wt b := by
  have z := wt_set b u.2 (b u.2 - (u.1+1))
  unfold fall
  omega

lemma moves_comm (u v : Shock l) (F : Labels l → ℚ) (b : Labels l) :
    moveTerm u (moveTerm v F) b = moveTerm v (moveTerm u F) b := by
  obtain ⟨a,i⟩ := u
  obtain ⟨d,j⟩ := v
  by_cases ij : i = j
  · subst j
    simp only [moveTerm,fall,Function.update_self,Function.update_idem,
      Nat.sub_sub,add_comm (a+1) (d+1)]
    split_ifs <;> first | rfl | omega
  · simp only [moveTerm,fall,Function.update_of_ne ij, Function.update_of_ne (Ne.symm ij)]
    rw [Function.update_comm ij]
    split_ifs <;> rfl

def op (N : ℕ) (p : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :=
  ∑ u ∈ (range N) ×ˢ (univ : Finset (Fin (l+1))), p (u.1+1) * moveTerm u F b

lemma op_sum (N : ℕ) (p : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    op N p F b = ∑ u ∈ (range N) ×ˢ (univ : Finset (Fin (l+1))),
      p (u.1+1) * moveTerm u F b := rfl

lemma move_op (u : Shock l) (p : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    moveTerm u (op N p F) b = op N p (moveTerm u F) b := by
  unfold op
  trans ∑ v ∈ (range N) ×ˢ (univ : Finset (Fin (l+1))), p (v.1+1) *
    moveTerm u (moveTerm v F) b
  · by_cases e : u.1 < b u.2
    · simp only [moveTerm, if_pos e]
    · simp only [moveTerm, if_neg e,mul_zero,sum_const_zero]
  · exact sum_congr rfl fun _ _ => congrArg (_ * ·) (moves_comm ..)

lemma op_comm (p q : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    op N p (op N q F) b = op N q (op N p F) b := by
  conv_lhs => rw [op]
  conv_rhs => rw [op]
  simp only [move_op]
  simp only [op,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [moves_comm u v,mul_left_comm]

lemma op_pure (x : Fin (l+1) → ℚ) (b : Labels l) (size : wt b ≤ N) :
    ((wt b : ℚ)-wt (ground l)) * pure x b = op N (moment x) (pure x) b := by
  rw [pure_euler, op, sum_product, sum_comm (s:=range N)]
  refine sum_congr rfl fun i _ => ?_
  have ix : b i ≤ wt b := single_le_sum (f:=b) (by intros; omega) (mem_univ i)
  trans ∑ u ∈ range (b i), moment x (u+1) * moveTerm (u,i) (pure x) b
  · rw [← sum_range_reflect (fun u => moment x (b i-u) * pure x (Function.update b i u)) (b i)]
    refine sum_congr rfl fun u hu => ?_
    have u1 := mem_range.mp hu
    simp only [moveTerm,if_pos u1,fall,show b i-(b i-(u+1))=u+1 by omega,
      show b i-1-u=b i-(u+1) by omega]
  · refine sum_subset (range_mono (ix.trans size)) (fun u _ hu => ?_)
    simp only [moveTerm, if_neg (show ¬u < b i from mt mem_range.mpr hu), mul_zero]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s m : ℕ}

def depth (s : ℕ) (F : Labels l → ℚ) : Prop :=
  ∀ b, wt b < wt (ground l)+s → F b = 0

def gap (m : ℕ) (p : ℕ → ℚ) : Prop := ∀ i < m, p i = 0

def resid (N : ℕ) (p : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :=
  ((wt b : ℚ)-wt (ground l))*F b - op N p F b

def grad (p : ℕ → ℚ) : ℕ → ℚ := fun i => p i / (i:ℚ)

lemma grad_gap {p : ℕ → ℚ} (h : gap m p) : gap m (grad p) := by
  intro i hi
  rw [grad,h i hi,zero_div]

lemma op_shifts {p : ℕ → ℚ} {F : Labels l → ℚ} (g : gap m p) (h : depth s F) :
    depth (s+m) (op N p F) := by
  intro b hb
  refine sum_eq_zero fun u _ => ?_
  by_cases hm : u.1+1 < m
  · exact mul_eq_zero_of_left (g _ hm) _
  · apply mul_eq_zero_of_right
    unfold moveTerm
    split
    next e => exact h _ (by have := fall_wt e; omega)
    next => rfl

lemma op_sub (p : ℕ → ℚ) (F G : Labels l → ℚ) (b : Labels l) :
    op N p (F-G) b = op N p F b - op N p G b := by
  rw [op,op,op,←sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [←mul_sub]
  simp only [moveTerm,Pi.sub_apply]
  split <;> simp

lemma op_add (p : ℕ → ℚ) (F G : Labels l → ℚ) (b : Labels l) :
    op N p (F+G) b = op N p F b + op N p G b := by
  rw [op,op,op,←sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [←mul_add]
  simp only [moveTerm,Pi.add_apply]
  split <;> simp

lemma op_sub_left (p q : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    op N (p-q) F b = op N p F b - op N q F b := by
  simp only [op,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma resid_sub (p : ℕ → ℚ) (F G : Labels l → ℚ) (b : Labels l) :
    resid N p (F-G) b = resid N p F b - resid N p G b := by
  rw [resid,resid,resid,Pi.sub_apply,op_sub];ring

lemma resid_grad (p q : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    resid N p (op N (grad q) F) b =
      op N (grad q) (resid N p F) b + op N q F b := by
  have c : op N p (op N (grad q) F) b = op N (grad q) (op N p F) b :=
    op_comm _ _ _ _
  rw [resid,c]
  simp only [op_sum N (grad q),op_sum N q]
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases e : u.1 < b u.2
  · have w := fall_wt e
    have w' : (wt (fall b u) : ℚ)+((u.1:ℚ)+1) = wt b := by exact_mod_cast w
    rw [←w']
    simp only [moveTerm,if_pos e,resid,grad,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  · simp only [moveTerm,if_neg e,mul_zero,sub_zero,add_zero]

lemma depth_induct {p : ℕ → ℚ} {F : Labels l → ℚ}
    (h : depth 1 F) (eq : depth s (resid N p F)) : depth s F := by
  intro b size
  generalize we : wt b = n
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases low : wt b < wt (ground l)+1
    · exact h _ low
    have z : op N p F b = 0 := by
      refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
      unfold moveTerm
      split
      next e =>
        have w := fall_wt e
        exact ih _ (by omega) _ (by omega) rfl
      next => rfl
    have t := eq _ size
    rw [resid,z,sub_zero] at t
    have n0 : (wt b : ℚ) ≠ wt (ground l) := by exact_mod_cast (show wt b ≠ wt (ground l) by omega)
    exact (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr n0)

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s m : ℕ}

lemma resid_add (p : ℕ → ℚ) (F G : Labels l → ℚ) (b : Labels l) :
    resid N p (F+G) b = resid N p F b + resid N p G b := by
  rw [resid,resid,resid,Pi.add_apply,op_add];ring

lemma op_congr {p : ℕ → ℚ} {F G : Labels l → ℚ}
    {b : Labels l} (h : ∀ c, wt c < wt b → F c = G c) :
    op N p F b = op N p G b := by
  refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  unfold moveTerm
  split
  next e => exact h _ (by have := fall_wt e; omega)
  next => rfl

structure Point (l : ℕ) where
  pt : Fin (l+1) → ℚ
  amp : ℚ

def normal (x : Point l) (b : Labels l) := x.amp * pure x.pt b

lemma normal_euler (x : Point l) {b : Labels l} (h : wt b ≤ N) :
    ((wt b:ℚ)-wt (ground l)) * normal x b = op N (moment x.pt) (normal x) b := by
  rw [normal,mul_left_comm,op_pure _ _ h,op,mul_sum,op]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_left_comm]
  unfold moveTerm
  split
  · rfl
  · rw [mul_zero]

lemma pure_resid (p : ℕ → ℚ) (x : Point l)
    {b : Labels l} (h : wt b ≤ N) :
    resid N p (normal x) b = op N (moment x.pt-p) (normal x) b := by
  rw [resid,normal_euler _ h,op_sub_left]

lemma op_zero (p : ℕ → ℚ) (b : Labels l) : op N p 0 b = 0 := by
  simp [op,moveTerm]

lemma zero_op (F : Labels l → ℚ) (b : Labels l) : op N 0 F b = 0 := by
  simp [op]

lemma pure_drift {x y : Point l} {b : Labels l} {d : ℕ → ℚ}
    (h : wt b ≤ N) (hd : d = moment x.pt - moment y.pt) :
    resid N (moment x.pt) (normal x-normal y) b = op N d (normal y) b := by
  rw [resid_sub,pure_resid _ _ h,pure_resid _ _ h,sub_self,zero_op,op_sub_left,
    hd,op_sub_left]
  ring

lemma pure_linear_resid {x y : Point l} {b : Labels l} {d : ℕ → ℚ}
    (h : wt b ≤ N) (hd : d = moment x.pt - moment y.pt) :
    resid N (moment x.pt) (normal x - normal y - op N (grad d) (normal y)) b =
      op N d (op N (grad d) (normal y)) b := by
  have c : op N (grad d) (resid N (moment x.pt) (normal y)) b =
      op N (grad d) (0 - op N d (normal y)) b := by
    refine op_congr (fun c hc => ?_)
    rw [pure_resid _ _ (by omega : wt c ≤ N),hd,op_sub_left,Pi.sub_apply,Pi.zero_apply,
      op_sub_left];ring
  rw [resid_sub,pure_drift h hd,resid_grad,c,op_sub,op_zero,
    op_comm (N:=N) d (grad d)]
  ring

lemma pure_right_resid {x y : Point l} {b : Labels l} {d : ℕ → ℚ}
    (h : wt b ≤ N) (hd : d = moment x.pt - moment y.pt) :
    resid N (moment x.pt) (normal x - normal y - op N (grad d) (normal x)) b =
      op N d (normal y) b - op N d (normal x) b := by
  have c : op N (grad d) (resid N (moment x.pt) (normal x)) b = op N (grad d) 0 b := by
    refine op_congr (fun c hc => ?_)
    rw [pure_resid _ _ (by omega : wt c ≤ N), sub_self,zero_op,Pi.zero_apply]
  rw [resid_sub,pure_drift h hd,resid_grad,c,op_zero,zero_add]

lemma pure_linear {x y : Point l} {d : ℕ → ℚ}
    (mp : 0 < m) (budget : wt (ground l)+m+m ≤ N)
    (hd : d = moment x.pt - moment y.pt) (low : gap m d)
    (z : depth 0 (normal y)) (base : depth 1 (normal x-normal y)) :
    depth (m+m) (normal x - normal y - op N (grad d) (normal y)) := by
  have e := op_shifts (N:=N) (grad_gap low) z
  refine depth_induct (p:=moment x.pt) (N:=N) ?_ ?_
  · intro b hb
    rw [Pi.sub_apply,base b hb,e b (by omega),sub_zero]
  · intro b hb
    rw [pure_linear_resid (by omega) hd]
    exact op_shifts low e b (by omega)

/-- Exact midpoint finite difference for two alternants through all
weights below three times the first changed power. -/
theorem pure_midpoint {x y : Point l} {d : ℕ → ℚ}
    (mp : 0 < m) (budget : wt (ground l)+m+m+m ≤ N)
    (hd : d = moment x.pt - moment y.pt) (low : gap m d)
    (zx : depth 0 (normal x)) (zy : depth 0 (normal y))
    (base : depth 1 (normal x-normal y)) (b : Labels l)
    (size : wt b < wt (ground l)+m+m+m) :
    2*(normal x b-normal y b) = op N (grad d) (normal x+normal y) b := by
  have u := pure_linear mp (N:=N) (by omega) hd low zy base
  let L := normal x-normal y-op N (grad d) (normal y)
  let R := normal x-normal y-op N (grad d) (normal x)
  have h : depth (m+m+m) (L+R) := by
    refine depth_induct (p:=moment x.pt) (N:=N) ?_ ?_
    · intro c hc
      rw [Pi.add_apply,show L c = 0 from u c (by omega),zero_add]
      unfold R
      rw [Pi.sub_apply,base c hc,op_shifts (grad_gap low) zx c (by omega),sub_zero]
    · intro c hc
      have le : wt c ≤ N := by omega
      have w := op_shifts (N:=N) low u c (by omega)
      rw [op_sub,op_sub] at w
      unfold L R
      rw [resid_add,pure_linear_resid le hd,pure_right_resid le hd]
      linear_combination -w
  have e := h b (by omega)
  unfold L R at e
  simp only [Pi.add_apply,Pi.sub_apply] at e
  rw [op_add]
  linear_combination e

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s m : ℕ}

/-- A family of polynomial row coefficients, ordinary basis. -/
abbrev Frame (l : ℕ) := Fin (l+1) → ℕ → ℚ
def box (l N : ℕ) : Finset (Labels l) :=
  Fintype.piFinset (fun _ : Fin (l+1) => range (N+1))

lemma mem_box (b : Labels l) : b ∈ box l N ↔ ∀ i, b i ≤ N := by
  simp [box, Fintype.mem_piFinset]

def mass (W : Frame l) (b : Labels l) : ℚ := ∏ i, W i (b i)
def foldRows (N : ℕ) (W : Frame l) (F : Labels l → ℚ) : ℚ :=
  ∑ b ∈ box l N, mass W b * F b

def frameBound (W : Frame l) (b : Labels l) : Prop :=
  ∀ i n, b i < n → W i n = 0

lemma mass_bound {b r : Labels l} {W : Frame l} (h : frameBound W b) (nz : mass W r ≠ 0) :
    wt r ≤ wt b := by
  refine sum_le_sum fun i _ => ?_
  by_contra! lt
  exact nz (prod_eq_zero (mem_univ i) (h i (r i) lt))

lemma fold_congr {b : Labels l} {W : Frame l} {F G : Labels l → ℚ}
    (h : frameBound W b) (e : ∀ c, wt c ≤ wt b → F c = G c) :
    foldRows N W F = foldRows N W G := by
  refine sum_congr rfl fun r _ => ?_
  by_cases nz : mass W r = 0
  · rw [nz,zero_mul,zero_mul]
  · rw [e r (mass_bound h nz)]

lemma fold_pure (W : Frame l) (x : Fin (l+1) → ℚ) :
    foldRows N W (pure x) =
    (Matrix.of fun i j => ∑ k ∈ range (N+1), W i k * x j^k).det := by
  have row (r : Labels l) : pure x r =
      ∑ σ : Equiv.Perm (Fin (l+1)), (((Equiv.Perm.sign σ : ℤ) : ℚ)) *
        ∏ i, x (σ i) ^ (r i) := by
    unfold pure alt
    rw [←Matrix.det_transpose,Matrix.det_apply']
    rfl
  rw [←Matrix.det_transpose,Matrix.det_apply']
  unfold foldRows mass box
  simp only [row,mul_sum, Matrix.transpose_apply,Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib,mul_left_comm]

def shiftFrame (W : Frame l) (u : Shock l) : Frame l :=
  Function.update W u.2 (fun k => W u.2 (k+(u.1+1)))

lemma fold_move {b : Labels l} {W : Frame l} (h : frameBound W b)
    (size : wt b ≤ N) (u : Shock l) (F : Labels l → ℚ) :
    foldRows N W (moveTerm u F) = foldRows N (shiftFrame W u) F := by
  let i := u.2
  let a := u.1+1
  let L := (box l N).filter (fun r => a ≤ r i)
  let R := (box l N).filter (fun r => r i+a ≤ N)
  have eq : ∀ r ∈ L, a ≤ r i := fun r hr => (mem_filter.mp hr).2
  have bi : b i ≤ N := (single_le_sum (f:=b) (by intros;omega) (mem_univ i)).trans size
  have left : (∑ r ∈ L, mass W r * F (fall r u)) = foldRows N W (moveTerm u F) := by
    unfold L foldRows
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    unfold moveTerm
    change (if a ≤ r i then _ else _) = _ * (if u.1 < r i then _ else _)
    by_cases e : a ≤ r i
    · rw [if_pos e,if_pos (show u.1 < r i from e)]
    · rw [if_neg e,if_neg (show ¬u.1 < r i from e),mul_zero]
  have right : (∑ r ∈ R, mass (shiftFrame W u) r * F r) = foldRows N (shiftFrame W u) F := by
    refine sum_subset (filter_subset _ _) fun r hr ne => mul_eq_zero_of_left ?_ _
    have lt : N < r i+a := lt_of_not_ge (fun le => ne (mem_filter.mpr ⟨hr,le⟩))
    apply prod_eq_zero (mem_univ i)
    unfold shiftFrame
    rw [show i = u.2 from rfl,Function.update_self]
    exact h i (r i+a) (bi.trans_lt lt)
  rw [←left,←right]
  refine sum_bij' (fun r _ => fall r u) (fun r _ => place r i a) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have le := (mem_box r).mp (mem_filter.mp hr).1
    have e := eq r hr
    refine mem_filter.mpr ⟨(mem_box _).mpr ?_,?_⟩
    · intro j
      by_cases ji : j = i
      · subst j
        change Function.update r i (r i-a) i ≤ _
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (le i)
      · exact (Function.update_of_ne ji _ _).le.trans (le j)
    · change Function.update r i (r i-a) i+a ≤ _
      rw [Function.update_self,Nat.sub_add_cancel e]
      exact le i
  · intro r hr
    obtain ⟨mem,le⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨(mem_box _).mpr ?_,?_⟩
    · intro j
      by_cases ji : j = i
      · subst j; rw [place,Function.update_self]; exact le
      · rw [place,Function.update_of_ne ji]; exact (mem_box r).mp mem j
    · rw [place,Function.update_self];omega
  · intro r hr
    change place (Function.update r i (r i-a)) i a = r
    rw [place,Function.update_self,Nat.sub_add_cancel (eq r hr),Function.update_idem,
      Function.update_eq_self]
  · intro r _
    change Function.update (place r i a) i (place r i a i-a) = r
    rw [place,Function.update_self,Nat.add_sub_cancel,Function.update_idem,
      Function.update_eq_self]
  · intro r hr
    apply congrArg (· * F (fall r u))
    refine prod_congr rfl fun j _ => ?_
    change W j (r j) =
      Function.update W i (fun k => W i (k+a)) j (Function.update r i (r i-a) j)
    by_cases ji : j = i
    · subst j
      rw [Function.update_self,Function.update_self,Nat.sub_add_cancel (eq r hr)]
    · rw [Function.update_of_ne ji,Function.update_of_ne ji]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N a m n r : ℕ}

/-- Coefficients of (X + l + 1/2) falling n, centered at the shifted grid. -/
def fl (l : ℕ) : ℕ → ℕ → ℚ
  | 0,k => if k = 0 then 1 else 0
  | n+1,k => ((l:ℚ)+1/2-n)*fl l n k + if k=0 then 0 else fl l n (k-1)

def layer (l : ℕ) (b : Labels l) : Frame l := fun i => fl l (b i)

lemma fl_zero (l : ℕ) (h : n < r) : fl l n r = 0 := by
  induction n generalizing r with
  | zero => rw [fl,if_neg (by omega)]
  | succ n ih =>
    rw [fl,ih (by omega),if_neg (by omega),ih (by omega),mul_zero,add_zero]

lemma fl_top (l n : ℕ) : fl l n n = 1 := by
  induction n with
  | zero => simp [fl]
  | succ n ih =>
    rw [fl,fl_zero l (by omega),if_neg (by omega),Nat.add_sub_cancel,ih,mul_zero,zero_add]

def second (l n : ℕ) : ℚ := (n:ℚ)*(2*((l:ℚ)+1)-n)/2

def third (l n : ℕ) : ℚ :=
  (n:ℚ)*((n:ℚ)-1)*((2*((l:ℚ)+1)-n)^2/8-((n:ℚ)+1)/24)

lemma fl_second (l n : ℕ) : fl l (n+1) n = second l (n+1) := by
  induction n with
  | zero =>
    rw [fl,fl_top,if_pos rfl,second]
    push_cast
    ring
  | succ n ih =>
    rw [fl,fl_top,if_neg (by omega),Nat.add_sub_cancel,ih]
    unfold second
    push_cast
    ring

lemma fl_third (l n : ℕ) : fl l (n+2) n = third l (n+2) := by
  induction n with
  | zero =>
    rw [fl,fl_second,if_pos rfl]
    unfold second third
    push_cast
    ring
  | succ n ih =>
    rw [fl,fl_second,if_neg (by omega),Nat.add_sub_cancel,ih]
    unfold second third
    push_cast
    ring

def v (l a n : ℕ) : ℚ := (a:ℚ)*((l:ℚ)+1-n-(a:ℚ)/2)
def w (l a n : ℕ) : ℚ := (a:ℚ)*((a:ℚ)+1)/2*((l:ℚ)+1-n-(a:ℚ)/2)*
  ((l:ℚ)+2-n-(a:ℚ)/2) - (a:ℚ)*((a:ℚ)^2-1)/24

lemma fl_strike (l a n r : ℕ) (hr : n ≤ r+2) :
    fl l (n+a) (r+a) = fl l n r +
      (if 0 < n then v l a n * fl l (n-1) r else 0) +
      (if 1 < n then w l a n * fl l (n-2) r else 0) := by
  by_cases gt : n < r
  · rw [fl_zero l (by omega),fl_zero l gt,fl_zero l (by omega : n-1 < r),
      fl_zero l (by omega : n-2 < r)]
    simp
  by_cases e : n = r
  · subst n
    rw [fl_top,fl_top]
    by_cases z : r = 0
    · simp [z]
    simp [fl_zero l (show r-1 < r by omega),fl_zero l (show r-2 < r by omega)]
  by_cases e1 : n = r+1
  · rw [e1,show r+1+a=r+a+1 by omega,fl_second,fl_second,if_pos (by omega),
      Nat.add_sub_cancel,fl_top]
    split
    · rw [fl_zero l (by omega)]
      unfold second v
      push_cast
      ring
    · unfold second v
      push_cast
      ring
  rw [show n=r+2 by omega,show r+2+a=r+a+2 by omega,fl_third,fl_third,
    if_pos (by omega),if_pos (by omega),show r+2-1=r+1 by omega,Nat.add_sub_cancel,
    fl_second,fl_top]
  unfold v w second third
  push_cast
  ring

lemma layer_bound (b : Labels l) : frameBound (layer l b) b :=
  fun _ _ h => fl_zero l h

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s a k : ℕ}

def tall (N : ℕ) (F : Labels l → ℚ) (b : Labels l) := foldRows N (layer l b) F

lemma mass_set (W : Frame l) (i : Fin (l+1)) (f : ℕ → ℚ) (b : Labels l) :
    mass (Function.update W i f) b = f (b i) * ∏ j ∈ univ.erase i, W j (b j) := by
  unfold mass
  rw [←mul_prod_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun _ hj =>
    congrFun (Function.update_of_ne (mem_erase.mp hj).1 _ _) _)

lemma layer_set (b : Labels l) (i : Fin (l+1)) (n : ℕ) :
    layer l (Function.update b i n) = Function.update (layer l b) i (fl l n) := by
  funext j
  by_cases ji : j = i
  · subst j; simp [layer]
  · simp [layer,ji]

lemma mass_off (b : Labels l) (i : Fin (l+1)) (n : ℕ) (r : Labels l)
    (hr : r i+n+2 < b i) (z : wt b ≤ wt (ground l)+s+n+2)
    (hz : wt (ground l)+s ≤ wt r) :
    ∏ j ∈ univ.erase i, layer l b j (r j) = 0 := by
  by_contra bad
  have q : ∑ j ∈ univ.erase i, r j ≤ ∑ j ∈ univ.erase i, b j := by
    refine sum_le_sum fun j hj => ?_
    by_contra! lt
    exact bad (prod_eq_zero hj (layer_bound b j (r j) lt))
  unfold wt at *
  rw [←add_sum_erase univ b (mem_univ i)] at z
  rw [←add_sum_erase univ r (mem_univ i)] at hz
  omega

/-- First two corrections when a single ordinary-power lowering acts on a falling row. -/
theorem tall_move (F : Labels l → ℚ) (d : depth s F) (b : Labels l)
    (bound : wt b ≤ N) (i : Fin (l+1)) (ha : 0 < a) (size : wt b ≤ wt (ground l)+s+a+2) :
    tall N (moveTerm (a-1,i) F) b =
      (if a ≤ b i then tall N F (Function.update b i (b i-a)) else 0) +
      (if a+1 ≤ b i then v l a (b i-a) * tall N F (Function.update b i (b i-(a+1))) else 0) +
      (if a+2 ≤ b i then w l a (b i-a) * tall N F (Function.update b i (b i-(a+2))) else 0) := by
  unfold tall
  rw [fold_move (layer_bound b) bound]
  simp only [foldRows,shiftFrame,layer_set,Nat.sub_add_cancel ha]
  simp only [mul_sum, ite_sum_zero]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [mass_set]
  by_cases zr : wt r < wt (ground l)+s
  · simp [d _ zr]
  by_cases ok : a ≤ b i
  · rw [if_pos ok]
    by_cases e : b i-a ≤ r i+2
    · have t := fl_strike l a (b i-a) (r i) e
      rw [Nat.sub_add_cancel ok] at t
      change fl l (b i) (r i+a) * _ * _ = _
      rw [t, show b i-(a+1)=b i-a-1 by omega,show b i-(a+2)=b i-a-2 by omega]
      split_ifs <;> first | omega | ring
    · have half : ∏ j ∈ univ.erase i, layer l b j (r j) = 0 :=
        mass_off b i a r (by omega) size (by omega)
      simp [half]
  · have bad : layer l b i (r i+a) = 0 := fl_zero l (by omega)
    simp only [bad,if_neg ok,if_neg (show ¬ a+1 ≤ b i by omega),
      if_neg (show ¬ a+2 ≤ b i by omega),zero_mul,add_zero]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s a k : ℕ}

def snip (a : ℕ) (F : Labels l → ℚ) (b : Labels l) : ℚ :=
  ∑ i, moveTerm (a-1,i) F b

def sink (a : ℕ) (f : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) : ℚ :=
  ∑ i, if a ≤ b i then f (b i-a) * F (Function.update b i (b i-a)) else 0

def firstDrift (l a : ℕ) := fun n => v l a (n+1)
def secondDrift (l a : ℕ) := fun n => w l a (n+2)

def lead (a : ℕ) (F : Labels l → ℚ) := sink a (fun _ => 1) F
def firstFall (a : ℕ) (F : Labels l → ℚ) := sink (a+1) (firstDrift l a) F
def secondFall (a : ℕ) (F : Labels l → ℚ) := sink (a+2) (secondDrift l a) F
def strike (a : ℕ) (F : Labels l → ℚ) := lead a F + firstFall a F + secondFall a F

lemma snip_op (p : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    op N p F b = ∑ j ∈ range N, p (j+1) * snip (j+1) F b := by
  rw [op,sum_product]
  simp only [snip,Nat.add_sub_cancel,mul_sum]

lemma snip_eq (ha : 0 < a) (F : Labels l → ℚ) :
    snip a F = lead a F := by
  funext b
  refine sum_congr rfl fun i _ => ?_
  simp only [moveTerm,fall,Nat.sub_add_cancel ha,one_mul]
  split_ifs <;> first | rfl | omega

lemma sink_add (a : ℕ) (f : ℕ → ℚ) (F G : Labels l → ℚ) :
    sink a f (F+G) = sink a f F + sink a f G := by
  funext b
  rw [Pi.add_apply,sink,sink,sink,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply,mul_add];split <;> simp

lemma sink_shifts (a : ℕ) (f : ℕ → ℚ) (F : Labels l → ℚ) (d : depth s F) :
    depth (s+a) (sink a f F) := by
  intro b hb
  refine sum_eq_zero fun i _ => ?_
  split
  next h =>
    have e := wt_set b i (b i-a)
    rw [d _ (by omega),mul_zero]
  next => rfl

lemma snip_shifts (ha : 0 < a) (F : Labels l → ℚ) (d : depth s F) :
    depth (s+a) (snip a F) := by
  rw [snip_eq ha]; exact sink_shifts _ _ _ d

lemma tall_shifts (F : Labels l → ℚ) (d : depth s F) :
    depth s (tall N F) := by
  intro b hb
  refine sum_eq_zero fun r _ => ?_
  by_cases z : mass (layer l b) r = 0
  · exact mul_eq_zero_of_left z _
  · exact mul_eq_zero_of_right _ (d r ((mass_bound (layer_bound b) z).trans_lt hb))

lemma sink_congr {a : ℕ} {f : ℕ → ℚ} {F G : Labels l → ℚ}
    {b : Labels l} (h : ∀ c, wt c + a = wt b → F c = G c) :
    sink a f F b = sink a f G b := by
  refine sum_congr rfl fun i _ => ?_
  have e := wt_set b i (b i-a)
  split
  · rw [h _ (by omega)]
  · rfl

lemma tall_snip (F : Labels l → ℚ) (d : depth s F) {b : Labels l}
    (bound : wt b ≤ N) (ha : 0 < a) (size : wt b ≤ wt (ground l)+s+a+2) :
    tall N (snip a F) b = strike a (tall N F) b := by
  trans ∑ i, tall N (moveTerm (a-1,i) F) b
  · simp only [tall,foldRows,snip,mul_sum]
    rw [sum_comm]
  · simp only [strike,lead,firstFall,secondFall,sink,Pi.add_apply]
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [tall_move F d b bound i ha size]
    simp only [one_mul,firstDrift,secondDrift]
    split_ifs <;> first | omega | rfl |
      rw [show b i-(a+1)+1=b i-a by omega,show b i-(a+2)+2=b i-a by omega] |
      rw [show b i-(a+1)+1=b i-a by omega]

lemma tall_double (F : Labels l → ℚ) (d : depth s F) {b : Labels l}
    (bound : wt b ≤ N) (ha : 0 < a) (hk : 0 < k)
    (size : wt b ≤ wt (ground l)+s+a+k+2) :
    tall N (snip a (snip k F)) b = strike a (strike k (tall N F)) b := by
  rw [tall_snip _ (snip_shifts hk F d) bound ha (by omega)]
  have e (c : Labels l) (w : wt c + a ≤ wt b) :
      tall N (snip k F) c = strike k (tall N F) c :=
    tall_snip F d (by omega) hk (by omega)
  simp only [strike,Pi.add_apply,lead,firstFall,secondFall]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals exact sink_congr fun c w => e c (by omega)

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N s a k : ℕ}

def centered (x : Labels l) : Point l where
  pt i := (x i:ℚ)-l-1/2
  amp := ∏ i, hit (x i) 0

lemma eval_fl (x l n : ℕ) :
    hit x 0 * (∑ i ∈ range (n+1), fl l n i * ((x:ℚ)-l-1/2)^i) = hit x n := by
  let t := (x:ℚ)-l-1/2
  induction n with
  | zero => simp [fl]
  | succ n ih =>
    have e :
        (∑ i ∈ range (n+1+1), fl l (n+1) i * t^i) =
          ((x:ℚ)-n)*(∑ i ∈ range (n+1), fl l n i*t^i) := by
      simp only [fl,add_mul,mul_assoc,sum_add_distrib]
      rw [sum_range_succ (fun i => ((l:ℚ)+1/2-n)*(fl l n i*t^i)) (n+1),
        fl_zero l (show n < n+1 by omega),zero_mul,mul_zero,add_zero,←mul_sum,
        sum_range_succ' (fun i => (if i=0 then 0 else fl l n (i-1))*t^i) (n+1)]
      simp [pow_succ, ←mul_assoc, ←sum_mul]
      unfold t
      ring
    change hit x 0 * (∑ i ∈ range (n+1+1), fl l (n+1) i*t^i) = _
    rw [e,mul_left_comm,hit_raise,←ih]

lemma eval_fl_long (x l n : ℕ) (size : n ≤ N) :
    hit x 0 * (∑ i ∈ range (N+1), fl l n i * ((x:ℚ)-l-1/2)^i) = hit x n := by
  rw [←eval_fl x l n]
  apply congrArg (hit x 0 * ·)
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ size)) fun i _ hi => ?_
  rw [fl_zero l (by have := mt mem_range.mpr hi;omega),zero_mul]

theorem tall_normal (x b : Labels l) (size : wt b ≤ N) :
    tall N (normal (centered x)) b = minor x b := by
  have h : tall N (normal (centered x)) b =
      (centered x).amp * foldRows N (layer l b) (pure (centered x).pt) := by
    rw [tall,foldRows,foldRows,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [h,fold_pure,minor,alt,Matrix.det_apply',Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  apply congrArg (_ * ·)
  change ((∏ i, hit (x i) 0) * _) = _
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have nz : b (σ i) ≤ wt b := single_le_sum (f:=b) (by intros;omega) (mem_univ _)
  exact eval_fl_long _ _ _ (nz.trans size)

end YoungAlternant
namespace YoungAlternant

open Finset Matrix
variable {l m a n : ℕ}

def phase (z : ℚ) : ℚ := z / |z|
def wedge (b : Labels l) : ℚ :=
  phase (vandermonde (fun i => -(b i:ℚ))).det

lemma phase_of_lt {x y : ℕ} (e : x < y) : phase ((y:ℚ)-x) = 1 := by
  have h : (0:ℚ) < y-(x:ℚ) := sub_pos.mpr (by exact_mod_cast e)
  rw [phase,abs_of_pos h,div_self h.ne']

lemma phase_neg (z : ℚ) : phase (-z) = -phase z := by rw [phase,phase,abs_neg,neg_div]

lemma wedge_prod (b : Labels l) :
    wedge b = ∏ i : Fin (l+1), ∏ j ∈ Ioi i, phase ((b i:ℚ)-b j) := by
  simp only [wedge,phase,det_vandermonde,neg_sub_neg,abs_prod,prod_div_distrib]

lemma wedge_ordered {b : Labels l} (h : StrictAnti b) : wedge b = 1 := by
  rw [wedge_prod]
  exact prod_eq_one fun i _ => prod_eq_one fun j hj => phase_of_lt (h (mem_Ioi.mp hj))

lemma wedge_bad {b : Labels l} (h : ¬ Function.Injective b) : wedge b = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  have z : (vandermonde (fun i => -(b i:ℚ))).det = 0 := by
    apply Matrix.det_zero_of_row_eq ne
    funext r
    simp only [vandermonde_apply,eq]
  rw [wedge,z,phase,zero_div]

lemma wedge_motion (σ : Equiv.Perm (Fin (l+1))) (b : Labels l) :
    wedge (b ∘ σ) = ((Equiv.Perm.sign σ:ℤ):ℚ) * wedge b := by
  have h :
      (vandermonde (fun i => -((b ∘ σ) i:ℚ))).det =
        ((Equiv.Perm.sign σ:ℤ):ℚ) * (vandermonde (fun i => -(b i:ℚ))).det :=
    Matrix.det_permute σ (vandermonde (fun i => -(b i:ℚ)))
  rw [wedge,wedge,h]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with p|p
  · simp [p]
  · simp [p,phase_neg]

def raw (l m : ℕ) : Finset (Labels l) :=
  (Fintype.piFinset fun _ : Fin (l+1) => range (m+1)).filter (fun b => wt b = m)

lemma mem_raw (b : Labels l) : b ∈ raw l m ↔ wt b = m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_,h⟩
  have : b i ≤ wt b := single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma wt_perm (b : Labels l) (σ : Equiv.Perm (Fin (l+1))) : wt (b ∘ σ) = wt b :=
  Equiv.sum_comp σ b

lemma range_perm (b : Labels l) (σ : Equiv.Perm (Fin (l+1))) :
    Set.range (b ∘ σ) = Set.range b := by
  ext n
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨σ i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨σ.symm i,by simp⟩

lemma sorted_unique {b c : Labels l} (hb : StrictAnti b) (hc : StrictAnti c)
    (σ τ : Equiv.Perm (Fin (l+1))) (e : b ∘ σ = c ∘ τ) : b = c ∧ σ = τ := by
  have r : Set.range b = Set.range c := by rw [←range_perm b σ,e,range_perm]
  have st (v : Labels l) (h : StrictAnti v) : StrictMono (v ∘ Fin.revPerm) := by
    intro i j ij
    exact h (Fin.rev_lt_rev.mpr ij)
  have eq := ((st b hb).range_inj (st c hc)).mp
    (by rw [range_perm,range_perm,r])
  have q : b = c := Fin.revPerm.surjective.injective_comp_right eq
  subst c
  refine ⟨rfl, Equiv.ext fun i => ?_⟩
  exact hb.injective (congrFun e i)

lemma sort_exists {b : Labels l} (hb : Function.Injective b) :
    ∃ (c : Labels l) (σ : Equiv.Perm (Fin (l+1))), StrictAnti c ∧ c ∘ σ = b := by
  let S := univ.image b
  have sc : S.card = l+1 := by
    unfold S
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_fin]
  let c : Labels l := fun i => S.orderEmbOfFin sc (Fin.rev i)
  have st : StrictAnti c := fun _ _ h =>
    (S.orderEmbOfFin sc).strictMono (Fin.rev_lt_rev.mpr h)
  have eq : univ.image c = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact orderEmbOfFin_mem _ _ _
    · rw [sc,card_image_of_injective _ st.injective,card_univ,Fintype.card_fin]
  have ex (i : Fin (l+1)) : ∃ j, c j = b i := by
    have h : b i ∈ S := mem_image_of_mem b (mem_univ _)
    rw [←eq] at h
    obtain ⟨j,_,eqj⟩ := mem_image.mp h
    exact ⟨j,eqj⟩
  choose f hf using ex
  have inj : Function.Injective f := fun i j e => hb (by rw [←hf i,e,hf])
  let σ := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨inj,rfl⟩)
  exact ⟨c,σ,st,funext hf⟩

def dot (m : ℕ) (F G : Labels l → ℚ) :=
  ∑ b ∈ raw l m, F b * G b

theorem dot_alt (K : ℕ → Fin (l+1) → ℚ) :
    dot (wt (ground l)+m) wedge (alt K) =
      ((l+1).factorial:ℚ) * (∑ b ∈ states l m, alt K b) := by
  let S : Finset (Labels l × Equiv.Perm (Fin (l+1))) := (states l m) ×ˢ univ
  let T := (raw l (wt (ground l)+m)).filter Function.Injective
  have left : dot (wt (ground l)+m) wedge (alt K) = ∑ b ∈ T, wedge b * alt K b := by
    symm
    exact sum_subset (filter_subset _ _) fun b hb hn =>
      mul_eq_zero_of_left (wedge_bad (fun inj => hn (mem_filter.mpr ⟨hb,inj⟩))) _
  have right : (∑ p ∈ S, alt K p.1) =
      ((l+1).factorial:ℚ) * (∑ b ∈ states l m, alt K b) := by
    unfold S
    rw [sum_product]
    simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  rw [left,←right]
  symm
  refine sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨st,w⟩ := (mem_states _).mp (mem_product.mp hp).1
    exact mem_filter.mpr ⟨(mem_raw _).mpr ((wt_perm _ _).trans w),st.injective.comp p.2.injective⟩
  · intro p hp q hq e
    have stp := ((mem_states _).mp (mem_product.mp hp).1).1
    have stq := ((mem_states _).mp (mem_product.mp hq).1).1
    exact Prod.ext (sorted_unique stp stq _ _ e).1 (sorted_unique stp stq _ _ e).2
  · intro b hb
    obtain ⟨r,inj⟩ := mem_filter.mp hb
    obtain ⟨c,σ,h,e⟩ := sort_exists inj
    have w : wt c = wt (ground l)+m := by rw [←wt_perm c σ,e,(mem_raw _).mp r]
    exact ⟨(c,σ),mem_product.mpr ⟨(mem_states _).mpr ⟨h,w⟩,mem_univ _⟩,e⟩
  · rintro ⟨b,σ⟩ hp
    have st := ((mem_states _).mp (mem_product.mp hp).1).1
    have e : alt K (b ∘ σ) = ((Equiv.Perm.sign σ:ℤ):ℚ) * alt K b :=
      Matrix.det_permute σ (Matrix.of fun i j => K (b i) j)
    change alt K b = wedge (b ∘ σ) * alt K (b ∘ σ)
    rw [wedge_motion,wedge_ordered st,e]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with z|z <;> simp [z]

end YoungAlternant
namespace YoungAlternant

open Finset Matrix
variable {l m a n : ℕ}

def fly (a : ℕ) (f : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) : ℚ :=
  ∑ i, f (b i) * F (place b i a)

lemma dot_sink (a m : ℕ) (f : ℕ → ℚ) (F H : Labels l → ℚ) :
    dot (m+a) H (sink a f F) = dot m (fly a f H) F := by
  unfold dot sink fly
  simp only [mul_sum,sum_mul,mul_ite,mul_zero]
  rw [sum_comm, sum_comm (s:=raw l m)]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter]
  symm
  refine sum_bij (fun b _ => place b i a) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_filter,mem_raw,place,Function.update_self]
    have w := (mem_raw _).mp hb
    have := wt_set b i (b i + a)
    omega
  · intro b hb c hc eq
    have k : b i = c i := by
      have e := congrFun eq i
      simpa [place] using e
    funext j
    by_cases q : j = i
    · exact q ▸ k
    simpa [place,q] using congrFun eq j
  · intro b hb
    obtain ⟨w,g⟩ := mem_filter.mp hb
    refine ⟨Function.update b i (b i-a), (mem_raw _).mpr ?_, ?_⟩
    · have := wt_set b i (b i-a)
      rw [mem_raw] at w
      omega
    · simp [place,Nat.sub_add_cancel g]
  · intro b hb
    simp only [place,Function.update_self,Nat.add_sub_cancel,Function.update_idem,
      Function.update_eq_self]
    ring

def AntiForm (F : Labels l → ℚ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (l+1))) (b : Labels l),
    F (b ∘ σ) = ((Equiv.Perm.sign σ:ℤ):ℚ) * F b

lemma AntiForm.vanish {F : Labels l → ℚ} (hF : AntiForm F)
    (b : Labels l) (hb : ¬ Function.Injective b) : F b = 0 := by
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨i,j,e,ne⟩ := hb
  have q : b ∘ Equiv.swap i j = b := by
    funext k
    by_cases h : k = i
    · subst k; simp [e]
    by_cases h' : k = j
    · subst k; simp [e]
    simp [Equiv.swap_apply_of_ne_of_ne h h']
  have g := hF (Equiv.swap i j) b
  rw [q, Equiv.Perm.sign_swap ne] at g
  norm_num at g
  linear_combination g/2

lemma AntiForm.low {F : Labels l → ℚ} (hF : AntiForm F) : depth 0 F := by
  intro b hb
  exact hF.vanish b (fun h => by
    have := (low_injective h (by omega)).1
    omega)

lemma update_perm (b : Labels l) (σ : Equiv.Perm (Fin (l+1))) (i : Fin (l+1)) (v : ℕ) :
    Function.update (b ∘ σ) i v = Function.update b (σ i) v ∘ σ := by
  funext j
  by_cases e : j = i
  · simp [e]
  simp [Function.update_of_ne e, Function.update_of_ne (σ.injective.ne e)]

lemma AntiForm.fly {F : Labels l → ℚ} (hF : AntiForm F) (a : ℕ) (f : ℕ → ℚ) :
    AntiForm (YoungAlternant.fly a f F) := by
  intro σ b
  unfold YoungAlternant.fly
  rw [←Equiv.sum_comp σ (fun i => f (b i) * F (place b i a)),mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [place,place, update_perm,hF σ,Function.comp_apply]
    ring

lemma AntiForm.sink {F : Labels l → ℚ} (hF : AntiForm F) (a : ℕ) (f : ℕ → ℚ) :
    AntiForm (YoungAlternant.sink a f F) := by
  intro σ b
  unfold YoungAlternant.sink
  conv_rhs => rw [←Equiv.sum_comp σ,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [update_perm,hF σ,Function.comp_apply]
  split <;> ring

lemma wedge_anti : AntiForm (l:=l) wedge := wedge_motion

end YoungAlternant
namespace YoungAlternant

open Finset Matrix
variable {l m a n : ℕ}

def crossFactor (x y t : ℕ) : ℚ :=
  (if t = y then 0 else 1) * (if t ∈ Ioo (min x y) (max x y) then -1 else 1)

lemma cross_left {x t : ℕ} (h : x ≠ t) (y : ℕ) :
    phase ((y:ℚ)-t) = phase ((x:ℚ)-t) * crossFactor x y t := by
  have neg {u v : ℕ} (e : u < v) : phase ((u:ℚ)-v) = -1 := by
    rw [←neg_sub,phase_neg,phase_of_lt e]
  rcases lt_trichotomy y t with q|q|q
  · rw [neg q]
    rcases lt_or_gt_of_ne h with r|r
    · simp only [neg r,crossFactor,mem_Ioo]
      split_ifs <;> norm_num <;> omega
    · simp only [phase_of_lt r,crossFactor,mem_Ioo]
      split_ifs <;> norm_num <;> omega
  · subst y
    simp [phase,crossFactor]
  · rw [phase_of_lt q]
    rcases lt_or_gt_of_ne h with r|r
    · simp only [neg r,crossFactor,mem_Ioo]
      split_ifs <;> norm_num <;> omega
    · simp only [phase_of_lt r,crossFactor,mem_Ioo]
      split_ifs <;> norm_num <;> omega

lemma cross_right {x t : ℕ} (h : x ≠ t) (y : ℕ) :
    phase ((t:ℚ)-y) = phase ((t:ℚ)-x) * crossFactor x y t := by
  rw [←neg_sub,phase_neg,cross_left h,←neg_sub (x:ℚ),phase_neg,neg_mul]

lemma product_cut (f : Fin (l+1) → ℚ) (i : Fin (l+1)) (hi : f i = 1) :
    (∏ j : Fin (l+1), ∏ k ∈ Ioi j,
      ((if j = i then f k else 1) * (if k = i then f j else 1))) =
      ∏ j, f j := by
  simp only [prod_mul_distrib]
  have q (j : Fin (l+1)) :
      (∏ k ∈ Ioi j, if j = i then f k else 1) =
        if j = i then ∏ k ∈ Ioi j, f k else 1 := by
    by_cases e : j = i <;> simp [e]
  simp only [q,prod_ite_eq' univ i (fun j => ∏ k ∈ Ioi j, f k),mem_univ,
    if_true]
  have t : (∏ j : Fin (l+1), ∏ k ∈ Ioi j, if k = i then f j else 1) =
      ∏ j, if j < i then f j else 1 := by
    refine prod_congr rfl fun j _ => ?_
    simp only [prod_ite_eq' (Ioi j) i (fun _ => f j),mem_Ioi]
  rw [t,←prod_filter]
  have e : (univ.filter (· < i)) = Iio i := by ext; simp
  rw [e,←prod_mul_prod_compl (Ioi i) f]
  congr 1
  have r : (Ioi i)ᶜ = insert i (Iio i) := by
    ext j
    simp only [mem_compl,mem_Ioi,mem_insert,mem_Iio]
    omega
  rw [r,prod_insert (by simp),hi,one_mul]

lemma cross_prod {b : Labels l} (hb : Function.Injective b) (i : Fin (l+1)) (y : ℕ)
    (ne : b i ≠ y) :
    wedge (Function.update b i y) =
      wedge b * ∏ t ∈ univ.image b, crossFactor (b i) y t := by
  have e : crossFactor (b i) y (b i) = 1 := by
    simp only [crossFactor,mem_Ioo,if_neg ne]
    rw [if_neg (by omega),mul_one]
  rw [wedge_prod,wedge_prod,prod_image hb.injOn,
      ←product_cut (fun j => crossFactor (b i) y (b j)) i e,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have jk := (mem_Ioi.mp hk).ne
  by_cases u : j = i
  · subst j
    simpa [jk.symm] using cross_left (hb.ne jk) y
  by_cases v : k = i
  · subst k
    simpa [u] using cross_right (hb.ne jk.symm) y
  simp [u,v]

def turn (S : Finset ℕ) (x : ℕ) : ℚ := if x ∈ S then -1 else 1

lemma cross_interval (S : Finset ℕ) (x y : ℕ) :
    (∏ t ∈ S, crossFactor x y t) =
    (if y ∈ S then 0 else 1) * ∏ u ∈ Ioo (min x y) (max x y), turn S u := by
  unfold crossFactor turn
  rw [prod_mul_distrib,prod_ite_eq' S y (fun _ => (0:ℚ)),←prod_filter,←prod_filter]
  congr 2
  ext t
  simp [and_comm]

theorem wedge_shift {b : Labels l} (hb : Function.Injective b) (i : Fin (l+1)) (y : ℕ)
    (ne : b i ≠ y) :
    wedge (Function.update b i y) = wedge b *
      ((if y ∈ univ.image b then 0 else 1) *
        ∏ u ∈ Ioo (min (b i) y) (max (b i) y), turn (univ.image b) u) := by
  rw [cross_prod hb i y ne,cross_interval]

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l m a n : ℕ}

def window (a : ℕ) (S : Finset ℕ) (x : ℕ) := ∏ u ∈ Ico x (x+a), turn S u

def flux (a : ℕ) (S : Finset ℕ) (x : ℕ) :=
  (if x+a ∈ S then 0 else 1) * ∏ u ∈ Ioo x (x+a), turn S u

def rflux (a : ℕ) (S : Finset ℕ) (x : ℕ) :=
  (if x ∈ S then 0 else 1) * ∏ u ∈ Ioo x (x+a), turn S u

lemma window_delta (ha : 0 < a) (S : Finset ℕ) (x : ℕ) :
    (if x ∈ S then flux a S x else 0) - (if x+a ∈ S then rflux a S x else 0) =
    (window a S (x+1)-window a S x)/2 := by
  have e : Ioo x (x+a) = Ico (x+1) (x+a) := by
    ext t
    simp only [mem_Ioo,mem_Ico]
    omega
  unfold flux rflux window
  rw [e,show x+1+a=x+a+1 by omega,prod_Ico_succ_top (by omega),
    prod_eq_prod_Ico_succ_bot (show x < x+a by omega)]
  unfold turn
  by_cases h : x ∈ S <;> by_cases g : x+a ∈ S <;> simp [h,g]
  ring

lemma flux_eval {b : Labels l} (hb : Function.Injective b) (ha : 0 < a)
    (bound : ∀ i, b i < m) (f : ℕ → ℚ) :
    fly a f wedge b =
    wedge b * ∑ x ∈ range m, f x * (if x ∈ univ.image b then flux a (univ.image b) x else 0) := by
  let S := univ.image b
  have h : S ⊆ range m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bound i)
  let g := fun x => f x * (if x ∈ S then flux a S x else 0)
  have q : ∑ x ∈ S, g x = ∑ x ∈ range m, g x :=
    sum_subset h (fun x _ hn => by simp [g,hn])
  change _ = wedge b * ∑ x ∈ range m, g x
  rw [←q,sum_image hb.injOn,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : b i ∈ S := mem_image_of_mem b (mem_univ i)
  rw [place,wedge_shift hb i (b i+a) (by omega), min_eq_left (by omega),max_eq_right (by omega)]
  simp only [g,if_pos hi,flux]
  unfold S
  ring

lemma rflux_eval {b : Labels l} (hb : Function.Injective b) (ha : 0 < a)
    (bound : ∀ i, b i < m) (f : ℕ → ℚ) :
    sink a f wedge b =
    wedge b * ∑ x ∈ range m, f x * (if x+a ∈ univ.image b then rflux a (univ.image b) x else 0) := by
  let S := univ.image b
  have h : S ⊆ range m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bound i)
  let g := fun x => f x * (if x+a ∈ S then rflux a S x else 0)
  have q : ∑ x ∈ S with a ≤ x, g (x-a) = ∑ x ∈ range m, g x := by
    have aux : ∑ x ∈ range m with x+a ∈ S, g x = ∑ x ∈ range m, g x :=
      sum_subset (filter_subset _ _) fun x hx hn => by
        have g' : x+a ∉ S := fun z => hn (mem_filter.mpr ⟨hx,z⟩)
        simp [g,g']
    rw [←aux]
    refine sum_bij (fun x _ => x-a) ?_ ?_ ?_ (by intros; rfl)
    · intro x hx
      obtain ⟨xx,ax⟩ := mem_filter.mp hx
      have xm := mem_range.mp (h xx)
      rw [mem_filter,mem_range,Nat.sub_add_cancel ax]
      exact ⟨by omega,xx⟩
    · intro x hx y hy eq
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    · intro x hx
      exact ⟨x+a,mem_filter.mpr ⟨(mem_filter.mp hx).2,by omega⟩,Nat.add_sub_cancel _ _⟩
  change _ = wedge b * ∑ x ∈ range m, g x
  rw [←q,sum_filter,sum_image hb.injOn,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : a ≤ b i
  · have hi : (b i-a)+a ∈ S := by
      rw [Nat.sub_add_cancel e]
      exact mem_image_of_mem b (mem_univ i)
    rw [if_pos e,if_pos e,wedge_shift hb i (b i-a) (by omega),
      min_eq_right (by omega),max_eq_left (by omega)]
    simp only [g,if_pos hi,rflux]
    unfold S
    rw [Nat.sub_add_cancel e]
    ring
  · simp [e]

theorem wedge_flux {b : Labels l} (ha : 0 < a) (bound : ∀ i, b i < m) (f : ℕ → ℚ) :
    fly a f wedge b - sink a f wedge b =
    wedge b * ∑ x ∈ range m, f x *
      ((window a (univ.image b) (x+1)-window a (univ.image b) x)/2) := by
  by_cases hb : Function.Injective b
  · rw [flux_eval hb ha bound,rflux_eval hb ha bound,←mul_sub,←sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [←mul_sub,window_delta ha]
  · rw [(wedge_anti.fly a f).vanish b hb,(wedge_anti.sink a f).vanish b hb,
      wedge_bad hb,zero_mul,sub_zero]

end YoungAlternant
namespace YoungAlternant

open Finset
variable {l m a n : ℕ}

lemma bottom_member {b : Labels l} (hb : Function.Injective b)
    (h : wt b + n ≤ wt (ground l) + l) : n ∈ univ.image b := by
  by_contra bad
  have hne : n ∉ Set.range b := by
    rintro ⟨i,rfl⟩
    exact bad (mem_image_of_mem b (mem_univ _))
  let c : Labels (l+1) := Fin.cons n b
  have inj : Function.Injective c := Fin.cons_injective_iff.mpr ⟨hne,hb⟩
  have w : wt c = n + wt b := by
    simp [wt,c,Fin.sum_univ_succ]
  have wg : wt (ground (l+1)) = wt (ground l)+l+1 := by
    have e : ((wt (ground (l+1))):ℚ) = wt (ground l)+(l:ℚ)+1 := by
      have e₁ := ground_twice (l+1)
      push_cast at e₁
      linear_combination e₁/2 - (ground_twice l)/2
    exact_mod_cast e
  have := (low_injective inj (by omega)).1
  omega

lemma sink_below (a : ℕ) (f : ℕ → ℚ) {F : Labels l → ℚ} (hF : AntiForm F)
    {b : Labels l} (size : wt b < wt (ground l)+a) : sink a f F b = 0 :=
  sink_shifts a f F hF.low b (by omega)

lemma window_far {S : Finset ℕ} (bound : ∀ i ∈ S, i < m) (a : ℕ) :
    window a S m = 1 := by
  refine prod_eq_one fun i hi => ?_
  exact if_neg (fun h => (bound i h).not_ge (mem_Ico.mp hi).1)

lemma window_full {S : Finset ℕ} (bound : ∀ i < a, i ∈ S) :
    window a S 0 = (-1 : ℚ)^a := by
  unfold window
  rw [zero_add,prod_congr rfl (f:=turn S) (g:=fun _ => (-1:ℚ)) (fun i hi =>
    if_pos (bound i (mem_Ico.mp hi).2)),prod_const,Nat.card_Ico,Nat.sub_zero]

def ascend (a : ℕ) (H : Labels l → ℚ) := fly a (fun _ => 1) H

lemma wedge_current (a : ℕ) (ha : 0 < a) {b : Labels l}
    (h : wt b + a ≤ wt (ground l) + l + 1) :
    ascend a wedge b = lead a wedge b + wedge b * ((1-(-1:ℚ)^a)/2) := by
  by_cases hb : Function.Injective b
  · have bound (i : Fin (l+1)) : b i < wt b+1 :=
      Nat.lt_succ_of_le (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ _))
    have f : ∀ i ∈ univ.image b, i < wt b+1 := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact bound j
    have full : ∀ i < a, i ∈ univ.image b := fun i hi => bottom_member hb (by omega)
    have e := wedge_flux ha bound (fun _ => 1)
    simp only [one_mul,div_eq_mul_inv,←sum_mul,sum_range_sub,window_far f,window_full full] at e
    unfold ascend lead
    linear_combination e
  · rw [ascend,lead,(wedge_anti.fly _ _).vanish b hb,(wedge_anti.sink _ _).vanish b hb,
      wedge_bad hb,zero_mul,add_zero]

lemma rise_even {a : ℕ} (ha : 0 < a) (ea : Even a) {b : Labels l}
    (h : wt b + a ≤ wt (ground l) + l + 1) :
    ascend a wedge b = lead a wedge b := by
  rw [wedge_current a ha h,ea.neg_one_pow]
  ring

lemma rise_odd {a : ℕ} (ha : 0 < a) (ea : Odd a) {b : Labels l}
    (h : wt b + a ≤ wt (ground l) + l + 1) (w : wt b < wt (ground l)+a) :
    ascend a wedge b = wedge b := by
  rw [wedge_current a ha h,ea.neg_one_pow,lead,sink_below _ _ wedge_anti w]
  ring

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k : ℕ}

lemma fly_congr {b : Labels l} {F G : Labels l → ℚ} (f : ℕ → ℚ)
    (h : ∀ c, wt c = wt b+a → F c = G c) :
    fly a f F b = fly a f G b := by
  refine sum_congr rfl fun i _ => ?_
  have g : wt (place b i a) = wt b + a := by
    have := wt_set b i (b i+a)
    unfold place
    omega
  rw [h _ g]

lemma fly_fly (a k : ℕ) (f g : ℕ → ℚ) (H : Labels l → ℚ) (b : Labels l) :
    fly a f (fly k g H) b - fly k g (fly a f H) b =
    fly (a+k) (fun n => f n*g (n+a)-g n*f (n+k)) H b := by
  unfold fly
  simp only [mul_sum]
  rw [sum_comm (f:=fun i j => g (b i) * (f (place b i k j) * H (place (place b i k) j a))),
    ←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_sub_distrib,sum_eq_single i]
  · simp only [place,Function.update_self,Function.update_idem,Nat.add_assoc,Nat.add_comm k a]
    ring
  · intro j _ ne
    simp only [place,Function.update_of_ne ne,Function.update_of_ne ne.symm,
      Function.update_comm ne]
    ring
  · simp

def localMove (a k : ℕ) (f : ℕ → ℚ) (H : Labels l → ℚ) (b : Labels l)
    (i : Fin (l+1)) : ℚ :=
  (if k ≤ b i+a then f (b i)*H (Function.update b i (b i+a-k)) else 0) -
  (if k ≤ b i then f (b i-k)*H (Function.update b i (b i-k+a)) else 0)

lemma fly_lead (a k : ℕ) (f : ℕ → ℚ) (H : Labels l → ℚ) (b : Labels l) :
    fly a f (lead k H) b - lead k (fly a f H) b = ∑ i, localMove a k f H b i := by
  unfold lead sink fly
  simp only [mul_sum,one_mul,mul_ite,mul_zero]
  have flat (i : Fin (l+1)) :
      (if k ≤ b i then
         ∑ j, f (Function.update b i (b i-k) j)*H (place (Function.update b i (b i-k)) j a)
       else 0) =
      ∑ j, if k ≤ b i then
         f (Function.update b i (b i-k) j)*H (place (Function.update b i (b i-k)) j a)
       else 0 := by
    split <;> simp [*]
  simp only [flat]
  rw [sum_comm (f:=fun i j =>
        if k ≤ b i then f (Function.update b i (b i-k) j)*H (place (Function.update b i (b i-k)) j a)
        else 0),←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_sub_distrib,sum_eq_single i]
  · simp only [place,Function.update_self,Function.update_idem,localMove]
  · intro j _ ne
    simp only [place,Function.update_of_ne ne,Function.update_of_ne ne.symm,
      Function.update_comm ne,sub_self]
  · simp

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k n : ℕ}

lemma bottom_collision {b : Labels l} (hb : Function.Injective b) (i : Fin (l+1))
    (ne : n ≠ b i) (h : wt b + n ≤ wt (ground l) + l) {H : Labels l → ℚ}
    (anti : AntiForm H) : H (Function.update b i n) = 0 := by
  obtain ⟨j,_,eq⟩ := mem_image.mp (bottom_member hb h)
  have ji : j ≠ i := fun e => ne (eq.symm.trans (congrArg b e))
  exact anti.vanish _ (fun inj => ji (inj (by rw [Function.update_of_ne ji,Function.update_self,eq])))

lemma commute_high (lt : k < a) {f g : ℕ → ℚ}
    (diff : ∀ n, k ≤ n → g (n) = f n - f (n-k)) {H : Labels l → ℚ}
    (hH : AntiForm H) {b : Labels l} (bound : wt b + a ≤ wt (ground l) + l+1) :
    fly a f (lead k H) b - lead k (fly a f H) b = fly (a-k) g H b := by
  by_cases hb : Function.Injective b
  · rw [fly_lead]
    refine sum_congr rfl fun i _ => ?_
    rw [localMove,place,if_pos (show k ≤ b i+a by omega),
      show b i+a-k=b i+(a-k) by omega]
    by_cases e : k ≤ b i
    · rw [if_pos e,show b i-k+a=b i+(a-k) by omega,diff _ e,sub_mul]
    · rw [if_neg e,bottom_collision hb i (by omega) (by omega) hH,mul_zero,mul_zero,sub_zero]
  · unfold lead
    rw [((hH.sink k _).fly a f).vanish _ hb,((hH.fly a _).sink k _).vanish _ hb,
      (hH.fly _ _).vanish _ hb,sub_zero]

lemma commute_low (lt : a < k) {f g : ℕ → ℚ}
    (diff : ∀ n, k ≤ n → g (n-(k-a)) = f n - f (n-k)) {H : Labels l → ℚ}
    (hH : AntiForm H) {b : Labels l} (bound : wt b + a ≤ wt (ground l) + l+1) :
    fly a f (lead k H) b - lead k (fly a f H) b = sink (k-a) g H b := by
  by_cases hb : Function.Injective b
  · rw [fly_lead]
    refine sum_congr rfl fun i _ => ?_
    rw [localMove,show b i+a-k=b i-(k-a) by omega]
    by_cases e : k ≤ b i
    · rw [if_pos e,if_pos (show k ≤ b i+a by omega),if_pos (show k-a ≤ b i by omega),
        show b i-k+a=b i-(k-a) by omega,diff _ e,sub_mul]
    · rw [if_neg e]
      by_cases u : k ≤ b i+a
      · rw [if_pos u,if_pos (show k-a ≤ b i by omega),
          bottom_collision hb i (by omega) (by omega) hH,mul_zero,mul_zero,sub_zero]
      · rw [if_neg u,if_neg (show ¬ k-a ≤ b i by omega),sub_zero]
  · unfold lead
    rw [((hH.sink k _).fly a f).vanish _ hb,((hH.fly a _).sink k _).vanish _ hb,
      (hH.sink _ _).vanish _ hb,sub_zero]

lemma commute_equal (a : ℕ) (f : ℕ → ℚ) (H : Labels l → ℚ) (b : Labels l) :
    fly a f (lead a H) b - lead a (fly a f H) b =
    (∑ i, (f (b i) - if a ≤ b i then f (b i-a) else 0)) * H b := by
  rw [fly_lead,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [localMove,if_pos (show a ≤ b i+a by omega),Nat.add_sub_cancel,
    Function.update_eq_self]
  by_cases h : a ≤ b i
  · rw [if_pos h,if_pos h,Nat.sub_add_cancel h,Function.update_eq_self,sub_mul]
  · rw [if_neg h,if_neg h,sub_zero,sub_zero]

lemma empty_range (l : ℕ) : univ.image (ground l) = range (l+1) := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..))
  · rw [card_range,card_image_of_injective _ (ground_anti l).injective,card_univ,Fintype.card_fin]

lemma commute_diagonal (f : ℕ → ℚ) (H : Labels l → ℚ) (ha : a ≤ l+1) :
    fly a f (lead a H) (ground l) - lead a (fly a f H) (ground l) =
    (∑ i ∈ range a, f (l-i)) * H (ground l) := by
  rw [commute_equal]
  congr 1
  let g (n : ℕ) := f n - if a ≤ n then f (n-a) else 0
  change (∑ i, g (ground l i)) = _
  rw [←sum_image (f:=g) (ground_anti l).injective.injOn,empty_range]
  have q : (∑ n ∈ range (l+1), if a ≤ n then f (n-a) else 0) =
      ∑ i ∈ range (l+1-a), f i := by
    rw [←sum_filter]
    have e : (range (l+1)).filter (a ≤ ·) = Ico a (l+1) := by
      ext; simp [and_comm]
    rw [e,sum_Ico_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
  unfold g
  rw [sum_sub_distrib,q]
  have e := sum_range_add f (l+1-a) a
  rw [Nat.sub_add_cancel ha] at e
  rw [e,add_sub_cancel_left]
  refine sum_bij (fun i _ => a-1-i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at *
    omega
  · intro i hi j hj eq
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨a-1-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_range] at hi
    congr 1
    omega

end YoungAlternant
namespace YoungAlternant

open Finset
variable {l a n d : ℕ}

def emptyPush (l a i : ℕ) : Labels l := fun j =>
  if j.val = i then ground l j+a else ground l j

lemma pushed_eq (i : Fin (l+1)) (a : ℕ) :
    place (ground l) i a = emptyPush l a i.val := by
  funext j
  by_cases h : j = i
  · subst j; simp [place,emptyPush]
  · simp [place,emptyPush,h,show j.val ≠ i.val from fun e => h (Fin.ext e)]

lemma push_vanish {i : Fin (l+1)} (ha : 0 < a) (h : a ≤ i.val)
    {H : Labels l → ℚ} (anti : AntiForm H) :
    H (place (ground l) i a) = 0 := by
  exact bottom_collision (ground_anti l).injective i
    (show ground l i + a ≠ ground l i by omega)
    (by unfold ground at *;omega) anti

lemma fly_empty {H : Labels l → ℚ} (anti : AntiForm H) (ha : 0 < a)
    (bound : a ≤ l+1) (f : ℕ → ℚ) :
    fly a f H (ground l) =
      ∑ i ∈ range a, f (l-i) * H (emptyPush l a i) := by
  let g (i : Fin (l+1)) := f (ground l i)*H (place (ground l) i a)
  have e : (∑ i : Fin (l+1) with i.val < a, g i) = ∑ i, g i := by
    refine sum_subset (filter_subset _ _) fun i hi hn => ?_
    have ge : a ≤ i.val := Nat.le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    exact mul_eq_zero_of_right _ (push_vanish ha ge anti)
  change (∑ i, g i) = _
  rw [←e]
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ eq => Fin.ext eq
  · intro i hi
    rw [mem_range] at hi
    exact ⟨⟨i,by omega⟩, mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro i _
    unfold g
    rw [pushed_eq];rfl

lemma empty_push_wedge (hi : n < a) (bound : a ≤ l+1) :
    wedge (emptyPush l a n) = (-1:ℚ)^n := by
  let i : Fin (l+1) := ⟨n,by omega⟩
  change wedge (emptyPush l a i.val) = _
  rw [←pushed_eq,place,
    wedge_shift (ground_anti l).injective i (ground l i + a) (by omega),
    wedge_ordered (ground_anti l),empty_range,one_mul,min_eq_left (by omega),
    max_eq_right (by omega),if_neg (by rw [mem_range];unfold ground;dsimp [i];omega),one_mul]
  have e : (∏ u ∈ Ioo (ground l i) (ground l i+a), turn (range (l+1)) u) =
      ∏ u ∈ Ioc (ground l i) l, (-1:ℚ) := by
    unfold turn
    rw [←prod_filter]
    congr 1
    ext u
    simp only [mem_filter,mem_Ioo,mem_range,mem_Ioc,ground,i]
    omega
  rw [e,prod_const,Nat.card_Ioc]
  congr 1
  unfold ground
  dsimp [i]
  omega

lemma empty_fly_wedge (ha : 0 < a) (bound : a ≤ l+1) (f : ℕ → ℚ) :
    fly a f wedge (ground l) =
      ∑ i ∈ range a, f (l-i)*(-1:ℚ)^i := by
  rw [fly_empty wedge_anti ha bound]
  exact sum_congr rfl fun i hi => by rw [empty_push_wedge (mem_range.mp hi) bound]

lemma signed_line_even (ha : Even a) (α β : ℚ) :
    (∑ i ∈ range a, (α*i+β)*(-1:ℚ)^i) = -α*a/2 := by
  obtain ⟨k,rfl⟩ := ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+(k+1)=k+k+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      pow_succ,(show Even (k+k) from ⟨k,rfl⟩).neg_one_pow]
    push_cast
    ring

lemma signed_line_odd (ha : Odd a) (α β : ℚ) :
    (∑ i ∈ range a, (α*i+β)*(-1:ℚ)^i) = α*((a:ℚ)-1)/2+β := by
  obtain ⟨k,rfl⟩ := ha
  have ev : Even (2*k) := ⟨k,two_mul _⟩
  rw [sum_range_succ,signed_line_even ev,ev.neg_one_pow]
  push_cast
  ring

lemma firstDrift_spec (l a n : ℕ) :
    firstDrift l a n = a*((l:ℚ)-n-(a:ℚ)/2) := by
  unfold firstDrift v
  push_cast
  ring

lemma secondDrift_spec (l a n : ℕ) :
    secondDrift l a n = a*((a:ℚ)+1)/2*((l:ℚ)-n-(a:ℚ)/2-1)*
      ((l:ℚ)-n-(a:ℚ)/2) - a*((a:ℚ)^2-1)/24 := by
  unfold secondDrift w
  push_cast
  ring

def vane (a : ℕ) (H : Labels l → ℚ) := fly (a+1) (firstDrift l a) H
def wing (a : ℕ) (H : Labels l → ℚ) := fly (a+2) (secondDrift l a) H

lemma vane_empty (bound : a ≤ l) :
    vane a wedge (ground l) =
      ∑ i ∈ range (a+1), ((a:ℚ)*i+(-(a:ℚ)^2/2))*(-1:ℚ)^i := by
  rw [vane,empty_fly_wedge (by omega) (by omega)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [firstDrift_spec,Nat.cast_sub (by omega)]
  ring

lemma vane_empty_odd (ea : Odd a) (bound : a ≤ l) :
    vane a wedge (ground l) = -(a:ℚ)*(a+1)/2 := by
  have even : Even (a+1) := by
    obtain ⟨k,rfl⟩ := ea
    exact ⟨k+1,by omega⟩
  rw [vane_empty bound,signed_line_even even]
  push_cast;rfl

lemma vane_empty_even (ea : Even a) (bound : a ≤ l) :
    vane a wedge (ground l) = 0 := by
  have odd : Odd (a+1) := by
    obtain ⟨k,rfl⟩ := ea
    exact ⟨k,by omega⟩
  rw [vane_empty bound,signed_line_odd odd]
  push_cast
  ring

end YoungAlternant
namespace YoungAlternant

open Finset
variable {l a k : ℕ}

lemma fly_const (a : ℕ) (x : ℚ) (H : Labels l → ℚ) (b : Labels l) :
    fly a (fun _ => x) H b = x * ascend a H b := by
  simp only [ascend,fly,mul_sum,one_mul]

lemma sink_const (a : ℕ) (x : ℚ) (H : Labels l → ℚ) (b : Labels l) :
    sink a (fun _ => x) H b = x * lead a H b := by
  simp only [lead,sink,mul_sum,one_mul,mul_ite,mul_zero]

lemma lead_below (a : ℕ) {F : Labels l → ℚ} (hF : AntiForm F)
    {b : Labels l} (size : wt b < wt (ground l)+a) : lead a F b = 0 :=
  sink_below a _ hF size

lemma ascend_shift (ka : a < k) (b : Labels l) (bd : wt b+a ≤ wt (ground l)+l+1) :
    ascend a (lead k wedge) b = lead k (ascend a wedge) b := by
  apply sub_eq_zero.mp
  rw [ascend,ascend,commute_low ka (f:=fun _ => 1) (g:=fun _ => 0)
       (fun _ _ => (sub_self _).symm) wedge_anti bd,sink_const,zero_mul]

theorem ascend_pair {b : Labels l} (ka : a < k) (ek : Even k)
    (bd : wt b + a + k ≤ wt (ground l)+l+1) (w : wt b < wt (ground l)+k) :
    ascend a (ascend k wedge) b = 0 := by
  have e : ascend a (ascend k wedge) b = ascend a (lead k wedge) b :=
    fly_congr _ (fun c hc => rise_even (by omega) ek (by omega))
  rw [e,ascend_shift ka b (by omega)]
  exact sink_below k _ (wedge_anti.fly a _) w

lemma empty_eq_ascend (a : ℕ) (ha : 0 < a) (ea : Even a)
    (bd : a+a ≤ l+1) :
    ascend a (ascend a wedge) (ground l) = a := by
  have e : ascend a (ascend a wedge) (ground l) = ascend a (lead a wedge) (ground l) :=
    fly_congr _ (fun c hc => rise_even ha ea (by omega))
  have q := commute_diagonal (fun _ => 1) wedge (show a ≤ l+1 by omega)
  rw [lead_below a (wedge_anti.fly a _) (b:=ground l) (by omega),sub_zero,
    wedge_ordered (ground_anti l),sum_const,card_range,nsmul_eq_mul,mul_one,mul_one] at q
  exact e.trans q

lemma vane_low {b : Labels l} (ak : a+1 < k) (ek : Even k)
    (bd : wt b + (a+1) + k ≤ wt (ground l)+l+1) (w : wt b < wt (ground l)+k) :
    vane a (ascend k wedge) b = -((a:ℚ)*k)*lead (k-(a+1)) wedge b := by
  have e : vane a (ascend k wedge) b = vane a (lead k wedge) b :=
    fly_congr _ (fun c hc => rise_even (by omega) ek (by omega))
  have q := commute_low ak (f:=firstDrift l a) (g:=fun _ => -((a:ℚ)*k))
    (fun n h => by rw [firstDrift_spec,firstDrift_spec,Nat.cast_sub h];ring)
    wedge_anti (b:=b) (by omega)
  rw [lead_below k (wedge_anti.fly _ _) w,
    sub_zero,sink_const] at q
  exact e.trans q

lemma vane_high {b : Labels l} (ak : a+1 < k) (ea : Even a) (ek : Even k) (ha : 0 < a)
    (bd : wt b + (a+1) + k ≤ wt (ground l)+l+1) (w : wt b < wt (ground l)+a)
    (w₁ : wt b ≤ wt (ground l)+1) :
    ascend a (vane k wedge) b = -2*((a:ℚ)*k)*wedge b := by
  have e : vane k (ascend a wedge) b = vane k (lead a wedge) b :=
    fly_congr _ (fun c hc => rise_even ha ea (by omega))
  have q := commute_high (show a < k+1 by omega) (f:=firstDrift l k)
    (g:=fun _ => -((a:ℚ)*k))
    (fun n h => by rw [firstDrift_spec,firstDrift_spec,Nat.cast_sub h];ring)
    wedge_anti (b:=b) (by omega)
  have g : Odd (k+1-a) := by
    obtain ⟨i,rfl⟩ := ea
    obtain ⟨j,rfl⟩ := ek
    exact ⟨j-i,by omega⟩
  have h : Odd (a+(k+1)) := by
    obtain ⟨i,rfl⟩ := ea
    obtain ⟨j,rfl⟩ := ek
    exact ⟨j+i,by omega⟩
  have q' : vane k (ascend a wedge) b = -((a:ℚ)*k)*wedge b := by
    rw [lead_below a (wedge_anti.fly _ _) w, sub_zero,fly_const,
      rise_odd (by omega) g (by omega) (by omega)] at q
    exact e.trans q
  have p := fly_fly a (k+1) (fun _ => 1) (firstDrift l k) wedge b
  have d : (fun n => 1*firstDrift l k (n+a)-firstDrift l k n*1) =
      fun _ => -((a:ℚ)*k) := by
    funext n
    rw [firstDrift_spec,firstDrift_spec,Nat.cast_add];ring
  rw [d,fly_const (a+(k+1)),rise_odd (by omega) h (by omega) (by omega)] at p
  unfold vane ascend at q' ⊢
  linear_combination p + q'

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k : ℕ}

lemma signed_empty {r : ℕ} (er : Even r) (p : 0 < r) (h : r ≤ l+1) (α β : ℚ) :
    fly r (fun n => α*((l:ℚ)-n)+β) wedge (ground l) = -α*r/2 := by
  rw [empty_fly_wedge p h,←signed_line_even er α β]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  ring

lemma wing_high (ak : a+1 < k) (ea : Even a) (ek : Even k) (ha : 0 < a)
    (bd : a + k + 2 ≤ l+1) :
    ascend a (wing k wedge) (ground l) = (a:ℚ)*k*(k+1)*(k+2) := by
  have e : wing k (ascend a wedge) (ground l) = wing k (lead a wedge) (ground l) :=
    fly_congr _ (fun c hc => rise_even ha ea (by omega))
  let α : ℚ := -((a:ℚ)*k*(k+1))
  let β : ℚ := a*(k:ℚ)*(k+1)*(k+1-a)/2
  let γ : ℚ := a*(k:ℚ)*(k+1)*(k+1+a)/2
  have q := commute_high (show a < k+2 by omega) (f:=secondDrift l k)
    (g:=fun n => α*((l:ℚ)-n)+β)
    (fun n h => by
      rw [secondDrift_spec,secondDrift_spec,Nat.cast_sub h]
      unfold α β;ring)
    wedge_anti (b:=ground l) (by omega)
  have g : Even (k+2-a) := by
    obtain ⟨i,rfl⟩ := ea
    obtain ⟨j,rfl⟩ := ek
    exact ⟨j+1-i,by omega⟩
  have h : Even (a+(k+2)) := by
    obtain ⟨i,rfl⟩ := ea
    obtain ⟨j,rfl⟩ := ek
    exact ⟨j+i+1,by omega⟩
  have q' : wing k (ascend a wedge) (ground l) = -α*((k+2-a:ℕ):ℚ)/2 := by
    rw [lead_below a (wedge_anti.fly _ _) (b:=ground l) (by omega),sub_zero,
      signed_empty g (by omega) (by omega)] at q
    exact e.trans q
  have p := fly_fly a (k+2) (fun _ => 1) (secondDrift l k) wedge (ground l)
  have d : (fun n => 1*secondDrift l k (n+a)-secondDrift l k n*1) =
      fun n : ℕ => α*((l:ℚ)-n)+γ := by
    funext n
    rw [secondDrift_spec,secondDrift_spec,Nat.cast_add]
    unfold α γ;ring
  rw [d,signed_empty h (by omega) (by omega)] at p
  rw [Nat.cast_sub (show a ≤ k+2 by omega)] at q'
  push_cast at p q'
  unfold α at p q'
  unfold wing ascend at q' ⊢
  linear_combination p + q'

lemma wing_diagonal_sum (h : a+2 ≤ l+1) :
    (∑ i ∈ range (a+2), secondDrift l a (l-i)) =
    (a:ℚ)*(a+2)*(a+1)*(a^2+3*a+1)/24 := by
  let F (i : ℕ) : ℚ := (a:ℚ)*(a+1)/2*
      (((i:ℚ)-a/2)*((i:ℚ)-a/2-1)*((i:ℚ)-a/2-2)/3)
      - (i:ℚ)*a*(a^2-1)/24
  trans ∑ i ∈ range (a+2), (F (i+1) - F i)
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [secondDrift_spec,Nat.cast_sub (by omega)]
    unfold F
    push_cast;ring
  · rw [sum_range_sub]
    unfold F
    push_cast;ring

lemma wing_low (ak : a+1 < k) (ek : Even k) (bd : a + k + 2 ≤ l+1) :
    wing a (ascend k wedge) (ground l) =
      if k = a+2 then (a:ℚ)*k*(a+1)*(a^2+3*a+1)/24 else 0 := by
  have e : wing a (ascend k wedge) (ground l) = wing a (lead k wedge) (ground l) :=
    fly_congr _ (fun c hc => rise_even (by omega) ek (by omega))
  rw [e]
  by_cases eq : k = a+2
  · subst k
    rw [if_pos rfl]
    have q := commute_diagonal (secondDrift l a) wedge (show a+2 ≤ l+1 by omega)
    rw [lead_below _ (wedge_anti.fly _ _) (b:=ground l) (by omega),sub_zero,
      wedge_ordered (ground_anti l),mul_one,wing_diagonal_sum (by omega)] at q
    push_cast
    exact q
  · rw [if_neg eq]
    have q := commute_low (show a+2 < k by omega) (f:=secondDrift l a)
      (g:=fun n => secondDrift l a (n+(k-(a+2))) - secondDrift l a (n+(k-(a+2))-k))
      (fun n h => by rw [Nat.sub_add_cancel (by omega : k-(a+2) ≤ n)])
      wedge_anti (b:=ground l) (by omega)
    rw [lead_below _ (wedge_anti.fly _ _) (b:=ground l) (by omega),sub_zero,
      sink_below _ _ wedge_anti (b:=ground l) (by omega)] at q
    exact q

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k n m : ℕ}

lemma first_window_delta (l a m : ℕ) (S : Finset ℕ) :
    (∑ v ∈ range m, firstDrift l a v *
      ((window (a+1) S (v+1)-window (a+1) S v)/2)) =
      (firstDrift l a m * window (a+1) S m -
       firstDrift l a 0 * window (a+1) S 0 +
       (a:ℚ)*((∑ v ∈ range m, window (a+1) S v) + window (a+1) S m - window (a+1) S 0))/2 := by
  let P := window (a+1) S
  let g := firstDrift l a
  have e : (∑ v ∈ range m, P (v+1)) = (∑ v ∈ range m, P v)+P m-P 0 := by
    have q := sum_range_sub P m
    rw [sum_sub_distrib] at q
    linear_combination q
  change (∑ v ∈ range m, g v*((P (v+1)-P v)/2)) =
    (g m*P m-g 0*P 0+a*((∑ v ∈ range m, P v)+P m-P 0))/2
  rw [←e,←sum_range_sub (fun v => g v * P v) m,mul_sum,←sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  unfold g
  rw [firstDrift_spec,firstDrift_spec,Nat.cast_add,Nat.cast_one]
  ring

lemma vane_compare {b : Labels l} (ek : Even k)
    (bound : ∀ i, b i < m) (hml : l < m)
    (bottom : ∀ n ≤ k, n ∈ univ.image b)
    (h : k ≤ l) (w : wt b ≤ wt (ground l)+k) :
    vane k wedge b = wedge b * ((k:ℚ)/2) *
      ((∑ v ∈ range m, window (k+1) (univ.image b) v) -
       (∑ v ∈ range m, window (k+1) (range (l+1)) v)) := by
  have b₀ (i) : ground l i < m := (Nat.sub_le ..).trans_lt hml
  have gd : ∀ x ∈ univ.image b, x < m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact bound i
  have gr : ∀ x ∈ range (l+1), x < m := fun _ hx =>
    (mem_range.mp hx).trans_le hml
  have q := wedge_flux (show 0 < k+1 by omega) bound (firstDrift l k)
  have p := wedge_flux (show 0 < k+1 by omega) b₀ (firstDrift l k)
  have lo : ∀ n < k+1, n ∈ univ.image b := fun i hi => bottom i (by omega)
  have lo' : ∀ n < k+1, n ∈ range (l+1) := fun i hi => mem_range.mpr (by omega)
  rw [sink_below _ _ wedge_anti (b:=b) (by omega),sub_zero,first_window_delta,
    window_far gd,window_full lo] at q
  rw [sink_below _ _ wedge_anti (b:=ground l) (by omega),sub_zero,first_window_delta,
    wedge_ordered (ground_anti l),empty_range,window_far gr,window_full lo',
    show fly (k+1) (firstDrift l k) wedge (ground l) = 0 from vane_empty_even ek h] at p
  unfold vane
  linear_combination q - wedge b * p

lemma window_insert (S : Finset ℕ) {n : ℕ} (hn : n ∉ S) (a v : ℕ) :
    window a (insert n S) v =
      window a S v * (if n ∈ Ico v (v+a) then -1 else 1) := by
  have e (t : ℕ) : turn (insert n S) t = turn S t * (if t = n then -1 else 1) := by
    by_cases h : t = n
    · simp [h,turn,hn]
    · simp [turn,h]
  unfold window
  simp only [e,prod_mul_distrib,prod_ite_eq' (Ico v (v+a)) n (fun _ => (-1:ℚ))]

lemma push_occupied (hi : n < a) (bd : a ≤ l+1) :
    univ.image (emptyPush l a n) = insert (l-n+a) ((range (l+1)).erase (l-n)) := by
  let i : Fin (l+1) := ⟨n,by omega⟩
  change univ.image (emptyPush l a i.val) = _
  rw [←pushed_eq,←empty_range]
  ext x
  simp only [mem_image,mem_insert,mem_erase,mem_univ,true_and,place]
  constructor
  · rintro ⟨j,rfl⟩
    by_cases e : j = i
    · exact Or.inl (by subst j;rw [Function.update_self];rfl)
    · rw [Function.update_of_ne e]
      exact Or.inr ⟨(ground_anti l).injective.ne e,⟨j,rfl⟩⟩
  · rintro (rfl|⟨ne,j,rfl⟩)
    · exact ⟨i,by rw [Function.update_self];rfl⟩
    · exact ⟨j,Function.update_of_ne (fun e => ne (congrArg (ground l) e)) _ _⟩

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k n m : ℕ}

lemma window_left (ek : Even k) (h : n+k ≤ l) :
    window (k+1) (range (l+1)) n = -1 := by
  unfold window
  have e (i) (hi : i ∈ Ico n (n+(k+1))) : turn (range (l+1)) i = -1 :=
    if_pos (mem_range.mpr (by rw [mem_Ico] at hi;omega))
  rw [prod_congr rfl e,prod_const,Nat.card_Ico,Nat.add_sub_cancel_left,pow_succ,ek.neg_one_pow,
    one_mul]

lemma window_mid (h : l ≤ n+k) :
    window (k+1) (range (l+1)) n = (-1:ℚ)^(l+1-n) := by
  unfold window turn
  rw [←prod_filter]
  have e : (Ico n (n+(k+1))).filter (· ∈ range (l+1)) = Ico n (l+1) := by
    ext j
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [e,prod_const,Nat.card_Ico]

lemma mid_sum {x y : ℕ} (lo : l ≤ x+k) (xy : x ≤ y) (hi : y ≤ l+1) :
    (∑ i ∈ Ico x y, window (k+1) (range (l+1)) i) =
      ((-1:ℚ)^(l+1-x) - (-1:ℚ)^(l+1-y))/2 := by
  let G (i : ℕ) := -((-1:ℚ)^(l+1-i))/2
  trans (∑ i ∈ Ico x y, (G (i+1)-G i))
  · refine sum_congr rfl fun i h => ?_
    rw [mem_Ico] at h
    rw [window_mid (by omega)]
    unfold G
    rw [show l+1-i=l+1-(i+1)+1 by omega,pow_succ]
    ring
  · rw [sum_Ico_eq_sum_range]
    have e := sum_range_sub (fun i => G (x+i)) (y-x)
    simp only [←Nat.add_assoc, Nat.add_sub_of_le xy,Nat.add_zero] at e
    rw [e]
    unfold G
    ring

lemma window_push_sum (ea : Even a) (ek : Even k) (ak : a < k) (hi : n ≤ a)
    (bd : a+k ≤ l) :
    (∑ i ∈ Ico (l-n-k) (l-n+(a+1)-k), window (k+1) (range (l+1)) i) +
    (∑ i ∈ Ico (l-n+1) (l-n+(a+1)+1), window (k+1) (range (l+1)) i) =
      (a:ℚ)-2*n := by
  let P := window (k+1) (range (l+1))
  let x := l-n
  let y := x+(a+1)
  have e : (∑ i ∈ Ico (x-k) (l-k+1), P i) = -((n:ℚ)+1) := by
    rw [sum_congr (f:=P) rfl (g:=fun _ => (-1:ℚ)) (fun i h =>
      window_left ek (by rw [mem_Ico] at h;omega)),sum_const,Nat.card_Ico,
      show l-k+1-(x-k)=n+1 by unfold x;omega,nsmul_eq_mul]
    push_cast;ring
  have f : (∑ i ∈ Ico (l+1) (y+1), P i) = (a:ℚ)+1-n := by
    have t (i) (hi' : i ∈ Ico (l+1) (y+1)) : P i = 1 :=
      window_far (fun j hj => by rw [mem_range] at hj;rw [mem_Ico] at hi';omega) _
    rw [sum_congr rfl t,sum_const,Nat.card_Ico,show y+1-(l+1)=a+1-n by
        unfold y x;omega,nsmul_eq_mul,Nat.cast_sub (by omega)]
    push_cast;ring
  have p : (-1:ℚ)^(l+1-(x+1)) = (-1:ℚ)^(l+1-(y-k)) := by
    have q : Even (k-a) := by
      obtain ⟨i,rfl⟩ := ea
      obtain ⟨j,rfl⟩ := ek
      exact ⟨j-i,by omega⟩
    rw [show l+1-(y-k)=(l+1-(x+1))+(k-a) by unfold y x;omega,pow_add,q.neg_one_pow,mul_one]
  change (∑ i ∈ Ico (x-k) (y-k), P i) + (∑ i ∈ Ico (x+1) (y+1), P i) = _
  rw [←sum_Ico_consecutive P (show x-k ≤ l-k+1 by unfold x;omega)
      (show l-k+1 ≤ y-k by unfold y x;omega),
    ←sum_Ico_consecutive P (show x+1 ≤ l+1 by unfold x;omega)
      (show l+1 ≤ y+1 by unfold y x;omega),e,f]
  unfold P
  rw [mid_sum (show l ≤ l-k+1+k by omega) (by unfold y x;omega) (by unfold y x;omega),
    mid_sum (show l ≤ x+1+k by unfold x;omega) (by unfold x;omega) le_rfl,p,
    show l+1-(l-k+1)=k by omega,ek.neg_one_pow,Nat.sub_self,pow_zero]
  ring

lemma push_difference (hi : n ≤ a) (ak : a < k) (bd : a+k ≤ l)
    (i : ℕ) :
    window (k+1) (univ.image (emptyPush l (a+1) n)) i -
      window (k+1) (range (l+1)) i =
      -2*((if i ∈ Ico (l-n-k) (l-n+(a+1)-k) then window (k+1) (range (l+1)) i else 0) +
       (if i ∈ Ico (l-n+1) (l-n+(a+1)+1) then window (k+1) (range (l+1)) i else 0)) := by
  let S := (range (l+1)).erase (l-n)
  let W := Ico i (i+(k+1))
  have hx : l-n ∉ S := notMem_erase _ _
  have hy : l-n+(a+1) ∉ S := by
    simp only [S,mem_erase,mem_range]
    omega
  have g : window (k+1) (range (l+1)) i = window (k+1) S i *
      (if l-n ∈ W then -1 else 1) := by
    have v := window_insert S hx (k+1) i
    have j : insert (l-n) S = range (l+1) :=
      insert_erase (mem_range.mpr (by omega))
    rw [j] at v
    exact v
  rw [push_occupied (by omega) (by omega),window_insert S hy,g]
  unfold W
  simp only [mem_Ico]
  split_ifs <;> first | ring1 | omega

lemma push_window_gap (ea : Even a) (ek : Even k) (hi : n ≤ a) (ak : a < k)
    (bd : a+k ≤ l) (hm : l+a+1 < m) :
    (∑ i ∈ range m, window (k+1) (univ.image (emptyPush l (a+1) n)) i) -
    (∑ i ∈ range m, window (k+1) (range (l+1)) i) =
      -2*((a:ℚ)-2*n) := by
  let P := window (k+1) (range (l+1))
  have q {s t : ℕ} (h : t ≤ m) :
      (∑ i ∈ range m, if i ∈ Ico s t then P i else 0) = ∑ i ∈ Ico s t, P i := by
    rw [←sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [←sum_sub_distrib]
  simp only [push_difference hi ak bd,←mul_sum,sum_add_distrib]
  rw [q (s:=l-n-k) (t:=l-n+(a+1)-k) (by omega),
      q (s:=l-n+1) (t:=l-n+(a+1)+1) (by omega)]
  unfold P
  rw [window_push_sum ea ek ak hi bd]

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k n : ℕ}

lemma vane_on_push (ea : Even a) (ek : Even k) (hi : n ≤ a) (ak : a < k)
    (bd : a+k+1 ≤ l) :
    vane k wedge (emptyPush l (a+1) n) = (-1:ℚ)^n*k*(2*n-a) := by
  let b := emptyPush l (a+1) n
  have bound (i : Fin (l+1)) : b i < l+a+2 := by
    unfold b emptyPush ground
    split <;> omega
  have bottom : ∀ u ≤ k, u ∈ univ.image b := by
    intro u hu
    unfold b
    rw [push_occupied (by omega) (by omega)]
    rw [mem_insert]
    right
    rw [mem_erase,mem_range]
    omega
  have w : wt b ≤ wt (ground l) + k := by
    let i : Fin (l+1) := ⟨n,by omega⟩
    change wt (emptyPush l (a+1) i.val) ≤ _
    rw [←pushed_eq,place]
    have := wt_set (ground l) i (ground l i+(a+1))
    omega
  have e := vane_compare ek bound (by omega) bottom (by omega) w
  unfold b at e
  rw [push_window_gap ea ek hi ak (by omega) (by omega),empty_push_wedge (by omega) (by omega)] at e
  rw [e]
  ring

lemma signed_square (ea : Even a) :
    (∑ i ∈ range (a+1), (-1:ℚ)^i*(2*i-a)^2) = (a:ℚ)*(a+2) := by
  let F (i : ℕ) := -(-1:ℚ)^i * (2*i-a) * (2*i-a-2) / 2
  trans ∑ i ∈ range (a+1), (F (i+1)-F i)
  · refine sum_congr rfl fun i _ => ?_
    unfold F
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    ring
  · rw [sum_range_sub]
    unfold F
    rw [pow_succ,ea.neg_one_pow,pow_zero]
    push_cast;ring

lemma vane_vane (ea : Even a) (ek : Even k) (ak : a < k) (bd : a+k+1 ≤ l) :
    vane a (vane k wedge) (ground l) = (a:ℚ)^2*k*(a+2)/2 := by
  have h : AntiForm (l:=l) (vane k wedge) := wedge_anti.fly _ _
  rw [vane,fly_empty h (by omega) (by omega)]
  trans (a:ℚ)*k/2 * ∑ i ∈ range (a+1), (-1:ℚ)^i*(2*i-a)^2
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [vane_on_push ea ek (by omega) ak bd,firstDrift_spec,Nat.cast_sub (by omega)]
    ring
  · rw [signed_square ea]
    ring

def exceptional (a k : ℕ) : ℚ := if k = a+2 then 1 else 0
def twiceLoss (a k : ℕ) : ℚ :=
  ((k:ℚ)+1)*(k+2) + (a:ℚ)*(a+2)/2 +
  exceptional a k * ((a:ℚ)+1)*(a^2+3*a+1)/24

theorem angular_two (ea : Even a) (ek : Even k) (ha : 0 < a) (ak : a+1 < k)
    (bd : a+k+2 ≤ l) :
    wing a (ascend k wedge) (ground l) + vane a (vane k wedge) (ground l) +
      ascend a (wing k wedge) (ground l) = (a:ℚ)*k*twiceLoss a k := by
  rw [wing_low ak ek (by omega),vane_vane ea ek (by omega) (by omega),wing_high ak ea ek ha (by omega)]
  unfold twiceLoss exceptional
  split <;> ring

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k m : ℕ}

def shadow (s : ℕ) (F : Labels l → ℚ) := dot (wt (ground l)+s) wedge F

lemma dot_add (m : ℕ) (H F G : Labels l → ℚ) :
    dot m H (F+G) = dot m H F + dot m H G := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

lemma dot_congr {H I F G : Labels l → ℚ}
    (h : ∀ b, wt b = m → H b * F b = I b * G b) : dot m H F = dot m I G :=
  sum_congr rfl fun b hb => h b ((mem_raw _).mp hb)

lemma dot_comm (m : ℕ) (H F : Labels l → ℚ) : dot m H F = dot m F H :=
  dot_congr fun _ _ => mul_comm ..

lemma dot_zero {H F : Labels l → ℚ}
    (h : ∀ b, wt b = m → H b * F b = 0) : dot m H F = 0 :=
  sum_eq_zero fun b hb => h b ((mem_raw _).mp hb)

lemma dot_vanish {H F : Labels l → ℚ}
    (h : ∀ b, wt b = m → H b = 0) : dot m H F = 0 :=
  dot_zero fun b e => mul_eq_zero_of_left (h b e) _

lemma dot_scale {H I : Labels l → ℚ} (F : Labels l → ℚ) {x : ℚ}
    (h : ∀ b, wt b = m → H b = x*I b) : dot m H F = x*dot m I F := by
  rw [dot,dot,mul_sum]
  exact sum_congr rfl fun b hb => by rw [h b ((mem_raw _).mp hb),mul_assoc]

lemma dot_level {H I : Labels l → ℚ} (F : Labels l → ℚ)
    (h : ∀ b, wt b = m → H b = I b) : dot m H F = dot m I F :=
  dot_congr fun b e => by rw [h b e]

lemma dot_ground (F : Labels l → ℚ) {H : Labels l → ℚ} (h : AntiForm H) :
    dot (wt (ground l)) H F = H (ground l)*shadow 0 F := by
  apply dot_scale
  intro b hw
  by_cases hb : Function.Injective b
  · obtain ⟨c,σ,st,rfl⟩ := sort_exists hb
    rw [wt_perm] at hw
    obtain rfl := ground_of_le st hw.le
    rw [h σ,wedge_motion,wedge_ordered (ground_anti l)]
    ring
  · rw [h.vanish b hb,wedge_bad hb,mul_zero]

lemma dot_small (H : Labels l → ℚ) {F : Labels l → ℚ}
    {s} (d : depth s F) (h : m < wt (ground l)+s) : dot m H F = 0 :=
  dot_zero fun b e => mul_eq_zero_of_right _ (d b (by omega))

lemma lead_shifts (a : ℕ) {F : Labels l → ℚ} (d : depth 0 F) :
    depth a (lead a F) := by simpa [lead] using sink_shifts a (fun _ => 1) _ d

lemma firstFall_shifts (a : ℕ) {F : Labels l → ℚ} (d : depth 0 F) :
    depth (a+1) (firstFall a F) := by simpa [firstFall] using sink_shifts (a+1) (firstDrift l a) _ d

lemma secondFall_shifts (a : ℕ) {F : Labels l → ℚ} (d : depth 0 F) :
    depth (a+2) (secondFall a F) := by simpa [secondFall] using sink_shifts (a+2) (secondDrift l a) _ d

lemma dot_lead {H F : Labels l → ℚ} (e : m = k+a) :
    dot m H (lead a F) = dot k (ascend a H) F := by
  rw [e];exact dot_sink ..

lemma dot_first {H F : Labels l → ℚ} (e : m = k+(a+1)) :
    dot m H (firstFall a F) = dot k (vane a H) F := by
  rw [e];exact dot_sink ..

lemma dot_second {H F : Labels l → ℚ} (e : m = k+(a+2)) :
    dot m H (secondFall a F) = dot k (wing a H) F := by
  rw [e];exact dot_sink ..

lemma dot_strike {H F : Labels l → ℚ} (e : m = k+a) :
    dot m H (strike a F) =
      dot k (ascend a H) F + dot m H (firstFall a F) + dot m H (secondFall a F) := by
  rw [strike,dot_add,dot_add,dot_lead e]

lemma strike_shifts {a s : ℕ} {F : Labels l → ℚ} (d : depth s F) :
    depth (s+a) (strike a F) := by
  intro b hb
  simp only [strike,Pi.add_apply,lead,firstFall,secondFall]
  rw [sink_shifts _ _ _ d _ hb,sink_shifts _ _ _ d _ (by omega),
    sink_shifts _ _ _ d _ (by omega),add_zero,add_zero]

lemma first_strike {H F : Labels l → ℚ} (d : depth 0 F) (e : m = wt (ground l)+a) :
    dot m H (strike a F) = dot (wt (ground l)) (ascend a H) F := by
  rw [dot_strike e,dot_small _ (firstFall_shifts _ d) (by omega),
    dot_small _ (secondFall_shifts _ d) (by omega),add_zero,add_zero]

lemma second_strike {H F : Labels l → ℚ} (d : depth 0 F) (e : m = wt (ground l)+a+1) :
    dot m H (strike a F) = dot (wt (ground l)+1) (ascend a H) F +
      dot (wt (ground l)) (vane a H) F := by
  rw [dot_strike (a:=a) (k:=wt (ground l)+1) (by omega : m = _),
    dot_first (a:=a) (k:=wt (ground l)) (by omega : m = _),
    dot_small _ (secondFall_shifts _ d) (by omega),add_zero]

lemma third_strike {H F : Labels l → ℚ} (e : m = wt (ground l)+a+2) :
    dot m H (strike a F) = dot (wt (ground l)+2) (ascend a H) F +
      dot (wt (ground l)+1) (vane a H) F + dot (wt (ground l)) (wing a H) F := by
  rw [dot_strike (a:=a) (k:=wt (ground l)+2) (by omega : m = _),
    dot_first (a:=a) (k:=wt (ground l)+1) (by omega : m = _),
    dot_second (a:=a) (k:=wt (ground l)) (by omega : m = _)]

theorem shadow_odd {F : Labels l → ℚ} (d : depth 0 F) (ha : 0 < a) (ea : Odd a)
    (bd : a ≤ l+1) :
    shadow a (strike a F) = shadow 0 F := by
  unfold shadow
  rw [first_strike d rfl]
  exact dot_level _ fun b hb => rise_odd ha ea (by omega) (by omega)

theorem shadow_odd_next {F : Labels l → ℚ} (d : depth 0 F) (ha : 1 < a)
    (ea : Odd a) (bd : a ≤ l) :
    shadow (a+1) (strike a F) = shadow 1 F - ((a:ℚ)*(a+1)/2)*shadow 0 F := by
  have u : dot (wt (ground l)+1) (ascend a wedge) F = shadow 1 F :=
    dot_level _ fun b hb => rise_odd (by omega) ea (by omega) (by omega)
  have v : AntiForm (l:=l) (vane a wedge) := wedge_anti.fly _ _
  rw [shadow,second_strike d (by omega : wt (ground l)+(a+1) = wt (ground l)+a+1),
    u,dot_ground F v,vane_empty_odd ea bd]
  ring

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l a k : ℕ}

lemma angular_one (b : Labels l) (ea : Even a) (ek : Even k) (ha : 1 < a) (ak : a+1 < k)
    (bd : a+k+2 ≤ l) (w : wt b ≤ wt (ground l)+1) :
    vane a (ascend k wedge) b + ascend a (vane k wedge) b =
     -2*((a:ℚ)*k)*wedge b - exceptional a k * ((a:ℚ)*k)*lead 1 wedge b := by
  rw [vane_low ak ek (by omega) (by omega),vane_high ak ea ek (by omega)
    (by omega) (by omega) w]
  unfold exceptional
  by_cases e : k = a+2
  · rw [if_pos e,show k-(a+1)=1 by omega];ring
  · rw [if_neg e,lead_below _ wedge_anti (by omega)];ring

lemma dot_pair_base {F : Labels l → ℚ} (d : depth 0 F) :
    shadow (a+k) (strike k (strike a F)) =
      dot (wt (ground l)) (ascend a (ascend k wedge)) F := by
  have e : depth a (strike a F) := by simpa using strike_shifts (a:=a) d
  unfold shadow
  rw [dot_strike (k:=wt (ground l)+a) (a:=k) (by omega : wt (ground l)+(a+k) = _),
    first_strike d rfl]
  unfold firstFall secondFall
  rw [dot_small _ (sink_shifts _ _ _ e) (by omega),
    dot_small _ (sink_shifts _ _ _ e) (by omega),add_zero,add_zero]

lemma dot_pair_one {F : Labels l → ℚ} (d : depth 0 F) :
    shadow (a+k+1) (strike k (strike a F)) =
      dot (wt (ground l)+1) (ascend a (ascend k wedge)) F +
      dot (wt (ground l)) (vane a (ascend k wedge)) F +
      dot (wt (ground l)) (ascend a (vane k wedge)) F := by
  have e : depth a (strike a F) := by simpa using strike_shifts (a:=a) d
  unfold shadow
  rw [dot_strike (k:=wt (ground l)+a+1) (a:=k) (by omega : wt (ground l)+(a+k+1)=_),
    second_strike d rfl,
    dot_first (a:=k) (k:=wt (ground l)+a) (by omega : wt (ground l)+(a+k+1)=_),
    first_strike d rfl]
  unfold secondFall
  rw [dot_small _ (sink_shifts _ _ _ e) (by omega),add_zero]

lemma dot_pair_two {F : Labels l → ℚ} (d : depth 0 F) :
    shadow (a+k+2) (strike k (strike a F)) =
      dot (wt (ground l)+2) (ascend a (ascend k wedge)) F +
      dot (wt (ground l)+1) (vane a (ascend k wedge)) F +
      dot (wt (ground l)) (wing a (ascend k wedge)) F +
      (dot (wt (ground l)+1) (ascend a (vane k wedge)) F +
      dot (wt (ground l)) (vane a (vane k wedge)) F) +
      dot (wt (ground l)) (ascend a (wing k wedge)) F := by
  unfold shadow
  rw [dot_strike (k:=wt (ground l)+a+2) (a:=k) (by omega : wt (ground l)+(a+k+2)=_),
    third_strike rfl,
    dot_first (a:=k) (k:=wt (ground l)+a+1) (by omega : wt (ground l)+(a+k+2)=_),
    second_strike d rfl,
    dot_second (a:=k) (k:=wt (ground l)+a) (by omega : wt (ground l)+(a+k+2)=_),
    first_strike d rfl]

theorem shadow_pair_off {F : Labels l → ℚ} (d : depth 0 F) (ak : a < k)
    (ek : Even k) (bd : a+k ≤ l+1) :
    shadow (a+k) (strike k (strike a F)) = 0 := by
  rw [dot_pair_base d]
  exact dot_vanish (fun b hb => ascend_pair ak ek (by omega) (by omega))

theorem shadow_pair_diag {F : Labels l → ℚ} (d : depth 0 F) (ha : 0 < a)
    (ea : Even a) (bd : a+a ≤ l+1) :
    shadow (a+a) (strike a (strike a F)) = a*shadow 0 F := by
  have h : AntiForm (l:=l) (ascend a (ascend a wedge)) := (wedge_anti.fly _ _).fly _ _
  rw [dot_pair_base d,dot_ground F h,empty_eq_ascend _ ha ea bd]

theorem shadow_pair_first {F : Labels l → ℚ} (d : depth 0 F)
    (ea : Even a) (ek : Even k) (ha : 1 < a) (ak : a+1 < k) (bd : a+k+2 ≤ l) :
    shadow (a+k+1) (strike k (strike a F)) =
      -2*((a:ℚ)*k)*shadow 0 F := by
  have u : dot (wt (ground l)+1) (ascend a (ascend k wedge)) F = 0 :=
    dot_vanish fun b hb => ascend_pair (by omega) ek (by omega) (by omega)
  have h : AntiForm (l:=l) (vane a (ascend k wedge)) := (wedge_anti.fly _ _).fly _ _
  have h' : AntiForm (l:=l) (ascend a (vane k wedge)) := (wedge_anti.fly _ _).fly _ _
  have q := angular_one (ground l) ea ek ha ak bd (by omega)
  rw [wedge_ordered (ground_anti l),lead_below 1 wedge_anti (by omega)] at q
  rw [dot_pair_one d,u,dot_ground F h,dot_ground F h',zero_add,←add_mul,q]
  ring

theorem shadow_pair_second {F : Labels l → ℚ} (d : depth 0 F)
    (ea : Even a) (ek : Even k) (ha : 1 < a) (ak : a+1 < k) (bd : a+k+2 ≤ l) :
    shadow (a+k+2) (strike k (strike a F)) =
      -2*((a:ℚ)*k)*shadow 1 F -
        exceptional a k*((a:ℚ)*k)*dot (wt (ground l)+1) (lead 1 wedge) F +
        ((a:ℚ)*k)*twiceLoss a k *shadow 0 F := by
  have u : dot (wt (ground l)+2) (ascend a (ascend k wedge)) F = 0 :=
    dot_vanish fun b hb => ascend_pair (by omega) ek (by omega) (by omega)
  have h : AntiForm (l:=l) (wing a (ascend k wedge)) := (wedge_anti.fly _ _).fly _ _
  have h' : AntiForm (l:=l) (vane a (vane k wedge)) := (wedge_anti.fly _ _).fly _ _
  have h'' : AntiForm (l:=l) (ascend a (wing k wedge)) := (wedge_anti.fly _ _).fly _ _
  have q : dot (wt (ground l)+1) (vane a (ascend k wedge)) F +
      dot (wt (ground l)+1) (ascend a (vane k wedge)) F =
      -2*((a:ℚ)*k)*shadow 1 F -
        exceptional a k*((a:ℚ)*k)*dot (wt (ground l)+1) (lead 1 wedge) F := by
    unfold shadow dot
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [←add_mul,angular_one b ea ek ha ak bd ((mem_raw _).mp hb).le]
    ring
  rw [dot_pair_two d,u,dot_ground F h,dot_ground F h',dot_ground F h'']
  linear_combination q + shadow 0 F * angular_two ea ek (by omega) ak bd

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l N a k m : ℕ}

def odds (p : ℕ → ℚ) : ℕ → ℚ := fun i => if Odd i then p i else 0
def evens (p : ℕ → ℚ) : ℕ → ℚ := fun i => if Odd i then 0 else p i
def flipped (p : ℕ → ℚ) : ℕ → ℚ := odds p - evens p

lemma odds_evens (p : ℕ → ℚ) : p = odds p + evens p := by
  funext i
  simp only [odds,evens,Pi.add_apply]
  split <;> ring

lemma odds_sub (p q : ℕ → ℚ) : odds (p-q) = odds p - odds q := by
  funext i
  simp only [odds,Pi.sub_apply]
  split <;> ring

lemma evens_sub (p q : ℕ → ℚ) : evens (p-q) = evens p - evens q := by
  funext i
  simp only [evens,Pi.sub_apply]
  split <;> ring

lemma flipped_sub (p q : ℕ → ℚ) : flipped p - flipped q = flipped (p-q) := by
  rw [flipped,flipped,flipped,odds_sub,evens_sub]
  funext i
  simp only [Pi.sub_apply]
  ring

lemma self_sub_flipped (p : ℕ → ℚ) : p-flipped p = evens p + evens p := by
  funext i
  simp only [flipped,Pi.sub_apply,Pi.add_apply,odds,evens]
  split <;> ring

lemma gap_flip {p : ℕ → ℚ} (h : gap m p) : gap m (flipped p) := by
  intro i hi
  simp [flipped,odds,evens,h i hi]

lemma gap_even {p : ℕ → ℚ} (h : gap m p) : gap m (evens p) :=
  fun i hi => by simp [evens,h i hi]

lemma op_add_left (p q : ℕ → ℚ) (F : Labels l → ℚ) (b : Labels l) :
    op N (p+q) F b = op N p F b + op N q F b := by
  simp only [op,Pi.add_apply,add_mul,sum_add_distrib]

lemma op_delayed {p : ℕ → ℚ} {F G : Labels l → ℚ} {b : Labels l}
    (g : gap m p) (h : ∀ c, wt c + m ≤ wt b → F c = G c) :
    op N p F b = op N p G b := by
  refine sum_congr rfl fun u _ => ?_
  by_cases low : u.1+1 < m
  · rw [g _ low,zero_mul,zero_mul]
  · unfold moveTerm
    split
    next hh => rw [h _ (by have := fall_wt hh; omega)]
    next => rfl

lemma pure_at_scale {x y : Point l} {d : ℕ → ℚ}
    (mp : 0 < m) (budget : wt (ground l)+m+m+m ≤ N)
    (hd : d = grad (moment x.pt - moment y.pt)) (low : gap m d)
    (zx : depth 0 (normal x)) (zy : depth 0 (normal y))
    (base : depth 1 (normal x-normal y)) (b : Labels l)
    (size : wt b < wt (ground l)+m+m+m) :
    2*(normal x b-normal y b) = op N d (normal x+normal y) b := by
  have q : gap m (moment x.pt - moment y.pt) := by
    intro j hj
    by_cases h : j = 0
    · simp [moment,h]
    have e := low j hj
    rw [hd,grad] at e
    exact (div_eq_zero_iff.mp e).resolve_right (Nat.cast_ne_zero.mpr h)
  rw [hd]
  exact pure_midpoint mp budget rfl q zx zy base b size

structure Couple (l : ℕ) where
  x : Point l
  y : Point l
  p : ℕ → ℚ
  gapEq : grad (moment x.pt-moment y.pt) = p-flipped p
  zx : depth 0 (normal x)
  zy : depth 0 (normal y)
  base : depth 1 (normal x-normal y)

def Couple.panel (X : Couple l) := normal X.x + normal X.y

lemma Couple.low (X : Couple l) : depth 0 X.panel := by
  intro b hb
  rw [Couple.panel,Pi.add_apply,X.zx _ hb,X.zy _ hb,add_zero]

lemma Couple.orbit (X : Couple l) (ha : 0 < a)
    (budget : wt (ground l)+a+a+a ≤ N) (g : gap a (evens X.p))
    (b : Labels l) (hb : wt b < wt (ground l)+a+a+a) :
    normal X.x b-normal X.y b = op N (evens X.p) X.panel b := by
  have h : gap a (X.p-flipped X.p) := by
    rw [self_sub_flipped]
    intro i hi
    rw [Pi.add_apply,g _ hi,add_zero]
  have q := pure_at_scale ha budget X.gapEq.symm h X.zx X.zy X.base b hb
  rw [self_sub_flipped,op_add_left] at q
  unfold Couple.panel
  linear_combination q / 2

structure MatchPair (X Y : Couple l) : Prop where
  pm : grad (moment X.x.pt-moment Y.x.pt) = X.p-Y.p
  pm' : grad (moment X.y.pt-moment Y.y.pt) = flipped X.p-flipped Y.p
  same : depth 1 (normal X.x-normal Y.x)
  same' : depth 1 (normal X.y-normal Y.y)

def paired (N : ℕ) (X Y : Couple l) :=
  op N (odds (X.p-Y.p)) (X.panel+Y.panel) +
  op N (evens (X.p-Y.p))
    (op N (evens X.p) X.panel + op N (evens Y.p) Y.panel)

theorem facing (X Y : Couple l) (h : MatchPair X Y)
    (ha : 1 < a) (ak : a+1 < k)
    (budget : wt (ground l)+k+k+k ≤ N)
    (ga : gap a (evens X.p)) (ga' : gap a (evens Y.p)) (gk : gap k (X.p-Y.p))
    (b : Labels l) (hb : wt b ≤ wt (ground l)+a+k+2) :
    2*(X.panel b-Y.panel b) = paired N X Y b := by
  have p := pure_at_scale (show 0 < k by omega) budget h.pm.symm gk X.zx Y.zx
    h.same b (by omega)
  have e := h.pm'
  rw [flipped_sub] at e
  have r := pure_at_scale (show 0 < k by omega) budget e.symm (gap_flip gk) X.zy Y.zy
    h.same' b (by omega)
  have g : op N (evens (X.p-Y.p))
      (op N (evens X.p) X.panel + op N (evens Y.p) Y.panel) b =
      op N (evens (X.p-Y.p)) ((normal X.x-normal X.y)+(normal Y.x-normal Y.y)) b := by
    refine op_delayed (gap_even gk) (fun c hc => ?_)
    rw [Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
      X.orbit (N:=N) (by omega) (by omega) ga c (by omega),
      Y.orbit (N:=N) (by omega) (by omega) ga' c (by omega)]
  rw [paired,Pi.add_apply,g]
  rw [odds_evens (X.p-Y.p),op_add_left] at p
  rw [flipped,op_sub_left] at r
  simp only [Couple.panel,Pi.add_apply,op_add,op_sub] at p r ⊢
  linear_combination p+r

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l N a s k t : ℕ}

def row (N t : ℕ) (F : Labels l → ℚ) := shadow t (tall N F)

lemma row_congr {F G : Labels l → ℚ}
    (h : ∀ b, wt b ≤ wt (ground l)+t → F b = G b) :
    row N t F = row N t G := by
  refine sum_congr rfl fun b hb => congrArg (wedge b * ·) ?_
  exact fold_congr (layer_bound b) fun c hc => h c (hc.trans_eq ((mem_raw _).mp hb))

lemma row_zero {F : Labels l → ℚ} (h : depth s F) (lt : t < s) :
    row N t F = 0 := by
  refine sum_eq_zero fun b hb => ?_
  exact mul_eq_zero_of_right _ (tall_shifts F h b (by have := (mem_raw _).mp hb;omega))

lemma row_add (F G : Labels l → ℚ) :
    row N t (F+G) = row N t F + row N t G := by
  simp only [row,shadow,dot,tall,foldRows,Pi.add_apply,mul_add,sum_add_distrib]

lemma row_sub (F G : Labels l → ℚ) :
    row N t (F-G) = row N t F - row N t G := by
  simp only [row,shadow,dot,tall,foldRows,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma row_scale (q : ℚ) (F : Labels l → ℚ) :
    row N t (fun b => q * F b) = q * row N t F := by
  unfold row shadow dot tall foldRows
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm q]
  refine congrArg (wedge b * ·) ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ => mul_left_comm ..

lemma row_op (q : ℕ → ℚ) (F : Labels l → ℚ) :
    row N t (op N q F) =
      ∑ j ∈ range N, q (j+1) * row N t (snip (j+1) F) := by
  unfold row shadow dot tall foldRows
  simp only [snip_op,mul_sum]
  rw [sum_comm (s:=range N)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact sum_congr rfl fun c _ => by ring

lemma row_two {F : Labels l → ℚ} (d : depth s F) {q : ℕ → ℚ}
    (hq : gap a q) (q1 : q (a+1) = 0) (ha : 0 < a)
    (budget : a+2 ≤ N) (size : t ≤ s+a+2) :
    row N t (op N q F) =
      q a*row N t (snip a F) + q (a+2)*row N t (snip (a+2) F) := by
  rw [row_op]
  have sub : ({a-1,a+1} : Finset ℕ) ⊆ range N := by
    intro i hi
    simp only [mem_insert,mem_singleton,mem_range] at *
    omega
  rw [←sum_subset sub]
  · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton,Nat.sub_add_cancel ha]
  · intro j _ ne
    simp only [mem_insert,mem_singleton] at ne
    by_cases lt : j+1 < a
    · rw [hq _ lt,zero_mul]
    by_cases e : j+1 = a+1
    · rw [e,q1,zero_mul]
    rw [row_zero (snip_shifts (by omega : 0 < j+1) _ d) (by omega : t < s+(j+1)),mul_zero]

lemma row_one {F : Labels l → ℚ} (d : depth s F) {q : ℕ → ℚ}
    (hq : gap a q) (q1 : q (a+1) = 0) (ha : 0 < a)
    (budget : a+2 ≤ N) (size : t ≤ s+a+1) :
    row N t (op N q F) = q a*row N t (snip a F) := by
  rw [row_two d hq q1 ha budget (by omega : t ≤ _),
    row_zero (snip_shifts (by omega : 0 < a+2) _ d) (by omega : t < s+(a+2)),mul_zero,add_zero]

lemma snip_comm_op {a : ℕ} (q : ℕ → ℚ) (F : Labels l → ℚ) :
    snip a (op N q F) = op N q (snip a F) := by
  have e (u : Shock l) (b : Labels l) :
      moveTerm u (snip a F) b = ∑ i, moveTerm u (moveTerm (a-1,i) F) b := by
    by_cases j : u.1 < b u.2
    · simp only [moveTerm,snip,j,if_true]
    · simp [moveTerm,j]
  funext b
  change (∑ i, moveTerm (a-1,i) (op N q F) b) = _
  simp only [move_op]
  unfold op
  simp only [e,mul_sum]
  rw [sum_comm]

lemma snip_comm {a k : ℕ} (F : Labels l → ℚ) :
    snip a (snip k F) = snip k (snip a F) := by
  have e (u : Shock l) (b : Labels l) (z : ℕ) :
      moveTerm u (snip z F) b = ∑ i, moveTerm u (moveTerm (z-1,i) F) b := by
    by_cases j : u.1 < b u.2
    · simp only [moveTerm,snip,j,if_true]
    · simp [moveTerm,j]
  funext b
  change (∑ i, moveTerm (a-1,i) (snip k F) b) =
    ∑ i, moveTerm (k-1,i) (snip a F) b
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => moves_comm ..

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l N a s k t : ℕ}

lemma depth_add {F G : Labels l → ℚ} (d : depth s F) (e : depth s G) :
    depth s (F+G) := by
  intro b h
  rw [Pi.add_apply,d _ h,e _ h,add_zero]

lemma snip_add (a : ℕ) (F G : Labels l → ℚ) :
    snip a (F+G) = snip a F + snip a G := by
  funext b
  rw [Pi.add_apply,snip,snip,snip,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold moveTerm
  split <;> simp

lemma evens_next (p : ℕ → ℚ) (ea : Even a) : evens p (a+1) = 0 := by
  have odd : Odd (a+1) := by obtain ⟨j,rfl⟩ := ea;exact ⟨j,by omega⟩
  exact if_pos odd

lemma odds_next (p : ℕ → ℚ) (ea : Odd a) : odds p (a+1) = 0 := by
  have even : Even (a+1) := by obtain ⟨j,rfl⟩ := ea;exact ⟨j+1,by omega⟩
  exact if_neg (Nat.not_odd_iff_even.mpr even)

lemma evens_at (p : ℕ → ℚ) (ea : Even a) : evens p a = p a :=
  if_neg (Nat.not_odd_iff_even.mpr ea)

lemma odds_at (p : ℕ → ℚ) (ea : Odd a) : odds p a = p a := if_pos ea

lemma row_pair {F : Labels l → ℚ} (d : depth 0 F) {p q : ℕ → ℚ}
    (hp : gap k (evens p)) (hq : gap a (evens q))
    (ea : Even a) (ek : Even k) (ha : 0 < a) (ak : a < k)
    (budget : k+2 ≤ N) (size : t ≤ a+k+2) :
    row N t (op N (evens p) (op N (evens q) F)) =
      p k*(q a*row N t (snip k (snip a F)) +
        q (a+2)*row N t (snip k (snip (a+2) F))) +
      p (k+2)*(q a*row N t (snip (k+2) (snip a F))) := by
  have hqa : depth a (op N (evens q) F) := by simpa using (op_shifts (N:=N) hq d)
  have d₁ : depth k (snip k F) := by simpa using snip_shifts (by omega : 0 < k) _ d
  have d₂ : depth (k+2) (snip (k+2) F) := by simpa using snip_shifts (by omega : 0 < k+2) _ d
  have ea2 : Even (a+2) := ea.add (by exact ⟨1,rfl⟩)
  have ek2 : Even (k+2) := ek.add (by exact ⟨1,rfl⟩)
  rw [row_two hqa hp (evens_next p ek) (by omega) budget size,
    snip_comm_op,snip_comm_op,
    row_two d₁ hq (evens_next q ea) ha (by omega) (by omega : t ≤ _),
    row_one d₂ hq (evens_next q ea) ha (by omega) (by omega : t ≤ _),
    snip_comm (a:=a) (k:=k),snip_comm (a:=a+2) (k:=k),snip_comm (a:=a) (k:=k+2),
    evens_at p ek,evens_at q ea,evens_at p ek2,evens_at q ea2]

lemma row_paired (X Y : Couple l) (t : ℕ) :
    row N t (paired N X Y) =
      row N t (op N (odds (X.p-Y.p)) (X.panel+Y.panel)) +
      (row N t (op N (evens (X.p-Y.p)) (op N (evens X.p) X.panel)) +
      row N t (op N (evens (X.p-Y.p)) (op N (evens Y.p) Y.panel))) := by
  have q (F G : Labels l → ℚ) (p : ℕ → ℚ) :
      op N p (F+G) = op N p F + op N p G := funext (op_add p F G)
  rw [paired,row_add,q (op N _ X.panel),row_add]

structure TracePair (X Y : Couple l) (a k N : ℕ) : Prop extends MatchPair X Y where
  ha : 1 < a
  ea : Even a
  ek : Even k
  ak : a+1 < k
  slots : a+k+2 ≤ l
  budget : wt (ground l)+k+k+k ≤ N
  ga : gap a (evens X.p)
  ga' : gap a (evens Y.p)
  gk : gap k (X.p-Y.p)
  trace : ∀ t ≤ a+k+2, row N t X.panel = row N t Y.panel
  nz : row N 0 X.panel ≠ 0

theorem TracePair.zero {X Y : Couple l} (h : TracePair X Y a k N) (ht : t ≤ a+k+2) :
    row N t (paired N X Y) = 0 := by
  have q : row N t (paired N X Y) =
      row N t (fun b => 2*((X.panel-Y.panel) b)) := by
    apply row_congr
    exact fun b hb => (facing X Y h.toMatchPair h.ha h.ak h.budget h.ga h.ga' h.gk b
      (by omega)).symm
  rw [q,row_scale,row_sub,h.trace _ ht,sub_self,mul_zero]

lemma row_snip {F : Labels l → ℚ} (d : depth 0 F) (ha : 0 < a)
    (budget : wt (ground l)+t ≤ N) (size : t ≤ a+2) :
    row N t (snip a F) = shadow t (strike a (tall N F)) := by
  refine sum_congr rfl fun b hb => congrArg (wedge b * ·) ?_
  have eq := (mem_raw _).mp hb
  exact tall_snip _ d (by omega) ha (by omega)

lemma row_snipe {F : Labels l → ℚ} (d : depth 0 F) (ha : 0 < a) (hk : 0 < k)
    (budget : wt (ground l)+t ≤ N) (size : t ≤ a+k+2) :
    row N t (snip a (snip k F)) = shadow t (strike a (strike k (tall N F))) := by
  refine sum_congr rfl fun b hb => congrArg (wedge b * ·) ?_
  have eq := (mem_raw _).mp hb
  exact tall_double _ d (by omega) ha hk (by omega)

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l N a s k t : ℕ}

lemma row_top_odd {F : Labels l → ℚ} (d : depth 0 F) {p : ℕ → ℚ}
    (g : gap t (odds p)) (ht : Odd t)
    (slots : t ≤ l+1) (size : wt (ground l)+t+2 ≤ N) :
    row N t (op N (odds p) F) = p t*row N 0 F := by
  have z : 0 < t := by obtain ⟨j,hj⟩ := ht;omega
  rw [row_one d g (odds_next p ht) z (by omega) (by omega : t ≤ _),
    odds_at p ht,row_snip d z (by omega : wt (ground l)+t ≤ N) (by omega),
    shadow_odd (tall_shifts F d) z ht slots]
  rfl

lemma row_next_odd {F : Labels l → ℚ} (d : depth 0 F) {p : ℕ → ℚ}
    (g : gap t (odds p)) (ht : Odd t) (hp : 1 < t)
    (slots : t ≤ l) (size : wt (ground l)+t+2 ≤ N) :
    row N (t+1) (op N (odds p) F) =
      p t*(row N 1 F - ((t:ℚ)*(t+1)/2)*row N 0 F) := by
  rw [row_one d g (odds_next p ht) (by omega) (by omega) (by omega : t+1 ≤ _),
    odds_at p ht,row_snip d (by omega) (by omega : wt (ground l)+(t+1) ≤ N) (by omega),
    shadow_odd_next (tall_shifts F d) hp ht slots]
  rfl

lemma row_top_pair {F : Labels l → ℚ} (d : depth 0 F) {p q : ℕ → ℚ}
    (hp : gap k (evens p)) (hq : gap a (evens q))
    (ea : Even a) (ek : Even k) (ha : 1 < a) (ak : a+1 < k)
    (bd : a+k+2 ≤ l) (budget : wt (ground l)+a+k+2 ≤ N) :
    row N (a+k+1) (op N (evens p) (op N (evens q) F)) =
      p k*(q a*(-2*((a:ℚ)*k)*row N 0 F)) := by
  rw [row_pair d hp hq ea ek (by omega) (by omega) (by omega) (by omega : a+k+1 ≤ _),
    row_zero (snip_shifts (by omega : 0 < k) _
      (snip_shifts (by omega : 0 < a+2) F d)) (by omega : a+k+1 < _),
    row_zero (snip_shifts (by omega : 0 < k+2) _
      (snip_shifts (by omega : 0 < a) F d)) (by omega : a+k+1 < _),
    row_snipe d (by omega : 0 < k) (by omega : 0 < a)
      (by omega : wt (ground l)+(a+k+1) ≤ N) (by omega),
    shadow_pair_first (tall_shifts _ d) ea ek ha ak bd]
  unfold row
  ring

def tilt (N : ℕ) (F : Labels l → ℚ) :=
  dot (wt (ground l)+1) (lead 1 wedge) (tall N F)

lemma row_next_pair {F : Labels l → ℚ} (d : depth 0 F) {p q : ℕ → ℚ}
    (hp : gap k (evens p)) (hq : gap a (evens q))
    (ea : Even a) (ek : Even k) (ha : 1 < a) (ak : a+1 < k)
    (bd : a+k+2 ≤ l) (budget : wt (ground l)+a+k+2 ≤ N) :
    row N (a+k+2) (op N (evens p) (op N (evens q) F)) =
      p k*(q a*(-2*((a:ℚ)*k)*row N 1 F - exceptional a k*((a:ℚ)*k)*tilt N F +
        ((a:ℚ)*k)*twiceLoss a k*row N 0 F) +
        q (a+2)*(exceptional a k*k*row N 0 F)) := by
  have va : Even (a+2) := ea.add (by exact ⟨1,rfl⟩)
  have vk : Even (k+2) := ek.add (by exact ⟨1,rfl⟩)
  have x : row N (a+k+2) (snip (k+2) (snip a F)) = 0 := by
    rw [row_snipe d (by omega : 0 < k+2) (by omega : 0 < a)
      (by omega : wt (ground l)+(a+k+2) ≤ N) (by omega),
      show a+k+2=a+(k+2) by omega,
      shadow_pair_off (tall_shifts _ d) (by omega) vk (by omega)]
  have y : row N (a+k+2) (snip k (snip (a+2) F)) =
      exceptional a k*k*row N 0 F := by
    rw [row_snipe d (by omega : 0 < k) (by omega : 0 < a+2)
      (by omega : wt (ground l)+(a+k+2) ≤ N) (by omega),
      show a+k+2=a+2+k by omega]
    unfold exceptional row
    by_cases e : k = a+2
    · subst k
      rw [if_pos rfl,one_mul,shadow_pair_diag (tall_shifts _ d) (by omega) va (by omega)]
    · rw [if_neg e,zero_mul,zero_mul,shadow_pair_off (tall_shifts _ d) (by omega) ek (by omega)]
  rw [row_pair d hp hq ea ek (by omega) (by omega) (by omega) le_rfl,x,y,
    row_snipe d (by omega : 0 < k) (by omega : 0 < a)
      (by omega : wt (ground l)+(a+k+2) ≤ N) (by omega),
    shadow_pair_second (tall_shifts _ d) ea ek ha ak bd,mul_zero,mul_zero,add_zero]
  rfl

namespace TracePair

variable {X Y : Couple l}

lemma lower (h : TracePair X Y a k N) : gap (a+k+1) (odds (X.p-Y.p)) := by
  have ea := h.ea
  have ek := h.ek
  have ha := h.ha
  have ak := h.ak
  have bd := h.slots
  have budget := h.budget
  have hA : depth a (op N (evens X.p) X.panel) := by simpa using op_shifts (N:=N) h.ga X.low
  have hB : depth a (op N (evens Y.p) Y.panel) := by simpa using op_shifts (N:=N) h.ga' Y.low
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases o : Odd m
    · have g : gap m (odds (X.p-Y.p)) := fun i hi => ih _ hi (by omega)
      have lt : m < a+k := by
        have ne : m ≠ a+k := fun e => (Nat.not_odd_iff_even.mpr (ea.add ek)) (e ▸ o)
        omega
      have q := h.zero (by omega : m ≤ a+k+2)
      rw [row_paired,row_top_odd (depth_add X.low Y.low) g o (by omega) (by omega),
        row_zero (op_shifts (N:=N) (gap_even h.gk) hA) lt,
        row_zero (op_shifts (N:=N) (gap_even h.gk) hB) lt,add_zero,add_zero,
        row_add,←h.trace 0 (by omega),←two_mul] at q
      rw [odds_at _ o]
      exact (mul_eq_zero.mp q).resolve_right (mul_ne_zero (by norm_num) h.nz)
    · exact if_neg o

lemma same_a (h : TracePair X Y a k N) : X.p a = Y.p a :=
  sub_eq_zero.mp (h.gk _ (by have := h.ak;omega))

lemma parity (h : TracePair X Y a k N) : Odd (a+k+1) := by
  obtain ⟨j,e⟩ := h.ea.add h.ek
  exact ⟨j,by omega⟩

theorem odd_jump (h : TracePair X Y a k N) :
    (X.p-Y.p) (a+k+1) = 2*((a:ℚ)*k)*X.p a*(X.p k-Y.p k) := by
  have ht := h.ha
  have ak := h.ak
  have bd := h.slots
  have bn := h.budget
  have budget : wt (ground l)+a+k+2 ≤ N := by omega
  have q := h.zero (by omega : a+k+1 ≤ a+k+2)
  rw [row_paired,row_top_odd (depth_add X.low Y.low) h.lower h.parity (by omega) (by omega),
    row_top_pair X.low (gap_even h.gk) h.ga h.ea h.ek ht ak bd budget,
    row_top_pair Y.low (gap_even h.gk) h.ga' h.ea h.ek ht ak bd budget,
    row_add,←h.trace 0 (by omega),←h.same_a,show (X.p-Y.p) k=X.p k-Y.p k by rfl] at q
  apply mul_right_cancel₀ (show 2*row N 0 X.panel ≠ 0 from mul_ne_zero (by norm_num) h.nz)
  linear_combination q

end TracePair
end YoungAlternant
namespace YoungAlternant
namespace TracePair
open Finset
variable {l N a k : ℕ} {X Y : Couple l}

theorem balance (h : TracePair X Y a k N) (n : ℚ)
    (tx : tilt N X.panel = n*row N 0 X.panel)
    (ty : tilt N Y.panel = n*row N 0 Y.panel)
    (change : X.p k ≠ Y.p k) :
    2*(a:ℚ)*X.p a*(twiceLoss a k-((a:ℚ)+k+1)*(a+k+2)-exceptional a k*n) +
    exceptional a k*(X.p (a+2)+Y.p (a+2)) = 0 := by
  have ht := h.ha
  have ak := h.ak
  have bd := h.slots
  have bn := h.budget
  have budget : wt (ground l)+a+k+2 ≤ N := by omega
  have q := h.zero (le_refl (a+k+2))
  rw [row_paired,
    row_next_odd (depth_add X.low Y.low) h.lower h.parity (by omega) (by omega) (by omega),
    row_next_pair X.low (gap_even h.gk) h.ga h.ea h.ek ht ak bd budget,
    row_next_pair Y.low (gap_even h.gk) h.ga' h.ea h.ek ht ak bd budget,
    h.odd_jump,row_add,row_add,tx,ty,←h.trace 0 (by omega),←h.trace 1 (by omega),
    ←h.same_a,show (X.p-Y.p) k=X.p k-Y.p k by rfl] at q
  push_cast at q
  have non : ((X.p k-Y.p k)*(k:ℚ)*row N 0 X.panel) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr change) (Nat.cast_ne_zero.mpr (by omega))) h.nz
  apply mul_right_cancel₀ non
  linear_combination q

theorem adjacent (h : TracePair X Y a k N) (n : ℚ)
    (tx : tilt N X.panel = n*row N 0 X.panel)
    (ty : tilt N Y.panel = n*row N 0 Y.panel)
    (active : X.p a ≠ 0) (change : X.p k ≠ Y.p k) : k = a+2 := by
  by_contra off
  have q := h.balance n tx ty change
  unfold twiceLoss exceptional at q
  rw [if_neg off] at q
  have ha := h.ha
  have non : -((a:ℚ)^2)*X.p a*((a:ℚ)+4*k+4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) active) (by positivity)
  apply non
  linear_combination q

theorem resonance (h : TracePair X Y a k N) (n : ℚ)
    (tx : tilt N X.panel = n*row N 0 X.panel)
    (ty : tilt N Y.panel = n*row N 0 Y.panel)
    (active : X.p a ≠ 0) (change : X.p k ≠ Y.p k) :
    k = a+2 ∧
    12*(X.p (a+2)+Y.p (a+2)-((a:ℚ)+1)*a*X.p a/12) =
      (a:ℚ)*(24*n+60*a^2+144*a-(a+2)*(a+1)^2)*X.p a := by
  have e := h.adjacent n tx ty active change
  refine ⟨e,?_⟩
  have q := h.balance n tx ty change
  unfold twiceLoss exceptional at q
  rw [if_pos e,e] at q
  push_cast at q
  linear_combination 12*q

end TracePair
end YoungAlternant
namespace YoungAlternant

open Finset
variable {l m k : ℕ}

def swing (D : YoungDiagram) (v : ℕ) : ℚ :=
  ∑ c ∈ D.cells, ((boxContent c+1/2)^v - (boxContent c-1/2)^v)

def cents (D : YoungDiagram) := grad (swing D)

lemma swing_transpose (D : YoungDiagram) (v : ℕ) :
    swing D.transpose v = -((-1:ℚ)^v)*swing D v := by
  unfold swing YoungDiagram.transpose
  simp only [Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : boxContent ((Equiv.prodComm ℕ ℕ) c) = -boxContent c := by
    rcases c with ⟨i,j⟩
    simp [boxContent,Equiv.prodComm_apply]
  rw [h,show -boxContent c+1/2=(-1)*(boxContent c-1/2) by ring,
    show -boxContent c-1/2=(-1)*(boxContent c+1/2) by ring,mul_pow,mul_pow]
  ring

lemma cents_transpose (D : YoungDiagram) :
    cents D.transpose = flipped (cents D) := by
  funext i
  simp only [cents,grad,flipped,Pi.sub_apply,odds,evens,swing_transpose]
  rcases Nat.even_or_odd i with h|h
  · rw [if_neg (Nat.not_odd_iff_even.mpr h),if_neg (Nat.not_odd_iff_even.mpr h),h.neg_one_pow]
    ring
  · rw [if_pos h,if_pos h,h.neg_one_pow]
    ring

def drift (D : YoungDiagram) (v i : ℕ) :=
  boxPow D i * (((1:ℚ)/2)^(v-i) - (-(1:ℚ)/2)^(v-i)) * v.choose i

lemma swing_triangle (D : YoungDiagram) (k : ℕ) :
    swing D (k+1) = (∑ i ∈ range k, drift D (k+1) i) + ((k:ℚ)+1) * boxPow D k := by
  unfold swing drift
  simp only [sub_eq_add_neg (boxContent _) (1/2:ℚ),←neg_div]
  rw [sum_sub_distrib,shift_pow,shift_pow,←sum_sub_distrib,sum_range_succ,sum_range_succ]
  simp only [Nat.sub_self,Nat.add_sub_cancel_left,pow_zero,pow_one,Nat.choose_succ_self_right,
    Nat.cast_add,Nat.cast_one]
  simp_rw [←sub_mul,←mul_sub]
  ring

lemma cents_triangle (D : YoungDiagram) (k : ℕ) :
    cents D (k+1) =
      (∑ i ∈ range k, drift D (k+1) i)/((k:ℚ)+1) + boxPow D k := by
  rw [cents,grad,swing_triangle,Nat.cast_add,Nat.cast_one]
  field_simp

lemma cents_agree (D E : YoungDiagram)
    (h : ∀ i < k, boxPow D i = boxPow E i) :
    gap (k+1) (cents D-cents E) := by
  intro j hj
  rw [Pi.sub_apply]
  cases j with
  | zero => simp [cents,grad]
  | succ j =>
    rw [cents_triangle,cents_triangle,h j (by omega),sub_eq_zero]
    have eq : (∑ i ∈ range j, drift D (j+1) i) =
        ∑ i ∈ range j, drift E (j+1) i := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [drift,drift,h i (by omega)]
    rw [eq]

lemma cents_disagree (D E : YoungDiagram)
    (h : ∀ i < k, boxPow D i = boxPow E i) (ne : boxPow D k ≠ boxPow E k) :
    cents D (k+1) ≠ cents E (k+1) := by
  have eq : (∑ i ∈ range k, drift D (k+1) i) =
      ∑ i ∈ range k, drift E (k+1) i := by
    refine sum_congr rfl fun i hi => ?_
    rw [drift,drift,h i (mem_range.mp hi)]
  rw [cents_triangle,cents_triangle,eq]
  exact fun e => ne (add_left_cancel e)

lemma drift_parity (D : YoungDiagram) {v i : ℕ} (hv : Even v) (hi : Even i) :
    drift D v i = 0 := by
  have even : Even (v-i) := by
    obtain ⟨j,rfl⟩ := hv
    obtain ⟨k,rfl⟩ := hi
    exact ⟨j-k,by omega⟩
  unfold drift
  rw [neg_div,even.neg_pow,sub_self,mul_zero,zero_mul]

lemma drift_early (D : YoungDiagram) (o : ∀ i < k, Odd i → boxPow D i = 0)
    {v i : ℕ} (hv : Even v) (hi : i < k) : drift D v i = 0 := by
  rcases Nat.even_or_odd i with e|e
  · exact drift_parity D hv e
  · rw [drift,o i hi e,zero_mul,zero_mul]

lemma cents_first (D : YoungDiagram) (odd : Odd k)
    (o : ∀ i < k, Odd i → boxPow D i = 0) :
    cents D (k+1) = boxPow D k := by
  have e : Even (k+1) := by obtain ⟨j,rfl⟩ := odd; exact ⟨j+1,by omega⟩
  rw [cents_triangle,sum_eq_zero (fun i hi => drift_early D o e (mem_range.mp hi)),
      zero_div,zero_add]

lemma cents_initial (D : YoungDiagram)
    (o : ∀ i < k, Odd i → boxPow D i = 0) :
    gap (k+1) (evens (cents D)) := by
  intro j hj
  rcases Nat.even_or_odd j with e|e
  · rw [evens_at _ e]
    cases j with
    | zero => simp [cents,grad]
    | succ j =>
      have h : Odd j := by obtain ⟨u,he⟩ := e;exact ⟨u-1,by omega⟩
      rw [cents_first D h (fun i hi => o i (by omega)),o j (by omega) h]
  · exact if_pos e

lemma choose_three_aux (k : ℕ) :
    ((k+3).choose k:ℚ) = ((k:ℚ)+3)*(k+2)*(k+1)/6 := by
  rw [Nat.choose_symm_add]
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (k+2) 2)
  have p := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (k+1) 1)
  rw [Nat.choose_one_right] at p
  push_cast at e p
  linear_combination -e/3 - ((k:ℚ)+3)*p/6

lemma cents_two (D : YoungDiagram) (odd : Odd k)
    (o : ∀ i < k, Odd i → boxPow D i = 0) :
    cents D (k+1+2) = boxPow D (k+2) + ((k:ℚ)+2)*(k+1)*boxPow D k/24 := by
  have e : Even (k+1) := by obtain ⟨j,rfl⟩ := odd; exact ⟨j+1,by omega⟩
  have e' : Even (k+3) := e.add (by exact ⟨1,rfl⟩)
  rw [show k+1+2=k+2+1 by omega,cents_triangle,sum_range_succ,sum_range_succ,
    sum_eq_zero (fun i hi => drift_early D o e' (mem_range.mp hi)),
    drift_parity D e' e,zero_add,add_zero,drift,choose_three_aux,
    show k+3-k=3 by omega]
  push_cast
  field_simp
  ring

end YoungAlternant
namespace YoungAlternant
open Finset
variable {l N m : ℕ}

def portrait (D : YoungDiagram) (l : ℕ) := centered (nodes D l)

lemma moment_shift (D : YoungDiagram) (hl : D.rowLen (l+1) = 0) (k : ℕ) :
    moment (portrait D l).pt k =
      moment (centered (ground l)).pt k + swing D k := by
  unfold swing
  rw [← betaCells_sum D _ hl (fun c => (c+1/2)^k - (c-1/2)^k)]
  unfold betaCells moment
  rw [sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ range (D.rowLen i),
      ((betaContent ⟨i,j⟩+1/2)^k-(betaContent ⟨i,j⟩-1/2)^k)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [portrait,centered,nodes]
  generalize D.rowLen i.val = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    unfold betaContent ground
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (show i.val ≤ l by omega)]
    rw [show (n:ℚ)+1+(l-(i.val:ℚ))-l-1/2 = n-(i.val:ℚ)+1/2 by ring,
      show (n:ℚ)+(l-(i.val:ℚ))-l-1/2=n-(i.val:ℚ)-1/2 by ring]
    ring

lemma moment_match (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0) :
    grad (moment (portrait D l).pt - moment (portrait E l).pt) = cents D-cents E := by
  funext k
  rw [grad,Pi.sub_apply,moment_shift D hl,moment_shift E hl',Pi.sub_apply,cents,cents,grad,grad]
  ring

lemma normal_anti (x : Point l) : AntiForm (normal x) := by
  intro σ b
  have e : pure x.pt (b ∘ σ) = ((Equiv.Perm.sign σ:ℤ):ℚ)*pure x.pt b :=
    Matrix.det_permute σ (Matrix.of fun i j => x.pt j ^ b i)
  rw [normal,normal,e,mul_left_comm]

lemma ground_layer {F : Labels l → ℚ} (d : depth 0 F) {b : Labels l}
    (w : wt b ≤ wt (ground l)) (n : wt b ≤ N) :
    tall N F b = F b := by
  have bound : b ∈ box l N := by
    rw [mem_box]
    exact fun i => (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans n
  unfold tall foldRows
  rw [sum_eq_single_of_mem b bound]
  · have e : mass (layer l b) b = 1 := prod_eq_one fun i _ => fl_top _ _
    rw [e,one_mul]
  · intro c _ ne
    by_cases z : mass (layer l b) c = 0
    · rw [z,zero_mul]
    · have le (i) : c i ≤ b i := by
        by_contra! lt
        exact z (prod_eq_zero (mem_univ i) (fl_zero _ lt))
      obtain ⟨i,h⟩ := Function.ne_iff.mp ne
      have lt : wt c < wt b :=
        sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,lt_of_le_of_ne (le i) h⟩
      rw [d c (by omega),mul_zero]

lemma profile_base (D E : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (hl' : E.rowLen (l+1) = 0)
    (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r) :
    depth 1 (normal (portrait D l)-normal (portrait E l)) := by
  intro b hb
  have bd : wt b ≤ wt (ground l) := by omega
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases inj : Function.Injective b
  · obtain ⟨c,σ,h,rfl⟩ := sort_exists inj
    rw [wt_perm] at bd
    obtain rfl := ground_of_le h bd
    rw [normal_anti _ σ,normal_anti _ σ]
    congr 1
    have eq := total_of_profile D E hl hl' hn g 0
    rw [ground_total,ground_total] at eq
    rw [←ground_layer (normal_anti _).low le_rfl le_rfl,
      ←ground_layer (normal_anti (portrait E l)).low le_rfl le_rfl]
    exact (tall_normal _ _ le_rfl).trans (eq.trans (tall_normal _ _ le_rfl).symm)
  · rw [(normal_anti _).vanish b inj,(normal_anti _).vanish b inj]

lemma betaCount_transpose (D : YoungDiagram) (r : ℕ) : betaCount D.transpose r = betaCount D r := by
  unfold betaCount
  rw [publishedDeletions_transpose]

lemma ample (D : YoungDiagram) (h : D.cells.card ≤ l) : D.rowLen (l+1) = 0 :=
  Nat.eq_zero_of_le_zero
    ((D.rowLen_anti _ _ (show D.cells.card ≤ l+1 by omega)).trans (betaPadding_card _).le)

def mates (D : YoungDiagram) (h : D.cells.card ≤ l) : Couple l where
  x := portrait D l
  y := portrait D.transpose l
  p := cents D
  gapEq := by
    rw [moment_match _ _ (ample D h) (ample D.transpose (by rwa [young_card_transpose])),
      cents_transpose]
  zx := (normal_anti _).low
  zy := (normal_anti _).low
  base := profile_base _ _ (ample D h) (ample D.transpose (by rwa [young_card_transpose]))
    (young_card_transpose _).symm (fun _ _ => (betaCount_transpose _ _).symm)

lemma matching (D E : YoungDiagram) (h : D.cells.card ≤ l)
    (h' : E.cells.card ≤ l) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r) :
    MatchPair (mates D h) (mates E h') := by
  have u := ample D h
  have v := ample E h'
  have u' := ample D.transpose (show D.transpose.cells.card ≤ l by rwa [young_card_transpose])
  have v' := ample E.transpose (show E.transpose.cells.card ≤ l by rwa [young_card_transpose])
  refine ⟨moment_match _ _ u v,?_,profile_base _ _ u v hn g,?_⟩
  · have e := moment_match _ _ u' v'
    rw [cents_transpose,cents_transpose] at e
    exact e
  · refine profile_base _ _ u' v' (by rw [young_card_transpose,young_card_transpose,hn]) ?_
    intro r hr
    rw [young_card_transpose] at hr
    rw [betaCount_transpose,betaCount_transpose,g _ hr]

end YoungAlternant
namespace YoungAlternant
open Finset Matrix
variable {l N a k t : ℕ}

lemma ascends_minor (x b : Labels l) :
    ascend 1 (minor x) b = ((wt x:ℚ)-wt b)*minor x b := by
  have part (σ : Equiv.Perm (Fin (l+1))) (i : Fin (l+1)) :
      ((x i : ℚ) - b (σ i)) * ∏ j, hit (x j) (b (σ j)) =
        ∏ j, hit (x j) (place b (σ i) 1 (σ j)) := by
    rw [←mul_prod_erase univ (fun j => hit (x j) (b (σ j))) (mem_univ i),
      ←mul_prod_erase univ (fun j => hit (x j) (place b (σ i) 1 (σ j))) (mem_univ i),
      ←mul_assoc]
    simp only [place,Function.update_self,hit_raise]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (σ.injective.ne (mem_erase.mp hj).1)])
  have weight (σ : Equiv.Perm (Fin (l+1))) :
      (wt x : ℚ) - wt b = ∑ i, ((x i : ℚ)-b (σ i)) := by
    rw [sum_sub_distrib]
    unfold wt
    rw [Nat.cast_sum,Nat.cast_sum,Equiv.sum_comp σ (fun i => (b i:ℚ))]
  unfold ascend fly minor alt
  simp only [one_mul,Matrix.det_apply',Matrix.of_apply]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [←mul_sum,mul_left_comm ((wt x:ℚ)-wt b),weight σ,sum_mul,
    ←Equiv.sum_comp σ (fun i => ∏ j, hit (x j) (place b i 1 (σ j)))]
  exact congrArg (_ * ·) (sum_congr rfl fun i _ => (part σ i).symm)

lemma tilt_move (F : Labels l → ℚ) :
    tilt N F = dot (wt (ground l)) (ascend 1 (tall N F)) wedge := by
  rw [tilt,dot_comm,dot_lead rfl]

lemma tilt_value (D : YoungDiagram) (hl : D.rowLen (l+1) = 0)
    (bd : wt (ground l)+1 ≤ N) :
    tilt N (normal (portrait D l)) = D.cells.card*row N 0 (normal (portrait D l)) := by
  rw [tilt_move,row,shadow,dot_comm (wt (ground l)+0)]
  apply dot_scale
  intro b hb
  have e : ascend 1 (tall N (normal (portrait D l))) b = ascend 1 (minor (nodes D l)) b :=
    fly_congr _ fun c hc => tall_normal _ _ (by omega)
  rw [e,ascends_minor,nodes_wt D hl,hb,portrait,tall_normal _ _ (by omega),
    show ((wt (ground l)+D.cells.card:ℕ):ℚ)-↑(wt (ground l)) = D.cells.card by push_cast;ring]

lemma tilt_panel (D : YoungDiagram) (h : D.cells.card ≤ l) (bd : wt (ground l)+1 ≤ N) :
    tilt N (mates D h).panel = D.cells.card*row N 0 (mates D h).panel := by
  have e : ∀ F G : Labels l → ℚ, tilt N (F+G) = tilt N F + tilt N G := by
    intros
    simp only [tilt,dot,tall,foldRows,Pi.add_apply,mul_add,sum_add_distrib]
  have h' : D.transpose.cells.card ≤ l := by rwa [young_card_transpose]
  change tilt N (normal (portrait D l)+normal (portrait D.transpose l)) =
      D.cells.card*row N 0 (normal (portrait D l)+normal (portrait D.transpose l))
  rw [e,row_add,tilt_value D (ample D h) bd,
    tilt_value D.transpose (ample D.transpose h') bd,young_card_transpose,mul_add]

lemma row_value (D : YoungDiagram) (bd : wt (ground l)+t ≤ N) :
    row N t (normal (portrait D l)) = ((l+1).factorial:ℚ)*total D l t := by
  have e : row N t (normal (portrait D l)) = shadow t (minor (nodes D l)) := by
    refine sum_congr rfl fun b hb => congrArg (wedge b * ·) ?_
    exact tall_normal _ _ (((mem_raw _).mp hb).trans_le bd)
  rw [e]
  exact dot_alt (m:=t) (fun j i => hit (nodes D l i) j)

lemma panel_value (D : YoungDiagram) (h : D.cells.card ≤ l) (bd : wt (ground l)+t ≤ N) :
    row N t (mates D h).panel = 2*((l+1).factorial:ℚ)*total D l t := by
  have h' : D.transpose.cells.card ≤ l := by rwa [young_card_transpose]
  have q := total_of_profile D.transpose D (ample _ h') (ample _ h)
    (young_card_transpose D) (fun r _ => betaCount_transpose D r) t
  change row N t (normal (portrait D l)+normal (portrait D.transpose l)) = _
  rw [row_add,row_value D bd,row_value D.transpose bd,q]
  ring

lemma panel_nz (D : YoungDiagram) (h : D.cells.card ≤ l) (bd : wt (ground l) ≤ N) :
    row N 0 (mates D h).panel ≠ 0 := by
  rw [panel_value D h bd,ground_total]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (ground_pos D (ample D h)).ne'

theorem tableau_pair (D E : YoungDiagram) (h : D.cells.card ≤ l)
    (h' : E.cells.card ≤ l) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r)
    {j : ℕ} (hj : Odd j) (hk : Odd k) (jk : j < k)
    (eq : ∀ i < k, boxPow D i = boxPow E i)
    (o : ∀ i < j, Odd i → boxPow D i = 0)
    (sl : j+1+(k+1)+2 ≤ l) (bd : wt (ground l)+(k+1)+(k+1)+(k+1) ≤ N) :
    TracePair (mates D h) (mates E h') (j+1) (k+1) N := by
  have eo : ∀ i < j, Odd i → boxPow E i = 0 := by
    intro i hi odd
    rw [←eq i (by omega),o i hi odd]
  obtain ⟨u,hu⟩ := hj
  obtain ⟨v,hv⟩ := hk
  refine ⟨matching D E h h' hn g, by omega, ⟨u+1,by omega⟩, ⟨v+1,by omega⟩,
    by omega,sl, bd, cents_initial D o,cents_initial E eo,cents_agree D E eq,?_,
    panel_nz D h (by omega)⟩
  intro t ht
  have b : wt (ground l)+t ≤ N := by omega
  rw [panel_value D h b,panel_value E h' b,total_of_profile D E (ample D h) (ample E h') hn g]

end YoungAlternant
namespace YoungAlternant

open Finset
variable {j k : ℕ}

theorem odd_resonance (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r)
    (hj : Odd j) (hk : Odd k) (jk : j < k)
    (eq : ∀ i < k, boxPow D i = boxPow E i)
    (o : ∀ i < j, Odd i → boxPow D i = 0)
    (nz : boxPow D j ≠ 0) (ne : boxPow D k ≠ boxPow E k) :
    k = j+2 ∧
    12 * (boxPow D (j+2) + boxPow E (j+2)) =
      ((j:ℚ)+1) * (24*D.cells.card + 60*((j:ℚ)+1)^2 + 144*((j:ℚ)+1) -
        ((j:ℚ)+3) * ((j:ℚ)+2)^2) * boxPow D j := by
  let l := D.cells.card + (j+1+(k+1)+2)
  let N := wt (ground l)+(k+1)+(k+1)+(k+1)
  have h : D.cells.card ≤ l := by unfold l;omega
  have h' : E.cells.card ≤ l := by omega
  have b : wt (ground l)+1 ≤ N := by unfold N;omega
  have s := tableau_pair D E h h' hn g hj hk jk eq o (by unfold l;omega)
    (show wt (ground l)+(k+1)+(k+1)+(k+1) ≤ N from le_rfl)
  have tx := tilt_panel D h b
  have ty := tilt_panel E h' b
  rw [←hn] at ty
  have active : (mates D h).p (j+1) ≠ 0 := by
    change cents D (j+1) ≠ 0
    rw [cents_first D hj o]
    exact nz
  obtain ⟨u,q⟩ := s.resonance _ tx ty active (cents_disagree D E eq ne)
  refine ⟨by omega,?_⟩
  have eo : ∀ i < j, Odd i → boxPow E i = 0 :=
    fun i hi hodd => (eq i (by omega)).symm.trans (o i hi hodd)
  simp only [mates,cents_two D hj o,cents_two E hj eo,cents_first D hj o,←eq j jk] at q
  push_cast at q
  linear_combination q

theorem odd_resonance_int (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card,
      (publishedDeletions D r).ncard = (publishedDeletions E r).ncard)
    (hj : Odd j) (hk : Odd k) (jk : j < k)
    (eq : ∀ i < k, diagonalSum D i = diagonalSum E i)
    (o : ∀ i < j, Odd i → diagonalSum D i = 0)
    (nz : diagonalSum D j ≠ 0) (ne : diagonalSum D k ≠ diagonalSum E k) :
    k = j+2 ∧
    12 * (diagonalSum D (j+2) + diagonalSum E (j+2)) =
      ((j:ℤ)+1) * (24*D.cells.card + 60*((j:ℤ)+1)^2 + 144*((j:ℤ)+1) -
        ((j:ℤ)+3) * ((j:ℤ)+2)^2) * diagonalSum D j := by
  have c : ∀ i < k, boxPow D i = boxPow E i := by
    intro i hi
    rw [←diagonal_cast,←diagonal_cast,eq i hi]
  have z : ∀ i < j, Odd i → boxPow D i = 0 := by
    intro i hi oo
    rw [←diagonal_cast,o i hi oo,Int.cast_zero]
  have q : ∀ r ≤ D.cells.card, betaCount D r = betaCount E r :=
    fun r hr => congrArg (Nat.cast : ℕ → ℚ) (g r hr)
  have nz' : boxPow D j ≠ 0 := by rw [←diagonal_cast];exact Int.cast_ne_zero.mpr nz
  have ne' : boxPow D k ≠ boxPow E k := by
    rw [←diagonal_cast,←diagonal_cast]
    exact (Int.cast_injective (α:=ℚ)).ne ne
  obtain ⟨u,r⟩ := odd_resonance D E hn q hj hk jk c z nz' ne'
  refine ⟨u,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  simp only [diagonal_cast]
  exact r

theorem oriented_resonance (D E : YoungDiagram) (hn : D.cells.card = E.cells.card)
    (g : ∀ r ≤ D.cells.card,
      (publishedDeletions D r).ncard = (publishedDeletions E r).ncard)
    (s : ℤ) (sign : s = 1 ∨ s = -1)
    (hj : Odd j) (hk : Odd k) (jk : j < k)
    (eq : ∀ i < k, diagonalSum D i = s^i * diagonalSum E i)
    (o : ∀ i < j, Odd i → diagonalSum D i = 0)
    (nz : diagonalSum D j ≠ 0) (ne : diagonalSum D k ≠ s^k * diagonalSum E k) :
    k = j+2 ∧
    12 * (diagonalSum D (j+2) + s^(j+2) * diagonalSum E (j+2)) =
      ((j:ℤ)+1) * (24*D.cells.card + 60*((j:ℤ)+1)^2 + 144*((j:ℤ)+1) -
        ((j:ℤ)+3) * ((j:ℤ)+2)^2) * diagonalSum D j := by
  rcases sign with rfl|rfl
  · simp only [one_pow,one_mul] at eq ne ⊢
    exact odd_resonance_int D E hn g hj hk jk eq o nz ne
  · rw [←diagonal_transpose] at ne ⊢
    exact odd_resonance_int D E.transpose (hn.trans (young_card_transpose E).symm)
      (fun i hi => (g i hi).trans (publishedDeletions_transpose _ _).symm) hj hk jk
      (fun i hi => (eq i hi).trans (diagonal_transpose _ _).symm) o nz ne

end YoungAlternant

open YoungAlternant in
theorem exact_content_H3 :
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card = (c i.succ).cells.card+1}.ncard
  let C (D : YoungDiagram) (i : ℕ) := ∑ p ∈ D.cells, ((p.2 : ℤ) - p.1)^i
  let d (D : YoungDiagram) := (D.cells.filter fun p => (p.2 : ℤ) - p.1 = 0).card
  ∀ n (D E : YoungDiagram), D.cells.card = n → E.cells.card = n →
    (∀ i ≤ n, g D i = g E i) → ∀ s : ℤ, s = 1 ∨ s = -1 →
    ∀ k : ℕ, k ≤ 2 * min (d D) (d E) →
    (∀ i < k, C D i = s^i * C E i) → Odd k →
    ∀ j < k, Odd j → C D j ≠ 0 → (∀ i < j, Odd i → C D i = 0) →
    C D k ≠ s^k * C E k → k = j+2 ∧
    12 * (C D (j+2) + s^(j+2) * C E (j+2)) =
      ((j:ℤ)+1) * (24*n + 60*((j:ℤ)+1)^2 + 144*((j:ℤ)+1) -
        ((j:ℤ)+3) * ((j:ℤ)+2)^2) * C D j := by
  intro g C d n D E hD hE hg s hs k _ h hk j jk hj nz o ne
  subst n
  exact oriented_resonance D E hE.symm hg s hs hj hk jk h o nz ne

theorem OMA.solution : OMA.R_mo_444983_R1_H3_R1_H2_R1.H3 := exact_content_H3
