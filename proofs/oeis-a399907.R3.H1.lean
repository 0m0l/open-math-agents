import OMAReductions.R_oeis_a399907_R3

/-!
Positivity for the greedy quasi-barrycade of Dębski et al. (arXiv:2609.18476).
OEIS A399907, formalized by Sudharsan Rajendiran, reduction R3 by
@HilbertsProgram42 (#329921). Credit to @jh005479-sudo for the stronger
row_positive_injective theorem and the gap observation in R2 (#164370).
Here we propagate just the existence of arbitrarily long free intervals.
-/

open OMA.S_oeis_a399907 Finset Filter

private def Gaps (F : Set ℕ) : Prop :=
  ∀ b w, ∃ s ≥ b, ∀ x ∈ F, x < s ∨ s + w < x

private lemma entry_eq (F : Set ℕ) (k : ℕ) :
    rowWith F k = sInf {m : ℕ | 0 < m ∧ m ∉ pre F k ∧ (pre F k).sum + m ∉ F} := by
  have len : (pre F k).length = k := by induction k <;> simp [pre, *]
  simp [rowWith, pre, len]

private lemma entry_ok {F : Set ℕ} (hF : Gaps F) (k : ℕ) :
    0 < rowWith F k ∧ rowWith F k ∉ pre F k := by
  let l := pre F k
  obtain ⟨s, hs, free⟩ := hF (l.sum * 2 + 1) 0
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum + m ∉ F}.Nonempty :=
    ⟨s - l.sum, by omega, fun h => by have := List.le_sum_of_mem h; omega, fun h => by have := free _ h; omega⟩
  rw [entry_eq]
  exact (Nat.sInf_mem h).imp_right And.left

private lemma mem (F : Set ℕ) {i j : ℕ} (h : i < j) : rowWith F i ∈ pre F j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pre, List.mem_append, ← entry_eq, List.mem_singleton]
    exact (Nat.lt_succ_iff_lt_or_eq.1 h).imp ih (congrArg _)

private lemma add_row {F : Set ℕ} (hF : Gaps F) : Gaps (F ∪ psums (rowWith F)) := by
  intro b w
  let S k := ∑ i ∈ range (k + 1), rowWith F i
  have mono : Monotone S := fun i j h => sum_le_sum_of_subset (range_mono (by omega))
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((Function.Injective.of_lt_imp_ne (f := rowWith F) fun i j h e =>
    (entry_ok hF j).2 (e ▸ mem F h)).nat_tendsto_atTop.eventually_gt_atTop (2*w+1))
  obtain ⟨s, hs, free⟩ := hF (b + S K + 1) (2*w + 1)
  by_contra hn
  push_neg at hn
  obtain ⟨x, hx | ⟨i, hi⟩, h1, h2⟩ := hn s (by omega)
  · have := free x hx; omega
  obtain ⟨y, hy | ⟨j, hj⟩, h3, h4⟩ := hn (s+w+1) (by omega)
  · have := free y hy; omega
  change x = S i at hi
  change y = S j at hj
  have := mono.reflect_lt (show S K < S i by omega)
  have := hK (i+1) (by omega)
  have : S (i+1) = S i + rowWith F (i+1) := sum_range_succ _ _
  have : S (i+1) ≤ S j := mono (mono.reflect_lt (by omega))
  omega

private lemma gaps_forb (n : ℕ) : Gaps (forb n) :=
  n.rec (fun b _ => ⟨b, le_rfl, fun _ => False.elim⟩) fun _ => add_row

theorem OMA.solution : OMA.R_oeis_a399907_R3.H1 := fun n k =>
  (entry_ok (gaps_forb _) k).1
