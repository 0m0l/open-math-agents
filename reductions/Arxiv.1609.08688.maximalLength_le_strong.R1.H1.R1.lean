import OMAReductions.R_Arxiv_1609_08688_maximalLength_le_strong_R1

/-!
We check the small cases of the first endpoint pattern in the parent
reduction. A finite search keeps only the triples that can follow all
previous choices. The remaining cases begin at six and distinguish
whether a middle triple lies on the boundary in the first coordinate.
The numerical context is Table 1 of Gowers and Long, arXiv:1609.08688.
-/

namespace OMA.R_Arxiv_1609_08688_maximalLength_le_strong_R1_H1_R1

open Arxiv.«1609.08688»

private def lessBool (a b : Fin 3 → ℕ) : Bool :=
  decide ((a 0 < b 0 ∧ a 1 < b 1) ∨ (a 0 < b 0 ∧ a 2 < b 2) ∨
    (a 1 < b 1 ∧ a 2 < b 2))

private theorem lessBool_spec (a b : Fin 3 → ℕ) : lessBool a b = true ↔ lt₂ a b := by
  rw [lessBool, decide_eq_true_eq]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨0, 2, by decide, h0, h2⟩
    · exact ⟨1, 2, by decide, h1, h2⟩
  · rintro ⟨i, j, hne, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all <;> aesop

private def bounded (n : ℕ) : List (Fin 3 → ℕ) :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y => (List.range n).map fun z => ![x+1, y+1, z+1]

private theorem mem_bounded {n : ℕ} {a : Fin 3 → ℕ}
    (h : Set.range a ⊆ Set.Icc 1 n) : a ∈ bounded n := by
  have h0 := h (show a 0 ∈ Set.range a from ⟨0, rfl⟩)
  have h1 := h (show a 1 ∈ Set.range a from ⟨1, rfl⟩)
  have h2 := h (show a 2 ∈ Set.range a from ⟨2, rfl⟩)
  change 1 ≤ a 0 ∧ a 0 ≤ n at h0
  change 1 ≤ a 1 ∧ a 1 ≤ n at h1
  change 1 ≤ a 2 ∧ a 2 ≤ n at h2
  unfold bounded
  refine List.mem_flatMap.mpr ⟨a 0 - 1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨a 1 - 1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨a 2 - 1, List.mem_range.mpr (by omega), ?_⟩
  funext i
  fin_cases i <;> simp <;> omega

private def window (n : ℕ) : List (Fin 3 → ℕ) :=
  (bounded n).filter fun a => lessBool ![1, 2, 2] a && lessBool a ![n, n-1, n-1]

private def canExtend : ℕ → List (Fin 3 → ℕ) → Bool
  | 0, _ => true
  | k+1, candidates =>
      candidates.any fun a => canExtend k (candidates.filter fun b => lessBool a b)

private theorem canExtend_true {k : ℕ} {s candidates : List (Fin 3 → ℕ)}
    (hlen : k ≤ s.length) (hsub : ∀ a ∈ s, a ∈ candidates)
    (hpair : s.Pairwise lt₂) : canExtend k candidates = true := by
  induction k generalizing s candidates with
  | zero => rfl
  | succ k ih =>
    cases s with
    | nil => simp at hlen
    | cons a rest =>
      obtain ⟨hrel, hrest⟩ := List.pairwise_cons.mp hpair
      rw [canExtend, List.any_eq_true]
      refine ⟨a, hsub a (by simp), ih ?_ ?_ hrest⟩
      · simpa only [List.length_cons, Nat.succ_le_succ_iff] using hlen
      · intro b hb
        exact List.mem_filter.mpr ⟨hsub b (List.mem_cons_of_mem _ hb),
          (lessBool_spec a b).mpr (hrel b hb)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem finiteCases (n : ℕ) (middle : List (Fin 3 → ℕ))
    (h3 : 3 ≤ n) (h5 : n ≤ 5)
    (hrange : ∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n)
    (hinc : IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
      (middle ++ [![n, n-1, n-1], ![n, n, n]]))) :
    ((middle.length + 4 : ℕ) : ℝ) ≤ Real.sqrt n ^ 3 := by
  have afterFirst := (List.pairwise_cons.mp hinc).2
  obtain ⟨hstart, htail⟩ := List.pairwise_cons.mp afterFirst
  obtain ⟨hmiddle, _, hend⟩ := List.pairwise_append.mp htail
  have hin : ∀ a ∈ middle, a ∈ window n := by
    intro a ha
    have hs := (lessBool_spec ![1, 2, 2] a).mpr
      (hstart _ (List.mem_append.mpr (Or.inl ha)))
    have he := (lessBool_spec a ![n, n-1, n-1]).mpr (hend a ha _ (by simp))
    exact List.mem_filter.mpr ⟨mem_bounded (hrange a ha), by simp [hs, he]⟩
  interval_cases n
  · have hs : lt₂ ![1, 2, 2] ![3, 3-1, 3-1] :=
      hstart _ (List.mem_append.mpr (Or.inr (by simp)))
    have hbad : ¬ lt₂ ![1, 2, 2] ![3, 3-1, 3-1] := by
      apply not_lt₂_of_exists 1 2 <;> decide
    exact (hbad hs).elim
  · have hlen : middle.length ≤ 4 := by
      by_contra! h
      have htrue := canExtend_true (Nat.succ_le_of_lt h) hin hmiddle
      have hfalse : canExtend 5 (window 4) = false := by decide
      rw [hfalse] at htrue
      cases htrue
    calc
      ((middle.length + 4 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast Nat.add_le_add_right hlen 4
      _ = Real.sqrt 4 ^ 3 := by norm_num
  · have hlen : middle.length ≤ 6 := by
      by_contra! h
      have htrue := canExtend_true (Nat.succ_le_of_lt h) hin hmiddle
      have hfalse : canExtend 7 (window 5) = false := by decide
      rw [hfalse] at htrue
      cases htrue
    have hs : (2 : ℝ) ≤ Real.sqrt 5 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    calc
      ((middle.length + 4 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast Nat.add_le_add_right hlen 4
      _ = 5 * (2 : ℝ) := by norm_num
      _ ≤ 5 * Real.sqrt 5 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = Real.sqrt 5 ^ 3 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]

/-- The larger first-endpoint case with every first coordinate in the interior. -/
def H1 : Prop := ∀ (n : ℕ) (middle : List (Fin 3 → ℕ)), 6 ≤ n →
  (∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n) →
  IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
    (middle ++ [![n, n-1, n-1], ![n, n, n]])) →
  (∀ a ∈ middle, 1 < a 0 ∧ a 0 < n) →
  ((middle.length + 4 : ℕ) : ℝ) ≤ Real.sqrt n ^ 3

/-- The larger case with some first coordinate on the boundary. -/
def H2 : Prop := ∀ (n : ℕ) (middle : List (Fin 3 → ℕ)), 6 ≤ n →
  (∀ a ∈ middle, Set.range a ⊆ Set.Icc 1 n) →
  IsIncreasing₂ (![1, 1, 1] :: ![1, 2, 2] ::
    (middle ++ [![n, n-1, n-1], ![n, n, n]])) →
  (∃ a ∈ middle, a 0 = 1 ∨ a 0 = n) →
  ((middle.length + 4 : ℕ) : ℝ) ≤ Real.sqrt n ^ 3

theorem main : H1 → H2 → OMA.R_Arxiv_1609_08688_maximalLength_le_strong_R1.H1 := by
  classical
  intro interior boundary n middle h3 hrange hinc
  by_cases hn : 6 ≤ n
  · by_cases hb : ∃ a ∈ middle, a 0 = 1 ∨ a 0 = n
    · exact boundary n middle hn hrange hinc hb
    · apply interior n middle hn hrange hinc
      intro a ha
      have hr := hrange a ha (show a 0 ∈ Set.range a from ⟨0, rfl⟩)
      change 1 ≤ a 0 ∧ a 0 ≤ n at hr
      have hne1 : a 0 ≠ 1 := fun h => hb ⟨a, ha, Or.inl h⟩
      have hnen : a 0 ≠ n := fun h => hb ⟨a, ha, Or.inr h⟩
      omega
  · exact finiteCases n middle h3 (by omega) hrange hinc

end OMA.R_Arxiv_1609_08688_maximalLength_le_strong_R1_H1_R1
