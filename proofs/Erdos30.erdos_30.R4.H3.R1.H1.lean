import OMAReductions.R_Erdos30_erdos_30_R4_H3_R1

open Finset

private def hit (M w a x : ℕ) : ℕ :=
  if (a ≤ x ∧ x < a + w) ∨ x + M < a + w then 1 else 0

private def site (M a t : ℕ) := if a + t ≤ M then a + t else a + t - M

private lemma shiftWindow {M w a : ℕ} (hw : w ≤ M) (ha : a ∈ Icc 1 M)
    (f : ℕ → ℕ) :
    (∑ x ∈ Icc 1 M, hit M w a x * f x) = ∑ t ∈ range w, f (site M a t) := by
  rw [mem_Icc] at ha
  simp only [hit, ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun t _ => site M a t) ?_ ?_ ?_ (by intros; rfl)
  · intro t ht
    simp only [mem_range] at ht
    simp only [mem_filter, mem_Icc, site]
    split <;> omega
  · intro i hi j hj e
    simp only [mem_range] at hi hj
    unfold site at e
    split_ifs at e <;> omega
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    by_cases h : a ≤ x
    · refine ⟨x - a, mem_range.mpr (by omega), ?_⟩
      unfold site
      split <;> omega
    · refine ⟨x + M - a, mem_range.mpr (by omega), ?_⟩
      unfold site
      split <;> omega

private lemma overlap {M w a b : ℕ} (hw : w ≤ M) (ha : a ∈ Icc 1 M)
    (hb : b ∈ Icc 1 M) (hab : a < b) :
    (∑ x ∈ Icc 1 M, hit M w a x * hit M w b x) =
      (w - (b - a)) + (w - (M - (b - a))) := by
  rw [shiftWindow hw ha (hit M w b)]
  rw [mem_Icc] at ha hb
  have h₁ : (range w).filter (fun t => b - a ≤ t) = Ico (b - a) w := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have h₂ : (range w).filter (fun t => t < w - (M - (b - a))) =
      range (w - (M - (b - a))) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ t ∈ range w, ((if b - a ≤ t then 1 else 0) +
        (if t < w - (M - (b - a)) then 1 else 0)) := by
      refine sum_congr rfl ?_
      intro t ht
      rw [mem_range] at ht
      unfold hit site
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, h₁, h₂]
      simp

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R4_H3_R1.H1 := by
  intro M w A _ hw hA
  let F := hit M w
  let C := fun x => ∑ a ∈ A, F a x
  let B := fun a b => ∑ x ∈ Icc 1 M, F a x * F b x
  let T := fun a b : ℕ => if a < b then (w - (b - a)) + (w - (M - (b - a))) else 0
  have mass (a : ℕ) (ha : a ∈ A) : (∑ x ∈ Icc 1 M, F a x) = w := by
    simpa [F] using shiftWindow hw (hA ha) (fun _ => 1)
  have total : (∑ x ∈ Icc 1 M, C x) = A.card * w := by
    unfold C
    rw [sum_comm, sum_congr rfl mass]
    simp
  have pair (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      B a b = (if a = b then w else 0) + T a b + T b a := by
    rcases lt_trichotomy a b with h | h | h
    · simpa [T, h, h.ne, h.not_gt] using overlap hw (hA ha) (hA hb) h
    · subst b
      simp only [T, lt_irrefl, ↓reduceIte, add_zero]
      rw [← mass a ha]
      refine sum_congr rfl ?_
      intro x _
      simp only [F, hit]
      split <;> simp
    · have e : B a b = B b a := by unfold B; simp_rw [mul_comm]
      rw [e]
      simpa [T, h, h.ne', h.not_gt] using overlap hw (hA hb) (hA ha) h
  have moment : (∑ x ∈ Icc 1 M, C x ^ 2) =
      A.card * w + 2 * ∑ a ∈ A, ∑ b ∈ A, T a b := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ A, B a b := by
        -- Expand the left factor first so that the outer index is the first argument of B.
        simp only [C, sq, sum_mul]
        simp only [mul_sum, B]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ A, ((if a = b then w else 0) + T a b + T b a) :=
        sum_congr rfl fun a ha => sum_congr rfl (pair a ha)
      _ = _ := by
        simp only [sum_add_distrib]
        rw [show (∑ a ∈ A, ∑ b ∈ A, T b a) = ∑ a ∈ A, ∑ b ∈ A, T a b from sum_comm]
        simp [sum_ite_eq, two_mul, add_assoc]
  have cs := sq_sum_le_card_mul_sum_sq (s := Icc 1 M) (f := C)
  rw [total, moment, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_id] at cs
  rw [sum_filter, sum_product]
  exact cs
