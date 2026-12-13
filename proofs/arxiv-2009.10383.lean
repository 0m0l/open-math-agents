import OMAStatements.S_arxiv_2009_10383
import Mathlib

namespace OMA.Aux200910383

open OMA.S_arxiv_2009_10383

theorem iter_mem (M L1 L2 : ℝ) (g : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hg : InClass M L1 L2 g)
    (y : ℕ → ℕ) : ∀ t, iter g 0 y t ∈ Set.Icc (0:ℝ) M := by
  intro t
  induction t with
  | zero =>
    show g 0 (y 0) ∈ Set.Icc (0:ℝ) M
    exact hg.1 0 ⟨le_rfl, hM⟩ (y 0)
  | succ t ih =>
    show g (iter g 0 y t) (y (t + 1)) ∈ Set.Icc (0:ℝ) M
    exact hg.1 _ ih (y (t + 1))

theorem main_aux (M L1 L2 : ℝ) (m g h : ℝ → ℕ → ℝ) (hM : 0 ≤ M) (hL1 : 0 ≤ L1)
    (hL2 : 0 ≤ L2) (hL : L1 + L2 < 1) (hg : InClass M L1 L2 g) (hh : InClass M L1 L2 h)
    (t : ℕ) (y : ℕ → ℕ) (ynext : ℕ) :
    |f m g t y ynext - f m h t y ynext| ≤
      2 * ((ynext:ℝ) + M) / (1 - L1) * supDist M g h := by
  have h1L : 0 < 1 - L1 := by linarith
  have hne : 1 - L1 ≠ 0 := h1L.ne'
  have hbdd : BddAbove (Set.range fun p : Set.Icc (0:ℝ) M × ℕ =>
      |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hg.1 p.1 p.1.2 p.2
    have h2 := hh.1 p.1 p.1.2 p.2
    show |g p.1 p.2 - h p.1 p.2| ≤ M
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hD : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ n : ℕ, |g x n - h x n| ≤ supDist M g h := by
    intro x hx n
    exact le_ciSup hbdd ((⟨x, hx⟩ : Set.Icc (0:ℝ) M), n)
  have hD0 : 0 ≤ supDist M g h := le_trans (abs_nonneg _) (hD 0 ⟨le_rfl, hM⟩ 0)
  generalize supDist M g h = D at hD hD0 ⊢
  have hGm := iter_mem M L1 L2 g hM hg y
  have hHm := iter_mem M L1 L2 h hM hh y
  have hE := div_mul_cancel₀ D hne
  have hE0 : 0 ≤ D / (1 - L1) := div_nonneg hD0 h1L.le
  have hdiff : ∀ s, |iter g 0 y s - iter h 0 y s| ≤ D / (1 - L1) := by
    intro s
    induction s with
    | zero =>
      have h0 : |g 0 (y 0) - h 0 (y 0)| ≤ D := hD 0 ⟨le_rfl, hM⟩ (y 0)
      show |g 0 (y 0) - h 0 (y 0)| ≤ D / (1 - L1)
      nlinarith [mul_nonneg hE0 hL1]
    | succ s ih =>
      have ha := hg.2 (iter g 0 y s) (hGm s) (iter h 0 y s) (hHm s) (y (s + 1)) (y (s + 1))
      have hb := hD (iter h 0 y s) (hHm s) (y (s + 1))
      have hsplit := abs_sub_le (g (iter g 0 y s) (y (s + 1))) (g (iter h 0 y s) (y (s + 1)))
        (h (iter h 0 y s) (y (s + 1)))
      have hz : |((y (s + 1) : ℕ) : ℝ) - ((y (s + 1) : ℕ) : ℝ)| = 0 := by simp
      rw [hz, mul_zero, add_zero] at ha
      have hmul : L1 * |iter g 0 y s - iter h 0 y s| ≤ L1 * (D / (1 - L1)) :=
        mul_le_mul_of_nonneg_left ih hL1
      show |g (iter g 0 y s) (y (s + 1)) - h (iter h 0 y s) (y (s + 1))| ≤ D / (1 - L1)
      nlinarith
  have hGH := hdiff t
  have hG := hGm t
  have hH := hHm t
  have hY : (0:ℝ) ≤ (ynext : ℝ) := Nat.cast_nonneg _
  have key : f m g t y ynext - f m h t y ynext =
      (iter g 0 y t - iter h 0 y t) * (2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t) := by
    unfold OMA.S_arxiv_2009_10383.f
    ring
  rw [key, abs_mul]
  have h2 : |2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((ynext:ℝ) + M) := by
    rw [abs_le]
    constructor <;> linarith [hG.1, hG.2, hH.1, hH.2]
  calc |iter g 0 y t - iter h 0 y t| * |2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t|
      ≤ (D / (1 - L1)) * (2 * ((ynext:ℝ) + M)) := mul_le_mul hGH h2 (abs_nonneg _) hE0
    _ = 2 * ((ynext:ℝ) + M) / (1 - L1) * D := by ring

end OMA.Aux200910383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y ynext
  exact OMA.Aux200910383.main_aux M L1 L2 m g h hM hL1 hL2 hL hg hh t y ynext
