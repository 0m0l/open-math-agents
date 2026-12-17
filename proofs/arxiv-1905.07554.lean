import OMAStatements.S_arxiv_1905_07554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hG h0 n xs hlen hxs y hy
  have Q : ∀ (ys : List L) (k : ℕ) (w : L), ys.length ≤ k → (∀ x ∈ ys, x ∈ G 0) → w ∈ G k →
      ys.foldr (fun x z => ⁅x, z⁆) w ∈ G (k - ys.length) := by
    intro ys
    induction ys with
    | nil => intro k w _ _ hw; simpa using hw
    | cons x rest ih =>
      intro k w hl hall hw
      simp only [List.length_cons] at hl ⊢
      have hin := ih k w (by omega) (fun z hz => hall z (List.mem_cons_of_mem x hz)) hw
      have := hG 0 (k - rest.length) (Or.inr (by omega)) x (hall x List.mem_cons_self) _ hin
      simp only [List.foldr_cons]
      have e : 0 + (k - rest.length) - 1 = k - (rest.length + 1) := by omega
      rw [e] at this
      exact this
  match xs, hlen with
  | x :: rest, hlen =>
    simp only [List.length_cons] at hlen
    have hin := Q rest n y (by omega) (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hy
    rw [show n - rest.length = 0 by omega] at hin
    simp only [List.foldr_cons]
    exact h0 x (hxs x List.mem_cons_self) _ hin
