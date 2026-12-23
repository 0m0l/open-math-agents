import OMAStatements.S_mo_31767


/-! For each `n ≤ 8` and `k ≤ n` the image of the weight-`k` vectors under `x ↦ lexIdx n x + 1` is
computed to be exactly `{1, …, C(n, k)}` and the number of such vectors is `C(n, k)`; equal
cardinalities then give injectivity. -/

open Finset
theorem OMA.M31767.bij_of {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) (c : ℕ)
    (h : (univ.filter p).image f = Icc 1 c ∧ (univ.filter p).card = c) :
    Set.BijOn f {x | p x} (Set.Icc 1 c) := by
  have := (card_image_iff.1 (by rw [h.1, Nat.card_Icc, h.2]; simp)).bijOn_image
  rw [← coe_image, h.1] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_31767.main := by
  intro n hn k hk
  interval_cases n <;> interval_cases k <;>
    exact OMA.M31767.bij_of _ _ _ (by decide +kernel)
