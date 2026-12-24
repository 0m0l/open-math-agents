import Mathlib

namespace OMA.S_mo_254753

open Finset
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Graph (n : ℕ) := Finset (Edge n)

def cut {n : ℕ} (H : Graph n) (A : Finset (Fin n)) : Graph n :=
  H.filter fun e => decide (e.val.1 ∈ A) ≠ decide (e.val.2 ∈ A)

def shores (n : ℕ) := (univ : Finset (Finset (Fin n))).filter fun A => A.Nonempty ∧ A ≠ univ

def atLeast {n : ℕ} (G : Graph n) (k : ℕ) : Prop :=
  ∀ A ∈ shores n, k ≤ (cut G A).card

noncomputable def levelGraphs {n : ℕ} (H : Graph n) (k : ℕ) : Finset (Graph n) := by
  classical
  exact H.powerset.filter fun G => atLeast G k ∧ ¬atLeast G (k+1)

def forbidden {n : ℕ} (H : Graph n) (k : ℕ) : Finset (Graph n) :=
  (shores n).biUnion fun A =>
    ((cut H A).powerset.filter fun B => B.card < k).image fun B => cut H A \ B

def avoid {n : ℕ} (H : Graph n) (j : ℕ) (F : Graph n) : List (Graph n) → ℤ
  | [] => ((H \ F).card.choose j : ℤ)
  | W :: ws => avoid H j F ws - avoid H j (F ∪ W) ws

noncomputable def countAt {n : ℕ} (H : Graph n) (k j : ℕ) : ℤ :=
  avoid H j ∅ (forbidden H k).toList - avoid H j ∅ (forbidden H (k+1)).toList

noncomputable def massAt {n : ℕ} (H : Graph n) (k j : ℕ) (p : ℝ) : ℝ :=
  (countAt H k j : ℝ) * p^j * (1-p)^(H.card-j)

def weight {n : ℕ} (H G : Graph n) (p : ℝ) : ℝ :=
  p^G.card * (1-p)^(H.card-G.card)

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n) (H : Graph n) (k : ℕ),
    (∀ j, countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 < ∑ G ∈ levelGraphs H k, weight H G p →
      (∑ G ∈ levelGraphs H k, (G.card : ℝ) * weight H G p) /
        (∑ G ∈ levelGraphs H k, weight H G p) =
      (∑ j ∈ range (H.card+1), (j : ℝ) * massAt H k j p) /
        (∑ j ∈ range (H.card+1), massAt H k j p)) := by
  sorry

end OMA.S_mo_254753
