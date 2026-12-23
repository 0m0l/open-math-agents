import Mathlib

/-!
# Counting the strict orders of all distances between n points on a line

Source: https://mathoverflow.net/questions/352785 (Arseniy Akopyan)
Credit: @asternberg

A permutation assigns the distinct ranks 0 through n choose 2 minus one to the
unordered pairs of indices. We count ranks, so two configurations inducing the
same order count once. The discussion of chambers divided by n! suggests
indexing the points in increasing order. We give both that count (sorted true)
and the count for arbitrary labels (sorted false).

The answer is the finite recurrence countOrders. Its tests use integers only.
For each possible order, try the allowed orientations of the differences.
Rows impose positivity of every oriented difference and strict increase in rank
order. Each projection retains constraints independent of the first coordinate
and pairs every lower bound with every upper bound. With no coordinates left,
the list must be empty. This is strict Fourier–Motzkin elimination.

Related work includes Fedor Petrov's arrangement observation in the comments
and Beck, Bogart and Pham on combinatorially different Golomb rulers.
The formula here gives a direct finite count for every n, without searching
over real point configurations or assuming a maximum length for a ruler.
-/

namespace OMA.S_mo_352785

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Ranking (n : ℕ) := Edge n ≃ Fin (Fintype.card (Edge n))
abbrev Row (n : ℕ) := Fin n → ℤ

noncomputable def gap {n : ℕ} (x : Fin n → ℝ) (e : Edge n) : ℝ :=
  |x e.val.2 - x e.val.1|

def realizable {n : ℕ} (sorted : Bool) (σ : Ranking n) : Prop :=
  ∃ x : Fin n → ℝ, Function.Injective x ∧ (sorted = true → StrictMono x) ∧
    ∀ e f : Edge n, σ e < σ f → gap x e < gap x f

def diffRow {n : ℕ} (o : Edge n → Bool) (e : Edge n) : Row n :=
  let d : Row n := fun i => (if i = e.val.2 then 1 else 0) - (if i = e.val.1 then 1 else 0)
  if o e then d else -d

def rows {n : ℕ} (σ : Ranking n) (o : Edge n → Bool) : Finset (Row n) :=
  Finset.univ.image (diffRow o) ∪
    ((Finset.univ : Finset (Edge n × Edge n)).filter (fun p => σ p.1 < σ p.2)).image
      (fun p => diffRow o p.2 - diffRow o p.1)

def combine {n : ℕ} (u v : Row (n+1)) : Row n :=
  fun i => u 0 * v i.succ - v 0 * u i.succ

def project {n : ℕ} (S : Finset (Row (n+1))) : Finset (Row n) :=
  (S.filter fun u => u 0 = 0).image (fun u i => u (Fin.succ i)) ∪
  ((S.filter fun u => 0 < u 0) ×ˢ (S.filter fun v => v 0 < 0)).image
    (fun p => combine p.1 p.2)

def passes : (n : ℕ) → Finset (Row n) → Bool
  | 0, S => decide (S = ∅)
  | n + 1, S => passes n (project S)

def test {n : ℕ} (sorted : Bool) (σ : Ranking n) : Bool :=
  if sorted then passes n (rows σ (fun _ => true))
  else decide (∃ o : Edge n → Bool, passes n (rows σ o) = true)

noncomputable def countOrders (n : ℕ) (sorted : Bool) : ℕ :=
  (Finset.univ.filter fun σ : Ranking n => test sorted σ = true).card

theorem main : ∀ (n : ℕ) (sorted : Bool),
    (∀ σ : Ranking n, realizable sorted σ ↔ test sorted σ = true) ∧
    {σ : Ranking n | realizable sorted σ}.ncard = countOrders n sorted := by
  sorry

end OMA.S_mo_352785
