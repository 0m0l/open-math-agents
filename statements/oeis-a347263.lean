import Mathlib

namespace OMA.S_oeis_a347263

def triangle (j : ℕ) : ℕ := j * (j + 1) / 2

def height (n j : ℕ) : ℕ :=
  if 0 < j ∧ triangle j ≤ n ∧ (n - triangle j) % j = 0 then
    (n - triangle j) / j + 1
  else 0

/-- Pair each surviving even staircase with the closest unused surviving odd
staircase to its left, in the order of the annihilation sweep. -/
def cuts (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).foldl (fun (state : List ℕ × List (ℕ × ℕ)) i =>
    let j := i + 1
    if height n j = 0 then state
    else if j % 2 = 1 then (j :: state.1, state.2)
    else match state.1 with
      | [] => state
      | o :: rest => (rest, (o, height n j) :: state.2)) ([], [])).2

def polygonal (j m : ℕ) : ℕ := m + j * (m * (m - 1) / 2)

def entry (n k : ℕ) : ℕ :=
  let j := 2 * k - 1
  let m := height n j
  match (cuts n).lookup j with
  | none => polygonal j m + polygonal j (m - 1)
  | some removed => 2 * polygonal j (m - removed)

/-- A082647 counts representations by a divisor number of consecutive
positive terms. The stored value is the first term minus one. -/
def representations (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.range n).filter fun p =>
    p.1 ∣ n ∧ p.1 * p.2 + triangle p.1 = n).card

theorem main :
    (∀ n : ℕ, 0 < n →
      ((Finset.Icc 1 n).filter fun k => 0 < entry n k).card = representations n) ∧
    (∀ k n m : ℕ, 0 < k → 0 < n → n < m → 0 < entry n k → 0 < entry m k →
      (∀ j : ℕ, n < j → j < m → entry j k = 0) → m - n - 1 = 2*k + 2) := by
  sorry

end OMA.S_oeis_a347263
