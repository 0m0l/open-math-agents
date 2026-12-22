import Mathlib

/-!
Source: https://oeis.org/A324249
The entries are the dropping times, greater than five, of the odd integers
listed in https://oeis.org/A324248. A reduced Collatz step applies 3x+1
and divides out all factors of two.

We verify the entire published 59-term prefix, and the comment that the
dropping time itself does not depend only on the residue modulo 256.
Neither finite assertion requires the general Collatz conjecture.
-/
namespace OMA.S_oeis_a324249

/-- Divide out factors of two; the input is positive and its value provides
sufficient fuel since each division strictly decreases a positive even integer. -/
def stripTwos : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwos fuel (n / 2) else n

def reducedStep (n : ℕ) : ℕ :=
  stripTwos (3 * n + 1) (3 * n + 1)

def trajectory (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => reducedStep (trajectory n k)

/-- The least positive number of reduced steps needed to get below the start. -/
def DropsAt (n k : ℕ) : Prop :=
  0 < k ∧ trajectory n k < n ∧ ∀ j : Fin k, n ≤ trajectory n j.val

def starts : List ℕ :=
  [27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255,
   283,287,303,319,327,347,359,367,383,411,415,423,447,463,479,487,495,507,511,
   539,543,559,575,583,603,615,623,639,667,671,679,703,719,735,743,751,763,767,795,799]

def times : List ℕ :=
  [37,35,34,34,32,28,26,19,9,25,13,18,8,8,19,7,12,17,8,15,6,8,13,13,6,10,
   6,7,9,9,6,25,7,10,12,17,6,11,8,8,10,6,6,10,7,8,14,15,24,8,51,8,6,15,13,
   12,10,17,8]

/-- The complete published prefix, and failure of periodicity modulo 256. -/
theorem main :
    ((List.range 399).map (fun j => 2 * j + 3)).filter
      (fun n => (List.range 6).all (fun k => n ≤ trajectory n k)) = starts ∧
    starts.length = 59 ∧ times.length = 59 ∧
    (∀ i : Fin 59, 5 < times[i.val]! ∧ DropsAt starts[i.val]! times[i.val]!) ∧
    (∃ n m k l : ℕ, n % 2 = 1 ∧ m % 2 = 1 ∧ n % 256 = m % 256 ∧ 5 < k ∧ 5 < l ∧
      DropsAt n k ∧ DropsAt m l ∧ k ≠ l) := by sorry

end OMA.S_oeis_a324249
