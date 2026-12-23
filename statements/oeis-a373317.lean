import Mathlib

/-!
Source: https://oeis.org/A373317 (definition, examples, and the completeness
argument of Michael S. Branicky, June 3, 2024).

Use short-scale English names without spaces, hyphens or the word and, as in the
entry's program. Include both end cuts, as in its definition. Standard
scale names through vigintillion cover positive integers below 10^66.
The theorem also covers any extension of these scale names whose
alphabetical weight per scale name is at most 216, the bound in the
entry's argument. The parameter supplies names beyond vigintillion.
-/
namespace OMA.S_oeis_a373317

def ranks (s : List Char) : List ℕ :=
  s.map (fun c => c.toNat - 'a'.toNat + 1)

def units : List (List Char) :=
  [[], ['o', 'n', 'e'], ['t', 'w', 'o'], ['t', 'h', 'r', 'e', 'e'], ['f', 'o', 'u', 'r'], ['f', 'i', 'v', 'e'], ['s', 'i', 'x'], ['s', 'e', 'v', 'e', 'n'], ['e', 'i', 'g', 'h', 't'], ['n', 'i', 'n', 'e'],
   ['t', 'e', 'n'], ['e', 'l', 'e', 'v', 'e', 'n'], ['t', 'w', 'e', 'l', 'v', 'e'], ['t', 'h', 'i', 'r', 't', 'e', 'e', 'n'], ['f', 'o', 'u', 'r', 't', 'e', 'e', 'n'], ['f', 'i', 'f', 't', 'e', 'e', 'n'],
   ['s', 'i', 'x', 't', 'e', 'e', 'n'], ['s', 'e', 'v', 'e', 'n', 't', 'e', 'e', 'n'], ['e', 'i', 'g', 'h', 't', 'e', 'e', 'n'], ['n', 'i', 'n', 'e', 't', 'e', 'e', 'n']]

def tens : List (List Char) :=
  [[], [], ['t', 'w', 'e', 'n', 't', 'y'], ['t', 'h', 'i', 'r', 't', 'y'], ['f', 'o', 'r', 't', 'y'], ['f', 'i', 'f', 't', 'y'], ['s', 'i', 'x', 't', 'y'], ['s', 'e', 'v', 'e', 'n', 't', 'y'],
   ['e', 'i', 'g', 'h', 't', 'y'], ['n', 'i', 'n', 'e', 't', 'y']]

def under100 (n : ℕ) : List ℕ :=
  if n < 20 then ranks (units[n]!)
  else ranks (tens[n / 10]!) ++ ranks (units[n % 10]!)

def triple (n : ℕ) : List ℕ :=
  (if n / 100 = 0 then [] else ranks (units[n / 100]!) ++ ranks ['h', 'u', 'n', 'd', 'r', 'e', 'd']) ++
    under100 (n % 100)

def scaleNames : List (List Char) :=
  [[], ['t', 'h', 'o', 'u', 's', 'a', 'n', 'd'], ['m', 'i', 'l', 'l', 'i', 'o', 'n'], ['b', 'i', 'l', 'l', 'i', 'o', 'n'], ['t', 'r', 'i', 'l', 'l', 'i', 'o', 'n'], ['q', 'u', 'a', 'd', 'r', 'i', 'l', 'l', 'i', 'o', 'n'],
   ['q', 'u', 'i', 'n', 't', 'i', 'l', 'l', 'i', 'o', 'n'], ['s', 'e', 'x', 't', 'i', 'l', 'l', 'i', 'o', 'n'], ['s', 'e', 'p', 't', 'i', 'l', 'l', 'i', 'o', 'n'], ['o', 'c', 't', 'i', 'l', 'l', 'i', 'o', 'n'], ['n', 'o', 'n', 'i', 'l', 'l', 'i', 'o', 'n'],
   ['d', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['u', 'n', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['d', 'u', 'o', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['t', 'r', 'e', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'],
   ['q', 'u', 'a', 't', 't', 'u', 'o', 'r', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['q', 'u', 'i', 'n', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['s', 'e', 'x', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['s', 'e', 'p', 't', 'e', 'n', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'],
   ['o', 'c', 't', 'o', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['n', 'o', 'v', 'e', 'm', 'd', 'e', 'c', 'i', 'l', 'l', 'i', 'o', 'n'], ['v', 'i', 'g', 'i', 'n', 't', 'i', 'l', 'l', 'i', 'o', 'n']]

def scale (extra : ℕ → List Char) (i : ℕ) : List ℕ :=
  ranks (if i < 22 then scaleNames[i]! else extra i)

/-- The name of the base-1000 groups, from highest to lowest, omitting zero
groups. Fuel is sufficient if n < 1000^fuel. -/
def spell (extra : ℕ → List Char) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f+1, i, n =>
      spell extra f (i+1) (n / 1000) ++
        if n % 1000 = 0 then [] else triple (n % 1000) ++ scale extra i

def hasImbalance (n : ℕ) (w : List ℕ) : Prop :=
  ∃ i : Fin (w.length + 1),
    Nat.dist (w.take i.val).sum (w.drop i.val).sum = n

def terms : List ℕ :=
  [17,25,100,115,116,144,157,182,184,186,191,193,199,223,236]

theorem main : ∀ (extra : ℕ → List Char),
    (∀ i, (ranks (extra i)).sum ≤ 216) →
    ∀ fuel n : ℕ, 0 < n → n < 1000^fuel →
      (hasImbalance n (spell extra fuel 0 n) ↔ n ∈ terms) := by sorry

end OMA.S_oeis_a373317
