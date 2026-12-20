import Mathlib

/-!
# Uniform generation of symmetric plane partitions

Source: https://mathoverflow.net/questions/206630
Credit: @seionwon

The author specifies an a by a by c box in the comments. Symmetry means
transposition of the square array. We ask for a bijective exact sampler for
this entire class: a uniform rank in the classical product enumeration must
generate each array exactly once. The algorithm is uniform across box sizes.
We quantify efficiency in the explicit side and the number of bits of the
height and rank. This captures the motivation for avoiding local cube moves
at large heights. The remarks about other symmetry classes are invitations,
not extra conjectures. A historical assertion about a published bijective
proof is distinct from constructing this sampling bijection.
-/

namespace OMA.S_mo_206630

/-- Heights in both coordinate directions decrease weakly. -/
def Box (a c : ℕ) := {m : Fin a → Fin a → Fin (c+1) //
  (∀ i j, m i j = m j i) ∧ (∀ i, Antitone (m i)) ∧ (∀ j, Antitone fun i => m i j)}

/-- The shifted-staircase product with zero-based indices i <= j. -/
def factors (a c : ℕ) : ℕ :=
  ∏ i : Fin a, ∏ j ∈ (Finset.univ.filter fun j : Fin a => i ≤ j), (c+i.val+j.val+1)

def count (a c : ℕ) : ℕ := factors a c / factors a 0

abbrev Input := (a : ℕ) × (c : ℕ) × Fin (count a c)

def binary (n : ℕ) : List (Option Bool) := (Computability.encodeNat n).map some

/-- A unary side makes the explicit output array polynomial in the input.
Both other numbers use ordinary binary. None separates consecutive numbers. -/
def inputCode (v : Input) : List (Option Bool) :=
  List.replicate v.1 (some true) ++ [none] ++ binary v.2.1 ++ [none] ++ binary v.2.2.val

def arrayEntries {a c : ℕ} (m : Box a c) : List ℕ :=
  (List.finRange a).flatMap fun i => (List.finRange a).map fun j => (m.val i j).val

def outputCode (v : List ℕ) : List (Option Bool) := v.flatMap fun n => binary n ++ [none]

theorem main :
    (∀ a c, factors a 0 * count a c = factors a c) ∧
    ∃ unrank : ∀ a c, Fin (count a c) ≃ Box a c,
      Nonempty (Turing.TM2ComputableInPolyTime inputCode outputCode
        (fun v : Input => arrayEntries (unrank v.1 v.2.1 v.2.2))) := by
  sorry

end OMA.S_mo_206630
