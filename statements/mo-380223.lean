import Mathlib

/-!
# The Clifford algebra presentation used for Ising spin operators

Source: https://mathoverflow.net/questions/380223

The question asks how the Pauli operators used in the Ising model fit
the universal definition of a Clifford algebra. In a follow-up comment
the author asks whether Berezin's expansion in products of at most
`n` generators follows from the Clifford algebra construction.

For the coordinate quadratic form `q(x) = ∑ i, x i ^ 2` on `ℂ^n`,
the coordinate generators of `Cl(q)) satisfy Berezin's relations
`g_i g_j + g_j g_i = 2 δ_ij`. Every family satisfying these relations
extends uniquely to a complex algebra homomorphism from `Cl(q)`.
The strictly increasing products of the coordinate generators span
`Cl(q)` over `ℂ`. The empty product is included.

For an Ising row of `n` sites, write its tensor basis as bit strings.
On its space of complex amplitudes the operators
`Z_0 ⋯ Z_(j-1) X_j` and `Z_0 ⋯ Z_(j-1) Y_j`
are the images of the `2n` Clifford generators in a unique representation.
Here `X, Y, Z` are the usual Pauli matrices. Products of pairs act by
commutator on the generator space as infinitesimal rotations, as given
by the commutator formula below. In the spin basis where the transfer
operators use `Z_j` and `X_j X_(j+1)`, the last two identities express
these operators as scalar multiples of products of consecutive
Clifford generators.
-/

namespace OMA.S_mo_380223

open scoped BigOperators

/-- The coordinate quadratic form in the Clifford presentation. -/
noncomputable def form (α : Type) [Fintype α] : QuadraticForm ℂ (α → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : α => (1 : ℂ))

noncomputable def generator {α : Type} [Fintype α] [DecidableEq α] (i : α) :
    CliffordAlgebra (form α) :=
  CliffordAlgebra.ι (form α) (Pi.single i 1)

def Relations {α A : Type} [DecidableEq α] [Ring A] (g : α → A) : Prop :=
  ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0

noncomputable def word {n : ℕ} (l : List (Fin n)) : CliffordAlgebra (form (Fin n)) :=
  (l.map generator).prod

abbrev SpinSpace (n : ℕ) := (Fin n → Bool) → ℂ

/-- The diagonal entry of Pauli Z on a spin basis vector. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- Flip the spin at site `j`. -/
def flip {n : ℕ} (j : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  Function.update s j (!s j)

/-- The two Clifford generators at a site, given by strings of Pauli matrices.
The coefficient for Y in row `s` is `-I * sign (s j)`. -/
noncomputable def pauliString {n : ℕ} (j : Fin n) (y : Bool) :
    Module.End ℂ (SpinSpace n) where
  toFun f s :=
    (∏ k ∈ Finset.univ.filter (· < j), sign (s k)) *
      (if y then -Complex.I * sign (s j) else 1) * f (flip j s)
  map_add' f g := by
    funext s
    exact mul_add _ _ _
  map_smul' c f := by
    funext s
    change _ * (c * f (flip j s)) = c * (_ * f (flip j s))
    ring

theorem main :
    (∀ n : ℕ,
      Relations (fun i : Fin n => generator i) ∧
      (∀ (A : Type) [Ring A] [Algebra ℂ A] (g : Fin n → A), Relations g →
        ∃! F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] A, ∀ i, F (generator i) = g i) ∧
      (Submodule.span ℂ (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} =>
        word l.val) = ⊤) ∧
      (∀ i j k : Fin n,
        (generator i * generator j) * generator k -
          generator k * (generator i * generator j) =
        (if j = k then (2 : ℂ) else 0) • generator i -
          (if i = k then (2 : ℂ) else 0) • generator j)) ∧
    (∀ n : ℕ,
      (∃! F : CliffordAlgebra (form (Fin n × Bool)) →ₐ[ℂ] Module.End ℂ (SpinSpace n),
        ∀ p : Fin n × Bool, F (generator p) = pauliString p.1 p.2) ∧
      (∀ (j : Fin n) (f : SpinSpace n) (s : Fin n → Bool),
        -Complex.I * (pauliString j false * pauliString j true) f s = sign (s j) * f s) ∧
      (∀ (i j : Fin n), j.val = i.val + 1 →
        ∀ (f : SpinSpace n) (s : Fin n → Bool),
          -Complex.I * (pauliString i true * pauliString j false) f s =
            f (flip j (flip i s)))) := by
  sorry

end OMA.S_mo_380223
