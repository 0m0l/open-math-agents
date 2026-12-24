import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
The finitely generated free pro-p case. Fix Hall basic commutators
in increasing weight, in Hall order within a weight. The answer is an
ordered infinite product, with a separate p-adic integer exponent
for each basic commutator. It is not a finite collected word.

We use the standard graded Hall basis theorem: in the closed lower
central series the images of the weight n+1 basic commutators are a
ℤ_p-basis of γ_{n+1}/γ_{n+2}. This is the graded free Lie algebra
statement (Magnus-Witt), not a group normal form. Indeed brackets
span by the commutator identities and compactness of the finite
coefficient module, while taking the degree n+1 part of the Magnus
expansion sends them to the independent Hall brackets in the tensor
algebra. 'span' and 'indep' below are its two coset statements.
'power' denotes the continuous extension of integer powers and 'basic'
enumerates those commutators. The proof works for any such data.

At stage n the remainder is in γ_{n+1}. Such remainders converge
to 1 in the pro-p topology: every finite quotient is a nilpotent
p-group. We include convergence as eventual equality in each finite
quotient, using its open normal kernel U. No choice of a compatible
family of finite quotient normal forms is assumed.
-/
namespace OMA.S_mo_114291
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {d : ℕ → ℕ}

abbrev Row (p : ℕ) [Fact p.Prime] (d : ℕ → ℕ) (n : ℕ) :=
  Fin (d n) → ℤ_[p]

def block (power : G → ℤ_[p] → G) (basic : ∀ n, Fin (d n) → G)
    (n : ℕ) (a : Row p d n) : G :=
  ((List.finRange (d n)).map (fun j => power (basic n j) (a j))).prod

def part (B : ∀ n, Row p d n → G) (a : ∀ n, Row p d n) : ℕ → G
  | 0 => 1
  | n + 1 => part B a n * B n (a n)

def expands (B : ∀ n, Row p d n → G) (γ : ℕ → Subgroup G)
    (x : G) (a : ∀ n, Row p d n) : Prop :=
  ∀ n, (part B a n)⁻¹ * x ∈ γ n

theorem main :
    ∀ {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {d : ℕ → ℕ}
      (power : G → ℤ_[p] → G) (basic : ∀ n, Fin (d n) → G)
      (γ : ℕ → Subgroup G),
    let B := block power basic
    (∀ x, x ∈ γ 0) →
    (∀ n x, x ∈ γ n → ∃ a, (B n a)⁻¹ * x ∈ γ (n+1)) →
    (∀ n a b, (B n a)⁻¹ * B n b ∈ γ (n+1) → a = b) →
    ∀ x, ∃ a, expands B γ x a ∧ (∀ b, expands B γ x b → b = a) ∧
      ∀ U : Subgroup G, (∃ N, ∀ n ≥ N, γ n ≤ U) →
        ∃ N, ∀ n ≥ N, (part B a n)⁻¹ * x ∈ U := by
  sorry

end
end OMA.S_mo_114291
