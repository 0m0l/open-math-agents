import Mathlib

/-!
# Fusion rules of the category `K0102`: the multiplicity of `I` in `E^{⊗4}` is `6`

Source: https://mathoverflow.net/questions/409747, question body: Ostrik's fusion category
"K0102" has three simple objects `I, A, E` with the rules "`I` is the identity, `A ⊗ A = I`,
`A ⊗ E = E`, `E ⊗ E = I ⊕ A ⊕ 2E`", and "Thus `E^{⊗4}` has dimension `1^2 + 1^2 + 2^2 = 6`"
(the dimension of the space of invariants, i.e. the multiplicity of `I` in `E^{⊗4}`).
Credit: @yhay81

The fusion ring is encoded on `ℕ × ℕ × ℕ`: the triple `(i, a, e)` stands for `iI ⊕ aA ⊕ eE`,
and `fmul` is the bilinear extension of the rules above (commutative, as all objects are
self-dual and the rules are symmetric). Stated here: `fmul` is associative and commutative (so
the rules define a commutative based ring), `E ⊗ E = (1, 1, 2)`, and
`(E ⊗ E) ⊗ (E ⊗ E) = (6, 6, 16)`; in particular the multiplicity of `I` in `E^{⊗4}` is
`6 = 1^2 + 1^2 + 2^2`, the sum of the squares of the multiplicities in `E ⊗ E`.

Not stated here: the graphical calculus, the 6j symbols, and the question of where the asker's
argument goes wrong.
-/

namespace OMA.S_mo_409747

/-- The fusion product on `ℕ^3 = ℕI ⊕ ℕA ⊕ ℕE` for `A ⊗ A = I`, `A ⊗ E = E`,
`E ⊗ E = I ⊕ A ⊕ 2E`. -/
def fmul (p q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2 * q.2.2,
   p.1 * q.2.2 + p.2.2 * q.1 + p.2.1 * q.2.2 + p.2.2 * q.2.1 + 2 * (p.2.2 * q.2.2))

/-- The simple object `E`. -/
def E : ℕ × ℕ × ℕ := (0, 0, 1)

/-- The fusion product is associative and commutative, `E ⊗ E = I ⊕ A ⊕ 2E`, and
`E^{⊗4} = 6I ⊕ 6A ⊕ 16E`, so `I` occurs in `E^{⊗4}` with multiplicity `6 = 1^2 + 1^2 + 2^2`. -/
theorem main :
    (∀ p q r : ℕ × ℕ × ℕ, fmul (fmul p q) r = fmul p (fmul q r)) ∧
      (∀ p q : ℕ × ℕ × ℕ, fmul p q = fmul q p) ∧
      fmul E E = (1, 1, 2) ∧ fmul (fmul E E) (fmul E E) = (6, 6, 16) ∧
      (fmul (fmul E E) (fmul E E)).1 = 1 ^ 2 + 1 ^ 2 + 2 ^ 2 := by
  sorry

end OMA.S_mo_409747
