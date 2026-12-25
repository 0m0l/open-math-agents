import Mathlib

/-!
# The Hurwitz Quaternion Order `𝒪`: Integrality, Non-Commutativity, and `|𝒪ˣ| = 24`

Source: https://mathoverflow.net/questions/169064 (question body fixing the
definite quaternion division algebra `D / ℚ`, Hamilton's quaternions `ℍ`, and
the Hurwitz maximal order `𝒪` — noting the non-commutativity of `𝒪`).

This statement formalizes four exact algebraic pillars of the Hurwitz maximal
order `𝒪 = {x ∈ ℍ | x ∈ ℤ⟨1, i, j, k⟩ ∨ x ∈ (ℤ + 1/2)⟨1, i, j, k⟩}`:

1. **Fundamental equation of `ω = (1 + i + j + k) / 2`:**
   in `ℍ := QuaternionAlgebra ℝ (-1) 0 (-1)`, `ω := ⟨1/2, 1/2, 1/2, 1/2⟩`
   satisfies **`ω^2 - ω + 1 = 0`**, **`ω^3 = -1`**, **`ω^6 = 1`**, and
   `nr(ω) = 1`!
2. **Integrality and multiplicativity of the reduced norm on `𝒪`:**
   define `IsHurwitz (q : ℍ) := (∀ c, ∃ n : ℤ, c = n) ∨ (∀ c, ∃ n : ℤ, 2 * c = 2 * n + 1)`
   (on the four coordinates `re, imI, imJ, imK`); then for every `q : ℍ` with
   `IsHurwitz q`, **`∃ m : ℤ, nr q = m`** (integer reduced norm!) AND
   `IsHurwitz` is strictly closed under multiplication (so `𝒪` is a submonoid
   containing the half-integer units!)!
3. **Exact count of Hurwitz units `|𝒪ˣ| = 24`:**
   encoding `2 * q` as `(a, b, c, d) ∈ ℤ^4` with `a^2 + b^2 + c^2 + d^2 = 4`
   and all four entries of the same parity (`a ≡ b ≡ c ≡ d (mod 2)`), there
   are **exactly `24`** units: `8` Lipschitz units (`{±1, ±i, ±j, ±k}`) plus
   `16` half-integer units (`{(±1 ± i ± j ± k) / 2}`)!
4. **Non-commutativity of `𝒪` (`question body`):**
   `i * j ≠ j * i` AND `i * ω ≠ ω * i` inside `ℍ`!

What is not formalized: Eisenstein series on `PGL_2(𝒪) \ PGL_2(ℍ) / K`,
Colin de Verdière's pseudo-Laplacian, or strong approximation.

Credit: @yhay81
-/

namespace OMA.S_mo_169064

/-- Standard Hamilton quaternion algebra `ℍ = QuaternionAlgebra ℝ (-1) 0 (-1)`. -/
abbrev HamQ : Type := QuaternionAlgebra ℝ (-1) 0 (-1)

/-- Reduced norm `re^2 + imI^2 + imJ^2 + imK^2` on `ℍ`. -/
def hnr (q : HamQ) : ℝ := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Membership in the Hurwitz maximal order `𝒪` (all integer or all half-odd-integer coords). -/
def IsHurwitz (q : HamQ) : Prop :=
  (∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
  (∃ a b c d : ℤ, q = ⟨a + 1 / 2, b + 1 / 2, c + 1 / 2, d + 1 / 2⟩)

theorem main :
    (let ω : HamQ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
     ω ^ 2 - ω + 1 = 0 ∧ ω ^ 3 = -1 ∧ ω ^ 6 = 1 ∧ hnr ω = 1) ∧
    ((∀ q : HamQ, IsHurwitz q → ∃ m : ℤ, hnr q = m) ∧
     (∀ p q : HamQ, IsHurwitz p → IsHurwitz q → IsHurwitz (p * q))) ∧
    ((Finset.univ.filter (fun v : Fin 4 → Finset.Icc (-2 : ℤ) 2 ↦
        (v 0).1 ^ 2 + (v 1).1 ^ 2 + (v 2).1 ^ 2 + (v 3).1 ^ 2 = 4 ∧
        ((v 0).1 % 2 = (v 1).1 % 2 ∧ (v 1).1 % 2 = (v 2).1 % 2 ∧ (v 2).1 % 2 = (v 3).1 % 2))).card = 24) ∧
    (let i : HamQ := ⟨0, 1, 0, 0⟩
     let j : HamQ := ⟨0, 0, 1, 0⟩
     let ω : HamQ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
     i * j ≠ j * i ∧ i * ω ≠ ω * i) := by
  sorry

end OMA.S_mo_169064
