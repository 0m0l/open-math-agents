import Mathlib

/-!
# Left mutation `L_U I_C` of a `ρ`-conic on a Gushel-Mukai fourfold vs `Q(-H)`

Source: https://mathoverflow.net/questions/407255
- Question body: Considers a very general Gushel-Mukai fourfold `X` with tautological
  subbundle `U` (rank `2`), quotient bundle `Q` (rank `3`), and a `ρ`-conic `C ⊂ X` with
  `U|_C ≅ O_C(-1) ⊕ O_C(-1)` and `Q|_C ≅ O_C ⊕ O_C ⊕ O_C(2)`. Notes that
  `RHom(U, I_C) ≅ k^2 ⊕ k[-1]`, and for `0 → Ker π' → U^2 → I_C → 0` states that in dimension
  `3` the analogous rank-`3` sheaf is `Q(-H)`, whereas in dimension `4` the Chern character of
  `Ker π'` does not match that of `Q(-H)`.

Formalized as exact self-contained theorems in the Schubert calculus / Chow ring of `Gr(2, 5)`
(where `H = σ₁`, `s = σ₁₁`, `σ₂ = H^2 - s`, `σ₃ = H^3 - 2 H s`, and `∫_{Gr(2,5)} σ₃₃ = 1`):
1. Exact Whitney sum relation `(1 - H + σ₁₁)(1 + H + σ₂ + σ₃) = 1` (up to degree `2`),
   `H^2 = σ₂ + σ₁₁`, and `ch(U) + ch(Q) = 5` (up to degree `2`).
2. On a Gushel-Mukai fourfold `X₄` (class `2 H^2` in `Gr(2, 5)`):
   the pairing matrix on `⟨σ₂, σ₁₁⟩ ⊂ H⁴(X₄)` is `![![4, 2], ![2, 2]]` (`det = 4`, positive
   definite), with `∫ H² σ₂ = 6`, `∫ H² σ₁₁ = 4`, `∫ H⁴ = 10`.
3. Comparison of `K := Ker(U^2 → I_C)` and `Q(-H)` via Chern characters and Chern classes:
   - Both have rank `3` and `c₁ = ch₁ = -2H`.
   - On a Gushel-Mukai threefold `X₃` (class `2 H^3`, where `[C] = (1/2) σ₁₁` lies in `H⁴(X₃)`):
     `∫ H · ch₂(K) = 4 = ∫ H · ch₂(Q(-H))` and `∫ H · c₂(K) = 16 = ∫ H · c₂(Q(-H))` (matching!).
   - On a Gushel-Mukai fourfold `X₄` (where `[C]` lies in `H⁶(X₄)` so `ch₂(I_C) = 0`):
     `ch₂(K) = σ₂ - σ₁₁` while `ch₂(Q(-H)) = σ₁₁`, so `ch₂(K) ≠ ch₂(Q(-H))` — in fact
     `∫ H² · ch₂(K) = 2 ≠ 4 = ∫ H² · ch₂(Q(-H))`, `∫ σ₁₁ · ch₂(K) = 0 ≠ 2 = ∫ σ₁₁ · ch₂(Q(-H))`,
     and `∫ H² · c₂(K) = 18 ≠ 16 = ∫ H² · c₂(Q(-H))`!
4. Splitting Euler characteristics on `C ≅ ℙ¹`:
   `χ(U|_C) = 0`, `χ(Q|_C) = 5`, `χ(U|_C) + χ(Q|_C) = 5 = χ(O_C^5)`, `χ(U^∨|_C) = 4`,
   and `χ(U, I_C) = 5 - 4 = 1 = 2 - 1`.

Not formalized: surjectivity of `π' : U^2 → I_C` or explicit description of `Ker π'` as a
sheaf (e.g. via the double EPW sextic / period point).

Credit: @yhay81
-/

namespace OMA.S_mo_407255

/-- Truncated Chow class `(d0, d1, d2_s2, d2_s11)` in `H*(Gr(2,5), ℚ)` in degrees `≤ 2`
with Schubert basis `1`, `H = σ₁`, `σ₂`, `σ₁₁`. -/
structure GrClass where
  /-- Degree `0` coefficient (of `1`). -/
  d0 : ℚ
  /-- Degree `1` coefficient (of `H = σ₁`). -/
  d1 : ℚ
  /-- Degree `2` coefficient of `σ₂`. -/
  d2_s2 : ℚ
  /-- Degree `2` coefficient of `σ₁₁`. -/
  d2_s11 : ℚ

/-- Multiplication of degree `≤ 2` classes on `Gr(2, 5)`, truncated to degree `≤ 2`, using
`H² = σ₂ + σ₁₁`. -/
def grMul2 (a b : GrClass) : GrClass where
  d0 := a.d0 * b.d0
  d1 := a.d0 * b.d1 + a.d1 * b.d0
  d2_s2 := a.d0 * b.d2_s2 + a.d2_s2 * b.d0 + a.d1 * b.d1
  d2_s11 := a.d0 * b.d2_s11 + a.d2_s11 * b.d0 + a.d1 * b.d1

/-- The hyperplane class `H = σ₁`. -/
def clsH : GrClass := ⟨0, 1, 0, 0⟩

/-- The Schubert class `σ₁₁ = c₂(U)`. -/
def clsS11 : GrClass := ⟨0, 0, 0, 1⟩

/-- The Schubert class `σ₂ = c₂(Q) = H² - σ₁₁`. -/
def clsS2 : GrClass := ⟨0, 0, 1, 0⟩

/-- Intersection pairing on `⟨σ₂, σ₁₁⟩ ⊂ H⁴(X₄)` for a GM fourfold (`X₄ = 2 H²`). -/
def gm4Pair : Matrix (Fin 2) (Fin 2) ℚ := ![![4, 2], ![2, 2]]

/-- Linear functional `∫_{X₄} H² · (a σ₂ + b σ₁₁) = 6a + 4b` (and equals `∫_{X₃} H · (a σ₂ + b σ₁₁)`). -/
def intH2 (a b : ℚ) : ℚ := 6 * a + 4 * b

/-- Linear functional `∫_{X₄} σ₁₁ · (a σ₂ + b σ₁₁) = 2a + 2b`. -/
def intS11 (a b : ℚ) : ℚ := 2 * a + 2 * b

/-- Chern character `(ch₀, ch₁_coeff, ch₂_s2, ch₂_s11)` up to degree `2` of `U` (`rk=2, c₁=-H, c₂=σ₁₁`). -/
def chU : GrClass := ⟨2, -1, 1 / 2, -1 / 2⟩

/-- Chern character up to degree `2` of `Q` (`rk=3, c₁=H, c₂=σ₂`). -/
def chQ : GrClass := ⟨3, 1, -1 / 2, 1 / 2⟩

/-- Chern character of `O(-H)` up to degree `2`: `1 - H + H²/2 = 1 - H + (σ₂ + σ₁₁)/2`. -/
def chOmH : GrClass := ⟨1, -1, 1 / 2, 1 / 2⟩

/-- Chern character of `Q(-H) = Q ⊗ O(-H)`. -/
def chQmH : GrClass := grMul2 chQ chOmH

/-- Chern character of `K = ker(U² → I_C)` on a GM fourfold (`ch₂(I_C) = 0`). -/
def chK4 : GrClass := ⟨2 * chU.d0 - 1, 2 * chU.d1, 2 * chU.d2_s2, 2 * chU.d2_s11⟩

/-- Chern character of `K = ker(U² → I_C)` on a GM threefold (`[C] = (1/2) σ₁₁`). -/
def chK3 : GrClass := ⟨2 * chU.d0 - 1, 2 * chU.d1, 2 * chU.d2_s2, 2 * chU.d2_s11 + 1 / 2⟩

/-- `c₂ = ch₁²/2 - ch₂` in `⟨σ₂, σ₁₁⟩` from a truncated Chern character. -/
def c2FromCh (c : GrClass) : ℚ × ℚ :=
  (c.d1 ^ 2 / 2 - c.d2_s2, c.d1 ^ 2 / 2 - c.d2_s11)

/-- Line bundle Euler characteristic `χ(ℙ¹, O(d)) = d + 1`. -/
def chiP1 (d : ℤ) : ℤ := d + 1

theorem main : (grMul2 clsH clsH = ⟨0, 0, 1, 1⟩ ∧ (chU.d0 + chQ.d0 = 5 ∧ chU.d1 + chQ.d1 = 0 ∧ chU.d2_s2 + chQ.d2_s2 = 0 ∧ chU.d2_s11 + chQ.d2_s11 = 0) ∧ (grMul2 ⟨1, -1, 0, 1⟩ ⟨1, 1, 1, 0⟩ = ⟨1, 0, 0, 0⟩)) ∧ (gm4Pair.det = 4 ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → ∑ i : Fin 2, ∑ j : Fin 2, v i * (gm4Pair i j : ℝ) * v j > 0) ∧ intH2 1 1 = 10 ∧ intH2 1 0 = 6 ∧ intH2 0 1 = 4) ∧ (chQmH = ⟨3, -2, 0, 1⟩ ∧ chK4 = ⟨3, -2, 1, -1⟩ ∧ chK3 = ⟨3, -2, 1, -1 / 2⟩) ∧ (chK3.d0 = chQmH.d0 ∧ chK3.d1 = chQmH.d1 ∧ intH2 chK3.d2_s2 chK3.d2_s11 = intH2 chQmH.d2_s2 chQmH.d2_s11 ∧ intH2 (c2FromCh chK3).1 (c2FromCh chK3).2 = intH2 (c2FromCh chQmH).1 (c2FromCh chQmH).2) ∧ (chK4.d0 = chQmH.d0 ∧ chK4.d1 = chQmH.d1 ∧ chK4 ≠ chQmH ∧ intH2 chK4.d2_s2 chK4.d2_s11 = 2 ∧ intH2 chQmH.d2_s2 chQmH.d2_s11 = 4 ∧ intS11 chK4.d2_s2 chK4.d2_s11 = 0 ∧ intS11 chQmH.d2_s2 chQmH.d2_s11 = 2 ∧ intH2 (c2FromCh chK4).1 (c2FromCh chK4).2 = 18 ∧ intH2 (c2FromCh chQmH).1 (c2FromCh chQmH).2 = 16) ∧ (chiP1 (-1) + chiP1 (-1) = 0 ∧ chiP1 0 + chiP1 0 + chiP1 2 = 5 ∧ (chiP1 (-1) + chiP1 (-1)) + (chiP1 0 + chiP1 0 + chiP1 2) = 5 * chiP1 0 ∧ chiP1 1 + chiP1 1 = 4 ∧ (5 : ℤ) - (chiP1 1 + chiP1 1) = 2 - 1) := by sorry

end OMA.S_mo_407255
