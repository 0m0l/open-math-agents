import Mathlib

/-!
# Double Cover of the Projective Plane Branched Over a Plane Conic

Source: https://mathoverflow.net/q/429120 (comments [3] and [6] by Jason Starr,
discussing pushforward and pullback of cycles on Chow varieties/schemes).

Over any algebraically closed field `k` with `char k ≠ 2` (modeled by `(2 : k) ≠ 0`),
consider the smooth plane conic `C : x² + y² + z² = 0` in `ℙ²_k` and the smooth
quadric surface `Q : x² + y² + z² - w² = 0` in `ℙ³_k`, with projection
`π : Q → ℙ²_k`, `[x : y : z : w] ↦ [x : y : z]`.

This theorem formalizes the complete classical geometry stated in comments [3] and [6]:
1. `C` and `Q` are smooth (their gradients vanish only at the zero vector) and
   `C` is nonempty.
2. `π` is well-defined on `Q`, surjective onto `ℙ²_k`, and is a double cover
   branched precisely over `C`: the fiber over `p ∈ ℙ²_k` has cardinality `1`
   if `p ∈ C` and cardinality `2` if `p ∉ C`.
3. For every projective line `L_a = V(a₀x + a₁y + a₂z) ⊂ ℙ²_k` (`a ≠ 0`), the
   following are equivalent:
   - `a₀² + a₁² + a₂² = 0`,
   - `L_a` is tangent to `C` (i.e., `L_a ∩ C` consists of a unique projective point),
   - `L_a` lifts to a projective line on `Q` mapping onto `L_a` under `π`,
   - `π⁻¹(L_a)` is a union of two distinct projective lines on `Q`.
4. Whenever `L_a` is not tangent to `C`, `π⁻¹(L_a)` is an irreducible smooth plane
   conic contained in `Q`: there is a linear equivalence `φ : k³ ≃ₗ[k] {p | a · π(p) = 0}`
   and an irreducible smooth homogeneous degree-2 polynomial `F ∈ k[u, v, w]`
   cutting out `Q ∩ {a · π(p) = 0}`.

What is not stated: general cyclic branched covers of higher degree, the
scheme-theoretic flatness or non-flatness of the pushforward morphism `f_*` on
Chow varieties or Chow schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_429120

/-- The ternary quadratic form `x² + y² + z²` cutting out the branch conic `C ⊂ ℙ²`. -/
def q3 {k : Type*} [CommRing k] (x : Fin 3 → k) : k :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The quaternary quadratic form `x² + y² + z² - w²` cutting out the quadric `Q ⊂ ℙ³`. -/
def q4 {k : Type*} [CommRing k] (p : Fin 4 → k) : k :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2

/-- Linear form defining a line in `ℙ²`. -/
def dot3 {k : Type*} [CommRing k] (a x : Fin 3 → k) : k :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2

/-- Coordinate projection `k⁴ → k³` forgetting the fourth coordinate `w`. -/
def proj3 {k : Type*} (p : Fin 4 → k) : Fin 3 → k :=
  ![p 0, p 1, p 2]

/-- The branch conic `C = V(x² + y² + z²) ⊂ ℙ²_k`. -/
def conicP2 (k : Type*) [Field k] : Set (Projectivization k (Fin 3 → k)) :=
  { p | q3 p.rep = 0 }

/-- The quadric surface `Q = V(x² + y² + z² - w²) ⊂ ℙ³_k`. -/
def quadricP3 (k : Type*) [Field k] : Set (Projectivization k (Fin 4 → k)) :=
  { q | q4 q.rep = 0 }

/-- The projective line `L_a = V(a₀x + a₁y + a₂z) ⊂ ℙ²_k`. -/
def lineP2 {k : Type*} [Field k] (a : Fin 3 → k) : Set (Projectivization k (Fin 3 → k)) :=
  { p | dot3 a p.rep = 0 }

/-- The projective line in `ℙ³_k` determined by a 2-dimensional subspace `W ≤ k⁴`. -/
def projLine3 {k : Type*} [Field k] (W : Submodule k (Fin 4 → k)) :
    Set (Projectivization k (Fin 4 → k)) :=
  { q | q.rep ∈ W }

/-- The plane `{p ∈ k⁴ | dot3 a (proj3 p) = 0}` lying over the line `L_a ⊂ ℙ²_k`. -/
def planeSub {k : Type*} [Field k] (a : Fin 3 → k) : Submodule k (Fin 4 → k) where
  carrier := { p | dot3 a (proj3 p) = 0 }
  zero_mem' := by simp [dot3, proj3]
  add_mem' := fun hx hy => by
    change dot3 a (proj3 _) = 0 at hx hy ⊢
    simp only [dot3, proj3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hx hy ⊢
    linear_combination hx + hy
  smul_mem' := fun r _ hx => by
    change dot3 a (proj3 _) = 0 at hx ⊢
    simp only [dot3, proj3, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hx ⊢
    linear_combination r * hx

/-- Projection of a point `q ∈ Q ⊂ ℙ³_k` to `ℙ²_k`. -/
noncomputable def piQ {k : Type*} [Field k] (q : Projectivization k (Fin 4 → k))
    (hq : q ∈ quadricP3 k) : Projectivization k (Fin 3 → k) :=
  Projectivization.mk k (proj3 q.rep) (by
    intro h0
    apply q.rep_nonzero
    have h00 : q.rep 0 = 0 := by simpa [proj3] using congr_fun h0 0
    have h01 : q.rep 1 = 0 := by simpa [proj3] using congr_fun h0 1
    have h02 : q.rep 2 = 0 := by simpa [proj3] using congr_fun h0 2
    have hq4 : q4 q.rep = 0 := hq
    have h03_sq : q.rep 3 ^ 2 = 0 := by
      simp only [q4, h00, h01, h02] at hq4
      linear_combination -hq4
    have h03 : q.rep 3 = 0 := sq_eq_zero_iff.mp h03_sq
    ext i
    fin_cases i <;> assumption)

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k], (2 : k) ≠ 0 →
      (conicP2 k).Nonempty ∧
      (∀ x : Fin 3 → k, 2 * x 0 = 0 → 2 * x 1 = 0 → 2 * x 2 = 0 → x = 0) ∧
      (∀ p : Fin 4 → k, 2 * p 0 = 0 → 2 * p 1 = 0 → 2 * p 2 = 0 → -(2 * p 3) = 0 → p = 0) ∧
      (∀ p : Projectivization k (Fin 3 → k),
        ∃ q : Projectivization k (Fin 4 → k), ∃ hq : q ∈ quadricP3 k, piQ q hq = p) ∧
      (∀ p : Projectivization k (Fin 3 → k),
        (p ∈ conicP2 k → ∃! q : Projectivization k (Fin 4 → k),
          ∃ hq : q ∈ quadricP3 k, piQ q hq = p) ∧
        (p ∉ conicP2 k → ∃ q₁ q₂ : Projectivization k (Fin 4 → k),
          q₁ ≠ q₂ ∧
          (∀ q : Projectivization k (Fin 4 → k),
            (∃ hq : q ∈ quadricP3 k, piQ q hq = p) ↔ q = q₁ ∨ q = q₂))) ∧
      (∀ a : Fin 3 → k, a ≠ 0 →
        let P_dual : Prop := q3 a = 0
        let P_tan : Prop := ∃! p : Projectivization k (Fin 3 → k),
          p ∈ conicP2 k ∧ p ∈ lineP2 a
        let P_lift : Prop := ∃ W : Submodule k (Fin 4 → k),
          Module.finrank k W = 2 ∧
          projLine3 W ⊆ quadricP3 k ∧
          (∀ q ∈ projLine3 W, dot3 a (proj3 q.rep) = 0) ∧
          (∀ p ∈ lineP2 a, ∃ q ∈ projLine3 W, ∃ hq : q ∈ quadricP3 k, piQ q hq = p)
        let P_two : Prop := ∃ W₁ W₂ : Submodule k (Fin 4 → k),
          Module.finrank k W₁ = 2 ∧
          Module.finrank k W₂ = 2 ∧
          W₁ ≠ W₂ ∧
          (∀ q : Projectivization k (Fin 4 → k),
            (∃ hq : q ∈ quadricP3 k, piQ q hq ∈ lineP2 a) ↔
              q ∈ projLine3 W₁ ∨ q ∈ projLine3 W₂)
        (P_dual ↔ P_tan) ∧
        (P_tan ↔ P_lift) ∧
        (P_lift ↔ P_two) ∧
        (¬ P_tan →
          ∃ (φ : (Fin 3 → k) ≃ₗ[k] planeSub a)
            (F : MvPolynomial (Fin 3) k),
            F.IsHomogeneous 2 ∧
            Irreducible F ∧
            (∀ v : Fin 3 → k, MvPolynomial.eval v F = 0 ↔ q4 (φ v).1 = 0) ∧
            (∀ v : Fin 3 → k,
              (∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv (R := k) i F) = 0) → v = 0))) := by
  sorry

end OMA.S_mo_429120
