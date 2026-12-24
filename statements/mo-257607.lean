import Mathlib.Algebra.Field.Rat

/-!
# Quadrics contained in the Cayley plane and their splitting patterns (MO 257607)

In the 16-dimensional Cayley plane `X = E_6 / P_1 ⊂ P(J_3(O)) = P^26`, the
8-dimensional quadrics `Q^8 ⊂ X` representing the generator `[Q] ∈ CH^8(X)`
are the octonionic lines `OP^1 ≅ Q^8`. In the 10-dimensional coordinate
subspace `F ⊕ F ⊕ O(a, b, c)` of the Albert algebra `J_3(O)`, an octonionic
line is cut out by the 10-dimensional quadratic form
`q(ξ_1, ξ_2, u) = ξ_1 * ξ_2 - N(u)`,
where `N` is the 8-dimensional norm form (3-fold Pfister form) of the
Cayley-Dickson octonion algebra `O(a, b, c)`.

This completely constrains the splitting pattern of the 10-dimensional form `q`:
1. `q` always splits off the hyperbolic plane `H` (`ξ_1 * ξ_2`), so `i_W(q) ≥ 1`
   (ruling out `i_W = 0`).
2. The octonion norm `N` is multiplicative (`N(x * y) = N(x) * N(y)`) and
   satisfies left/right alternativity (`x̄ * (x * y) = N(x) • y` and
   `(y * x) * x̄ = N(x) • y`).
3. **Pfister left-multiplication dichotomy**: for any nonzero isotropic
   `u ∈ O(a, b, c)` (`N(u) = 0`), BOTH the image `im(L_u)` and the kernel
   `ker(L_u)` of left multiplication by `u` are totally isotropic for `N`
   (forcing `dim im(L_u) = dim ker(L_u) = 4`, hence `i_W(N) = 4` and
   `i_W(q) = 5`, ruling out intermediate Witt indices `2, 3, 4`).
4. **Anisotropic octonion branch (`i_W(q) = 1`)**: for `a = b = c = -1` over `ℚ`,
   no two linearly independent vectors in `ℚ × ℚ × O(-1, -1, -1)` are isotropic
   and mutually orthogonal for `q`.
5. **Split octonion branch (`i_W(q) = 5`, including over `ℂ`)**: for `c = 1`
   over any field `F`, `q` admits an explicit 5-dimensional totally isotropic
   subspace (five linearly independent, pairwise orthogonal, isotropic vectors).
-/

namespace OMA.S_mo_257607

/-- 2-dimensional Cayley-Dickson quadratic algebra with generator `i^2 = a`. -/
structure Quad (F : Type) where
  re : F
  im : F

/-- Conjugate in `Quad F`. -/
def quadConj {F : Type} [Field F] (z : Quad F) : Quad F :=
  ⟨z.re, -z.im⟩

/-- Multiplication in `Quad F` with parameter `a`. -/
def quadMul {F : Type} [Field F] (a : F) (z w : Quad F) : Quad F :=
  ⟨z.re * w.re + a * z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Norm form `N(x, y) = x^2 - a * y^2` on `Quad F`. -/
def quadNorm {F : Type} [Field F] (a : F) (z : Quad F) : F :=
  z.re * z.re - a * (z.im * z.im)

/-- 4-dimensional Cayley-Dickson quaternion algebra with parameters `(a, b)`. -/
structure Quat (F : Type) where
  fst : Quad F
  snd : Quad F

/-- Addition on `Quad F`. -/
def quadAdd {F : Type} [Field F] (z w : Quad F) : Quad F :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Scalar multiplication on `Quad F`. -/
def quadSmul {F : Type} [Field F] (s : F) (z : Quad F) : Quad F :=
  ⟨s * z.re, s * z.im⟩

/-- Negation on `Quad F`. -/
def quadNeg {F : Type} [Field F] (z : Quad F) : Quad F :=
  ⟨-z.re, -z.im⟩

/-- Conjugate in `Quat F`. -/
def quatConj {F : Type} [Field F] (p : Quat F) : Quat F :=
  ⟨quadConj p.fst, quadNeg p.snd⟩

/-- Multiplication in `Quat F` with parameters `(a, b)`. -/
def quatMul {F : Type} [Field F] (a b : F) (p q : Quat F) : Quat F :=
  ⟨quadAdd (quadMul a p.fst q.fst) (quadSmul b (quadMul a (quadConj q.snd) p.snd)),
   quadAdd (quadMul a q.snd p.fst) (quadMul a p.snd (quadConj q.fst))⟩

/-- Norm form `N(p, q) = N(p) - b * N(q)` on `Quat F`. -/
def quatNorm {F : Type} [Field F] (a b : F) (p : Quat F) : F :=
  quadNorm a p.fst - b * quadNorm a p.snd

/-- Addition on `Quat F`. -/
def quatAdd {F : Type} [Field F] (p q : Quat F) : Quat F :=
  ⟨quadAdd p.fst q.fst, quadAdd p.snd q.snd⟩

/-- Scalar multiplication on `Quat F`. -/
def quatSmul {F : Type} [Field F] (s : F) (p : Quat F) : Quat F :=
  ⟨quadSmul s p.fst, quadSmul s p.snd⟩

/-- Negation on `Quat F`. -/
def quatNeg {F : Type} [Field F] (p : Quat F) : Quat F :=
  ⟨quadNeg p.fst, quadNeg p.snd⟩

/-- 8-dimensional Cayley-Dickson octonion algebra `O(a, b, c)`. -/
structure Oct (F : Type) where
  fst : Quat F
  snd : Quat F

/-- Zero element of `Oct F`. -/
def octZero {F : Type} [Field F] : Oct F :=
  ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩

/-- Addition on `Oct F`. -/
def octAdd {F : Type} [Field F] (x y : Oct F) : Oct F :=
  ⟨quatAdd x.fst y.fst, quatAdd x.snd y.snd⟩

/-- Scalar multiplication on `Oct F`. -/
def octSmul {F : Type} [Field F] (s : F) (x : Oct F) : Oct F :=
  ⟨quatSmul s x.fst, quatSmul s x.snd⟩

/-- Conjugate in `Oct F`. -/
def octConj {F : Type} [Field F] (x : Oct F) : Oct F :=
  ⟨quatConj x.fst, quatNeg x.snd⟩

/-- Multiplication in the Cayley-Dickson octonion algebra `O(a, b, c)`. -/
def octMul {F : Type} [Field F] (a b c : F) (x y : Oct F) : Oct F :=
  ⟨quatAdd (quatMul a b x.fst y.fst) (quatSmul c (quatMul a b (quatConj y.snd) x.snd)),
   quatAdd (quatMul a b y.snd x.fst) (quatMul a b x.snd (quatConj y.fst))⟩

/-- 8-dimensional norm form (3-fold Pfister form) `N(u, v) = N(u) - c * N(v)` on `O(a, b, c)`. -/
def octNorm {F : Type} [Field F] (a b c : F) (x : Oct F) : F :=
  quatNorm a b x.fst - c * quatNorm a b x.snd

/-- 10-dimensional quadratic form `q(ξ_1, ξ_2, u) = ξ_1 * ξ_2 - N(u)` defining
an 8-dimensional quadric `Q^8 = OP^1` inside the Cayley plane `E_6 / P_1`. -/
def cayleyQuad {F : Type} [Field F] (a b c : F) (v : F × F × Oct F) : F :=
  v.1 * v.2.1 - octNorm a b c v.2.2

/-- Vector addition on `F × F × Oct F`. -/
def vecAdd {F : Type} [Field F] (v w : F × F × Oct F) : F × F × Oct F :=
  (v.1 + w.1, v.2.1 + w.2.1, octAdd v.2.2 w.2.2)

/-- Scalar multiplication on `F × F × Oct F`. -/
def vecSmul {F : Type} [Field F] (s : F) (v : F × F × Oct F) : F × F × Oct F :=
  (s * v.1, s * v.2.1, octSmul s v.2.2)

/-- Polar bilinear form `B_q(v, w) = q(v + w) - q(v) - q(w)` of `cayleyQuad`. -/
def cayleyPolar {F : Type} [Field F] (a b c : F) (v w : F × F × Oct F) : F :=
  cayleyQuad a b c (vecAdd v w) - cayleyQuad a b c v - cayleyQuad a b c w

/-- Main theorem on 8-dimensional quadrics `Q^8 ⊂ E_6 / P_1` and the splitting
pattern of their 10-dimensional quadratic form `q = H ⊥ (-N)`:
1. `q` is always isotropic (`q(1, 0, 0) = 0`) and restricts to the hyperbolic
   plane `ξ_1 * ξ_2` on `F × F × {0}`, ruling out Witt index `0`.
2. Octonion norm multiplicativity `N(x * y) = N(x) * N(y)` and right
   alternativity `(y * x) * x̄ = N(x) • y`.
3. Pfister left-multiplication theorem: for any nonzero isotropic `u` (`N(u) = 0`),
   every element in `im(L_u)` and every element in `ker(L_u)` is isotropic
   (`N(u * x) = 0` and `u * z = 0 → N(z) = 0`), forcing `i_W(q) ∈ {1, 5}`.
4. Anisotropic branch (`i_W(q) = 1`): for `a = b = c = -1` over `ℚ`, any two
   isotropic, `q`-orthogonal vectors are linearly dependent.
5. Split branch (`i_W(q) = 5`): for `c = 1` over any field `F`, there exist
   5 linearly independent, isotropic, pairwise `q`-orthogonal vectors. -/
theorem main :
    (∀ (F : Type) [Field F] (a b c ξ₁ ξ₂ : F),
      cayleyQuad a b c (1, 0, octZero) = 0 ∧
      cayleyQuad a b c (ξ₁, ξ₂, octZero) = ξ₁ * ξ₂) ∧
    (∀ (F : Type) [Field F] (a b c : F) (x y : Oct F),
      octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y ∧
      octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y) ∧
    (∀ (F : Type) [Field F] (a b c : F) (u : Oct F),
      u ≠ octZero → octNorm a b c u = 0 →
      (∀ x : Oct F, octNorm a b c (octMul a b c u x) = 0) ∧
      (∀ z : Oct F, octMul a b c u z = octZero → octNorm a b c z = 0)) ∧
    (∀ v w : ℚ × ℚ × Oct ℚ,
      cayleyQuad (-1) (-1) (-1) v = 0 →
      cayleyQuad (-1) (-1) (-1) w = 0 →
      cayleyPolar (-1) (-1) (-1) v w = 0 →
      ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧ vecAdd (vecSmul s v) (vecSmul t w) = (0, 0, octZero)) ∧
    (∀ (F : Type) [Field F] (a b : F),
      ∃ e : Fin 5 → F × F × Oct F,
        (∀ i : Fin 5, cayleyQuad a b 1 (e i) = 0) ∧
        (∀ i j : Fin 5, cayleyPolar a b 1 (e i) (e j) = 0) ∧
        (∀ s : Fin 5 → F,
          vecAdd (vecSmul (s 0) (e 0))
            (vecAdd (vecSmul (s 1) (e 1))
              (vecAdd (vecSmul (s 2) (e 2))
                (vecAdd (vecSmul (s 3) (e 3)) (vecSmul (s 4) (e 4))))) = (0, 0, octZero) →
          ∀ i : Fin 5, s i = 0)) := by
  sorry

end OMA.S_mo_257607
