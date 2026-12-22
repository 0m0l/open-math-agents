import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_314812

/--
Half-integer encoding of Hurwitz quaternions `𝒪_H = ℤ + ℤi + ℤj + ℤω` (`ω = (1+i+j+k)/2`):
a 4-tuple `q : ℤ × ℤ × ℤ × ℤ` represents `(q.1 + q.2.1 i + q.2.2.1 j + q.2.2.2 k) / 2`
and lies in `𝒪_H` iff all four coordinates have the same parity mod `2`.
-/
def isHurwitz (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  q.1 % 2 = q.2.1 % 2 ∧ q.1 % 2 = q.2.2.1 % 2 ∧ q.1 % 2 = q.2.2.2 % 2

/-- Lipschitz quaternion suborder `𝒪_L = ℤ + ℤi + ℤj + ℤk ⊂ 𝒪_H` (all half-integer coords even). -/
def isLipschitz (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  q.1 % 2 = 0 ∧ q.2.1 % 2 = 0 ∧ q.2.2.1 % 2 = 0 ∧ q.2.2.2 % 2 = 0

/-- Componentwise addition on half-integer quaternions. -/
def hAdd (p q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

/-- Componentwise subtraction on half-integer quaternions. -/
def hSub (p q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2)

/-- Quaternion multiplication in half-integer coordinates (`(p/2) * (q/2) = ((pq)/2)/2`). -/
def hMul (p q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a0, a1, a2, a3) := p
  let (b0, b1, b2, b3) := q
  ((a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) / 2,
   (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) / 2,
   (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) / 2,
   (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) / 2)

/-- Reduced norm `N(q) = (q₀² + q₁² + q₂² + q₃²) / 4` on `𝒪_H`. -/
def hNorm (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  (q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2) / 4

/--
Projective modules over maximal orders of central simple algebras (`mo-314812`):

1. **Noncommutative Steinitz–Swan comaximal splitting (arbitrary ring `R`)**:
   For any (possibly noncommutative) ring `R` and any two comaximal left ideals `I, J ⊆ R`
   (`∃ a b, I a ∧ J b ∧ a + b = 1`), there is an explicit left `R`-module isomorphism
   `I ⊕ J ≃ R ⊕ (I ∩ J)` (bijective and left `R`-linear), showing how rank-`g ≥ 2` projective
   modules over a maximal order split off free direct summands `R^{g-1}`.
2. **Hurwitz maximal order `𝒪_H = End(C)` in `B_{2,∞}` (Left Euclidean & Principal Left Ideals)**:
   On the Hurwitz maximal order `𝒪_H`:
   - `𝒪_H` is closed under `hMul` with multiplicative positive-definite reduced norm
     `hNorm (hMul p q) = hNorm p * hNorm q` and `hNorm q = 0 ↔ q = 0`,
   - **Left Euclidean division**: for all `u, v ∈ 𝒪_H` with `v ≠ 0`, there exist `q, r ∈ 𝒪_H`
     such that `u = hAdd (hMul q v) r` and `0 ≤ hNorm r ∧ hNorm r < hNorm v`,
   - **Class number 1 (every left ideal is principal)**: every left ideal `I ⊆ 𝒪_H` is generated
     by a single element `d ∈ I` (`∀ x, I x → ∃ q, isHurwitz q ∧ x = hMul q d`).
3. **Sharpness in the non-maximal Lipschitz suborder `𝒪_L ⊂ 𝒪_H`**:
   For `u = 1 + i + j + k = (2, 2, 2, 2)` and `v = 2 = (4, 0, 0, 0)` in `𝒪_L`, left Euclidean
   division fails (`∀ q ∈ 𝒪_L, hNorm v ≤ hNorm (hSub u (hMul q v))`), and the left ideal
   `I = 𝒪_L · v + 𝒪_L · u` is **not** principal in `𝒪_L`, whereas in the maximal order `𝒪_H`
   it becomes principal (`u = hMul (1, 1, 1, 1) v`).
-/
theorem main :
    (∀ (R : Type*) [Ring R] (I J : R → Prop),
      (∀ x y, I x → I y → I (x + y)) →
      ∀ (hImul : ∀ r x, I x → I (r * x)),
      (∀ x y, J x → J y → J (x + y)) →
      ∀ (hJmul : ∀ r x, J x → J (r * x)),
      (∃ a b : R, I a ∧ J b ∧ a + b = 1) →
      ∃ Φ : {x : R // I x} × {y : R // J y} → R × {z : R // I z ∧ J z},
        Function.Injective Φ ∧ Function.Surjective Φ ∧
        (∀ r : R, ∀ p : {x : R // I x} × {y : R // J y},
          (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
              ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).1 = r * (Φ p).1 ∧
          (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
              ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).2.1 = r * (Φ p).2.1)) ∧
    ((∀ p q, isHurwitz p → isHurwitz q →
        isHurwitz (hMul p q) ∧ hNorm (hMul p q) = hNorm p * hNorm q) ∧
     (∀ q, isHurwitz q → (0 ≤ hNorm q ∧ (hNorm q = 0 ↔ q = (0, 0, 0, 0)))) ∧
     (∀ u v, isHurwitz u → isHurwitz v → v ≠ (0, 0, 0, 0) →
        ∃ q r, isHurwitz q ∧ isHurwitz r ∧ u = hAdd (hMul q v) r ∧
          0 ≤ hNorm r ∧ hNorm r < hNorm v) ∧
     (∀ I : (ℤ × ℤ × ℤ × ℤ) → Prop,
        (∀ x, I x → isHurwitz x) →
        I (0, 0, 0, 0) →
        (∀ x y, I x → I y → I (hSub x y)) →
        (∀ q x, isHurwitz q → I x → I (hMul q x)) →
        ∃ d, I d ∧ ∀ x, I x → ∃ q, isHurwitz q ∧ x = hMul q d)) ∧
    ((∀ q, isLipschitz q →
        hNorm (4, 0, 0, 0) ≤ hNorm (hSub (2, 2, 2, 2) (hMul q (4, 0, 0, 0)))) ∧
     (let I_lip (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
        ∃ a b, isLipschitz a ∧ isLipschitz b ∧
          x = hAdd (hMul a (4, 0, 0, 0)) (hMul b (2, 2, 2, 2))
      ¬ ∃ d, I_lip d ∧
        (∃ q1, isLipschitz q1 ∧ (4, 0, 0, 0) = hMul q1 d) ∧
        (∃ q2, isLipschitz q2 ∧ (2, 2, 2, 2) = hMul q2 d)) ∧
     (isHurwitz (1, 1, 1, 1) ∧ (2, 2, 2, 2) = hMul (1, 1, 1, 1) (4, 0, 0, 0))) := by
  sorry

end OMA.S_mo_314812
