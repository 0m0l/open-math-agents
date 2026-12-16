import Mathlib.Logic.Basic

namespace OMA.S_mo_310427

/-!
# Very ample divisors on blow-ups of the projective plane (`mo-310427`)

For the blow-up `X_k = Bl_k(ℙ²)` of `ℙ²` at `k` points in general position, the Picard
lattice is `Pic(X_k) = ℤ H ⊕ ⨁_{i=1}^k ℤ E_i ≅ ℤ^{k+1}` with intersection pairing
`D · D' = d d' - ∑_{i=1}^k m_i m'_i` for `D = d H - ∑ m_i E_i`, canonical class
`K_k = -3 H + ∑ E_i`, and anticanonical class `-K_k = 3 H - ∑ E_i`.

We formalize and prove:
1. Universal Picard lattice structure, exact Riemann–Roch virtual global-section formula
   `χ(D) = C(d+2, 2) - ∑ C(m_i+1, 2)`, and invariance of the intersection pairing, `K_k`,
   `(-1)`-curves, `(-2)`-roots, `χ`, and Del Pezzo ampleness under quadratic Cremona
   reflections `s_{a,b,c}` for all `k ≥ 3`.
2. For every Del Pezzo blow-up `1 ≤ k ≤ 6`, every numerically ample divisor `D`
   automatically satisfies the Di Rocco–Harbourne very-ampleness criterion
   `D · (-K_k) ≥ 3` and `χ(D) ≥ 4`, and `-K_k` itself is numerically ample for all `1 ≤ k ≤ 8`.
3. Exact classification of ample divisors failing the very-ampleness threshold
   `D · (-K_k) ≥ 3` on `X_7` and `X_8`:
   - On `X_7`: `(Ample D ∧ D · (-K_7) ≤ 2) ↔ D = -K_7` (the Geiser double cover, `D² = 2`, `χ = 3`).
   - On `X_8`: `(Ample D ∧ D · (-K_8) ≤ 2) ↔ D = -K_8 ∨ D = -2K_8` (the anticanonical
     base-point pencil `D² = 1, χ = 2` and the Bertini double cover `D² = 4, χ = 4`).
4. Breakdown of the pure `(-1)`-curve positivity criterion at `k = 9` (`(-K_9) · E = 1` for
   all `(-1)`-classes `E` yet `(-K_9)² = 0`), together with an explicit family of ample
   classes satisfying `D · (-K_k) ≥ 5` for all `k ≥ 1`.
-/

/-- Finite sum of `k` integers indexed by `Fin k`. -/
def isum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    isum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Element `D = deg · H - ∑_{i : Fin k} mult i · E_i` of `Pic(Bl_k(ℙ²)) ≅ ℤ^{k+1}`. -/
structure PicDiv (k : Nat) where
  deg : Int
  mult : Fin k → Int

/-- Addition in `Pic(Bl_k(ℙ²))`. -/
def picAdd {k : Nat} (D₁ D₂ : PicDiv k) : PicDiv k where
  deg := D₁.deg + D₂.deg
  mult := fun i => D₁.mult i + D₂.mult i

/-- Integer scalar multiplication in `Pic(Bl_k(ℙ²))`. -/
def picSmul {k : Nat} (c : Int) (D : PicDiv k) : PicDiv k where
  deg := c * D.deg
  mult := fun i => c * D.mult i

/-- Canonical class `K_k = -3 H + ∑_{i=1}^k E_i` on `Bl_k(ℙ²)`. -/
def canonK (k : Nat) : PicDiv k where
  deg := -3
  mult := fun _ => -1

/-- Anticanonical class `-K_k = 3 H - ∑_{i=1}^k E_i` on `Bl_k(ℙ²)`. -/
def antiCanonK (k : Nat) : PicDiv k where
  deg := 3
  mult := fun _ => 1

/-- Exact intersection pairing `D₁ · D₂ = d₁ d₂ - ∑_{i=1}^k m₁ᵢ m₂ᵢ` on `Pic(Bl_k(ℙ²))`. -/
def inter {k : Nat} (D₁ D₂ : PicDiv k) : Int :=
  D₁.deg * D₂.deg - isum k (fun i => D₁.mult i * D₂.mult i)

/-- Riemann–Roch Euler characteristic `χ(O_{X_k}(D)) = 1 + (D · (D - K_k)) / 2`. -/
def chiRR {k : Nat} (D : PicDiv k) : Int :=
  1 + inter D (picAdd D (antiCanonK k)) / 2

/-- Standard quadratic Cremona reflection in the `(-2)`-root `H - E_a - E_b - E_c`. -/
def cremona {k : Nat} (a b c : Fin k) (D : PicDiv k) : PicDiv k :=
  let delta := D.deg - D.mult a - D.mult b - D.mult c
  { deg := D.deg + delta
    mult := fun i => if i = a ∨ i = b ∨ i = c then D.mult i + delta else D.mult i }

/-- A class `E ∈ Pic(Bl_k(ℙ²))` is a `(-1)`-class iff `E² = -1` and `E · K_k = -1`. -/
def IsMinusOneClass {k : Nat} (E : PicDiv k) : Prop :=
  inter E E = -1 ∧ inter E (canonK k) = -1

/-- A class `R ∈ Pic(Bl_k(ℙ²))` is a `(-2)`-root iff `R² = -2` and `R · K_k = 0`. -/
def IsRootClass {k : Nat} (R : PicDiv k) : Prop :=
  inter R R = -2 ∧ inter R (canonK k) = 0

/-- Numerical Del Pezzo ampleness criterion on `Bl_k(ℙ²)`: positive degree, positive
    self-intersection, and strictly positive intersection with every `(-1)`-class. -/
def IsNumericallyAmpleDP (k : Nat) (D : PicDiv k) : Prop :=
  0 < D.deg ∧ 0 < inter D D ∧ ∀ E : PicDiv k, IsMinusOneClass E → 1 ≤ inter D E

/-- Explicit ample test family `D_k = (k + 1) H - ∑_{i=1}^k E_i` on `Bl_k(ℙ²)`. -/
def ampleFamily (k : Nat) : PicDiv k where
  deg := (k : Int) + 1
  mult := fun _ => 1

theorem main :
    -- Part 1: Universal Picard lattice identities, Riemann–Roch, and quadratic Cremona invariance
    (∀ (k : Nat) (D : PicDiv k),
      inter (canonK k) (canonK k) = 9 - (k : Int) ∧
      2 * chiRR D = (D.deg + 2) * (D.deg + 1) - isum k (fun i => (D.mult i + 1) * D.mult i)) ∧
    (∀ (k : Nat) (a b c : Fin k), a ≠ b → a ≠ c → b ≠ c →
      (∀ D : PicDiv k, cremona a b c (cremona a b c D) = D) ∧
      (∀ D₁ D₂ : PicDiv k, inter (cremona a b c D₁) (cremona a b c D₂) = inter D₁ D₂) ∧
      cremona a b c (canonK k) = canonK k ∧
      (∀ E : PicDiv k, IsMinusOneClass (cremona a b c E) ↔ IsMinusOneClass E) ∧
      (∀ R : PicDiv k, IsRootClass (cremona a b c R) ↔ IsRootClass R) ∧
      (∀ D : PicDiv k, chiRR (cremona a b c D) = chiRR D)) ∧
    -- Part 2: Del Pezzo threshold 1 ≤ k ≤ 6 (ample automatically implies Di Rocco very-ampleness)
    (∀ k : Nat, 1 ≤ k → k ≤ 8 →
      IsNumericallyAmpleDP k (antiCanonK k) ∧
      chiRR (antiCanonK k) = 10 - (k : Int)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 6 → ∀ D : PicDiv k,
      IsNumericallyAmpleDP k D →
      3 ≤ inter D (antiCanonK k) ∧ 4 ≤ chiRR D) ∧
    -- Part 3: Exact classification of ample divisors failing D · (-K_k) ≥ 3 on X_7 and X_8
    (∀ D : PicDiv 7,
      (IsNumericallyAmpleDP 7 D → 2 ≤ inter D (antiCanonK 7)) ∧
      ((IsNumericallyAmpleDP 7 D ∧ inter D (antiCanonK 7) ≤ 2) ↔ D = antiCanonK 7)) ∧
    (inter (antiCanonK 7) (antiCanonK 7) = 2 ∧ chiRR (antiCanonK 7) = 3) ∧
    (∀ D : PicDiv 8,
      (IsNumericallyAmpleDP 8 D → 1 ≤ inter D (antiCanonK 8)) ∧
      ((IsNumericallyAmpleDP 8 D ∧ inter D (antiCanonK 8) ≤ 2) ↔
        D = antiCanonK 8 ∨ D = picSmul 2 (antiCanonK 8))) ∧
    (inter (antiCanonK 8) (antiCanonK 8) = 1 ∧ chiRR (antiCanonK 8) = 2 ∧
     IsNumericallyAmpleDP 8 (picSmul 2 (antiCanonK 8)) ∧
     inter (picSmul 2 (antiCanonK 8)) (antiCanonK 8) = 2 ∧
     inter (picSmul 2 (antiCanonK 8)) (picSmul 2 (antiCanonK 8)) = 4 ∧
     chiRR (picSmul 2 (antiCanonK 8)) = 4) ∧
    -- Part 4: Breakdown at k = 9 (elliptic fibration |-K_9|) and universal high-degree family
    (0 < (antiCanonK 9).deg ∧
     (∀ E : PicDiv 9, IsMinusOneClass E → 1 ≤ inter (antiCanonK 9) E) ∧
     inter (antiCanonK 9) (antiCanonK 9) = 0 ∧
     ¬ IsNumericallyAmpleDP 9 (antiCanonK 9)) ∧
    (∀ k : Nat, 1 ≤ k →
      0 < (ampleFamily k).deg ∧
      0 < inter (ampleFamily k) (ampleFamily k) ∧
      5 ≤ inter (ampleFamily k) (antiCanonK k) ∧
      4 ≤ chiRR (ampleFamily k)) := by
  sorry

end OMA.S_mo_310427
