import Mathlib.Logic.Basic

/-!
# Problem mo-30588: Dehn-twist presentation of a periodic map of a Riemann surface

We formalize from first principles the Picard-Lefschetz symplectic action of
Dehn twists on `H₁(Σ_g; ℤ) ≅ ℤ^{2g}` and explicit Dehn-twist presentations of
periodic mapping classes (including Kodaira elliptic singular-fiber monodromies
in genus `1` and Ishizaka's hyperelliptic chain periodic maps in genus `2`):

1. **General arbitrary-genus `g` Picard-Lefschetz Dehn-twist theory**:
   On `H₁(Σ_g; ℤ) = Fin g → ℤ × ℤ` equipped with the standard symplectic
   intersection form `ω(u, v) = ∑_{i=0}^{g-1} (uᵢ.1 * vᵢ.2 - uᵢ.2 * vᵢ.1)`,
   the right-handed Dehn twist `T_c(v) = v + ω(v, c) • c` satisfies:
   - Symplectic invariance `ω(T_c u, T_c v) = ω(u, v)`,
   - Exact two-sided inverse `T_c⁻¹(v) = v - ω(v, c) • c`,
   - Disjointness commutation: `ω(c₁, c₂) = 0 → T_{c₁} ∘ T_{c₂} = T_{c₂} ∘ T_{c₁}`,
   - Braid relation: `ω(c₁, c₂)² = 1 → T_{c₁} ∘ T_{c₂} ∘ T_{c₁} = T_{c₂} ∘ T_{c₁} ∘ T_{c₂}`,
   - Word-level symplectic invariance for any product of Dehn twists `applyWord g w`.
2. **Genus-1 (`Σ₁`) periodic Dehn-twist presentations (Kodaira monodromies)**:
   For the standard `(a, b)`-chain (`ω(a, b) = 1`), the explicit Dehn-twist
   words `[a, b]` (Kodaira `II`), `[a, b, a]` (Kodaira `III`), `[a, b, a, b]`
   (Kodaira `IV`), and `[a, b, a, b, a, b]` (hyperelliptic involution / Kodaira
   `I₀*`) have exact orders `6, 4, 3, 2` respectively, with `[a, b]³ = [a, b, a]² = -I₂`.
3. **Genus-2 (`Σ₂`) Ishizaka hyperelliptic chain periodic presentations**:
   For the standard 5-chain `(c₁, c₂, c₃, c₄, c₅)` in `H₁(Σ₂; ℤ) = ℤ⁴`
   (`ω(cᵢ, cᵢ₊₁) = 1` and `ω(cᵢ, cⱼ) = 0` for `|i - j| ≥ 2`):
   - Wiman maximal-order `4g + 2 = 10` map `W₁₀ = [c₁, c₂, c₃, c₄]` has exact
     order `10` with `W₁₀⁵ = -I₄`,
   - `2g + 2 = 6` map `W₆ = [c₁, c₂, c₃, c₄, c₅]` has exact order `6` with
     `W₆³ ≠ -I₄` (its cube is the non-hyperelliptic involution, distinct from `-I₄`),
   - `W₁₀²` has exact order `5` and `W₆²` has exact order `3`,
   - The symmetric palindrome `W_ι = [c₁, c₂, c₃, c₄, c₅, c₅, c₄, c₃, c₂, c₁]`
     equals `-I₄` (the hyperelliptic involution) and has exact order `2`.
-/

namespace OMA.S_mo_30588

/-- Homology lattice `H₁(Σ_g; ℤ) ≅ ℤ^{2g}` represented as `g` symplectic pairs. -/
abbrev Vec2 (g : Nat) := Fin g → Int × Int

/-- Negation `-v` in `H₁(Σ_g; ℤ)` (action of the hyperelliptic involution `-I_{2g}`). -/
def vecNeg {g : Nat} (v : Vec2 g) : Vec2 g :=
  fun i => (-(v i).1, -(v i).2)

/-- Sum of an `Int`-valued function over `Fin g`. -/
def sumFin : ∀ {g : Nat}, (Fin g → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

/-- Standard symplectic intersection pairing `ω(u, v)` on `H₁(Σ_g; ℤ)`. -/
def sympForm (g : Nat) (u v : Vec2 g) : Int :=
  sumFin (fun i => (u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- Picard-Lefschetz action of the right-handed Dehn twist `T_c` on `H₁(Σ_g; ℤ)`. -/
def dehnTwist (g : Nat) (c v : Vec2 g) : Vec2 g :=
  let w := sympForm g v c
  fun i => ((v i).1 + w * (c i).1, (v i).2 + w * (c i).2)

/-- Inverse (left-handed) Dehn twist `T_c⁻¹` on `H₁(Σ_g; ℤ)`. -/
def dehnTwistInv (g : Nat) (c v : Vec2 g) : Vec2 g :=
  let w := sympForm g v c
  fun i => ((v i).1 - w * (c i).1, (v i).2 - w * (c i).2)

/-- Action of a Dehn-twist word `[c₁, ..., c_m]` (rightmost applied first, matching
composition `T_{c₁} ∘ ... ∘ T_{c_m}`). -/
def applyWord (g : Nat) : List (Vec2 g) → Vec2 g → Vec2 g
  | [], v => v
  | c :: rest, v => dehnTwist g c (applyWord g rest v)

/-- `k`-fold iterate of a Dehn-twist word on `H₁(Σ_g; ℤ)`. -/
def iterWord (g : Nat) (w : List (Vec2 g)) : Nat → Vec2 g → Vec2 g
  | 0, v => v
  | k + 1, v => applyWord g w (iterWord g w k v)

/-- Exact finite order `d` of a Dehn-twist word `w` on `H₁(Σ_g; ℤ)`. -/
def HasExactWordOrder (g : Nat) (w : List (Vec2 g)) (d : Nat) : Prop :=
  0 < d ∧
  (∀ v : Vec2 g, iterWord g w d v = v) ∧
  ∀ k : Nat, 0 < k → k < d → ¬ (∀ v : Vec2 g, iterWord g w k v = v)

/-- Genus-1 standard meridian curve `a = (1, 0)`. -/
def g1A : Vec2 1 := fun _ => (1, 0)

/-- Genus-1 standard longitude curve `b = (0, 1)`. -/
def g1B : Vec2 1 := fun _ => (0, 1)

/-- Genus-2 standard 5-chain curve `c₁ = e₁`. -/
def g2C1 : Vec2 2 := fun i => if i.val = 0 then (1, 0) else (0, 0)

/-- Genus-2 standard 5-chain curve `c₂ = f₁`. -/
def g2C2 : Vec2 2 := fun i => if i.val = 0 then (0, 1) else (0, 0)

/-- Genus-2 standard 5-chain curve `c₃ = -e₁ + e₂`. -/
def g2C3 : Vec2 2 := fun i => if i.val = 0 then (-1, 0) else (1, 0)

/-- Genus-2 standard 5-chain curve `c₄ = f₂`. -/
def g2C4 : Vec2 2 := fun i => if i.val = 0 then (0, 0) else (0, 1)

/-- Genus-2 standard 5-chain curve `c₅ = -e₂`. -/
def g2C5 : Vec2 2 := fun i => if i.val = 0 then (0, 0) else (-1, 0)

theorem main :
    -- (1) General arbitrary-genus `g` Picard-Lefschetz Dehn-twist laws.
    (∀ g : Nat, ∀ c u v : Vec2 g,
      sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v ∧
      dehnTwistInv g c (dehnTwist g c v) = v ∧
      dehnTwist g c (dehnTwistInv g c v) = v) ∧
    (∀ g : Nat, ∀ c₁ c₂ v : Vec2 g,
      (sympForm g c₁ c₂ = 0 →
        dehnTwist g c₁ (dehnTwist g c₂ v) = dehnTwist g c₂ (dehnTwist g c₁ v)) ∧
      (sympForm g c₁ c₂ * sympForm g c₁ c₂ = 1 →
        dehnTwist g c₁ (dehnTwist g c₂ (dehnTwist g c₁ v)) =
        dehnTwist g c₂ (dehnTwist g c₁ (dehnTwist g c₂ v)))) ∧
    (∀ g : Nat, ∀ w : List (Vec2 g), ∀ u v : Vec2 g,
      sympForm g (applyWord g w u) (applyWord g w v) = sympForm g u v) ∧
    -- (2) Genus-1 explicit Dehn-twist presentations of all periodic orders `6, 4, 3, 2`.
    (sympForm 1 g1A g1B = 1 ∧
      HasExactWordOrder 1 [g1A, g1B] 6 ∧
      HasExactWordOrder 1 [g1A, g1B, g1A] 4 ∧
      HasExactWordOrder 1 [g1A, g1B, g1A, g1B] 3 ∧
      HasExactWordOrder 1 [g1A, g1B, g1A, g1B, g1A, g1B] 2 ∧
      (∀ v : Vec2 1, iterWord 1 [g1A, g1B] 3 v = vecNeg v) ∧
      (∀ v : Vec2 1, iterWord 1 [g1A, g1B, g1A] 2 v = vecNeg v)) ∧
    -- (3) Genus-2 Ishizaka hyperelliptic 5-chain incidence and periodic Dehn-twist
    -- presentations of orders `10, 6, 5, 3, 2` (including the palindrome `-I₄`).
    (sympForm 2 g2C1 g2C2 = 1 ∧ sympForm 2 g2C2 g2C3 = 1 ∧
      sympForm 2 g2C3 g2C4 = 1 ∧ sympForm 2 g2C4 g2C5 = 1 ∧
      sympForm 2 g2C1 g2C3 = 0 ∧ sympForm 2 g2C1 g2C4 = 0 ∧
      sympForm 2 g2C1 g2C5 = 0 ∧ sympForm 2 g2C2 g2C4 = 0 ∧
      sympForm 2 g2C2 g2C5 = 0 ∧ sympForm 2 g2C3 g2C5 = 0 ∧
      HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4] 10 ∧
      HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 ∧
      HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] 5 ∧
      HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] 3 ∧
      HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] 2 ∧
      (∀ v : Vec2 2, iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 v = vecNeg v) ∧
      (iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 3 g2C1 ≠ vecNeg g2C1) ∧
      (∀ v : Vec2 2, applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v =
        vecNeg v)) := by
  sorry

end OMA.S_mo_30588
