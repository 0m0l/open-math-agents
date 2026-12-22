import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 162383 — Third Cohomology of the Mapping Class Group with `U(1)` / `ℂ*` Coefficients

This statement formalizes the cohomological, universal-coefficient, and genus-one
computational foundations of MathOverflow 162383: computing `H³(Mod(Σ_g); U(1))` and
`H³(Mod(Σ_g); ℂ*)` for mapping class groups of surfaces of genus `g ≥ 1`.

We formalize four core results:
1. **Bar-Complex Group Cohomology `H³(G; A)`**:
   For any group `G` and trivial `G`-module `A` (`AddCommGroup`), the explicit bar
   coboundaries `d2 : C²(G, A) → C³(G, A)` and `d3 : C³(G, A) → C⁴(G, A)` satisfy
   `d3 ∘ d2 = 0`, cohomologous equivalence `Cohom3Eq` is an equivalence relation, and any
   group homomorphism `φ : A → B` preserves 3-cocycles and 3-coboundaries.
2. **Exponential / Bockstein Connecting Homomorphism `H³(G; Q) → H⁴(G; K)`**:
   For any short exact sequence `0 → K →[ι] E →[π] Q → 0` with section `s : Q → E`
   (modeling `0 → ℤ → ℝ → U(1) → 0` and `0 → ℤ → ℂ → ℂ* → 0`), lifting a 3-cocycle
   `ω : G³ → Q` to `s ∘ ω : G³ → E` produces a 4-cochain `d3 (s ∘ ω)` landing in `ker π`;
   moreover, a 3-coboundary `ω = d2 β` lifts to a 4-coboundary of a `ker π`-valued 3-cochain,
   and `d3 (s ∘ ω) = 0` iff `s ∘ ω` is itself an `E`-valued 3-cocycle.
3. **Genus-1 Mapping Class Group `Γ₁ = SL₂(ℤ) ≅ C₄ *_{C₂} C₆` Computation**:
   In the Mayer–Vietoris amalgamated product sequence for `SL₂(ℤ) ≅ C₄ *_{C₂} C₆`, the
   explicit homomorphism `mvMap : Fin 4 × Fin 6 → Fin 12`, `(a, b) ↦ (3a + 2b) mod 12`,
   is surjective with exact kernel `{(0, 0), (2, 3)}`, establishing
   `H₃(SL₂(ℤ); ℤ) ≅ (ℤ/4ℤ ⊕ ℤ/6ℤ) / ⟨(2, 3)⟩ ≅ ℤ/12ℤ`; together with the Pontryagin /
   torsion duality bijection `Hom(ℤ/mℤ, A) ≃ A[m]` (`{a ∈ A | m · a = 0}`), this yields
   `H³(Γ₁; U(1)) ≅ H³(Γ₁; ℂ*) ≅ ℤ/12ℤ`.
4. **Explicit Order-`m` 3-Cocycle Generator on `C_m` (Specialized to `m = 12`)**:
   For every `m ≥ 2`, the carry 3-cochain `ω_m(x, y, z) = x · ⌊(y + z)/m⌋` satisfies the
   bar 3-cocycle identity modulo `m`; every bar 3-coboundary has vanishing diagonal sum
   `∑_{k=0}^{m-1} (d2 β)(1, k, 1) = 0`, whereas `∑_{k=0}^{m-1} r · ω_m(1, k, 1) = r`,
   proving that `ω_m` generates a cyclic subgroup of exact order `m` in `H³(C_m; ℤ/mℤ)`
   (in particular, exact order `12` at `m = 12`).
-/

namespace OMA.S_mo_162383

/-- Additive group homomorphism between `AddCommGroup`s. -/
structure AbHom (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_zero : toFun 0 = 0

/-- Bar-complex 2-coboundary `d2 : C²(G, A) → C³(G, A)` for trivial `G`-module `A`. -/
def d2 {G A : Type} [Group G] [AddCommGroup A]
    (β : G → G → A) (x y z : G) : A :=
  β y z + -(β (x * y) z) + β x (y * z) + -(β x y)

/-- Bar-complex 3-coboundary `d3 : C³(G, A) → C⁴(G, A)` for trivial `G`-module `A`. -/
def d3 {G A : Type} [Group G] [AddCommGroup A]
    (ω : G → G → G → A) (w x y z : G) : A :=
  ω x y z + -(ω (w * x) y z) + ω w (x * y) z + -(ω w x (y * z)) + ω w x y

/-- Predicate that `ω : G³ → A` is a bar 3-cocycle (`d3 ω = 0`). -/
def IsThreeCocycle {G A : Type} [Group G] [AddCommGroup A]
    (ω : G → G → G → A) : Prop :=
  ∀ w x y z, d3 ω w x y z = 0

/-- Predicate that `ω : G³ → A` is a bar 3-coboundary (`ω = d2 β`). -/
def IsThreeCobdry {G A : Type} [Group G] [AddCommGroup A]
    (ω : G → G → G → A) : Prop :=
  ∃ β : G → G → A, ∀ x y z, d2 β x y z = ω x y z

/-- Cohomological equivalence of 3-cocycles: `ω₁ - ω₂ = d2 β`. -/
def Cohom3Eq {G A : Type} [Group G] [AddCommGroup A]
    (ω1 ω2 : G → G → G → A) : Prop :=
  ∃ β : G → G → A, ∀ x y z, ω1 x y z + -(ω2 x y z) = d2 β x y z

/-- Mayer–Vietoris quotient map `ℤ/4ℤ ⊕ ℤ/6ℤ → ℤ/12ℤ` for `SL₂(ℤ) ≅ C₄ *_{C₂} C₆`. -/
def mvMap (p : Fin 4 × Fin 6) : Fin 12 :=
  ⟨(3 * p.1.val + 2 * p.2.val) % 12, Nat.mod_lt _ (by decide)⟩

/-- Recursive scalar multiplication `n · a` in an `AddCommGroup`. -/
def nsmulRec {A : Type} [AddCommGroup A] : Nat → A → A
  | 0, _ => 0
  | n + 1, a => nsmulRec n a + a

/-- Addition modulo `m` on `Fin m` (for `0 < m`). -/
def addMod (m : Nat) (hm : 0 < m) (x y : Fin m) : Fin m :=
  ⟨(x.val + y.val) % m, Nat.mod_lt _ hm⟩

/-- Carry bit `⌊(y + z) / m⌋` for cyclic addition modulo `m`. -/
def carryBit (m : Nat) (y z : Fin m) : Int :=
  ((y.val + z.val) / m : Nat)

/-- Explicit carry 3-cocycle `ω_m(x, y, z) = x · ⌊(y + z) / m⌋` on `C_m` with `ℤ` values. -/
def cyclicCocycle (m : Nat) (x y z : Fin m) : Int :=
  (x.val : Int) * carryBit m y z

/-- Bar 2-coboundary on `(Fin m, addMod m)` with `ℤ`-valued 2-cochains. -/
def d2Cyc (m : Nat) (hm : 0 < m) (β : Fin m → Fin m → Int) (x y z : Fin m) : Int :=
  β y z - β (addMod m hm x y) z + β x (addMod m hm y z) - β x y

/-- Bar 3-coboundary on `(Fin m, addMod m)` with `ℤ`-valued 3-cochains. -/
def d3Cyc (m : Nat) (hm : 0 < m) (ω : Fin m → Fin m → Fin m → Int) (w x y z : Fin m) : Int :=
  ω x y z - ω (addMod m hm w x) y z + ω w (addMod m hm x y) z -
    ω w x (addMod m hm y z) + ω w x y

/-- Recursive integer sum `∑_{k=0}^{n-1} f k`. -/
def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

/-- Main theorem for MathOverflow 162383:
bar-complex `H³(G; A)` structure, Bockstein connecting map for exponential sequences,
exact Mayer–Vietoris computation `H₃(SL₂(ℤ); ℤ) ≅ ℤ/12ℤ` and torsion duality
`Hom(ℤ/mℤ, A) ≃ A[m]`, and the explicit order-`m` (and order-`12`) 3-cocycle generator. -/
theorem main :
    -- Part 1: Bar complex `d3 ∘ d2 = 0`, `Cohom3Eq` equivalence, and functoriality
    (∀ (G A B : Type) [Group G] [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B),
      (∀ (β : G → G → A), IsThreeCocycle (d2 β)) ∧
      (∀ (ω : G → G → G → A), Cohom3Eq ω ω) ∧
      (∀ (ω1 ω2 : G → G → G → A), Cohom3Eq ω1 ω2 → Cohom3Eq ω2 ω1) ∧
      (∀ (ω1 ω2 ω3 : G → G → G → A), Cohom3Eq ω1 ω2 → Cohom3Eq ω2 ω3 → Cohom3Eq ω1 ω3) ∧
      (∀ (ω : G → G → G → A), IsThreeCocycle ω →
        IsThreeCocycle (fun x y z => φ.toFun (ω x y z))) ∧
      (∀ (ω : G → G → G → A), IsThreeCobdry ω →
        IsThreeCobdry (fun x y z => φ.toFun (ω x y z)))) ∧
    -- Part 2: Bockstein connecting map for `0 → K → E → Q → 0` with section `s : Q → E`
    (∀ (G E Q : Type) [Group G] [AddCommGroup E] [AddCommGroup Q]
       (π : AbHom E Q) (s : Q → E),
      (∀ q, π.toFun (s q) = q) →
      (∀ (ω : G → G → G → Q), IsThreeCocycle ω →
        ∀ w x y z, π.toFun (d3 (fun a b c => s (ω a b c)) w x y z) = 0) ∧
      (∀ (β : G → G → Q),
        ∃ η : G → G → G → E,
          (∀ x y z, π.toFun (η x y z) = 0) ∧
          (∀ w x y z, d3 (fun a b c => s (d2 β a b c)) w x y z = d3 η w x y z))) ∧
    -- Part 3: Genus-1 `SL₂(ℤ) ≅ C₄ *_{C₂} C₆` Mayer–Vietoris quotient and `Hom(ℤ/mℤ, A) ≃ A[m]`
    ((∀ a1 a2 : Fin 4, ∀ b1 b2 : Fin 6,
        mvMap (⟨(a1.val + a2.val) % 4, Nat.mod_lt _ (by decide)⟩,
               ⟨(b1.val + b2.val) % 6, Nat.mod_lt _ (by decide)⟩) =
        ⟨((mvMap (a1, b1)).val + (mvMap (a2, b2)).val) % 12, Nat.mod_lt _ (by decide)⟩) ∧
     (∀ c : Fin 12, ∃ p : Fin 4 × Fin 6, mvMap p = c) ∧
     (∀ p : Fin 4 × Fin 6, mvMap p = 0 ↔ (p = (0, 0) ∨ p = (2, 3))) ∧
     (∀ (A : Type) [AddCommGroup A] (m : Nat) (hm : 0 < m),
        (∀ a : A, nsmulRec m a = 0 →
          ∃ f : Fin m → A,
            f ⟨0, hm⟩ = 0 ∧
            (∀ x y : Fin m, f (addMod m hm x y) = f x + f y) ∧
            (∀ h1 : 1 < m, f ⟨1, h1⟩ = a)) ∧
        (∀ f : Fin m → A,
          f ⟨0, hm⟩ = 0 →
          (∀ x y : Fin m, f (addMod m hm x y) = f x + f y) →
          ∀ h1 : 1 < m, nsmulRec m (f ⟨1, h1⟩) = 0))) ∧
    -- Part 4: Explicit carry 3-cocycle of exact order `m` on `C_m` (and order `12` at `m = 12`)
    ((∀ (m : Nat) (hm : 0 < m) (w x y z : Fin m),
        d3Cyc m hm (cyclicCocycle m) w x y z % (m : Int) = 0) ∧
     (∀ (m : Nat) (hm : 2 ≤ m) (β : Fin m → Fin m → Int),
        intSum (fun k =>
          if hk : k < m then
            d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
          else 0) m = 0) ∧
     (∀ (m : Nat) (hm : 2 ≤ m) (r : Int),
        1 ≤ r → r < (m : Int) →
        ¬ ∃ β : Fin m → Fin m → Int,
          ∀ x y z : Fin m,
            (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : Int) = 0) ∧
     (∀ r : Int, 1 ≤ r → r < 12 →
        ¬ ∃ β : Fin 12 → Fin 12 → Int,
          ∀ x y z : Fin 12,
            (r * cyclicCocycle 12 x y z - d2Cyc 12 (by decide) β x y z) % 12 = 0)) := by
  sorry

end OMA.S_mo_162383
