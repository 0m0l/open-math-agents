import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# MO-59017: Algebraic Cochain Complex for Group Cohomology with Compact Support

We formalize the purely algebraic cochain complex `C•_c(Γ, {P_j}, V)` for group cohomology
with compact support (relative group cohomology with respect to a family of peripheral /
parabolic subgroups `{P_j}_{j ∈ J}`, cf. Haberland §2.1 and Hida Appendix p. 352), without
reference to classifying spaces `BΓ`:
1. Standard inhomogeneous bar differentials `d0, d1, d2` and mapping-cone compactly supported
   differentials `d0c, d1c, d2c`, with `d1 ∘ d0 = 0`, `d2 ∘ d1 = 0`, `d1c ∘ d0c = 0`,
   `d2c ∘ d1c = 0`.
2. Exactness of the 7-term algebraic long exact sequence
   `H⁰(Γ, V) → ∏_j H⁰(P_j, V) → H¹_c(Γ, {P_j}, V) → H¹(Γ, V) → ∏_j H¹(P_j, V) → H²_c(Γ, {P_j}, V) → H²(Γ, V)`
   at every interior term.
3. Exact identification of the image of `H¹_c(Γ, {P_j}, V) → H¹(Γ, V)` with the parabolic
   cohomology group `H¹_p(Γ, {P_j}, V) = Z¹_p / B¹`.
4. Strict enlargement witness: whenever `J` has at least two distinct peripheral indices
   (e.g., multiple cusps) and `V` is a nontrivial module with trivial `Γ`-action, `H¹_c`
   strictly contains a nonzero class in `ker(H¹_c → H¹)`.
5. Explicit compactly supported cup product `cup1c : C¹_c(Γ, {P_j}, V) × C¹(Γ, W) → C²_c(Γ, {P_j}, U)`
   for any `Γ`-equivariant bilinear pairing `B : V × W → U`, preserving cocycles and
   descending to cohomology `H¹_c × H¹ → H²_c`.
-/

namespace OMA.S_mo_59017

section Cochains

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [DistribMulAction Γ V]

/-- Standard inhomogeneous 0-coboundary differential `d⁰ : V → (Γ → V)`. -/
def d0 (v : V) (g : Γ) : V :=
  g • v - v

/-- Standard inhomogeneous 1-coboundary differential `d¹ : (Γ → V) → (Γ → Γ → V)`. -/
def d1 (u : Γ → V) (g h : Γ) : V :=
  g • u h - u (g * h) + u g

/-- Standard inhomogeneous 2-coboundary differential `d² : (Γ → Γ → V) → (Γ → Γ → Γ → V)`. -/
def d2 (w : Γ → Γ → V) (g h k : Γ) : V :=
  g • w h k - w (g * h) k + w g (h * k) - w g h

/-- Standard 1-cocycle predicate `u ∈ Z¹(Γ, V)`. -/
def IsZ1 (u : Γ → V) : Prop :=
  ∀ g h : Γ, d1 u g h = 0

/-- Standard 1-coboundary predicate `u ∈ B¹(Γ, V)`. -/
def IsB1 (u : Γ → V) : Prop :=
  ∃ v : V, ∀ g : Γ, u g = d0 v g

/-- Standard 2-cocycle predicate `w ∈ Z²(Γ, V)`. -/
def IsZ2 (w : Γ → Γ → V) : Prop :=
  ∀ g h k : Γ, d2 w g h k = 0

/-- Standard 2-coboundary predicate `w ∈ B²(Γ, V)`. -/
def IsB2 (w : Γ → Γ → V) : Prop :=
  ∃ u : Γ → V, ∀ g h : Γ, w g h = d1 u g h

/-- Compactly supported 0-differential `∂⁰ : C⁰_c → C¹_c`. -/
def d0c (J : Type*) (v : V) : (Γ → V) × (J → V) :=
  (d0 v, fun _ => v)

/-- Compactly supported 1-differential `∂¹ : C¹_c → C²_c` relative to `{P_j}_{j ∈ J}`. -/
def d1c {J : Type*} (P : J → Subgroup Γ) (x : (Γ → V) × (J → V)) :
    (Γ → Γ → V) × ((j : J) → P j → V) :=
  (d1 x.1, fun j p => x.1 p.1 - (p.1 • x.2 j - x.2 j))

/-- Compactly supported 2-differential `∂² : C²_c → C³_c` relative to `{P_j}_{j ∈ J}`. -/
def d2c {J : Type*} (P : J → Subgroup Γ) (y : (Γ → Γ → V) × ((j : J) → P j → V)) :
    (Γ → Γ → Γ → V) × ((j : J) → P j → P j → V) :=
  (d2 y.1, fun j p q => y.1 p.1 q.1 - (p.1 • y.2 j q - y.2 j (p * q) + y.2 j p))

/-- Compactly supported 1-cocycle predicate `x ∈ Z¹_c(Γ, {P_j}, V)`. -/
def IsZ1c {J : Type*} (P : J → Subgroup Γ) (x : (Γ → V) × (J → V)) : Prop :=
  (∀ g h : Γ, (d1c P x).1 g h = 0) ∧ (∀ (j : J) (p : P j), (d1c P x).2 j p = 0)

/-- Compactly supported 1-coboundary predicate `x ∈ B¹_c(Γ, {P_j}, V)`. -/
def IsB1c {J : Type*} (x : (Γ → V) × (J → V)) : Prop :=
  ∃ v : V, (∀ g : Γ, x.1 g = (d0c (Γ := Γ) J v).1 g) ∧ (∀ j : J, x.2 j = (d0c (Γ := Γ) J v).2 j)

/-- Parabolic 1-cocycle predicate `u ∈ Z¹_p(Γ, {P_j}, V)`. -/
def IsZ1p {J : Type*} (P : J → Subgroup Γ) (u : Γ → V) : Prop :=
  IsZ1 u ∧ ∀ j : J, ∃ v : V, ∀ p : P j, u p.1 = p.1 • v - v

/-- Compactly supported 2-cocycle predicate `y ∈ Z²_c(Γ, {P_j}, V)`. -/
def IsZ2c {J : Type*} (P : J → Subgroup Γ) (y : (Γ → Γ → V) × ((j : J) → P j → V)) : Prop :=
  (∀ g h k : Γ, (d2c P y).1 g h k = 0) ∧ (∀ (j : J) (p q : P j), (d2c P y).2 j p q = 0)

/-- Compactly supported 2-coboundary predicate `y ∈ B²_c(Γ, {P_j}, V)`. -/
def IsB2c {J : Type*} (P : J → Subgroup Γ) (y : (Γ → Γ → V) × ((j : J) → P j → V)) : Prop :=
  ∃ x : (Γ → V) × (J → V),
    (∀ g h : Γ, y.1 g h = (d1c P x).1 g h) ∧ (∀ (j : J) (p : P j), y.2 j p = (d1c P x).2 j p)

end Cochains

section CupProduct

variable {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [DistribMulAction Γ V]
variable {W : Type*} [AddCommGroup W] [DistribMulAction Γ W]
variable {U : Type*} [AddCommGroup U] [DistribMulAction Γ U]

/-- A `Γ`-equivariant bilinear pairing `V × W → U`. -/
structure EquivPairing (Γ V W U : Type*) [Group Γ]
    [AddCommGroup V] [DistribMulAction Γ V]
    [AddCommGroup W] [DistribMulAction Γ W]
    [AddCommGroup U] [DistribMulAction Γ U] where
  toFun : V → W → U
  map_add_left : ∀ v₁ v₂ w, toFun (v₁ + v₂) w = toFun v₁ w + toFun v₂ w
  map_add_right : ∀ v w₁ w₂, toFun v (w₁ + w₂) = toFun v w₁ + toFun v w₂
  map_smul : ∀ (g : Γ) (v : V) (w : W), toFun (g • v) (g • w) = g • toFun v w

/-- Standard inhomogeneous cup product `C¹(Γ, V) × C¹(Γ, W) → C²(Γ, U)`. -/
def cup1 (B : EquivPairing Γ V W U) (u₁ : Γ → V) (u₂ : Γ → W) (g h : Γ) : U :=
  B.toFun (u₁ g) (g • u₂ h)

/-- Compactly supported cup product `C¹_c(Γ, {P_j}, V) × C¹(Γ, W) → C²_c(Γ, {P_j}, U)`. -/
def cup1c {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    (x : (Γ → V) × (J → V)) (u₂ : Γ → W) : (Γ → Γ → U) × ((j : J) → P j → U) :=
  (cup1 B x.1 u₂, fun j p => B.toFun (x.2 j) (u₂ p.1))

end CupProduct

/-- Purely algebraic cochain complex for group cohomology with compact support:
cochain identities, 7-term exact sequence, parabolic cohomology identification,
multi-cusp strict enlargement of `H¹_c` over `H¹_p`, and compactly supported cup product
`H¹_c × H¹ → H²_c`. -/
theorem main :
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V],
      (∀ (v : V) (g h : Γ), d1 (d0 v) g h = 0) ∧
      (∀ (u : Γ → V) (g h k : Γ), d2 (d1 u) g h k = 0) ∧
      (∀ v : V, IsZ1c P (d0c J v)) ∧
      (∀ x : (Γ → V) × (J → V), IsZ2c P (d1c P x))) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V]
       (c : J → V), (∀ (j : J) (p : P j), p.1 • c j = c j) →
      IsZ1c P ((fun _ : Γ => (0 : V)), c) ∧
      (IsB1c ((fun _ : Γ => (0 : V)), c) ↔ ∃ v : V, (∀ g : Γ, g • v = v) ∧ ∀ j : J, c j = v)) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V]
       (x : (Γ → V) × (J → V)), IsZ1c P x →
      (IsB1 x.1 ↔ ∃ c : J → V, (∀ (j : J) (p : P j), p.1 • c j = c j) ∧
        IsB1c (x.1, fun j => x.2 j - c j))) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V]
       (u : Γ → V), IsZ1 u →
      ((∃ v : J → V, IsZ1c P (u, v)) ↔ IsZ1p P u)) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V],
      (∀ α : (j : J) → P j → V,
        (∀ (j : J) (p q : P j), p.1 • α j q - α j (p * q) + α j p = 0) →
        IsZ2c P ((fun (_ _ : Γ) => (0 : V)), α) ∧
        (IsB2c P ((fun (_ _ : Γ) => (0 : V)), α) ↔
          ∃ u : Γ → V, IsZ1 u ∧ ∀ j : J, ∃ v : V, ∀ p : P j, u p.1 - α j p = p.1 • v - v)) ∧
      (∀ y : (Γ → Γ → V) × ((j : J) → P j → V), IsZ2c P y →
        (IsB2 y.1 ↔
          ∃ α : (j : J) → P j → V,
            (∀ (j : J) (p q : P j), p.1 • α j q - α j (p * q) + α j p = 0) ∧
            IsB2c P (y.1, fun j p => y.2 j p - α j p)))) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) [DecidableEq J] (j₁ j₂ : J) (_ : j₁ ≠ j₂)
       (P : J → Subgroup Γ) (V : Type) [AddCommGroup V] [DistribMulAction Γ V]
       (v₀ : V) (_ : v₀ ≠ 0) (_ : ∀ (g : Γ) (v : V), g • v = v),
      ∃ x : (Γ → V) × (J → V), IsZ1c P x ∧ ¬ IsB1c x ∧ IsB1 x.1) ∧
    (∀ (Γ : Type) [Group Γ] (J : Type) (P : J → Subgroup Γ)
       (V : Type) [AddCommGroup V] [DistribMulAction Γ V]
       (W : Type) [AddCommGroup W] [DistribMulAction Γ W]
       (U : Type) [AddCommGroup U] [DistribMulAction Γ U]
       (B : EquivPairing Γ V W U)
       (x : (Γ → V) × (J → V)) (u₂ : Γ → W),
      (IsZ1 x.1 → IsZ1 u₂ → IsZ2 (cup1 B x.1 u₂)) ∧
      (IsZ1c P x → IsZ1 u₂ → IsZ2c P (cup1c P B x u₂)) ∧
      (IsB1c x → IsZ1 u₂ → IsB2c P (cup1c P B x u₂)) ∧
      (IsZ1c P x → IsB1 u₂ → IsB2c P (cup1c P B x u₂))) := by
  sorry

end OMA.S_mo_59017
