import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Connected.PathConnected

/-!
# Lie Group Isomorphisms: `Aut(G)` vs `Mod(G)` and Isotopy of Automorphisms (mo-159867)

Given a topological (in particular, Lie) group `G`, let `Aut(G) = (G ≃ₜ* G)` be the group of
topological group automorphisms and `Mod(G) = Homeo(G) / isotopy` be the mapping class group of the
underlying space. This statement formalizes the structural relationship between `Aut(G)` and
`Mod(G)`, and the criteria for when two automorphisms are isotopic as homeomorphisms:

1. **Mapping class group & canonical homomorphism `Φ : Aut(G) → Mod(G)`**:
   For any topological space `X`, isotopy through homeomorphisms is an equivalence relation and a
   group congruence on `X ≃ₜ X`, so `Homeo₀(X)` is a normal subgroup and `Mod(X) = Homeo(X)/Homeo₀(X)`
   is well-defined. For any topological group `G`, `toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G)` is an
   injective group homomorphism inducing `Φ : Aut(G) → Mod(G)`.
2. **Semidirect splitting & basepoint-preserving reduction (`Mod_*(G) ≅ Mod(G)`)**:
   Every homeomorphism `f : G ≃ₜ G` factors uniquely as `f = L_g ∘ h` with `g ∈ G` and `h(1) = 1`.
   Moreover, for *every* topological group `G` (without assuming connectedness), two basepoint-fixing
   homeomorphisms (in particular, any two automorphisms) are freely isotopic if and only if they are
   isotopic through basepoint-fixing homeomorphisms (`H̃(t, x) = H(t, 1)⁻¹ · H(t, x)`). When `G` is
   path-connected, every left translation is isotopic to `id_G`, so every mapping class is represented
   by a basepoint-fixing homeomorphism.
3. **Universal sufficient criterion (`Inn(G₀) ≤ Aut₀(G) ≤ ker Φ`)**:
   Every automorphism-isotopy yields a basepoint-preserving homeomorphism isotopy. In particular, for
   every `g` in the path-component of `1 ∈ G`, conjugation `Inn(g)(x) = g x g⁻¹` is
   automorphism-isotopic to `id_G`; thus for path-connected `G`, `Φ` factors through `Out(G)`.
4. **Universal `π₁`-obstruction & Eckmann–Hilton**:
   For every topological group `G`, pointwise multiplication of loops at `1` is path-homotopic rel
   endpoints to concatenation, making `π₁(G, 1)` abelian; and any two automorphisms that are isotopic
   as homeomorphisms induce identical maps on `π₁(G, 1)`.
5. **Sharpness & classification on Euclidean Lie groups `ℝⁿ` (`n ≥ 1`) and `ℝ`**:
   For every `n ≥ 1`, positive scalar dilations `x ↦ c • x` (`c > 0`, `c ≠ 1`) are non-inner
   automorphisms in `ker Φ` (showing `Inn(G) ⊊ ker Φ` in general), while on `ℝ` the scaling
   automorphism `x ↦ c * x` (`c ≠ 0`) is isotopic to `id_ℝ` if and only if `c > 0` (showing
   `ker Φ ⊊ Aut(G)` in general).
-/

namespace OMA.S_mo_159867

/-- Two self-homeomorphisms `f, g : X ≃ₜ X` are isotopic if there is a path `H : I → (X ≃ₜ X)`
    from `f` to `g` whose evaluation and inverse evaluation are jointly continuous on `I × X`. -/
def Isotopic {X : Type*} [TopologicalSpace X] (f g : X ≃ₜ X) : Prop :=
  ∃ H : unitInterval → X ≃ₜ X,
    Continuous (fun p : unitInterval × X => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × X => (H p.1).symm p.2) ∧
    H 0 = f ∧ H 1 = g

/-- Basepoint-preserving isotopy between self-homeomorphisms of a topological group `G`,
    fixing `1 : G` at every time `t ∈ [0, 1]`. -/
def IsotopicRelOne {G : Type*} [TopologicalSpace G] [One G] (f g : G ≃ₜ G) : Prop :=
  ∃ H : unitInterval → G ≃ₜ G,
    Continuous (fun p : unitInterval × G => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × G => (H p.1).symm p.2) ∧
    (∀ t : unitInterval, H t 1 = 1) ∧
    H 0 = f ∧ H 1 = g

/-- Isotopy through topological group automorphisms `G ≃ₜ* G`. -/
def AutIsotopic {G : Type*} [TopologicalSpace G] [Group G] (φ ψ : G ≃ₜ* G) : Prop :=
  ∃ H : unitInterval → G ≃ₜ* G,
    Continuous (fun p : unitInterval × G => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × G => (H p.1).symm p.2) ∧
    H 0 = φ ∧ H 1 = ψ

/-- The inner automorphism `x ↦ g * x * g⁻¹` of a topological group `G`. -/
noncomputable def innerAut {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (g : G) : G ≃ₜ* G where
  toFun x := g * x * g⁻¹
  invFun x := g⁻¹ * x * g
  left_inv x := by
    simp [mul_assoc]
  right_inv x := by
    simp [mul_assoc]
  map_mul' x y := by
    simp [mul_assoc]
  continuous_toFun := ((continuous_const.mul continuous_id).mul continuous_const)
  continuous_invFun := ((continuous_const.mul continuous_id).mul continuous_const)

/-- Path homotopy relative to endpoints `{0, 1}` between two paths `γ₁, γ₂ : Path x y`. -/
def PathHomotopic {X : Type*} [TopologicalSpace X] {x y : X} (γ₁ γ₂ : Path x y) : Prop :=
  ∃ H : unitInterval × unitInterval → X,
    Continuous H ∧
    (∀ s : unitInterval, H (0, s) = γ₁ s) ∧
    (∀ s : unitInterval, H (1, s) = γ₂ s) ∧
    (∀ t : unitInterval, H (t, 0) = x) ∧
    (∀ t : unitInterval, H (t, 1) = y)

/-- Pointwise multiplication of two loops based at `1` in a topological group `G`. -/
def loopMul {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (α β : Path (1 : G) 1) : Path (1 : G) 1 where
  toFun t := α t * β t
  continuous_toFun := α.continuous.mul β.continuous
  source' := by simp
  target' := by simp

/-- Pushforward of a loop based at `1` along a topological group automorphism `φ : G ≃ₜ* G`. -/
def mapLoop {G : Type*} [TopologicalSpace G] [Group G] (φ : G ≃ₜ* G) (α : Path (1 : G) 1) :
    Path (1 : G) 1 where
  toFun t := φ (α t)
  continuous_toFun := φ.continuous.comp α.continuous
  source' := by simp
  target' := by simp

/-- Scalar dilation `x ↦ fun i => c * x i` as a topological additive group automorphism of `ℝⁿ`. -/
noncomputable def scaleAddAut (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) where
  toFun x i := c * x i
  invFun x i := c⁻¹ * x i
  left_inv x := by
    funext i
    simp [← mul_assoc, inv_mul_cancel₀ hc]
  right_inv x := by
    funext i
    simp [← mul_assoc, mul_inv_cancel₀ hc]
  map_add' x y := by
    funext i
    exact mul_add c (x i) (y i)
  continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)

/-- Scalar dilation `x ↦ c * x` as a topological additive group automorphism of `ℝ`. -/
noncomputable def scaleRealAut (c : ℝ) (hc : c ≠ 0) : ℝ ≃ₜ+ ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by simp [← mul_assoc, inv_mul_cancel₀ hc]
  right_inv x := by simp [← mul_assoc, mul_inv_cancel₀ hc]
  map_add' x y := mul_add c x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem main :
    -- Part 1: Isotopy is an equivalence relation and group congruence on `Homeo(X)`,
    -- and `toHomeomorph : Aut(G) → Homeo(G)` is an injective homomorphism inducing `Aut(G) → Mod(G)`.
    ((∀ (X : Type) [TopologicalSpace X] (f g h : X ≃ₜ X),
        Isotopic f f ∧
        (Isotopic f g → Isotopic g f) ∧
        (Isotopic f g → Isotopic g h → Isotopic f h) ∧
        (Isotopic f g → Isotopic f.symm g.symm) ∧
        (Isotopic f g ↔ Isotopic (Homeomorph.refl X) (f.symm.trans g))) ∧
     (∀ (X : Type) [TopologicalSpace X] (f₁ f₂ g₁ g₂ : X ≃ₜ X),
        Isotopic f₁ f₂ → Isotopic g₁ g₂ → Isotopic (f₁.trans g₁) (f₂.trans g₂)) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (φ ψ : G ≃ₜ* G),
        (φ.toHomeomorph = ψ.toHomeomorph → φ = ψ) ∧
        (Isotopic φ.toHomeomorph ψ.toHomeomorph ↔
          Isotopic (Homeomorph.refl G) (φ.symm.trans ψ).toHomeomorph))) ∧
    -- Part 2: Semidirect decomposition `Homeo(G) ≅ G ⋊ Homeo_*(G)`, basepoint-fixing isotopy
    -- equivalence (for arbitrary topological groups `G`), and `Mod_*(G) ≅ Mod(G)` when path-connected.
    ((∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (f : G ≃ₜ G),
        ∃! g : G, ∃ h : G ≃ₜ G, h 1 = 1 ∧ f = h.trans (Homeomorph.mulLeft g)) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (f g : G ≃ₜ G),
        f 1 = 1 → g 1 = 1 → (Isotopic f g ↔ IsotopicRelOne f g)) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
        (g : G) (f : G ≃ₜ G),
        Isotopic (Homeomorph.refl G) (Homeomorph.mulLeft g) ∧
        ∃ h : G ≃ₜ G, h 1 = 1 ∧ Isotopic f h)) ∧
    -- Part 3: Universal sufficient criterion `Inn(G₀) ≤ Aut₀(G) ≤ ker(Aut(G) → Mod(G))`.
    ((∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (φ ψ : G ≃ₜ* G),
        AutIsotopic φ ψ → IsotopicRelOne φ.toHomeomorph ψ.toHomeomorph) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] (g : G) (φ : G ≃ₜ* G),
        Nonempty (Path (1 : G) g) →
        AutIsotopic (ContinuousMulEquiv.refl G) (innerAut g) ∧
        Isotopic φ.toHomeomorph (φ.trans (innerAut g)).toHomeomorph) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]
        (g : G),
        Isotopic (Homeomorph.refl G) (innerAut g).toHomeomorph)) ∧
    -- Part 4: Universal `π₁`-obstruction & Eckmann–Hilton abelianness of `π₁(G, 1)`.
    ((∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        (α β : Path (1 : G) 1),
        PathHomotopic (loopMul α β) (α.trans β) ∧
        PathHomotopic (α.trans β) (β.trans α)) ∧
     (∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        (φ ψ : G ≃ₜ* G) (α : Path (1 : G) 1),
        Isotopic φ.toHomeomorph ψ.toHomeomorph →
        PathHomotopic (mapLoop φ α) (mapLoop ψ α))) ∧
    -- Part 5: Sharpness on arbitrary-dimension `ℝⁿ` (`n ≥ 1`) and exact classification on `ℝ`.
    ((∀ (n : ℕ), 1 ≤ n → ∀ (c : ℝ) (hc : 0 < c), c ≠ 1 →
        scaleAddAut n c (ne_of_gt hc) ≠ ContinuousAddEquiv.refl (Fin n → ℝ) ∧
        Isotopic (Homeomorph.refl (Fin n → ℝ)) (scaleAddAut n c (ne_of_gt hc)).toHomeomorph) ∧
     (∀ (c : ℝ) (hc : c ≠ 0),
        Isotopic (Homeomorph.refl ℝ) (scaleRealAut c hc).toHomeomorph ↔ 0 < c)) := by
  sorry

end OMA.S_mo_159867
