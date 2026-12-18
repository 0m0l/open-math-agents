import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Homotopy.Contractible

namespace OMA.S_mo_247557

/-- A continuous right action of a topological group `G` on `P` together with a continuous
`G`-invariant projection `p : P → B` is a locally trivial principal `G`-bundle if every point of
`B` admits an open neighborhood `U` and a `G`-equivariant homeomorphism `p ⁻¹' U ≃ₜ U × G` over
`U`. -/
def IsPrincipalBundle {P B G : Type} [TopologicalSpace P] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] (act : P → G → P) (p : P → B) : Prop :=
  Continuous (fun x : P × G => act x.1 x.2) ∧
  (∀ x, act x 1 = x) ∧
  (∀ x g₁ g₂, act (act x g₁) g₂ = act x (g₁ * g₂)) ∧
  Continuous p ∧
  (∀ x g, p (act x g) = p x) ∧
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ φ : {x : P // p x ∈ U} ≃ₜ {y : B // y ∈ U} × G,
      (∀ x, (φ x).1.1 = p x.1) ∧
      (∀ (x : {x : P // p x ∈ U}) (g : G) (hx : p (act x.1 g) ∈ U),
        φ ⟨act x.1 g, hx⟩ = ((φ x).1, (φ x).2 * g))

/-- A continuous map `p : E → B` is a locally trivial fiber bundle with fiber `F` if every point
of `B` admits an open neighborhood `U` and a homeomorphism `p ⁻¹' U ≃ₜ U × F` over `U`. -/
def IsFiberBundle {E B F : Type} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] (p : E → B) : Prop :=
  Continuous p ∧
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ φ : {x : E // p x ∈ U} ≃ₜ {y : B // y ∈ U} × F,
      ∀ x, (φ x).1.1 = p x.1

/-- The orbit equivalence relation of a subgroup `H ≤ G` acting on `EG` by restriction of a
principal `G`-bundle action. -/
def subOrbitSetoid {EG BG G : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [Group G] [TopologicalSpace G] {actG : EG → G → EG} {pG : EG → BG}
    (hPG : IsPrincipalBundle actG pG) (H : Subgroup G) : Setoid EG where
  r e₁ e₂ := ∃ h : H, actG e₁ (h : G) = e₂
  iseqv :=
    { refl := fun e => ⟨1, hPG.2.1 e⟩
      symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by
        rw [← hh, hPG.2.2.1, Subgroup.coe_inv, mul_inv_cancel, hPG.2.1]⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₁ * h₂, by
        rw [← hh₂, ← hh₁, hPG.2.2.1, Subgroup.coe_mul]⟩ }

/-- The diagonal right action of `G` on `EG × EQ`, acting on `EQ` via the quotient homomorphism
`G → G ⧸ H`. -/
def diagAct {EG EQ G : Type} [Group G] {H : Subgroup G} [H.Normal]
    (actG : EG → G → EG) (actQ : EQ → (G ⧸ H) → EQ) :
    (EG × EQ) → G → (EG × EQ) :=
  fun x g => (actG x.1 g, actQ x.2 (QuotientGroup.mk g))

/-- The orbit equivalence relation of the diagonal `G`-action on `EG × EQ`. -/
def diagOrbitSetoid {EG BG EQ BQ G : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [TopologicalSpace EQ] [TopologicalSpace BQ] [Group G] [TopologicalSpace G]
    {H : Subgroup G} [H.Normal] {actG : EG → G → EG} {pG : EG → BG}
    {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    Setoid (EG × EQ) where
  r x y := ∃ g : G, diagAct actG actQ x g = y
  iseqv :=
    { refl := fun x => ⟨1, Prod.ext (hPG.2.1 x.1) (by
        change actQ x.2 (QuotientGroup.mk (1 : G)) = x.2
        rw [QuotientGroup.mk_one, hPQ.2.1])⟩
      symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, Prod.ext
        (by
          have h1 : actG x.1 g = y.1 := congrArg Prod.fst hg
          change actG y.1 g⁻¹ = x.1
          rw [← h1, hPG.2.2.1, mul_inv_cancel, hPG.2.1])
        (by
          have h2 : actQ x.2 (QuotientGroup.mk g) = y.2 := congrArg Prod.snd hg
          change actQ y.2 (QuotientGroup.mk g⁻¹) = x.2
          rw [← h2, hPQ.2.2.1, ← QuotientGroup.mk_mul, mul_inv_cancel,
            QuotientGroup.mk_one, hPQ.2.1])⟩
      trans := fun {x y z} ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₁ * g₂, Prod.ext
        (by
          have h1 : actG x.1 g₁ = y.1 := congrArg Prod.fst hg₁
          have h2 : actG y.1 g₂ = z.1 := congrArg Prod.fst hg₂
          change actG x.1 (g₁ * g₂) = z.1
          rw [← h2, ← h1, hPG.2.2.1])
        (by
          have h1 : actQ x.2 (QuotientGroup.mk g₁) = y.2 := congrArg Prod.snd hg₁
          have h2 : actQ y.2 (QuotientGroup.mk g₂) = z.2 := congrArg Prod.snd hg₂
          change actQ x.2 (QuotientGroup.mk (g₁ * g₂)) = z.2
          rw [QuotientGroup.mk_mul, ← hPQ.2.2.1, h1, h2])⟩ }

/-- The canonical projection `(EG × EQ) / G → BG` sending `[(e, x)]` to `pG e`. -/
def projToBG {EG BG EQ BQ G : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [TopologicalSpace EQ] [TopologicalSpace BQ] [Group G] [TopologicalSpace G]
    {H : Subgroup G} [H.Normal] {actG : EG → G → EG} {pG : EG → BG}
    {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    Quotient (diagOrbitSetoid hPG hPQ) → BG :=
  Quotient.lift (fun x => pG x.1) (fun x y ⟨g, hg⟩ => by
    have h1 : actG x.1 g = y.1 := congrArg Prod.fst hg
    rw [← h1, hPG.2.2.2.2.1])

/-- The canonical map `Bρ : (EG × EQ) / G → B(G ⧸ H)` sending `[(e, x)]` to `pQ x`. -/
def mapBProj {EG BG EQ BQ G : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [TopologicalSpace EQ] [TopologicalSpace BQ] [Group G] [TopologicalSpace G]
    {H : Subgroup G} [H.Normal] {actG : EG → G → EG} {pG : EG → BG}
    {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) :
    Quotient (diagOrbitSetoid hPG hPQ) → BQ :=
  Quotient.lift (fun x => pQ x.2) (fun x y ⟨g, hg⟩ => by
    have h2 : actQ x.2 (QuotientGroup.mk g) = y.2 := congrArg Prod.snd hg
    rw [← h2, hPQ.2.2.2.2.1])

/-- The canonical map `Bi : EG / H → (EG × EQ) / G` induced by `i : H ↪ G` at a basepoint
`x₀ ∈ EQ`, sending `[e]_H` to `[(e, x₀)]_G`. -/
def mapBIncl {EG BG EQ BQ G : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [TopologicalSpace EQ] [TopologicalSpace BQ] [Group G] [TopologicalSpace G]
    {H : Subgroup G} [H.Normal] {actG : EG → G → EG} {pG : EG → BG}
    {actQ : EQ → (G ⧸ H) → EQ} {pQ : EQ → BQ}
    (hPG : IsPrincipalBundle actG pG) (hPQ : IsPrincipalBundle actQ pQ) (x₀ : EQ) :
    Quotient (subOrbitSetoid hPG H) → Quotient (diagOrbitSetoid hPG hPQ) :=
  Quotient.lift (fun e => Quotient.mk (diagOrbitSetoid hPG hPQ) (e, x₀)) (fun e₁ e₂ ⟨h, hh⟩ =>
    Quotient.sound ⟨(h : G), Prod.ext hh (by
      change actQ x₀ (QuotientGroup.mk (h : G)) = x₀
      rw [(QuotientGroup.eq_one_iff (h : G)).mpr h.2, hPQ.2.1])⟩)

/-- **Fibre sequence of classifying spaces for an admissible normal subgroup (Mitchell, Theorem 11.4)**:
Let `G` be any topological group and `H ◁ G` an admissible normal subgroup (meaning the quotient
map `ρ : G → G ⧸ H` is a locally trivial principal `H`-bundle). Given any universal principal
`G`-bundle `pG : EG → BG` and universal principal `(G ⧸ H)`-bundle `pQ : EQ → BQ` with a basepoint
`x₀ ∈ EQ`:
1. `EG → BH` (where `BH := EG / H`) is a universal principal `H`-bundle (`ContractibleSpace EG`
   and locally trivial principal `H`-bundle).
2. `EG × EQ → B'G` (where `B'G := (EG × EQ) / G`) is a universal principal `G`-bundle, and the
   canonical projection `B'G → BG` is a locally trivial fiber bundle with contractible fiber `EQ`.
3. The induced map `Bρ : B'G → BQ` is a locally trivial fiber bundle with fiber `BH`.
4. The induced map `Bi : BH → B'G` is continuous, satisfies `Bρ ∘ Bi = const (pQ x₀)`, commutes
   with the canonical map `EG / H → BG` over `BG`, and maps `BH` homeomorphically onto the fiber
   `Bρ⁻¹(pQ x₀)`. -/
theorem main :
    ∀ {G EG BG EQ BQ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H : Subgroup G) [H.Normal]
      [TopologicalSpace EG] [TopologicalSpace BG] [TopologicalSpace EQ] [TopologicalSpace BQ]
      (actG : EG → G → EG) (pG : EG → BG)
      (actQ : EQ → (G ⧸ H) → EQ) (pQ : EQ → BQ) (x₀ : EQ),
      IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G)) (QuotientGroup.mk : G → G ⧸ H) →
      ContractibleSpace EG →
      (hPG : IsPrincipalBundle actG pG) →
      ContractibleSpace EQ →
      (hPQ : IsPrincipalBundle actQ pQ) →
      (ContractibleSpace EG ∧
        IsPrincipalBundle (fun (e : EG) (h : H) => actG e (h : G))
          (Quotient.mk (subOrbitSetoid hPG H))) ∧
      (ContractibleSpace (EG × EQ) ∧
        IsPrincipalBundle (diagAct actG actQ) (Quotient.mk (diagOrbitSetoid hPG hPQ)) ∧
        IsFiberBundle (F := EQ) (projToBG hPG hPQ)) ∧
      IsFiberBundle (F := Quotient (subOrbitSetoid hPG H)) (mapBProj hPG hPQ) ∧
      (Continuous (mapBIncl hPG hPQ x₀) ∧
        (∀ y, mapBProj hPG hPQ (mapBIncl hPG hPQ x₀ y) = pQ x₀) ∧
        (∀ e, projToBG hPG hPQ (mapBIncl hPG hPQ x₀ (Quotient.mk (subOrbitSetoid hPG H) e)) = pG e) ∧
        ∃ φ : Quotient (subOrbitSetoid hPG H) ≃ₜ
            {z : Quotient (diagOrbitSetoid hPG hPQ) // mapBProj hPG hPQ z = pQ x₀},
          ∀ y, (φ y).1 = mapBIncl hPG hPQ x₀ y) := by
  sorry

end OMA.S_mo_247557
