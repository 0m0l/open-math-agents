import Mathlib

noncomputable section
open scoped ENNReal
open Filter
namespace OMA.S_mo_437505

/-- A compact Hausdorff group is pro-p iff its finite continuous p-group
quotients separate points (equivalently it embeds in a product of finite p-groups). -/
def HasP (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :=
  ∀ g : G, g ≠ 1 → ∃ (D : Type) (_ : Group D) (_ : Finite D) (_ : IsPGroup p D)
    (f : G →* D), IsOpen (f.ker : Set G) ∧ f g ≠ 1

structure QIndex (G : Type) [Group G] [TopologicalSpace G] where
  N : Subgroup G
  normal : N.Normal
  op : IsOpen (N : Set G)
  fin : N.FiniteIndex

instance {G : Type} [Group G] [TopologicalSpace G] (i : QIndex G) : i.N.Normal := i.normal
instance {G : Type} [Group G] [TopologicalSpace G] (i : QIndex G) : i.N.FiniteIndex := i.fin

instance maTop (R D : Type) [Semiring R] : TopologicalSpace (MonoidAlgebra R D) := ⊥
instance maDisc (R D : Type) [Semiring R] : DiscreteTopology (MonoidAlgebra R D) := ⟨rfl⟩

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]

abbrev BoxAlg := ZMod p × ((i : QIndex G) → MonoidAlgebra (ZMod p) (G ⧸ i.N))

def diagG : G →* BoxAlg p G where
  toFun g := (1, fun i => MonoidAlgebra.of (ZMod p) (G ⧸ i.N) (QuotientGroup.mk' i.N g))
  map_one' := rfl
  map_mul' x y := by apply Prod.ext <;> simp [funext_iff]

/-- Inverse limit model via closure of the diagonal group algebra.
Every finite family of quotients has a common refinement by intersection,
and the ordinary group algebra surjects onto its group algebra.
The extra scalar coordinate is the trivial quotient. -/
def completed := (Algebra.adjoin (ZMod p) (Set.range (diagG p G))).topologicalClosure
abbrev Ω := ↥(completed p G)

variable {G}
def delta : G →* Ω p G :=
  (diagG p G).codRestrict (completed p G).toSubmonoid fun g =>
    Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (Set.mem_range_self g))

variable {p}
def aug : Ω p G →ₐ[ZMod p] ZMod p :=
  (AlgHom.fst _ _ _).comp (completed p G).val

variable (p G)
abbrev I : Ideal (Ω p G) := RingHom.ker (aug (p := p) (G := G))
abbrev QQ (n : ℕ) := Ω p G ⧸ ((I p G ^ n).restrictScalars (ZMod p))

/-- Infinite dimensions count as infinity, so no finite generation is presumed. -/
def cDim (n : ℕ) : ℝ≥0∞ :=
  (Cardinal.toENat (Module.rank (ZMod p) (QQ p G n)) : ℝ≥0∞)
def growth : ℝ≥0∞ :=
  limsup (fun n : ℕ => cDim p G n ^ ((n : ℝ)⁻¹)) atTop

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G], HasP p G →
    ∀ (H : Subgroup G) [H.Normal],
      (H.FiniteIndex → growth p H = growth p G) ∧
      (IsClosed (H : Set G) → growth p H ≤ growth p G ∧
        growth p H * growth p (G ⧸ H) = growth p G) := by sorry

end OMA.S_mo_437505
