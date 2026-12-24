import Mathlib

/-!
# MathOverflow 447365: Admissible representations of an ℓ-group are a (neutral) Tannakian category?

Source: https://mathoverflow.net/questions/447365
Credit: @YevhenDiachenko0

For an ℓ-group `G` (Hausdorff, locally compact, totally disconnected topological group) and smooth
complex representations `V`, `W`, the asker expects (question 1) that
`Hom(W ⊗ V, 1) ≇ Hom(W, V̂)`, where `V̂` is the contragredient (smooth linear forms) and `1` is the
trivial representation on `ℂ`. We state this expectation literally: there exist such `G`, `V`, `W`
for which the two spaces of `G`-homomorphisms are not isomorphic as complex vector spaces.
Conventions: a vector is smooth if it is fixed by some open subgroup; `G` acts diagonally on
`W ⊗ V` (`Representation.tprod`) and on the dual by `g • f = f ∘ ρ(g⁻¹)` (`Representation.dual`);
`V̂` is the subrepresentation of the dual consisting of smooth linear forms; `Hom` means
`G`-equivariant linear maps (`Representation.IntertwiningMap`).
-/

namespace OMA.S_mo_447365

open scoped TensorProduct

/-- A vector `v` is smooth for `ρ` if it is fixed by some open subgroup of `G`. -/
def IsSmoothVector {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v : V) : Prop :=
  ∃ H : OpenSubgroup G, ∀ h ∈ H, ρ h v = v

/-- A representation is smooth if every vector is smooth. -/
def IsSmooth {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v, IsSmoothVector ρ v

/-- The contragredient `V̂`: the smooth linear forms, a subrepresentation of the dual
representation. -/
def contragredient {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Subrepresentation ρ.dual where
  toSubmodule :=
    { carrier := {f | IsSmoothVector ρ.dual f}
      zero_mem' := ⟨⊤, fun h _ => map_zero (ρ.dual h)⟩
      add_mem' := by
        rintro a b ⟨H₁, h₁⟩ ⟨H₂, h₂⟩
        exact ⟨H₁ ⊓ H₂, fun h hh => by
          rw [map_add, h₁ h (OpenSubgroup.mem_inf.mp hh).1, h₂ h (OpenSubgroup.mem_inf.mp hh).2]⟩
      smul_mem' := by
        rintro c a ⟨H, hH⟩
        exact ⟨H, fun h hh => by rw [map_smul, hH h hh]⟩ }
  apply_mem_toSubmodule g := by
    rintro f ⟨H, hH⟩
    refine ⟨OpenSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom ?_ H, fun h hh => ?_⟩
    · change Continuous fun x => g⁻¹ * x * g⁻¹⁻¹
      fun_prop
    · have hh' : g⁻¹ * h * g ∈ H := by simpa using hh
      have key : ρ.dual h (ρ.dual g f) = ρ.dual g (ρ.dual (g⁻¹ * h * g) f) := by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 2
        group
      rw [key, hH _ hh']

theorem main : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : T2Space G) (_ : LocallyCompactSpace G) (_ : TotallyDisconnectedSpace G)
    (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (ρV : Representation ℂ G V) (ρW : Representation ℂ G W),
    IsSmooth ρV ∧ IsSmooth ρW ∧
    IsEmpty (Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) ≃ₗ[ℂ]
      Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation) := by
  sorry

end OMA.S_mo_447365
