import OMAStatements.S_mo_336977

-- Credit: @bigdegenenergy

namespace OMA.R_mo_336977_R1

open OMA.S_mo_336977 (RepFinite IsIndecomposable)

/-- Bounded-dimensional case, without representation-finiteness or indecomposability. -/
def H1 : Prop :=
  ∀ (d : ℕ) (K A M : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [FiniteDimensional K M], Module.finrank K M ≤ d →
      ∃ x : Fin (d ^ 2) → Module.End A M,
        Submodule.span (Module.End A M) (Set.range x) = Ring.jacobson (Module.End A M)

/-- The remaining uniformity question above a fixed dimension threshold. -/
def H2 : Prop :=
  ∃ d N : ℕ, 2 ≤ d ∧
    ∀ (K A : Type) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
      [FiniteDimensional K A], RepFinite A →
      ∀ M : ModuleCat.{0} A, Module.Finite A M → IsIndecomposable A M →
        letI : Module K M := Module.restrictScalars K A M
        d < Module.finrank K M →
          ∃ x : Fin N → Module.End A M,
            Submodule.span (Module.End A M) (Set.range x) = Ring.jacobson (Module.End A M)

theorem pad_generators {B : Type*} [Ring B] (J : Ideal B) {m n : ℕ}
    (hmn : m ≤ n) (x : Fin m → B) (hx : Submodule.span B (Set.range x) = J) :
    ∃ y : Fin n → B, Submodule.span B (Set.range y) = J := by
  let y : Fin n → B := fun i => if h : i.val < m then x ⟨i.val, h⟩ else 0
  refine ⟨y, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [y]
    split
    · rw [← hx]
      exact Submodule.subset_span (Set.mem_range_self _)
    · exact J.zero_mem
  · rw [← hx]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, i.isLt.trans_le hmn⟩, dif_pos i.isLt⟩

/-- Restriction of scalars embeds the radical into a space of dimension `(dim M)^2`. -/
theorem bounded_dimension : H1 := by
  intro d K A M _ _ _ _ _ _ _ _ hd
  classical
  let B := Module.End A M
  let J : Ideal B := Ring.jacobson B
  let V : Submodule K B := J.restrictScalars K
  let f : B →ₗ[K] Module.End K M := LinearMap.restrictScalarsₗ K A M M K
  have hf : Function.Injective f := by
    intro g h hgh
    exact (LinearMap.restrictScalars_inj K g h).mp hgh
  let g : V →ₗ[K] Module.End K M := f.comp V.subtype
  have hg : Function.Injective g := hf.comp Subtype.val_injective
  letI : FiniteDimensional K V := FiniteDimensional.of_injective g hg
  have hV : Module.finrank K V ≤ d ^ 2 := by
    calc
      Module.finrank K V ≤ Module.finrank K (Module.End K M) := g.finrank_le_finrank_of_injective hg
      _ = Module.finrank K M * Module.finrank K M := Module.finrank_linearMap K K M M
      _ ≤ d ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hd hd
  let b := Module.finBasis K V
  let x : Fin (Module.finrank K V) → B := fun i => (b i : B)
  have hspan : Submodule.span K (Set.range x) = V := by
    change Submodule.span K (Set.range (V.subtype ∘ ⇑b)) = V
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hx : Submodule.span B (Set.range x) = J := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).property)
    · intro v hv
      have hv' : v ∈ Submodule.span K (Set.range x) := hspan.symm ▸ hv
      exact Submodule.span_le_restrictScalars K B _ hv'
  exact pad_generators J hV x hx

/-- Combine the small and large dimensions and pad to the maximum bound. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_336977.main := by
  intro hsmall hlarge
  obtain ⟨d, n, _, ht⟩ := hlarge
  refine ⟨max (d ^ 2) n, ?_⟩
  intro K A _ _ _ _ _ hA M hM hI
  letI : Module K M := Module.restrictScalars K A M
  letI : IsScalarTower K A M := IsScalarTower.restrictScalars K A M
  letI : Module.Finite A M := hM
  letI : FiniteDimensional K M := Module.Finite.trans A M
  by_cases hd : Module.finrank K M ≤ d
  · obtain ⟨x, hx⟩ := hsmall d K A M hd
    exact pad_generators _ (le_max_left _ _) x hx
  · obtain ⟨x, hx⟩ := ht K A hA M hM hI (Nat.lt_of_not_ge hd)
    exact pad_generators _ (le_max_right _ _) x hx

end OMA.R_mo_336977_R1
