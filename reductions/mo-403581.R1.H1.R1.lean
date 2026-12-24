import OMAReductions.R_mo_403581_R1

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_403581_R1_H1_R1

open OMA.S_mo_403581 Topology Set

/-- A closed four-manifold whose twice-stabilized tangent microbundle has no
    vector-bundle reduction. The second factor of the stabilization is written
    using the germ of the torus at `(1, 1)`. -/
def H1 : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin 4 → ℝ) N),
    T2Space N ∧ SecondCountableTopology N ∧ CompactSpace N ∧
    ¬ ∃ (k : ℕ) (P : N → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
      Continuous P ∧ (∀ x v, P x (P x v) = P x v) ∧
      ∃ (U : Set (N × (N × (Circle × Circle)))) (hU : IsOpen U)
        (f : U → {p : N × (Fin k → ℝ) // P p.1 p.2 = p.2}),
        (∀ x, (x, (x, (1, 1))) ∈ U) ∧ IsOpenEmbedding f ∧
        (∀ z, (f z).val.1 = z.val.1) ∧
        ∀ (x : N) (hx : (x, (x, (1, 1))) ∈ U), (f ⟨_, hx⟩).val.2 = 0

/-- The smooth tangent bundle linearizes the germ of the diagonal. We express
    its total space as the image of a continuous field of projections on a
    finite-dimensional trivial bundle. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X], Smoothable X →
    ∃ (k : ℕ) (P : X → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
      Continuous P ∧ (∀ x v, P x (P x v) = P x v) ∧
      ∃ (U : Set (X × X)) (hU : IsOpen U)
        (f : U → {p : X × (Fin k → ℝ) // P p.1 p.2 = p.2}),
        (∀ x, (x, x) ∈ U) ∧ IsOpenEmbedding f ∧
        (∀ z, (f z).val.1 = z.val.1) ∧
        ∀ (x : X) (hx : (x, x) ∈ U), (f ⟨_, hx⟩).val.2 = 0

section

private theorem pullback_germ {A X E : Type} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace E] {Q : X → E → Prop}
    {U : Set (X × X)} (hU : IsOpen U)
    (f : U → {p : X × E // Q p.1 p.2}) (hf : IsOpenEmbedding f)
    (hbase : ∀ z, (f z).val.1 = z.val.1)
    (i : A → X) (hi : Continuous i) :
    ∃ (g : ((Prod.map i id) ⁻¹' U : Set (A × X)) →
        {p : A × E // Q (i p.1) p.2}),
      IsOpenEmbedding g ∧ ∀ z, (g z).val =
        (z.val.1, (f ⟨(i z.val.1, z.val.2), z.property⟩).val.2) := by
  let D : Set (A × X) := (Prod.map i id) ⁻¹' U
  let V := {p : X × E // Q p.1 p.2}
  let W := {p : A × E // Q (i p.1) p.2}
  let j : D → U := fun z => ⟨(i z.val.1, z.val.2), z.property⟩
  let a : D → A × U := fun z => (z.val.1, j z)
  let b : W → V := fun w => ⟨(i w.val.1, w.val.2), w.property⟩
  let g : D → W := fun z => ⟨(z.val.1, (f (j z)).val.2), by
    have h := (f (j z)).property
    rwa [hbase (j z)] at h⟩
  have hj : Continuous j := ((hi.comp continuous_fst).prodMk continuous_snd |>.comp
    continuous_subtype_val).subtype_mk _
  have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk hj
  have hb : Continuous b := ((hi.comp continuous_fst).prodMk continuous_snd |>.comp
    continuous_subtype_val).subtype_mk _
  have hg : Continuous g := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp (hf.continuous.comp hj)))).subtype_mk _
  have ha' : IsEmbedding a :=
    IsEmbedding.of_comp ha
      (continuous_fst.prodMk (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd)))
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : D → A × X))
  let b' : W → A × V := fun w => (w.val.1, b w)
  have hb' : Continuous b' := (continuous_fst.comp continuous_subtype_val).prodMk hb
  have hcomm : b' ∘ g = (Prod.map id f) ∘ a := by
    funext z
    refine Prod.ext (by rfl) (Subtype.ext ?_)
    exact Prod.ext (hbase (j z)).symm rfl
  have he : IsEmbedding g := by
    apply IsEmbedding.of_comp hg hb'
    rw [hcomm]
    exact ((IsOpenEmbedding.id.prodMap hf).isEmbedding).comp ha'
  refine ⟨g, ⟨he, ?_⟩, fun _ => rfl⟩
  have hr : range g = b ⁻¹' range f := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨j z, (congrArg Prod.snd (congrFun hcomm z)).symm⟩
    · rintro ⟨z, hz⟩
      have h₁ : z.val.1 = i w.val.1 :=
        (hbase z).symm.trans (congrArg (fun v : V => v.val.1) hz)
      have h₂ : (f z).val.2 = w.val.2 := congrArg (fun v : V => v.val.2) hz
      have hmem : (i w.val.1, z.val.2) ∈ U := by
        rw [← h₁]
        exact z.property
      let z' : D := ⟨(w.val.1, z.val.2), hmem⟩
      have hjz : j z' = z := Subtype.ext (Prod.ext h₁.symm rfl)
      refine ⟨z', Subtype.ext (Prod.ext rfl ?_)⟩
      change (f (j z')).val.2 = w.val.2
      rwa [hjz]
  rw [hr]
  exact hf.isOpen_range.preimage hb

theorem main : H1 → H2 → OMA.R_mo_403581_R1.H1 := by
  rintro ⟨N, top, charts, haus, second, compact, hn⟩ hlin
  letI : TopologicalSpace N := top
  letI : T2Space N := haus
  letI : CompactSpace N := compact
  refine ⟨N, top, charts, haus, second, compact, ?_⟩
  intro hs
  let X := N × (Circle × Circle)
  let i : N → X := fun x => (x, (1, 1))
  have hi : Continuous i := continuous_id.prodMk continuous_const
  obtain ⟨k, P, hP, hPP, U, hU, f, hdiag, hf, hb, hz⟩ := hlin X hs
  obtain ⟨g, hg, hgf⟩ := pullback_germ (Q := fun x v => P x v = v) hU f hf hb i hi
  apply hn
  refine ⟨k, P ∘ i, hP.comp hi, fun x => hPP (i x), (Prod.map i id) ⁻¹' U,
    hU.preimage ((hi.comp continuous_fst).prodMk continuous_snd), g,
    fun x => hdiag (i x), hg, ?_, ?_⟩
  · intro z
    exact congrArg Prod.fst (hgf z)
  · intro x hx
    exact (congrArg Prod.snd (hgf ⟨_, hx⟩)).trans (hz (i x) hx)

end

end OMA.R_mo_403581_R1_H1_R1
