import OMAStatements.S_opg_linear_hypergraphs_with_dimension_3

-- Reduction opg-linear-hypergraphs-with-dimension-3.R2
-- Credit: @TheBeems
/-!
The local tests permit coincident shapes. Finite planar Helly supplies the
large-edge points. Linearity makes the witnesses exact, and only vertices
with a unique incident edge can still have equal shapes. It suffices to
separate those vertices by shrinking about a single mark.
-/

namespace OMA.R_opg_linear_hypergraphs_with_dimension_3_R2

open OMA.S_opg_linear_hypergraphs_with_dimension_3

-- Reuse the finite transfer from @dynamicwebpaige, R1 (#225691), unchanged.
private lemma transfer_equiv_fin {V : Type*} (H : Hypergraph V) (hfin : H.vertexSet.Finite)
    (hne : ∀ e ∈ H.edgeSet, e.Nonempty)
    (hcov : ⋃₀ H.edgeSet = H.vertexSet)
    (hlin : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (hdim : dimensionAtMostThree H) :
    ∃ (m : ℕ) (H' : Hypergraph (Fin m)),
      H'.vertexSet.Finite ∧
      (∀ e ∈ H'.edgeSet, e.Nonempty) ∧
      ⋃₀ H'.edgeSet = H'.vertexSet ∧
      (∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
      dimensionAtMostThree H' ∧
      (hasIntersectionRepresentation H' → hasIntersectionRepresentation H) := by
  have : Finite H.vertexSet := hfin.to_subtype
  obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin H.vertexSet
  let toE : Set V → Set (Fin m) := fun e => {i : Fin m | (φ.symm i).1 ∈ e}
  let H' : Hypergraph (Fin m) :=
    { vertexSet := Set.univ
      edgeSet := toE '' H.edgeSet
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  have htoE_inj : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, toE e = toE f → e = f := by
    intro e he f hf hef
    ext x
    constructor
    · intro hx
      have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet he hx
      have hi : φ ⟨x, hxv⟩ ∈ toE e := by simp [toE, hx]
      rw [hef] at hi
      simpa [toE] using hi
    · intro hx
      have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet hf hx
      have hi : φ ⟨x, hxv⟩ ∈ toE f := by simp [toE, hx]
      rw [← hef] at hi
      simpa [toE] using hi
  let vEquiv : H.vertexSet ≃ H'.vertexSet :=
    φ.trans (Equiv.Set.univ (Fin m)).symm
  let eEquiv : H.edgeSet ≃ H'.edgeSet :=
    Equiv.ofBijective
      (fun e => ⟨toE e.1, ⟨e.1, e.2, rfl⟩⟩)
      ⟨fun e₁ e₂ h => Subtype.ext (htoE_inj e₁.1 e₁.2 e₂.1 e₂.2 (congrArg Subtype.val h)),
       by
         rintro ⟨e', e, he, rfl⟩
         exact ⟨⟨e, he⟩, rfl⟩⟩
  have hinc : ∀ (v : H.vertexSet) (e : H.edgeSet),
      (vEquiv v).1 ∈ (eEquiv e).1 ↔ v.1 ∈ e.1 := by
    intro v e
    change φ v ∈ toE e.1 ↔ v.1 ∈ e.1
    simp [toE]
  refine ⟨m, H', Set.finite_univ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨x, hx⟩ := hne e he
    have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet he hx
    exact ⟨φ ⟨x, hxv⟩, by simp [toE, hx]⟩
  · ext i
    simp only [H', Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hv : (φ.symm i).1 ∈ ⋃₀ H.edgeSet := by
      rw [hcov]
      exact (φ.symm i).2
    obtain ⟨e, he, hmem⟩ := Set.mem_sUnion.mp hv
    exact ⟨toE e, ⟨e, he, rfl⟩, hmem⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne' i hi j hj
    have hef : e ≠ f := fun h => hne' (congrArg toE h)
    have hsub := hlin e he f hf hef
    have heq : (φ.symm i).1 = (φ.symm j).1 := hsub hi hj
    exact φ.symm.injective (Subtype.ext heq)
  · obtain ⟨rank, hrank⟩ := hdim
    let ψ : (H'.vertexSet ⊕ H'.edgeSet) ≃ (H.vertexSet ⊕ H.edgeSet) :=
      Equiv.sumCongr vEquiv.symm eEquiv.symm
    refine ⟨fun i => ψ.toEmbedding.trans (rank i), ?_⟩
    intro a b
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [← hrank (ψ a) (ψ b)]
    cases a with
    | inl v' =>
      cases b with
      | inl w' => simp [incidenceLT, ψ]
      | inr e' =>
        have h := hinc (vEquiv.symm v') (eEquiv.symm e')
        simpa [incidenceLT, ψ] using h
    | inr e' =>
      cases b with
      | inl w' => simp [incidenceLT, ψ]
      | inr f' => simp [incidenceLT, ψ]
  · rintro ⟨shape', htri', hedge', hcov'⟩
    refine ⟨vEquiv.toEmbedding.trans shape', ?_, ?_, ?_⟩
    · intro v
      exact htri' (vEquiv v)
    · intro e
      obtain ⟨z, hz⟩ := hedge' (eEquiv e)
      refine ⟨z, fun v => ?_⟩
      simpa [hinc v e] using hz (vEquiv v)
    · intro z ⟨v, hv⟩
      obtain ⟨e', he'⟩ := hcov' z ⟨vEquiv v, hv⟩
      refine ⟨eEquiv.symm e', fun w hw => ?_⟩
      have hw' : (vEquiv w).1 ∈ e'.1 := he' (vEquiv w) hw
      have h := hinc w (eEquiv.symm e')
      rw [eEquiv.apply_symm_apply] at h
      exact h.mp hw'

lemma collect_edge {V : Type} (H : Hypergraph V) (hfin : H.vertexSet.Finite)
    (S : H.vertexSet → Set Plane) (hs : ∀ v, isTriangleOrSegment (S v))
    (hloc : ∀ e : H.edgeSet, ∀ t : Finset H.vertexSet, t.card ≤ 3 →
      (∀ v ∈ t, v.val ∈ e.val) → (⋂ v ∈ t, S v).Nonempty) (e : H.edgeSet) :
    ∃ z : Plane, ∀ v : H.vertexSet, v.val ∈ e.val → z ∈ S v := by
  classical
  letI : Fintype H.vertexSet := hfin.fintype
  let E : Finset H.vertexSet := Finset.univ.filter (fun v => v.val ∈ e.val)
  have hE (v : H.vertexSet) : v ∈ E ↔ v.val ∈ e.val := by
    simp [E]
  have hdim : Module.finrank ℝ Plane + 1 = 3 := by
    change Module.finrank ℝ (ℝ × ℝ) + 1 = 3
    simp [Module.finrank_prod]
  have hconv (v : H.vertexSet) : Convex ℝ (S v) := by
    rcases hs v with ⟨a, b, _, hab⟩ | ⟨f, _, hf⟩
    · rw [hab]
      exact convex_segment (𝕜 := ℝ) a b
    · rw [hf]
      exact convex_convexHull ℝ (Set.range f)
  have hmeet : (⋂ v ∈ E, S v).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (F := S) (s := E)
    · exact fun v _ => hconv v
    · intro t ht hcard
      rw [hdim] at hcard
      exact hloc e t hcard (fun v hv => (hE v).mp (ht hv))
  obtain ⟨z, hz⟩ := hmeet
  exact ⟨z, fun v hv => Set.mem_iInter₂.mp hz v ((hE v).mpr hv)⟩

lemma account_point {V : Type} (H : Hypergraph V)
    (hu : ⋃₀ H.edgeSet = H.vertexSet)
    (hl : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (S : H.vertexSet → Set Plane)
    (htri : ∀ a b c : H.vertexSet, ∀ z : Plane,
      z ∈ S a → z ∈ S b → z ∈ S c →
      ∃ e : H.edgeSet, a.val ∈ e.val ∧ b.val ∈ e.val ∧ c.val ∈ e.val) :
    ∀ z : Plane, (∃ a, z ∈ S a) →
      ∃ e : H.edgeSet, ∀ a : H.vertexSet, z ∈ S a → a.val ∈ e.val := by
  rintro z ⟨a, ha⟩
  by_cases h : ∃ b : H.vertexSet, z ∈ S b ∧ a ≠ b
  · obtain ⟨b, hb, hab⟩ := h
    obtain ⟨e, hae, hbe, _⟩ := htri a b a z ha hb ha
    refine ⟨e, ?_⟩
    intro c hc
    obtain ⟨f, haf, hbf, hcf⟩ := htri a b c z ha hb hc
    by_cases hef : e.val = f.val
    · rw [hef]
      exact hcf
    · have hsub := hl e.val e.property f.val f.property hef
      have heq : a.val = b.val :=
        hsub (show a.val ∈ e.val ∩ f.val from ⟨hae, haf⟩)
          (show b.val ∈ e.val ∩ f.val from ⟨hbe, hbf⟩)
      exact (hab (Subtype.ext heq)).elim
  · have hv : a.val ∈ ⋃₀ H.edgeSet := by
      rw [hu]
      exact a.property
    obtain ⟨e, he, hae⟩ := Set.mem_sUnion.mp hv
    refine ⟨⟨e, he⟩, ?_⟩
    intro b hb
    have hab : a = b := by
      by_contra hne
      exact h ⟨b, hb, hne⟩
    subst b
    exact hae

lemma separate_shapes {V : Type} (H : Hypergraph V) (hfin : H.vertexSet.Finite)
    (hu : ⋃₀ H.edgeSet = H.vertexSet)
    (hl : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (S : H.vertexSet → Set Plane) (hs : ∀ v, isTriangleOrSegment (S v))
    (p : H.edgeSet → Plane)
    (hp : ∀ (e : H.edgeSet) (v : H.vertexSet), p e ∈ S v ↔ v.val ∈ e.val)
    (shrink : ∀ (I : Type) [Finite I] (A : I → Set Plane) (p : I → Plane),
    (∀ i, isTriangleOrSegment (A i)) →
    (∀ i, p i ∈ A i) →
    ∃ B : I ↪ Set Plane, ∀ i, isTriangleOrSegment (B i) ∧ B i ⊆ A i ∧ p i ∈ B i) :
    ∃ T : H.vertexSet ↪ Set Plane,
      (∀ v, isTriangleOrSegment (T v)) ∧ (∀ v, T v ⊆ S v) ∧
      ∀ (e : H.edgeSet) (v : H.vertexSet), p e ∈ T v ↔ v.val ∈ e.val := by
  classical
  letI : Finite H.vertexSet := hfin.to_subtype
  have hex : ∀ v : H.vertexSet, ∃ e : H.edgeSet, v.val ∈ e.val := by
    intro v
    have hv : v.val ∈ ⋃₀ H.edgeSet := by
      rw [hu]
      exact v.property
    obtain ⟨e, he, hv'⟩ := Set.mem_sUnion.mp hv
    exact ⟨⟨e, he⟩, hv'⟩
  choose d hd using hex
  obtain ⟨B, hB⟩ := shrink H.vertexSet S (fun v => p (d v)) hs
    (fun v => (hp (d v) v).mpr (hd v))
  let leaf := fun v : H.vertexSet =>
    ∀ e : H.edgeSet, v.val ∈ e.val → e = d v
  let F := fun v : H.vertexSet => if leaf v then B v else S v
  have valid : ∀ v, isTriangleOrSegment (F v) ∧ F v ⊆ S v := by
    intro v
    by_cases h : leaf v
    · rw [show F v = B v from if_pos h]
      exact ⟨(hB v).1, (hB v).2.1⟩
    · rw [show F v = S v from if_neg h]
      exact ⟨hs v, Set.Subset.rfl⟩
  have marks : ∀ (e : H.edgeSet) (v : H.vertexSet), p e ∈ F v ↔ v.val ∈ e.val := by
    intro e v
    refine ⟨fun h => (hp e v).mp ((valid v).2 h), ?_⟩
    intro h
    by_cases hv : leaf v
    · rw [show F v = B v from if_pos hv, hv e h]
      exact (hB v).2.2
    · rw [show F v = S v from if_neg hv]
      exact (hp e v).mpr h
  have forced : ∀ a b : H.vertexSet, a ≠ b → F a = F b → leaf a := by
    intro a b hab heq e he
    have share : ∀ f : H.edgeSet, a.val ∈ f.val → b.val ∈ f.val := by
      intro f hf
      apply (marks f b).mp
      rw [← heq]
      exact (marks f a).mpr hf
    apply Subtype.ext
    by_contra hne
    have hsub := hl _ e.property _ (d a).property hne
    exact hab (Subtype.ext (hsub (show a.val ∈ e.val ∩ (d a).val from ⟨he, hd a⟩)
      (show b.val ∈ e.val ∩ (d a).val from ⟨share e he, share (d a) (hd a)⟩)))
  have hinj : Function.Injective F := by
    intro a b heq
    by_contra hne
    have ha := forced a b hne heq
    have hb := forced b a (Ne.symm hne) heq.symm
    rw [show F a = B a from if_pos ha, show F b = B b from if_pos hb] at heq
    exact hne (B.injective heq)
  exact ⟨⟨F, hinj⟩, fun v => (valid v).1, fun v => (valid v).2, marks⟩

/-- Local incidence on at most three vertices and private singleton points. -/
def H1 : Prop :=
  ∀ {V : Type} (H : Hypergraph V),
    H.vertexSet.Finite →
    (∀ e ∈ H.edgeSet, e.Nonempty) →
    ⋃₀ H.edgeSet = H.vertexSet →
    (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
    dimensionAtMostThree H →
    ∃ S : H.vertexSet → Set Plane,
    (∀ v, isTriangleOrSegment (S v)) ∧
    (∀ e : H.edgeSet, ∀ t : Finset H.vertexSet, t.card ≤ 3 →
      (∀ v ∈ t, v.val ∈ e.val) → (⋂ v ∈ t, S v).Nonempty) ∧
    (∀ a b c : H.vertexSet, ∀ z : Plane,
      z ∈ S a → z ∈ S b → z ∈ S c →
      ∃ e : H.edgeSet, a.val ∈ e.val ∧ b.val ∈ e.val ∧ c.val ∈ e.val) ∧
    (∀ e : H.edgeSet, e.val.Subsingleton →
      ∃ z : Plane, ∀ v : H.vertexSet, z ∈ S v ↔ v.val ∈ e.val)

/-- Distinct admissible subsets retaining one prescribed point per shape. -/
def H2 : Prop :=
  ∀ (I : Type) [Finite I] (A : I → Set Plane) (p : I → Plane),
    (∀ i, isTriangleOrSegment (A i)) →
    (∀ i, p i ∈ A i) →
    ∃ B : I ↪ Set Plane, ∀ i, isTriangleOrSegment (B i) ∧ B i ⊆ A i ∧ p i ∈ B i

theorem main : H1 → H2 → type_of% @OMA.S_opg_linear_hypergraphs_with_dimension_3.main := by
  classical
  intro h₁ h₂ V G hfin hne hcov hlin hdim
  obtain ⟨m, H, hf, hn, hu, hl, hd, back⟩ :=
    transfer_equiv_fin G hfin hne hcov hlin hdim
  apply back
  obtain ⟨S, hs, hloc, htri, hsingle⟩ := h₁ H hf hn hu hl hd
  have cover := account_point H hu hl S htri
  have witness : ∀ e : H.edgeSet, ∃ z : Plane,
      ∀ v : H.vertexSet, z ∈ S v ↔ v.val ∈ e.val := by
    intro e
    by_cases hsmall : e.val.Subsingleton
    · exact hsingle e hsmall
    obtain ⟨z, hz⟩ := collect_edge H hf S hs hloc e
    obtain ⟨x, hx⟩ := hn _ e.property
    let a : H.vertexSet := ⟨x, H.subset_vertexSet_of_mem_edgeSet e.property hx⟩
    obtain ⟨f, hcon⟩ := cover z ⟨a, hz a hx⟩
    have heq : e.val = f.val := by
      by_contra hne'
      apply hsmall
      have hsub := hl _ e.property _ f.property hne'
      have inc : e.val ⊆ e.val ∩ f.val := by
        intro y hy
        let b : H.vertexSet := ⟨y, H.subset_vertexSet_of_mem_edgeSet e.property hy⟩
        exact ⟨hy, hcon b (hz b hy)⟩
      intro x hx y hy
      exact hsub (inc hx) (inc hy)
    refine ⟨z, fun v => ⟨fun hv => ?_, hz v⟩⟩
    rw [heq]
    exact hcon v hv
  choose p hp using witness
  obtain ⟨T, ht, hsub, htmark⟩ := separate_shapes H hf hu hl S hs p hp h₂
  refine ⟨T, ht, fun e => ⟨p e, htmark e⟩, ?_⟩
  rintro z ⟨a, ha⟩
  obtain ⟨e, he⟩ := cover z ⟨a, hsub a ha⟩
  exact ⟨e, fun v hv => he v (hsub v hv)⟩

end OMA.R_opg_linear_hypergraphs_with_dimension_3_R2
