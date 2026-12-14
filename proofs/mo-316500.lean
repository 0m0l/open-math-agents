import OMAStatements.S_mo_316500

namespace OMA.X_mo_316500
open OMA.S_mo_316500 CategoryTheory Simplicial Set Filter Topology
universe u
noncomputable section
variable {S : SSet.{u}} {X : Type u} [TopologicalSpace X] [T2Space X]

theorem finite_faces (a : S.N) : (Iic a).Finite := by
  let I := (k : Fin (a.dim+1)) × (⦋k.val⦌ ⟶ ⦋a.dim⦌)
  let face : I → S.N := fun i => (SSet.S.mk (S.map i.2.op a.simplex)).toN
  apply (finite_range face).subset
  intro b hb
  obtain ⟨f,_,hf⟩ := SSet.N.le_iff_exists_mono.mp hb
  exact ⟨⟨⟨b.dim,Nat.lt_succ_of_le (SSet.N.dim_le_of_le hb)⟩,f⟩,
    SSet.S.toN_eq_iff.mpr (by dsimp [face]; rw [hf])⟩

variable (R : CWRealization S X)

abbrev Cc (a : S.N) := range (simplexMap R.charts a)

theorem cell_closed (a : S.N) : IsClosed (Cc R a) := by
  exact (isCompact_range (simplexMap R.charts a).continuous).isClosed

theorem closed_down (P : Set S.N) (hP : IsLowerSet P) : IsClosed (R.carrier ⁻¹' P) := by
  apply R.weakTopology
  intro a
  let F := Iic a ∩ P
  have hF : F.Finite := (finite_faces a).inter_of_left _
  have eq : (simplexMap R.charts a) ⁻¹' (R.carrier ⁻¹' P) =
      (simplexMap R.charts a) ⁻¹' (⋃ b ∈ F, Cc R b) := by
    ext z
    change R.carrier (simplexMap R.charts a z) ∈ P ↔ _
    let x := simplexMap R.charts a z
    have hxa : R.carrier x ≤ a := by
      change x ∈ {x | R.carrier x ≤ a}
      rw [← R.faces]
      exact ⟨z,rfl⟩
    change R.carrier x ∈ P ↔ x ∈ ⋃ b ∈ F, Cc R b
    simp only [mem_iUnion,exists_prop]
    constructor
    · intro h
      exact ⟨R.carrier x,⟨hxa,h⟩,by rw [Cc,R.faces]; exact (le_refl (R.carrier x))⟩
    · rintro ⟨b,hb,hxb⟩
      rw [Cc,R.faces] at hxb
      exact hP hxb hb.2
  rw [eq]
  exact (hF.isClosed_biUnion (fun b _ => cell_closed R b)).preimage (simplexMap R.charts a).continuous

theorem piece_basis (a : S.N) (x : X) : (𝓝[Cc R a] x).IsCountablyGenerated := by
  let f := simplexMap R.charts a
  have hc : IsCompact (f ⁻¹' {x}) := (isClosed_singleton.preimage f.continuous).isCompact
  have hbase := hc.nhdsSet_basis_uniformity Metric.uniformity_basis_dist_le_inv_nat_succ
  haveI : (𝓝ˢ (f ⁻¹' {x})).IsCountablyGenerated := hbase.isCountablyGenerated
  have hclosed : IsClosedMap f := fun s hs => (hs.isCompact.image f.continuous).isClosed
  change (𝓝 x ⊓ 𝓟 (range f)).IsCountablyGenerated
  rw [← Filter.map_comap, hclosed.comap_nhds_eq f.continuous]
  infer_instance

theorem finite_union_basis (F : Finset S.N) (x : X) :
    (𝓝[⋃ a ∈ F, Cc R a] x).IsCountablyGenerated := by
  classical
  induction F using Finset.induction_on with
  | empty => simp; infer_instance
  | insert a F ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, nhdsWithin_union]
    haveI := piece_basis R a x
    infer_instance

include R in
theorem sufficient (h : ∀ a : S.N, (Ici a).Finite) : FirstCountableTopology X := by
  classical
  constructor
  intro x
  let a := R.carrier x
  let F := (h a).toFinset
  let U := R.carrier ⁻¹' (Ici a)
  have hU : IsOpen U := by
    exact isClosed_compl_iff.mp (closed_down R (Ici a)ᶜ (isUpperSet_Ici a).compl)
  have hU' : U ⊆ ⋃ b ∈ F, Cc R b := by
    intro y hy
    refine mem_iUnion₂.mpr ⟨R.carrier y,?_,?_⟩
    · simpa [F,U] using hy
    · rw [Cc,R.faces]; exact (le_refl (R.carrier y))
  have hn := Filter.mem_of_superset (hU.mem_nhds (show x ∈ U from le_refl (R.carrier x))) hU'
  rw [← nhdsWithin_eq_nhds.mpr hn]
  exact finite_union_basis R F x

theorem closed_samples {a : ℕ → S.N} (ha : Function.Injective a)
    {y : ℕ → X} (hy : ∀ n, R.carrier (y n) = a n) : IsClosed (range y) := by
  apply R.weakTopology
  intro b
  let F := a ⁻¹' Iic b
  have hF : F.Finite := (finite_faces b).preimage ha.injOn
  have eq : (simplexMap R.charts b) ⁻¹' range y = (simplexMap R.charts b) ⁻¹' (y '' F) := by
    ext z
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨n,?_,hn⟩
      change a n ≤ b
      rw [← hy,hn]
      have hh : simplexMap R.charts b z ∈ range (simplexMap R.charts b) := ⟨z,rfl⟩
      rwa [R.faces] at hh
    · rintro ⟨n,_,hn⟩
      exact ⟨n,hn⟩
  rw [eq]
  exact (hF.image y).isClosed.preimage (simplexMap R.charts b).continuous

include R in
theorem necessary [FirstCountableTopology X] (a : S.N) : (Ici a).Finite := by
  classical
  by_contra hinf
  have hInf : (Ici a \ {a}).Infinite := Set.Infinite.sdiff hinf (finite_singleton a)
  let emb := hInf.natEmbedding _
  let b : ℕ → S.N := fun n => (emb n).val
  have hb (n) : a ≤ b n ∧ b n ≠ a := (emb n).property
  have hx : ({x | R.carrier x = a} : Set X).Nonempty := by
    rw [← closure_nonempty_iff,R.denseCell]
    exact range_nonempty _
  obtain ⟨x,hx⟩ := hx
  obtain ⟨U,hU,hB⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  have chooseY (n : ℕ) : ∃ y ∈ U n, R.carrier y = b n := by
    have hx' : x ∈ closure {z | R.carrier z = b n} := by
      rw [R.denseCell,R.faces]
      exact (show R.carrier x = a from hx).le.trans (hb n).1
    exact mem_closure_iff.mp hx' _ (hU n).2 (hU n).1
  choose y hy hyb using chooseY
  have hclosed := closed_samples R (a := b) (Subtype.val_injective.comp emb.injective) hyb
  have hxnot : x ∉ range y := by
    rintro ⟨n,hn⟩
    exact (hb n).2 ((hyb n).symm.trans ((congrArg R.carrier hn).trans hx))
  obtain ⟨n,hn⟩ := hB.mem_iff.mp (hclosed.isOpen_compl.mem_nhds hxnot)
  exact (hn (hy n)) ⟨n,rfl⟩

end
end OMA.X_mo_316500

open OMA.X_mo_316500 in
theorem OMA.solution : type_of% @OMA.S_mo_316500.main := by
  intro G X _ _ R
  exact ⟨fun _ => necessary R,sufficient R⟩

