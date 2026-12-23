import OMAStatements.S_mo_95266
import Mathlib
open Set Filter Topology OMA.S_mo_95266
private theorem closedX : IsClosed (range (pure : ℕ → Ultrafilter ℕ))ᶜ := by
  apply IsOpen.isClosed_compl
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨n,rfl⟩
  refine ⟨{u | {n} ∈ u}, ?_, ultrafilter_isOpen_basic _, by simp⟩
  intro u hu
  refine ⟨n, Ultrafilter.coe_injective (le_antisymm ?_ ?_)⟩
  · apply (pure n : Ultrafilter ℕ).le_of_le (u : Filter ℕ) (by infer_instance)
    simpa [Filter.le_pure_iff] using hu
  · simpa [Filter.le_pure_iff] using hu
private theorem closedY (h : LindelofSpace Y) : IsClosed (Pᶜ : Set X) := by
  classical
  rw [← isOpen_compl_iff, compl_compl, isOpen_iff_mem_nhds]
  intro x hx
  have L := isLindelof_iff_lindelofSpace.mpr h
  have sep (y : Y) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ y.val ∈ U ∧ x ∈ V ∧ Disjoint U V := by
    obtain ⟨U,V,hU,hV,hy,hx',hd⟩ := t2_separation (show y.val ≠ x from fun e => y.property (e ▸ hx))
    exact ⟨U,V,hU,hV,hy,hx',hd⟩
  choose U V hU hV hy hv hd using sep
  obtain ⟨r,hr,hcov⟩ := L.elim_countable_subcover U hU (fun y hy' => mem_iUnion.mpr ⟨⟨y,hy'⟩,hy _⟩)
  by_cases he : r.Nonempty
  · obtain ⟨f,hf⟩ := hr.exists_eq_range he
    apply mem_of_superset (hx (V ∘ f) (fun n => (hV _).mem_nhds (hv _)))
    intro y hy'
    by_contra hn
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov hn)
    obtain ⟨n,rfl⟩ := hf ▸ hz
    exact Set.disjoint_left.mp (hd _) hyz (mem_iInter.mp hy' n)
  · have : P = univ := by
      apply eq_univ_of_forall
      intro y
      by_contra hn
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcov hn)
      exact he ⟨i,hi⟩
    simp [this]
private theorem basic {p : X} {S : Set X} (hs : S ∈ 𝓝 p) : ∃ A : Set ℕ, A ∈ p.val ∧ ∀ x : X, A ∈ x.val → x ∈ S := by
  rw [nhds_subtype_eq_comap] at hs
  rw [Filter.mem_comap] at hs
  obtain ⟨T,hT,hsub⟩ := hs
  obtain ⟨b,hb,hxb,hbT⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hT
  obtain ⟨A,rfl⟩ := hb
  exact ⟨A,hxb,fun x hx => hsub (hbT hx)⟩
private theorem infA (p : X) {A : Set ℕ} (ha : A ∈ p.val) : A.Infinite := by
  by_contra! hf
  obtain ⟨n,hn,he⟩ := Ultrafilter.eq_pure_of_finite_mem hf ha
  exact p.property ⟨n,he.symm⟩
private theorem many {A : Set ℕ} (hA : A.Infinite) : ∃ f : ℕ → X, Function.Injective f ∧ ∀ n, A ∈ (f n).val := by
  classical
  let emb : ℕ ↪ A := hA.natEmbedding _
  let g (n : ℕ) : ℕ := emb n
  have hg : Function.Injective g := Subtype.val_injective.comp emb.injective
  have hgA (n) : g n ∈ A := (emb n).property
  let t (i j : ℕ) := g (Nat.pair i j)
  let u := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ cofinite := Ultrafilter.of_le _
  have inj (i) : Function.Injective (t i) := fun a b e => (Nat.pair_eq_pair.mp (hg e)).2
  have free (i) : u.map (t i) ∉ range (pure : ℕ → Ultrafilter ℕ) := by
    rintro ⟨n,hn⟩
    have hfin : (t i ⁻¹' ({n} : Set ℕ)).Finite := Set.Finite.preimage (inj i).injOn (finite_singleton n)
    have hm : {n}ᶜ ∈ u.map (t i) := hu (Filter.mem_cofinite.mpr (by simpa using hfin))
    simp [← hn] at hm
  let f (i : ℕ) : X := ⟨u.map (t i),free i⟩
  refine ⟨f,?_,?_⟩
  swap
  · intro i
    change (t i ⁻¹' A) ∈ (u : Filter ℕ)
    exact Filter.mem_of_superset Filter.univ_mem (fun j _ => hgA (Nat.pair i j))
  intro i j e
  have hi : range (t i) ∈ (f i).val := by change t i ⁻¹' range (t i) ∈ (u : Filter ℕ); simp
  rw [e] at hi
  by_contra h
  have : t j ⁻¹' range (t i) = ∅ := by ext k; simp only [mem_preimage,mem_range,notMem_empty,iff_false]; rintro ⟨l,hl⟩; exact h (Nat.pair_eq_pair.mp (hg hl)).1
  change t j ⁻¹' range (t i) ∈ u at hi
  simp [this] at hi

theorem OMA.solution : type_of% @OMA.S_mo_95266.main := by
  classical
  letI : CompactSpace X := isCompact_iff_compactSpace.mp closedX.isCompact
  constructor
  · intro h
    have hop : IsOpen P := by simpa using (closedY h).isOpen_compl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨A,ha,hsub⟩ := basic (hop.mem_nhds hp)
    obtain ⟨f,hf,hfA⟩ := many (infA p ha)
    obtain ⟨x,hx⟩ := (Set.infinite_range_of_injective hf).exists_accPt_principal
    have hc : IsClosed {x : X | A ∈ x.val} := (ultrafilter_isClosed_basic A).preimage continuous_subtype_val
    have hxa := hc.closure_subset_iff.mpr (show range f ⊆ {x : X | A ∈ x.val} by rintro _ ⟨n,rfl⟩; exact hfA n) (hx.clusterPt.mem_closure)
    let V (n : ℕ) : Set X := if f n = x then univ else {f n}ᶜ
    have hv (n) : V n ∈ 𝓝 x := by dsimp [V]; split_ifs with hn; exacts [univ_mem,isClosed_singleton.isOpen_compl.mem_nhds (fun e => hn e.symm)]
    have hall := hsub x hxa V hv
    let F := 𝓝[≠] x ⊓ 𝓟 (range f)
    haveI : F.NeBot := hx
    have he : ((⋂ n, V n) ∩ {x}ᶜ ∩ range f) ∈ F := inter_mem (mem_inf_of_left (inter_mem (mem_nhdsWithin_of_mem_nhds hall) self_mem_nhdsWithin)) (mem_inf_of_right (by simp))
    obtain ⟨z,⟨hz,hn⟩,hm⟩ := Filter.nonempty_of_mem he
    obtain ⟨n,rfl⟩ := hm
    apply hn
    simpa [V] using mem_iInter.mp hz n
  · intro h
    have hc : IsClosed (Pᶜ : Set X) := by simp [h]
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp hc.isCompact
    infer_instance
