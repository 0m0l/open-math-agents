import OMAStatements.S_mo_456437
import Mathlib
open OMA.S_mo_456437 Set Topology Filter
private abbrev B := ℕ → ℕ
private abbrev e : B → OnePoint B := OnePoint.some

-- The trace on Baire space of the image of any closed set is closed.
private theorem traceClosed {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y, OnePoint B)) {s : Set Y} (hs : IsClosed s) : IsClosed (e ⁻¹' (f '' s)) := by
  apply IsSeqClosed.isClosed
  intro v b hv hlim
  let K := insert b (range v)
  have hk : IsCompact K := hlim.isCompact_insert_range
  have hc : IsClosed (e '' K) := OnePoint.isClosed_image_coe.mpr ⟨hk.isClosed, hk⟩
  let D := s ∩ f ⁻¹' (e '' K)
  have hd : IsCompact (f '' D) := (hs.inter (hc.preimage f.continuous)).isCompact.image f.continuous
  have hcompact : IsCompact (e ⁻¹' (f '' D)) := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset]; rintro _ ⟨y, hy, rfl⟩; exact hy.2.imp fun _ h ↦ h.2)
  exact image_mono inter_subset_left (hcompact.isClosed.mem_of_tendsto hlim (Eventually.of_forall (fun n => by
    obtain ⟨y, hy, h⟩ := hv n
    exact ⟨y, ⟨hy, ⟨v n, Or.inr ⟨n,rfl⟩, h.symm⟩⟩, h⟩)))

private theorem impossible {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, OnePoint B)) (sur : Function.Surjective f) : False := by
  let z : B := fun _ => 0
  obtain ⟨U,hU,hz,hcl⟩ := normal_exists_closure_subset ((isClosed_singleton (x := e z)).preimage f.continuous) (OnePoint.isOpen_range_coe.preimage f.continuous) (by intro y hy; exact ⟨z, hy.symm⟩)
  let V := (e ⁻¹' (f '' Uᶜ))ᶜ
  have hopen : IsOpen V := (traceClosed f hU.isClosed_compl).isOpen_compl
  have hzV : z ∈ V := by rintro ⟨y,hy,h⟩; exact hy (hz h)
  let L := e ⁻¹' (f '' closure U)
  have hL : IsCompact L := OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset]; exacts [isClosed_closure.isCompact.image f.continuous, by rintro _ ⟨y, hy, rfl⟩; exact hcl hy])
  have hVL : V ⊆ L := by
    intro b hb
    obtain ⟨y,hy⟩ := sur (e b)
    have : y ∈ U := by by_contra hn; exact hb ⟨y,hn,hy⟩
    exact ⟨y,subset_closure this,hy⟩
  -- A neighborhood restricts finitely many coordinates, but every coordinate
  -- projection of a compact subset of Baire space has finite image.
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hopen z hzV
  obtain ⟨i,hi⟩ := I.exists_notMem
  have hfin := (hL.image (continuous_apply i)).finite_of_discrete
  obtain ⟨n,hn⟩ := hfin.exists_notMem
  apply hn
  refine ⟨Function.update z i n, hVL (hsub ?_), Function.update_self ..⟩
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  exact (hu j hj).2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456437.main) := by
  rintro ⟨F, -⟩
  let A : Input := ⟨TopCat.of (OnePoint B), inferInstanceAs (CompactSpace (OnePoint B)), inferInstanceAs (T1Space (OnePoint B))⟩
  exact impossible (F A).p (F A).onto
