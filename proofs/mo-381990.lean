import OMAStatements.S_mo_381990

open OMA.S_mo_381990
namespace OMA.Mo381990

/-- Every letter is on three edges incident to one spine vertex. The incoming
edge is positive, and both children have the corresponding negative edge. -/
private def T : Tree 10 3 where
  root := 0
  parent := ![0,0,1,1,2,4,4,5,7,7]
  label := ![0,0,0,0,1,1,1,2,2,2]
  plus := ![false,true,false,false,true,false,false,true,false,false]

private def center (i : Fin 3) : Fin 10 := ![1,4,7] i

private theorem incid : ∀ a b : Fin 10, adj T a b →
    a = center (edgeLabel T a b) ∨ b = center (edgeLabel T a b) := by
  unfold adj
  decide +kernel

private theorem line : ∀ i j : Fin 3, ancestor T (center i) (center j) ∨
    ancestor T (center j) (center i) := by
  unfold ancestor
  decide +kernel

private theorem containsCenter (P : Path 10) (hp : repeated T P) :
    ∃ (i : Fin (P.length+1)) (c : Fin 3), interior P i ∧ P.atVertex i = center c := by
  obtain ⟨hinj, he, a, b, hab, hl⟩ := hp
  have hf := incid _ _ (he a)
  have hg := incid _ _ (he b)
  rw [← hl] at hg
  have hneq : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases hf with h | h <;> rcases hg with h' | h'
  · have hh : a.castSucc = b.castSucc := hinj (h.trans h'.symm)
    exact False.elim (hneq (congrArg (fun z : Fin (P.length+1) => z.val) hh))
  · have hv : a.val = b.val + 1 := congrArg Fin.val (hinj (h.trans h'.symm))
    exact ⟨a.castSucc, _, ⟨by change 0 < a.val; omega, a.isLt⟩, h⟩
  · have hv : a.val + 1 = b.val := congrArg Fin.val (hinj (h.trans h'.symm))
    exact ⟨b.castSucc, _, ⟨by change 0 < b.val; omega, b.isLt⟩, h'⟩
  · have hv : a.val + 1 = b.val + 1 := congrArg Fin.val (hinj (h.trans h'.symm))
    exact False.elim (hneq (by omega))

private theorem packBound (P : List (Path 10)) (hr : ∀ p ∈ P, repeated T p)
    (ha : P.Pairwise (apart T)) : P.length ≤ 1 := by
  by_contra! h
  obtain ⟨p,q,ps,rfl⟩ : ∃ p q ps, P = p::q::ps := by
    match P with
    | [] | [_] => simp at h
    | _::_::_ => exact ⟨_,_,_,rfl⟩
  obtain ⟨i,c,hi,he⟩ := containsCenter p (hr p (by simp))
  obtain ⟨j,d,hj,hf⟩ := containsCenter q (hr q (by simp))
  have hk := (List.pairwise_cons.mp ha).1 q (by simp) i j
  rcases line c d with H | H
  · exact hk.2.1 hi (by simpa only [he,hf] using H)
  · exact hk.2.2 hj (by simpa only [he,hf] using H)

private theorem zeroDim : dimension T = 0 := by
  have hz : ∀ v : Fin 10, leaf T v → ∀ j : Fin 3, entry T v j = 0 := by
    decide +kernel
  have he : Submodule.span ℚ {f : Fin 3 → ℚ | ∃ v, leaf T v ∧ f = entry T v} = ⊥ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro f ⟨v,hv,rfl⟩
    simpa using (show entry T v = 0 from funext (hz v hv))
  simp [dimension, he]

end OMA.Mo381990

open OMA.Mo381990 in
/-- A comb with four zero-sum leaves and three labels, each used three times.
Every repeated-letter path has a spine vertex in its interior, so the packing size is at most one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381990.main) := by
  intro h
  obtain ⟨P,hr,ha,hd⟩ := h 10 3 3 T (by decide) (by unfold valid; decide +kernel) (by decide +kernel)
  rw [zeroDim, show leafCount T = 4 by decide +kernel] at hd
  have hb := packBound P hr ha
  omega
