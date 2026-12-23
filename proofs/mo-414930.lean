import OMAStatements.S_mo_414930

open OMA.S_mo_414930

namespace OMA.P_mo_414930

variable {V : Type u} (M : SetModel V)

lemma sizes_trans {a b c : V}
    (h : SameSize M.mem M.orderedPair a b)
    (k : SameSize M.mem M.orderedPair b c) :
    SameSize M.mem M.orderedPair a c :=
  ⟨M.compose h.1 k.1, M.compose k.2 h.2⟩

lemma sizes_symm {a b : V} (h : SameSize M.mem M.orderedPair a b) :
    SameSize M.mem M.orderedPair b a := ⟨h.2, h.1⟩

lemma codes_eq {a b c d : V}
    (h : IsScottCode M a c) (k : IsScottCode M b d)
    (s : SameSize M.mem M.orderedPair a b) : c = d := by
  apply M.extensionality
  intro x
  rw [h x, k x]
  constructor
  · intro hx
    refine ⟨sizes_trans M hx.1 s, ?_⟩
    intro y hy
    exact hx.2 y (sizes_trans M hy (sizes_symm M s))
  · intro hx
    refine ⟨sizes_trans M hx.1 (sizes_symm M s), ?_⟩
    intro y hy
    exact hx.2 y (sizes_trans M hy s)

lemma same_of_codes {a b c : V}
    (h : IsScottCode M a c) (k : IsScottCode M b c) :
    SameSize M.mem M.orderedPair a b := by
  obtain ⟨x, hx⟩ := M.leastRank a
  have hy := (k x).mp ((h x).mpr hx)
  exact sizes_trans M (sizes_symm M hx.1) hy.1

lemma cardinal_order : IsPartialOrder (ScottCardinals M) (CardinalLE M) := by
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro c
    obtain ⟨a, ha⟩ := c.property
    exact ⟨a, a, ha, ha, M.identity a⟩
  · intro c d e
    rintro ⟨a,b,ha,hb,hab⟩ ⟨b',f,hb',hf,hbf⟩
    have s := same_of_codes M hb hb'
    exact ⟨a,f,ha,hf,M.compose (M.compose hab s.1) hbf⟩
  · intro c d
    rintro ⟨a,b,ha,hb,hab⟩ ⟨b',a',hb',ha',hba⟩
    have s := same_of_codes M hb hb'
    have t := same_of_codes M ha' ha
    apply Subtype.ext
    exact codes_eq M ha hb ⟨hab, M.compose (M.compose s.1 hba) t.1⟩

def fullClasses : ClassExpansion M where
  Class := V → Prop
  member := fun x A => A x
  setAsClass :=
    { toFun := fun a x => M.mem x a
      inj' := by
        intro a b h
        apply M.extensionality
        intro x
        exact Iff.of_eq (congrFun h x) }
  preservesMembership := fun _ _ => Iff.rfl
  extensionality := fun _ _ h => funext fun x => propext (h x)
  comprehension := fun p => ⟨p, fun _ => Iff.rfl⟩

end OMA.P_mo_414930

open OMA.P_mo_414930

theorem OMA.solution : type_of% @OMA.S_mo_414930.main := by
  intro V M
  letI := cardinal_order M
  obtain ⟨s, hs, he⟩ := extend_partialOrder (CardinalLE M)
  let R : V → Prop := fun z =>
    ∃ a b : ScottCardinals M, s a b ∧ z = M.orderedPair (a.1,b.1)
  have hrel : ClassCardinalRelation (fullClasses M) R = s := by
    funext a b
    apply propext
    change R (M.orderedPair (a.1,b.1)) ↔ s a b
    constructor
    · rintro ⟨c,d,h,hcd⟩
      have hp := M.orderedPair.injective hcd
      have h1 : a = c := Subtype.ext (congrArg Prod.fst hp)
      have h2 : b = d := Subtype.ext (congrArg Prod.snd hp)
      simpa [h1,h2] using h
    · intro h
      exact ⟨a,b,h,rfl⟩
  refine ⟨fullClasses M, R, ?_, ?_, ?_, ?_⟩
  · rw [hrel]
    exact hs
  · rw [hrel]
    exact he
  · rintro z ⟨a,b,h,heq⟩
    exact ⟨a,b,heq⟩
  · intro φ
    rfl
