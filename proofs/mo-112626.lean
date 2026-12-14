import OMAStatements.S_mo_112626

open OMA.S_mo_112626

namespace OMA.P_mo_112626

lemma small {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hsize : ∀ e ∈ E, e.card = 3) (hcard : E.card < 4) : IsTwoColorable E := by
  classical
  let hits (s : Finset V) : Prop := ∀ e ∈ E, ∃ x ∈ e, x ∈ s
  let T := (Finset.univ : Finset V).powerset.filter hits
  have hm (s : Finset V) : s ∈ T ↔ hits s := by simp [T, Finset.mem_powerset]
  have hT : T.Nonempty := by
    refine ⟨Finset.univ, (hm _).2 ?_⟩
    intro e he
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [hsize e he]; decide)
    exact ⟨x,hx,Finset.mem_univ _⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image T Finset.card hT
  have hsHit := (hm s).1 hs
  have hpriv (x : V) (hx : x ∈ s) :
      ∃ d ∈ E, ∀ y ∈ d, y ∈ s → y = x := by
    have hn : ¬ hits (s.erase x) := by
      intro hh
      have hle := hmin _ ((hm _).2 hh)
      exact (Nat.not_lt_of_ge hle) (Finset.card_erase_lt_of_mem hx)
    unfold hits at hn
    push_neg at hn
    obtain ⟨d, hd, hh⟩ := hn
    refine ⟨d, hd, ?_⟩
    intro y hy hys
    by_contra hne
    exact hh y hy (Finset.mem_erase.mpr ⟨hne,hys⟩)
  have hnot (e : Finset V) (he : e ∈ E) : ¬ e ⊆ s := by
    intro heS
    have hp : ∀ x : e, ∃ d ∈ E, ∀ y ∈ d, y ∈ s → y = x.val :=
      fun x => hpriv x.val (heS x.property)
    choose f hf huniq using hp
    have hxmem (x : e) : x.val ∈ f x := by
      obtain ⟨y,hy,hys⟩ := hsHit (f x) (hf x)
      rwa [huniq x y hy hys] at hy
    have hne (x : e) : f x ≠ e := by
      intro h
      have hsub : e ⊆ ({x.val} : Finset V) := by
        intro y hy
        exact Finset.mem_singleton.mpr (huniq x y (h.symm ▸ hy) (heS hy))
      have hle := Finset.card_le_card hsub
      simp [hsize e he] at hle
    let g : e → (E.erase e : Finset (Finset V)) :=
      fun x => ⟨f x, Finset.mem_erase.mpr ⟨hne x, hf x⟩⟩
    have hg : Function.Injective g := by
      intro x y hxy
      have hfxy : f x = f y := congrArg Subtype.val hxy
      apply Subtype.ext
      exact huniq y x.val (hfxy ▸ hxmem x) (heS x.property)
    have hle := Finset.card_le_card_of_injective hg
    rw [hsize e he, Finset.card_erase_of_mem he] at hle
    omega
  refine ⟨fun x => if x ∈ s then true else false, ?_⟩
  intro e he
  constructor
  · intro h
    apply hnot e he
    intro x hx
    specialize h x hx
    by_contra hh
    simp [hh] at h
  · intro h
    obtain ⟨x,hx,hxs⟩ := hsHit e he
    have := h x hx
    simp [hxs] at this

end OMA.P_mo_112626

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_112626.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ E hE hcard
    exact OMA.P_mo_112626.small E hE hcard
  · unfold IsTwoColorable
    decide +kernel
  · unfold IsTwoColorable
    decide +kernel
  · unfold IsTwoColorable
    decide +kernel
