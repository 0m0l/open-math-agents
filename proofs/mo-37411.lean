import OMAStatements.S_mo_37411
import Mathlib

-- Problem: mo-37411
-- Upstream: https://mathoverflow.net/questions/37411
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_37411

open Set OMA.S_mo_37411

variable {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X]

omit [Nontrivial X] in
lemma side {A B : Set X} {x : X} (ha : IsClosed A) (hb : IsClosed B)
    (hu : A ∪ B = univ) (hi : A ∩ B = {x}) (hn : A.Nontrivial)
    (hp : A ⊂ univ) : A ∈ properInfiniteConnected X := by
  have hx : x ∈ A ∩ B := hi.symm ▸ mem_singleton x
  have hc : IsPreconnected A := by
    apply isPreconnected_closed_iff.mpr
    intro s t hs ht hst h₁ h₂
    wlog hxs : x ∈ s generalizing s t
    · rw [inter_comm s t]
      exact this t s ht hs (by rwa [union_comm]) h₂ h₁ ((hst hx.1).resolve_left hxs)
    obtain ⟨y, _, hys, hyt⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_univ (α := X)) (s ∪ B) (A ∩ t)
      (hs.union hb) (ha.inter ht) (by grind) ⟨x, trivial, Or.inl hxs⟩ (by simpa using h₂)
    exact ⟨y, hyt.1, hys.elim id (fun hy => by
      have hyx : y ∈ ({x} : Set X) := hi ▸ (show y ∈ A ∩ B from ⟨hyt.1, hy⟩)
      rwa [show y = x from hyx]), hyt.2⟩
  exact ⟨hp, hc.infinite_of_nontrivial hn, ⟨⟨x, hx.1⟩, hc⟩⟩

lemma splitPoint (x : X) :
    {x}ᶜ ∈ properInfiniteConnected X ∨
    ∃ A B, A ∈ properInfiniteConnected X ∧ B ∈ properInfiniteConnected X ∧ A ∪ B = univ ∧ A ∩ B = {x} := by
  have : Infinite X := PreconnectedSpace.infinite
  by_cases h : IsPreconnected ({x}ᶜ : Set X)
  · have hi := (finite_singleton x).infinite_compl
    exact .inl ⟨⟨subset_univ _, fun e => e (mem_univ x) rfl⟩, hi, hi.nonempty, h⟩
  right
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨u, v, hu, hv, huv, ⟨a, ha, hau⟩, ⟨b, hb, hbv⟩, hd⟩ := h
  let A := ({x}ᶜ ∩ v)ᶜ
  let B := ({x}ᶜ ∩ u)ᶜ
  have ca : IsClosed A := (isClosed_singleton.isOpen_compl.inter hv).isClosed_compl
  have cb : IsClosed B := (isClosed_singleton.isOpen_compl.inter hu).isClosed_compl
  replace hd : ¬ ({x}ᶜ ∩ (u ∩ v)).Nonempty := by rw [hd]; simp
  have dis : ∀ y : X, y ≠ x → y ∈ u → y ∉ v := fun y hy h₁ h₂ => hd ⟨y, hy, h₁, h₂⟩
  have cov : ∀ y : X, y ≠ x → y ∈ u ∨ y ∈ v := fun _ hy => huv hy
  have eq : A ∪ B = univ := by ext; simp [A, B]; grind
  have ei : A ∩ B = {x} := by ext; simp [A, B]; grind
  have na : A.Nontrivial := ⟨a, fun e => hd ⟨a, ha, hau, e.2⟩, x, by simp [A], ha⟩
  have nb : B.Nontrivial := ⟨b, fun e => hd ⟨b, hb, e.2, hbv⟩, x, by simp [B], hb⟩
  exact ⟨A, B, side ca cb eq ei na ⟨subset_univ _, fun e => e (mem_univ b) ⟨hb, hbv⟩⟩,
    side cb ca (union_comm _ _ |>.trans eq) (inter_comm _ _ |>.trans ei) nb
      ⟨subset_univ _, fun e => e (mem_univ a) ⟨ha, hau⟩⟩, eq, ei⟩

end OMA.Aux_mo_37411

open Set OMA.S_mo_37411 OMA.Aux_mo_37411

theorem OMA.solution : type_of% @OMA.S_mo_37411.main := by
  intro X m c n
  have : Infinite X := PreconnectedSpace.infinite
  let F := properInfiniteConnected X
  constructor
  · by_cases h : ∀ x : X, {x}ᶜ ∈ F
    · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      exact ⟨_, _, h x, h y, by ext; simp; grind⟩
    push Not at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨A, B, ha, hb, hu, _⟩ := (splitPoint x).resolve_left hx
    exact ⟨A, B, ha, hb, hu⟩
  · intro hf
    have fin := (hf.image (fun s => sᶜ)).union
      ((hf.prod hf).image (fun p => p.1 ∩ p.2))
    apply infinite_range_of_injective (singleton_injective (α := X))
    apply fin.subset
    rintro _ ⟨x, rfl⟩
    rcases splitPoint x with hx | ⟨A, B, ha, hb, _, hi⟩
    · exact Or.inl ⟨_, hx, compl_compl _⟩
    · exact Or.inr ⟨(A, B), ⟨ha, hb⟩, hi⟩
