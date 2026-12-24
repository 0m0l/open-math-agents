import OMAStatements.S_mo_336148
import Mathlib

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_336148.main := by
  intro X K L _ _ _ _ _ _ _ i j hi hj di dj
  unfold OMA.S_mo_336148.joint
  set J := closure (range fun x => (i x, j x)) with hJ
  have hJc : IsCompact J := isClosed_closure.isCompact
  have mem : ∀ x, (i x, j x) ∈ J := fun x => subset_closure ⟨x, rfl⟩
  constructor
  · rintro ⟨f, ⟨hf, _, he⟩, _⟩ k a b ha hb
    have : J ⊆ {p : K × L | f p.1 = p.2} := by
      apply closure_minimal
      · rintro _ ⟨x, rfl⟩
        exact he x
      · exact isClosed_eq (hf.comp continuous_fst) continuous_snd
    exact (this ha).symm.trans (this hb)
  · intro h
    have h1 : ∀ k, ∃ a, (k, a) ∈ J := by
      intro k
      have hc : IsClosed (Prod.fst '' J) := (hJc.image continuous_fst).isClosed
      have : closure (range i) ⊆ Prod.fst '' J := by
        apply closure_minimal _ hc
        rintro _ ⟨x, rfl⟩
        exact ⟨_, mem x, rfl⟩
      obtain ⟨p, hp, rfl⟩ := this (di k)
      exact ⟨p.2, hp⟩
    have h2 : ∀ l, ∃ k, (k, l) ∈ J := by
      intro l
      have hc : IsClosed (Prod.snd '' J) := (hJc.image continuous_snd).isClosed
      have : closure (range j) ⊆ Prod.snd '' J := by
        apply closure_minimal _ hc
        rintro _ ⟨x, rfl⟩
        exact ⟨_, mem x, rfl⟩
      obtain ⟨p, hp, rfl⟩ := this (dj l)
      exact ⟨p.1, hp⟩
    choose f hf using h1
    have he : ∀ x, f (i x) = j x := fun x => h _ _ _ (hf _) (mem x)
    have hcont : Continuous f := by
      rw [continuous_iff_isClosed]
      intro C hC
      have : f ⁻¹' C = Prod.fst '' (J ∩ Prod.snd ⁻¹' C) := by
        ext k
        constructor
        · intro hk
          exact ⟨(k, f k), ⟨hf k, hk⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
          have : f p.1 = p.2 := h _ _ _ (hf _) hp
          show f p.1 ∈ C
          rw [this]; exact hpC
      rw [this]
      exact ((hJc.inter_right (hC.preimage continuous_snd)).image continuous_fst).isClosed
    refine ⟨f, ⟨hcont, ?_, he⟩, ?_⟩
    · intro l
      obtain ⟨k, hk⟩ := h2 l
      exact ⟨k, h _ _ _ (hf k) hk⟩
    · rintro g ⟨hg, _, hge⟩
      exact di.equalizer hg hcont (funext fun x => (hge x).trans (he x).symm)
