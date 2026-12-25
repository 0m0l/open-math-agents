import OMAStatements.S_mo_349305

open Module

theorem OMA.solution : type_of% @OMA.S_mo_349305.main := by
  intro A P _ _ s ι _ _ b c
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let F := b.det.compLinearMap (LinearMap.range s).subtype
  have hc : (F c).natAbs = Nat.card (P ⧸ LinearMap.range s) :=
    Submodule.natAbs_det_basis_change b (LinearMap.range s) c
  have hlift : ∀ i, ∃ a, s a = (c i : P) := fun i => (c i).property
  choose w hw using hlift
  have hw' : (b.det (s ∘ w)).natAbs = Nat.card (P ⧸ LinearMap.range s) := by
    rw [show s ∘ w = fun i => (c i : P) from funext hw]
    exact hc
  have hd (v : ι → A) : Nat.card (P ⧸ LinearMap.range s) ∣ (b.det (s ∘ v)).natAbs := by
    let x := s.rangeRestrict ∘ v
    change Nat.card (P ⧸ LinearMap.range s) ∣ (F x).natAbs
    rw [F.eq_smul_basis_det c, AlternatingMap.smul_apply, smul_eq_mul, Int.natAbs_mul, hc]
    exact dvd_mul_right _ _
  refine ⟨⟨w, hw'⟩, fun d => ⟨fun h v => h.trans (hd v), fun h => hw' ▸ h w⟩, ?_⟩
  constructor
  · intro hs
    choose v hv using fun i => hs (b i)
    exact ⟨v, by rw [show s ∘ v = ⇑b from funext hv, b.det_self, Int.natAbs_one]⟩
  · rintro ⟨v, hv⟩
    have h := hd v
    rw [hv] at h
    have := (Nat.card_eq_one_iff_unique.mp (Nat.eq_one_of_dvd_one h)).1
    intro y
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range s)).mp (Subsingleton.elim _ _)
