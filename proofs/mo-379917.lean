import OMAStatements.S_mo_379917
import Mathlib

-- Problem: mo-379917
-- Upstream: https://mathoverflow.net/questions/379917
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_379917
open OMA.S_mo_379917 MulAction Equiv

theorem criterion (G : Type) [Group G] [Finite G] (n : ℕ) :
    HasFaithfulPerm G n ↔
      ∃ (k : ℕ) (H : Fin k → Subgroup G),
        (∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1) ∧
        (∑ i : Fin k, (H i).index) ≤ n := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let := MulAction.compHom (Fin n) f
    let Q := Quotient (orbitRel G (Fin n))
    let := Fintype.ofFinite Q
    let e := (Fintype.equivFin Q).symm
    refine ⟨_, fun i => stabilizer G (e i).out, ?_, ?_⟩
    · intro g hg
      apply hf
      rw [map_one]
      ext a : 1
      change g • a = a
      obtain ⟨i, hi⟩ := e.surjective (Quotient.mk'' a)
      have hr : orbitRel G (Fin n) a (e i).out :=
        Quotient.exact' (hi.symm.trans (Quotient.out_eq' _).symm)
      obtain ⟨x, hx⟩ := orbitRel_apply.mp hr
      change x • (e i).out = a at hx
      have h := hg i x⁻¹
      rw [inv_inv, mem_stabilizer_iff, mul_smul, mul_smul, hx] at h
      simpa [hx] using congrArg (x • ·) h
    · have h := Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G (Fin n))
      rw [Nat.card_fin, Nat.card_sigma] at h
      exact le_of_eq ((e.sum_comp fun q : Q => Nat.card (G ⧸ stabilizer G q.out)).trans h.symm)
  · rintro ⟨k, H, hc, hn⟩
    let X := Σ i, G ⧸ H i
    have hX : Nat.card X ≤ Nat.card (Fin n) := by
      unfold X
      rw [Nat.card_sigma, Nat.card_fin]
      exact hn
    let := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hX
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hX
    refine ⟨(Perm.viaEmbeddingHom e).comp (toPermHom G X),
      (Perm.viaEmbeddingHom_injective e).comp ?_⟩
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro g hg
    apply hc g
    intro i x
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (Sigma.mk i (↑x⁻¹ : G ⧸ H i) : X)
    change (⟨i, ↑(g * x⁻¹)⟩ : X) = ⟨i, ↑x⁻¹⟩ at h
    have hh := QuotientGroup.eq.mp (sigma_mk_injective (β := fun j => G ⧸ H j) (i := i) h.symm)
    simpa [mul_assoc] using hh

theorem maximal {G : Type} [Group G] [Finite G] {H : Subgroup G} (h : H < ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index ≤ H.index := by
  obtain ⟨M, hm, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left h.ne
  exact ⟨M, hm, Subgroup.index_antitone le⟩

end OMA.Aux_mo_379917

open OMA.Aux_mo_379917 OMA.S_mo_379917 Equiv

theorem OMA.solution : type_of% @OMA.S_mo_379917.main := by
  refine ⟨criterion, ?_, ?_, ?_⟩
  · intro G _ _ _ n
    have h : HasFaithfulPerm G n ↔ ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n := by
      rw [criterion]
      constructor
      · rintro ⟨k, H, hc, hn⟩
        have hex : ∃ i, H i ≠ ⊤ := by
          by_contra! hall
          obtain ⟨g, hg⟩ := exists_ne (1 : G)
          exact hg (hc g fun i x => by rw [hall]; trivial)
        obtain ⟨i, hi⟩ := hex
        exact ⟨H i, lt_top_iff_ne_top.mpr hi,
          (Finset.single_le_sum (f := fun j => (H j).index)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn⟩
      · rintro ⟨H, hp, hn⟩
        refine ⟨1, fun _ => H, ?_, by simpa using hn⟩
        intro g hg
        have hmem : g ∈ H.normalCore := hg 0
        have hb := (Subgroup.Normal.eq_bot_or_eq_top (H := H.normalCore) inferInstance).resolve_right
          (ne_of_lt (lt_of_le_of_lt H.normalCore_le hp))
        rwa [hb, Subgroup.mem_bot] at hmem
    refine ⟨h, h.trans ⟨?_, ?_⟩⟩
    · rintro ⟨H, hp, hn⟩
      obtain ⟨M, hm, le⟩ := maximal hp
      exact ⟨M, hm, le.trans hn⟩
    · rintro ⟨M, hm, hn⟩
      exact ⟨M, lt_top_iff_ne_top.mpr hm.1, hn⟩
  · rintro G _ _ _ ⟨a, b, hab⟩ n f hf
    have hn : Nontrivial (Fin n) := by
      by_contra! hs
      exact hab (hf (Subsingleton.elim _ _))
    let s := Perm.sign.comp f
    have ht : s.ker = ⊤ := by
      apply (Subgroup.Normal.eq_bot_or_eq_top (H := s.ker) inferInstance).resolve_left
      intro hb
      exact hab ((MonoidHom.ker_eq_bot_iff s).mp hb (by rw [map_mul, map_mul, mul_comm]))
    have ha : ∀ g, f g ∈ alternatingGroup (Fin n) := by
      intro g
      apply Perm.mem_alternatingGroup.mpr
      exact MonoidHom.mem_ker.mp (show g ∈ s.ker by rw [ht]; trivial)
    have hd := Subgroup.card_dvd_of_injective (f.codRestrict _ ha)
      (fun _ _ h => hf (congrArg Subtype.val h))
    have hd' := Nat.mul_dvd_mul_left 2 hd
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at hd'
    exact ⟨ha, hd', fun _ hp h => hp.dvd_factorial.mp
      (h.trans ((dvd_mul_left _ 2).trans hd'))⟩
  · let C := Multiplicative (ZMod 4)
    have hc : Nat.card C = 4 := by
      change Nat.card (ZMod 4) = 4
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have bound (n : ℕ) (h : HasFaithfulPerm C n) : 4 ∣ n.factorial := by
      obtain ⟨f, hf⟩ := h
      simpa only [hc, Nat.card_perm, Nat.card_fin] using Subgroup.card_dvd_of_injective f hf
    refine ⟨?_, fun h => (by decide : ¬ 4 ∣ Nat.factorial 2) (bound 2 h),
      fun h => (by decide : ¬ 4 ∣ Nat.factorial 3) (bound 3 h), ?_⟩
    · let f : C →* Multiplicative (ZMod 2) :=
        (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
      have hf : Function.Surjective f := ZMod.castHom_surjective (by decide : 2 ∣ 4)
      have hi : f.ker.index = 2 := by
        rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Subgroup.card_top]
        change Nat.card (ZMod 2) = 2
        rw [Nat.card_eq_fintype_card, ZMod.card]
      have hp : f.ker < ⊤ := lt_top_iff_ne_top.mpr fun h => by
        rw [h, Subgroup.index_top] at hi
        contradiction
      obtain ⟨M, hm, le⟩ := maximal hp
      have hl := Subgroup.one_lt_index_of_ne_top hm.1
      exact ⟨M, hm, by omega⟩
    · apply (criterion C 4).mpr
      refine ⟨1, fun _ => ⊥, ?_, by simp only [Subgroup.index_bot, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, le_refl]⟩
      intro g hg
      simpa using hg 0 1
