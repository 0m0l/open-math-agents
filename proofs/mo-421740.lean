import OMAStatements.S_mo_421740
import Mathlib


abbrev M3 := ℕ → ZMod 2
abbrev R3 := TrivSqZeroExt (ZMod 2) M3

theorem h3A (I : Ideal R3) (hI : I ≠ ⊤) : ∀ x ∈ I, x.fst = 0 := by
  intro x hx
  by_contra h
  apply hI
  apply Ideal.eq_top_of_isUnit_mem I hx
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact isUnit_iff_ne_zero.mpr h

theorem h3C (I : Ideal R3) (hfg : I.FG) (h0 : ∀ x ∈ I, x.fst = 0) : (I : Set R3).Finite := by
  obtain ⟨s, rfl⟩ := hfg
  let T := Submodule.span (ZMod 2) (s : Set R3)
  have hT : (T : Set R3).Finite := by
    have : Finite T := Module.finite_of_finite (ZMod 2)
    exact Set.toFinite _
  apply hT.subset
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact T.zero_mem
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | smul r y hy hyT =>
    have hy0 := h0 y hy
    have : r • y = r.fst • y := by
      ext
      · simp [hy0]
      · simp [hy0]
    rw [this]
    exact T.smul_mem _ hyT

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421740.main) := by
  intro H
  have hA : IsArtinianRing R3 := by
    apply H
    intro I hI hfg
    by_cases hall : ∀ n, I n = ⊤
    · exact ⟨0, fun m _ => by rw [hall m, hall 0]⟩
    push Not at hall
    obtain ⟨N, hN⟩ := hall
    have hfin : ∀ m ≥ N, ((I m : Set R3)).Finite := fun m hm =>
      h3C _ (hfg m) (h3A _ (fun h => hN (top_le_iff.mp (h ▸ hI hm))))
    have hex : ∃ k, ∃ m ≥ N, ((I m : Set R3)).ncard = k := ⟨_, N, le_rfl, rfl⟩
    classical
    obtain ⟨m0, hm0, hk⟩ := Nat.find_spec hex
    refine ⟨m0, fun m hm => ?_⟩
    have hsub : (I m : Set R3) ⊆ I m0 := hI hm
    have hle : ((I m0 : Set R3)).ncard ≤ ((I m : Set R3)).ncard := by
      rw [hk]; exact Nat.find_min' hex ⟨m, le_trans hm0 hm, rfl⟩
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hle (hfin m0 hm0))
  let V : Ideal R3 := RingHom.ker (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) M3)
  have hV0 : ∀ x ∈ V, x.fst = 0 := fun x hx => hx
  have hVf := h3C V (IsNoetherian.noetherian V) hV0
  have : (Set.range (TrivSqZeroExt.inr : M3 → R3)).Finite :=
    hVf.subset (by rintro _ ⟨m, rfl⟩; show (TrivSqZeroExt.inr m : R3).fst = 0; simp)
  have hinf : Infinite M3 := inferInstance
  exact hinf.not_finite ((Set.finite_range_iff TrivSqZeroExt.inr_injective).mp this)
