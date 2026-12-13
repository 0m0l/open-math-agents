import OMAStatements.S_arxiv_2609_34307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfin hP
  obtain ⟨s, hs0, hsN⟩ := isFiniteLength_iff_exists_compositionSeries.1 hfin
  obtain ⟨f, hf0, hfeq⟩ := hP
  refine ⟨s, hs0, hsN, ?_⟩
  classical
  have hex : ∃ k, ∃ h : k < s.length + 1, ∃ v ∈ s ⟨k, h⟩, f v ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf0 (LinearMap.ext hc)
    refine ⟨s.length, Nat.lt_succ_self _, v, ?_, hv⟩
    have : s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ := hsN
    rw [this]; exact Submodule.mem_top
  set k0 := Nat.find hex with hk0
  obtain ⟨hk0lt, v, hv, hfv⟩ := Nat.find_spec hex
  have hk0pos : k0 ≠ 0 := by
    intro h0
    have hv' : v ∈ s ⟨0, Nat.succ_pos _⟩ := by
      have : (⟨k0, hk0lt⟩ : Fin (s.length + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      rwa [this] at hv
    have : s ⟨0, Nat.succ_pos _⟩ = ⊥ := hs0
    rw [this, Submodule.mem_bot] at hv'
    rw [hv', map_zero] at hfv
    exact hfv rfl
  have hmin : ∀ w ∈ s ⟨k0 - 1, by omega⟩, f w = 0 := by
    intro w hw
    by_contra hne
    exact Nat.find_min hex (show k0 - 1 < k0 by omega) ⟨by omega, w, hw, hne⟩
  let i : Fin s.length := ⟨k0 - 1, by omega⟩
  have hsucc : i.succ = ⟨k0, hk0lt⟩ := Fin.ext (by simp [i]; omega)
  have hcast : i.castSucc = ⟨k0 - 1, by omega⟩ := Fin.ext (by simp [i])
  refine ⟨i, ?_⟩
  let p := (s i.castSucc).comap (s i.succ).subtype
  let g : (s i.succ) →ₗ[ℂ] ℂ := f.comp ((s i.succ).subtype.restrictScalars ℂ)
  have hker : p.restrictScalars ℂ ≤ LinearMap.ker g := by
    intro x hx
    simp only [Submodule.restrictScalars_mem, p, Submodule.mem_comap] at hx
    rw [hcast] at hx
    exact hmin _ hx
  let f' := ((p.restrictScalars ℂ).liftQ g hker).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ p).symm.toLinearMap
  have hf' : ∀ x : s i.succ, f' (Submodule.Quotient.mk x) = f x := fun x => rfl
  refine ⟨f', ?_, ?_⟩
  · intro h0
    have hv2 : v ∈ s i.succ := by rw [hsucc]; exact hv
    have := hf' ⟨v, hv2⟩
    rw [h0] at this
    exact hfv this.symm
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, hf', hf', Submodule.coe_smul]
      exact hfeq h x
