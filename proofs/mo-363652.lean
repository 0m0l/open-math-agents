import OMAStatements.S_mo_363652
import Mathlib

open CategoryTheory Limits Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_363652.main := by
  intro C _ _ _ _ _ _ k _ H _ P hP X hX
  have key : ∀ (n : ℕ) (X : C), OMA.S_mo_363652.Cells P n X →
      FiniteDimensional k (H.obj X) ∧ Module.finrank k (H.obj X) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro X h
      have hz : IsZero (H.obj X) := H.map_isZero h
      have : Subsingleton (H.obj X) := ModuleCat.subsingleton_of_isZero hz
      exact ⟨inferInstance, le_of_eq (Module.finrank_zero_of_subsingleton)⟩
    | succ n ih =>
      rintro X ⟨A, B, f, g, h, hT, hA, hB⟩
      obtain ⟨hBf, hBd⟩ := ih B hB
      obtain ⟨hAf, hAd⟩ := hP A hA
      have ex := (H.map_distinguished_exact _ (rot_of_distTriang _ hT)).moduleCat_range_eq_ker
      change LinearMap.range (H.map g).hom = LinearMap.ker (H.map h).hom at ex
      have h1 : FiniteDimensional k (LinearMap.ker (H.map h).hom) := by
        rw [← ex]; infer_instance
      have h2 : FiniteDimensional k (LinearMap.range (H.map h).hom) := inferInstance
      have hfin : FiniteDimensional k (H.obj X) := by
        have : Module.Finite k (H.obj X ⧸ LinearMap.ker (H.map h).hom) :=
          Module.Finite.equiv (H.map h).hom.quotKerEquivRange.symm
        exact Module.Finite.of_submodule_quotient (LinearMap.ker (H.map h).hom)
      refine ⟨hfin, ?_⟩
      have r := LinearMap.finrank_range_add_finrank_ker (H.map h).hom
      have a1 : Module.finrank k (LinearMap.ker (H.map h).hom) ≤ n := by
        rw [← ex]; exact le_trans (LinearMap.finrank_range_le _) hBd
      have a2 : Module.finrank k (LinearMap.range (H.map h).hom) ≤ 1 :=
        le_trans (Submodule.finrank_le _) hAd
      omega
  have hex : ∃ n, OMA.S_mo_363652.Cells P n X := by
    by_contra hc
    push Not at hc
    have : OMA.S_mo_363652.numcells P X = ⊤ := by
      simp [OMA.S_mo_363652.numcells, hc]
    rw [this] at hX
    exact lt_irrefl _ hX
  obtain ⟨n, hn⟩ := hex
  refine ⟨(key n X hn).1, ?_⟩
  unfold OMA.S_mo_363652.numcells
  exact le_iInf₂ fun m hm => by exact_mod_cast (key m X hm).2
