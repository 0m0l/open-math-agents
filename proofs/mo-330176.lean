import OMAStatements.S_mo_330176

open OMA.S_mo_330176
open Set

namespace OMA.P_mo_330176

theorem infinite_between (A : Type) [CommRing A] [IsNoetherianRing A]
    (x y z : PrimeSpectrum A) (hxy : x ⤳ y) (hyz : y ⤳ z)
    (hne : x ≠ y) (hne' : y ≠ z) :
    {w : PrimeSpectrum A | x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z}.Infinite := by
  classical
  have h₁ : x < y := lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr hxy) hne
  have h₂ : y < z := lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr hyz) hne'
  let S := {w : PrimeSpectrum A | x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z}
  change S.Infinite
  intro hfin
  have hc : (z.asIdeal : Set A) ⊆ ⋃ w ∈ S, (w.asIdeal : Set A) := by
    intro a ha
    obtain ⟨w, hw, hxw, hwz⟩ := PrimeSpectrum.exist_mem_one_of_mem_two h₁ h₂ ha
    refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨?_, hw⟩⟩
    exact ⟨(PrimeSpectrum.le_iff_specializes _ _).mp hxw.le,
      (PrimeSpectrum.le_iff_specializes _ _).mp hwz.le, hxw.ne.symm, hwz.ne⟩
  obtain ⟨w, hw, hzw⟩ :=
    (Ideal.subset_union_prime_finite hfin (f := fun w : PrimeSpectrum A => w.asIdeal)
      x x (fun i _ _ _ => i.isPrime)).mp hc
  have hwz : w ≤ z := (PrimeSpectrum.le_iff_specializes _ _).mpr hw.2.1
  have hzw' : z ≤ w := hzw
  exact hw.2.2.2 (le_antisymm hwz hzw')

end OMA.P_mo_330176

open OMA.P_mo_330176

theorem OMA.solution : type_of% @OMA.S_mo_330176.main := by
  classical
  refine ⟨infinite_between, ?_⟩
  letI : TopologicalSpace (Fin 3) := Topology.upperSet (Fin 3)
  letI : T0Space (Fin 3) := by
    constructor
    intro a b h
    rw [inseparable_iff_specializes_and, Topology.IsUpperSet.specializes_iff_le,
      Topology.IsUpperSet.specializes_iff_le] at h
    exact le_antisymm h.2 h.1
  letI : QuasiSober (Fin 3) := by
    constructor
    intro S hir hcl
    obtain ⟨a, ha⟩ := S.toFinite.exists_maximal hir.nonempty
    refine ⟨a, ?_⟩
    rw [isGenericPoint_def, Topology.IsUpperSet.closure_singleton]
    apply Set.Subset.antisymm
    · intro b hb
      exact (Topology.IsUpperSet.isClosed_iff_isLower.mp hcl) hb ha.1
    · intro b hb
      exact ha.le hb
  letI : SpectralSpace (Fin 3) := {}
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro A _ _
  constructor
  intro e
  letI : Finite (PrimeSpectrum A) := Finite.of_injective e e.injective
  have hxy : (2 : Fin 3) ⤳ 1 := Topology.IsUpperSet.specializes_iff_le.mpr (by decide)
  have hyz : (1 : Fin 3) ⤳ 0 := Topology.IsUpperSet.specializes_iff_le.mpr (by decide)
  have h := infinite_between A (e.symm 2) (e.symm 1) (e.symm 0)
    (hxy.map e.symm.continuous) (hyz.map e.symm.continuous)
    (fun he => (by decide : (2 : Fin 3) ≠ 1) (e.symm.injective he))
    (fun he => (by decide : (1 : Fin 3) ≠ 0) (e.symm.injective he))
  exact h (Set.toFinite _)
