import OMAStatements.S_mo_256412
import Mathlib.RingTheory.PrincipalIdealDomain

open Polynomial OMA.S_mo_256412

/-- The images of the filtration slices intersected with a fixed target slice form
an ascending chain in that target slice. -/
private theorem uniformLift (K M : Type) [Ring K] [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (hmono : Monotone F) (hexh : ∀ x : M, ∃ i, x ∈ F i)
    (hnoeth : ∀ i, IsNoetherian K (F i)) (φ : M →ₗ[K] M) (i : ℕ) :
    ∃ j, ∀ m ∈ F i, (∃ x, φ x = m) → ∃ x ∈ F j, φ x = m := by
  let G : ℕ →o Submodule K (F i) :=
    ⟨fun n => ((F n).map φ).comap (F i).subtype,
      fun _ _ h => Submodule.comap_mono (Submodule.map_mono (hmono h))⟩
  obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.mpr (hnoeth i) G
  refine ⟨j, ?_⟩
  rintro m hm ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := hexh x
  have hx : (⟨φ x, hm⟩ : F i) ∈ G (max j n) :=
    ⟨x, hmono (le_max_right j n) hn, rfl⟩
  rw [← hj _ (le_max_left j n)] at hx
  exact hx

/-- Bound the outer degree and the inner degree of the outer constant coefficient. -/
private def planeFiltration (n : ℕ) : Submodule ℚ PlaneRing where
  carrier := {p | p.natDegree ≤ n ∧ (p.coeff 0).natDegree ≤ n}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp, hp₀⟩ ⟨hq, hq₀⟩
    exact ⟨natDegree_add_le_of_degree_le hp hq,
      coeff_add p q 0 ▸ natDegree_add_le_of_degree_le hp₀ hq₀⟩
  smul_mem' := by
    rintro a p ⟨hp, hp₀⟩
    exact ⟨(natDegree_smul_le a p).trans hp,
      coeff_smul a p 0 ▸ (natDegree_smul_le a (p.coeff 0)).trans hp₀⟩

private theorem mem_planeFiltration {n : ℕ} {p : PlaneRing} :
    p ∈ planeFiltration n ↔ p.natDegree ≤ n ∧ (p.coeff 0).natDegree ≤ n := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  refine ⟨uniformLift, inferInstance, inferInstance, planeFiltration, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij p hp
    obtain ⟨hp, hp₀⟩ := mem_planeFiltration.mp hp
    exact mem_planeFiltration.mpr ⟨hp.trans hij, hp₀.trans hij⟩
  · intro p
    exact ⟨max p.natDegree (p.coeff 0).natDegree,
      mem_planeFiltration.mpr ⟨le_max_left _ _, le_max_right _ _⟩⟩
  · intro p
    rw [mem_planeFiltration]
    constructor
    · rintro ⟨hp, hp₀⟩
      exact ⟨(p.coeff 0).coeff 0,
        (eq_C_of_natDegree_le_zero hp).trans (congrArg C (eq_C_of_natDegree_le_zero hp₀))⟩
    · rintro ⟨c, rfl⟩
      simp
  · intro i j p hp q hq
    obtain ⟨hp, hp₀⟩ := mem_planeFiltration.mp hp
    obtain ⟨hq, hq₀⟩ := mem_planeFiltration.mp hq
    exact mem_planeFiltration.mpr ⟨natDegree_mul_le_of_le hp hq,
      mul_coeff_zero p q ▸ natDegree_mul_le_of_le hp₀ hq₀⟩
  · intro j
    let p : PlaneRing := C ((X : Polynomial ℚ) ^ (j + 1))
    refine ⟨X * p, mem_planeFiltration.mpr ⟨?_, ?_⟩, ⟨p, rfl⟩, ?_⟩
    · exact natDegree_mul_le_of_le natDegree_X_le (show p.natDegree ≤ 0 by simp [p])
    · simp
    · intro q hq heq
      have hqp : q = p := mul_left_cancel₀ X_ne_zero heq
      have hp₀ := (mem_planeFiltration.mp (hqp ▸ hq)).2
      have : j + 1 ≤ j := by simpa only [p, coeff_C_zero, natDegree_X_pow] using hp₀
      exact (Nat.not_succ_le_self j) this
