import OMAStatements.S_mo_326711
import Mathlib

namespace OMA.P326711

open OMA.S_mo_326711

universe u v

theorem stab_eq {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) :
    commonStabilizer H x = MulAction.stabilizer G (tuplePoint H x) := by
  ext g
  simp only [commonStabilizer, Subgroup.mem_iInf, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    funext i
    have hi := h i
    show (g • (QuotientGroup.mk (x i) : G ⧸ H i)) = QuotientGroup.mk (x i)
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have : (MulAut.conj (x i)).symm.toMonoidHom g = (x i)⁻¹ * g * x i := by
      simp [MulAut.conj_symm_apply]
    rw [this] at hi
    have := (H i).inv_mem hi
    simpa [mul_assoc] using this
  · intro h i
    have hi := congrFun h i
    change (g • (QuotientGroup.mk (x i) : G ⧸ H i)) = QuotientGroup.mk (x i) at hi
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hi
    have : (MulAut.conj (x i)).symm.toMonoidHom g = (x i)⁻¹ * g * x i := by
      simp [MulAut.conj_symm_apply]
    rw [this]
    have := (H i).inv_mem hi
    simpa [mul_assoc] using this

noncomputable def eMap {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) :
    (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)) :=
  (Subgroup.quotientEquivOfEq (stab_eq H x)).trans
    (MulAction.orbitEquivQuotientStabilizer G (tuplePoint H x)).symm

theorem eMap_mk {G : Type u} [Group G] {ι : Type v} (H : ι → Subgroup G) (x : ι → G) (g : G) :
    (eMap H x (QuotientGroup.mk g)).val = g • tuplePoint H x := by
  unfold eMap
  rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  first
    | exact MulAction.orbitEquivQuotientStabilizer_symm_apply G (tuplePoint H x) g
    | rfl

theorem part1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : Type v) (H : ι → Subgroup G) (x : ι → G) :
    ∃ e : (G ⧸ commonStabilizer H x) ≃ ↥(MulAction.orbit G (tuplePoint H x)),
      Continuous e ∧
      (∀ (g : G) (i : ι), (e (QuotientGroup.mk g)).val i = QuotientGroup.mk (g * x i)) ∧
      ∀ (g : G) (z : G ⧸ commonStabilizer H x), (e (g • z)).val = g • (e z).val := by
  refine ⟨eMap H x, ?_, ?_, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk (commonStabilizer H x)).continuous_iff.2
    apply continuous_induced_rng.2
    have : (fun g : G => ((eMap H x (QuotientGroup.mk g)).val : ∀ i, G ⧸ H i)) =
        fun g i => (QuotientGroup.mk (g * x i) : G ⧸ H i) := by
      funext g i
      rw [eMap_mk]
      rfl
    show Continuous (fun g : G => ((eMap H x (QuotientGroup.mk g)).val : ∀ i, G ⧸ H i))
    rw [this]
    exact continuous_pi fun i => continuous_quot_mk.comp (continuous_id.mul continuous_const)
  · intro g i
    rw [eMap_mk]
    rfl
  · intro g z
    induction z using QuotientGroup.induction_on with | _ h => ?_
    rw [MulAction.Quotient.smul_mk, eMap_mk, eMap_mk, smul_eq_mul, mul_smul]

theorem part2 (G : Type u) [Group G] (H K : Subgroup G) :
    (∀ y : (G ⧸ H) × (G ⧸ K), y ∈ MulAction.orbit G (identityPair H K)) ↔
      ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  constructor
  · intro hy g
    obtain ⟨t, ht⟩ := hy ((QuotientGroup.mk 1 : G ⧸ H), (QuotientGroup.mk g : G ⧸ K))
    simp only [identityPair, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      Prod.mk.injEq] at ht
    obtain ⟨h1, h2⟩ := ht
    rw [QuotientGroup.eq] at h1 h2
    refine ⟨t, by simpa using h1, t⁻¹ * g, h2, by group⟩
  · intro hg y
    obtain ⟨a, b⟩ := y
    induction a using QuotientGroup.induction_on with | _ a => ?_
    induction b using QuotientGroup.induction_on with | _ b => ?_
    obtain ⟨h, hh, k, hk, hhk⟩ := hg (a⁻¹ * b)
    refine ⟨a * h, ?_⟩
    simp only [identityPair, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [QuotientGroup.eq]
      simpa [mul_assoc] using H.inv_mem hh
    · rw [QuotientGroup.eq]
      have : (a * h)⁻¹ * b = k := by
        calc (a * h)⁻¹ * b = h⁻¹ * (a⁻¹ * b) := by group
          _ = h⁻¹ * (h * k) := by rw [hhk]
          _ = k := by group
      rw [this]; exact hk

end OMA.P326711

theorem OMA.solution : type_of% @OMA.S_mo_326711.main :=
  ⟨fun G _ _ _ ι H x => OMA.P326711.part1 G ι H x, fun G _ H K => OMA.P326711.part2 G H K⟩
