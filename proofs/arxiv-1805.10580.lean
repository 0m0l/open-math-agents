import OMAStatements.S_arxiv_1805_10580
import Mathlib

open OMA.S_arxiv_1805_10580

private lemma fujita_attained {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
    (C : Set V) (K L : V) (φ : V →ₗ[ℝ] ℝ)
    (hCclosed : IsClosed C) (hφnonneg : ∀ x ∈ C, 0 ≤ φ x) (hφL : 0 < φ L)
    (hne : ∃ t : ℝ, K + t • L ∈ C) :
    K + fujita K L C • L ∈ C ∧
    (∀ t : ℝ, t < fujita K L C → K + t • L ∉ C) := by
  let S : Set ℝ := {t : ℝ | K + t • L ∈ C}
  have hSclosed : IsClosed S :=
    hCclosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hSne : S.Nonempty := hne
  have hSbdd : BddBelow S := by
    refine ⟨- φ K / φ L, fun t ht => ?_⟩
    have h0 : 0 ≤ φ (K + t • L) := hφnonneg _ ht
    rw [map_add, map_smul, smul_eq_mul] at h0
    have h1 : -φ K ≤ t * φ L := by linarith
    exact (div_le_iff₀ hφL).mpr h1
  refine ⟨hSclosed.csInf_mem hSne hSbdd, fun t ht hmem => ?_⟩
  exact not_le_of_gt ht (csInf_le hSbdd hmem)

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_10580.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ _ _ C K L φ hC hCclosed hL hφ hφL hne
    have ⟨hmem, hmin⟩ := fujita_attained C K L φ hCclosed hφ hφL hne
    refine ⟨hmem, hmin, ?_, ?_⟩
    · intro hK
      by_contra hle
      push Not at hle
      have hneg : 0 ≤ - fujita K L C := by linarith
      have hKeq : K = (K + fujita K L C • L) + (- fujita K L C) • L := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      exact hK (hKeq ▸ hC.2.2 _ hmem _ (hC.2.1 _ hL _ hneg))
    · intro W _ _ _ _ _ C_W f R ψ hCW _ hfC hR hψ hψL
      have hmemW : (f K + R) + fujita K L C • f L ∈ C_W := by
        have h1 : f (K + fujita K L C • L) ∈ C_W := hfC _ hmem
        rw [map_add, map_smul] at h1
        have heq : (f K + R) + fujita K L C • f L = (f K + fujita K L C • f L) + R := by abel
        rw [heq]
        exact hCW.2.2 _ h1 _ hR
      have hbddW : BddBelow {t : ℝ | (f K + R) + t • f L ∈ C_W} := by
        refine ⟨- ψ (f K + R) / ψ (f L), fun t ht => ?_⟩
        have h0 : 0 ≤ ψ ((f K + R) + t • f L) := hψ _ ht
        rw [map_add, map_smul, smul_eq_mul] at h0
        exact (div_le_iff₀ hψL).mpr (by linarith)
      exact csInf_le hbddW hmemW
  · intro G U _ _ _ _ _ _ H ℓ
    have hle : (fixedSub G (U := U)) ⊓ LinearMap.ker ℓ ≤ (fixedSub H (U := U)) ⊓ LinearMap.ker ℓ := by
      intro u ⟨huG, huℓ⟩
      exact ⟨fun h => huG h.1, huℓ⟩
    exact Submodule.finrank_mono hle
  · intro V _ _ _ _ _ r C φ x U hC hx hφnonneg hU hcut
    intro I Φ F
    have hΦ_app : ∀ y : V, Φ y = ∑ i ∈ I, φ i y := fun y => by
      simp [Φ]
    have hxI : ∀ i ∈ I, φ i x = 0 := fun i hi => (Finset.mem_filter.mp hi).2
    have hxF : x ∈ F := ⟨hx, by rw [hΦ_app]; exact Finset.sum_eq_zero hxI⟩
    have hΦ_nonneg : ∀ y ∈ C, 0 ≤ Φ y := fun y hy => by
      rw [hΦ_app]
      exact Finset.sum_nonneg fun i _ => hφnonneg y hy i
    have hFeq : F = {y ∈ C | ∀ i ∈ I, φ i y = 0} := by
      ext y
      simp only [F, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hΦ0⟩
        refine ⟨hy, fun i hi => ?_⟩
        rw [hΦ_app] at hΦ0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hφnonneg y hy j)).mp hΦ0 i hi
      · rintro ⟨hy, hall⟩
        exact ⟨hy, by rw [hΦ_app]; exact Finset.sum_eq_zero hall⟩
    have hFface : IsFace C F := by
      refine ⟨fun y hy => hy.1, ⟨⟨hC.1, map_zero Φ⟩, ?_, ?_⟩, ?_⟩
      · rintro y ⟨hy, hy0⟩ t ht
        exact ⟨hC.2.1 y hy t ht, by rw [map_smul, hy0, smul_zero]⟩
      · rintro y ⟨hy, hy0⟩ z ⟨hz, hz0⟩
        exact ⟨hC.2.2 y hy z hz, by rw [map_add, hy0, hz0, add_zero]⟩
      · intro y hy z hz t ht0 ht1 hmem
        have hsum : t * Φ y + (1 - t) * Φ z = 0 := by
          have := hmem.2
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
          exact this
        have h1 : 0 ≤ t * Φ y := mul_nonneg ht0.le (hΦ_nonneg y hy)
        have h2 : 0 ≤ (1 - t) * Φ z := mul_nonneg (by linarith) (hΦ_nonneg z hz)
        have hΦy : Φ y = 0 := (mul_eq_zero.mp (by linarith : t * Φ y = 0)).resolve_left ht0.ne'
        have hΦz : Φ z = 0 := (mul_eq_zero.mp (by linarith : (1 - t) * Φ z = 0)).resolve_left (by linarith)
        exact ⟨⟨hy, hΦy⟩, ⟨hz, hΦz⟩⟩
    refine ⟨hxF, hFeq, hΦ_nonneg, hFface, ?_⟩
    intro G hG hxG y hyF
    rw [hFeq] at hyF
    obtain ⟨hyC, hyI⟩ := hyF
    -- For sufficiently small ε > 0, x - ε • (y - x) lies in U and satisfies φ i ≥ 0 for all i
    let g : ℝ → V := fun ε => x + (-ε) • (y - x)
    have hg_cont : Continuous g :=
      continuous_const.add (continuous_neg.smul continuous_const)
    have hg0 : g 0 = x := by simp [g]
    have hpreU : g ⁻¹' U ∈ nhds (0 : ℝ) := hg_cont.continuousAt.preimage_mem_nhds (hg0.symm ▸ hU)
    have hprePos : ∀ i : Fin r, {ε : ℝ | 0 ≤ φ i (g ε)} ∈ nhds (0 : ℝ) := by
      intro i
      by_cases hi : i ∈ I
      · refine Filter.Eventually.of_forall fun ε => ?_
        have hval : φ i (g ε) = 0 := by
          simp [g, map_sub, map_smul, smul_eq_mul, hxI i hi, hyI i hi]
        linarith
      · have hpos : 0 < φ i x := by
          have hne0 : φ i x ≠ 0 := by simpa [I] using hi
          exact lt_of_le_of_ne (hφnonneg x hx i) hne0.symm
        have hcont_i : Continuous (fun ε : ℝ => φ i (g ε)) := by
          have : (fun ε : ℝ => φ i (g ε)) = fun ε => φ i x + (-ε) * (φ i y - φ i x) := by
            funext ε; simp [g, map_add, map_sub, map_smul, smul_eq_mul]
          rw [this]
          fun_prop
        have hmem_i : (fun ε : ℝ => φ i (g ε)) ⁻¹' Set.Ici (0 : ℝ) ∈ nhds (0 : ℝ) :=
          hcont_i.continuousAt.preimage_mem_nhds (by
            have : φ i (g 0) = φ i x := by rw [hg0]
            exact this.symm ▸ Ici_mem_nhds hpos)
        exact hmem_i
    have hall_nhds : (g ⁻¹' U ∩ ⋂ i : Fin r, {ε : ℝ | 0 ≤ φ i (g ε)}) ∈ nhds (0 : ℝ) :=
      Filter.inter_mem hpreU (Filter.iInter_mem.mpr hprePos)
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hall_nhds
    let ε : ℝ := δ / 2
    have hεpos : 0 < ε := by dsimp only [ε]; linarith
    have hεmem : ε ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos]
      dsimp only [ε]; linarith
    have ⟨hgU, hgPos⟩ := hδsub hεmem
    have hgC : g ε ∈ C := (hcut (g ε) hgU).mpr fun i => Set.mem_iInter.mp hgPos i
    let t : ℝ := ε / (1 + ε)
    have ht0 : 0 < t := div_pos hεpos (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : t • y + (1 - t) • g ε = x := by
      have h1 : 1 - t = 1 / (1 + ε) := by
        simp only [t]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
      rw [h1]
      change (ε / (1 + ε)) • y + (1 / (1 + ε)) • (x + (-ε) • (y - x)) = x
      rw [smul_add, smul_smul, smul_sub, sub_eq_add_neg]
      have hc1 : ε / (1 + ε) + (1 / (1 + ε) * (-ε)) = 0 := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
      have hc2 : 1 / (1 + ε) - (1 / (1 + ε) * (-ε)) = 1 := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
      calc (ε / (1 + ε)) • y + ((1 / (1 + ε)) • x + ((1 / (1 + ε) * (-ε)) • y + -((1 / (1 + ε) * (-ε)) • x)))
          = (ε / (1 + ε) + 1 / (1 + ε) * (-ε)) • y + (1 / (1 + ε) - 1 / (1 + ε) * (-ε)) • x := by
            rw [add_smul, sub_smul]; abel
        _ = x := by rw [hc1, hc2, zero_smul, zero_add, one_smul]
    exact (hG.2.2 y hyC (g ε) hgC t ht0 ht1 (hcomb.symm ▸ hxG)).1
