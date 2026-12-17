import OMAStatements.S_mo_179701

/-!
# Disproof of mo-179701

Source: https://mathoverflow.net/questions/179701
Credit: @kent234535

Counterexample on the compact convex right triangular prism
`Ω = {p : ℝ³ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ π ∧ 0 ≤ p 2 ∧ p 2 ≤ π}`,
with `ω = √3`,
`E(x, y, z) = (cos x * sin y * sin z, -sin x * cos y * sin z, 0)`, and
`B(x, y, z) = (-i / √3) * (sin x * cos y * cos z, cos x * sin y * cos z, -2 * cos x * cos y * sin z)`.
All Maxwell and Helmholtz equations hold everywhere on `ℝ³`, `n × E = 0` and `n · B = 0` hold
on all five faces of `∂Ω` away from the 1-skeleton edges `S`, and the 0-th component of
`∫_Ω (E × B*) dV` has strictly positive imaginary part `π² / (16 √3) > 0`.
-/

namespace OMA.P_mo_179701

open OMA.S_mo_179701

section

open MeasureTheory

def Ω₀ : Set R3 :=
  {p : R3 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ Real.pi ∧ 0 ≤ p 2 ∧ p 2 ≤ Real.pi}

def intΩ₀ : Set R3 :=
  {p : R3 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < Real.pi}

lemma isClosed_Ω₀ : IsClosed Ω₀ := by
  refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 0)) ?_
  refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 1)) ?_
  refine IsClosed.inter (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const) ?_
  exact IsClosed.inter (isClosed_le continuous_const (continuous_apply 2))
    (isClosed_le (continuous_apply 2) continuous_const)

lemma isCompact_Ω₀ : IsCompact Ω₀ := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)))
    isClosed_Ω₀ ?_
  intro p hp i _
  rcases hp with ⟨h0, h1, h01, h2, h2p⟩
  fin_cases i <;> dsimp
  · exact ⟨h0, by linarith⟩
  · exact ⟨h1, by linarith⟩
  · exact ⟨h2, h2p⟩

lemma isOpen_intΩ₀ : IsOpen intΩ₀ := by
  refine IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0)) ?_
  refine IsOpen.inter (isOpen_lt continuous_const (continuous_apply 1)) ?_
  refine IsOpen.inter (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const) ?_
  exact IsOpen.inter (isOpen_lt continuous_const (continuous_apply 2))
    (isOpen_lt (continuous_apply 2) continuous_const)

lemma intΩ₀_subset_Ω₀ : intΩ₀ ⊆ Ω₀ := by
  rintro p ⟨h0, h1, h01, h2, h2p⟩
  exact ⟨h0.le, h1.le, h01.le, h2.le, h2p.le⟩

lemma interior_Ω₀_eq : interior Ω₀ = intΩ₀ := by
  apply subset_antisymm
  · intro p hp
    have hpΩ : p ∈ Ω₀ := interior_subset hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    rcases hp with ⟨ε, hε, hball⟩
    have hmem : ∀ q : R3, (∀ i : Fin 3, |q i - p i| < ε) → q ∈ Ω₀ := by
      intro q hq
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      simpa [Real.dist_eq] using hq i
    have h0 : 0 < p 0 := by
      by_contra hle
      have hp0 : p 0 = 0 := le_antisymm (not_lt.mp hle) hpΩ.1
      have hq := hmem (Function.update p 0 (-(ε / 2))) (fun i => by
        fin_cases i <;> dsimp
        · simp [Function.update, hp0, abs_of_pos (half_pos hε)]; linarith
        · simp [Function.update, hε]
        · simp [Function.update, hε])
      have h0q := hq.1
      simp [Function.update] at h0q
      linarith
    have h1 : 0 < p 1 := by
      by_contra hle
      have hp1 : p 1 = 0 := le_antisymm (not_lt.mp hle) hpΩ.2.1
      have hq := hmem (Function.update p 1 (-(ε / 2))) (fun i => by
        fin_cases i <;> dsimp
        · simp [Function.update, hε]
        · simp [Function.update, hp1, abs_of_pos (half_pos hε)]; linarith
        · simp [Function.update, hε])
      have h1q := hq.2.1
      simp [Function.update] at h1q
      linarith
    have h01 : p 0 + p 1 < Real.pi := by
      by_contra hle
      have hp01 : p 0 + p 1 = Real.pi := le_antisymm hpΩ.2.2.1 (not_lt.mp hle)
      have hq := hmem (Function.update p 0 (p 0 + ε / 2)) (fun i => by
        fin_cases i <;> dsimp
        · simp [Function.update, abs_of_pos (half_pos hε)]; linarith
        · simp [Function.update, hε]
        · simp [Function.update, hε])
      have h01q := hq.2.2.1
      simp [Function.update] at h01q
      linarith
    have h2 : 0 < p 2 := by
      by_contra hle
      have hp2 : p 2 = 0 := le_antisymm (not_lt.mp hle) hpΩ.2.2.2.1
      have hq := hmem (Function.update p 2 (-(ε / 2))) (fun i => by
        fin_cases i <;> dsimp
        · simp [Function.update, hε]
        · simp [Function.update, hε]
        · simp [Function.update, hp2, abs_of_pos (half_pos hε)]; linarith)
      have h2q := hq.2.2.2.1
      simp [Function.update] at h2q
      linarith
    have h2p : p 2 < Real.pi := by
      by_contra hle
      have hp2 : p 2 = Real.pi := le_antisymm hpΩ.2.2.2.2 (not_lt.mp hle)
      have hq := hmem (Function.update p 2 (p 2 + ε / 2)) (fun i => by
        fin_cases i <;> dsimp
        · simp [Function.update, hε]
        · simp [Function.update, hε]
        · simp [Function.update, abs_of_pos (half_pos hε)]; linarith)
      have h2pq := hq.2.2.2.2
      simp [Function.update] at h2pq
      linarith
    exact ⟨h0, h1, h01, h2, h2p⟩
  · exact interior_maximal intΩ₀_subset_Ω₀ isOpen_intΩ₀

noncomputable def center₀ : R3 := ![Real.pi / 4, Real.pi / 4, Real.pi / 2]

lemma center₀_mem_intΩ₀ : center₀ ∈ intΩ₀ := by
  simp only [intΩ₀, Set.mem_setOf_eq, center₀]
  have hpi := Real.pi_pos
  exact ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩

lemma intΩ₀_nonempty : (interior Ω₀).Nonempty := by
  rw [interior_Ω₀_eq]
  exact ⟨center₀, center₀_mem_intΩ₀⟩

lemma Ω₀_eq_closure_interior : Ω₀ = closure (interior Ω₀) := by
  apply subset_antisymm
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := min (1 / 2) (ε / (2 * (‖p - center₀‖ + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let q : R3 := (1 - r) • p + r • center₀
    refine ⟨q, ?_, ?_⟩
    · rw [interior_Ω₀_eq]
      rcases hp with ⟨h0, h1, h01, h2, h2p⟩
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change 0 < (1 - r) * p 0 + r * (Real.pi / 4)
        nlinarith [Real.pi_pos]
      · change 0 < (1 - r) * p 1 + r * (Real.pi / 4)
        nlinarith [Real.pi_pos]
      · change ((1 - r) * p 0 + r * (Real.pi / 4)) + ((1 - r) * p 1 + r * (Real.pi / 4)) < Real.pi
        nlinarith [Real.pi_pos]
      · change 0 < (1 - r) * p 2 + r * (Real.pi / 2)
        nlinarith [Real.pi_pos]
      · change (1 - r) * p 2 + r * (Real.pi / 2) < Real.pi
        nlinarith [Real.pi_pos]
    · have hdist : dist p q = r * ‖p - center₀‖ := by
        have hsub : p - q = r • (p - center₀) := by
          ext i
          simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
      rw [hdist]
      have hle : r ≤ ε / (2 * (‖p - center₀‖ + 1)) := min_le_right _ _
      calc r * ‖p - center₀‖
          ≤ (ε / (2 * (‖p - center₀‖ + 1))) * ‖p - center₀‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < ε := by
            have hpos : 0 < ‖p - center₀‖ + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith
  · exact isClosed_Ω₀.closure_subset_iff.mpr interior_subset

lemma convex_Ω₀ : Convex ℝ Ω₀ := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx01, hx2, hx2p⟩
  rcases hy with ⟨hy0, hy1, hy01, hy2, hy2p⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  · change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ Real.pi
    nlinarith
  · exact add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)
  · change a * x 2 + b * y 2 ≤ Real.pi
    nlinarith

lemma simplyConnected_Ω₀ : SimplyConnectedSpace Ω₀ := by
  have : ContractibleSpace Ω₀ := convex_Ω₀.contractibleSpace ⟨center₀, intΩ₀_subset_Ω₀ center₀_mem_intΩ₀⟩
  infer_instance

def facePred (k : Fin 5) (x : R3) : Prop :=
  match k with
  | 0 => x 0 = 0
  | 1 => x 1 = 0
  | 2 => x 0 + x 1 = Real.pi
  | 3 => x 2 = 0
  | 4 => x 2 = Real.pi

lemma isClosed_facePred (k : Fin 5) : IsClosed {x : R3 | facePred k x} := by
  fin_cases k
  · exact isClosed_eq (continuous_apply 0) continuous_const
  · exact isClosed_eq (continuous_apply 1) continuous_const
  · exact isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  · exact isClosed_eq (continuous_apply 2) continuous_const
  · exact isClosed_eq (continuous_apply 2) continuous_const

def S₀ : Set R3 :=
  {x ∈ Ω₀ | ∃ (i j : Fin 5), i ≠ j ∧ facePred i x ∧ facePred j x}

lemma S₀_subset_frontier : S₀ ⊆ frontier Ω₀ := by
  rintro x ⟨hx, i, j, hij, hi, hj⟩
  rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
  refine ⟨hx, ?_⟩
  intro ⟨h0, h1, h01, h2, h2p⟩
  fin_cases i
  · exact h0.ne' hi
  · exact h1.ne' hi
  · exact h01.ne hi
  · exact h2.ne' hi
  · exact h2p.ne hi

lemma isClosed_S₀ : IsClosed S₀ := by
  have heq : S₀ = Ω₀ ∩ ⋃ (i : Fin 5) (j : Fin 5),
      if i ≠ j then {x : R3 | facePred i x} ∩ {x : R3 | facePred j x} else ∅ := by
    ext x
    simp [S₀, Set.mem_iUnion]
  rw [heq]
  refine isClosed_Ω₀.inter (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_)
  split_ifs
  · exact (isClosed_facePred i).inter (isClosed_facePred j)
  · exact isClosed_empty

noncomputable def faceCenter (k : Fin 5) : R3 :=
  match k with
  | 0 => ![0, Real.pi / 2, Real.pi / 2]
  | 1 => ![Real.pi / 2, 0, Real.pi / 2]
  | 2 => ![Real.pi / 2, Real.pi / 2, Real.pi / 2]
  | 3 => ![Real.pi / 4, Real.pi / 4, 0]
  | 4 => ![Real.pi / 4, Real.pi / 4, Real.pi]

lemma faceCenter_mem_smooth (k : Fin 5) : faceCenter k ∈ frontier Ω₀ \ S₀ := by
  have hpi := Real.pi_pos
  fin_cases k <;> dsimp
  · refine ⟨?_, ?_⟩
    · rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
      simp only [Ω₀, intΩ₀, Set.mem_diff, Set.mem_setOf_eq, faceCenter]
      exact ⟨⟨by simp, by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, by simp⟩
    · rintro ⟨_, i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [facePred, faceCenter] <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
      simp only [Ω₀, intΩ₀, Set.mem_diff, Set.mem_setOf_eq, faceCenter]
      exact ⟨⟨by simp; linarith, by simp, by simp; linarith, by simp; linarith, by simp; linarith⟩, by simp⟩
    · rintro ⟨_, i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [facePred, faceCenter] <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
      simp only [Ω₀, intΩ₀, Set.mem_diff, Set.mem_setOf_eq, faceCenter]
      exact ⟨⟨by simp; linarith, by simp; linarith, by simp, by simp; linarith, by simp; linarith⟩, by simp⟩
    · rintro ⟨_, i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [facePred, faceCenter] <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
      simp only [Ω₀, intΩ₀, Set.mem_diff, Set.mem_setOf_eq, faceCenter]
      exact ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp, by simp; linarith⟩, by simp⟩
    · rintro ⟨_, i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [facePred, faceCenter] <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
      simp only [Ω₀, intΩ₀, Set.mem_diff, Set.mem_setOf_eq, faceCenter]
      exact ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith, by simp⟩, by simp⟩
    · rintro ⟨_, i, j, hij, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all [facePred, faceCenter] <;> linarith

lemma dense_smooth_frontier : Dense {x : frontier Ω₀ | (x : R3) ∉ S₀} := by
  rw [dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  have hx' := hx
  rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq] at hx'
  rcases hx' with ⟨hxΩ, hxnot⟩
  have hface : ∃ k : Fin 5, facePred k x := by
    by_contra! hnone
    apply hxnot
    rcases hxΩ with ⟨h0, h1, h01, h2, h2p⟩
    refine ⟨lt_of_le_of_ne h0 (Ne.symm (hnone 0)),
      lt_of_le_of_ne h1 (Ne.symm (hnone 1)),
      lt_of_le_of_ne h01 (hnone 2),
      lt_of_le_of_ne h2 (Ne.symm (hnone 3)),
      lt_of_le_of_ne h2p (hnone 4)⟩
  rcases hface with ⟨k, hk⟩
  let c : R3 := faceCenter k
  let r : ℝ := min (1 / 2) (ε / (2 * (‖x - c‖ + 1)))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
  let y : R3 := (1 - r) • x + r • c
  have hc_mem := (faceCenter_mem_smooth k).1
  have hcΩ : c ∈ Ω₀ := (isClosed_Ω₀.frontier_eq ▸ hc_mem).1
  have hyΩ : y ∈ Ω₀ := convex_Ω₀ hxΩ hcΩ h1r.le hr_pos.le (sub_add_cancel 1 r)
  have hpi := Real.pi_pos
  have hy_face : facePred k y := by
    have hc_face : facePred k c := by
      fin_cases k <;> simp [facePred, c, faceCenter] <;> ring
    fin_cases k <;> dsimp [facePred] at hk hc_face ⊢ <;>
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
  have hy_front : y ∈ frontier Ω₀ := by
    rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq]
    refine ⟨hyΩ, ?_⟩
    intro ⟨h0, h1, h01, h2, h2p⟩
    fin_cases k <;> dsimp [facePred] at hy_face <;> linarith
  have hy_notS : y ∉ S₀ := by
    rintro ⟨_, i, j, hij, hi, hj⟩
    have hnot_other : ∀ m : Fin 5, m ≠ k → ¬ facePred m y := by
      intro m hmk hm
      have hc_strict : ¬ facePred m c := by
        have hcm := (faceCenter_mem_smooth k).2
        intro hmc
        apply hcm
        refine ⟨hcΩ, m, k, hmk, hmc, ?_⟩
        fin_cases k <;> simp [facePred, faceCenter] <;> ring
      rcases hxΩ with ⟨hx0, hx1, hx01, hx2, hx2p⟩
      rcases hcΩ with ⟨hc0, hc1, hc01, hc2, hc2p⟩
      fin_cases m <;> dsimp only [facePred, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm hc_strict ⊢
      · have hclt : 0 < c 0 := lt_of_le_of_ne hc0 (Ne.symm hc_strict); nlinarith
      · have hclt : 0 < c 1 := lt_of_le_of_ne hc1 (Ne.symm hc_strict); nlinarith
      · have hclt : c 0 + c 1 < Real.pi := lt_of_le_of_ne hc01 hc_strict; nlinarith
      · have hclt : 0 < c 2 := lt_of_le_of_ne hc2 (Ne.symm hc_strict); nlinarith
      · have hclt : c 2 < Real.pi := lt_of_le_of_ne hc2p hc_strict; nlinarith
    rcases ne_or_eq i k with hik | rfl
    · exact hnot_other i hik hi
    · exact hnot_other j hij.symm hj
  refine ⟨⟨y, hy_front⟩, hy_notS, ?_⟩
  change dist x y < ε
  have hsub : x - y = r • (x - c) := by
    ext i
    simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hle : r ≤ ε / (2 * (‖x - c‖ + 1)) := min_le_right _ _
  calc r * ‖x - c‖
      ≤ (ε / (2 * (‖x - c‖ + 1))) * ‖x - c‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < ε := by
        have hpos : 0 < ‖x - c‖ + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

noncomputable def n₀ (x : R3) : R3 :=
  if x 0 = 0 then ![1, 0, 0]
  else if x 1 = 0 then ![0, 1, 0]
  else if x 0 + x 1 = Real.pi then ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2), 0]
  else if x 2 = 0 then ![0, 0, 1]
  else ![0, 0, -1]

lemma partDeriv_linear (a₀ a₁ a₂ b : ℝ) (x : R3) (i : Fin 3) :
    partDeriv i (fun y : R3 => a₀ * y 0 + a₁ * y 1 + a₂ * y 2 + b) x = ![a₀, a₁, a₂] i := by
  let L : R3 →L[ℝ] ℝ :=
    a₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    a₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
    a₂ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hf : HasFDerivAt (fun y : R3 => a₀ * y 0 + a₁ * y 1 + a₂ * y 2 + b) L x := by
    have hL : (fun y : R3 => a₀ * y 0 + a₁ * y 1 + a₂ * y 2 + b) = fun y => L y + b := by
      ext y; simp [L, smul_eq_mul]
    rw [hL]
    exact L.hasFDerivAt.add_const b
  rw [partDeriv, hf.fderiv]
  fin_cases i <;> simp [L, Pi.single, Function.update]

lemma contDiff_linear (a₀ a₁ a₂ b : ℝ) :
    ContDiff ℝ 2 (fun y : R3 => a₀ * y 0 + a₁ * y 1 + a₂ * y 2 + b) := by
  exact (((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ 1))).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ 2))).add contDiff_const

lemma piecewiseSmooth_Ω₀ : IsPiecewiseSmoothDomain Ω₀ S₀ n₀ := by
  refine ⟨isCompact_Ω₀, intΩ₀_nonempty, Ω₀_eq_closure_interior, simplyConnected_Ω₀,
    S₀_subset_frontier, isClosed_S₀, dense_smooth_frontier, ?_⟩
  intro x hx
  have hxF := hx.1
  have hnotS := hx.2
  rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq] at hxF
  rcases hxF with ⟨hxΩ, hxnot⟩
  rcases hxΩ with ⟨h0, h1, h01, h2, h2p⟩
  have hnotsame : ∀ i j : Fin 5, i ≠ j → facePred i x → ¬ facePred j x := by
    intro i j hij hi hj
    exact hnotS ⟨⟨h0, h1, h01, h2, h2p⟩, i, j, hij, hi, hj⟩
  by_cases c0 : x 0 = 0
  · have c1 : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm (hnotsame 0 1 (by decide) c0))
    have c01 : x 0 + x 1 < Real.pi := lt_of_le_of_ne h01 (hnotsame 0 2 (by decide) c0)
    have c2 : 0 < x 2 := lt_of_le_of_ne h2 (Ne.symm (hnotsame 0 3 (by decide) c0))
    have c2p : x 2 < Real.pi := lt_of_le_of_ne h2p (hnotsame 0 4 (by decide) c0)
    refine ⟨?_, {y : R3 | 0 < y 1 ∧ y 0 + y 1 < Real.pi ∧ 0 < y 2 ∧ y 2 < Real.pi},
      fun y => y 0, ?_, ⟨c1, c01, c2, c2p⟩, ?_, c0, ⟨0, ?_⟩, ?_, 1, zero_lt_one, ?_⟩
    · simp [n₀, c0, Fin.sum_univ_three]
    · exact (isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const)))
    · simpa using contDiff_linear 1 0 0 0
    · have hp0 := partDeriv_linear 1 0 0 0 x 0
      simp only [one_mul, zero_mul, add_zero] at hp0
      rw [hp0]; norm_num
    · ext y; simp only [Set.mem_inter_iff, Ω₀, Set.mem_setOf_eq]; constructor
      · rintro ⟨⟨hy0, _⟩, hyU⟩; exact ⟨hyU, hy0⟩
      · rintro ⟨⟨hy1, hy01, hy2, hy2p⟩, hy0⟩; exact ⟨⟨hy0, hy1.le, hy01.le, hy2.le, hy2p.le⟩, hy1, hy01, hy2, hy2p⟩
    · intro i
      have hp := partDeriv_linear 1 0 0 0 x i
      simp only [one_mul, zero_mul, add_zero] at hp
      fin_cases i <;> dsimp at hp ⊢ <;> simp [n₀, c0, hp]
  · by_cases c1 : x 1 = 0
    · have c0p : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm c0)
      have c01 : x 0 + x 1 < Real.pi := lt_of_le_of_ne h01 (hnotsame 1 2 (by decide) c1)
      have c2 : 0 < x 2 := lt_of_le_of_ne h2 (Ne.symm (hnotsame 1 3 (by decide) c1))
      have c2p : x 2 < Real.pi := lt_of_le_of_ne h2p (hnotsame 1 4 (by decide) c1)
      refine ⟨?_, {y : R3 | 0 < y 0 ∧ y 0 + y 1 < Real.pi ∧ 0 < y 2 ∧ y 2 < Real.pi},
        fun y => y 1, ?_, ⟨c0p, c01, c2, c2p⟩, ?_, c1, ⟨1, ?_⟩, ?_, 1, zero_lt_one, ?_⟩
      · simp [n₀, c0, c1, Fin.sum_univ_three]
      · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
          ((isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              (isOpen_lt (continuous_apply 2) continuous_const)))
      · simpa using contDiff_linear 0 1 0 0
      · have hp1 := partDeriv_linear 0 1 0 0 x 1
        simp only [one_mul, zero_mul, add_zero, zero_add] at hp1
        rw [hp1]; norm_num
      · ext y; simp only [Set.mem_inter_iff, Ω₀, Set.mem_setOf_eq]; constructor
        · rintro ⟨⟨_, hy1, _⟩, hyU⟩; exact ⟨hyU, hy1⟩
        · rintro ⟨⟨hy0, hy01, hy2, hy2p⟩, hy1⟩; exact ⟨⟨hy0.le, hy1, hy01.le, hy2.le, hy2p.le⟩, hy0, hy01, hy2, hy2p⟩
      · intro i
        have hp := partDeriv_linear 0 1 0 0 x i
        simp only [one_mul, zero_mul, add_zero, zero_add] at hp
        fin_cases i <;> dsimp at hp ⊢ <;> simp [n₀, c0, c1, hp]
    · by_cases c01 : x 0 + x 1 = Real.pi
      · have c0p : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm c0)
        have c1p : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm c1)
        have c2 : 0 < x 2 := lt_of_le_of_ne h2 (Ne.symm (hnotsame 2 3 (by decide) c01))
        have c2p : x 2 < Real.pi := lt_of_le_of_ne h2p (hnotsame 2 4 (by decide) c01)
        refine ⟨?_, {y : R3 | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 2 < Real.pi},
          fun y => Real.pi - y 0 - y 1, ?_, ⟨c0p, c1p, c2, c2p⟩, ?_, by linarith, ⟨0, ?_⟩, ?_,
          1 / Real.sqrt 2, by positivity, ?_⟩
        · simp only [n₀, c0, c1, c01, ↓reduceIte, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two]
          norm_num
        · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
            ((isOpen_lt continuous_const (continuous_apply 1)).inter
              ((isOpen_lt continuous_const (continuous_apply 2)).inter
                (isOpen_lt (continuous_apply 2) continuous_const)))
        · have heq : (fun y : R3 => Real.pi - y 0 - y 1) =
              fun y => (-1) * y 0 + (-1) * y 1 + 0 * y 2 + Real.pi := by ext y; ring
          rw [heq]; exact contDiff_linear (-1) (-1) 0 Real.pi
        · have heq : (fun y : R3 => Real.pi - y 0 - y 1) =
              fun y => (-1) * y 0 + (-1) * y 1 + 0 * y 2 + Real.pi := by ext y; ring
          rw [heq, partDeriv_linear]; norm_num
        · ext y; simp only [Set.mem_inter_iff, Ω₀, Set.mem_setOf_eq]; constructor
          · rintro ⟨⟨_, _, hy01, _⟩, hyU⟩; exact ⟨hyU, by linarith⟩
          · rintro ⟨⟨hy0, hy1, hy2, hy2p⟩, hyg⟩; exact ⟨⟨hy0.le, hy1.le, by linarith, hy2.le, hy2p.le⟩, hy0, hy1, hy2, hy2p⟩
        · intro i
          have heq : (fun y : R3 => Real.pi - y 0 - y 1) =
              fun y => (-1) * y 0 + (-1) * y 1 + 0 * y 2 + Real.pi := by ext y; ring
          rw [heq, partDeriv_linear]
          fin_cases i <;> dsimp <;> simp [n₀, c0, c1, c01] <;> ring
      · by_cases c2 : x 2 = 0
        · have c0p : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm c0)
          have c1p : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm c1)
          have c01p : x 0 + x 1 < Real.pi := lt_of_le_of_ne h01 c01
          have c2p : x 2 < Real.pi := lt_of_le_of_ne h2p (hnotsame 3 4 (by decide) c2)
          refine ⟨?_, {y : R3 | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < Real.pi ∧ y 2 < Real.pi},
            fun y => y 2, ?_, ⟨c0p, c1p, c01p, c2p⟩, ?_, c2, ⟨2, ?_⟩, ?_, 1, zero_lt_one, ?_⟩
          · simp [n₀, c0, c1, c01, c2, Fin.sum_univ_three]
          · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
              ((isOpen_lt continuous_const (continuous_apply 1)).inter
                ((isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
                  (isOpen_lt (continuous_apply 2) continuous_const)))
          · simpa using contDiff_linear 0 0 1 0
          · have hp2 := partDeriv_linear 0 0 1 0 x 2
            simp only [one_mul, zero_mul, add_zero, zero_add] at hp2
            rw [hp2]; simp
          · ext y; simp only [Set.mem_inter_iff, Ω₀, Set.mem_setOf_eq]; constructor
            · rintro ⟨⟨_, _, _, hy2, _⟩, hyU⟩; exact ⟨hyU, hy2⟩
            · rintro ⟨⟨hy0, hy1, hy01, hy2p⟩, hy2⟩; exact ⟨⟨hy0.le, hy1.le, hy01.le, hy2, hy2p.le⟩, hy0, hy1, hy01, hy2p⟩
          · intro i
            have hp := partDeriv_linear 0 0 1 0 x i
            simp only [one_mul, zero_mul, add_zero, zero_add] at hp
            fin_cases i <;> dsimp at hp ⊢ <;> simp [n₀, c0, c1, c01, c2, hp]
        · have c2p : x 2 = Real.pi := by
            by_contra hc2p
            exact hxnot ⟨lt_of_le_of_ne h0 (Ne.symm c0), lt_of_le_of_ne h1 (Ne.symm c1),
              lt_of_le_of_ne h01 c01, lt_of_le_of_ne h2 (Ne.symm c2), lt_of_le_of_ne h2p hc2p⟩
          have c0p : 0 < x 0 := lt_of_le_of_ne h0 (Ne.symm c0)
          have c1p : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm c1)
          have c01p : x 0 + x 1 < Real.pi := lt_of_le_of_ne h01 c01
          have c2gt : 0 < x 2 := lt_of_le_of_ne h2 (Ne.symm c2)
          refine ⟨?_, {y : R3 | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < Real.pi ∧ 0 < y 2},
            fun y => Real.pi - y 2, ?_, ⟨c0p, c1p, c01p, c2gt⟩, ?_, by linarith, ⟨2, ?_⟩, ?_, 1, zero_lt_one, ?_⟩
          · simp [n₀, c0, c1, c01, c2, Fin.sum_univ_three]
          · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
              ((isOpen_lt continuous_const (continuous_apply 1)).inter
                ((isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
                  (isOpen_lt continuous_const (continuous_apply 2))))
          · have heq : (fun y : R3 => Real.pi - y 2) = fun y => 0 * y 0 + 0 * y 1 + (-1) * y 2 + Real.pi := by
              ext y; ring
            rw [heq]; exact contDiff_linear 0 0 (-1) Real.pi
          · have heq : (fun y : R3 => Real.pi - y 2) = fun y => 0 * y 0 + 0 * y 1 + (-1) * y 2 + Real.pi := by
              ext y; ring
            rw [heq, partDeriv_linear]; simp
          · ext y; simp only [Set.mem_inter_iff, Ω₀, Set.mem_setOf_eq]; constructor
            · rintro ⟨⟨_, _, _, _, hy2p⟩, hyU⟩; exact ⟨hyU, by linarith⟩
            · rintro ⟨⟨hy0, hy1, hy01, hy2⟩, hyg⟩; exact ⟨⟨hy0.le, hy1.le, hy01.le, hy2.le, by linarith⟩, hy0, hy1, hy01, hy2⟩
          · intro i
            have heq : (fun y : R3 => Real.pi - y 2) = fun y => 0 * y 0 + 0 * y 1 + (-1) * y 2 + Real.pi := by
              ext y; ring
            rw [heq, partDeriv_linear]
            fin_cases i <;> dsimp <;> simp [n₀, c0, c1, c01, c2]

-- Counterexample fields E₀, B₀, ω₀
noncomputable def ω₀ : ℝ := Real.sqrt 3

lemma ω₀_ne_zero : ω₀ ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
lemma ω₀_sq : ω₀ ^ 2 = 3 := Real.sq_sqrt (by norm_num)

noncomputable def E₀ (p : R3) : C3 :=
  ![((Real.cos (p 0) * Real.sin (p 1) * Real.sin (p 2) : ℝ) : ℂ),
    ((-Real.sin (p 0) * Real.cos (p 1) * Real.sin (p 2) : ℝ) : ℂ),
    0]

noncomputable def B₀ (p : R3) : C3 :=
  (-Complex.I / (ω₀ : ℂ)) •
    ![((Real.sin (p 0) * Real.cos (p 1) * Real.cos (p 2) : ℝ) : ℂ),
      ((Real.cos (p 0) * Real.sin (p 1) * Real.cos (p 2) : ℝ) : ℂ),
      ((-2 * Real.cos (p 0) * Real.cos (p 1) * Real.sin (p 2) : ℝ) : ℂ)]

lemma contDiff_trigProd (f₀ f₁ f₂ : ℝ → ℝ)
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun p : R3 => f₀ (p 0) * f₁ (p 1) * f₂ (p 2)) :=
  ((h₀.comp (contDiff_apply ℝ ℝ 0)).mul (h₁.comp (contDiff_apply ℝ ℝ 1))).mul
    (h₂.comp (contDiff_apply ℝ ℝ 2))

lemma contDiff_E₀ : ContDiff ℝ ⊤ E₀ := by
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_trigProd _ _ _
      Real.contDiff_cos Real.contDiff_sin Real.contDiff_sin)
  · have h := contDiff_trigProd (fun t => -Real.sin t) Real.cos Real.sin
      Real.contDiff_sin.neg Real.contDiff_cos Real.contDiff_sin
    exact Complex.ofRealCLM.contDiff.comp h
  · exact contDiff_const

lemma contDiff_B₀ : ContDiff ℝ ⊤ B₀ := by
  rw [contDiff_pi]
  intro j
  have hB : ContDiff ℝ ⊤ (fun p : R3 =>
      ![((Real.sin (p 0) * Real.cos (p 1) * Real.cos (p 2) : ℝ) : ℂ),
        ((Real.cos (p 0) * Real.sin (p 1) * Real.cos (p 2) : ℝ) : ℂ),
        ((-2 * Real.cos (p 0) * Real.cos (p 1) * Real.sin (p 2) : ℝ) : ℂ)] j) := by
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_trigProd _ _ _
        Real.contDiff_sin Real.contDiff_cos Real.contDiff_cos)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_trigProd _ _ _
        Real.contDiff_cos Real.contDiff_sin Real.contDiff_cos)
    · dsimp
      exact Complex.ofRealCLM.contDiff.comp (contDiff_trigProd (fun t => -2 * Real.cos t) Real.cos Real.sin
        (contDiff_const.mul Real.contDiff_cos) Real.contDiff_cos Real.contDiff_sin)
  exact contDiff_const.smul hB

-- Helper: partial derivative via 1D Function.update
lemma partDeriv_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (x : R3) (i : Fin 3) (v : E)
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (Function.update x i t)) v (x i)) :
    partDeriv i f x = v := by
  let γ : ℝ → R3 := fun t => Function.update x i t
  have hγ : HasDerivAt γ (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hij : j = i
    · subst hij; simpa [γ, Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
    · simpa [γ, Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (x i) (x j)
  have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
    have hfx : HasFDerivAt f (fderiv ℝ f x) (γ (x i)) := by
      simpa [γ, Function.update_eq_self] using hf.hasFDerivAt
    exact hfx.comp_hasDerivAt (x i) hγ
  exact hcomp.unique hd

lemma partDeriv_pi_eval {f : R3 → C3} (hf : Differentiable ℝ f) (i j : Fin 3) (x : R3) :
    partDeriv i f x j = partDeriv i (fun y => f y j) x := by
  have hcomp : HasFDerivAt (fun y => f y j) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp x (hf x).hasFDerivAt
  rw [partDeriv, partDeriv, hcomp.fderiv]
  rfl

lemma partDeriv_trig0 (c : ℂ) (f₀ f₁ f₂ : ℝ → ℝ) (f₀' : ℝ) (x : R3)
    (h₀ : DifferentiableAt ℝ f₀ (x 0)) (h₁ : DifferentiableAt ℝ f₁ (x 1))
    (h₂ : DifferentiableAt ℝ f₂ (x 2)) (hd : HasDerivAt f₀ f₀' (x 0)) :
    partDeriv 0 (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x =
      c * ((f₀' * f₁ (x 1) * f₂ (x 2) : ℝ) : ℂ) := by
  have hr : DifferentiableAt ℝ (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x :=
    ((h₀.comp x (differentiableAt_apply 0 x)).mul (h₁.comp x (differentiableAt_apply 1 x))).mul
      (h₂.comp x (differentiableAt_apply 2 x))
  have hdiff : DifferentiableAt ℝ
      (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hr).const_mul c
  apply partDeriv_eq_of_hasDerivAt _ x 0 _ hdiff
  have heq : (fun t : ℝ => c * ((f₀ (Function.update x 0 t 0) * f₁ (Function.update x 0 t 1) *
      f₂ (Function.update x 0 t 2) : ℝ) : ℂ)) =
      fun t => c * ((f₀ t * f₁ (x 1) * f₂ (x 2) : ℝ) : ℂ) := by
    ext t; simp [Function.update]
  rw [heq]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 0)
    ((hd.mul_const (f₁ (x 1))).mul_const (f₂ (x 2)))).const_mul c

lemma partDeriv_trig1 (c : ℂ) (f₀ f₁ f₂ : ℝ → ℝ) (f₁' : ℝ) (x : R3)
    (h₀ : DifferentiableAt ℝ f₀ (x 0)) (h₁ : DifferentiableAt ℝ f₁ (x 1))
    (h₂ : DifferentiableAt ℝ f₂ (x 2)) (hd : HasDerivAt f₁ f₁' (x 1)) :
    partDeriv 1 (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x =
      c * ((f₀ (x 0) * f₁' * f₂ (x 2) : ℝ) : ℂ) := by
  have hr : DifferentiableAt ℝ (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x :=
    ((h₀.comp x (differentiableAt_apply 0 x)).mul (h₁.comp x (differentiableAt_apply 1 x))).mul
      (h₂.comp x (differentiableAt_apply 2 x))
  have hdiff : DifferentiableAt ℝ
      (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hr).const_mul c
  apply partDeriv_eq_of_hasDerivAt _ x 1 _ hdiff
  have heq : (fun t : ℝ => c * ((f₀ (Function.update x 1 t 0) * f₁ (Function.update x 1 t 1) *
      f₂ (Function.update x 1 t 2) : ℝ) : ℂ)) =
      fun t => c * ((f₀ (x 0) * f₁ t * f₂ (x 2) : ℝ) : ℂ) := by
    ext t; simp [Function.update]
  rw [heq]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 1)
    ((hd.const_mul (f₀ (x 0))).mul_const (f₂ (x 2)))).const_mul c

lemma partDeriv_trig2 (c : ℂ) (f₀ f₁ f₂ : ℝ → ℝ) (f₂' : ℝ) (x : R3)
    (h₀ : DifferentiableAt ℝ f₀ (x 0)) (h₁ : DifferentiableAt ℝ f₁ (x 1))
    (h₂ : DifferentiableAt ℝ f₂ (x 2)) (hd : HasDerivAt f₂ f₂' (x 2)) :
    partDeriv 2 (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x =
      c * ((f₀ (x 0) * f₁ (x 1) * f₂' : ℝ) : ℂ) := by
  have hr : DifferentiableAt ℝ (fun y : R3 => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) x :=
    ((h₀.comp x (differentiableAt_apply 0 x)).mul (h₁.comp x (differentiableAt_apply 1 x))).mul
      (h₂.comp x (differentiableAt_apply 2 x))
  have hdiff : DifferentiableAt ℝ
      (fun y : R3 => c * ((f₀ (y 0) * f₁ (y 1) * f₂ (y 2) : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hr).const_mul c
  apply partDeriv_eq_of_hasDerivAt _ x 2 _ hdiff
  have heq : (fun t : ℝ => c * ((f₀ (Function.update x 2 t 0) * f₁ (Function.update x 2 t 1) *
      f₂ (Function.update x 2 t 2) : ℝ) : ℂ)) =
      fun t => c * ((f₀ (x 0) * f₁ (x 1) * f₂ t : ℝ) : ℂ) := by
    ext t; simp [Function.update]
  rw [heq]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 2)
    (hd.const_mul (f₀ (x 0) * f₁ (x 1)))).const_mul c

lemma partDeriv_zero_fun (i : Fin 3) (x : R3) : partDeriv i (fun _ : R3 => (0 : ℂ)) x = 0 := by
  simp [partDeriv]

-- Explicit partial derivatives of E₀ and B₀
lemma partDeriv_E₀ (i j : Fin 3) (x : R3) :
    partDeriv i E₀ x j =
      (![![(-Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) : ℝ),
           (-Real.cos (x 0) * Real.cos (x 1) * Real.sin (x 2) : ℝ), 0],
         ![(Real.cos (x 0) * Real.cos (x 1) * Real.sin (x 2) : ℝ),
           (Real.sin (x 0) * Real.sin (x 1) * Real.sin (x 2) : ℝ), 0],
         ![(Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2) : ℝ),
           (-Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ), 0]] : Fin 3 → Fin 3 → ℂ) i j := by
  rw [partDeriv_pi_eval (contDiff_E₀.differentiable (by simp)) i j x]
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [E₀] using partDeriv_trig0 1 Real.cos Real.sin Real.sin (-Real.sin (x 0)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_cos (x 0))
  · simpa [E₀, neg_mul] using partDeriv_trig0 1 (fun t => -Real.sin t) Real.cos Real.sin (-Real.cos (x 0)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 0)).neg
  · simpa [E₀] using partDeriv_zero_fun 0 x
  · simpa [E₀] using partDeriv_trig1 1 Real.cos Real.sin Real.sin (Real.cos (x 1)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 1))
  · simpa [E₀, neg_mul] using partDeriv_trig1 1 (fun t => -Real.sin t) Real.cos Real.sin (-Real.sin (x 1)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_cos (x 1))
  · simpa [E₀] using partDeriv_zero_fun 1 x
  · simpa [E₀] using partDeriv_trig2 1 Real.cos Real.sin Real.sin (Real.cos (x 2)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 2))
  · simpa [E₀, neg_mul] using partDeriv_trig2 1 (fun t => -Real.sin t) Real.cos Real.sin (Real.cos (x 2)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 2))
  · simpa [E₀] using partDeriv_zero_fun 2 x

lemma partDeriv_B₀ (i j : Fin 3) (x : R3) :
    partDeriv i B₀ x j = (-Complex.I / (ω₀ : ℂ)) *
      (![![(Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ),
           (-Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2) : ℝ),
           (2 * Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2) : ℝ)],
         ![(-Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2) : ℝ),
           (Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ),
           (2 * Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2) : ℝ)],
         ![(-Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2) : ℝ),
           (-Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2) : ℝ),
           (-2 * Real.cos (x 0) * Real.cos (x 1) * Real.cos (x 2) : ℝ)]] : Fin 3 → Fin 3 → ℂ) i j := by
  rw [partDeriv_pi_eval (contDiff_B₀.differentiable (by simp)) i j x]
  let c : ℂ := -Complex.I / (ω₀ : ℂ)
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [B₀, c] using partDeriv_trig0 c Real.sin Real.cos Real.cos (Real.cos (x 0)) x
      (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_sin (x 0))
  · simpa [B₀, c, neg_mul] using partDeriv_trig0 c Real.cos Real.sin Real.cos (-Real.sin (x 0)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 0))
  · simpa [B₀, c, neg_mul] using partDeriv_trig0 c (fun t => -2 * Real.cos t) Real.cos Real.sin (2 * Real.sin (x 0)) x
      (Real.differentiableAt_cos.const_mul _) (Real.differentiableAt_cos) (Real.differentiableAt_sin)
      (by simpa using (Real.hasDerivAt_cos (x 0)).const_mul (-2 : ℝ))
  · simpa [B₀, c, neg_mul] using partDeriv_trig1 c Real.sin Real.cos Real.cos (-Real.sin (x 1)) x
      (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 1))
  · simpa [B₀, c] using partDeriv_trig1 c Real.cos Real.sin Real.cos (Real.cos (x 1)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.hasDerivAt_sin (x 1))
  · simpa [B₀, c, neg_mul] using partDeriv_trig1 c (fun t => -2 * Real.cos t) Real.cos Real.sin (-Real.sin (x 1)) x
      (Real.differentiableAt_cos.const_mul _) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_cos (x 1))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c Real.sin Real.cos Real.cos (-Real.sin (x 2)) x
      (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 2))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c Real.cos Real.sin Real.cos (-Real.sin (x 2)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 2))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c (fun t => -2 * Real.cos t) Real.cos Real.sin (Real.cos (x 2)) x
      (Real.differentiableAt_cos.const_mul _) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 2))

lemma secondDeriv_E₀ (i j : Fin 3) (x : R3) :
    partDeriv i (fun y => partDeriv i E₀ y j) x = -E₀ x j := by
  have hfun : (fun y : R3 => partDeriv i E₀ y j) =
      fun y => (![![(-Real.sin (y 0) * Real.sin (y 1) * Real.sin (y 2) : ℝ),
           (-Real.cos (y 0) * Real.cos (y 1) * Real.sin (y 2) : ℝ), 0],
         ![(Real.cos (y 0) * Real.cos (y 1) * Real.sin (y 2) : ℝ),
           (Real.sin (y 0) * Real.sin (y 1) * Real.sin (y 2) : ℝ), 0],
         ![(Real.cos (y 0) * Real.sin (y 1) * Real.cos (y 2) : ℝ),
           (-Real.sin (y 0) * Real.cos (y 1) * Real.cos (y 2) : ℝ), 0]] : Fin 3 → Fin 3 → ℂ) i j := by
    ext y; exact partDeriv_E₀ i j y
  rw [hfun]
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [E₀, neg_mul] using partDeriv_trig0 1 (fun t => -Real.sin t) Real.sin Real.sin (-Real.cos (x 0)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_sin) (Real.differentiableAt_sin)
      ((Real.hasDerivAt_sin (x 0)).neg)
  · simpa [E₀, neg_mul] using partDeriv_trig0 1 (fun t => -Real.cos t) Real.cos Real.sin (- -Real.sin (x 0)) x
      (Real.differentiableAt_cos.neg) (Real.differentiableAt_cos) (Real.differentiableAt_sin)
      ((Real.hasDerivAt_cos (x 0)).neg)
  · simpa [E₀] using partDeriv_zero_fun 0 x
  · simpa [E₀, neg_mul] using partDeriv_trig1 1 Real.cos Real.cos Real.sin (-Real.sin (x 1)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_cos (x 1))
  · simpa [E₀, neg_mul] using partDeriv_trig1 1 Real.sin Real.sin Real.sin (Real.cos (x 1)) x
      (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 1))
  · simpa [E₀] using partDeriv_zero_fun 1 x
  · simpa [E₀, neg_mul] using partDeriv_trig2 1 Real.cos Real.sin Real.cos (-Real.sin (x 2)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 2))
  · simpa [E₀, neg_mul] using partDeriv_trig2 1 (fun t => -Real.sin t) Real.cos Real.cos (-Real.sin (x 2)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 2))
  · simpa [E₀] using partDeriv_zero_fun 2 x

lemma secondDeriv_B₀ (i j : Fin 3) (x : R3) :
    partDeriv i (fun y => partDeriv i B₀ y j) x = -B₀ x j := by
  let c : ℂ := -Complex.I / (ω₀ : ℂ)
  have hfun : (fun y : R3 => partDeriv i B₀ y j) =
      fun y => c * (![![(Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2) : ℝ),
           (-Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2) : ℝ),
           (2 * Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2) : ℝ)],
         ![(-Real.sin (y 0) * Real.sin (y 1) * Real.cos (y 2) : ℝ),
           (Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2) : ℝ),
           (2 * Real.cos (y 0) * Real.sin (y 1) * Real.sin (y 2) : ℝ)],
         ![(-Real.sin (y 0) * Real.cos (y 1) * Real.sin (y 2) : ℝ),
           (-Real.cos (y 0) * Real.sin (y 1) * Real.sin (y 2) : ℝ),
           (-2 * Real.cos (y 0) * Real.cos (y 1) * Real.cos (y 2) : ℝ)]] : Fin 3 → Fin 3 → ℂ) i j := by
    ext y; exact partDeriv_B₀ i j y
  rw [hfun]
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [B₀, c, neg_mul] using partDeriv_trig0 c Real.cos Real.cos Real.cos (-Real.sin (x 0)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 0))
  · simpa [B₀, c, neg_mul] using partDeriv_trig0 c (fun t => -Real.sin t) Real.sin Real.cos (-Real.cos (x 0)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_sin) (Real.differentiableAt_cos)
      ((Real.hasDerivAt_sin (x 0)).neg)
  · simpa [B₀, c, neg_mul] using partDeriv_trig0 c (fun t => 2 * Real.sin t) Real.cos Real.sin (2 * Real.cos (x 0)) x
      (Real.differentiableAt_sin.const_mul _) (Real.differentiableAt_cos) (Real.differentiableAt_sin)
      (by simpa using (Real.hasDerivAt_sin (x 0)).const_mul (2 : ℝ))
  · simpa [B₀, c, neg_mul] using partDeriv_trig1 c (fun t => -Real.sin t) Real.sin Real.cos (Real.cos (x 1)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_sin) (Real.differentiableAt_cos) (Real.hasDerivAt_sin (x 1))
  · simpa [B₀, c, neg_mul] using partDeriv_trig1 c Real.cos Real.cos Real.cos (-Real.sin (x 1)) x
      (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 1))
  · simpa [B₀, c, neg_mul] using partDeriv_trig1 c (fun t => 2 * Real.cos t) Real.sin Real.sin (Real.cos (x 1)) x
      (Real.differentiableAt_cos.const_mul _) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 1))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c (fun t => -Real.sin t) Real.cos Real.sin (Real.cos (x 2)) x
      (Real.differentiableAt_sin.neg) (Real.differentiableAt_cos) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 2))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c (fun t => -Real.cos t) Real.sin Real.sin (Real.cos (x 2)) x
      (Real.differentiableAt_cos.neg) (Real.differentiableAt_sin) (Real.differentiableAt_sin) (Real.hasDerivAt_sin (x 2))
  · simpa [B₀, c, neg_mul] using partDeriv_trig2 c (fun t => -2 * Real.cos t) Real.cos Real.cos (-Real.sin (x 2)) x
      (Real.differentiableAt_cos.const_mul _) (Real.differentiableAt_cos) (Real.differentiableAt_cos) (Real.hasDerivAt_cos (x 2))

lemma maxwell_E₀_B₀ (x : R3) :
    curlC B₀ x + (Complex.I * (ω₀ : ℂ)) • E₀ x = 0 ∧
    curlC E₀ x - (Complex.I * (ω₀ : ℂ)) • B₀ x = 0 ∧
    divC B₀ x = 0 ∧
    divC E₀ x = 0 ∧
    laplacianC E₀ x + ((ω₀ ^ 2 : ℝ) : ℂ) • E₀ x = 0 ∧
    laplacianC B₀ x + ((ω₀ ^ 2 : ℝ) : ℂ) • B₀ x = 0 := by
  have hω : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ω₀_ne_zero
  have hω2 : ((ω₀ : ℂ)) ^ 2 = 3 := by exact_mod_cast ω₀_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> dsimp <;>
      simp [curlC, E₀, partDeriv_B₀] <;>
      field_simp [hω] <;> ring_nf <;> simp [hω2] <;> ring
  · ext j
    fin_cases j <;> dsimp <;>
      simp [curlC, B₀, partDeriv_E₀] <;>
      field_simp [hω] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp [divC, Fin.sum_univ_three, partDeriv_B₀]
    ring
  · simp [divC, Fin.sum_univ_three, partDeriv_E₀]
  · ext j
    simp [laplacianC, secondDeriv_E₀, ω₀_sq]
  · ext j
    simp [laplacianC, secondDeriv_B₀, ω₀_sq]

lemma boundary_E₀_B₀ : ∀ x ∈ frontier Ω₀ \ S₀,
    crossC (toC3 (n₀ x)) (E₀ x) = 0 ∧ dotC (toC3 (n₀ x)) (B₀ x) = 0 := by
  intro x hx
  have hxF := hx.1
  have hnotS := hx.2
  rw [isClosed_Ω₀.frontier_eq, interior_Ω₀_eq] at hxF
  rcases hxF with ⟨hxΩ, hxnot⟩
  rcases hxΩ with ⟨h0, h1, h01, h2, h2p⟩
  by_cases c0 : x 0 = 0
  · refine ⟨?_, ?_⟩
    · ext j; fin_cases j <;> dsimp <;> simp [crossC, toC3, n₀, E₀, c0]
    · simp [dotC, Fin.sum_univ_three, toC3, n₀, B₀, c0]
  · by_cases c1 : x 1 = 0
    · refine ⟨?_, ?_⟩
      · ext j; fin_cases j <;> dsimp <;> simp [crossC, toC3, n₀, E₀, c0, c1]
      · simp [dotC, Fin.sum_univ_three, toC3, n₀, B₀, c0, c1]
    · by_cases c01 : x 0 + x 1 = Real.pi
      · have hn : n₀ x = ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2), 0] := by
          simp [n₀, c0, c1, c01]
        have hx1 : x 1 = Real.pi - x 0 := by linarith
        refine ⟨?_, ?_⟩
        · ext j; fin_cases j <;> dsimp <;>
            simp [crossC, toC3, hn, E₀, hx1, Real.sin_pi_sub, Real.cos_pi_sub] <;>
            ring
        · simp [dotC, Fin.sum_univ_three, toC3, hn, B₀, hx1, Real.sin_pi_sub, Real.cos_pi_sub]
          ring
      · by_cases c2 : x 2 = 0
        · refine ⟨?_, ?_⟩
          · ext j; fin_cases j <;> dsimp <;> simp [crossC, toC3, n₀, E₀, c0, c1, c01, c2]
          · simp [dotC, Fin.sum_univ_three, toC3, n₀, B₀, c0, c1, c01, c2]
        · have c2p : x 2 = Real.pi := by
            by_contra hc2p
            exact hxnot ⟨lt_of_le_of_ne h0 (Ne.symm c0), lt_of_le_of_ne h1 (Ne.symm c1),
              lt_of_le_of_ne h01 c01, lt_of_le_of_ne h2 (Ne.symm c2), lt_of_le_of_ne h2p hc2p⟩
          refine ⟨?_, ?_⟩
          · ext j; fin_cases j <;> dsimp <;> simp [crossC, toC3, n₀, E₀, c0, c1, c01, c2, c2p]
          · simp [dotC, Fin.sum_univ_three, toC3, n₀, B₀, c0, c1, c01, c2, c2p]

-- Nonvanishing of the Poynting integral
noncomputable def g₀ (x : R3) : ℝ :=
  Real.sin (x 0) * Real.cos (x 0) * (Real.cos (x 1)) ^ 2 * (Real.sin (x 2)) ^ 2

lemma poynting_im_eq (x : R3) :
    (crossC (E₀ x) (conjC3 (B₀ x)) 0).im = (2 / ω₀) * g₀ x := by
  have hval : crossC (E₀ x) (conjC3 (B₀ x)) 0 =
      Complex.I * (((2 / ω₀) * g₀ x : ℝ) : ℂ) := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, crossC, E₀, conjC3, B₀, g₀, Complex.conj_ofReal]
    ring
  rw [hval]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add]

lemma continuous_g₀ : Continuous g₀ := by
  have ha0 : Continuous (fun p : R3 => p 0) := continuous_apply 0
  have ha1 : Continuous (fun p : R3 => p 1) := continuous_apply 1
  have ha2 : Continuous (fun p : R3 => p 2) := continuous_apply 2
  have h : Continuous
      (((Real.sin ∘ fun p : R3 => p 0) * (Real.cos ∘ fun p : R3 => p 0)) *
        ((Real.cos ∘ fun p : R3 => p 1) ^ 2 * (Real.sin ∘ fun p : R3 => p 2) ^ 2)) :=
    ((Real.continuous_sin.comp ha0).mul (Real.continuous_cos.comp ha0)).mul
      (((Real.continuous_cos.comp ha1).pow 2).mul ((Real.continuous_sin.comp ha2).pow 2))
  convert h using 1
  ext x
  simp [g₀]
  ring

lemma poynting_integral_ne_zero :
    (∫ x in Ω₀, crossC (E₀ x) (conjC3 (B₀ x))) ≠ 0 := by
  intro hzero
  have h0 : (∫ x in Ω₀, crossC (E₀ x) (conjC3 (B₀ x))) 0 = 0 := by
    rw [hzero]; rfl
  have hint : IntegrableOn (fun x => crossC (E₀ x) (conjC3 (B₀ x))) Ω₀ volume := by
    refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_Ω₀
    rw [continuous_pi_iff]
    intro j
    have hE := contDiff_E₀.continuous
    have hB : Continuous (fun x => conjC3 (B₀ x)) := by
      rw [continuous_pi_iff]
      intro k
      exact Complex.continuous_conj.comp ((continuous_pi_iff.mp contDiff_B₀.continuous) k)
    fin_cases j
    · exact ((continuous_pi_iff.mp hE 1).mul (continuous_pi_iff.mp hB 2)).sub
        ((continuous_pi_iff.mp hE 2).mul (continuous_pi_iff.mp hB 1))
    · exact ((continuous_pi_iff.mp hE 2).mul (continuous_pi_iff.mp hB 0)).sub
        ((continuous_pi_iff.mp hE 0).mul (continuous_pi_iff.mp hB 2))
    · exact ((continuous_pi_iff.mp hE 0).mul (continuous_pi_iff.mp hB 1)).sub
        ((continuous_pi_iff.mp hE 1).mul (continuous_pi_iff.mp hB 0))
  have h0_eval : (∫ x in Ω₀, crossC (E₀ x) (conjC3 (B₀ x)) 0) = 0 := by
    have hev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).integral_comp_comm hint
    rw [← h0]
    exact hev
  have hint0 : IntegrableOn (fun x => crossC (E₀ x) (conjC3 (B₀ x)) 0) Ω₀ volume :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).integrable_comp hint
  have him : (∫ x in Ω₀, (crossC (E₀ x) (conjC3 (B₀ x)) 0).im) = 0 := by
    have him0 := Complex.imCLM.integral_comp_comm hint0
    calc (∫ x in Ω₀, (crossC (E₀ x) (conjC3 (B₀ x)) 0).im)
        = (∫ x in Ω₀, crossC (E₀ x) (conjC3 (B₀ x)) 0).im := him0
      _ = 0 := by rw [h0_eval, Complex.zero_im]
  have hg_zero : (∫ x in Ω₀, g₀ x) = 0 := by
    have heq : (fun x => (crossC (E₀ x) (conjC3 (B₀ x)) 0).im) = fun x => (2 / ω₀) * g₀ x :=
      funext poynting_im_eq
    rw [heq, integral_const_mul] at him
    rcases mul_eq_zero.mp him with hc | hg
    · exfalso
      have hpos : 0 < 2 / ω₀ := div_pos zero_lt_two (Real.sqrt_pos.mpr (by norm_num))
      exact hpos.ne' hc
    · exact hg
  let Ω₁ : Set R3 := {x ∈ Ω₀ | x 0 ≤ Real.pi / 2}
  let Ω₂ : Set R3 := {x ∈ Ω₀ | Real.pi / 2 < x 0}
  have hmΩ₁ : MeasurableSet Ω₁ :=
    isClosed_Ω₀.measurableSet.inter (isClosed_le (continuous_apply 0) continuous_const).measurableSet
  have hmΩ₂ : MeasurableSet Ω₂ :=
    isClosed_Ω₀.measurableSet.inter (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have hΩ_union : Ω₀ = Ω₁ ∪ Ω₂ := by
    ext x; simp only [Ω₁, Ω₂, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases le_or_gt (x 0) (Real.pi / 2) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hΩ_disj : Disjoint Ω₁ Ω₂ := by
    rw [Set.disjoint_left]
    intro x ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hint_g : IntegrableOn g₀ Ω₀ volume := continuous_g₀.continuousOn.integrableOn_compact isCompact_Ω₀
  have hint_1 : IntegrableOn g₀ Ω₁ volume := hint_g.mono_set (fun _ hx => hx.1)
  have hint_2 : IntegrableOn g₀ Ω₂ volume := hint_g.mono_set (fun _ hx => hx.1)
  have hsplit : (∫ x in Ω₁, g₀ x) + (∫ x in Ω₂, g₀ x) = 0 := by
    rw [← setIntegral_union hΩ_disj hmΩ₂ hint_1 hint_2, ← hΩ_union, hg_zero]
  let Φ : R3 → R3 := fun x i => match i with
    | 0 => Real.pi - x 0
    | 1 => x 1
    | 2 => x 2
  have hΦ_inv : Function.Involutive Φ := by
    intro x; ext i; fin_cases i <;> simp [Φ]
  have hcΦ : Continuous Φ := continuous_pi fun i => by
    fin_cases i <;> dsimp [Φ]
    · exact continuous_const.sub (continuous_apply 0)
    · exact continuous_apply 1
    · exact continuous_apply 2
  let eΦ : R3 ≃ₜ R3 :=
    { toFun := Φ
      invFun := Φ
      left_inv := hΦ_inv
      right_inv := hΦ_inv
      continuous_toFun := hcΦ
      continuous_invFun := hcΦ }
  have hmp : MeasurePreserving Φ volume volume := by
    refine ⟨hcΦ.measurable, (Measure.pi_eq fun s hm => ?_).symm⟩
    rw [Measure.map_apply hcΦ.measurable (MeasurableSet.univ_pi hm)]
    have hpre_pi : Φ ⁻¹' Set.univ.pi s =
        Set.univ.pi ![(fun t => Real.pi - t) ⁻¹' s 0, s 1, s 2] := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i
        fin_cases i
        · exact h 0
        · exact h 1
        · exact h 2
      · intro h i
        fin_cases i
        · exact h 0
        · exact h 1
        · exact h 2
    rw [hpre_pi]
    change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      (Set.univ.pi ![(fun t => Real.pi - t) ⁻¹' s 0, s 1, s 2]) = ∏ i, volume (s i)
    rw [Measure.pi_pi]
    have h0' : volume ((fun t : ℝ => Real.pi - t) ⁻¹' s 0) = volume (s 0) :=
      (Measure.measurePreserving_sub_left volume Real.pi).measure_preimage (hm 0).nullMeasurableSet
    simp [Fin.prod_univ_three, h0']
  let Ω₂' : Set R3 := {x ∈ Ω₀ | x 1 ≤ x 0 ∧ x 0 < Real.pi / 2}
  have hmΩ₂' : MeasurableSet Ω₂' := by
    refine isClosed_Ω₀.measurableSet.inter ?_
    exact (isClosed_le (continuous_apply 1) (continuous_apply 0)).measurableSet.inter
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  have hpre : Φ ⁻¹' Ω₂ = Ω₂' := by
    ext x
    simp only [Set.mem_preimage, Ω₂, Ω₂', Ω₀, Set.mem_setOf_eq, Φ]
    constructor
    · rintro ⟨⟨h0, h1, h01, h2, h2p⟩, hlt⟩
      refine ⟨⟨by linarith, h1, by linarith, h2, h2p⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1, h01, h2, h2p⟩, h10, hlt⟩
      refine ⟨⟨by linarith, h1, by linarith, h2, h2p⟩, by linarith⟩
  have hΦ_g : ∀ x, g₀ (Φ x) = - g₀ x := by
    intro x
    simp only [g₀, Φ, Real.sin_pi_sub, Real.cos_pi_sub]
    ring
  have hint_Φ : ∫ x in Ω₂, g₀ x = - ∫ x in Ω₂', g₀ x := by
    have heq := hmp.setIntegral_preimage_emb eΦ.measurableEmbedding g₀ Ω₂
    rw [hpre] at heq
    have hneg : ∫ x in Ω₂', g₀ (Φ x) = ∫ x in Ω₂', -g₀ x :=
      setIntegral_congr_fun hmΩ₂' (fun x _ => hΦ_g x)
    rw [hneg, integral_neg] at heq
    exact heq.symm
  let D : Set R3 := Ω₁ \ Ω₂'
  have hsub_Ω : Ω₂' ⊆ Ω₁ := by
    intro x ⟨hx, _, hlt⟩; exact ⟨hx, hlt.le⟩
  have hΩ₁_union : Ω₁ = D ∪ Ω₂' := (Set.diff_union_of_subset hsub_Ω).symm
  have hmD : MeasurableSet D := hmΩ₁.diff hmΩ₂'
  have hint_D : IntegrableOn g₀ D volume := hint_1.mono_set Set.diff_subset
  have hint_2' : IntegrableOn g₀ Ω₂' volume := hint_1.mono_set hsub_Ω
  have hD_zero : ∫ x in D, g₀ x = 0 := by
    have h1 := setIntegral_union (disjoint_sdiff_self_left : Disjoint D Ω₂') hmΩ₂' hint_D hint_2'
    rw [← hΩ₁_union] at h1
    linarith
  have hg_nonneg : ∀ x ∈ D, 0 ≤ g₀ x := by
    intro x ⟨⟨⟨h0, _⟩, hle⟩, _⟩
    have hsin : 0 ≤ Real.sin (x 0) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hcos : 0 ≤ Real.cos (x 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg hsin hcos) (sq_nonneg _)) (sq_nonneg _)
  let Bbox : Set R3 :=
    {x : R3 | Real.pi / 8 < x 0 ∧ x 0 < Real.pi / 4 ∧
      Real.pi / 3 < x 1 ∧ x 1 < 5 * Real.pi / 12 ∧
      Real.pi / 4 < x 2 ∧ x 2 < 3 * Real.pi / 4}
  have hBopen : IsOpen Bbox := by
    refine (isOpen_lt continuous_const (continuous_apply 0)).inter ?_
    refine (isOpen_lt (continuous_apply 0) continuous_const).inter ?_
    refine (isOpen_lt continuous_const (continuous_apply 1)).inter ?_
    refine (isOpen_lt (continuous_apply 1) continuous_const).inter ?_
    exact (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const)
  have hBne : Bbox.Nonempty := by
    refine ⟨![Real.pi / 6, 3 * Real.pi / 8, Real.pi / 2], ?_⟩
    have hpi := Real.pi_pos
    simp only [Bbox, Set.mem_setOf_eq]
    exact ⟨by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hBD : Bbox ⊆ D := by
    rintro x ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩
    have hpi := Real.pi_pos
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, ?_⟩
    rintro ⟨_, h10, _⟩
    linarith
  have hg_Bpos : ∀ x ∈ Bbox, 0 < g₀ x := by
    rintro x ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩
    have hpi := Real.pi_pos
    have hsin0 : 0 < Real.sin (x 0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos0 : 0 < Real.cos (x 0) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos1 : 0 < Real.cos (x 1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin2 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact mul_pos (mul_pos (mul_pos hsin0 hcos0) (sq_pos_of_pos hcos1)) (sq_pos_of_pos hsin2)
  have hBpos : 0 < ∫ x in Bbox, g₀ x :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hBopen.measurableSet (fun x hx => (hg_Bpos x hx).le))
      (hint_D.mono_set hBD).integrable).mpr (by
        have hsub : Bbox ⊆ Function.support g₀ ∩ Bbox :=
          fun x hx => ⟨(hg_Bpos x hx).ne', hx⟩
        exact lt_of_lt_of_le (hBopen.measure_pos volume hBne) (measure_mono hsub))
  have hDpos : 0 < ∫ x in D, g₀ x :=
    lt_of_lt_of_le hBpos
      (setIntegral_mono_set hint_D (ae_restrict_of_forall_mem hmD hg_nonneg) (Filter.Eventually.of_forall hBD))
  exact hDpos.ne' hD_zero

end

end OMA.P_mo_179701

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179701.main) := by
  intro h
  have hres := h OMA.P_mo_179701.Ω₀ OMA.P_mo_179701.S₀ OMA.P_mo_179701.n₀
    OMA.P_mo_179701.ω₀ OMA.P_mo_179701.E₀ OMA.P_mo_179701.B₀
    OMA.P_mo_179701.ω₀_ne_zero
    OMA.P_mo_179701.piecewiseSmooth_Ω₀
    (OMA.P_mo_179701.contDiff_E₀.of_le le_top).contDiffOn
    OMA.P_mo_179701.contDiff_E₀.continuous.continuousOn
    (OMA.P_mo_179701.contDiff_B₀.of_le le_top).contDiffOn
    OMA.P_mo_179701.contDiff_B₀.continuous.continuousOn
    (fun x _ => OMA.P_mo_179701.maxwell_E₀_B₀ x)
    OMA.P_mo_179701.boundary_E₀_B₀
  exact OMA.P_mo_179701.poynting_integral_ne_zero hres
