import OMAStatements.S_mo_207516
import Mathlib

open OMA.S_mo_207516

namespace P207516

open MeasureTheory
open scoped Pointwise

lemma tgt_eq : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) : Fin 2 →₀ ℕ) =
    Finsupp.single 0 1 + Finsupp.single 1 1 := by
  ext i; fin_cases i <;> simp

lemma entry (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (∑ k, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (M k).map (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ)) i j =
      MvPolynomial.monomial (Finsupp.single 0 1) (M 0 i j) +
        MvPolynomial.monomial (Finsupp.single 1 1) (M 1 i j) := by
  simp [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    ← MvPolynomial.C_mul_X_eq_monomial, mul_comm]

lemma disc2 (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc 2 M = (M 0 0 0 * M 1 1 1 + M 1 0 0 * M 0 1 1 - M 0 0 1 * M 1 1 0
      - M 1 0 1 * M 0 1 0) / 2 := by
  unfold mixedDisc
  rw [Matrix.det_fin_two, entry, entry, entry, entry, tgt_eq]
  have h00 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have h11 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have h10 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 =
      Finsupp.single 0 1 + Finsupp.single 1 1 := add_comm _ _
  simp only [add_mul, mul_add, MvPolynomial.monomial_mul, MvPolynomial.coeff_add,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, if_neg h00, if_neg h11, if_pos h10,
    if_pos rfl]
  norm_num
  ring


lemma vol2 (M : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 M = ((volume (M 0 + M 1)).toReal - (volume (M 0)).toReal
      - (volume (M 1)).toReal) / 2 := by
  unfold mixedVol
  rw [Finset.powerset_univ]
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Finset.sum_pair]
  rw [← Set.singleton_zero, measure_singleton]
  simp only [ENNReal.toReal_zero]
  ring

lemma Icc_add (u v : Fin 2 → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Set.Icc 0 u + Set.Icc 0 v = Set.Icc 0 (u + v) := by
  ext x
  simp only [Set.mem_add, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, z, ⟨hz0, hz1⟩, rfl⟩
    exact ⟨add_nonneg hy0 hz0, add_le_add hy1 hz1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => min (x i) (u i), ⟨fun i => le_min (h0 i) (hu i), fun i => min_le_right _ _⟩,
      fun i => x i - min (x i) (u i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sub_nonneg]; exact min_le_left _ _
    · have := h1 i; have := hv i
      simp only [Pi.add_apply, Pi.zero_apply] at *
      rcases le_total (x i) (u i) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · ext i; simp

lemma smul_Icc' (c : ℝ) (hc : 0 < c) (u : Fin 2 → ℝ) :
    c • Set.Icc (0 : Fin 2 → ℝ) u = Set.Icc 0 (c • u) := by
  ext x
  simp only [Set.mem_smul_set, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    exact ⟨fun i => by simpa using mul_nonneg hc.le (hy0 i),
      fun i => by simpa using mul_le_mul_of_nonneg_left (hy1 i) hc.le⟩
  · rintro ⟨h0, h1⟩
    refine ⟨c⁻¹ • x, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simpa using mul_nonneg (inv_nonneg.2 hc.le) (h0 i)
    · have := h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [inv_mul_le_iff₀ hc]; exact this
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

lemma vol_box (u : Fin 2 → ℝ) (hu : 0 ≤ u) : (volume (Set.Icc (0 : Fin 2 → ℝ) u)).toReal = u 0 * u 1 := by
  rw [Real.volume_Icc_pi_toReal hu]
  simp [Fin.prod_univ_two]

lemma isBody (u : Fin 2 → ℝ) (hu : 0 ≤ u) : IsBody 2 (Set.Icc 0 u) :=
  ⟨Set.nonempty_Icc.2 hu, isCompact_Icc, convex_Icc _ _⟩

def e1 : Fin 2 → ℝ := ![1, 0]
def e2 : Fin 2 → ℝ := ![0, 1]

lemma e1_nn : (0 : Fin 2 → ℝ) ≤ e1 := by intro i; fin_cases i <;> simp [e1]
lemma e2_nn : (0 : Fin 2 → ℝ) ≤ e2 := by intro i; fin_cases i <;> simp [e2]

lemma val0 : mixedVol 2 (fill 2 1 1 ((0 : ℝ) • Set.Icc 0 e1 + (1 - 0 : ℝ) • Set.Icc 0 e2)
    ((0 : ℝ) • Set.Icc 0 e2 + (1 - 0 : ℝ) • Set.Icc 0 e1) (fun _ => Set.Icc 0 0)) = 1 / 2 := by
  rw [vol2]
  simp only [fill]
  norm_num
  rw [Set.zero_smul_set (Set.nonempty_Icc.2 e1_nn), Set.zero_smul_set (Set.nonempty_Icc.2 e2_nn),
    zero_add, zero_add, Icc_add _ _ e2_nn e1_nn, vol_box _ (add_nonneg e2_nn e1_nn), vol_box _ e1_nn,
    vol_box _ e2_nn]
  simp [e1, e2]

lemma val1 : mixedVol 2 (fill 2 1 1 ((1 : ℝ) • Set.Icc 0 e1 + (1 - 1 : ℝ) • Set.Icc 0 e2)
    ((1 : ℝ) • Set.Icc 0 e2 + (1 - 1 : ℝ) • Set.Icc 0 e1) (fun _ => Set.Icc 0 0)) = 1 / 2 := by
  rw [vol2]
  simp only [fill]
  norm_num
  rw [Set.zero_smul_set (Set.nonempty_Icc.2 e1_nn), Set.zero_smul_set (Set.nonempty_Icc.2 e2_nn),
    add_zero, add_zero, Icc_add _ _ e1_nn e2_nn, vol_box _ (add_nonneg e1_nn e2_nn), vol_box _ e1_nn,
    vol_box _ e2_nn]
  simp [e1, e2]

lemma valh : mixedVol 2 (fill 2 1 1 ((1 / 2 : ℝ) • Set.Icc 0 e1 + (1 - 1 / 2 : ℝ) • Set.Icc 0 e2)
    ((1 / 2 : ℝ) • Set.Icc 0 e2 + (1 - 1 / 2 : ℝ) • Set.Icc 0 e1) (fun _ => Set.Icc 0 0)) = 1 / 4 := by
  rw [vol2]
  simp only [fill]
  norm_num
  have h1 : (0 : Fin 2 → ℝ) ≤ (1 / 2 : ℝ) • e1 := smul_nonneg (by norm_num) e1_nn
  have h2 : (0 : Fin 2 → ℝ) ≤ (1 / 2 : ℝ) • e2 := smul_nonneg (by norm_num) e2_nn
  rw [smul_Icc' _ (by norm_num), smul_Icc' _ (by norm_num), Icc_add _ _ h1 h2, Icc_add _ _ h2 h1,
    Icc_add _ _ (add_nonneg h1 h2) (add_nonneg h2 h1), vol_box _ (add_nonneg (add_nonneg h1 h2)
    (add_nonneg h2 h1)), vol_box _ (add_nonneg h1 h2), vol_box _ (add_nonneg h2 h1)]
  simp [e1, e2]
  norm_num

lemma ineq : ¬ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) +
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) ≤
    (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))) := by
  intro h
  have hlt : (1 / 4 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) <
      (1 / 2 : ℝ) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

def A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
def A1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

lemma valD (a : ℝ) : mixedDisc 2 (fill 2 1 1 (a • A0 + (1 - a) • A1) (a • A1 + (1 - a) • A0)
    (fun _ => 0)) = (a * a + (1 - a) * (1 - a)) / 2 := by
  rw [disc2]
  simp [fill, A0, A1]

lemma disc_not (P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop) (h0 : P 2 A0) (h1 : P 2 A1)
    (hz : P 2 0) : ¬ DiscConcave P := by
  intro h
  have hc := h 2 1 1 le_rfl le_rfl le_rfl A0 A1 A1 A0 (fun _ => 0) h0 h1 h1 h0 (fun _ => hz)
  have key := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only at key
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by norm_num] at key
  simp only [valD, smul_eq_mul] at key
  rw [show ((0 : ℝ) * 0 + (1 - 0) * (1 - 0)) / 2 = 1 / 2 by norm_num,
    show ((1 : ℝ) * 1 + (1 - 1) * (1 - 1)) / 2 = 1 / 2 by norm_num,
    show ((1 / 2 : ℝ) * (1 / 2) + (1 - 1 / 2) * (1 - 1 / 2)) / 2 = 1 / 4 by norm_num] at key
  exact ineq key

lemma vol_not : ¬ VolConcave := by
  intro h
  have hc := h 2 1 1 le_rfl le_rfl le_rfl (Set.Icc 0 e1) (Set.Icc 0 e2) (Set.Icc 0 e2)
    (Set.Icc 0 e1) (fun _ => Set.Icc 0 0) (isBody _ e1_nn) (isBody _ e2_nn) (isBody _ e2_nn)
    (isBody _ e1_nn) (fun _ => isBody _ le_rfl)
  have key := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  dsimp only at key
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by norm_num] at key
  rw [val0, val1, valh] at key
  simp only [smul_eq_mul] at key
  exact ineq key

end P207516

open P207516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  rintro (h | h | h)
  · exact disc_not _ (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
      (Matrix.isSymm_zero) h
  · refine disc_not _ (Matrix.PosSemidef.diagonal ?_) (Matrix.PosSemidef.diagonal ?_)
      Matrix.PosSemidef.zero h
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
  · exact vol_not h
