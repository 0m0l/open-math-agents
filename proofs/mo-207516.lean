import OMAStatements.S_mo_207516
import Mathlib

open OMA.S_mo_207516 MeasureTheory

open scoped Pointwise

namespace OMA.P207516

lemma not_concave (g : ℝ → ℝ) (h0 : g 0 = 1 / 2) (h1 : g 1 = 1 / 2) (hh : g (1 / 2) = 1 / 4) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a : ℝ => (g a) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))) := by
  intro hc
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) * (0 : ℝ) + (1 / 2 : ℝ) * (1 : ℝ) = 1 / 2 := by norm_num
  simp only [smul_eq_mul] at h
  rw [e, h0, h1, hh] at h
  have hlt : ((1 : ℝ) / 4) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) <
      ((1 : ℝ) / 2) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

lemma mixedDisc_two (X Y : Matrix (Fin 2) (Fin 2) ℝ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc 2 (fill 2 1 1 X Y C) =
      (X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0) / 2 := by
  have hm : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 1) : Fin 2 →₀ ℕ) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  have key : Matrix.det (∑ k, (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) •
      (fill 2 1 1 X Y C k).map (MvPolynomial.C : ℝ → MvPolynomial (Fin 2) ℝ)) =
      MvPolynomial.C (X 0 0 * X 1 1 - X 0 1 * X 1 0) * MvPolynomial.X 0 ^ 2
      + MvPolynomial.C (X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0) *
          (MvPolynomial.X 0 * MvPolynomial.X 1)
      + MvPolynomial.C (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * MvPolynomial.X 1 ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.det_fin_two, fill, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_mul]
    simp
    ring
  have c1 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  have c0 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [MvPolynomial.coeff_X_pow, if_neg]
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have c2 : MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [MvPolynomial.coeff_X_pow, if_neg]
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  unfold mixedDisc
  rw [key, hm]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, c0, c1, c2]
  norm_num [Nat.factorial]

lemma mixedVol_two (X Y : Set (Fin 2 → ℝ)) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 X Y C) =
      ((volume (0 : Set (Fin 2 → ℝ))).toReal - (volume X).toReal - (volume Y).toReal
        + (volume (X + Y)).toReal) / 2 := by
  have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  unfold mixedVol
  rw [hp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [fill, Nat.factorial]
  ring

lemma box_add (u v : Fin 2 → ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Set.Icc (0 : Fin 2 → ℝ) u + Set.Icc 0 v = Set.Icc 0 (u + v) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩
  · intro hz
    refine ⟨fun i => min (z i) (u i), ⟨?_, ?_⟩, fun i => z i - min (z i) (u i), ⟨?_, ?_⟩, ?_⟩
    · intro i; exact le_min (hz.1 i) (hu i)
    · intro i; exact min_le_right _ _
    · intro i; simp
    · intro i
      have h2 := hz.2 i
      have h3 := hv i
      simp only [Pi.add_apply, Pi.zero_apply] at h2 h3 ⊢
      rcases le_total (z i) (u i) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · ext i; simp

lemma box_smul (a : ℝ) (ha : 0 ≤ a) (u : Fin 2 → ℝ) (hu : 0 ≤ u) :
    a • Set.Icc (0 : Fin 2 → ℝ) u = Set.Icc 0 (a • u) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Set.zero_smul_set (Set.nonempty_Icc.2 hu), zero_smul, Set.Icc_self, Set.singleton_zero]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i => by simpa using mul_nonneg ha.le (hx.1 i),
        fun i => by simpa using mul_le_mul_of_nonneg_left (hx.2 i) ha.le⟩
    · intro hz
      refine ⟨a⁻¹ • z, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · simpa using mul_nonneg (inv_nonneg.2 ha.le) (hz.1 i)
      · have h2 := hz.2 i
        simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
        rw [inv_mul_le_iff₀ ha]; exact h2
      · simp [smul_smul, ha.ne']

lemma box_vol (u : Fin 2 → ℝ) (hu : 0 ≤ u) :
    (volume (Set.Icc (0 : Fin 2 → ℝ) u)).toReal = u 0 * u 1 := by
  rw [Real.volume_Icc_pi_toReal hu, Fin.prod_univ_two]; simp

lemma box_mixedVol (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1
      (a • Set.Icc (0 : Fin 2 → ℝ) ![0, 1] + (1 - a) • Set.Icc (0 : Fin 2 → ℝ) ![1, 0])
      (a • Set.Icc (0 : Fin 2 → ℝ) ![1, 0] + (1 - a) • Set.Icc (0 : Fin 2 → ℝ) ![0, 1]) C) =
      ((1 - a) ^ 2 + a ^ 2) / 2 := by
  have h01 : (0 : Fin 2 → ℝ) ≤ ![0, 1] := by intro i; fin_cases i <;> simp
  have h10 : (0 : Fin 2 → ℝ) ≤ ![1, 0] := by intro i; fin_cases i <;> simp
  have hb : 0 ≤ 1 - a := by linarith
  have hx := add_nonneg (smul_nonneg ha0 h01) (smul_nonneg hb h10)
  have hy := add_nonneg (smul_nonneg ha0 h10) (smul_nonneg hb h01)
  rw [mixedVol_two, box_smul a ha0 _ h01, box_smul a ha0 _ h10, box_smul _ hb _ h01,
    box_smul _ hb _ h10, box_add _ _ (smul_nonneg ha0 h01) (smul_nonneg hb h10),
    box_add _ _ (smul_nonneg ha0 h10) (smul_nonneg hb h01), box_add _ _ hx hy,
    box_vol _ hx, box_vol _ hy, box_vol _ (add_nonneg hx hy), ← Set.singleton_zero,
    measure_singleton]
  simp
  ring

lemma box_body (u : Fin 2 → ℝ) (hu : 0 ≤ u) : IsBody 2 (Set.Icc (0 : Fin 2 → ℝ) u) :=
  ⟨⟨0, le_rfl, hu⟩, isCompact_Icc, convex_Icc _ _⟩

end OMA.P207516

open OMA.P207516

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  have h01 : (0 : Fin 2 → ℝ) ≤ ![0, 1] := by intro i; fin_cases i <;> simp
  have h10 : (0 : Fin 2 → ℝ) ≤ ![1, 0] := by intro i; fin_cases i <;> simp
  rintro (h | h | h)
  · refine not_concave _ ?_ ?_ ?_ (h 2 1 1 le_rfl le_rfl le_rfl
      (Matrix.diagonal ![0, 1]) (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![1, 0])
      (Matrix.diagonal ![0, 1]) (fun _ => 0)
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
      (Matrix.isSymm_diagonal _) (fun _ => Matrix.isSymm_zero))
    all_goals (rw [mixedDisc_two]; simp; try norm_num)
  · refine not_concave _ ?_ ?_ ?_ (h 2 1 1 le_rfl le_rfl le_rfl
      (Matrix.diagonal ![0, 1]) (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![1, 0])
      (Matrix.diagonal ![0, 1]) (fun _ => 0)
      (Matrix.PosSemidef.diagonal h01) (Matrix.PosSemidef.diagonal h10)
      (Matrix.PosSemidef.diagonal h10) (Matrix.PosSemidef.diagonal h01)
      (fun _ => Matrix.PosSemidef.zero))
    all_goals (rw [mixedDisc_two]; simp; try norm_num)
  · refine not_concave _ ?_ ?_ ?_ (h 2 1 1 le_rfl le_rfl le_rfl
      (Set.Icc 0 ![0, 1]) (Set.Icc 0 ![1, 0]) (Set.Icc 0 ![1, 0]) (Set.Icc 0 ![0, 1])
      (fun _ => Set.Icc 0 0)
      (box_body _ h01) (box_body _ h10) (box_body _ h10) (box_body _ h01)
      (fun _ => box_body _ le_rfl))
    · rw [box_mixedVol 0 (by norm_num) (by norm_num)]; norm_num
    · rw [box_mixedVol 1 (by norm_num) (by norm_num)]; norm_num
    · rw [box_mixedVol (1 / 2) (by norm_num) (by norm_num)]; norm_num
