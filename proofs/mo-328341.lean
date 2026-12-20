import OMAStatements.S_mo_328341
import Mathlib
-- Credit: @pankajarm

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem sumRange_eq (n : ℕ) (g : ℕ → A) : sumRange n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih, Finset.sum_range_succ]

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [binom, ih, Nat.choose_succ_succ]

/-- univariate translation -/
def P (f : FPS A) : PowerSeries A := PowerSeries.mk f

theorem coeff_P (f : FPS A) (n : ℕ) : coeff n (P f) = f n := by simp [P]

theorem P_inj {f g : FPS A} (h : P f = P g) : f = g := by
  funext n; rw [← coeff_P f n, ← coeff_P g n, h]

theorem P_mul (f g : FPS A) : P (fpsMul f g) = P f * P g := by
  ext n
  rw [coeff_mul, coeff_P, fpsMul, sumRange_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_P]

theorem P_one : P (fpsOne : FPS A) = 1 := by
  ext n; simp [coeff_P, fpsOne, coeff_one]

theorem P_X : P (fpsX : FPS A) = X := by
  ext n; simp [coeff_P, fpsX, coeff_X]

theorem P_zero : P (fpsZero : FPS A) = 0 := by
  ext n; simp [coeff_P, fpsZero]

theorem P_pow (f : FPS A) (k : ℕ) : P (fpsPow f k) = P f ^ k := by
  induction k with
  | zero => simp [fpsPow, P_one]
  | succ k ih => simp [fpsPow, P_mul, ih, pow_succ]

theorem coeff_pow_eq_zero {g : PowerSeries A} (hg : constantCoeff g = 0) {n d : ℕ} (h : n < d) :
    coeff n (g ^ d) = 0 := by
  obtain ⟨g', rfl⟩ := (X_dvd_iff).2 hg
  rw [mul_pow, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

theorem P_comp (f g : FPS A) (hg : g 0 = 0) : P (fpsComp f g) = (P f).subst (P g) := by
  have hc : constantCoeff (P g) = 0 := by simpa [P] using hg
  have hs : HasSubst (P g) := HasSubst.of_constantCoeff_zero' hc
  ext n
  rw [coeff_subst' hs, coeff_P, fpsComp, sumRange_eq]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_P, ← P_pow, coeff_P, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hd (by rw [coeff_pow_eq_zero hc (by omega), smul_zero])

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

/-- bivariate translation -/
def M (F : FPS2 A) : MvPowerSeries (Fin 2) A := fun e => F (e 0) (e 1)

theorem coeff_M (F : FPS2 A) (e : Fin 2 →₀ ℕ) : MvPowerSeries.coeff e (M F) = F (e 0) (e 1) := rfl

noncomputable def mk2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem mk2_zero (a b : ℕ) : mk2 a b 0 = a := by simp [mk2]
@[simp] theorem mk2_one (a b : ℕ) : mk2 a b 1 = b := by simp [mk2]

theorem mk2_eta (e : Fin 2 →₀ ℕ) : mk2 (e 0) (e 1) = e := by
  ext i; fin_cases i <;> simp

theorem M_inj {F G : FPS2 A} (h : M F = M G) : F = G := by
  funext i j
  have := congrArg (MvPowerSeries.coeff (mk2 i j)) h
  simpa [coeff_M] using this

theorem sum_antidiag2 (e : Fin 2 →₀ ℕ) (φ : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → A) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, φ p.1 p.2 =
      ∑ a ∈ Finset.range (e 0 + 1), ∑ b ∈ Finset.range (e 1 + 1),
        φ (mk2 a b) (mk2 (e 0 - a) (e 1 - b)) := by
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun p => (p.1 0, p.1 1))
    (fun ab => (mk2 ab.1 ab.2, mk2 (e 0 - ab.1) (e 1 - ab.2)))
  · intro p hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 := congrArg (· 0) hp
    have h1 := congrArg (· 1) hp
    simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_range] at hab
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i; fin_cases i <;> simp <;> omega
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 := congrArg (· 0) hp
    have h1 := congrArg (· 1) hp
    simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
    simp only [mk2_eta, Prod.mk.injEq, true_and]
    ext i; fin_cases i <;> simp <;> omega
  · intro ab _
    simp
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h0 := congrArg (· 0) hp
    have h1 := congrArg (· 1) hp
    simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
    congr 1
    · exact (mk2_eta p1).symm
    · ext i; fin_cases i <;> simp <;> omega

theorem M_mul (F G : FPS2 A) : M (fps2Mul F G) = M F * M G := by
  ext e
  rw [MvPowerSeries.coeff_mul, sum_antidiag2 e (fun p1 p2 => MvPowerSeries.coeff p1 (M F) * MvPowerSeries.coeff p2 (M G)), coeff_M, fps2Mul, sumRange_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumRange_eq]
  simp [coeff_M]

theorem M_one : M (fps2One : FPS2 A) = 1 := by
  ext e
  rw [coeff_M, MvPowerSeries.coeff_one, fps2One]
  by_cases h : e = 0
  · subst h; simp
  · have : ¬ (e 0 = 0 ∧ e 1 = 0) := by
      rintro ⟨h0, h1⟩; apply h; ext i; fin_cases i <;> simp [h0, h1]
    simp [h, this]

theorem M_pow (F : FPS2 A) (k : ℕ) : M (fps2Pow F k) = M F ^ k := by
  induction k with
  | zero => simp [fps2Pow, M_one]
  | succ k ih => simp [fps2Pow, M_mul, ih, pow_succ]

theorem const_M (F : FPS2 A) : MvPowerSeries.constantCoeff (M F) = F 0 0 := rfl

theorem degree_fin2 (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_eq_sum]; simp [Fin.sum_univ_two]

theorem coeff_pow_eq_zero2 {G : MvPowerSeries (Fin 2) A} (hG : MvPowerSeries.constantCoeff G = 0)
    {e : Fin 2 →₀ ℕ} {d : ℕ} (h : e 0 + e 1 < d) : MvPowerSeries.coeff e (G ^ d) = 0 := by
  apply MvPowerSeries.coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hG)
  rw [degree_fin2]; exact_mod_cast h

theorem M_comp2 (f : FPS A) (F : FPS2 A) (hF : F 0 0 = 0) :
    M (fpsComp2 f F) = (P f).subst (M F) := by
  have hc : MvPowerSeries.constantCoeff (M F) = 0 := hF
  have hs : HasSubst (M F) := HasSubst.of_constantCoeff_zero hc
  ext e
  rw [coeff_subst hs, coeff_M, fpsComp2, sumRange_eq]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (e 0 + e 1 + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_P, ← M_pow, coeff_M, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hd (by rw [coeff_pow_eq_zero2 hc (by omega), smul_zero])

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem mk2_eq_single0 (a b : ℕ) : mk2 a b = Finsupp.single 0 a ↔ b = 0 := by
  constructor
  · intro h; have := congrArg (· 1) h; simpa using this
  · rintro rfl; simp [mk2]

theorem mk2_eq_single1 (a b : ℕ) : mk2 a b = Finsupp.single 1 b ↔ a = 0 := by
  constructor
  · intro h; have := congrArg (· 0) h; simpa using this
  · rintro rfl; simp [mk2]

theorem coeff_sep (U V : PowerSeries A) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (U.subst (MvPowerSeries.X (0 : Fin 2)) *
      V.subst (MvPowerSeries.X (1 : Fin 2))) = coeff (e 0) U * coeff (e 1) V := by
  rw [MvPowerSeries.coeff_mul, sum_antidiag2 e (fun p1 p2 =>
    MvPowerSeries.coeff p1 (U.subst (MvPowerSeries.X (0 : Fin 2))) *
      MvPowerSeries.coeff p2 (V.subst (MvPowerSeries.X (1 : Fin 2))))]
  simp only [coeff_subst_single, mk2_zero, mk2_one, mk2_eq_single0, mk2_eq_single1]
  rw [Finset.sum_eq_single (e 0)]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b _
    have : e 0 - a ≠ 0 := by simp at ha; omega
    simp [this]
  · intro h; simp at h

theorem finsum_box (φ : (Fin 2 →₀ ℕ) → A) (m0 m1 : ℕ)
    (h : ∀ d, φ d ≠ 0 → d 0 ≤ m0 ∧ d 1 ≤ m1) :
    ∑ᶠ d, φ d = ∑ a ∈ Finset.range (m0 + 1), ∑ b ∈ Finset.range (m1 + 1), φ (mk2 a b) := by
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (m0 + 1) ×ˢ Finset.range (m1 + 1)).image
    (fun ab => mk2 ab.1 ab.2))]
  · rw [Finset.sum_image, Finset.sum_product]
    intro x _ y _ hxy
    have h0 := congrArg (· 0) hxy
    have h1 := congrArg (· 1) hxy
    simp only [mk2_zero, mk2_one] at h0 h1
    exact Prod.ext h0 h1
  · intro d hd
    have := h d hd
    simp only [Finset.coe_image, Finset.coe_product, Finset.coe_range, Set.mem_image,
      Set.mem_prod, Set.mem_Iio, Prod.exists]
    exact ⟨d 0, d 1, ⟨by omega, by omega⟩, mk2_eta d⟩

/-- substitution family for `F(g1(X), g2(Y))` -/
noncomputable def sepFam (g1 g2 : FPS A) : Fin 2 → MvPowerSeries (Fin 2) A :=
  ![(P g1).subst (MvPowerSeries.X (0 : Fin 2)), (P g2).subst (MvPowerSeries.X (1 : Fin 2))]

theorem const_P (g : FPS A) : constantCoeff (P g) = g 0 := by
  simp [P]

theorem sepFam_hasSubst (g1 g2 : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    MvPowerSeries.HasSubst (sepFam g1 g2) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  fin_cases s
  · simp only [sepFam]
    exact constantCoeff_subst_eq_zero (by simp) _ (by simpa [P] using h1)
  · simp only [sepFam]
    exact constantCoeff_subst_eq_zero (by simp) _ (by simpa [P] using h2)

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem prod_sep (g1 g2 : FPS A) (d : Fin 2 →₀ ℕ) :
    (d.prod fun s n => sepFam g1 g2 s ^ n) =
      ((P g1) ^ (d 0)).subst (MvPowerSeries.X (0 : Fin 2)) *
        ((P g2) ^ (d 1)).subst (MvPowerSeries.X (1 : Fin 2)) := by
  rw [Finsupp.prod_fintype d _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [sepFam, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [subst_pow (HasSubst.X _), subst_pow (HasSubst.X _)]

theorem M_pre (F : FPS2 A) (g1 g2 : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    M (fps2PreComp F g1 g2) = MvPowerSeries.subst (sepFam g1 g2) (M F) := by
  have hc1 : constantCoeff (P g1) = 0 := by simpa [P] using h1
  have hc2 : constantCoeff (P g2) = 0 := by simpa [P] using h2
  ext e
  rw [MvPowerSeries.coeff_subst (sepFam_hasSubst g1 g2 h1 h2)]
  simp only [prod_sep, coeff_sep, coeff_M, smul_eq_mul]
  rw [finsum_box _ (e 0) (e 1)]
  · simp only [fps2PreComp, sumRange_eq, mk2_zero, mk2_one, ← P_pow, coeff_P]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · intro d hd
    constructor
    · by_contra hlt
      apply hd
      rw [coeff_pow_eq_zero hc1 (by omega)]; simp
    · by_contra hlt
      apply hd
      rw [coeff_pow_eq_zero hc2 (by omega)]; simp

/-- substitution family for `F(g1(X), g2(X))` -/
noncomputable def diagFam (g1 g2 : FPS A) : Fin 2 → PowerSeries A := ![P g1, P g2]

theorem diagFam_hasSubst (g1 g2 : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    MvPowerSeries.HasSubst (diagFam g1 g2) := by
  have hc1 : constantCoeff (P g1) = 0 := by simpa [P] using h1
  have hc2 : constantCoeff (P g2) = 0 := by simpa [P] using h2
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  fin_cases s
  · exact hc1
  · exact hc2

theorem P_diag (F : FPS2 A) (g1 g2 : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    P (fps2Diag F g1 g2) = MvPowerSeries.subst (diagFam g1 g2) (M F) := by
  have hc1 : constantCoeff (P g1) = 0 := by simpa [P] using h1
  have hc2 : constantCoeff (P g2) = 0 := by simpa [P] using h2
  ext n
  rw [coeff_P, PowerSeries.coeff, MvPowerSeries.coeff_subst (diagFam_hasSubst g1 g2 h1 h2)]
  have hprod : ∀ d : Fin 2 →₀ ℕ, (d.prod fun s k => diagFam g1 g2 s ^ k) =
      P g1 ^ (d 0) * P g2 ^ (d 1) := by
    intro d
    rw [Finsupp.prod_fintype d _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [diagFam]
  simp only [hprod, coeff_M, smul_eq_mul]
  rw [finsum_box _ n n]
  · simp only [fps2Diag, sumRange_eq, mk2_zero, mk2_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← P_pow, ← P_pow, ← P_mul, ← PowerSeries.coeff, coeff_P]
  · intro d hd
    constructor
    · by_contra hlt
      apply hd
      rw [← PowerSeries.coeff, coeff_mul]
      rw [Finset.sum_eq_zero]; · simp
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_pow_eq_zero hc1 (by omega), zero_mul]
    · by_contra hlt
      apply hd
      rw [← PowerSeries.coeff, coeff_mul]
      rw [Finset.sum_eq_zero]; · simp
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_pow_eq_zero hc2 (by omega), mul_zero]

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem hasSubst_P {g : FPS A} (h : g 0 = 0) : HasSubst (P g) :=
  HasSubst.of_constantCoeff_zero' (by simpa [P] using h)

theorem hasSubst_M {F : FPS2 A} (h : F 0 0 = 0) : HasSubst (M F) :=
  HasSubst.of_constantCoeff_zero (by rw [const_M]; exact h)

theorem comp_00 (f h : FPS A) (hf : f 0 = 0) : fpsComp f h 0 = 0 := by
  simp [fpsComp, sumRange, hf]

theorem comp2_00 (f : FPS A) (F : FPS2 A) (hf : f 0 = 0) : fpsComp2 f F 0 0 = 0 := by
  simp [fpsComp2, sumRange, hf]

theorem pre_00 (F : FPS2 A) (g1 g2 : FPS A) (hF : F 0 0 = 0) : fps2PreComp F g1 g2 0 0 = 0 := by
  simp [fps2PreComp, sumRange, hF]

theorem diag_00 (F : FPS2 A) (g1 g2 : FPS A) (hF : F 0 0 = 0) : fps2Diag F g1 g2 0 = 0 := by
  simp [fps2Diag, sumRange, hF]

theorem X_00 : (fpsX : FPS A) 0 = 0 := by simp [fpsX]

theorem zero_00 : (fpsZero : FPS A) 0 = 0 := rfl

/-- A1 -/
theorem comp_assoc (f g h : FPS A) (hg : g 0 = 0) (hh : h 0 = 0) :
    fpsComp (fpsComp f g) h = fpsComp f (fpsComp g h) := by
  apply P_inj
  rw [P_comp _ _ hh, P_comp _ _ hg, P_comp _ _ (comp_00 g h hg), P_comp _ _ hh,
    subst_comp_subst_apply (hasSubst_P hg) (hasSubst_P hh)]

/-- A2 -/
theorem comp2_assoc (f g : FPS A) (F : FPS2 A) (hg : g 0 = 0) (hF : F 0 0 = 0) :
    fpsComp2 (fpsComp f g) F = fpsComp2 f (fpsComp2 g F) := by
  apply M_inj
  rw [M_comp2 _ _ hF, P_comp _ _ hg, M_comp2 _ _ (comp2_00 g F hg), M_comp2 _ _ hF,
    subst_comp_subst_apply (hasSubst_P hg) (hasSubst_M hF)]

/-- A3 -/
theorem comp2_pre (h : FPS A) (F : FPS2 A) (g1 g2 : FPS A) (hF : F 0 0 = 0)
    (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    fpsComp2 h (fps2PreComp F g1 g2) = fps2PreComp (fpsComp2 h F) g1 g2 := by
  apply M_inj
  rw [M_comp2 _ _ (pre_00 F g1 g2 hF), M_pre _ _ _ h1 h2, M_pre _ _ _ h1 h2, M_comp2 _ _ hF,
    subst_def, subst_def, MvPowerSeries.subst_comp_subst_apply (hasSubst_M hF).const
      (sepFam_hasSubst g1 g2 h1 h2)]

theorem subst_sep0 (g1 g2 u : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) (hu : u 0 = 0) :
    MvPowerSeries.subst (sepFam g1 g2) ((P u).subst (MvPowerSeries.X (R := A) (0 : Fin 2))) =
      (P (fpsComp u g1)).subst (MvPowerSeries.X (R := A) (0 : Fin 2)) := by
  rw [subst_def, MvPowerSeries.subst_comp_subst_apply (HasSubst.X (S := A) (0 : Fin 2)).const
    (sepFam_hasSubst g1 g2 h1 h2), MvPowerSeries.subst_X (sepFam_hasSubst g1 g2 h1 h2),
    P_comp _ _ h1, ← subst_def]
  simp only [sepFam, Matrix.cons_val_zero]
  rw [subst_comp_subst_apply (hasSubst_P h1) (HasSubst.X (S := A) (0 : Fin 2))]

theorem subst_sep1 (g1 g2 u : FPS A) (h1 : g1 0 = 0) (h2 : g2 0 = 0) (hu : u 0 = 0) :
    MvPowerSeries.subst (sepFam g1 g2) ((P u).subst (MvPowerSeries.X (R := A) (1 : Fin 2))) =
      (P (fpsComp u g2)).subst (MvPowerSeries.X (R := A) (1 : Fin 2)) := by
  rw [subst_def, MvPowerSeries.subst_comp_subst_apply (HasSubst.X (S := A) (1 : Fin 2)).const
    (sepFam_hasSubst g1 g2 h1 h2), MvPowerSeries.subst_X (sepFam_hasSubst g1 g2 h1 h2),
    P_comp _ _ h2, ← subst_def]
  simp only [sepFam, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [subst_comp_subst_apply (hasSubst_P h2) (HasSubst.X (S := A) (1 : Fin 2))]

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

/-- A4 -/
theorem pre_pre (F : FPS2 A) (g1 g2 h1 h2 : FPS A) (hF : F 0 0 = 0) (hg1 : g1 0 = 0)
    (hg2 : g2 0 = 0) (hh1 : h1 0 = 0) (hh2 : h2 0 = 0) :
    fps2PreComp (fps2PreComp F g1 g2) h1 h2 = fps2PreComp F (fpsComp g1 h1) (fpsComp g2 h2) := by
  apply M_inj
  rw [M_pre _ _ _ hh1 hh2, M_pre _ _ _ hg1 hg2, M_pre _ _ _ (comp_00 _ _ hg1) (comp_00 _ _ hg2),
    MvPowerSeries.subst_comp_subst_apply (sepFam_hasSubst g1 g2 hg1 hg2)
      (sepFam_hasSubst h1 h2 hh1 hh2)]
  congr 1
  funext s
  fin_cases s
  · exact subst_sep0 h1 h2 g1 hh1 hh2 hg1
  · exact subst_sep1 h1 h2 g2 hh1 hh2 hg2

/-- D1 -/
theorem comp_diag (f : FPS A) (F : FPS2 A) (g1 g2 : FPS A) (hF : F 0 0 = 0)
    (h1 : g1 0 = 0) (h2 : g2 0 = 0) :
    fpsComp f (fps2Diag F g1 g2) = fps2Diag (fpsComp2 f F) g1 g2 := by
  apply P_inj
  rw [P_comp _ _ (diag_00 F g1 g2 hF), P_diag _ _ _ h1 h2, P_diag _ _ _ h1 h2, M_comp2 _ _ hF,
    subst_def, subst_def, MvPowerSeries.subst_comp_subst_apply (hasSubst_M hF).const
      (diagFam_hasSubst g1 g2 h1 h2)]

/-- D2 -/
theorem diag_pre (F : FPS2 A) (g1 g2 h1 h2 : FPS A) (hF : F 0 0 = 0) (hg1 : g1 0 = 0)
    (hg2 : g2 0 = 0) (hh1 : h1 0 = 0) (hh2 : h2 0 = 0) :
    fps2Diag (fps2PreComp F g1 g2) h1 h2 = fps2Diag F (fpsComp g1 h1) (fpsComp g2 h2) := by
  apply P_inj
  rw [P_diag _ _ _ hh1 hh2, P_diag _ _ _ (comp_00 _ _ hg1) (comp_00 _ _ hg2),
    M_pre _ _ _ hg1 hg2, MvPowerSeries.subst_comp_subst_apply (sepFam_hasSubst g1 g2 hg1 hg2)
      (diagFam_hasSubst h1 h2 hh1 hh2)]
  congr 1
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show MvPowerSeries.subst (diagFam h1 h2) ((P g1).subst (MvPowerSeries.X (R := A) (0 : Fin 2)))
      = P (fpsComp g1 h1)
    rw [subst_def, MvPowerSeries.subst_comp_subst_apply (HasSubst.X (S := A) (0 : Fin 2)).const
      (diagFam_hasSubst h1 h2 hh1 hh2), MvPowerSeries.subst_X (diagFam_hasSubst h1 h2 hh1 hh2),
      ← subst_def, P_comp _ _ hh1]
    rfl
  · show MvPowerSeries.subst (diagFam h1 h2) ((P g2).subst (MvPowerSeries.X (R := A) (1 : Fin 2)))
      = P (fpsComp g2 h2)
    rw [subst_def, MvPowerSeries.subst_comp_subst_apply (HasSubst.X (S := A) (1 : Fin 2)).const
      (diagFam_hasSubst h1 h2 hh1 hh2), MvPowerSeries.subst_X (diagFam_hasSubst h1 h2 hh1 hh2),
      ← subst_def, P_comp _ _ hh2]
    rfl

/-- D3 -/
theorem diag_comp (F : FPS2 A) (g1 g2 h : FPS A) (hF : F 0 0 = 0) (hg1 : g1 0 = 0)
    (hg2 : g2 0 = 0) (hh : h 0 = 0) :
    fpsComp (fps2Diag F g1 g2) h = fps2Diag F (fpsComp g1 h) (fpsComp g2 h) := by
  apply P_inj
  rw [P_comp _ _ hh, P_diag _ _ _ hg1 hg2, P_diag _ _ _ (comp_00 _ _ hg1) (comp_00 _ _ hg2),
    subst_def, MvPowerSeries.subst_comp_subst_apply (diagFam_hasSubst g1 g2 hg1 hg2)
      (hasSubst_P hh).const]
  congr 1
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show MvPowerSeries.subst (fun _ => P h) (P g1) = P (fpsComp g1 h)
    rw [P_comp _ _ hh, subst_def]
  · show MvPowerSeries.subst (fun _ => P h) (P g2) = P (fpsComp g2 h)
    rw [P_comp _ _ hh, subst_def]

/-- embedding of a univariate series as a series in `X` only -/
def emb (h : FPS A) : FPS2 A := fun i j => if j = 0 then h i else 0

theorem M_emb (h : FPS A) : M (emb h) = (P h).subst (MvPowerSeries.X (R := A) (0 : Fin 2)) := by
  ext e
  rw [coeff_subst_single, coeff_M, emb, coeff_P]
  have : e = Finsupp.single 0 (e 0) ↔ e 1 = 0 := by
    constructor
    · intro h; have := congrArg (· 1) h; simpa using this
    · intro h; ext i; fin_cases i <;> simp [h]
  by_cases h1 : e 1 = 0
  · rw [if_pos (this.2 h1), if_pos h1]
  · rw [if_neg (mt this.1 h1), if_neg h1]

theorem diag_emb (h : FPS A) : fps2Diag (emb h) fpsX fpsZero = h := by
  apply P_inj
  rw [P_diag _ _ _ X_00 zero_00, M_emb, subst_def,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X (S := A) (0 : Fin 2)).const
      (diagFam_hasSubst _ _ X_00 zero_00), MvPowerSeries.subst_X (diagFam_hasSubst _ _ X_00 zero_00),
    ← subst_def]
  simp only [diagFam, Matrix.cons_val_zero, P_X, X_subst]

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem powcoeff_diag (g : FPS A) (hg0 : g 0 = 0) (m : ℕ) : fpsPow g m m = (g 1) ^ m := by
  have hc : constantCoeff (P g) = 0 := by simpa [P] using hg0
  obtain ⟨g', hg'⟩ := (X_dvd_iff).2 hc
  have h1 : g 1 = constantCoeff g' := by
    rw [← coeff_P g 1, hg', coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [← coeff_P (fpsPow g m) m, P_pow, hg', mul_pow, coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, h1]

theorem pre_coeff_diff (F F' : FPS2 A) (g : FPS A) (hg0 : g 0 = 0) (n i j : ℕ) (hij : i + j = n)
    (hlow : ∀ a b, a + b < n → F a b = F' a b) :
    fps2PreComp F g g i j - fps2PreComp F' g g i j = (F i j - F' i j) * (g 1) ^ n := by
  simp only [fps2PreComp, sumRange_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [powcoeff_diag g hg0, powcoeff_diag g hg0, ← hij, pow_add]; ring
    · intro b hb hbj
      have hb' : b < j := by simp at hb; omega
      rw [hlow i b (by omega)]; ring
    · intro h; simp at h
  · intro a ha hai
    apply Finset.sum_eq_zero
    intro b hb
    have ha' : a < i := by simp at ha; omega
    have hb' : b ≤ j := by simp at hb; omega
    rw [hlow a b (by omega)]; ring
  · intro h; simp at h

theorem pow_coeff_eq (G G' : MvPowerSeries (Fin 2) A) (hG : MvPowerSeries.constantCoeff G = 0)
    (hG' : MvPowerSeries.constantCoeff G' = 0) (n : ℕ)
    (hlow : ∀ d : Fin 2 →₀ ℕ, d.degree < n → MvPowerSeries.coeff d G = MvPowerSeries.coeff d G')
    (k : ℕ) (hk : 2 ≤ k) (e : Fin 2 →₀ ℕ) (he : e.degree ≤ n) :
    MvPowerSeries.coeff e (G ^ k) = MvPowerSeries.coeff e (G' ^ k) := by
  rw [← sub_eq_zero, ← map_sub, ← geom_sum₂_mul]
  apply MvPowerSeries.coeff_of_lt_order
  have h1 : 1 ≤ (∑ i ∈ Finset.range k, G ^ i * G' ^ (k - 1 - i)).order := by
    rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow, hG, hG']
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [zero_pow (by omega : k - 1 - i ≠ 0), mul_zero]
    · rw [zero_pow (by omega : i ≠ 0), zero_mul]
  have h2 : (n : ℕ∞) ≤ (G - G').order := by
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sub, hlow d hd, sub_self]
  have h3 := MvPowerSeries.le_order_mul (f := ∑ i ∈ Finset.range k, G ^ i * G' ^ (k - 1 - i))
    (g := G - G')
  have h4 : ((e.degree : ℕ) : ℕ∞) < 1 + n := by
    have : e.degree < 1 + n := by omega
    exact_mod_cast this
  calc ((e.degree : ℕ) : ℕ∞) < 1 + n := h4
    _ ≤ _ := add_le_add h1 h2
    _ ≤ _ := h3

theorem pow1 (F : FPS2 A) (i j : ℕ) : fps2Pow F 1 i j = F i j := by
  have := congrArg (MvPowerSeries.coeff (mk2 i j)) (M_pow F 1)
  simpa [coeff_M] using this

theorem comp2_coeff_diff (f : FPS A) (F F' : FPS2 A) (h00 : F 0 0 = 0) (h00' : F' 0 0 = 0)
    (n i j : ℕ) (hn : 1 ≤ n) (hij : i + j = n) (hlow : ∀ a b, a + b < n → F a b = F' a b) :
    fpsComp2 f F i j - fpsComp2 f F' i j = f 1 * (F i j - F' i j) := by
  simp only [fpsComp2, sumRange_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · rw [pow1, pow1]; ring
  · intro k _ hk1
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : k = 0 := by omega
      subst this; simp [fps2Pow]
    · have := pow_coeff_eq (M F) (M F') h00 h00' n (fun d hd => by
        rw [coeff_M, coeff_M]; rw [degree_fin2] at hd; exact hlow _ _ hd) k hk (mk2 i j)
        (by rw [degree_fin2]; simp; omega)
      rw [← M_pow, ← M_pow, coeff_M, coeff_M] at this
      simp only [mk2_zero, mk2_one] at this
      rw [this]; ring
  · intro h; simp at h; omega

theorem lt_unique {π : A} {q : ℕ} (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (F F' : FPS2 A)
    (h00 : F 0 0 = 0) (h00' : F' 0 0 = 0) (h10 : F 1 0 = F' 1 0) (h01 : F 0 1 = F' 0 1)
    (hF : fpsComp2 f F = fps2PreComp F g g) (hF' : fpsComp2 f F' = fps2PreComp F' g g) :
    F = F' := by
  suffices key : ∀ n, ∀ i j, i + j = n → F i j = F' i j by
    funext i j; exact key _ i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hij
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rcases i with _ | _ | i <;> rcases j with _ | _ | j
      all_goals first | omega | simp_all
    · have hlow : ∀ a b, a + b < n → F a b = F' a b := fun a b hab => ih _ hab a b rfl
      have e1 := comp2_coeff_diff f F F' h00 h00' n i j (by omega) hij hlow
      have e2 := pre_coeff_diff F F' g hg.1 n i j hij hlow
      have eF := congrFun (congrFun hF i) j
      have eF' := congrFun (congrFun hF' i) j
      rw [hf.2.1] at e1
      rw [hg.2.1] at e2
      have hD : π * ((1 - π ^ (n - 1)) * (F i j - F' i j)) = 0 := by
        have hp : π ^ n = π * π ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hp] at e2
        linear_combination -e1 + e2 + eF - eF'
      have hD2 := hR.2.1 _ hD
      obtain ⟨u, hu⟩ := hR.2.2.1 (n - 1) (by omega)
      linear_combination (-u) * hD2 - (F i j - F' i j) * hu

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem comp2_dep (f : FPS A) (F F' : FPS2 A) (h00 : F 0 0 = 0) (h00' : F' 0 0 = 0) (n : ℕ)
    (hag : ∀ a b, a + b ≤ n → F a b = F' a b) (i j : ℕ) (hij : i + j ≤ n) :
    fpsComp2 f F i j = fpsComp2 f F' i j := by
  simp only [fpsComp2, sumRange_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases k with _ | k
    · rfl
    · have : k = 0 := by omega
      subst this
      rw [pow1, pow1, hag i j hij]
  · have := pow_coeff_eq (M F) (M F') h00 h00' (n + 1) (fun d hd => by
      rw [coeff_M, coeff_M]; rw [degree_fin2] at hd; exact hag _ _ (by omega)) k hk (mk2 i j)
      (by rw [degree_fin2]; simp; omega)
    rw [← M_pow, ← M_pow, coeff_M, coeff_M] at this
    simpa using this

theorem pre_dep (F F' : FPS2 A) (g1 g2 : FPS A) (n : ℕ)
    (hag : ∀ a b, a + b ≤ n → F a b = F' a b) (i j : ℕ) (hij : i + j ≤ n) :
    fps2PreComp F g1 g2 i j = fps2PreComp F' g1 g2 i j := by
  simp only [fps2PreComp, sumRange_eq]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_range] at ha hb
  rw [hag a b (by omega)]

def Z2 : FPS2 A := fun _ _ => 0

theorem M_Z2 : M (Z2 : FPS2 A) = 0 := by
  ext e; rw [coeff_M]; simp [Z2]

theorem comp2_Z2 (f : FPS A) (hf : f 0 = 0) : fpsComp2 f (Z2 : FPS2 A) = Z2 := by
  apply M_inj
  rw [M_comp2 _ _ rfl, M_Z2, subst_zero_of_constantCoeff_zero (by simpa [P] using hf)]

theorem pre_Z2 (g1 g2 : FPS A) : fps2PreComp (Z2 : FPS2 A) g1 g2 = Z2 := by
  funext i j; simp [fps2PreComp, sumRange_eq, Z2]

/-- equation holds in degrees `≤ n` -/
def Good (f g : FPS A) (a b : A) (n : ℕ) (F : FPS2 A) : Prop :=
  F 0 0 = 0 ∧ F 1 0 = a ∧ F 0 1 = b ∧
    ∀ i j, i + j ≤ n → fpsComp2 f F i j = fps2PreComp F g g i j

theorem good_one {π : A} {q : ℕ} (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (F : FPS2 A)
    (h00 : F 0 0 = 0) (i j : ℕ) (hij : i + j ≤ 1) :
    fpsComp2 f F i j = fps2PreComp F g g i j := by
  rcases Nat.lt_or_ge (i + j) 1 with h | h
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    rw [comp2_00 _ _ hf.1, pre_00 _ _ _ h00]
  · have hlow : ∀ a b, a + b < 1 → F a b = (Z2 : FPS2 A) a b := by
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb; exact h00
    have e1 := comp2_coeff_diff f F Z2 h00 rfl 1 i j le_rfl (by omega) hlow
    have e2 := pre_coeff_diff F Z2 g hg.1 1 i j (by omega) hlow
    rw [comp2_Z2 f hf.1] at e1
    rw [pre_Z2] at e2
    simp only [Z2, sub_zero, pow_one] at e1 e2
    rw [e1, e2, hf.2.1, hg.2.1, mul_comm]

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem step {π : A} {q : ℕ} (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    (hfrob : ∀ F : FPS2 A, F 0 0 = 0 → ∀ i j, ∃ t, fpsComp2 f F i j - fps2PreComp F g g i j = π * t)
    (a b : A) (n : ℕ) (hn : 1 ≤ n) (F : FPS2 A) (hF : Good f g a b n F) :
    ∃ F', Good f g a b (n + 1) F' ∧ ∀ i j, i + j ≤ n → F' i j = F i j := by
  obtain ⟨u, hu⟩ := hR.2.2.1 n hn
  choose t ht using hfrob F hF.1
  let F' : FPS2 A := fun i j => if i + j = n + 1 then F i j + t i j * u else F i j
  have hagr : ∀ i j, i + j ≤ n → F' i j = F i j := by
    intro i j hij
    simp only [F', if_neg (show ¬ i + j = n + 1 by omega)]
  have h00 : F' 0 0 = 0 := by rw [hagr 0 0 (by omega)]; exact hF.1
  refine ⟨F', ⟨h00, ?_, ?_, ?_⟩, hagr⟩
  · rw [hagr 1 0 (by omega)]; exact hF.2.1
  · rw [hagr 0 1 (by omega)]; exact hF.2.2.1
  · intro i j hij
    rcases Nat.lt_or_ge (i + j) (n + 1) with hlt | hge
    · rw [comp2_dep f F' F h00 hF.1 n hagr i j (by omega),
        pre_dep F' F g g n hagr i j (by omega)]
      exact hF.2.2.2 i j (by omega)
    · have hij' : i + j = n + 1 := by omega
      have hlow : ∀ a b, a + b < n + 1 → F' a b = F a b := fun a b h => hagr a b (by omega)
      have e1 := comp2_coeff_diff f F' F h00 hF.1 (n + 1) i j (by omega) hij' hlow
      have e2 := pre_coeff_diff F' F g hg.1 (n + 1) i j hij' hlow
      have hv : F' i j = F i j + t i j * u := by simp only [F', if_pos hij']
      rw [hv, hf.2.1] at e1
      rw [hv, hg.2.1] at e2
      linear_combination e1 - e2 + ht i j - (π * t i j) * hu

def Lin (a b : A) : FPS2 A := fun i j => if i = 1 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else 0

theorem lt_exists {π : A} {q : ℕ} (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    (hfrob : ∀ F : FPS2 A, F 0 0 = 0 → ∀ i j, ∃ t, fpsComp2 f F i j - fps2PreComp F g g i j = π * t)
    (a b : A) :
    ∃ F : FPS2 A, F 0 0 = 0 ∧ F 1 0 = a ∧ F 0 1 = b ∧ fpsComp2 f F = fps2PreComp F g g := by
  have hL : Good f g a b 1 (Lin a b) := by
    have h00 : Lin a b 0 0 = 0 := by simp [Lin]
    refine ⟨h00, by simp [Lin], by simp [Lin], ?_⟩
    exact fun i j hij => good_one f g hf hg _ h00 i j hij
  choose nxt hnxt using fun (n : ℕ) (hn : 1 ≤ n) (F : FPS2 A) (hF : Good f g a b n F) =>
    step hR f g hf hg hfrob a b n hn F hF
  let seq : (m : ℕ) → {F : FPS2 A // Good f g a b (m + 1) F} := fun m =>
    Nat.rec ⟨Lin a b, hL⟩ (fun m S => ⟨nxt (m + 1) (by omega) S.1 S.2,
      (hnxt (m + 1) (by omega) S.1 S.2).1⟩) m
  have hseq : ∀ m, ∀ i j, i + j ≤ m + 1 → (seq (m + 1)).1 i j = (seq m).1 i j := by
    intro m i j hij
    exact (hnxt (m + 1) (by omega) (seq m).1 (seq m).2).2 i j hij
  have hstab : ∀ k m, ∀ i j, i + j ≤ m + 1 → (seq (m + k)).1 i j = (seq m).1 i j := by
    intro k
    induction k with
    | zero => intro m i j _; rfl
    | succ k ih =>
      intro m i j hij
      rw [show m + (k + 1) = (m + k) + 1 by omega, hseq (m + k) i j (by omega), ih m i j hij]
  let G : FPS2 A := fun i j => (seq (i + j)).1 i j
  have hG : ∀ n, ∀ i j, i + j ≤ n → G i j = (seq n).1 i j := by
    intro n i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact (hstab k (i + j) i j (by omega)).symm
  have hG00 : G 0 0 = 0 := (seq 0).2.1
  refine ⟨G, hG00, (seq 1).2.2.1, (seq 1).2.2.2.1, ?_⟩
  funext i j
  have hag := hG (i + j)
  rw [comp2_dep f G (seq (i + j)).1 hG00 (seq (i + j)).2.1 (i + j) hag i j le_rfl,
    pre_dep G (seq (i + j)).1 g g (i + j) hag i j le_rfl]
  exact (seq (i + j)).2.2.2.2 i j (by omega)

end P328341T

namespace P328341T
open OMA.S_mo_328341

section Frob

variable {Q : Type} [CommRing Q] {q : ℕ}

theorem frob_add (hq : 1 ≤ q) (hbin : ∀ k, 0 < k → k < q → (q.choose k : Q) = 0)
    {B : Type} [CommRing B] [Algebra Q B] (x y : B) : (x + y) ^ q = x ^ q + y ^ q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ m ∈ Finset.range r, x ^ (m + 1) * y ^ (r + 1 - (m + 1)) *
      ((r + 1).choose (m + 1) : B) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp only [Finset.mem_range] at hm
    have h0 : ((r + 1).choose (m + 1) : B) = algebraMap Q B ((r + 1).choose (m + 1) : Q) := by
      simp
    rw [h0, hbin (m + 1) (by omega) (by omega), map_zero, mul_zero]
  rw [hmid]
  simp [add_comm]

theorem frob_sum (hq : 1 ≤ q) (hbin : ∀ k, 0 < k → k < q → (q.choose k : Q) = 0)
    {B : Type} [CommRing B] [Algebra Q B] {ι : Type} (s : Finset ι) (φ : ι → B) :
    (∑ i ∈ s, φ i) ^ q = ∑ i ∈ s, φ i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (by omega)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_add hq hbin, ih]

noncomputable def Ψ (q : ℕ) (G : MvPowerSeries (Fin 2) Q) : MvPowerSeries (Fin 2) Q :=
  MvPowerSeries.subst (fun s : Fin 2 => (MvPowerSeries.X s : MvPowerSeries (Fin 2) Q) ^ q) G

theorem hasSubst_Xq (hq : 1 ≤ q) :
    MvPowerSeries.HasSubst (fun s : Fin 2 => (MvPowerSeries.X s : MvPowerSeries (Fin 2) Q) ^ q) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  simp [zero_pow (by omega : q ≠ 0)]

theorem Ψ_add (hq : 1 ≤ q) (a b : MvPowerSeries (Fin 2) Q) : Ψ q (a + b) = Ψ q a + Ψ q b := by
  unfold Ψ
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_Xq hq), map_add]

theorem Ψ_sum (hq : 1 ≤ q) {ι : Type} (s : Finset ι) (φ : ι → MvPowerSeries (Fin 2) Q) :
    Ψ q (∑ i ∈ s, φ i) = ∑ i ∈ s, Ψ q (φ i) := by
  unfold Ψ
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_Xq hq), map_sum]

theorem coeff_prodXq (d e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (d.prod fun s n =>
      ((MvPowerSeries.X s : MvPowerSeries (Fin 2) Q) ^ q) ^ n) = if e = q • d then 1 else 0 := by
  rw [Finsupp.prod_fintype d _ (fun i => pow_zero _), Fin.prod_univ_two]
  have hX : ∀ (s : Fin 2) (m : ℕ), ((MvPowerSeries.X s : MvPowerSeries (Fin 2) Q) ^ q) ^ m =
      ((PowerSeries.X : PowerSeries Q) ^ (q * m)).subst (MvPowerSeries.X (R := Q) s) := by
    intro s m
    rw [PowerSeries.subst_pow (PowerSeries.HasSubst.X s), PowerSeries.subst_X
      (PowerSeries.HasSubst.X s), pow_mul]
  rw [hX, hX, coeff_sep, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have : e = q • d ↔ e 0 = q * d 0 ∧ e 1 = q * d 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
  by_cases h : e = q • d
  · rw [if_pos h, if_pos (this.1 h).1, if_pos (this.1 h).2, mul_one]
  · rw [if_neg h]
    by_cases h0 : e 0 = q * d 0
    · rw [if_pos h0, if_neg (fun h1 => h (this.2 ⟨h0, h1⟩)), mul_zero]
    · rw [if_neg h0, zero_mul]

theorem Ψ_monomial (hq : 1 ≤ q) (d : Fin 2 →₀ ℕ) (c : Q) :
    Ψ q (MvPowerSeries.monomial d c) = MvPowerSeries.monomial (q • d) c := by
  ext e
  rw [Ψ, MvPowerSeries.coeff_subst (hasSubst_Xq hq), finsum_eq_single _ d]
  · rw [MvPowerSeries.coeff_monomial, if_pos rfl, coeff_prodXq, MvPowerSeries.coeff_monomial,
      smul_eq_mul]
    split_ifs <;> simp
  · intro d' hd'
    rw [MvPowerSeries.coeff_monomial, if_neg hd', zero_smul]

theorem le_of_eq_smul (hq : 1 ≤ q) {d e : Fin 2 →₀ ℕ} (h : e = q • d) : d ≤ e := by
  intro i
  rw [h]; simp only [Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem coeff_Ψ_zero (hq : 1 ≤ q) (R : MvPowerSeries (Fin 2) Q) (e : Fin 2 →₀ ℕ)
    (hR : ∀ d, d ≤ e → MvPowerSeries.coeff d R = 0) : MvPowerSeries.coeff e (Ψ q R) = 0 := by
  rw [Ψ, MvPowerSeries.coeff_subst (hasSubst_Xq hq)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [coeff_prodXq]
  split_ifs with h
  · rw [hR d (le_of_eq_smul hq h), zero_smul]
  · rw [smul_zero]

theorem coeff_mul_zero_of_le (R W : MvPowerSeries (Fin 2) Q) (e : Fin 2 →₀ ℕ)
    (hR : ∀ d, d ≤ e → MvPowerSeries.coeff d R = 0) : MvPowerSeries.coeff e (R * W) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hR p.1 (by rw [← hp]; exact le_self_add), zero_mul]

theorem frob_eq (hq : 1 ≤ q) (hbin : ∀ k, 0 < k → k < q → (q.choose k : Q) = 0)
    (hfr : ∀ x : Q, x ^ q = x) (G : MvPowerSeries (Fin 2) Q) : G ^ q = Ψ q G := by
  ext e
  classical
  set T : MvPowerSeries (Fin 2) Q :=
    ∑ d ∈ Finset.Iic e, MvPowerSeries.monomial d (MvPowerSeries.coeff d G) with hT
  have hTc : ∀ d, d ≤ e → MvPowerSeries.coeff d T = MvPowerSeries.coeff d G := by
    intro d hd
    rw [hT, map_sum]
    simp only [MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_Iic.2 hd]
  set R := G - T with hRdef
  have hR : ∀ d, d ≤ e → MvPowerSeries.coeff d R = 0 := by
    intro d hd; rw [hRdef, map_sub, hTc d hd, sub_self]
  have hG : G = T + R := by rw [hRdef]; ring
  have hTq : T ^ q = Ψ q T := by
    rw [hT, frob_sum hq hbin, Ψ_sum hq]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPowerSeries.monomial_pow, hfr, Ψ_monomial hq]
  have hRq : MvPowerSeries.coeff e (R ^ q) = 0 := by
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, pow_succ', coeff_mul_zero_of_le R _ e hR]
  rw [hG, frob_add hq hbin, map_add, hRq, add_zero, hTq, Ψ_add hq, map_add,
    coeff_Ψ_zero hq R e hR, add_zero]

end Frob

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem frob_cong {π : A} {q : ℕ} (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (F : FPS2 A) (hF : F 0 0 = 0)
    (i j : ℕ) : ∃ t, fpsComp2 f F i j - fps2PreComp F g g i j = π * t := by
  set I : Ideal A := Ideal.span {π} with hI
  set ψ : A →+* A ⧸ I := Ideal.Quotient.mk I with hψ
  have hπ : ψ π = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hq : 1 ≤ q := by have := hR.1; omega
  have hbin : ∀ k, 0 < k → k < q → (q.choose k : A ⧸ I) = 0 := by
    intro k hk1 hk2
    obtain ⟨t, ht⟩ := hR.2.2.2.1 k hk1 hk2
    rw [binom_eq] at ht
    rw [← map_natCast ψ, ht, map_mul, hπ, zero_mul]
  have hfr : ∀ x : A ⧸ I, x ^ q = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t, ht⟩ := hR.2.2.2.2 y
    have := congrArg ψ ht
    rw [map_sub, map_mul, hπ, zero_mul, sub_eq_zero, map_pow] at this
    exact this
  have hXq : ∀ h : FPS A, IsLubinTateSeries π q h → (P h).map ψ = (X : PowerSeries (A ⧸ I)) ^ q := by
    intro h hh
    ext k
    rw [coeff_map, coeff_P, coeff_X_pow]
    obtain ⟨t, ht⟩ := hh.2.2 k
    have := congrArg ψ ht
    rw [map_sub, map_mul, hπ, zero_mul, sub_eq_zero] at this
    rw [this]; split_ifs <;> simp
  have hMF : HasSubst ((M F).map ψ) :=
    HasSubst.of_constantCoeff_zero (by rw [MvPowerSeries.constantCoeff_map, const_M, hF, map_zero])
  have hmain : (M (fpsComp2 f F)).map ψ = (M (fps2PreComp F g g)).map ψ := by
    rw [M_comp2 f F hF, map_subst (hasSubst_M hF), hXq f hf, subst_pow hMF, subst_X hMF,
      M_pre F g g hg.1 hg.1, MvPowerSeries.map_subst (sepFam_hasSubst g g hg.1 hg.1)]
    have hfam : (fun s => (sepFam g g s).map ψ) =
        fun s : Fin 2 => (MvPowerSeries.X s : MvPowerSeries (Fin 2) (A ⧸ I)) ^ q := by
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · show ((P g).subst (MvPowerSeries.X (R := A) (0 : Fin 2))).map ψ = _
        rw [map_subst (HasSubst.X (S := A) (0 : Fin 2)), hXq g hg, MvPowerSeries.map_X,
          subst_pow (HasSubst.X _), subst_X (HasSubst.X _)]
      · show ((P g).subst (MvPowerSeries.X (R := A) (1 : Fin 2))).map ψ = _
        rw [map_subst (HasSubst.X (S := A) (1 : Fin 2)), hXq g hg, MvPowerSeries.map_X,
          subst_pow (HasSubst.X _), subst_X (HasSubst.X _)]
    rw [hfam]
    exact frob_eq hq hbin hfr _
  have hc := congrArg (MvPowerSeries.coeff (mk2 i j)) hmain
  simp only [MvPowerSeries.coeff_map, coeff_M, mk2_zero, mk2_one] at hc
  have hmem : fpsComp2 f F i j - fps2PreComp F g g i j ∈ I := Ideal.Quotient.eq.1 hc
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  exact ⟨t, by rw [← ht, mul_comm]⟩

end P328341T

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A]

theorem comp_X_right (g : FPS A) : fpsComp g fpsX = g := by
  apply P_inj; rw [P_comp _ _ X_00, P_X, X_subst]

theorem comp_X_left (g : FPS A) (hg : g 0 = 0) : fpsComp fpsX g = g := by
  apply P_inj; rw [P_comp _ _ hg, P_X, subst_X (hasSubst_P hg)]

theorem comp_zero_right (g : FPS A) (hg : g 0 = 0) : fpsComp g fpsZero = fpsZero := by
  apply P_inj
  rw [P_comp _ _ zero_00, P_zero, subst_zero_of_constantCoeff_zero (by simpa [P] using hg)]

theorem comp_zero_left (g : FPS A) : fpsComp fpsZero g = fpsZero := by
  funext n; simp [fpsComp, fpsZero, sumRange_eq]

theorem comp_one (f h : FPS A) (hf : f 0 = 0) : fpsComp f h 1 = f 1 * h 1 := by
  simp [fpsComp, sumRange, hf, fpsPow, fpsMul, fpsOne]

theorem comp2_10 (h : FPS A) (F : FPS2 A) (hh : h 0 = 0) (hF : F 0 0 = 0) :
    fpsComp2 h F 1 0 = h 1 * F 1 0 := by
  have hlow : ∀ a b, a + b < 1 → F a b = (Z2 : FPS2 A) a b := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; exact hF
  have e1 := comp2_coeff_diff h F Z2 hF rfl 1 1 0 le_rfl rfl hlow
  rw [comp2_Z2 h hh] at e1
  simpa [Z2] using e1

theorem comp2_01 (h : FPS A) (F : FPS2 A) (hh : h 0 = 0) (hF : F 0 0 = 0) :
    fpsComp2 h F 0 1 = h 1 * F 0 1 := by
  have hlow : ∀ a b, a + b < 1 → F a b = (Z2 : FPS2 A) a b := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; exact hF
  have e1 := comp2_coeff_diff h F Z2 hF rfl 1 0 1 le_rfl rfl hlow
  rw [comp2_Z2 h hh] at e1
  simpa [Z2] using e1

theorem pre_10 (F : FPS2 A) (u : FPS A) (hu : u 0 = 0) (hF : F 0 0 = 0) :
    fps2PreComp F u u 1 0 = F 1 0 * u 1 := by
  have hlow : ∀ a b, a + b < 1 → F a b = (Z2 : FPS2 A) a b := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; exact hF
  have e2 := pre_coeff_diff F Z2 u hu 1 1 0 rfl hlow
  rw [pre_Z2] at e2
  simpa [Z2] using e2

theorem pre_01 (F : FPS2 A) (u : FPS A) (hu : u 0 = 0) (hF : F 0 0 = 0) :
    fps2PreComp F u u 0 1 = F 0 1 * u 1 := by
  have hlow : ∀ a b, a + b < 1 → F a b = (Z2 : FPS2 A) a b := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; exact hF
  have e2 := pre_coeff_diff F Z2 u hu 1 0 1 rfl hlow
  rw [pre_Z2] at e2
  simpa [Z2] using e2

theorem diag_one (F : FPS2 A) (u1 u2 : FPS A) (hF : F 0 0 = 0) (h1 : u1 0 = 0) (h2 : u2 0 = 0) :
    fps2Diag F u1 u2 1 = F 1 0 * u1 1 + F 0 1 * u2 1 := by
  simp [fps2Diag, sumRange, fpsMul, fpsPow, fpsOne, hF, h1, h2]
  ring

theorem emb_00 (h : FPS A) : emb h 0 0 = h 0 := by simp [emb]

theorem emb_solves (f g h : FPS A) (hg : g 0 = 0) (hh : h 0 = 0)
    (heq : fpsComp f h = fpsComp h g) : fpsComp2 f (emb h) = fps2PreComp (emb h) g g := by
  apply M_inj
  rw [M_comp2 _ _ (by rw [emb_00]; exact hh), M_pre _ _ _ hg hg, M_emb,
    ← subst_comp_subst_apply (hasSubst_P hh) (HasSubst.X (S := A) (0 : Fin 2)), ← P_comp _ _ hh,
    subst_sep0 g g h hg hg hh, heq]

variable {π : A} {q : ℕ}

theorem diag_solves (f : FPS A) (hf0 : f 0 = 0) (F : FPS2 A) (hF : F 0 0 = 0)
    (hFe : fpsComp2 f F = fps2PreComp F f f) (u1 u2 : FPS A) (h1 : u1 0 = 0) (h2 : u2 0 = 0)
    (e1 : fpsComp f u1 = fpsComp u1 f) (e2 : fpsComp f u2 = fpsComp u2 f) :
    fpsComp f (fps2Diag F u1 u2) = fpsComp (fps2Diag F u1 u2) f := by
  rw [comp_diag f F u1 u2 hF h1 h2, hFe, diag_pre F f f u1 u2 hF hf0 hf0 h1 h2, e1, e2,
    diag_comp F u1 u2 f hF h1 h2 hf0]

theorem uni_exists (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    ∃ h : FPS A, h 0 = 0 ∧ h 1 = a ∧ fpsComp f h = fpsComp h g := by
  obtain ⟨F, h00, h10, h01, hFe⟩ :=
    lt_exists hR f g hf hg (fun F hF => frob_cong hR f g hf hg F hF) a 0
  refine ⟨fps2Diag F fpsX fpsZero, diag_00 _ _ _ h00, ?_, ?_⟩
  · rw [diag_one F _ _ h00 X_00 zero_00, h10]; simp [fpsX, fpsZero]
  · rw [comp_diag f F _ _ h00 X_00 zero_00, hFe, diag_pre F g g _ _ h00 hg.1 hg.1 X_00 zero_00,
      diag_comp F _ _ g h00 X_00 zero_00 hg.1, comp_X_right, comp_X_left g hg.1,
      comp_zero_right g hg.1, comp_zero_left]

theorem uni_unique (hR : IsLubinTateRing π q) (f g : FPS A)
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (h h' : FPS A)
    (h0 : h 0 = 0) (h0' : h' 0 = 0) (h1 : h 1 = h' 1)
    (he : fpsComp f h = fpsComp h g) (he' : fpsComp f h' = fpsComp h' g) : h = h' := by
  have := lt_unique hR f g hf hg (emb h) (emb h') (by simp [emb, h0]) (by simp [emb, h0'])
    (by simp [emb, h1]) (by simp [emb]) (emb_solves f g h hg.1 h0 he)
    (emb_solves f g h' hg.1 h0' he')
  rw [← diag_emb h, ← diag_emb h', this]

theorem uni_unique' (hR : IsLubinTateRing π q) (f : FPS A) (hf : IsLubinTateSeries π q f)
    (h h' : FPS A) (h0 : h 0 = 0) (h0' : h' 0 = 0) (h1 : h 1 = h' 1)
    (he : fpsComp f h = fpsComp h f) (he' : fpsComp f h' = fpsComp h' f) : h = h' :=
  uni_unique hR f f hf hf h h' h0 h0' h1 he he'

def swap2 (F : FPS2 A) : FPS2 A := fun i j => F j i

theorem mul_swap (F G : FPS2 A) : fps2Mul (swap2 F) (swap2 G) = swap2 (fps2Mul F G) := by
  funext i j
  simp only [fps2Mul, swap2, sumRange_eq]
  exact Finset.sum_comm

theorem pow_swap (F : FPS2 A) (k : ℕ) : fps2Pow (swap2 F) k = swap2 (fps2Pow F k) := by
  induction k with
  | zero =>
    funext i j; simp only [fps2Pow, fps2One, swap2]
    by_cases h : i = 0 ∧ j = 0
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  | succ k ih => simp only [fps2Pow, ih, mul_swap]

theorem comp2_swap (f : FPS A) (F : FPS2 A) : fpsComp2 f (swap2 F) = swap2 (fpsComp2 f F) := by
  funext i j
  simp only [fpsComp2, pow_swap, swap2, add_comm i j]

theorem pre_swap (F : FPS2 A) (g : FPS A) :
    fps2PreComp (swap2 F) g g = swap2 (fps2PreComp F g g) := by
  funext i j
  simp only [fps2PreComp, swap2, sumRange_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end P328341T
namespace P328341
open OMA.S_mo_328341

lemma canon_series {A : Type} [CommRing A] (π : A) (q : Nat) (hq : 2 ≤ q) :
    IsLubinTateSeries π q (canonicalLT π q) := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · simp [canonicalLT]; omega
  · simp [canonicalLT]
  · unfold canonicalLT
    by_cases h1 : k = 1
    · subst h1
      refine ⟨1, ?_⟩
      have : (1 : Nat) ≠ q := by omega
      simp [this]
    · by_cases h2 : k = q
      · subst h2
        have : k ≠ 1 := h1
        exact ⟨0, by simp [this]⟩
      · exact ⟨0, by simp [h1, h2]⟩

lemma comp_zero {A : Type} [CommRing A] (f h : FPS A) (hf : f 0 = 0) : fpsComp f h 0 = 0 := by
  simp [fpsComp, sumRange, hf]

lemma comp_one {A : Type} [CommRing A] (f h : FPS A) (hf : f 0 = 0) :
    fpsComp f h 1 = f 1 * h 1 := by
  simp [fpsComp, sumRange, hf, fpsPow, fpsMul, fpsOne]

lemma canon_iter {A : Type} [CommRing A] (π : A) (q : Nat) (hq : 2 ≤ q) (n : Nat) :
    fpsIter (canonicalLT π q) n 0 = 0 ∧ fpsIter (canonicalLT π q) n 1 = π ^ n := by
  have h0 : canonicalLT π q 0 = 0 := (canon_series π q hq).1
  have h1 : canonicalLT π q 1 = π := (canon_series π q hq).2.1
  induction n with
  | zero => simp [fpsIter, fpsX]
  | succ n ih =>
    refine ⟨comp_zero _ _ h0, ?_⟩
    show fpsComp _ _ 1 = _
    rw [comp_one _ _ h0, h1, ih.2, pow_succ, mul_comm]

lemma lambda_part {A Λ : Type} [CommRing A] [AddCommGroup Λ]
      (π : A) (n : Nat) (smul : A → Λ → Λ) (gen : Λ)
      (h1 : ∀ x : Λ, smul 1 x = x)
      (hmul : ∀ a b : A, ∀ x : Λ, smul (a * b) x = smul a (smul b x))
      (hadd : ∀ a b : A, ∀ x : Λ, smul (a + b) x = smul a x + smul b x)
      (hgen : ∀ x : Λ, ∃ a : A, x = smul a gen)
      (hann : ∀ a : A, smul a gen = 0 ↔ ∃ c : A, a = π ^ n * c)
      (σ τ : Λ → Λ)
      (hσ : ∀ a : A, ∀ x : Λ, σ (smul a x) = smul a (σ x))
      (hτ : ∀ a : A, ∀ x : Λ, τ (smul a x) = smul a (τ x))
      (hσi : ∃ σinv : Λ → Λ, ∀ x : Λ, σ (σinv x) = x ∧ σinv (σ x) = x)
      (_hτi : ∃ τinv : Λ → Λ, ∀ x : Λ, τ (τinv x) = x ∧ τinv (τ x) = x) :
      (∃ u : A, (∀ x : Λ, σ x = smul u x) ∧ ∃ v c : A, u * v - 1 = π ^ n * c) ∧
        (∀ x : Λ, σ (τ x) = τ (σ x)) := by
  have scal : ∀ ρ : Λ → Λ, (∀ a x, ρ (smul a x) = smul a (ρ x)) → ∃ u, ∀ x, ρ x = smul u x := by
    intro ρ hρ
    obtain ⟨u, hu⟩ := hgen (ρ gen)
    refine ⟨u, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hgen x
    rw [hρ, hu, ← hmul, ← hmul, mul_comm]
  obtain ⟨u, hu⟩ := scal σ hσ
  obtain ⟨w, hw⟩ := scal τ hτ
  refine ⟨⟨u, hu, ?_⟩, fun x => ?_⟩
  · obtain ⟨σi, hσi⟩ := hσi
    have hσinj : ∀ x y, σ x = σ y → x = y := fun x y h => by
      rw [← (hσi x).2, ← (hσi y).2, h]
    have hi : ∀ a x, σi (smul a x) = smul a (σi x) := by
      intro a x
      apply hσinj
      rw [(hσi _).1, hσ, (hσi _).1]
    obtain ⟨v, hv⟩ := scal σi hi
    refine ⟨v, ?_⟩
    have key : smul (u * v) gen = gen := by
      rw [hmul, ← hv, ← hu, (hσi gen).1]
    have : smul (u * v - 1) gen = 0 := by
      have e := hadd (u * v - 1) 1 gen
      rw [sub_add_cancel, key, h1] at e
      exact (add_eq_right.1 e.symm)
    exact (hann _).1 this
  · rw [hu, hw, hw, hu, ← hmul, ← hmul, mul_comm]

end P328341

namespace P328341T
open OMA.S_mo_328341 PowerSeries

variable {A : Type} [CommRing A] {π : A} {q : ℕ}

theorem part_endo (hR : IsLubinTateRing π q) (f : FPS A) (hf : IsLubinTateSeries π q f) :
    ∃ (endF : A → FPS A) (F : FPS2 A),
      (∀ a : A, endF a 0 = 0 ∧ endF a 1 = a ∧ fpsComp f (endF a) = fpsComp (endF a) f) ∧
      endF 0 = fpsZero ∧
      endF 1 = fpsX ∧
      endF π = f ∧
      (∀ a b : A, endF (a * b) = fpsComp (endF a) (endF b)) ∧
      (∀ a b : A, fpsComp (endF a) (endF b) = fpsComp (endF b) (endF a)) ∧
      F 0 0 = 0 ∧ F 1 0 = 1 ∧ F 0 1 = 1 ∧
      fpsComp2 f F = fps2PreComp F f f ∧
      (∀ F' : FPS2 A, F' 0 0 = 0 → F' 1 0 = 1 → F' 0 1 = 1 →
        fpsComp2 f F' = fps2PreComp F' f f → F' = F) ∧
      (∀ i j : Nat, F i j = F j i) ∧
      fps2Diag F fpsX fpsZero = fpsX ∧
      fps2Diag F fpsZero fpsX = fpsX ∧
      (∀ a : A, fpsComp2 (endF a) F = fps2PreComp F (endF a) (endF a)) ∧
      (∀ a b : A, fps2Diag F (endF a) (endF b) = endF (a + b)) ∧
      fps2Diag F fpsX (endF (-1)) = fpsZero := by
  choose endF hE using fun a => uni_exists hR f f hf hf a
  obtain ⟨F, F00, F10, F01, hFe⟩ :=
    lt_exists hR f f hf hf (fun F hF => frob_cong hR f f hf hf F hF) 1 1
  have hf0 := hf.1
  have uniq : ∀ h, h 0 = 0 → fpsComp f h = fpsComp h f → h = endF (h 1) := fun h h0 he =>
    uni_unique' hR f hf h (endF (h 1)) h0 (hE _).1 (hE _).2.1.symm he (hE _).2.2
  have eX : fpsComp f fpsX = fpsComp fpsX f := by rw [comp_X_right, comp_X_left f hf0]
  have e0 : fpsComp f fpsZero = fpsComp fpsZero f := by
    rw [comp_zero_right f hf0, comp_zero_left]
  have hX1 : (fpsX : FPS A) 1 = 1 := by simp [fpsX]
  have h0 : endF 0 = fpsZero := (uniq fpsZero zero_00 e0).symm
  have h1 : endF 1 = fpsX := by
    have := uniq fpsX X_00 eX; rw [hX1] at this; exact this.symm
  have hmul : ∀ a b : A, endF (a * b) = fpsComp (endF a) (endF b) := by
    intro a b
    have hc : fpsComp f (fpsComp (endF a) (endF b)) = fpsComp (fpsComp (endF a) (endF b)) f := by
      rw [← comp_assoc f (endF a) (endF b) (hE a).1 (hE b).1, (hE a).2.2,
        comp_assoc (endF a) f (endF b) hf0 (hE b).1, (hE b).2.2,
        ← comp_assoc (endF a) (endF b) f (hE b).1 hf0]
    have := uniq _ (comp_00 _ _ (hE a).1) hc
    rw [comp_one _ _ (hE a).1, (hE a).2.1, (hE b).2.1] at this
    exact this.symm
  have hdiag : ∀ u1 u2 : FPS A, u1 0 = 0 → u2 0 = 0 → fpsComp f u1 = fpsComp u1 f →
      fpsComp f u2 = fpsComp u2 f → fps2Diag F u1 u2 = endF (u1 1 + u2 1) := by
    intro u1 u2 hu1 hu2 e1 e2
    have := uniq _ (diag_00 F u1 u2 F00) (diag_solves f hf0 F F00 hFe u1 u2 hu1 hu2 e1 e2)
    rw [diag_one F u1 u2 F00 hu1 hu2, F10, F01, one_mul, one_mul] at this
    exact this
  have hadd : ∀ a b : A, fps2Diag F (endF a) (endF b) = endF (a + b) := by
    intro a b
    rw [hdiag _ _ (hE a).1 (hE b).1 (hE a).2.2 (hE b).2.2, (hE a).2.1, (hE b).2.1]
  refine ⟨endF, F, hE, h0, h1, ?_, hmul, ?_, F00, F10, F01, hFe, ?_, ?_, ?_, ?_, ?_, hadd, ?_⟩
  · have := uniq f hf0 rfl; rw [hf.2.1] at this; exact this.symm
  · intro a b; rw [← hmul, ← hmul, mul_comm]
  · intro F' h00' h10' h01' hF'
    exact lt_unique hR f f hf hf F' F h00' F00 (h10'.trans F10.symm) (h01'.trans F01.symm) hF' hFe
  · intro i j
    have hs := lt_unique hR f f hf hf (swap2 F) F F00 F00 (by simp [swap2, F01, F10])
      (by simp [swap2, F01, F10]) (by rw [comp2_swap, hFe, pre_swap]) hFe
    exact (congrFun (congrFun hs i) j).symm
  · rw [hdiag _ _ X_00 zero_00 eX e0, hX1, show (fpsZero : FPS A) 1 = 0 from rfl, add_zero, h1]
  · rw [hdiag _ _ zero_00 X_00 e0 eX, hX1, show (fpsZero : FPS A) 1 = 0 from rfl, zero_add, h1]
  · intro a
    have ha0 := (hE a).1
    apply lt_unique hR f f hf hf
    · exact comp2_00 _ _ ha0
    · exact pre_00 _ _ _ F00
    · rw [comp2_10 _ _ ha0 F00, pre_10 _ _ ha0 F00, mul_comm]
    · rw [comp2_01 _ _ ha0 F00, pre_01 _ _ ha0 F00, mul_comm]
    · rw [← comp2_assoc f (endF a) F ha0 F00, (hE a).2.2, comp2_assoc (endF a) f F hf0 F00, hFe,
        comp2_pre (endF a) F f f F00 hf0 hf0]
    · rw [comp2_pre f F (endF a) (endF a) F00 ha0 ha0, hFe, pre_pre F f f _ _ F00 hf0 hf0 ha0 ha0,
        (hE a).2.2, ← pre_pre F (endF a) (endF a) f f F00 ha0 ha0 hf0 hf0]
  · rw [← h1, hadd, add_neg_cancel, h0]

end P328341T

theorem OMA.solution : type_of% @OMA.S_mo_328341.main := by
  refine ⟨?_, ?_⟩
  · intro A _ π q hR
    refine ⟨?_, ?_, fun f hf => P328341T.part_endo hR f hf, ?_⟩
    · intro f g hf hg a
      obtain ⟨h, h0, h1, he⟩ := P328341T.uni_exists hR f g hf hg a
      exact ⟨h, h0, h1, he, fun h' h0' h1' he' =>
        P328341T.uni_unique hR f g hf hg h' h h0' h0 (h1'.trans h1.symm) he' he⟩
    · intro f g hf hg
      obtain ⟨φ, φ0, φ1, φe⟩ := P328341T.uni_exists hR g f hg hf 1
      obtain ⟨ψ, ψ0, ψ1, ψe⟩ := P328341T.uni_exists hR f g hf hg 1
      have hX1 : (OMA.S_mo_328341.fpsX : OMA.S_mo_328341.FPS A) 1 = 1 := by
        simp [OMA.S_mo_328341.fpsX]
      refine ⟨φ, ψ, φ0, φ1, ψ0, ψ1, φe, ψe, ?_, ?_⟩
      · apply P328341T.uni_unique' hR g hg _ _ (P328341T.comp_00 φ ψ φ0) P328341T.X_00
        · rw [P328341T.comp_one _ _ φ0, φ1, ψ1, hX1, one_mul]
        · rw [← P328341T.comp_assoc g φ ψ φ0 ψ0, φe, P328341T.comp_assoc φ f ψ hf.1 ψ0, ψe,
            ← P328341T.comp_assoc φ ψ g ψ0 hg.1]
        · rw [P328341T.comp_X_right, P328341T.comp_X_left g hg.1]
      · apply P328341T.uni_unique' hR f hf _ _ (P328341T.comp_00 ψ φ ψ0) P328341T.X_00
        · rw [P328341T.comp_one _ _ ψ0, φ1, ψ1, hX1, one_mul]
        · rw [← P328341T.comp_assoc f ψ φ ψ0 φ0, ψe, P328341T.comp_assoc ψ g φ hg.1 φ0, φe,
            ← P328341T.comp_assoc ψ φ f φ0 hf.1]
        · rw [P328341T.comp_X_right, P328341T.comp_X_left f hf.1]
    · exact ⟨P328341.canon_series π q hR.1, fun n => P328341.canon_iter π q hR.1 n⟩
  · intro A Λ _ _ π n smul gen h1 hmul hadd hgen hann σ τ hσ hτ hσi hτi
    exact P328341.lambda_part π n smul gen h1 hmul hadd hgen hann σ τ hσ hτ hσi hτi
