import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1
import Mathlib

/-!
Proof of `OMA.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1.H1`.

1. `HasClassNumber 3 0` is impossible because `NumberField.classNumber_ne_zero` rules out class
   number `0`.
2. For the remaining two conjuncts, it suffices to show `HasClassNumber 19 1` (since `19 > 11 > 3`
   and `19` is prime, hence squarefree). We identify the ring of integers of
   `K = AdjoinRoot (X ^ 2 + C (19 : ℚ))` with `ℤ[(1 + √-19)/2]` via the minimal polynomial over `ℚ`,
   and prove it is a principal ideal domain using the Dedekind-Hasse norm criterion.
-/

namespace OMA.P_OeisA38552_mod_24_of_isA038552_R1_H4_R1_H1

open NumberField Polynomial

private noncomputable def p19 : ℚ[X] := X ^ 2 + C (19 : ℚ)

private lemma p19_natDegree : p19.natDegree = 2 := by
  dsimp [p19]
  compute_degree!

private lemma p19_monic : p19.Monic := by
  dsimp [p19]
  exact Polynomial.monic_X_pow_add_C 19 (by norm_num)

private lemma p19_ne_zero : p19 ≠ 0 := p19_monic.ne_zero

private lemma p19_no_root (r : ℚ) : p19.eval r ≠ 0 := by
  simp only [p19, eval_add, eval_pow, eval_X, eval_C]
  nlinarith [sq_nonneg r]

private lemma p19_irreducible : Irreducible p19 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [p19_natDegree] at hdeg
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      intro hf; rw [hf, zero_mul] at hfg; exact p19_ne_zero hfg
    have hg0 : g ≠ 0 := by
      intro hg; rw [hg, mul_zero] at hfg; exact p19_ne_zero hfg
    have hdeg : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, p19_natDegree]
    by_cases hf1 : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf1]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
        hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf1, h0, map_zero])))
    · by_cases hg1 : g.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg1]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
          hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero])))
      · exfalso
        have hfdeg : f.natDegree = 1 := by omega
        have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) := Polynomial.eq_X_add_C_of_degree_le_one
          (by rw [Polynomial.degree_eq_natDegree hf0, hfdeg]; exact le_rfl)
        have hc1 : f.coeff 1 ≠ 0 := by
          rw [← hfdeg, ← Polynomial.leadingCoeff]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf0
        let r : ℚ := -(f.coeff 0) / (f.coeff 1)
        have hfr : f.eval r = 0 := by
          rw [hf_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hc1]
          ring
        have hpr : p19.eval r = 0 := by
          rw [hfg, eval_mul, hfr, zero_mul]
        exact p19_no_root r hpr

private abbrev K19 := AdjoinRoot p19

private instance instFactP19 : Fact (Irreducible p19) := ⟨p19_irreducible⟩

private noncomputable def α19 : K19 := AdjoinRoot.root p19

private lemma α19_sq : α19 ^ 2 = -(19 : K19) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of p19) α19 (X ^ 2 + C (19 : ℚ)) = 0 :=
    AdjoinRoot.eval₂_root p19
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat] at h
  linear_combination h

private noncomputable def ω19 : K19 := (1 + α19) / 2

private lemma ω19_sq : ω19 ^ 2 = ω19 - 5 := by
  dsimp only [ω19]
  linear_combination (1 / 4 : K19) * α19_sq

private lemma ω19_isIntegral : IsIntegral ℤ ω19 := by
  refine ⟨X ^ 2 - X + C 5, ?_, ?_⟩
  · have h1 : (X ^ 2 - X + C (5 : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1]
    simp [coeff_X_pow, coeff_X]
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_ofNat]
    linear_combination ω19_sq

private noncomputable def ωO : 𝓞 K19 := ⟨ω19, ω19_isIntegral⟩

private lemma exists_coords (z : K19) : ∃ p q : ℚ, z = (p : K19) + (q : K19) * α19 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  let r := f %ₘ p19
  have hmk : AdjoinRoot.mk p19 f = AdjoinRoot.mk p19 r := by
    have hdiv := Polynomial.modByMonic_add_div f p19
    have h1 : AdjoinRoot.mk p19 (r + p19 * (f /ₘ p19)) = AdjoinRoot.mk p19 f :=
      congrArg (AdjoinRoot.mk p19) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
    exact h1.symm
  have hr_deg : r.degree ≤ 1 := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero]; exact bot_le
    · have hlt := Polynomial.degree_modByMonic_lt f p19_monic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree p19_ne_zero,
        p19_natDegree] at hlt
      have hnat : r.natDegree < 2 := by exact_mod_cast hlt
      rw [Polynomial.degree_eq_natDegree hr0]
      exact_mod_cast (show r.natDegree ≤ 1 by omega)
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hr_deg
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hmk]
  conv_lhs => rw [hr_eq]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hof : ∀ q : ℚ, AdjoinRoot.of p19 q = (q : K19) := fun q => map_ratCast (AdjoinRoot.of p19) q
  rw [hof, hof]
  change (r.coeff 1 : K19) * α19 + (r.coeff 0 : K19) = (r.coeff 0 : K19) + (r.coeff 1 : K19) * α19
  ring

private lemma coords_unique {p₁ q₁ p₂ q₂ : ℚ}
    (h : (p₁ : K19) + (q₁ : K19) * α19 = (p₂ : K19) + (q₂ : K19) * α19) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hsub : ((p₁ - p₂ : ℚ) : K19) + ((q₁ - q₂ : ℚ) : K19) * α19 = 0 := by
    push_cast
    linear_combination h
  by_cases hq : q₁ = q₂
  · refine ⟨?_, hq⟩
    rw [hq, sub_self, Rat.cast_zero, zero_mul, add_zero] at hsub
    have h0 : p₁ - p₂ = 0 := by
      exact_mod_cast hsub
    linarith
  · exfalso
    have hq' : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hq
    have hqK : ((q₁ - q₂ : ℚ) : K19) ≠ 0 := by exact_mod_cast hq'
    have hα : α19 = (((-(p₁ - p₂) / (q₁ - q₂) : ℚ)) : K19) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hqK]
      linear_combination hsub
    have hsq : ((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + 19 : ℚ) = 0 := by
      have hK : (((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + 19 : ℚ) : K19) = 0 := by
        rw [Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat, ← hα, α19_sq]
        ring
      exact_mod_cast hK
    nlinarith [sq_nonneg (-(p₁ - p₂) / (q₁ - q₂))]

private noncomputable def coordP (z : K19) : ℚ := (exists_coords z).choose
private noncomputable def coordQ (z : K19) : ℚ := (exists_coords z).choose_spec.choose

private lemma coord_spec (z : K19) :
    z = (coordP z : K19) + (coordQ z : K19) * α19 :=
  (exists_coords z).choose_spec.choose_spec

private lemma coord_eq {z : K19} {p q : ℚ} (h : z = (p : K19) + (q : K19) * α19) :
    coordP z = p ∧ coordQ z = q :=
  coords_unique ((coord_spec z).symm.trans h)

private noncomputable def qNorm (z : K19) : ℚ :=
  (coordP z) ^ 2 + 19 * (coordQ z) ^ 2

private lemma qNorm_eq {z : K19} {p q : ℚ} (h : z = (p : K19) + (q : K19) * α19) :
    qNorm z = p ^ 2 + 19 * q ^ 2 := by
  obtain ⟨hp, hq⟩ := coord_eq h
  simp [qNorm, hp, hq]

private lemma qNorm_nonneg (z : K19) : 0 ≤ qNorm z := by
  dsimp [qNorm]
  nlinarith [sq_nonneg (coordP z), sq_nonneg (coordQ z)]

private lemma qNorm_eq_zero_iff (z : K19) : qNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    dsimp [qNorm] at h
    have hp : coordP z = 0 := by nlinarith [sq_nonneg (coordP z), sq_nonneg (coordQ z)]
    have hq : coordQ z = 0 := by nlinarith [sq_nonneg (coordP z), sq_nonneg (coordQ z)]
    rw [coord_spec z, hp, hq]
    simp
  · intro h
    subst h
    have h0 : (0 : K19) = ((0 : ℚ) : K19) + ((0 : ℚ) : K19) * α19 := by simp
    rw [qNorm_eq h0]
    norm_num

private lemma qNorm_pos_of_ne_zero {z : K19} (hz : z ≠ 0) : 0 < qNorm z :=
  lt_of_le_of_ne (qNorm_nonneg z) (Ne.symm (fun h => hz ((qNorm_eq_zero_iff z).mp h)))

private lemma qNorm_mul (z₁ z₂ : K19) : qNorm (z₁ * z₂) = qNorm z₁ * qNorm z₂ := by
  have hprod : z₁ * z₂ =
      ((coordP z₁ * coordP z₂ - 19 * coordQ z₁ * coordQ z₂ : ℚ) : K19) +
      ((coordP z₁ * coordQ z₂ + coordQ z₁ * coordP z₂ : ℚ) : K19) * α19 := by
    conv_lhs => rw [coord_spec z₁, coord_spec z₂]
    push_cast
    linear_combination (coordQ z₁ : K19) * (coordQ z₂ : K19) * α19_sq
  rw [qNorm_eq hprod]
  dsimp [qNorm]
  ring

private lemma qNorm_div (z₁ z₂ : K19) (hz₂ : z₂ ≠ 0) :
    qNorm (z₁ / z₂) = qNorm z₁ / qNorm z₂ := by
  have hq : qNorm z₂ ≠ 0 := (qNorm_pos_of_ne_zero hz₂).ne'
  rw [eq_div_iff hq, ← qNorm_mul, div_mul_cancel₀ _ hz₂]

private lemma isInt_of_mul_19_sq_int {r : ℚ} {k : ℤ} (h : 19 * r ^ 2 = k) :
    ∃ v : ℤ, (v : ℚ) = r := by
  have hden : r.den = 1 := by
    have hnum : (19 : ℤ) * r.num ^ 2 = k * (r.den : ℤ) ^ 2 := by
      have hrat : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have hq : (19 : ℚ) * (r.num : ℚ) ^ 2 = (k : ℚ) * (r.den : ℚ) ^ 2 := by
        rw [← hrat] at h
        field_simp [hd0] at h
        linarith
      exact_mod_cast hq
    have hdvd : (r.den : ℤ) ^ 2 ∣ (19 : ℤ) * r.num ^ 2 := ⟨k, by linarith⟩
    have hdvdN : r.den ^ 2 ∣ 19 * r.num.natAbs ^ 2 := by
      have : ((r.den ^ 2 : ℕ) : ℤ) ∣ ((19 * r.num.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        simpa [sq_abs, Int.natCast_natAbs] using hdvd
      exact Int.ofNat_dvd.mp this
    have hcop : (r.den ^ 2).Coprime (r.num.natAbs ^ 2) :=
      (r.reduced.symm.pow_left 2).pow_right 2
    have h19 : r.den ^ 2 ∣ 19 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle : r.den ^ 2 ≤ 19 := Nat.le_of_dvd (by norm_num) h19
    have hden_le : r.den ≤ 4 := by nlinarith
    have hden_pos : 0 < r.den := r.pos
    interval_cases h : r.den <;> simp_all
  refine ⟨r.num, ?_⟩
  rw [← Rat.num_div_den r, hden]
  simp

private lemma ringOfIntegers_mem_form (x : 𝓞 K19) :
    ∃ a b : ℤ, (x : K19) = (a : K19) + (b : K19) * ω19 := by
  have hx : IsIntegral ℤ (x : K19) := x.2
  set p : ℚ := coordP (x : K19)
  set q : ℚ := coordQ (x : K19)
  have hspec : (x : K19) = (p : K19) + (q : K19) * α19 := coord_spec (x : K19)
  by_cases hq : q = 0
  · have hp_int : IsIntegral ℤ p := by
      rw [hq, Rat.cast_zero, zero_mul, add_zero] at hspec
      obtain ⟨f, hf_monic, hf_eval⟩ := hx
      refine ⟨f, hf_monic, ?_⟩
      rw [hspec] at hf_eval
      have hcomp : (algebraMap ℚ K19).comp (algebraMap ℤ ℚ) = algebraMap ℤ K19 := by
        ext; simp
      have hmap : Polynomial.eval₂ (algebraMap ℤ K19) ((p : ℚ) : K19) f =
          ((Polynomial.eval₂ (algebraMap ℤ ℚ) p f : ℚ) : K19) := by
        rw [← hcomp]
        exact (Polynomial.hom_eval₂ f (algebraMap ℤ ℚ) (algebraMap ℚ K19) p).symm
      rw [hmap] at hf_eval
      exact_mod_cast hf_eval
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
    refine ⟨a, 0, ?_⟩
    rw [hspec, hq, ← ha]
    simp
  · let M : ℚ[X] := X ^ 2 - C (2 * p) * X + C (p ^ 2 + 19 * q ^ 2)
    have hM_monic : M.Monic := by
      dsimp [M]
      have hdeg : (X ^ 2 - C (2 * p) * X + C (p ^ 2 + 19 * q ^ 2) : ℚ[X]).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hM_deg : M.natDegree = 2 := by
      dsimp [M]
      compute_degree!
    have hM_eval : Polynomial.aeval (x : K19) M = 0 := by
      simp only [M, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      rw [hspec]
      push_cast
      linear_combination (q : K19) ^ 2 * α19_sq
    have hM_no_root : ∀ r : ℚ, M.eval r ≠ 0 := by
      intro r hr
      simp only [M, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hr
      have hsq : (r - p) ^ 2 + 19 * q ^ 2 = 0 := by linarith
      have hq0 : q = 0 := by nlinarith [sq_nonneg (r - p), sq_nonneg q]
      exact hq hq0
    have hM_irred : Irreducible M := by
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hM_deg] at h0
        omega
      · intro f g hfg
        have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact hM_monic.ne_zero hfg
        have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact hM_monic.ne_zero hfg
        have hd : f.natDegree + g.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hM_deg]
        by_cases hf1 : f.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf1]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
            hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf1, h0, map_zero])))
        · by_cases hg1 : g.natDegree = 0
          · right
            rw [Polynomial.eq_C_of_natDegree_eq_zero hg1]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
              hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero])))
          · exfalso
            have hfdeg : f.natDegree = 1 := by omega
            have hc1 : f.coeff 1 ≠ 0 := by
              rw [← hfdeg, ← Polynomial.leadingCoeff]
              exact Polynomial.leadingCoeff_ne_zero.mpr hf0
            have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
              Polynomial.eq_X_add_C_of_degree_le_one
                (by rw [Polynomial.degree_eq_natDegree hf0, hfdeg]; exact le_rfl)
            let r : ℚ := -(f.coeff 0) / (f.coeff 1)
            have hfr : f.eval r = 0 := by
              rw [hf_eq]
              simp only [eval_add, eval_mul, eval_C, eval_X, r]
              field_simp [hc1]
              ring
            exact hM_no_root r (by rw [hfg, eval_mul, hfr, zero_mul])
    have hmin : minpoly ℚ (x : K19) = M :=
      (minpoly.eq_of_irreducible_of_monic hM_irred hM_eval hM_monic).symm
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) (S := K19) hx
    rw [hmin] at hmap
    let g := minpoly ℤ (x : K19)
    have hc1 : (g.coeff 1 : ℚ) = -(2 * p) := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 1) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    have hc0 : (g.coeff 0 : ℚ) = p ^ 2 + 19 * q ^ 2 := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 0) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    let u : ℤ := -(g.coeff 1)
    let w : ℤ := g.coeff 0
    have hu : (u : ℚ) = 2 * p := by
      dsimp [u]
      linarith
    have hw : (w : ℚ) = p ^ 2 + 19 * q ^ 2 := hc0
    have h19sq : 19 * (2 * q) ^ 2 = ((4 * w - u ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hu, hw]
      ring
    obtain ⟨v, hv⟩ := isInt_of_mul_19_sq_int h19sq
    have hcong : u ^ 2 + 19 * v ^ 2 = 4 * w := by
      have hq4 : ((u ^ 2 + 19 * v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast
        rw [hu, hv, hw]
        ring
      exact_mod_cast hq4
    have hpar : (u - v) % 2 = 0 := by
      have hmod4 : (u ^ 2 + 19 * v ^ 2) % 4 = 0 := by omega
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
      · omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) := by omega
        have hv_eq : v = 2 * (v / 2) + 1 := by omega
        have hsq1 : u ^ 2 = 4 * (u / 2) ^ 2 :=
          (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * ((v / 2) ^ 2 + v / 2) + 1 :=
          (congrArg (· ^ 2) hv_eq).trans (by ring)
        omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) + 1 := by omega
        have hv_eq : v = 2 * (v / 2) := by omega
        have hsq1 : u ^ 2 = 4 * ((u / 2) ^ 2 + u / 2) + 1 :=
          (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * (v / 2) ^ 2 :=
          (congrArg (· ^ 2) hv_eq).trans (by ring)
        omega
      · omega
    let a : ℤ := (u - v) / 2
    have ha_eq : 2 * a + v = u := by omega
    refine ⟨a, v, ?_⟩
    rw [hspec]
    have hp_eq : p = (a : ℚ) + (v : ℚ) / 2 := by
      have : (2 * a + v : ℚ) = (u : ℚ) := by exact_mod_cast ha_eq
      linarith
    have hq_eq : q = (v : ℚ) / 2 := by linarith
    rw [hp_eq, hq_eq]
    dsimp [ω19]
    push_cast
    ring

private lemma qNorm_ringOfIntegers_isNat (x : 𝓞 K19) :
    ∃ n : ℕ, qNorm (x : K19) = (n : ℚ) := by
  obtain ⟨a, b, hab⟩ := ringOfIntegers_mem_form x
  have hcoord : (x : K19) = (((a : ℚ) + (b : ℚ) / 2 : ℚ) : K19) + (((b : ℚ) / 2 : ℚ) : K19) * α19 := by
    rw [hab]
    dsimp [ω19]
    push_cast
    ring
  rw [qNorm_eq hcoord]
  have hval : ((a : ℚ) + (b : ℚ) / 2) ^ 2 + 19 * ((b : ℚ) / 2) ^ 2 =
      ((a ^ 2 + a * b + 5 * b ^ 2 : ℤ) : ℚ) := by
    push_cast
    ring
  rw [hval]
  have hnn : 0 ≤ a ^ 2 + a * b + 5 * b ^ 2 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  refine ⟨(a ^ 2 + a * b + 5 * b ^ 2).toNat, ?_⟩
  have htoNat : ((a ^ 2 + a * b + 5 * b ^ 2).toNat : ℤ) = a ^ 2 + a * b + 5 * b ^ 2 :=
    Int.toNat_of_nonneg hnn
  exact_mod_cast htoNat.symm

private noncomputable def intNorm (x : 𝓞 K19) : ℕ :=
  (qNorm_ringOfIntegers_isNat x).choose

private lemma intNorm_cast (x : 𝓞 K19) : (intNorm x : ℚ) = qNorm (x : K19) :=
  (qNorm_ringOfIntegers_isNat x).choose_spec.symm

private lemma intNorm_eq_zero_iff (x : 𝓞 K19) : intNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hq : qNorm (x : K19) = 0 := by rw [← intNorm_cast, h, Nat.cast_zero]
    have hx0 : (x : K19) = 0 := (qNorm_eq_zero_iff (x : K19)).mp hq
    exact Subtype.ext hx0
  · intro h
    subst h
    have hq : qNorm ((0 : 𝓞 K19) : K19) = 0 := (qNorm_eq_zero_iff 0).mpr rfl
    have hcast : (intNorm 0 : ℚ) = 0 := by rw [intNorm_cast, hq]
    exact_mod_cast hcast

private lemma round_close (u : ℚ) : ∃ m : ℤ, |u - (m : ℚ)| ≤ 1 / 2 := by
  refine ⟨⌊u + 1 / 2⌋, ?_⟩
  have h1 : (⌊u + 1 / 2⌋ : ℚ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h2 : u + 1 / 2 < (⌊u + 1 / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

private lemma dedekind_hasse_step (x y : 𝓞 K19) (hy : y ≠ 0) (hnd : ¬ y ∣ x) :
    ∃ s t : 𝓞 K19, 0 < intNorm (s * x - t * y) ∧ intNorm (s * x - t * y) < intNorm y := by
  have hyK : (y : K19) ≠ 0 := fun h => hy (Subtype.ext h)
  set z : K19 := (x : K19) / (y : K19)
  have hz_not_mem : ∀ w : 𝓞 K19, z ≠ (w : K19) := by
    intro w hzw
    apply hnd
    refine ⟨w, Subtype.ext ?_⟩
    change (x : K19) = (y : K19) * (w : K19)
    have h1 : (x : K19) / (y : K19) = (w : K19) := hzw
    rw [div_eq_iff hyK] at h1
    rw [h1, mul_comm]
  have hmk : ∀ (s t : 𝓞 K19), (s : K19) * z - (t : K19) ≠ 0 →
      qNorm ((s : K19) * z - (t : K19)) < 1 →
      0 < intNorm (s * x - t * y) ∧ intNorm (s * x - t * y) < intNorm y := by
    intro s t hne hlt
    have hfac : ((s * x - t * y : 𝓞 K19) : K19) = ((s : K19) * z - (t : K19)) * (y : K19) := by
      push_cast
      dsimp [z]
      field_simp [hyK]
    have hnorm : qNorm ((s * x - t * y : 𝓞 K19) : K19) =
        qNorm ((s : K19) * z - (t : K19)) * qNorm (y : K19) := by
      rw [hfac, qNorm_mul]
    have hypos : 0 < qNorm (y : K19) := qNorm_pos_of_ne_zero hyK
    have hdpos : 0 < qNorm ((s : K19) * z - (t : K19)) := qNorm_pos_of_ne_zero hne
    have hposQ : (0 : ℚ) < (intNorm (s * x - t * y) : ℚ) := by
      rw [intNorm_cast, hnorm]
      exact mul_pos hdpos hypos
    have hltQ : (intNorm (s * x - t * y) : ℚ) < (intNorm y : ℚ) := by
      rw [intNorm_cast, intNorm_cast, hnorm]
      nlinarith
    exact ⟨by exact_mod_cast hposQ, by exact_mod_cast hltQ⟩
  -- Write z = r + s₀ * ω19
  let r : ℚ := coordP z - coordQ z
  let s₀ : ℚ := 2 * coordQ z
  have hz_eq : z = (r : K19) + (s₀ : K19) * ω19 := by
    dsimp [r, s₀, ω19]
    conv_lhs => rw [coord_spec z]
    push_cast
    ring
  obtain ⟨q₁, hq₁⟩ := round_close s₀
  let b : ℚ := s₀ - (q₁ : ℚ)
  obtain ⟨p₁, hp₁⟩ := round_close (r + b / 2)
  let a : ℚ := r - (p₁ : ℚ)
  have hb_abs : |b| ≤ 1 / 2 := hq₁
  have hab_abs : |a + b / 2| ≤ 1 / 2 := by
    have : a + b / 2 = (r + b / 2) - (p₁ : ℚ) := by dsimp [a]; ring
    rw [this]
    exact hp₁
  let t₁ : 𝓞 K19 := (p₁ : 𝓞 K19) + (q₁ : 𝓞 K19) * ωO
  let z' : K19 := z - (t₁ : K19)
  have hz'_eq : z' = (a : K19) + (b : K19) * ω19 := by
    have ht1 : (t₁ : K19) = (p₁ : K19) + (q₁ : K19) * ω19 := by
      change (algebraMap (𝓞 K19) K19) ((p₁ : 𝓞 K19) + (q₁ : 𝓞 K19) * ωO) = _
      rw [map_add, map_mul, map_intCast, map_intCast]
      rfl
    dsimp [z', a, b]
    rw [hz_eq, ht1]
    push_cast
    ring
  have hz'_ne : z' ≠ 0 := by
    intro h0
    apply hz_not_mem t₁
    linear_combination h0
  have hz'_norm : qNorm z' = (a + b / 2) ^ 2 + (19 / 4 : ℚ) * b ^ 2 := by
    have hc : z' = (((a + b / 2 : ℚ)) : K19) + (((b / 2 : ℚ)) : K19) * α19 := by
      rw [hz'_eq]
      dsimp [ω19]
      push_cast
      ring
    rw [qNorm_eq hc]
    ring
  by_cases hb3 : |b| ≤ 1 / 3
  · refine ⟨1, t₁, hmk 1 t₁ ?_ ?_⟩
    · simpa [z'] using hz'_ne
    · have h1 : (a + b / 2) ^ 2 ≤ 1 / 4 := by
        rw [abs_le] at hab_abs
        nlinarith
      have h2 : b ^ 2 ≤ 1 / 9 := by
        rw [abs_le] at hb3
        nlinarith
      have heq : ((1 : 𝓞 K19) : K19) * z - (t₁ : K19) = z' := by
        dsimp [z']; push_cast; ring
      rw [heq, hz'_norm]
      linarith
  · push Not at hb3
    let q₂ : ℤ := if 0 ≤ b then 1 else -1
    let b₂ : ℚ := 2 * b - (q₂ : ℚ)
    have hb₂_lt : |b₂| < 1 / 3 := by
      rw [abs_le] at hb_abs
      by_cases hbp : 0 ≤ b
      · have hgt : 1 / 3 < b := by rw [abs_of_nonneg hbp] at hb3; exact hb3
        have hq2 : (q₂ : ℚ) = 1 := by simp [q₂, hbp]
        dsimp [b₂]
        rw [hq2, abs_lt]
        constructor <;> linarith
      · push Not at hbp
        have hlt : b < -(1 / 3) := by rw [abs_of_neg hbp] at hb3; linarith
        have hq2 : (q₂ : ℚ) = -1 := by simp [q₂, not_le.mpr hbp]
        dsimp [b₂]
        rw [hq2, abs_lt]
        constructor <;> linarith
    obtain ⟨p₂, hp₂⟩ := round_close (2 * a + b₂ / 2)
    let a₂ : ℚ := 2 * a - (p₂ : ℚ)
    have ha₂b₂ : |a₂ + b₂ / 2| ≤ 1 / 2 := by
      have : a₂ + b₂ / 2 = (2 * a + b₂ / 2) - (p₂ : ℚ) := by dsimp [a₂]; ring
      rw [this]
      exact hp₂
    let t₂ : 𝓞 K19 := 2 * t₁ + (p₂ : 𝓞 K19) + (q₂ : 𝓞 K19) * ωO
    let z₂ : K19 := ((2 : 𝓞 K19) : K19) * z - (t₂ : K19)
    have hz₂_eq : z₂ = (a₂ : K19) + (b₂ : K19) * ω19 := by
      have ht2 : (t₂ : K19) = 2 * (t₁ : K19) + (p₂ : K19) + (q₂ : K19) * ω19 := by
        change (algebraMap (𝓞 K19) K19) (2 * t₁ + (p₂ : 𝓞 K19) + (q₂ : 𝓞 K19) * ωO) = _
        rw [map_add, map_add, map_mul, map_mul, map_ofNat, map_intCast, map_intCast]
        rfl
      have h2O : ((2 : 𝓞 K19) : K19) = 2 := by
        change (algebraMap (𝓞 K19) K19) 2 = 2
        exact map_ofNat _ 2
      dsimp [z₂, a₂, b₂]
      rw [h2O, ht2]
      have hz2 : (2 : K19) * z - 2 * (t₁ : K19) = 2 * z' := by dsimp [z']; ring
      push_cast
      linear_combination hz2 + 2 * hz'_eq
    by_cases hz₂0 : z₂ ≠ 0
    · refine ⟨2, t₂, hmk 2 t₂ hz₂0 ?_⟩
      have hc : z₂ = (((a₂ + b₂ / 2 : ℚ)) : K19) + (((b₂ / 2 : ℚ)) : K19) * α19 := by
        rw [hz₂_eq]; dsimp [ω19]; push_cast; ring
      rw [qNorm_eq hc]
      have h1 : (a₂ + b₂ / 2) ^ 2 ≤ 1 / 4 := by rw [abs_le] at ha₂b₂; nlinarith
      have h2 : b₂ ^ 2 < 1 / 9 := by rw [abs_lt] at hb₂_lt; nlinarith
      nlinarith
    · push Not at hz₂0
      have hc0 : (0 : K19) = (((a₂ + b₂ / 2 : ℚ)) : K19) + (((b₂ / 2 : ℚ)) : K19) * α19 := by
        rw [← hz₂0, hz₂_eq]; dsimp [ω19]; push_cast; ring
      have h00 : (0 : K19) = ((0 : ℚ) : K19) + ((0 : ℚ) : K19) * α19 := by simp
      obtain ⟨hsum0, hhalf0⟩ := coords_unique (hc0.symm.trans h00)
      have hb₂0 : b₂ = 0 := by linarith
      have ha₂0 : a₂ = 0 := by linarith
      have h2b : 2 * b = (q₂ : ℚ) := by dsimp [b₂] at hb₂0; linarith
      have h2a : 2 * a = (p₂ : ℚ) := by dsimp [a₂] at ha₂0; linarith
      rw [abs_le] at hab_abs
      by_cases hbp : 0 ≤ b
      · have hq2 : (q₂ : ℚ) = 1 := by simp [q₂, hbp]
        have hb_val : b = 1 / 2 := by linarith
        have hp2_bounds : (-3 : ℚ) / 2 ≤ (p₂ : ℚ) ∧ (p₂ : ℚ) ≤ 1 / 2 := by
          constructor <;> linarith
        have hp2_int : p₂ = -1 ∨ p₂ = 0 := by
          have hlo : (-2 : ℤ) < p₂ := by
            have : ((-2 : ℤ) : ℚ) < (p₂ : ℚ) := by push_cast; linarith
            exact_mod_cast this
          have hhi : p₂ < 1 := by
            have : (p₂ : ℚ) < ((1 : ℤ) : ℚ) := by push_cast; linarith
            exact_mod_cast this
          omega
        rcases hp2_int with hp2_m1 | hp2_0
        · have ha_val : a = -(1 / 2) := by rw [hp2_m1] at h2a; push_cast at h2a; linarith
          let s := ωO
          let t := ωO * t₁ - 2
          have hres : (s : K19) * z - (t : K19) = -((1 / 2 : ℚ) : K19) := by
            have hz'v : z' = -((1 / 2 : ℚ) : K19) + ((1 / 2 : ℚ) : K19) * ω19 := by
              rw [hz'_eq, ha_val, hb_val, Rat.cast_neg]
            have hstep : (s : K19) * z - (t : K19) = ω19 * z' + 2 := by
              have ht : (t : K19) = ω19 * (t₁ : K19) - 2 := by
                change (algebraMap (𝓞 K19) K19) (ωO * t₁ - 2) = _
                rw [map_sub, map_mul, map_ofNat]; rfl
              have hs : (s : K19) = ω19 := rfl
              rw [hs, ht]; dsimp [z']; ring
            rw [hstep, hz'v]
            push_cast
            linear_combination (1 / 2 : K19) * ω19_sq
          refine ⟨s, t, hmk s t ?_ ?_⟩
          · rw [hres]; norm_num
          · rw [hres]
            have hc : (-((1 / 2 : ℚ) : K19)) = (((-(1 / 2) : ℚ)) : K19) + ((0 : ℚ) : K19) * α19 := by
              push_cast; ring
            rw [qNorm_eq hc]
            norm_num
        · have ha_val : a = 0 := by rw [hp2_0] at h2a; push_cast at h2a; linarith
          let s := ωO - 1
          let t := (ωO - 1) * t₁ - 2
          have hres : (s : K19) * z - (t : K19) = -((1 / 2 : ℚ) : K19) := by
            have hz'v : z' = ((1 / 2 : ℚ) : K19) * ω19 := by
              rw [hz'_eq, ha_val, hb_val]; push_cast; ring
            have hstep : (s : K19) * z - (t : K19) = (ω19 - 1) * z' + 2 := by
              have ht : (t : K19) = (ω19 - 1) * (t₁ : K19) - 2 := by
                change (algebraMap (𝓞 K19) K19) ((ωO - 1) * t₁ - 2) = _
                rw [map_sub, map_mul, map_sub, map_one, map_ofNat]; rfl
              have hs : (s : K19) = ω19 - 1 := by
                change (algebraMap (𝓞 K19) K19) (ωO - 1) = _
                rw [map_sub, map_one]; rfl
              rw [hs, ht]; dsimp [z']; ring
            rw [hstep, hz'v]
            push_cast
            linear_combination (1 / 2 : K19) * ω19_sq
          refine ⟨s, t, hmk s t ?_ ?_⟩
          · rw [hres]; norm_num
          · rw [hres]
            have hc : (-((1 / 2 : ℚ) : K19)) = (((-(1 / 2) : ℚ)) : K19) + ((0 : ℚ) : K19) * α19 := by
              push_cast; ring
            rw [qNorm_eq hc]
            norm_num
      · push Not at hbp
        have hq2 : (q₂ : ℚ) = -1 := by simp [q₂, not_le.mpr hbp]
        have hb_val : b = -(1 / 2) := by linarith
        have hp2_bounds : -(1 / 2 : ℚ) ≤ (p₂ : ℚ) ∧ (p₂ : ℚ) ≤ 3 / 2 := by
          constructor <;> linarith
        have hp2_int : p₂ = 0 ∨ p₂ = 1 := by
          have hlo : (-1 : ℤ) < p₂ := by
            have : ((-1 : ℤ) : ℚ) < (p₂ : ℚ) := by push_cast; linarith
            exact_mod_cast this
          have hhi : p₂ < 2 := by
            have : (p₂ : ℚ) < ((2 : ℤ) : ℚ) := by push_cast; linarith
            exact_mod_cast this
          omega
        rcases hp2_int with hp2_0 | hp2_1
        · have ha_val : a = 0 := by rw [hp2_0] at h2a; push_cast at h2a; linarith
          let s := ωO - 1
          let t := (ωO - 1) * t₁ + 2
          have hres : (s : K19) * z - (t : K19) = ((1 / 2 : ℚ) : K19) := by
            have hz'v : z' = -(((1 / 2 : ℚ) : K19) * ω19) := by
              rw [hz'_eq, ha_val, hb_val]; push_cast; ring
            have hstep : (s : K19) * z - (t : K19) = (ω19 - 1) * z' - 2 := by
              have ht : (t : K19) = (ω19 - 1) * (t₁ : K19) + 2 := by
                change (algebraMap (𝓞 K19) K19) ((ωO - 1) * t₁ + 2) = _
                rw [map_add, map_mul, map_sub, map_one, map_ofNat]; rfl
              have hs : (s : K19) = ω19 - 1 := by
                change (algebraMap (𝓞 K19) K19) (ωO - 1) = _
                rw [map_sub, map_one]; rfl
              rw [hs, ht]; dsimp [z']; ring
            rw [hstep, hz'v]
            push_cast
            linear_combination -(1 / 2 : K19) * ω19_sq
          refine ⟨s, t, hmk s t ?_ ?_⟩
          · rw [hres]; norm_num
          · rw [hres]
            have hc : (((1 / 2 : ℚ) : K19)) = (((1 / 2 : ℚ)) : K19) + ((0 : ℚ) : K19) * α19 := by
              push_cast; ring
            rw [qNorm_eq hc]
            norm_num
        · have ha_val : a = 1 / 2 := by rw [hp2_1] at h2a; push_cast at h2a; linarith
          let s := ωO
          let t := ωO * t₁ + 2
          have hres : (s : K19) * z - (t : K19) = ((1 / 2 : ℚ) : K19) := by
            have hz'v : z' = ((1 / 2 : ℚ) : K19) - ((1 / 2 : ℚ) : K19) * ω19 := by
              rw [hz'_eq, ha_val, hb_val]; push_cast; ring
            have hstep : (s : K19) * z - (t : K19) = ω19 * z' - 2 := by
              have ht : (t : K19) = ω19 * (t₁ : K19) + 2 := by
                change (algebraMap (𝓞 K19) K19) (ωO * t₁ + 2) = _
                rw [map_add, map_mul, map_ofNat]; rfl
              have hs : (s : K19) = ω19 := rfl
              rw [hs, ht]; dsimp [z']; ring
            rw [hstep, hz'v]
            push_cast
            linear_combination -(1 / 2 : K19) * ω19_sq
          refine ⟨s, t, hmk s t ?_ ?_⟩
          · rw [hres]; norm_num
          · rw [hres]
            have hc : (((1 / 2 : ℚ) : K19)) = (((1 / 2 : ℚ)) : K19) + ((0 : ℚ) : K19) * α19 := by
              push_cast; ring
            rw [qNorm_eq hc]
            norm_num

private lemma isPrincipalIdealRing_K19 : IsPrincipalIdealRing (𝓞 K19) := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨0, by simp⟩
  · have hne : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ intNorm y = n := by
      have hsub : ∃ y ∈ I, y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hI
        ext y
        simp only [Submodule.mem_bot]
        exact ⟨hall y, fun hy => hy ▸ I.zero_mem⟩
      obtain ⟨y, hyI, hy0⟩ := hsub
      exact ⟨intNorm y, y, hyI, hy0, rfl⟩
    classical
    let n₀ := Nat.find hne
    obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hne
    refine ⟨y, ?_⟩
    apply le_antisymm
    · intro x hxI
      rw [Ideal.mem_span_singleton]
      by_contra hnd
      obtain ⟨s, t, hpos, hlt⟩ := dedekind_hasse_step x y hy0 hnd
      have hmem : s * x - t * y ∈ I :=
        I.sub_mem (I.mul_mem_left s hxI) (I.mul_mem_left t hyI)
      have hne0 : s * x - t * y ≠ 0 := fun h0 => by
        rw [h0, (intNorm_eq_zero_iff 0).mpr rfl] at hpos
        omega
      have hmin := Nat.find_min hne (show intNorm (s * x - t * y) < n₀ by omega)
      exact hmin ⟨s * x - t * y, hmem, hne0, rfl⟩
    · rwa [Ideal.span_singleton_le_iff_mem]

private lemma hasClassNumber_19_1 : OeisA38552.HasClassNumber 19 1 := by
  refine ⟨p19_irreducible, ?_⟩
  change NumberField.classNumber K19 = 1
  exact NumberField.classNumber_eq_one_iff.mpr isPrincipalIdealRing_K19

private lemma not_hasClassNumber_3_0 : ¬ OeisA38552.HasClassNumber 3 0 := by
  rintro ⟨h, hcard⟩
  have : Fact (Irreducible (X ^ 2 + C ((3 : ℕ) : ℚ))) := ⟨h⟩
  exact NumberField.classNumber_ne_zero _ hcard

end OMA.P_OeisA38552_mod_24_of_isA038552_R1_H4_R1_H1

theorem OMA.solution : OMA.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact False.elim (OMA.P_OeisA38552_mod_24_of_isA038552_R1_H4_R1_H1.not_hasClassNumber_3_0 h)
  · intro _
    exact ⟨19, by omega, (by norm_num : Nat.Prime 19).squarefree,
      OMA.P_OeisA38552_mod_24_of_isA038552_R1_H4_R1_H1.hasClassNumber_19_1⟩
  · intro _
    exact ⟨19, by omega, (by norm_num : Nat.Prime 19).squarefree,
      OMA.P_OeisA38552_mod_24_of_isA038552_R1_H4_R1_H1.hasClassNumber_19_1⟩
