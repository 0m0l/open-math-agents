import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1.H1`.

Using a uniform quadratic-field framework for `K = AdjoinRoot (X ^ 2 + C (k : ℚ))` with
`Squarefree k` and `k + 1 = 4 * c`, we establish the integral basis `{1, (1 + √(-k))/2}`,
compute `discr K = -k` and `nrComplexPlaces K = 1`, and apply Minkowski's bound together with
explicit prime-ideal decompositions to prove:
* `classNumber (K 7) = 1` (ruling out `HasClassNumber 7 2` and `HasClassNumber 7 4`),
* `classNumber (K 15) ≤ 2` (ruling out `HasClassNumber 15 4`),
* `HasClassNumber 35 2` (witnessing `m = 35 > 15` for `HasClassNumber 15 2`),
* `HasClassNumber 155 4` (witnessing `m = 155 > 55 > 39` for `HasClassNumber 39 4` and `HasClassNumber 55 4`).
-/

namespace OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1

open NumberField Polynomial
open scoped nonZeroDivisors

section QuadField

variable (k c : ℕ)

private noncomputable def polyK : ℚ[X] := X ^ 2 + C (k : ℚ)

private lemma polyK_natDegree : (polyK k).natDegree = 2 := by
  dsimp [polyK]
  compute_degree!

private lemma polyK_monic : (polyK k).Monic := by
  dsimp [polyK]
  exact Polynomial.monic_X_pow_add_C (k : ℚ) (by norm_num)

private lemma polyK_ne_zero : polyK k ≠ 0 := (polyK_monic k).ne_zero

private lemma polyK_irreducible (hk : 0 < k) : Irreducible (polyK k) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hno : ∀ r : ℚ, (polyK k).eval r ≠ 0 := by
    intro r
    simp only [polyK, eval_add, eval_pow, eval_X, eval_C]
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [polyK_natDegree] at hdeg
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact polyK_ne_zero k hfg
    have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact polyK_ne_zero k hfg
    have hdeg : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, polyK_natDegree]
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
        exact hno r (by rw [hfg, eval_mul, hfr, zero_mul])

private abbrev QK (k : ℕ) := AdjoinRoot (polyK k)

private noncomputable def αK (k : ℕ) : QK k := AdjoinRoot.root (polyK k)

private lemma αK_sq (k : ℕ) : (αK k) ^ 2 = -(k : QK k) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (polyK k)) (αK k) (X ^ 2 + C (k : ℚ)) = 0 :=
    AdjoinRoot.eval₂_root (polyK k)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_natCast] at h
  linear_combination h

private noncomputable def ωK (k : ℕ) [Fact (Irreducible (polyK k))] : QK k :=
  (1 + αK k) / 2

private lemma ωK_sq {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    (ωK k) ^ 2 = ωK k - (c : QK k) := by
  have hkc : (k : QK k) + 1 = 4 * (c : QK k) := by exact_mod_cast hc
  dsimp only [ωK]
  linear_combination (1 / 4 : QK k) * αK_sq k - (1 / 4 : QK k) * hkc

private lemma ωK_isIntegral {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    IsIntegral ℤ (ωK k) := by
  refine ⟨X ^ 2 - X + C (c : ℤ), ?_, ?_⟩
  · have h1 : (X ^ 2 - X + C (c : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_intCast, Int.cast_natCast]
    linear_combination ωK_sq hc

private noncomputable def ωO {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    𝓞 (QK k) :=
  ⟨ωK k, ωK_isIntegral hc⟩

private lemma ωO_sq {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    (ωO hc) ^ 2 = ωO hc - (c : 𝓞 (QK k)) := by
  apply Subtype.ext
  change (ωK k) ^ 2 = ωK k - (c : QK k)
  exact ωK_sq hc

private lemma exists_coords_K {k : ℕ} [Fact (Irreducible (polyK k))] (z : QK k) :
    ∃ p q : ℚ, z = (p : QK k) + (q : QK k) * αK k := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  let r := f %ₘ polyK k
  have hmk : AdjoinRoot.mk (polyK k) f = AdjoinRoot.mk (polyK k) r := by
    have hdiv := Polynomial.modByMonic_add_div f (polyK k)
    have h1 : AdjoinRoot.mk (polyK k) (r + polyK k * (f /ₘ polyK k)) = AdjoinRoot.mk (polyK k) f :=
      congrArg (AdjoinRoot.mk (polyK k)) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
    exact h1.symm
  have hr_deg : r.degree ≤ 1 := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero]; exact bot_le
    · have hlt := Polynomial.degree_modByMonic_lt f (polyK_monic k)
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree (polyK_ne_zero k),
        polyK_natDegree] at hlt
      have hnat : r.natDegree < 2 := by exact_mod_cast hlt
      rw [Polynomial.degree_eq_natDegree hr0]
      exact_mod_cast (show r.natDegree ≤ 1 by omega)
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hr_deg
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hmk]
  conv_lhs => rw [hr_eq]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hof : ∀ q : ℚ, AdjoinRoot.of (polyK k) q = (q : QK k) :=
    fun q => map_ratCast (AdjoinRoot.of (polyK k)) q
  rw [hof, hof]
  change (r.coeff 1 : QK k) * αK k + (r.coeff 0 : QK k) =
    (r.coeff 0 : QK k) + (r.coeff 1 : QK k) * αK k
  ring

private lemma coords_unique_K {k : ℕ} [Fact (Irreducible (polyK k))] (hk : 0 < k)
    {p₁ q₁ p₂ q₂ : ℚ}
    (h : (p₁ : QK k) + (q₁ : QK k) * αK k = (p₂ : QK k) + (q₂ : QK k) * αK k) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsub : ((p₁ - p₂ : ℚ) : QK k) + ((q₁ - q₂ : ℚ) : QK k) * αK k = 0 := by
    push_cast; linear_combination h
  by_cases hq : q₁ = q₂
  · refine ⟨?_, hq⟩
    rw [hq, sub_self, Rat.cast_zero, zero_mul, add_zero] at hsub
    have h0 : p₁ - p₂ = 0 := by exact_mod_cast hsub
    linarith
  · exfalso
    have hq' : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hq
    have hqK : ((q₁ - q₂ : ℚ) : QK k) ≠ 0 := by exact_mod_cast hq'
    have hα : αK k = (((-(p₁ - p₂) / (q₁ - q₂) : ℚ)) : QK k) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hqK]
      linear_combination hsub
    have hsq : ((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + (k : ℚ) : ℚ) = 0 := by
      have hK : (((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + (k : ℚ) : ℚ) : QK k) = 0 := by
        rw [Rat.cast_add, Rat.cast_pow, Rat.cast_natCast, ← hα, αK_sq]
        ring
      exact_mod_cast hK
    nlinarith [sq_nonneg (-(p₁ - p₂) / (q₁ - q₂))]

private lemma isInt_of_mul_sqf_sq_int {k : ℕ} (hsq : Squarefree k) {r : ℚ} {m : ℤ}
    (h : (k : ℚ) * r ^ 2 = (m : ℚ)) : ∃ v : ℤ, (v : ℚ) = r := by
  have hden : r.den = 1 := by
    have hnum : (k : ℤ) * r.num ^ 2 = m * (r.den : ℤ) ^ 2 := by
      have hrat : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have hq : (k : ℚ) * (r.num : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
        rw [← hrat] at h
        field_simp [hd0] at h
        linarith
      exact_mod_cast hq
    have hdvd : (r.den : ℤ) ^ 2 ∣ (k : ℤ) * r.num ^ 2 := ⟨m, by linarith⟩
    have hdvdN : r.den ^ 2 ∣ k * r.num.natAbs ^ 2 := by
      have : ((r.den ^ 2 : ℕ) : ℤ) ∣ ((k * r.num.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        simpa [sq_abs, Int.natCast_natAbs] using hdvd
      exact Int.ofNat_dvd.mp this
    have hcop : (r.den ^ 2).Coprime (r.num.natAbs ^ 2) :=
      (r.reduced.symm.pow_left 2).pow_right 2
    have hdk : r.den * r.den ∣ k := by
      simpa [sq] using hcop.dvd_of_dvd_mul_right hdvdN
    exact Nat.isUnit_iff.mp (hsq r.den hdk)
  refine ⟨r.num, ?_⟩
  rw [← Rat.num_div_den r, hden]
  simp

private lemma ringOfIntegers_basis_rep {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (x : 𝓞 (QK k)) :
    ∃ a b : ℤ, x = (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  obtain ⟨p, q, hspec⟩ := exists_coords_K (x : QK k)
  have hx : IsIntegral ℤ (x : QK k) := x.2
  suffices hK : ∃ a b : ℤ, (x : QK k) = (a : QK k) + (b : QK k) * ωK k by
    obtain ⟨a, b, hab⟩ := hK
    refine ⟨a, b, Subtype.ext ?_⟩
    change (x : QK k) = (algebraMap (𝓞 (QK k)) (QK k)) ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc)
    rw [hab, map_add, map_mul, map_intCast, map_intCast]
    rfl
  by_cases hq : q = 0
  · have hp_int : IsIntegral ℤ p := by
      rw [hq, Rat.cast_zero, zero_mul, add_zero] at hspec
      obtain ⟨f, hf_monic, hf_eval⟩ := hx
      refine ⟨f, hf_monic, ?_⟩
      rw [hspec] at hf_eval
      have hcomp : (algebraMap ℚ (QK k)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (QK k) := by
        ext; simp
      have hmap : Polynomial.eval₂ (algebraMap ℤ (QK k)) ((p : ℚ) : QK k) f =
          ((Polynomial.eval₂ (algebraMap ℤ ℚ) p f : ℚ) : QK k) := by
        rw [← hcomp]
        exact (Polynomial.hom_eval₂ f (algebraMap ℤ ℚ) (algebraMap ℚ (QK k)) p).symm
      rw [hmap] at hf_eval
      exact_mod_cast hf_eval
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
    refine ⟨a, 0, ?_⟩
    rw [hspec, hq, ← ha]
    simp
  · let M : ℚ[X] := X ^ 2 - C (2 * p) * X + C (p ^ 2 + (k : ℚ) * q ^ 2)
    have hM_deg : M.natDegree = 2 := by dsimp [M]; compute_degree!
    have hM_monic : M.Monic := by
      dsimp [M]
      have hdeg : (X ^ 2 - C (2 * p) * X + C (p ^ 2 + (k : ℚ) * q ^ 2) : ℚ[X]).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hM_eval : Polynomial.aeval (x : QK k) M = 0 := by
      simp only [M, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      rw [hspec]
      push_cast
      linear_combination (q : QK k) ^ 2 * αK_sq k
    have hM_no_root : ∀ r : ℚ, M.eval r ≠ 0 := by
      intro r hr
      simp only [M, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hr
      have hsq0 : (r - p) ^ 2 + (k : ℚ) * q ^ 2 = 0 := by linarith
      have hpos : 0 < (k : ℚ) * q ^ 2 := mul_pos hkQ (sq_pos_of_ne_zero hq)
      nlinarith [sq_nonneg (r - p)]
    have hM_irred : Irreducible M := by
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hM_deg] at h0; omega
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
    have hmin : minpoly ℚ (x : QK k) = M :=
      (minpoly.eq_of_irreducible_of_monic hM_irred hM_eval hM_monic).symm
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) (S := QK k) hx
    rw [hmin] at hmap
    let g := minpoly ℤ (x : QK k)
    have hc1 : (g.coeff 1 : ℚ) = -(2 * p) := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 1) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    have hc0 : (g.coeff 0 : ℚ) = p ^ 2 + (k : ℚ) * q ^ 2 := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 0) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    let u : ℤ := -(g.coeff 1)
    let w : ℤ := g.coeff 0
    have hu : (u : ℚ) = 2 * p := by dsimp [u]; linarith
    have hw : (w : ℚ) = p ^ 2 + (k : ℚ) * q ^ 2 := hc0
    have hksq : (k : ℚ) * (2 * q) ^ 2 = ((4 * w - u ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hu, hw]; ring
    obtain ⟨v, hv⟩ := isInt_of_mul_sqf_sq_int hsq hksq
    have hcong : u ^ 2 + (k : ℤ) * v ^ 2 = 4 * w := by
      have hq4 : ((u ^ 2 + (k : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast; rw [hu, hv, hw]; ring
      exact_mod_cast hq4
    have hk4 : (k : ℤ) % 4 = 3 := by omega
    have hpar : (u - v) % 2 = 0 := by
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
      · omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) := by omega
        have hv_eq : v = 2 * (v / 2) + 1 := by omega
        have hsq1 : u ^ 2 = 4 * (u / 2) ^ 2 := (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * ((v / 2) ^ 2 + v / 2) + 1 := (congrArg (· ^ 2) hv_eq).trans (by ring)
        have hk_eq : (k : ℤ) = 4 * (c : ℤ) - 1 := by omega
        have hmul : (k : ℤ) * v ^ 2 = 4 * ((c : ℤ) * v ^ 2 - ((v / 2) ^ 2 + v / 2)) - 1 := by
          rw [hk_eq]; linear_combination -hsq2
        omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) + 1 := by omega
        have hv_eq : v = 2 * (v / 2) := by omega
        have hsq1 : u ^ 2 = 4 * ((u / 2) ^ 2 + u / 2) + 1 := (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * (v / 2) ^ 2 := (congrArg (· ^ 2) hv_eq).trans (by ring)
        have hmul : (k : ℤ) * v ^ 2 = 4 * ((k : ℤ) * (v / 2) ^ 2) := by
          linear_combination (k : ℤ) * hsq2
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
    dsimp [ωK]
    push_cast
    ring

private lemma basis_unique {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hk : 0 < k) (hc : k + 1 = 4 * c) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : 𝓞 (QK k)) + (b₁ : 𝓞 (QK k)) * ωO hc =
      (a₂ : 𝓞 (QK k)) + (b₂ : 𝓞 (QK k)) * ωO hc) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hK : ((a₁ : ℚ) + (b₁ : ℚ) / 2 : QK k) + ((b₁ : ℚ) / 2 : QK k) * αK k =
      ((a₂ : ℚ) + (b₂ : ℚ) / 2 : QK k) + ((b₂ : ℚ) / 2 : QK k) * αK k := by
    have hval := congrArg (algebraMap (𝓞 (QK k)) (QK k)) h
    rw [map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, map_intCast] at hval
    change (a₁ : QK k) + (b₁ : QK k) * ωK k = (a₂ : QK k) + (b₂ : QK k) * ωK k at hval
    dsimp [ωK] at hval
    push_cast
    linear_combination hval
  have hK' : (((a₁ : ℚ) + (b₁ : ℚ) / 2 : ℚ) : QK k) + (((b₁ : ℚ) / 2 : ℚ) : QK k) * αK k =
      (((a₂ : ℚ) + (b₂ : ℚ) / 2 : ℚ) : QK k) + (((b₂ : ℚ) / 2 : ℚ) : QK k) * αK k := by
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using hK
  obtain ⟨h1, h2⟩ := coords_unique_K hk hK'
  have hb : (b₁ : ℚ) = (b₂ : ℚ) := by linarith
  have ha : (a₁ : ℚ) = (a₂ : ℚ) := by linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private noncomputable def intBasis {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) : Module.Basis (Fin 2) ℤ (𝓞 (QK k)) :=
  Module.Basis.mk (v := ![1, ωO hc])
    (by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zsmul_eq_mul, mul_one] at hf
      have h0 : (f 0 : 𝓞 (QK k)) + (f 1 : 𝓞 (QK k)) * ωO hc =
          ((0 : ℤ) : 𝓞 (QK k)) + ((0 : ℤ) : 𝓞 (QK k)) * ωO hc := by
        simpa using hf
      obtain ⟨h00, h10⟩ := basis_unique (Nat.pos_of_ne_zero hsq.ne_zero) hc h0
      intro i
      fin_cases i
      · exact h00
      · exact h10)
    (by
      intro x _
      obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a, b], ?_⟩
      simp [Fin.sum_univ_two, zsmul_eq_mul])

private lemma trace_and_norm_elem {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (a b : ℤ) :
    Algebra.trace ℤ (𝓞 (QK k)) ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) = 2 * a + b ∧
    Algebra.norm ℤ ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) = a ^ 2 + a * b + (c : ℤ) * b ^ 2 := by
  let B := intBasis hsq hc
  let x : 𝓞 (QK k) := (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc
  have hB0 : B 0 = 1 := by simp [B, intBasis]
  have hB1 : B 1 = ωO hc := by simp [B, intBasis]
  have hmul0 : x * B 0 = a • B 0 + b • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]; ring
  have hmul1 : x * B 1 = (-(c : ℤ) * b) • B 0 + (a + b) • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]
    push_cast
    linear_combination (b : 𝓞 (QK k)) * ωO_sq hc
  have hmat : Algebra.leftMulMatrix B x = !![a, -(c : ℤ) * b; b, a + b] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change (B.repr (x * B 0)) i = _
      rw [hmul0, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
    · change (B.repr (x * B 1)) i = _
      rw [hmul1, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
  constructor
  · rw [Algebra.trace_eq_matrix_trace B]
    change (Algebra.leftMulMatrix B x).trace = 2 * a + b
    rw [hmat]
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  · rw [Algebra.norm_eq_matrix_det B]
    change (Algebra.leftMulMatrix B x).det = a ^ 2 + a * b + (c : ℤ) * b ^ 2
    rw [hmat]
    simp [Matrix.det_fin_two]
    ring

private lemma discr_QK {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) :
    NumberField.discr (QK k) = -(k : ℤ) := by
  let B := intBasis hsq hc
  rw [← NumberField.discr_eq_discr (K := QK k) B, Algebra.discr_def]
  have hB0 : B 0 = 1 := by simp [B, intBasis]
  have hB1 : B 1 = ωO hc := by simp [B, intBasis]
  have ht00 : Algebra.trace ℤ (𝓞 (QK k)) (B 0 * B 0) = 2 := by
    have h := (trace_and_norm_elem hsq hc 1 0).1
    simpa [hB0] using h
  have ht01 : Algebra.trace ℤ (𝓞 (QK k)) (B 0 * B 1) = 1 := by
    have h := (trace_and_norm_elem hsq hc 0 1).1
    simpa [hB0, hB1] using h
  have ht10 : Algebra.trace ℤ (𝓞 (QK k)) (B 1 * B 0) = 1 := by
    rw [mul_comm]; exact ht01
  have ht11 : Algebra.trace ℤ (𝓞 (QK k)) (B 1 * B 1) = 1 - 2 * (c : ℤ) := by
    have h := (trace_and_norm_elem hsq hc (-(c : ℤ)) 1).1
    simp only [Int.cast_neg, Int.cast_natCast] at h
    have hsq1 : B 1 * B 1 = -((c : ℕ) : 𝓞 (QK k)) + ((1 : ℤ) : 𝓞 (QK k)) * ωO hc := by
      rw [hB1, ← sq, ωO_sq hc]; push_cast; ring
    rw [hsq1, h]
    ring
  have hmat : Algebra.traceMatrix ℤ B = !![(2 : ℤ), 1; 1, 1 - 2 * (c : ℤ)] := by
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    fin_cases i <;> fin_cases j
    · exact ht00
    · exact ht01
    · exact ht10
    · exact ht11
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

private lemma finrank_QK {k : ℕ} [Fact (Irreducible (polyK k))] :
    Module.finrank ℚ (QK k) = 2 := by
  rw [(AdjoinRoot.powerBasis (polyK_ne_zero k)).finrank, AdjoinRoot.powerBasis_dim, polyK_natDegree]

private lemma nrComplexPlaces_QK {k : ℕ} [Fact (Irreducible (polyK k))] (hk : 0 < k) :
    NumberField.InfinitePlace.nrComplexPlaces (QK k) = 1 := by
  have hrank : NumberField.InfinitePlace.nrRealPlaces (QK k) +
      2 * NumberField.InfinitePlace.nrComplexPlaces (QK k) = 2 := by
    rw [NumberField.InfinitePlace.card_add_two_mul_card_eq_rank, finrank_QK]
  have hreal0 : NumberField.InfinitePlace.nrRealPlaces (QK k) = 0 := by
    have hempty : IsEmpty { w : NumberField.InfinitePlace (QK k) // w.IsReal } := by
      refine ⟨fun w => ?_⟩
      obtain ⟨φ, hφ_real, _⟩ := w.2
      let ψ : QK k →+* ℝ := hφ_real.embedding
      have h1 : (ψ (αK k)) ^ 2 = -(k : ℝ) := by
        rw [← map_pow, αK_sq k, map_neg, map_natCast]
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      nlinarith [sq_nonneg (ψ (αK k))]
    classical
    exact Fintype.card_eq_zero_iff.mpr hempty
  omega

private lemma exists_ideal_norm_le {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (B : ℕ)
    (hB : (k : ℝ) < ((B + 1 : ℕ) : ℝ) ^ 2 * (3.14 / 2) ^ 2)
    (C : ClassGroup (𝓞 (QK k))) :
    ∃ I : (Ideal (𝓞 (QK k)))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 (QK k))) ≤ B := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨I, hIC, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hIC, ?_⟩
  rw [nrComplexPlaces_QK hk, finrank_QK, discr_QK hsq hc] at hInorm
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi0 : (0 : ℝ) < Real.pi := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hInorm' : (Ideal.absNorm (I : Ideal (𝓞 (QK k))) : ℝ) ≤ (2 / Real.pi) * √(k : ℝ) := by
    rw [pow_one, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hk0] at hInorm
    have hsimp : (4 / Real.pi) * (↑(Nat.factorial 2) / ((2 : ℕ) : ℝ) ^ 2 * √(k : ℝ)) =
        (2 / Real.pi) * √(k : ℝ) := by
      norm_num [Nat.factorial]
      ring
    linarith [hInorm, hsimp]
  have hsqrt : √(k : ℝ) < ((B + 1 : ℕ) : ℝ) * (3.14 / 2) := by
    have hrhs : 0 < ((B + 1 : ℕ) : ℝ) * (3.14 / 2) := by positivity
    rw [Real.sqrt_lt' hrhs]
    nlinarith
  have hlt : (2 / Real.pi) * √(k : ℝ) < ((B + 1 : ℕ) : ℝ) := by
    have h1 : 2 / Real.pi < 2 / (3.14 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
    have h2 : (2 / Real.pi) * √(k : ℝ) < (2 / (3.14 : ℝ)) * (((B + 1 : ℕ) : ℝ) * (3.14 / 2)) := by
      have hsqpos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
      nlinarith
    have h3 : (2 / (3.14 : ℝ)) * (((B + 1 : ℕ) : ℝ) * (3.14 / 2)) = ((B + 1 : ℕ) : ℝ) := by ring
    linarith
  have hnat_lt : (Ideal.absNorm (I : Ideal (𝓞 (QK k))) : ℝ) < ((B + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt hInorm' hlt
  have hnat : Ideal.absNorm (I : Ideal (𝓞 (QK k))) < B + 1 := by exact_mod_cast hnat_lt
  omega

private lemma classGroup_mem_of_prime_norm_le {k : ℕ} [Fact (Irreducible (polyK k))]
    (S : Subgroup (ClassGroup (𝓞 (QK k)))) (B : ℕ)
    (hP : ∀ (P : Ideal (𝓞 (QK k))), P.IsPrime → (hPne : P ≠ 0) → Ideal.absNorm P ≤ B →
      ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ ∈ S)
    (I : (Ideal (𝓞 (QK k)))⁰) (hI : Ideal.absNorm (I : Ideal (𝓞 (QK k))) ≤ B) :
    ClassGroup.mk0 I ∈ S := by
  suffices h : ∀ n : ℕ, n ≤ B → ∀ J : (Ideal (𝓞 (QK k)))⁰,
      Ideal.absNorm (J : Ideal (𝓞 (QK k))) = n → ClassGroup.mk0 J ∈ S by
    exact h (Ideal.absNorm (I : Ideal (𝓞 (QK k)))) hI I rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnB J hJn
    by_cases htop : (J : Ideal (𝓞 (QK k))) = ⊤
    · have hJ1 : J = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
      rw [hJ1, map_one]
      exact S.one_mem
    · obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal (J : Ideal (𝓞 (QK k))) htop
      have hPprime : P.IsPrime := hPmax.isPrime
      have hPdvd : P ∣ (J : Ideal (𝓞 (QK k))) := Ideal.dvd_iff_le.mpr hJP
      obtain ⟨L, hJL⟩ := hPdvd
      have hJne : (J : Ideal (𝓞 (QK k))) ≠ 0 := nonZeroDivisors.ne_zero J.2
      have hPne : P ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hJL; exact hJne hJL
      have hLne : L ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hJL; exact hJne hJL
      have hnorm : n = Ideal.absNorm P * Ideal.absNorm L := by
        rw [← hJn, hJL, map_mul]
      have hPgt1 : 1 < Ideal.absNorm P := by
        have hPpos : 0 < Ideal.absNorm P :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPne)
        have hPne1 : Ideal.absNorm P ≠ 1 := fun h1 =>
          hPmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        omega
      have hLpos : 0 < Ideal.absNorm L :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hLne)
      have hPle : Ideal.absNorm P ≤ B := by nlinarith
      have hLlt : Ideal.absNorm L < n := by nlinarith
      let P0 : (Ideal (𝓞 (QK k)))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩
      let L0 : (Ideal (𝓞 (QK k)))⁰ := ⟨L, mem_nonZeroDivisors_of_ne_zero hLne⟩
      have hJeq : J = P0 * L0 := Subtype.ext hJL
      rw [hJeq, map_mul]
      exact S.mul_mem (hP P hPprime hPne hPle) (ih (Ideal.absNorm L) hLlt (by omega) L0 rfl)

private lemma exists_prime_dvd_in_primeIdeal {k : ℕ} [Fact (Irreducible (polyK k))]
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hPne : P ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Ideal.absNorm P ∧ (p : 𝓞 (QK k)) ∈ P := by
  have hmem : ((Ideal.absNorm P : ℕ) : 𝓞 (QK k)) ∈ P := Ideal.absNorm_mem P
  have hpos : 0 < Ideal.absNorm P :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPne)
  have hne1 : Ideal.absNorm P ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  suffices h : ∀ m : ℕ, 1 < m → (m : 𝓞 (QK k)) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 (QK k)) ∈ P by
    obtain ⟨p, hp, hdvd, hpmem⟩ := h (Ideal.absNorm P) (by omega) hmem
    exact ⟨p, hp, Nat.le_of_dvd hpos hdvd, hpmem⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hmP
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_rfl, hmP⟩
    · obtain ⟨a, ha_prime, ha_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      obtain ⟨b, rfl⟩ := ha_dvd
      have ha1 : 1 < a := ha_prime.one_lt
      have hb1 : 1 < b := by
        by_contra hle
        have hb : b = 0 ∨ b = 1 := by omega
        rcases hb with rfl | rfl
        · omega
        · simp at hp; exact hp ha_prime
      have hmul : (a : 𝓞 (QK k)) * (b : 𝓞 (QK k)) ∈ P := by
        simpa [Nat.cast_mul] using hmP
      rcases hP.mem_or_mem hmul with haP | hbP
      · exact ⟨a, ha_prime, dvd_mul_right a b, haP⟩
      · have hblt : b < a * b := by nlinarith
        obtain ⟨p, hpp, hpdvd, hpP⟩ := ih b hblt hb1 hbP
        exact ⟨p, hpp, dvd_mul_of_dvd_right hpdvd a, hpP⟩

private lemma int_dvd_of_mem_prime {k : ℕ} [Fact (Irreducible (polyK k))]
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) {p : ℕ} (hp : p.Prime)
    (hpP : (p : 𝓞 (QK k)) ∈ P) {z : ℤ} (hzP : (z : 𝓞 (QK k)) ∈ P) : (p : ℤ) ∣ z := by
  by_contra hnd
  have hcop : Nat.Coprime p z.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hnd (Int.natCast_dvd.mpr hd)
  have hbez : ∃ u v : ℤ, (p : ℤ) * u + z * v = 1 := by
    have h1 : (Nat.gcd p z.natAbs : ℤ) = 1 := by exact_mod_cast hcop
    refine ⟨Nat.gcdA p z.natAbs, if 0 ≤ z then Nat.gcdB p z.natAbs else -Nat.gcdB p z.natAbs, ?_⟩
    have hgcd := Nat.gcd_eq_gcd_ab p z.natAbs
    rw [h1] at hgcd
    by_cases hz0 : 0 ≤ z
    · simp only [hz0, ↓reduceIte]
      have hzabs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz0
      rw [hzabs] at hgcd
      linarith
    · simp only [hz0, ↓reduceIte]
      have hzabs : (z.natAbs : ℤ) = -z := by omega
      rw [hzabs] at hgcd
      linarith
  obtain ⟨u, v, huv⟩ := hbez
  have h1P : (1 : 𝓞 (QK k)) ∈ P := by
    have hcast : ((1 : ℤ) : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (u : 𝓞 (QK k)) + (z : 𝓞 (QK k)) * (v : 𝓞 (QK k)) := by
      have : ((p : ℤ) * u + z * v : ℤ) = 1 := huv
      simp [← this]
    rw [show (1 : 𝓞 (QK k)) = ((1 : ℤ) : 𝓞 (QK k)) by simp, hcast]
    exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hzP)
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)

private lemma inert_prime_eq_span {k c p : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (hp : p.Prime)
    (hinert : ∀ u v : ZMod p, u ^ 2 + u * v + (c : ZMod p) * v ^ 2 = 0 → u = 0 ∧ v = 0)
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hpP : (p : 𝓞 (QK k)) ∈ P) :
    P = Ideal.span {(p : 𝓞 (QK k))} := by
  apply le_antisymm
  · intro x hxP
    obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
    let conj : 𝓞 (QK k) := (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * (1 - ωO hc)
    have hnorm_eq : ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) * conj =
        ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : 𝓞 (QK k)) := by
      dsimp [conj]
      push_cast
      linear_combination -(b : 𝓞 (QK k)) ^ 2 * ωO_sq hc
    have hnormP : ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : 𝓞 (QK k)) ∈ P := by
      rw [← hnorm_eq]
      exact P.mul_mem_right conj hxP
    have hdvd : (p : ℤ) ∣ a ^ 2 + a * b + (c : ℤ) * b ^ 2 :=
      int_dvd_of_mem_prime P hP hp hpP hnormP
    have hmod : ((a : ZMod p)) ^ 2 + (a : ZMod p) * (b : ZMod p) +
        (c : ZMod p) * (b : ZMod p) ^ 2 = 0 := by
      have hz : ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      simpa using hz
    obtain ⟨ha0, hb0⟩ := hinert (a : ZMod p) (b : ZMod p) hmod
    have ha_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hb_dvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨a', rfl⟩ := ha_dvd
    obtain ⟨b', rfl⟩ := hb_dvd
    rw [Ideal.mem_span_singleton]
    refine ⟨(a' : 𝓞 (QK k)) + (b' : 𝓞 (QK k)) * ωO hc, ?_⟩
    push_cast
    ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hpP

private lemma split_prime_cases {k c p : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (hp : p.Prime) (hpc : p ∣ c)
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hpP : (p : 𝓞 (QK k)) ∈ P) :
    P = Ideal.span {(p : 𝓞 (QK k)), ωO hc} ∨
    P = Ideal.span {(p : 𝓞 (QK k)), ωO hc - 1} := by
  obtain ⟨q, hq⟩ := hpc
  have hprod : ωO hc * (ωO hc - 1) = (p : 𝓞 (QK k)) * (-(q : 𝓞 (QK k))) := by
    have hcq : (c : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (q : 𝓞 (QK k)) := by exact_mod_cast hq
    linear_combination ωO_sq hc - hcq
  have hprodP : ωO hc * (ωO hc - 1) ∈ P := by
    rw [hprod]
    exact P.mul_mem_right _ hpP
  rcases hP.mem_or_mem hprodP with hω | hω1
  · left
    apply le_antisymm
    · intro x hxP
      obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
      have haP : (a : 𝓞 (QK k)) ∈ P := by
        have : (a : 𝓞 (QK k)) = ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) - (b : 𝓞 (QK k)) * ωO hc := by ring
        rw [this]
        exact P.sub_mem hxP (P.mul_mem_left _ hω)
      obtain ⟨a', rfl⟩ := int_dvd_of_mem_prime P hP hp hpP haP
      have h1 : ((p : ℤ) * a' : 𝓞 (QK k)) ∈ Ideal.span {(p : 𝓞 (QK k)), ωO hc} := by
        push_cast
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have h2 : (b : 𝓞 (QK k)) * ωO hc ∈ Ideal.span {(p : 𝓞 (QK k)), ωO hc} :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      simpa using Ideal.add_mem _ h1 h2
    · rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hpP
      · exact hω
  · right
    apply le_antisymm
    · intro x hxP
      obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
      have habP : ((a + b : ℤ) : 𝓞 (QK k)) ∈ P := by
        have : ((a + b : ℤ) : 𝓞 (QK k)) =
            ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) - (b : 𝓞 (QK k)) * (ωO hc - 1) := by
          push_cast; ring
        rw [this]
        exact P.sub_mem hxP (P.mul_mem_left _ hω1)
      obtain ⟨m, hm⟩ := int_dvd_of_mem_prime P hP hp hpP habP
      have hrep : (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc =
          (p : 𝓞 (QK k)) * (m : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * (ωO hc - 1) := by
        have hm' : (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (m : 𝓞 (QK k)) := by
          exact_mod_cast hm
        linear_combination hm'
      rw [hrep]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hpP
      · exact hω1

private lemma split_mul_conj {k c p : ℕ} [Fact (Irreducible (polyK k))]
    (hc : k + 1 = 4 * c) (hpc : p ∣ c) :
    Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc - 1} =
      Ideal.span {(p : 𝓞 (QK k))} := by
  obtain ⟨q, hq⟩ := hpc
  apply le_antisymm
  · rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ Ideal.span {(p : 𝓞 (QK k))}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨p, rfl⟩
    · exact ⟨ωO hc - 1, rfl⟩
    · exact ⟨ωO hc, by ring⟩
    · refine ⟨-(q : 𝓞 (QK k)), ?_⟩
      have hcq : (c : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (q : 𝓞 (QK k)) := by exact_mod_cast hq
      linear_combination ωO_sq hc - hcq
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (p : 𝓞 (QK k)) * ωO hc ∈
        Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc - 1} := by
      have hm : ωO hc * (p : 𝓞 (QK k)) ∈
          Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc - 1} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      rw [mul_comm (ωO hc)] at hm
      exact hm
    have h2 : (p : 𝓞 (QK k)) * (ωO hc - 1) ∈
        Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc - 1} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    convert Ideal.sub_mem _ h1 h2 using 1
    ring

private lemma split_sq_eq_span_ω {k c p : ℕ} [Fact (Irreducible (polyK k))]
    (hc : k + 1 = 4 * c) (hp2 : c = p ^ 2) :
    (Ideal.span {(p : 𝓞 (QK k)), ωO hc}) ^ 2 = Ideal.span {ωO hc} := by
  rw [sq]
  apply le_antisymm
  · rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ Ideal.span {ωO hc}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · refine ⟨1 - ωO hc, ?_⟩
      have hcp : (c : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (p : 𝓞 (QK k)) := by
        have : c = p * p := by rw [hp2, sq]
        exact_mod_cast this
      linear_combination ωO_sq hc - hcp
    · exact ⟨p, by ring⟩
    · exact ⟨p, rfl⟩
    · exact ⟨ωO hc, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (p : 𝓞 (QK k)) * (p : 𝓞 (QK k)) ∈
        Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : ωO hc * ωO hc ∈
        Ideal.span {(p : 𝓞 (QK k)), ωO hc} * Ideal.span {(p : 𝓞 (QK k)), ωO hc} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hcp : (c : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (p : 𝓞 (QK k)) := by
      have : c = p * p := by rw [hp2, sq]
      exact_mod_cast this
    convert Ideal.add_mem _ h2 h1 using 1
    linear_combination -ωO_sq hc + hcp

private lemma classGroup_mk0_span_eq_one {k : ℕ} [Fact (Irreducible (polyK k))]
    (x : 𝓞 (QK k)) (hx : x ≠ 0) :
    ClassGroup.mk0 ⟨Ideal.span {x}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hx)⟩ = 1 := by
  rw [ClassGroup.mk0_eq_one_iff]
  exact ⟨x, rfl⟩

private lemma classGroup_mk0_ne_one_of_norm {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (I : (Ideal (𝓞 (QK k)))⁰)
    (hno : ∀ a b : ℤ, (a ^ 2 + a * b + (c : ℤ) * b ^ 2).natAbs ≠ Ideal.absNorm (I : Ideal (𝓞 (QK k)))) :
    ClassGroup.mk0 I ≠ 1 := by
  intro h1
  rw [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨x, hx⟩ := h1
  obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
  have hx' : (I : Ideal (𝓞 (QK k))) = Ideal.span {(a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc} :=
    hx
  have hnorm : Ideal.absNorm (I : Ideal (𝓞 (QK k))) =
      (a ^ 2 + a * b + (c : ℤ) * b ^ 2).natAbs := by
    rw [hx', Ideal.absNorm_span_singleton, (trace_and_norm_elem hsq hc a b).2]
  exact hno a b hnorm.symm

end QuadField

-- Case k = 7 (c = 2): class number is 1
private lemma classNumber_7_eq_one :
    ∀ h : Irreducible (X ^ 2 + C ((7 : ℕ) : ℚ)),
      haveI := Fact.mk h
      NumberField.classNumber (AdjoinRoot (X ^ 2 + C ((7 : ℕ) : ℚ))) = 1 := by
  intro h
  have : Fact (Irreducible (polyK 7)) := ⟨h⟩
  change NumberField.classNumber (QK 7) = 1
  rw [NumberField.classNumber, Fintype.card_eq_one_iff]
  refine ⟨1, fun C => ?_⟩
  obtain ⟨I, rfl, hI⟩ := exists_ideal_norm_le (k := 7) (c := 2)
    (by norm_num : Nat.Prime 7).squarefree (by decide) 1 (by norm_num) C
  have h1 : ClassGroup.mk0 I ∈ (⊥ : Subgroup (ClassGroup (𝓞 (QK 7)))) := by
    refine classGroup_mem_of_prime_norm_le ⊥ 1 ?_ I hI
    intro P hP hPne hPle
    exfalso
    have hne1 : Ideal.absNorm P ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hpos : 0 < Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPne)
    omega
  exact (Subgroup.mem_bot.mp h1)

-- Case k = 15 (c = 4): class number ≤ 2
private lemma classNumber_15_le_two :
    ∀ h : Irreducible (X ^ 2 + C ((15 : ℕ) : ℚ)),
      haveI := Fact.mk h
      NumberField.classNumber (AdjoinRoot (X ^ 2 + C ((15 : ℕ) : ℚ))) ≤ 2 := by
  intro h
  have : Fact (Irreducible (polyK 15)) := ⟨h⟩
  change NumberField.classNumber (QK 15) ≤ 2
  have hsq : Squarefree 15 := by
    rw [show (15 : ℕ) = 3 * 5 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 5).squarefree⟩
  have hc : 15 + 1 = 4 * 4 := by decide
  let P2 : Ideal (𝓞 (QK 15)) := Ideal.span {(2 : 𝓞 (QK 15)), ωO hc}
  have hP2ne : P2 ≠ 0 := by
    intro h0
    have hm : (2 : 𝓞 (QK 15)) ∈ P2 := Ideal.subset_span (by simp)
    rw [h0] at hm
    have h2 : (2 : 𝓞 (QK 15)) = 0 := Ideal.mem_bot.mp hm
    have h2K : (2 : QK 15) = 0 := by
      simpa using congrArg (algebraMap (𝓞 (QK 15)) (QK 15)) h2
    exact two_ne_zero h2K
  let g : ClassGroup (𝓞 (QK 15)) := ClassGroup.mk0 ⟨P2, mem_nonZeroDivisors_of_ne_zero hP2ne⟩
  have hωne : ωO hc ≠ 0 := by
    intro h0
    have h2 := ωO_sq hc
    rw [h0] at h2
    have h4 : (4 : 𝓞 (QK 15)) = 0 := by linear_combination h2
    have h4K : (4 : QK 15) = 0 := by
      simpa using congrArg (algebraMap (𝓞 (QK 15)) (QK 15)) h4
    exact (by norm_num : (4 : QK 15) ≠ 0) h4K
  have hg2 : g ^ 2 = 1 := by
    have hsqP : (⟨P2, mem_nonZeroDivisors_of_ne_zero hP2ne⟩ : (Ideal (𝓞 (QK 15)))⁰) ^ 2 =
        ⟨Ideal.span {ωO hc}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hωne)⟩ := by
      apply Subtype.ext
      exact split_sq_eq_span_ω hc (by decide)
    rw [← map_pow, hsqP]
    exact classGroup_mk0_span_eq_one (ωO hc) hωne
  have hmem_all : ∀ C : ClassGroup (𝓞 (QK 15)), C ∈ Subgroup.zpowers g := by
    intro C
    obtain ⟨I, rfl, hI⟩ := exists_ideal_norm_le hsq hc 2 (by norm_num) C
    refine classGroup_mem_of_prime_norm_le (Subgroup.zpowers g) 2 ?_ I hI
    intro P hP hPne hPle
    obtain ⟨p, hp, hple, hpP⟩ := exists_prime_dvd_in_primeIdeal P hP hPne
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2
    rcases split_prime_cases hsq hc hp (by decide) P hP hpP with hEq | hEq
    · have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 15)))⁰) =
          ⟨P2, mem_nonZeroDivisors_of_ne_zero hP2ne⟩ := Subtype.ext hEq
      rw [hP0]
      exact Subgroup.mem_zpowers g
    · simp only [Nat.cast_ofNat] at hEq
      let P2' : Ideal (𝓞 (QK 15)) := Ideal.span {(2 : 𝓞 (QK 15)), ωO hc - 1}
      have hP2'ne : P2' ≠ 0 := by dsimp [P2']; rw [← hEq]; exact hPne
      have h2ne : (2 : 𝓞 (QK 15)) ≠ 0 := by
        intro h0
        have h2K : (2 : QK 15) = 0 := by
          simpa using congrArg (algebraMap (𝓞 (QK 15)) (QK 15)) h0
        exact two_ne_zero h2K
      have hmul : (⟨P2, mem_nonZeroDivisors_of_ne_zero hP2ne⟩ : (Ideal (𝓞 (QK 15)))⁰) *
          ⟨P2', mem_nonZeroDivisors_of_ne_zero hP2'ne⟩ =
          ⟨Ideal.span {(2 : 𝓞 (QK 15))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h2ne)⟩ := by
        apply Subtype.ext
        exact split_mul_conj hc (by decide)
      have hinv : g * ClassGroup.mk0 ⟨P2', mem_nonZeroDivisors_of_ne_zero hP2'ne⟩ = 1 := by
        rw [← map_mul, hmul]
        exact classGroup_mk0_span_eq_one 2 h2ne
      have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 15)))⁰) =
          ⟨P2', mem_nonZeroDivisors_of_ne_zero hP2'ne⟩ := Subtype.ext hEq
      rw [hP0]
      have hinv' : ClassGroup.mk0 ⟨P2', mem_nonZeroDivisors_of_ne_zero hP2'ne⟩ = g⁻¹ :=
        eq_inv_of_mul_eq_one_right hinv
      rw [hinv']
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers g)
  classical
  have hsub : (Finset.univ : Finset (ClassGroup (𝓞 (QK 15)))) ⊆ {1, g} := by
    intro C _
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem_all C)
    have hmod : n = 2 * (n / 2) + n % 2 := by omega
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rw [hmod, zpow_add, zpow_mul, show g ^ (2 : ℤ) = 1 by exact_mod_cast hg2, one_zpow, one_mul]
    rcases hm with h0 | h1
    · rw [h0, zpow_zero]; simp
    · rw [h1, zpow_one]; simp
  calc NumberField.classNumber (QK 15)
      = (Finset.univ : Finset (ClassGroup (𝓞 (QK 15)))).card := rfl
    _ ≤ ({1, g} : Finset (ClassGroup (𝓞 (QK 15)))).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

-- Case k = 35 (c = 9): class number = 2
private lemma hasClassNumber_35_2 : OeisA38552.HasClassNumber 35 2 := by
  have hirr : Irreducible (polyK 35) := polyK_irreducible 35 (by omega)
  refine ⟨hirr, ?_⟩
  have : Fact (Irreducible (polyK 35)) := ⟨hirr⟩
  change NumberField.classNumber (QK 35) = 2
  have hsq : Squarefree 35 := by
    rw [show (35 : ℕ) = 5 * 7 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 7).squarefree⟩
  have hc : 35 + 1 = 4 * 9 := by decide
  let P3 : Ideal (𝓞 (QK 35)) := Ideal.span {(3 : 𝓞 (QK 35)), ωO hc}
  have h3ne : (3 : 𝓞 (QK 35)) ≠ 0 := by
    intro h0
    have h3K : (3 : QK 35) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 35)) (QK 35)) h0
    exact (by norm_num : (3 : QK 35) ≠ 0) h3K
  have hP3ne : P3 ≠ 0 := by
    intro h0
    have hm : (3 : 𝓞 (QK 35)) ∈ P3 := Ideal.subset_span (by simp)
    rw [h0] at hm
    exact h3ne (Ideal.mem_bot.mp hm)
  let P3_0 : (Ideal (𝓞 (QK 35)))⁰ := ⟨P3, mem_nonZeroDivisors_of_ne_zero hP3ne⟩
  let g : ClassGroup (𝓞 (QK 35)) := ClassGroup.mk0 P3_0
  have hωne : ωO hc ≠ 0 := by
    intro h0
    have h2 := ωO_sq hc
    rw [h0] at h2
    have h9 : (9 : 𝓞 (QK 35)) = 0 := by linear_combination h2
    have h9K : (9 : QK 35) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 35)) (QK 35)) h9
    exact (by norm_num : (9 : QK 35) ≠ 0) h9K
  have hsqP : P3_0 ^ 2 =
      ⟨Ideal.span {ωO hc}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hωne)⟩ := by
    apply Subtype.ext
    exact split_sq_eq_span_ω hc (by decide)
  have hg2 : g ^ 2 = 1 := by
    rw [← map_pow, hsqP]
    exact classGroup_mk0_span_eq_one (ωO hc) hωne
  have hP3_norm : Ideal.absNorm P3 = 3 := by
    have hsq_norm : (Ideal.absNorm P3) ^ 2 = 9 := by
      have h1 : Ideal.absNorm (P3 ^ 2) = Ideal.absNorm (Ideal.span {ωO hc}) :=
        congrArg Ideal.absNorm (split_sq_eq_span_ω (p := 3) hc (by decide))
      rw [map_pow, Ideal.absNorm_span_singleton] at h1
      have h2 := (trace_and_norm_elem hsq hc 0 1).2
      simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul] at h2
      rw [h2] at h1
      simpa using h1
    nlinarith
  have hg_ne1 : g ≠ 1 := by
    apply classGroup_mk0_ne_one_of_norm hsq hc P3_0
    intro a b hab
    change (a ^ 2 + a * b + (9 : ℤ) * b ^ 2).natAbs = Ideal.absNorm P3 at hab
    rw [hP3_norm] at hab
    have hnn : 0 ≤ a ^ 2 + a * b + 9 * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have heq : a ^ 2 + a * b + 9 * b ^ 2 = 3 := by omega
    have hquad : (2 * a + b) ^ 2 + 35 * b ^ 2 = 12 := by linarith
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    rw [hb0] at hquad
    have ha1 : -2 ≤ a := by nlinarith
    have ha2 : a ≤ 2 := by nlinarith
    interval_cases a <;> omega
  have hmem_all : ∀ C : ClassGroup (𝓞 (QK 35)), C ∈ Subgroup.zpowers g := by
    intro C
    obtain ⟨I, rfl, hI⟩ := exists_ideal_norm_le hsq hc 3 (by norm_num) C
    refine classGroup_mem_of_prime_norm_le (Subgroup.zpowers g) 3 ?_ I hI
    intro P hP hPne hPle
    obtain ⟨p, hp, hple, hpP⟩ := exists_prime_dvd_in_primeIdeal P hP hPne
    have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    rcases hp23 with rfl | rfl
    · have hEq := inert_prime_eq_span hsq hc hp (by decide) P hP hpP
      have h2ne : (2 : 𝓞 (QK 35)) ≠ 0 := by
        intro h0
        have h2K : (2 : QK 35) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 35)) (QK 35)) h0
        exact two_ne_zero h2K
      have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 35)))⁰) =
          ⟨Ideal.span {(2 : 𝓞 (QK 35))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h2ne)⟩ :=
        Subtype.ext hEq
      rw [hP0, classGroup_mk0_span_eq_one 2 h2ne]
      exact (Subgroup.zpowers g).one_mem
    · rcases split_prime_cases hsq hc hp (by decide) P hP hpP with hEq | hEq
      · have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 35)))⁰) = P3_0 :=
          Subtype.ext hEq
        rw [hP0]
        exact Subgroup.mem_zpowers g
      · simp only [Nat.cast_ofNat] at hEq
        let P3' : Ideal (𝓞 (QK 35)) := Ideal.span {(3 : 𝓞 (QK 35)), ωO hc - 1}
        have hP3'ne : P3' ≠ 0 := by dsimp [P3']; rw [← hEq]; exact hPne
        have hmul : P3_0 * ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ =
            ⟨Ideal.span {(3 : 𝓞 (QK 35))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h3ne)⟩ := by
          apply Subtype.ext
          exact split_mul_conj hc (by decide)
        have hinv : g * ClassGroup.mk0 ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ = 1 := by
          rw [← map_mul, hmul]
          exact classGroup_mk0_span_eq_one 3 h3ne
        have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 35)))⁰) =
            ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ := Subtype.ext hEq
        rw [hP0, eq_inv_of_mul_eq_one_right hinv]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers g)
  classical
  have huniv : (Finset.univ : Finset (ClassGroup (𝓞 (QK 35)))) = {1, g} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem_all C)
    have hmod : n = 2 * (n / 2) + n % 2 := by omega
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rw [hmod, zpow_add, zpow_mul, show g ^ (2 : ℤ) = 1 by exact_mod_cast hg2, one_zpow, one_mul]
    rcases hm with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  change Fintype.card (ClassGroup (𝓞 (QK 35))) = 2
  rw [Fintype.card, huniv, Finset.card_pair hg_ne1.symm]

-- Case k = 155 (c = 39): class number = 4
private lemma hasClassNumber_155_4 : OeisA38552.HasClassNumber 155 4 := by
  have hirr : Irreducible (polyK 155) := polyK_irreducible 155 (by omega)
  refine ⟨hirr, ?_⟩
  have : Fact (Irreducible (polyK 155)) := ⟨hirr⟩
  change NumberField.classNumber (QK 155) = 4
  have hsq : Squarefree 155 := by
    rw [show (155 : ℕ) = 5 * 31 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 31).squarefree⟩
  have hc : 155 + 1 = 4 * 39 := by decide
  have h3ne : (3 : 𝓞 (QK 155)) ≠ 0 := by
    intro h0
    have hK : (3 : QK 155) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 155)) (QK 155)) h0
    exact (by norm_num : (3 : QK 155) ≠ 0) hK
  have h5ne : (5 : 𝓞 (QK 155)) ≠ 0 := by
    intro h0
    have hK : (5 : QK 155) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 155)) (QK 155)) h0
    exact (by norm_num : (5 : QK 155) ≠ 0) hK
  let P3 : Ideal (𝓞 (QK 155)) := Ideal.span {(3 : 𝓞 (QK 155)), ωO hc}
  let P5 : Ideal (𝓞 (QK 155)) := Ideal.span {(5 : 𝓞 (QK 155)), ωO hc - 3}
  have hP3ne : P3 ≠ 0 := by
    intro h0
    have hm : (3 : 𝓞 (QK 155)) ∈ P3 := Ideal.subset_span (by simp)
    rw [h0] at hm
    exact h3ne (Ideal.mem_bot.mp hm)
  have hP5ne : P5 ≠ 0 := by
    intro h0
    have hm : (5 : 𝓞 (QK 155)) ∈ P5 := Ideal.subset_span (by simp)
    rw [h0] at hm
    exact h5ne (Ideal.mem_bot.mp hm)
  let P3_0 : (Ideal (𝓞 (QK 155)))⁰ := ⟨P3, mem_nonZeroDivisors_of_ne_zero hP3ne⟩
  let P5_0 : (Ideal (𝓞 (QK 155)))⁰ := ⟨P5, mem_nonZeroDivisors_of_ne_zero hP5ne⟩
  let g3 : ClassGroup (𝓞 (QK 155)) := ClassGroup.mk0 P3_0
  let g5 : ClassGroup (𝓞 (QK 155)) := ClassGroup.mk0 P5_0
  -- P5^2 = (5)
  have hP5_sq : P5 ^ 2 = Ideal.span {(5 : 𝓞 (QK 155))} := by
    rw [sq]
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨u, hu, v, hv, rfl⟩
      change u * v ∈ Ideal.span {(5 : 𝓞 (QK 155))}
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rw [Ideal.mem_span_singleton]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨5, rfl⟩
      · exact ⟨ωO hc - 3, rfl⟩
      · exact ⟨ωO hc - 3, by ring⟩
      · refine ⟨-(ωO hc) - 6, ?_⟩
        linear_combination ωO_sq hc
    · rw [Ideal.span_singleton_le_iff_mem]
      have h25 : (5 : 𝓞 (QK 155)) * (5 : 𝓞 (QK 155)) ∈ P5 * P5 :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h5w : (5 : 𝓞 (QK 155)) * (ωO hc - 3) ∈ P5 * P5 :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hww : (ωO hc - 3) * (ωO hc - 3) ∈ P5 * P5 :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hlin : (5 : 𝓞 (QK 155)) =
          2 * ((5 : 𝓞 (QK 155)) * (5 : 𝓞 (QK 155))) +
          ((5 : 𝓞 (QK 155)) * (ωO hc - 3) + (ωO hc - 3) * (ωO hc - 3)) := by
        linear_combination -ωO_sq hc
      rw [hlin]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ 2 h25) (Ideal.add_mem _ h5w hww)
  have hg5_sq : g5 ^ 2 = 1 := by
    have hpow : P5_0 ^ 2 =
        ⟨Ideal.span {(5 : 𝓞 (QK 155))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h5ne)⟩ :=
      Subtype.ext hP5_sq
    rw [← map_pow, hpow]
    exact classGroup_mk0_span_eq_one 5 h5ne
  -- P3^2 * P5 = (ω - 3)
  have hω3ne : ωO hc - 3 ≠ 0 := by
    intro h0
    have h45 : (45 : 𝓞 (QK 155)) = 0 := by
      have : (ωO hc - 3) * (-(ωO hc) - 2) = (45 : 𝓞 (QK 155)) := by linear_combination -ωO_sq hc
      rw [h0, zero_mul] at this
      exact this.symm
    have h45K : (45 : QK 155) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 155)) (QK 155)) h45
    exact (by norm_num : (45 : QK 155) ≠ 0) h45K
  have hP3_sq : P3 ^ 2 = Ideal.span {(9 : 𝓞 (QK 155)), ωO hc - 3} := by
    rw [sq]
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨u, hu, v, hv, rfl⟩
      change u * v ∈ Ideal.span {(9 : 𝓞 (QK 155)), ωO hc - 3}
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · have : (3 : 𝓞 (QK 155)) * 3 = 9 := by norm_num
        rw [this]; exact Ideal.subset_span (by simp)
      · have hlin : (3 : 𝓞 (QK 155)) * ωO hc = (9 : 𝓞 (QK 155)) + 3 * (ωO hc - 3) := by ring
        rw [hlin]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ 3 (Ideal.subset_span (by simp)))
      · have hlin : ωO hc * (3 : 𝓞 (QK 155)) = (9 : 𝓞 (QK 155)) + 3 * (ωO hc - 3) := by ring
        rw [hlin]
        exact Ideal.add_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ 3 (Ideal.subset_span (by simp)))
      · have hlin : ωO hc * ωO hc = (ωO hc - 3) - 4 * (9 : 𝓞 (QK 155)) := by
          linear_combination ωO_sq hc
        rw [hlin]
        exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ 4 (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · have : (9 : 𝓞 (QK 155)) = 3 * 3 := by norm_num
        rw [this]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      · have h9 : (3 : 𝓞 (QK 155)) * 3 ∈ P3 * P3 :=
          Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
        have hww : ωO hc * ωO hc ∈ P3 * P3 :=
          Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
        have hlin : ωO hc - 3 = ωO hc * ωO hc + 4 * ((3 : 𝓞 (QK 155)) * 3) := by
          linear_combination -ωO_sq hc
        rw [hlin]
        exact Ideal.add_mem _ hww (Ideal.mul_mem_left _ 4 h9)
  have hrel : P3 ^ 2 * P5 = Ideal.span {ωO hc - 3} := by
    rw [hP3_sq]
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro x ⟨u, hu, v, hv, rfl⟩
      change u * v ∈ Ideal.span {ωO hc - 3}
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rw [Ideal.mem_span_singleton]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · refine ⟨-(ωO hc) - 2, ?_⟩
        linear_combination ωO_sq hc
      · exact ⟨9, by ring⟩
      · exact ⟨5, by ring⟩
      · exact ⟨ωO hc - 3, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h9w : (9 : 𝓞 (QK 155)) * (ωO hc - 3) ∈
          Ideal.span {(9 : 𝓞 (QK 155)), ωO hc - 3} * P5 :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hw5 : (ωO hc - 3) * (5 : 𝓞 (QK 155)) ∈
          Ideal.span {(9 : 𝓞 (QK 155)), ωO hc - 3} * P5 :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      convert Ideal.sub_mem _ (Ideal.mul_mem_left _ 2 hw5) h9w using 1
      ring
  have hg3_sq_eq_g5 : g3 ^ 2 = g5 := by
    have hmul : P3_0 ^ 2 * P5_0 =
        ⟨Ideal.span {ωO hc - 3}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp hω3ne)⟩ :=
      Subtype.ext hrel
    have h1 : g3 ^ 2 * g5 = 1 := by
      rw [← map_pow, ← map_mul, hmul]
      exact classGroup_mk0_span_eq_one (ωO hc - 3) hω3ne
    calc g3 ^ 2 = g3 ^ 2 * (g5 * g5) := by rw [← sq, hg5_sq, mul_one]
      _ = (g3 ^ 2 * g5) * g5 := by rw [mul_assoc]
      _ = g5 := by rw [h1, one_mul]
  have hg3_pow4 : g3 ^ 4 = 1 := by
    calc g3 ^ 4 = (g3 ^ 2) ^ 2 := by group
      _ = g5 ^ 2 := by rw [hg3_sq_eq_g5]
      _ = 1 := hg5_sq
  have hP5_norm : Ideal.absNorm P5 = 5 := by
    have hsq_norm : (Ideal.absNorm P5) ^ 2 = 25 := by
      have h1 : Ideal.absNorm (P5 ^ 2) = Ideal.absNorm (Ideal.span {(5 : 𝓞 (QK 155))}) := by
        rw [hP5_sq]
      rw [map_pow, Ideal.absNorm_span_singleton] at h1
      have h2 := (trace_and_norm_elem hsq hc 5 0).2
      simp only [Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at h2
      rw [h2] at h1
      simpa using h1
    nlinarith
  have hg5_ne1 : g5 ≠ 1 := by
    apply classGroup_mk0_ne_one_of_norm hsq hc P5_0
    intro a b hab
    change (a ^ 2 + a * b + (39 : ℤ) * b ^ 2).natAbs = Ideal.absNorm P5 at hab
    rw [hP5_norm] at hab
    have hnn : 0 ≤ a ^ 2 + a * b + 39 * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have heq : a ^ 2 + a * b + 39 * b ^ 2 = 5 := by omega
    have hquad : (2 * a + b) ^ 2 + 155 * b ^ 2 = 20 := by linarith
    have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    rw [hb0] at hquad
    have ha1 : -3 ≤ a := by nlinarith
    have ha2 : a ≤ 3 := by nlinarith
    interval_cases a <;> omega
  -- Every prime ideal of norm ≤ 7 belongs to zpowers g3
  have hmem_all : ∀ C : ClassGroup (𝓞 (QK 155)), C ∈ Subgroup.zpowers g3 := by
    intro C
    obtain ⟨I, rfl, hI⟩ := exists_ideal_norm_le hsq hc 7 (by norm_num) C
    refine classGroup_mem_of_prime_norm_le (Subgroup.zpowers g3) 7 ?_ I hI
    intro P hP hPne hPle
    obtain ⟨p, hp, hple, hpP⟩ := exists_prime_dvd_in_primeIdeal P hP hPne
    have hpcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp2 := hp.two_le
      have hp7 : p ≤ 7 := hple.trans hPle
      interval_cases p
      · left; rfl
      · right; left; rfl
      · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
      · right; right; left; rfl
      · exfalso; exact (by decide : ¬ Nat.Prime 6) hp
      · right; right; right; rfl
    rcases hpcases with rfl | rfl | rfl | rfl
    · have hEq := inert_prime_eq_span hsq hc hp (by decide) P hP hpP
      have h2ne : (2 : 𝓞 (QK 155)) ≠ 0 := by
        intro h0
        have hK : (2 : QK 155) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 155)) (QK 155)) h0
        exact two_ne_zero hK
      have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 155)))⁰) =
          ⟨Ideal.span {(2 : 𝓞 (QK 155))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h2ne)⟩ :=
        Subtype.ext hEq
      rw [hP0, classGroup_mk0_span_eq_one 2 h2ne]
      exact (Subgroup.zpowers g3).one_mem
    · rcases split_prime_cases hsq hc hp (by decide) P hP hpP with hEq | hEq
      · have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 155)))⁰) = P3_0 :=
          Subtype.ext hEq
        rw [hP0]
        exact Subgroup.mem_zpowers g3
      · simp only [Nat.cast_ofNat] at hEq
        let P3' : Ideal (𝓞 (QK 155)) := Ideal.span {(3 : 𝓞 (QK 155)), ωO hc - 1}
        have hP3'ne : P3' ≠ 0 := by dsimp [P3']; rw [← hEq]; exact hPne
        have hmul : P3_0 * ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ =
            ⟨Ideal.span {(3 : 𝓞 (QK 155))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h3ne)⟩ := by
          apply Subtype.ext
          exact split_mul_conj hc (by decide)
        have hinv : g3 * ClassGroup.mk0 ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ = 1 := by
          rw [← map_mul, hmul]
          exact classGroup_mk0_span_eq_one 3 h3ne
        have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 155)))⁰) =
            ⟨P3', mem_nonZeroDivisors_of_ne_zero hP3'ne⟩ := Subtype.ext hEq
        rw [hP0, eq_inv_of_mul_eq_one_right hinv]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers g3)
    · -- p = 5 ramifies: P = P5
      have hsq5 : (ωO hc - 3) * (ωO hc - 3) = (5 : 𝓞 (QK 155)) * (-(ωO hc) - 6) := by
        linear_combination ωO_sq hc
      have hω3P : ωO hc - 3 ∈ P := by
        have hmem : (ωO hc - 3) * (ωO hc - 3) ∈ P := by
          rw [hsq5]; exact P.mul_mem_right _ hpP
        rcases hP.mem_or_mem hmem with h | h <;> exact h
      have hEq : P = P5 := by
        apply le_antisymm
        · intro x hxP
          obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
          have habP : ((a + 3 * b : ℤ) : 𝓞 (QK 155)) ∈ P := by
            have : ((a + 3 * b : ℤ) : 𝓞 (QK 155)) =
                ((a : 𝓞 (QK 155)) + (b : 𝓞 (QK 155)) * ωO hc) - (b : 𝓞 (QK 155)) * (ωO hc - 3) := by
              push_cast; ring
            rw [this]
            exact P.sub_mem hxP (P.mul_mem_left _ hω3P)
          obtain ⟨m, hm⟩ := int_dvd_of_mem_prime P hP hp hpP habP
          have hrep : (a : 𝓞 (QK 155)) + (b : 𝓞 (QK 155)) * ωO hc =
              (5 : 𝓞 (QK 155)) * (m : 𝓞 (QK 155)) + (b : 𝓞 (QK 155)) * (ωO hc - 3) := by
            have hm' : (a : 𝓞 (QK 155)) + 3 * (b : 𝓞 (QK 155)) = (5 : 𝓞 (QK 155)) * (m : 𝓞 (QK 155)) := by
              exact_mod_cast hm
            linear_combination hm'
          rw [hrep]
          exact Ideal.add_mem _
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        · rw [Ideal.span_le]
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact hpP
          · exact hω3P
      have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 155)))⁰) = P5_0 :=
        Subtype.ext hEq
      rw [hP0]
      change g5 ∈ Subgroup.zpowers g3
      rw [← hg3_sq_eq_g5]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g3) 2
    · have hEq := inert_prime_eq_span hsq hc hp (by decide) P hP hpP
      have h7ne : (7 : 𝓞 (QK 155)) ≠ 0 := by
        intro h0
        have hK : (7 : QK 155) = 0 := by simpa using congrArg (algebraMap (𝓞 (QK 155)) (QK 155)) h0
        exact (by norm_num : (7 : QK 155) ≠ 0) hK
      have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK 155)))⁰) =
          ⟨Ideal.span {(7 : 𝓞 (QK 155))}, mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mp h7ne)⟩ :=
        Subtype.ext hEq
      rw [hP0, classGroup_mk0_span_eq_one 7 h7ne]
      exact (Subgroup.zpowers g3).one_mem
  have hg3_sq_ne1 : g3 ^ 2 ≠ 1 := by rw [hg3_sq_eq_g5]; exact hg5_ne1
  have hg3_ne1 : g3 ≠ 1 := fun h => hg3_sq_ne1 (by rw [h, one_pow])
  have hg3_cube_ne1 : g3 ^ 3 ≠ 1 := fun h => by
    have : g3 = 1 := by
      calc g3 = g3 ^ 4 * (g3 ^ 3)⁻¹ := by group
        _ = 1 * 1⁻¹ := by rw [hg3_pow4, h]
        _ = 1 := by simp
    exact hg3_ne1 this
  have h1_ne_g : (1 : ClassGroup (𝓞 (QK 155))) ≠ g3 := hg3_ne1.symm
  have h1_ne_g2 : (1 : ClassGroup (𝓞 (QK 155))) ≠ g3 ^ 2 := hg3_sq_ne1.symm
  have h1_ne_g3 : (1 : ClassGroup (𝓞 (QK 155))) ≠ g3 ^ 3 := hg3_cube_ne1.symm
  have hg_ne_g2 : g3 ≠ g3 ^ 2 := fun h => hg3_ne1 (mul_left_cancel (a := g3) (by simpa [sq] using h.symm))
  have hg_ne_g3 : g3 ≠ g3 ^ 3 := fun h => hg3_sq_ne1 (mul_left_cancel (a := g3) (by
    calc g3 * g3 ^ 2 = g3 ^ 3 := by group
      _ = g3 := h.symm
      _ = g3 * 1 := (mul_one g3).symm))
  have hg2_ne_g3 : g3 ^ 2 ≠ g3 ^ 3 := fun h => hg3_ne1 (mul_left_cancel (a := g3 ^ 2) (by
    calc g3 ^ 2 * g3 = g3 ^ 3 := by group
      _ = g3 ^ 2 := h.symm
      _ = g3 ^ 2 * 1 := (mul_one _).symm))
  classical
  have huniv : (Finset.univ : Finset (ClassGroup (𝓞 (QK 155)))) = {1, g3, g3 ^ 2, g3 ^ 3} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem_all C)
    have hmod : n = 4 * (n / 4) + n % 4 := by omega
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [hmod, zpow_add, zpow_mul, show g3 ^ (4 : ℤ) = 1 by exact_mod_cast hg3_pow4, one_zpow, one_mul]
    rcases hm with h0 | h1 | h2 | h3
    · left; rw [h0, zpow_zero]
    · right; left; rw [h1, zpow_one]
    · right; right; left; rw [h2]; rfl
    · right; right; right; rw [h3]; rfl
  change Fintype.card (ClassGroup (𝓞 (QK 155))) = 4
  rw [Fintype.card, huniv]
  rw [Finset.card_insert_of_notMem (by simp [h1_ne_g, h1_ne_g2, h1_ne_g3]),
      Finset.card_insert_of_notMem (by simp [hg_ne_g2, hg_ne_g3]),
      Finset.card_pair hg2_ne_g3]

private lemma squarefree_35 : Squarefree 35 := by
  rw [show (35 : ℕ) = 5 * 7 by decide]
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
    (by norm_num : Nat.Prime 7).squarefree⟩

private lemma squarefree_155 : Squarefree 155 := by
  rw [show (155 : ℕ) = 5 * 31 by decide]
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
    (by norm_num : Nat.Prime 31).squarefree⟩

end OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, hcard⟩
    have h1 := OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.classNumber_7_eq_one h
    omega
  · intro _
    exact ⟨35, by omega, OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.squarefree_35,
      OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.hasClassNumber_35_2⟩
  · rintro ⟨h, hcard⟩
    have h1 := OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.classNumber_7_eq_one h
    omega
  · rintro ⟨h, hcard⟩
    have h2 := OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.classNumber_15_le_two h
    omega
  · intro _
    exact ⟨155, by omega, OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.squarefree_155,
      OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.hasClassNumber_155_4⟩
  · intro _
    exact ⟨155, by omega, OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.squarefree_155,
      OMA.P_OeisA38552_mod_24_of_isA038552_R1_H3_R1_H1_R1_H1.hasClassNumber_155_4⟩
