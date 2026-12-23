import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Gauss's theorem for imaginary quadratic fields of discriminant `-D` (`D ≡ 3 mod 4`)

Proves `PartitionParity.bellaiche_green_soundararajan.odd.R1.H1.R1.H2`:
for squarefree `D ≡ 3 (mod 4)`, the class number of `ℚ(√-D)` equals the number of
reduced primitive positive-definite binary quadratic forms of discriminant `-D`.
-/

-- Step PartitionParity.bellaiche_green_soundararajan.odd.R1.H1.R1.H2
-- Credit: @pankajarm

namespace GaussClassNumber

open Polynomial NumberField
open scoped Classical

section FieldAndRingOfIntegers

variable (D : ℕ)

private noncomputable abbrev minPolyD : ℚ[X] :=
  (X : ℚ[X]) ^ 2 + C (D : ℚ)

private abbrev KD : Type := AdjoinRoot (minPolyD D)

private def kD : ℤ := ((D + 1) / 4 : ℕ)

private lemma four_mul_kD (h3 : D % 4 = 3) : 4 * kD D = (D : ℤ) + 1 := by
  unfold kD
  have : 4 * ((D + 1) / 4) = D + 1 := by omega
  exact_mod_cast this

private lemma minPolyD_monic : (minPolyD D).Monic :=
  Polynomial.monic_X_pow_add_C (D : ℚ) (by decide)

private lemma minPolyD_natDegree : (minPolyD D).natDegree = 2 :=
  Polynomial.natDegree_X_pow_add_C (n := 2) (r := (D : ℚ))

private lemma minPolyD_ne_zero : minPolyD D ≠ 0 :=
  (minPolyD_monic D).ne_zero

private noncomputable def alphaD : KD D :=
  AdjoinRoot.root (minPolyD D)

private lemma alphaD_sq : (alphaD D) ^ 2 = -(algebraMap ℚ (KD D) (D : ℚ)) := by
  have h0 : aeval (alphaD D) (minPolyD D) = 0 := by
    rw [alphaD, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [minPolyD, map_add, map_pow, aeval_X, aeval_C] at h0
  linear_combination h0

private lemma exists_coordD (z : KD D) :
    ∃ u v : ℚ, z = algebraMap ℚ (KD D) u + algebraMap ℚ (KD D) v * alphaD D := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    let r : ℚ[X] := P %ₘ minPolyD D
    have hdiv : P = r + minPolyD D * (P /ₘ minPolyD D) :=
      (Polynomial.modByMonic_add_div P (minPolyD D)).symm
    have hdeg : r.degree < (minPolyD D).degree :=
      Polynomial.degree_modByMonic_lt P (minPolyD_monic D)
    have hmk : AdjoinRoot.mk (minPolyD D) P = AdjoinRoot.mk (minPolyD D) r := by
      rw [hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    have hnatdeg : r.natDegree ≤ 1 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt : r.natDegree < (minPolyD D).natDegree :=
          Polynomial.natDegree_lt_natDegree hr0 hdeg
        rw [minPolyD_natDegree] at hlt
        omega
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp only [coeff_add, coeff_C_succ, coeff_mul_X, zero_add]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    rw [hmk]
    conv_lhs => rw [hr_eq]
    rw [map_add, map_mul, alphaD, AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, AdjoinRoot.mk_C]

private lemma coordD_eq_iff (u v u' v' : ℚ) :
    algebraMap ℚ (KD D) u + algebraMap ℚ (KD D) v * alphaD D =
      algebraMap ℚ (KD D) u' + algebraMap ℚ (KD D) v' * alphaD D ↔
    u = u' ∧ v = v' := by
  constructor
  · intro h
    have hdiff : algebraMap ℚ (KD D) (u - u') + algebraMap ℚ (KD D) (v - v') * alphaD D = 0 := by
      simp only [map_sub]
      linear_combination h
    let L : ℚ[X] := C (u - u') + C (v - v') * X
    have hmk0 : AdjoinRoot.mk (minPolyD D) L = 0 := by
      dsimp [L]
      rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      simpa [alphaD, AdjoinRoot.algebraMap_eq] using hdiff
    have hdvd : minPolyD D ∣ L := AdjoinRoot.mk_eq_zero.mp hmk0
    have hL0 : L = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [minPolyD_natDegree] at hle
      have hLdeg : L.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · refine le_trans Polynomial.natDegree_mul_le ?_
          simp
      omega
    have hu : u - u' = 0 := by
      have := congrArg (fun p : ℚ[X] => p.coeff 0) hL0
      simpa [L] using this
    have hv : v - v' = 0 := by
      have := congrArg (fun p : ℚ[X] => p.coeff 1) hL0
      simpa [L] using this
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  · rintro ⟨rfl, rfl⟩; rfl

private noncomputable def omegaKD [Fact (Irreducible (minPolyD D))] : KD D :=
  (1 + alphaD D) / 2

private lemma omegaKD_sq [Fact (Irreducible (minPolyD D))] (h3 : D % 4 = 3) :
    (omegaKD D) ^ 2 = omegaKD D - algebraMap ℤ (KD D) (kD D) := by
  unfold omegaKD
  have hD : (4 : ℚ) * (kD D : ℚ) = (D : ℚ) + 1 := by
    exact_mod_cast four_mul_kD D h3
  have hDK : (4 : KD D) * algebraMap ℤ (KD D) (kD D) =
      algebraMap ℚ (KD D) (D : ℚ) + 1 := by
    have h1 := congrArg (algebraMap ℚ (KD D)) hD
    simp only [map_mul, map_add, map_ofNat, map_one, map_intCast] at h1
    simpa [eq_intCast] using h1
  have hsq := alphaD_sq D
  have h2 : (2 : KD D) ≠ 0 := by norm_num
  field_simp [h2]
  simp only [map_natCast] at hsq hDK
  linear_combination hsq + hDK

private lemma isIntegral_omegaKD [Fact (Irreducible (minPolyD D))] (h3 : D % 4 = 3) :
    IsIntegral ℤ (omegaKD D) := by
  refine ⟨X ^ 2 - X + C (kD D), ?_, ?_⟩
  · have h1 : (X ^ 2 : ℤ[X]).Monic := Polynomial.monic_X_pow 2
    have hdeg : (-X + C (kD D) : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      simp
    rw [show (X ^ 2 - X + C (kD D) : ℤ[X]) = X ^ 2 + (-X + C (kD D)) by ring]
    exact h1.add_of_left (Polynomial.degree_lt_degree hdeg)
  · simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [omegaKD_sq D h3]
    ring

private lemma quad_poly_monic_deg (a b : ℚ) :
    (X ^ 2 - C a * X + C b : ℚ[X]).Monic ∧ (X ^ 2 - C a * X + C b : ℚ[X]).natDegree = 2 := by
  have heq : (X ^ 2 - C a * X + C b : ℚ[X]) = X ^ 2 + (-(C a * X) + C b) := by ring
  have hdeg : (-(C a * X) + C b : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      simp
    · simp
  rw [heq]
  exact ⟨(Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hdeg),
    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]⟩

private lemma isIntegral_coord_iff [Fact (Irreducible (minPolyD D))]
    (hsq : Squarefree D) (h3 : D % 4 = 3) (u v : ℚ) :
    IsIntegral ℤ (algebraMap ℚ (KD D) u + algebraMap ℚ (KD D) v * alphaD D) ↔
      ∃ p q : ℤ, u = (p : ℚ) + (q : ℚ) / 2 ∧ v = (q : ℚ) / 2 := by
  constructor
  · intro hint
    by_cases hv : v = 0
    · subst hv
      simp only [map_zero, zero_mul, add_zero] at hint
      have hintQ : IsIntegral ℤ u := by
        rcases hint with ⟨P, hPmon, hPeval⟩
        refine ⟨P, hPmon, ?_⟩
        apply (algebraMap ℚ (KD D)).injective
        rw [map_zero, ← hPeval]
        change (algebraMap ℚ (KD D)) (eval₂ (algebraMap ℤ ℚ) u P) =
          eval₂ (algebraMap ℤ (KD D)) ((algebraMap ℚ (KD D)) u) P
        have hcomp : (algebraMap ℚ (KD D)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (KD D) :=
          RingHom.ext_int _ _
        rw [← hcomp, ← Polynomial.hom_eval₂]
      obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
      exact ⟨p, 0, by simpa using hp.symm, by simp⟩
    · set z : KD D := algebraMap ℚ (KD D) u + algebraMap ℚ (KD D) v * alphaD D
      let g : ℚ[X] := X ^ 2 - C (2 * u) * X + C (u ^ 2 + (D : ℚ) * v ^ 2)
      have ⟨hg_monic, hg_deg⟩ := quad_poly_monic_deg (2 * u) (u ^ 2 + (D : ℚ) * v ^ 2)
      change g.Monic at hg_monic
      change g.natDegree = 2 at hg_deg
      have hg_root : aeval z g = 0 := by
        dsimp [g, z]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, aeval_X, aeval_C]
        have hsqa := alphaD_sq D
        simp only [map_natCast] at hsqa
        linear_combination (algebraMap ℚ (KD D) v) ^ 2 * hsqa
      have hintQ : IsIntegral ℚ z := ⟨g, hg_monic, by simpa [Polynomial.aeval_def] using hg_root⟩
      have hdvd : minpoly ℚ z ∣ g := minpoly.dvd ℚ z hg_root
      have hmp_deg_ge : 2 ≤ (minpoly ℚ z).natDegree := by
        have hpos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hintQ
        by_contra hlt
        have h1 : (minpoly ℚ z).natDegree = 1 := by omega
        have hmon : (minpoly ℚ z).Monic := minpoly.monic hintQ
        have hlin : minpoly ℚ z = X + C ((minpoly ℚ z).coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · change (minpoly ℚ z).coeff 1 = (X + C ((minpoly ℚ z).coeff 0)).coeff 1
            have hlc : (minpoly ℚ z).coeff 1 = 1 := by
              rw [← h1]; exact hmon.coeff_natDegree
            rw [hlc, coeff_add, coeff_X_one, coeff_C_succ, add_zero]
          · simp only [coeff_add, coeff_C_succ, add_zero]
            rw [Polynomial.coeff_X_of_ne_one (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        have hroot := minpoly.aeval ℚ z
        rw [hlin, map_add, aeval_X, aeval_C] at hroot
        have hz_eq : z = algebraMap ℚ (KD D) (-((minpoly ℚ z).coeff 0)) +
            algebraMap ℚ (KD D) 0 * alphaD D := by
          simp only [map_neg, map_zero, zero_mul, add_zero]
          linear_combination hroot
        exact hv ((coordD_eq_iff D u v (-((minpoly ℚ z).coeff 0)) 0).mp hz_eq).2
      have hmp_eq : minpoly ℚ z = g := by
        rcases hdvd with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; exact hg_monic.ne_zero hq
        have hmp_ne : minpoly ℚ z ≠ 0 := (minpoly.monic hintQ).ne_zero
        have hdeg_add : g.natDegree = (minpoly ℚ z).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hmp_ne hq_ne]
        have hq_deg0 : q.natDegree = 0 := by omega
        have hq_lc : q.leadingCoeff = 1 := by
          have h1 := hg_monic.leadingCoeff
          rw [hq, Polynomial.leadingCoeff_mul, (minpoly.monic hintQ).leadingCoeff, one_mul] at h1
          exact h1
        have hq_one : q = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
          have : q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hq_deg0] using hq_lc
          rw [this, map_one]
        rw [hq_one, mul_one] at hq
        exact hq.symm
      have hgauss := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hint
      rw [hmp_eq] at hgauss
      have ht_ex : ∃ t : ℤ, (t : ℚ) = 2 * u := by
        have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hgauss
        simp only [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one, mul_one,
          coeff_C_succ, add_zero, Polynomial.coeff_map, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          zero_sub] at h1
        refine ⟨-((minpoly ℤ z).coeff 1), ?_⟩
        push_cast
        have h1' : -(2 * u) = ((minpoly ℤ z).coeff 1 : ℚ) := by simpa using h1
        linarith
      have hn_ex : ∃ n : ℤ, (n : ℚ) = u ^ 2 + (D : ℚ) * v ^ 2 := by
        have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hgauss
        simp only [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_zero, mul_zero,
          sub_zero, coeff_C_zero, Polynomial.coeff_map, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
          zero_add] at h0
        exact ⟨(minpoly ℤ z).coeff 0, by simpa using h0.symm⟩
      obtain ⟨t, ht⟩ := ht_ex
      obtain ⟨n, hn⟩ := hn_ex
      let w : ℚ := 2 * v
      have hw_sq : w ^ 2 * (D : ℚ) = ((4 * n - t ^ 2 : ℤ) : ℚ) := by
        dsimp [w]; push_cast
        linear_combination -4 * hn + (t + 2 * u) * ht
      have hw_den1 : w.den = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hnum_eq : (w.num : ℚ) ^ 2 * (D : ℚ) = ((w.den : ℚ) ^ 2) * ((4 * n - t ^ 2 : ℤ) : ℚ) := by
          have hw_eq : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
          have hden_ne : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
          rw [hw_eq] at hw_sq
          field_simp [hden_ne] at hw_sq
          linarith
        have hnum_Z : w.num ^ 2 * (D : ℤ) = (w.den : ℤ) ^ 2 * (4 * n - t ^ 2) := by
          exact_mod_cast hnum_eq
        have hp2_dvd : (p : ℤ) ^ 2 ∣ w.num ^ 2 * (D : ℤ) := by
          rw [hnum_Z]
          exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpd) 2) _
        have hp2_nat : p ^ 2 ∣ w.num.natAbs ^ 2 * D := by
          have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((w.num.natAbs ^ 2 * D : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs]
            exact hp2_dvd
          exact Int.natCast_dvd_natCast.mp h1
        have hcop : Nat.Coprime (p ^ 2) (w.num.natAbs ^ 2) := by
          have hcp : p.Coprime w.num.natAbs := (w.reduced.coprime_dvd_right hpd).symm
          exact (hcp.pow_left 2).pow_right 2
        have hp2D : p * p ∣ D := by
          simpa [sq] using hcop.dvd_of_dvd_mul_left hp2_nat
        exact hp.not_isUnit (hsq p hp2D)
      let q : ℤ := w.num
      have hq_eq : (q : ℚ) = 2 * v := by
        dsimp [q, w]
        have := Rat.num_div_den (2 * v)
        rw [hw_den1] at this
        simpa using this
      have h4n : t ^ 2 + (D : ℤ) * q ^ 2 = 4 * n := by
        have : ((t ^ 2 + (D : ℤ) * q ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
          push_cast
          linear_combination (t + 2 * u) * ht + (D : ℚ) * (q + 2 * v) * hq_eq - 4 * hn
        exact_mod_cast this
      have hpar : t % 2 = q % 2 := by
        have hD4 : (D : ℤ) % 4 = 3 := by exact_mod_cast h3
        have ht2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases ht2 with ht0 | ht1 <;> rcases hq2 with hq0 | hq1
        · omega
        · have : (t ^ 2 + (D : ℤ) * q ^ 2) % 4 = 3 := by
            obtain ⟨a, ha⟩ : ∃ a, t = 2 * a := ⟨t / 2, by omega⟩
            obtain ⟨b, hb⟩ : ∃ b, q = 2 * b + 1 := ⟨q / 2, by omega⟩
            rw [ha, hb]
            have : (2 * a) ^ 2 + (D : ℤ) * (2 * b + 1) ^ 2 =
                4 * (a ^ 2 + (D : ℤ) * (b ^ 2 + b)) + (D : ℤ) := by ring
            rw [this]; omega
          omega
        · have : (t ^ 2 + (D : ℤ) * q ^ 2) % 4 = 1 := by
            obtain ⟨a, ha⟩ : ∃ a, t = 2 * a + 1 := ⟨t / 2, by omega⟩
            obtain ⟨b, hb⟩ : ∃ b, q = 2 * b := ⟨q / 2, by omega⟩
            rw [ha, hb]
            have : (2 * a + 1) ^ 2 + (D : ℤ) * (2 * b) ^ 2 =
                4 * (a ^ 2 + a + (D : ℤ) * b ^ 2) + 1 := by ring
            rw [this]; omega
          omega
        · omega
      let p : ℤ := (t - q) / 2
      have htp : t = 2 * p + q := by dsimp [p]; omega
      refine ⟨p, q, ?_, ?_⟩
      · have : (t : ℚ) = 2 * (p : ℚ) + (q : ℚ) := by exact_mod_cast htp
        linarith
      · linarith
  · rintro ⟨p, q, rfl, rfl⟩
    have hEq : algebraMap ℚ (KD D) ((p : ℚ) + (q : ℚ) / 2) +
        algebraMap ℚ (KD D) ((q : ℚ) / 2) * alphaD D =
        (p : KD D) + (q : KD D) * omegaKD D := by
      unfold omegaKD
      simp only [map_add, map_div₀, map_intCast, map_ofNat]
      ring
    rw [hEq]
    exact IsIntegral.add (isIntegral_intCast (n := p))
      (IsIntegral.mul (isIntegral_intCast (n := q)) (isIntegral_omegaKD D h3))

end FieldAndRingOfIntegers

section RingOfIntegersCoordinates

variable (D : ℕ) [Fact (Irreducible (minPolyD D))]

private noncomputable def omegaR (h3 : D % 4 = 3) : 𝓞 (KD D) :=
  ⟨omegaKD D, isIntegral_omegaKD D h3⟩

private lemma omegaR_sq (h3 : D % 4 = 3) :
    (omegaR D h3) ^ 2 = omegaR D h3 - (kD D : 𝓞 (KD D)) := by
  apply Subtype.ext
  change (omegaKD D) ^ 2 = omegaKD D - algebraMap ℤ (KD D) (kD D)
  exact omegaKD_sq D h3

private lemma exists_ring_coord (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) :
    ∃ p q : ℤ, z = (p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3 := by
  obtain ⟨u, v, huv⟩ := exists_coordD D (z : KD D)
  have hint : IsIntegral ℤ (algebraMap ℚ (KD D) u + algebraMap ℚ (KD D) v * alphaD D) :=
    huv ▸ z.2
  obtain ⟨p, q, hu, hv⟩ := (isIntegral_coord_iff D hsq h3 u v).mp hint
  refine ⟨p, q, ?_⟩
  apply Subtype.ext
  change (z : KD D) = (p : KD D) + (q : KD D) * omegaKD D
  rw [huv, hu, hv]
  unfold omegaKD
  simp only [map_add, map_div₀, map_intCast, map_ofNat]
  ring

private lemma ring_coord_eq_iff (h3 : D % 4 = 3) (p q p' q' : ℤ) :
    (p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3 =
      (p' : 𝓞 (KD D)) + (q' : 𝓞 (KD D)) * omegaR D h3 ↔
    p = p' ∧ q = q' := by
  constructor
  · intro h
    have hK : (p : KD D) + (q : KD D) * omegaKD D = (p' : KD D) + (q' : KD D) * omegaKD D :=
      congrArg Subtype.val h
    have expand (a b : ℤ) :
        algebraMap ℚ (KD D) ((a : ℚ) + (b : ℚ) / 2) +
          algebraMap ℚ (KD D) ((b : ℚ) / 2) * alphaD D =
        (a : KD D) + (b : KD D) * omegaKD D := by
      unfold omegaKD; simp only [map_add, map_div₀, map_intCast, map_ofNat]; ring
    have hK' : algebraMap ℚ (KD D) ((p : ℚ) + (q : ℚ) / 2) +
          algebraMap ℚ (KD D) ((q : ℚ) / 2) * alphaD D =
        algebraMap ℚ (KD D) ((p' : ℚ) + (q' : ℚ) / 2) +
          algebraMap ℚ (KD D) ((q' : ℚ) / 2) * alphaD D := by
      rw [expand, expand]; exact hK
    have ⟨h1, h2⟩ := (coordD_eq_iff D _ _ _ _).mp hK'
    have hq_eq : q = q' := by
      have : (q : ℚ) = (q' : ℚ) := by linarith
      exact_mod_cast this
    have hp_eq : p = p' := by
      have : (p : ℚ) = (p' : ℚ) := by linarith
      exact_mod_cast this
    exact ⟨hp_eq, hq_eq⟩
  · rintro ⟨rfl, rfl⟩; rfl

private noncomputable def c0 (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) : ℤ :=
  (exists_ring_coord D hsq h3 z).choose

private noncomputable def c1 (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) : ℤ :=
  (exists_ring_coord D hsq h3 z).choose_spec.choose

private lemma ring_decomp (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) :
    z = (c0 D hsq h3 z : 𝓞 (KD D)) + (c1 D hsq h3 z : 𝓞 (KD D)) * omegaR D h3 :=
  (exists_ring_coord D hsq h3 z).choose_spec.choose_spec

private lemma c0_mk (hsq : Squarefree D) (h3 : D % 4 = 3) (p q : ℤ) :
    c0 D hsq h3 ((p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3) = p := by
  have h := ring_decomp D hsq h3 ((p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3)
  exact ((ring_coord_eq_iff D h3 _ _ _ _).mp h.symm).1

private lemma c1_mk (hsq : Squarefree D) (h3 : D % 4 = 3) (p q : ℤ) :
    c1 D hsq h3 ((p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3) = q := by
  have h := ring_decomp D hsq h3 ((p : 𝓞 (KD D)) + (q : 𝓞 (KD D)) * omegaR D h3)
  exact ((ring_coord_eq_iff D h3 _ _ _ _).mp h.symm).2

private lemma c0_intCast (hsq : Squarefree D) (h3 : D % 4 = 3) (p : ℤ) :
    c0 D hsq h3 (p : 𝓞 (KD D)) = p := by
  simpa using c0_mk D hsq h3 p 0

private lemma c1_intCast (hsq : Squarefree D) (h3 : D % 4 = 3) (p : ℤ) :
    c1 D hsq h3 (p : 𝓞 (KD D)) = 0 := by
  simpa using c1_mk D hsq h3 p 0

private lemma c1_sub (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    c1 D hsq h3 (x - y) = c1 D hsq h3 x - c1 D hsq h3 y := by
  have hxy : x - y = (((c0 D hsq h3 x - c0 D hsq h3 y : ℤ)) : 𝓞 (KD D)) +
      (((c1 D hsq h3 x - c1 D hsq h3 y : ℤ)) : 𝓞 (KD D)) * omegaR D h3 := by
    conv_lhs => rw [ring_decomp D hsq h3 x, ring_decomp D hsq h3 y]
    push_cast; ring
  rw [hxy, c1_mk]

private lemma mul_decomp (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    x * y = (((c0 D hsq h3 x * c0 D hsq h3 y -
        kD D * c1 D hsq h3 x * c1 D hsq h3 y : ℤ)) : 𝓞 (KD D)) +
      (((c0 D hsq h3 x * c1 D hsq h3 y + c1 D hsq h3 x * c0 D hsq h3 y +
        c1 D hsq h3 x * c1 D hsq h3 y : ℤ)) : 𝓞 (KD D)) * omegaR D h3 := by
  conv_lhs => rw [ring_decomp D hsq h3 x, ring_decomp D hsq h3 y]
  have hsqw := omegaR_sq D h3
  push_cast
  linear_combination (c1 D hsq h3 x : 𝓞 (KD D)) * (c1 D hsq h3 y : 𝓞 (KD D)) * hsqw

private lemma c1_mul (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    c1 D hsq h3 (x * y) = c0 D hsq h3 x * c1 D hsq h3 y + c1 D hsq h3 x * c0 D hsq h3 y +
      c1 D hsq h3 x * c1 D hsq h3 y := by
  rw [mul_decomp D hsq h3 x y, c1_mk]

private lemma c0_mul (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    c0 D hsq h3 (x * y) = c0 D hsq h3 x * c0 D hsq h3 y -
      kD D * c1 D hsq h3 x * c1 D hsq h3 y := by
  rw [mul_decomp D hsq h3 x y, c0_mk]

private noncomputable def conjR (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) : 𝓞 (KD D) :=
  (((c0 D hsq h3 z + c1 D hsq h3 z : ℤ)) : 𝓞 (KD D)) +
    (((-c1 D hsq h3 z : ℤ)) : 𝓞 (KD D)) * omegaR D h3

private noncomputable def normR (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) : ℤ :=
  (c0 D hsq h3 z) ^ 2 + c0 D hsq h3 z * c1 D hsq h3 z +
    kD D * (c1 D hsq h3 z) ^ 2

private lemma mul_conjR (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) :
    z * conjR D hsq h3 z = (normR D hsq h3 z : 𝓞 (KD D)) := by
  unfold conjR normR
  conv_lhs => enter [1]; rw [ring_decomp D hsq h3 z]
  have hsqw := omegaR_sq D h3
  push_cast
  linear_combination -((c1 D hsq h3 z : 𝓞 (KD D)) ^ 2) * hsqw

private lemma conjR_mul (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    conjR D hsq h3 (x * y) = conjR D hsq h3 x * conjR D hsq h3 y := by
  unfold conjR
  rw [c0_mul, c1_mul]
  have hsqw := omegaR_sq D h3
  push_cast
  linear_combination -((c1 D hsq h3 x : 𝓞 (KD D)) * (c1 D hsq h3 y : 𝓞 (KD D))) * hsqw

private lemma normR_mul (hsq : Squarefree D) (h3 : D % 4 = 3) (x y : 𝓞 (KD D)) :
    normR D hsq h3 (x * y) = normR D hsq h3 x * normR D hsq h3 y := by
  unfold normR
  rw [c0_mul, c1_mul]
  ring

private lemma four_mul_normR (hsq : Squarefree D) (h3 : D % 4 = 3) (z : 𝓞 (KD D)) :
    4 * normR D hsq h3 z = (2 * c0 D hsq h3 z + c1 D hsq h3 z) ^ 2 +
      (D : ℤ) * (c1 D hsq h3 z) ^ 2 := by
  unfold normR
  have hD := four_mul_kD D h3
  linear_combination (c1 D hsq h3 z) ^ 2 * hD

private lemma normR_pos_of_ne_zero (hsq : Squarefree D) (h3 : D % 4 = 3)
    {z : 𝓞 (KD D)} (hz : z ≠ 0) : 0 < normR D hsq h3 z := by
  have h4 := four_mul_normR D hsq h3 z
  have hDpos : (0 : ℤ) < (D : ℤ) := by omega
  have hge : 0 ≤ normR D hsq h3 z := by
    nlinarith [sq_nonneg (2 * c0 D hsq h3 z + c1 D hsq h3 z), sq_nonneg (c1 D hsq h3 z)]
  by_contra hle
  have h0 : normR D hsq h3 z = 0 := by omega
  rw [h0, mul_zero] at h4
  have hc1_sq : (c1 D hsq h3 z) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * c0 D hsq h3 z + c1 D hsq h3 z), sq_nonneg (c1 D hsq h3 z)]
  have hc1 : c1 D hsq h3 z = 0 := sq_eq_zero_iff.mp hc1_sq
  rw [hc1, zero_pow two_ne_zero, mul_zero, add_zero, add_zero] at h4
  have hc0 : c0 D hsq h3 z = 0 := by nlinarith
  apply hz
  rw [ring_decomp D hsq h3 z, hc0, hc1]
  simp

private lemma conjR_ne_zero (hsq : Squarefree D) (h3 : D % 4 = 3)
    {z : 𝓞 (KD D)} (hz : z ≠ 0) : conjR D hsq h3 z ≠ 0 := by
  intro h0
  have hm := mul_conjR D hsq h3 z
  rw [h0, mul_zero] at hm
  have hpos := normR_pos_of_ne_zero D hsq h3 hz
  have hne : (normR D hsq h3 z : 𝓞 (KD D)) ≠ 0 := Int.cast_ne_zero.mpr hpos.ne'
  exact hne hm.symm

end RingOfIntegersCoordinates

section FormsAndIdeals

private lemma form_b_odd {D : ℕ} (h3 : D % 4 = 3) {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : b % 2 = 1 := by
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h2 with h0 | h1
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
    rw [ht] at hdisc
    have : 4 * (t ^ 2 - a * c) = -(D : ℤ) := by linear_combination hdisc
    omega
  · exact h1

private lemma form_pos_c {D : ℕ} (h3 : D % 4 = 3) {a b c : ℤ} (ha : 0 < a)
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : 0 < c := by
  have hD : (0 : ℤ) < (D : ℤ) := by omega
  nlinarith [sq_nonneg b]

private lemma form_gcd_one {D : ℕ} (hsq : Squarefree D) {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : Int.gcd (Int.gcd a b) c = 1 := by
  let g : ℕ := Int.gcd (Int.gcd a b) c
  have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have hgab : (g : ℤ) ∣ ((Int.gcd a b : ℕ) : ℤ) := Int.gcd_dvd_left _ _
  have hga : (g : ℤ) ∣ a := hgab.trans (Int.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ b := hgab.trans (Int.gcd_dvd_right a b)
  have hgb2 : (g : ℤ) * (g : ℤ) ∣ b ^ 2 := by simpa [sq] using mul_dvd_mul hgb hgb
  have hg2 : (g : ℤ) * (g : ℤ) ∣ -(D : ℤ) := by
    rw [← hdisc, mul_assoc]
    exact dvd_sub hgb2 (dvd_mul_of_dvd_right (mul_dvd_mul hga hgc) 4)
  have hg2' : g * g ∣ D := by
    have : ((g * g : ℕ) : ℤ) ∣ (D : ℤ) := by
      push_cast; exact dvd_neg.mp hg2
    exact Int.natCast_dvd_natCast.mp this
  exact Nat.isUnit_iff.mp (hsq g hg2')

variable (D : ℕ) [Fact (Irreducible (minPolyD D))]

private noncomputable def betaF (h3 : D % 4 = 3) (b : ℤ) : 𝓞 (KD D) :=
  (((b - 1) / 2 : ℤ) : 𝓞 (KD D)) + omegaR D h3

private lemma normR_betaF (hsq : Squarefree D) (h3 : D % 4 = 3)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    normR D hsq h3 (betaF D h3 b) = a * c := by
  unfold normR betaF
  rw [show (((b - 1) / 2 : ℤ) : 𝓞 (KD D)) + omegaR D h3 =
      (((b - 1) / 2 : ℤ) : 𝓞 (KD D)) + ((1 : ℤ) : 𝓞 (KD D)) * omegaR D h3 by simp]
  rw [c0_mk, c1_mk]
  have hodd := form_b_odd h3 hdisc
  have hr : 2 * ((b - 1) / 2) = b - 1 := by omega
  have hD := four_mul_kD D h3
  nlinarith

private noncomputable def formIdeal (h3 : D % 4 = 3) (a b : ℤ) : Ideal (𝓞 (KD D)) :=
  Ideal.span {(a : 𝓞 (KD D)), betaF D h3 b}

private lemma mem_formIdeal_iff (hsq : Squarefree D) (h3 : D % 4 = 3)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) (z : 𝓞 (KD D)) :
    z ∈ formIdeal D h3 a b ↔
      ∃ x y : ℤ, z = (x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b := by
  let r : ℤ := (b - 1) / 2
  have hodd := form_b_odd h3 hdisc
  have hr : 2 * r = b - 1 := by dsimp [r]; omega
  have hD := four_mul_kD D h3
  have hrel : a * c = r ^ 2 + r + kD D := by nlinarith
  constructor
  · intro hz
    let L : Ideal (𝓞 (KD D)) := {
      carrier := {w | ∃ x y : ℤ, w = (x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b}
      add_mem' := by
        rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
        exact ⟨x₁ + x₂, y₁ + y₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      smul_mem' := by
        rintro s _ ⟨x, y, rfl⟩
        have hs := ring_decomp D hsq h3 s
        set p := c0 D hsq h3 s
        set q := c1 D hsq h3 s
        have hwa : omegaR D h3 * (a : 𝓞 (KD D)) =
            -(r : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (a : 𝓞 (KD D)) * betaF D h3 b := by
          unfold betaF
          change omegaR D h3 * (a : 𝓞 (KD D)) =
            -(r : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (a : 𝓞 (KD D)) * ((r : 𝓞 (KD D)) + omegaR D h3)
          ring
        have hwb : omegaR D h3 * betaF D h3 b =
            -(c : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + ((r : 𝓞 (KD D)) + 1) * betaF D h3 b := by
          unfold betaF
          change omegaR D h3 * ((r : 𝓞 (KD D)) + omegaR D h3) =
            -(c : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + ((r : 𝓞 (KD D)) + 1) * ((r : 𝓞 (KD D)) + omegaR D h3)
          have hsqw := omegaR_sq D h3
          have hrelR : (a : 𝓞 (KD D)) * (c : 𝓞 (KD D)) =
              (r : 𝓞 (KD D)) ^ 2 + (r : 𝓞 (KD D)) + (kD D : 𝓞 (KD D)) := by
            exact_mod_cast hrel
          linear_combination hsqw + hrelR
        refine ⟨p * x - q * r * x - q * c * y, p * y + q * a * x + q * (r + 1) * y, ?_⟩
        change s * ((x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b) = _
        rw [hs]
        push_cast
        linear_combination (q : 𝓞 (KD D)) * (x : 𝓞 (KD D)) * hwa +
          (q : 𝓞 (KD D)) * (y : 𝓞 (KD D)) * hwb
    }
    have hle : formIdeal D h3 a b ≤ L := by
      unfold formIdeal
      rw [Ideal.span_le]
      rintro w (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact hle hz
  · rintro ⟨x, y, rfl⟩
    have ha_mem : (a : 𝓞 (KD D)) ∈ formIdeal D h3 a b := Ideal.subset_span (by simp)
    have hb_mem : betaF D h3 b ∈ formIdeal D h3 a b := Ideal.subset_span (by simp)
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha_mem) (Ideal.mul_mem_left _ _ hb_mem)

private lemma formIdeal_ne_bot (h3 : D % 4 = 3) {a b : ℤ} (ha : 0 < a) :
    formIdeal D h3 a b ≠ ⊥ := by
  intro hbot
  have ha_mem : (a : 𝓞 (KD D)) ∈ formIdeal D h3 a b := Ideal.subset_span (by simp)
  rw [hbot, Ideal.mem_bot] at ha_mem
  exact (Int.cast_ne_zero.mpr ha.ne') ha_mem

private noncomputable def formIdeal0 (h3 : D % 4 = 3) (a b : ℤ) (ha : 0 < a) :
    nonZeroDivisors (Ideal (𝓞 (KD D))) :=
  ⟨formIdeal D h3 a b, mem_nonZeroDivisors_iff_ne_zero.mpr (formIdeal_ne_bot D h3 ha)⟩

private lemma normR_form_eval (hsq : Squarefree D) (h3 : D % 4 = 3)
    {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) (x y : ℤ) :
    normR D hsq h3 ((x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b) =
      a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
  let r : ℤ := (b - 1) / 2
  have hodd := form_b_odd h3 hdisc
  have hr : 2 * r + 1 - b = 0 := by dsimp [r]; omega
  have hD := four_mul_kD D h3
  have hrel : r ^ 2 + r + kD D - a * c = 0 := by nlinarith
  have hval : (x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b =
      (((x * a + y * r : ℤ)) : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * omegaR D h3 := by
    unfold betaF
    change (x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) +
      (y : 𝓞 (KD D)) * ((r : 𝓞 (KD D)) + omegaR D h3) = _
    push_cast; ring
  rw [hval]
  unfold normR
  rw [c0_mk, c1_mk]
  linear_combination x * y * a * hr + y ^ 2 * hrel

private lemma formIdeal_shift (h3 : D % 4 = 3) (a b m : ℤ) :
    formIdeal D h3 a (b + 2 * a * m) = formIdeal D h3 a b := by
  have hbeta : betaF D h3 (b + 2 * a * m) =
      betaF D h3 b + (m : 𝓞 (KD D)) * (a : 𝓞 (KD D)) := by
    unfold betaF
    have hdiv : (b + 2 * a * m - 1) / 2 = (b - 1) / 2 + a * m := by
      rw [show b + 2 * a * m - 1 = (b - 1) + (a * m) * 2 by ring,
        Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
    rw [hdiv]
    push_cast; ring
  unfold formIdeal
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · rw [hbeta]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rintro z (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · have : betaF D h3 b = betaF D h3 (b + 2 * a * m) - (m : 𝓞 (KD D)) * (a : 𝓞 (KD D)) := by
        rw [hbeta]; ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

private lemma formIdeal_swap_equiv (hsq : Squarefree D) (h3 : D % 4 = 3)
    {a b c : ℤ} (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    ClassGroup.mk0 (formIdeal0 D h3 a b ha) =
      ClassGroup.mk0 (formIdeal0 D h3 c (-b) (form_pos_c h3 ha hdisc)) := by
  have hodd := form_b_odd h3 hdisc
  let β := betaF D h3 b
  have hβ_ne : β ≠ 0 := by
    intro h0
    have h1 := c1_mk D hsq h3 ((b - 1) / 2) 1
    have hβ_eq : β = (((b - 1) / 2 : ℤ) : 𝓞 (KD D)) + ((1 : ℤ) : 𝓞 (KD D)) * omegaR D h3 := by
      simp [β, betaF]
    rw [← hβ_eq, h0, show (0 : 𝓞 (KD D)) = ((0 : ℤ) : 𝓞 (KD D)) by simp, c1_intCast] at h1
    omega
  have hcβ_ne : conjR D hsq h3 β ≠ 0 := conjR_ne_zero D hsq h3 hβ_ne
  have ha_ne : (a : 𝓞 (KD D)) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hβ_new : betaF D h3 (-b) = -(conjR D hsq h3 β) := by
    unfold conjR
    have hβ_eq : β = (((b - 1) / 2 : ℤ) : 𝓞 (KD D)) + ((1 : ℤ) : 𝓞 (KD D)) * omegaR D h3 := by
      simp [β, betaF]
    rw [hβ_eq, c0_mk, c1_mk]
    unfold betaF
    have hdiv : (-b - 1) / 2 = -((b - 1) / 2 + 1) := by omega
    rw [hdiv]
    push_cast; ring
  have hmul_eq : Ideal.span {conjR D hsq h3 β} * formIdeal D h3 a b =
      Ideal.span {(a : 𝓞 (KD D))} * formIdeal D h3 c (-b) := by
    unfold formIdeal
    rw [Ideal.span_mul_span, Ideal.span_mul_span]
    have h1 : conjR D hsq h3 β * (a : 𝓞 (KD D)) = -(a : 𝓞 (KD D)) * betaF D h3 (-b) := by
      rw [hβ_new]; ring
    have h2 : conjR D hsq h3 β * β = (a : 𝓞 (KD D)) * (c : 𝓞 (KD D)) := by
      rw [mul_comm, mul_conjR, normR_betaF D hsq h3 hdisc]; push_cast; rfl
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro z ⟨u, hu, v, hv, rfl⟩
      dsimp only
      simp only [Set.mem_singleton_iff] at hu
      subst hu
      rcases hv with rfl | rfl
      · rw [h1]
        have : -(a : 𝓞 (KD D)) * betaF D h3 (-b) =
            (-1 : 𝓞 (KD D)) * ((a : 𝓞 (KD D)) * betaF D h3 (-b)) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨(a : 𝓞 (KD D)), rfl, betaF D h3 (-b), Or.inr rfl, rfl⟩)
      · rw [h2]
        exact Ideal.subset_span ⟨(a : 𝓞 (KD D)), rfl, (c : 𝓞 (KD D)), Or.inl rfl, rfl⟩
    · rintro z ⟨u, hu, v, hv, rfl⟩
      dsimp only
      simp only [Set.mem_singleton_iff] at hu
      subst hu
      rcases hv with rfl | rfl
      · rw [← h2]
        exact Ideal.subset_span ⟨conjR D hsq h3 β, rfl, β, Or.inr rfl, rfl⟩
      · have : (a : 𝓞 (KD D)) * betaF D h3 (-b) =
            (-1 : 𝓞 (KD D)) * (conjR D hsq h3 β * (a : 𝓞 (KD D))) := by
          rw [h1]; ring
        rw [this]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨conjR D hsq h3 β, rfl, (a : 𝓞 (KD D)), Or.inl rfl, rfl⟩)
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨conjR D hsq h3 β, (a : 𝓞 (KD D)), hcβ_ne, ha_ne, hmul_eq⟩

end FormsAndIdeals

section ReducedUniqueness

private lemma isReducedForm_pos_a {D : ℕ} (hDpos : 0 < D) {a b c : ℤ}
    (hred : PartitionParity.IsReducedForm D a b c) : 0 < a := by
  rcases hred with ⟨hdisc, hba, _, _, _⟩
  have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hba
  by_contra hle
  have ha : a = 0 := by omega
  rw [ha] at hba hdisc
  have hb : b = 0 := abs_nonpos_iff.mp hba
  rw [hb] at hdisc
  omega

private lemma reduced_eval_ge_c_of_both_ne_zero {D : ℕ} {a b c : ℤ}
    (hred : PartitionParity.IsReducedForm D a b c) (hDpos : 0 < D)
    {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    c ≤ a * u ^ 2 + b * u * v + c * v ^ 2 := by
  have ha : 0 < a := isReducedForm_pos_a hDpos hred
  rcases hred with ⟨_, hba, hac, _, _⟩
  have hu1 : 1 ≤ |u| := Int.one_le_abs hu
  have hv1 : 1 ≤ |v| := Int.one_le_abs hv
  have hbuv : -(|b| * |u| * |v|) ≤ b * u * v := by
    have h := neg_abs_le (b * u * v)
    rw [abs_mul, abs_mul] at h
    exact h
  have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have hterm1 : 0 ≤ a * (|u| - |v|) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hterm2 : 0 ≤ (a - |b|) * (|u| * |v|) :=
    mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have hterm3 : 0 ≤ a * (|u| * |v| - 1) := mul_nonneg ha.le (by nlinarith)
  have hterm4 : 0 ≤ (c - a) * (|v| ^ 2 - 1) := mul_nonneg (by omega) (by nlinarith)
  have hid : a * |u| ^ 2 - |b| * |u| * |v| + c * |v| ^ 2 =
      a * (|u| - |v|) ^ 2 + (a - |b|) * (|u| * |v|) + a * (|u| * |v| - 1) +
        (c - a) * (|v| ^ 2 - 1) + c := by ring
  rw [hu2, hv2]
  linarith

private lemma reduced_eval_ge {D : ℕ} {a b c : ℤ} (hred : PartitionParity.IsReducedForm D a b c)
    (hDpos : 0 < D) (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) :
    a ≤ a * u ^ 2 + b * u * v + c * v ^ 2 := by
  have ha : 0 < a := isReducedForm_pos_a hDpos hred
  have hac : a ≤ c := hred.2.2.1
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    have hu1 : 1 ≤ |u| := Int.one_le_abs hu
    have hu2 : 1 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith
    nlinarith
  · by_cases hu : u = 0
    · subst hu
      have hv1 : 1 ≤ |v| := Int.one_le_abs hv
      have hv2 : 1 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
      nlinarith
    · exact le_trans hac (reduced_eval_ge_c_of_both_ne_zero hred hDpos hu hv)

private lemma reduced_eq_of_lt {D : ℕ} {a b₁ c₁ b₂ c₂ p q r s : ℤ} (hDpos : 0 < D)
    (hred₁ : PartitionParity.IsReducedForm D a b₁ c₁)
    (hred₂ : PartitionParity.IsReducedForm D a b₂ c₂)
    (hac : a < c₂) (hdet : p * s - q * r = 1)
    (heq : ∀ x y : ℤ, a * x ^ 2 + b₁ * x * y + c₁ * y ^ 2 =
      a * (p * x + q * y) ^ 2 + b₂ * (p * x + q * y) * (r * x + s * y) + c₂ * (r * x + s * y) ^ 2) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  have ha_pos : 0 < a := isReducedForm_pos_a hDpos hred₁
  have hr0 : r = 0 := by
    by_contra hr_ne
    have h10 := heq 1 0
    simp only [one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero] at h10
    by_cases hp0 : p = 0
    · subst hp0
      simp only [zero_pow two_ne_zero, mul_zero, zero_add] at h10
      have hr1 : 1 ≤ |r| := Int.one_le_abs hr_ne
      have hr2 : 1 ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
      nlinarith
    · have hge := reduced_eval_ge_c_of_both_ne_zero hred₂ hDpos hp0 hr_ne
      omega
  rw [hr0, mul_zero, sub_zero] at hdet
  have hps : (p = 1 ∧ s = 1) ∨ (p = -1 ∧ s = -1) :=
    Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  have hb_rel : b₁ = 2 * a * p * q + b₂ := by
    have h11 := heq 1 1
    have h10 := heq 1 0
    have h01 := heq 0 1
    rw [hr0] at h11 h10 h01
    rcases hps with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · rw [hp, hs] at h11 h10 h01; rw [hp]; linarith
    · rw [hp, hs] at h11 h10 h01; rw [hp]; linarith
  have hba₁' := abs_le.mp hred₁.2.1
  have hba₂' := abs_le.mp hred₂.2.1
  have htie₁ := hred₁.2.2.2.2
  have htie₂ := hred₂.2.2.2.2
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases hps with ⟨hp, _⟩ | ⟨hp, _⟩
    · rw [hp, mul_one] at hb_rel
      by_cases hqp : 1 ≤ q
      · have hb2na : b₂ = -a := by nlinarith
        have := htie₂ (Or.inl (by rw [hb2na, abs_neg, abs_of_pos ha_pos]))
        omega
      · have hqn : q ≤ -1 := by omega
        have hb1na : b₁ = -a := by nlinarith
        have := htie₁ (Or.inl (by rw [hb1na, abs_neg, abs_of_pos ha_pos]))
        omega
    · rw [hp] at hb_rel
      by_cases hqp : 1 ≤ q
      · have hb1na : b₁ = -a := by nlinarith
        have := htie₁ (Or.inl (by rw [hb1na, abs_neg, abs_of_pos ha_pos]))
        omega
      · have hqn : q ≤ -1 := by omega
        have hb2na : b₂ = -a := by nlinarith
        have := htie₂ (Or.inl (by rw [hb2na, abs_neg, abs_of_pos ha_pos]))
        omega
  rw [hq0, mul_zero, zero_add] at hb_rel
  have hdisc₁ := hred₁.1
  have hdisc₂ := hred₂.1
  have hc_eq : c₁ = c₂ := by nlinarith
  exact ⟨hb_rel, hc_eq⟩

private lemma reduced_unique_of_sl2 {D : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ p q r s : ℤ} (hDpos : 0 < D)
    (hred₁ : PartitionParity.IsReducedForm D a₁ b₁ c₁)
    (hred₂ : PartitionParity.IsReducedForm D a₂ b₂ c₂)
    (hdet : p * s - q * r = 1)
    (heq : ∀ x y : ℤ, a₁ * x ^ 2 + b₁ * x * y + c₁ * y ^ 2 =
      a₂ * (p * x + q * y) ^ 2 + b₂ * (p * x + q * y) * (r * x + s * y) + c₂ * (r * x + s * y) ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have heq_inv : ∀ u v : ℤ, a₂ * u ^ 2 + b₂ * u * v + c₂ * v ^ 2 =
      a₁ * (s * u + (-q) * v) ^ 2 + b₁ * (s * u + (-q) * v) * ((-r) * u + p * v) +
      c₁ * ((-r) * u + p * v) ^ 2 := by
    intro u v
    have h := heq (s * u - q * v) (-r * u + p * v)
    have h1 : p * (s * u - q * v) + q * (-r * u + p * v) = u := by linear_combination u * hdet
    have h2 : r * (s * u - q * v) + s * (-r * u + p * v) = v := by linear_combination v * hdet
    rw [h1, h2] at h
    linear_combination -h
  have ha₁_ge : a₂ ≤ a₁ := by
    have h10 := heq 1 0
    simp only [one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero] at h10
    have hne : p ≠ 0 ∨ r ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet; norm_num at hdet
    rw [h10]
    exact reduced_eval_ge hred₂ hDpos p r hne
  have ha₂_ge : a₁ ≤ a₂ := by
    have h10 := heq_inv 1 0
    simp only [one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero] at h10
    have hne : s ≠ 0 ∨ -r ≠ 0 := by
      by_contra h; push Not at h
      have hr0 : r = 0 := by omega
      rw [h.1, hr0] at hdet; norm_num at hdet
    rw [h10]
    exact reduced_eval_ge hred₁ hDpos s (-r) hne
  have ha_eq : a₁ = a₂ := le_antisymm ha₂_ge ha₁_ge
  subst ha_eq
  by_cases hac : a₁ < c₂
  · have ⟨hb, hc⟩ := reduced_eq_of_lt hDpos hred₁ hred₂ hac hdet heq
    exact ⟨rfl, hb, hc⟩
  · have hac₂_eq : a₁ = c₂ := le_antisymm hred₂.2.2.1 (not_lt.mp hac)
    have hac₁_eq : a₁ = c₁ := by
      by_contra hne
      have hlt : a₁ < c₁ := lt_of_le_of_ne hred₁.2.2.1 hne
      have hdet_inv : s * p - (-q) * (-r) = 1 := by linear_combination hdet
      have ⟨_, hc⟩ := reduced_eq_of_lt hDpos hred₂ hred₁ hlt hdet_inv heq_inv
      omega
    have hb₁_nn : 0 ≤ b₁ := hred₁.2.2.2.2 (Or.inr hac₁_eq)
    have hb₂_nn : 0 ≤ b₂ := hred₂.2.2.2.2 (Or.inr hac₂_eq)
    have hdisc₁ := hred₁.1
    have hdisc₂ := hred₂.1
    rw [← hac₁_eq] at hdisc₁
    rw [← hac₂_eq] at hdisc₂
    have hb_eq : b₁ = b₂ := by nlinarith
    exact ⟨rfl, hb_eq, hac₁_eq.symm.trans hac₂_eq⟩

end ReducedUniqueness

section InjectivityAndSurjectivity

variable (D : ℕ) [Fact (Irreducible (minPolyD D))]

private lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] (s : R) (I : Ideal R) (w : R) :
    w ∈ Ideal.span {s} * I ↔ ∃ t ∈ I, w = s * t := by
  constructor
  · intro hw
    let L : Ideal R := {
      carrier := {x | ∃ t ∈ I, x = s * t}
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        exact ⟨t₁ + t₂, I.add_mem ht₁ ht₂, by ring⟩
      zero_mem' := ⟨0, I.zero_mem, by ring⟩
      smul_mem' := by
        rintro r _ ⟨t, ht, rfl⟩
        exact ⟨r * t, I.mul_mem_left r ht, by change r * (s * t) = s * (r * t); ring⟩
    }
    have hle : Ideal.span {s} * I ≤ L := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r * b, I.mul_mem_left r hb, by ring⟩
    exact hle hw
  · rintro ⟨t, ht, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) ht

private lemma phi_injective (hsq : Squarefree D) (h3 : D % 4 = 3)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hred₁ : PartitionParity.IsReducedForm D a₁ b₁ c₁)
    (hred₂ : PartitionParity.IsReducedForm D a₂ b₂ c₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : ClassGroup.mk0 (formIdeal0 D h3 a₁ b₁ ha₁) = ClassGroup.mk0 (formIdeal0 D h3 a₂ b₂ ha₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hdisc₁ := hred₁.1
  have hdisc₂ := hred₂.1
  obtain ⟨u, v, hu_ne, hv_ne, hspan⟩ := ClassGroup.mk0_eq_mk0_iff.mp heq
  change Ideal.span {u} * formIdeal D h3 a₁ b₁ = Ideal.span {v} * formIdeal D h3 a₂ b₂ at hspan
  have hmem_mul := mem_span_singleton_mul_iff (R := 𝓞 (KD D))
  have ha₁_in : u * (a₁ : 𝓞 (KD D)) ∈ Ideal.span {v} * formIdeal D h3 a₂ b₂ := by
    rw [← hspan, hmem_mul]
    exact ⟨(a₁ : 𝓞 (KD D)), Ideal.subset_span (by simp), rfl⟩
  have hβ₁_in : u * betaF D h3 b₁ ∈ Ideal.span {v} * formIdeal D h3 a₂ b₂ := by
    rw [← hspan, hmem_mul]
    exact ⟨betaF D h3 b₁, Ideal.subset_span (by simp), rfl⟩
  have ha₂_in : v * (a₂ : 𝓞 (KD D)) ∈ Ideal.span {u} * formIdeal D h3 a₁ b₁ := by
    rw [hspan, hmem_mul]
    exact ⟨(a₂ : 𝓞 (KD D)), Ideal.subset_span (by simp), rfl⟩
  have hβ₂_in : v * betaF D h3 b₂ ∈ Ideal.span {u} * formIdeal D h3 a₁ b₁ := by
    rw [hspan, hmem_mul]
    exact ⟨betaF D h3 b₂, Ideal.subset_span (by simp), rfl⟩
  obtain ⟨z₁, hz₁, h_ua₁⟩ := (hmem_mul v _ _).mp ha₁_in
  obtain ⟨z₂, hz₂, h_uβ₁⟩ := (hmem_mul v _ _).mp hβ₁_in
  obtain ⟨w₁, hw₁, h_va₂⟩ := (hmem_mul u _ _).mp ha₂_in
  obtain ⟨w₂, hw₂, h_vβ₂⟩ := (hmem_mul u _ _).mp hβ₂_in
  obtain ⟨p, r, rfl⟩ := (mem_formIdeal_iff D hsq h3 hdisc₂ z₁).mp hz₁
  obtain ⟨q, s, rfl⟩ := (mem_formIdeal_iff D hsq h3 hdisc₂ z₂).mp hz₂
  obtain ⟨p', r', rfl⟩ := (mem_formIdeal_iff D hsq h3 hdisc₁ w₁).mp hw₁
  obtain ⟨q', s', rfl⟩ := (mem_formIdeal_iff D hsq h3 hdisc₁ w₂).mp hw₂
  have hlin1 : (a₁ : 𝓞 (KD D)) =
      (((p * p' + r * q' : ℤ)) : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) +
      (((p * r' + r * s' : ℤ)) : 𝓞 (KD D)) * betaF D h3 b₁ := by
    apply mul_left_cancel₀ hu_ne
    calc
      u * (a₁ : 𝓞 (KD D))
          = (p : 𝓞 (KD D)) * (v * (a₂ : 𝓞 (KD D))) + (r : 𝓞 (KD D)) * (v * betaF D h3 b₂) := by
            rw [h_ua₁]; ring
      _ = (p : 𝓞 (KD D)) * (u * ((p' : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (r' : 𝓞 (KD D)) * betaF D h3 b₁)) +
          (r : 𝓞 (KD D)) * (u * ((q' : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (s' : 𝓞 (KD D)) * betaF D h3 b₁)) := by
            rw [h_va₂, h_vβ₂]
      _ = u * ((((p * p' + r * q' : ℤ)) : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) +
            (((p * r' + r * s' : ℤ)) : 𝓞 (KD D)) * betaF D h3 b₁) := by push_cast; ring
  have hlin2 : betaF D h3 b₁ =
      (((q * p' + s * q' : ℤ)) : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) +
      (((q * r' + s * s' : ℤ)) : 𝓞 (KD D)) * betaF D h3 b₁ := by
    apply mul_left_cancel₀ hu_ne
    calc
      u * betaF D h3 b₁
          = (q : 𝓞 (KD D)) * (v * (a₂ : 𝓞 (KD D))) + (s : 𝓞 (KD D)) * (v * betaF D h3 b₂) := by
            rw [h_uβ₁]; ring
      _ = (q : 𝓞 (KD D)) * (u * ((p' : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (r' : 𝓞 (KD D)) * betaF D h3 b₁)) +
          (s : 𝓞 (KD D)) * (u * ((q' : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (s' : 𝓞 (KD D)) * betaF D h3 b₁)) := by
            rw [h_va₂, h_vβ₂]
      _ = u * ((((q * p' + s * q' : ℤ)) : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) +
            (((q * r' + s * s' : ℤ)) : 𝓞 (KD D)) * betaF D h3 b₁) := by push_cast; ring
  have hcoord_lin (A B : ℤ) :
      (A : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (B : 𝓞 (KD D)) * betaF D h3 b₁ =
        (((A * a₁ + B * ((b₁ - 1) / 2) : ℤ)) : 𝓞 (KD D)) + (B : 𝓞 (KD D)) * omegaR D h3 := by
    unfold betaF; push_cast; ring
  have hm11 : p * p' + r * q' = 1 ∧ p * r' + r * s' = 0 := by
    rw [hcoord_lin] at hlin1
    have h1 := congrArg (c1 D hsq h3) hlin1
    rw [c1_intCast, c1_mk] at h1
    have h0 := congrArg (c0 D hsq h3) hlin1
    rw [c0_intCast, c0_mk, ← h1, zero_mul, add_zero] at h0
    exact ⟨by nlinarith, h1.symm⟩
  have hm22 : q * p' + s * q' = 0 ∧ q * r' + s * s' = 1 := by
    rw [hcoord_lin] at hlin2
    have hβ_eq : betaF D h3 b₁ = (((b₁ - 1) / 2 : ℤ) : 𝓞 (KD D)) + ((1 : ℤ) : 𝓞 (KD D)) * omegaR D h3 := by
      simp [betaF]
    rw [hβ_eq] at hlin2
    have h1 := congrArg (c1 D hsq h3) hlin2
    rw [c1_mk, c1_mk] at h1
    have h0 := congrArg (c0 D hsq h3) hlin2
    rw [c0_mk, c0_mk, ← h1, one_mul] at h0
    exact ⟨by nlinarith, h1.symm⟩
  have hdet_mul : (p * s - q * r) * (p' * s' - q' * r') = 1 := by
    calc
      (p * s - q * r) * (p' * s' - q' * r')
          = (p * p' + r * q') * (q * r' + s * s') - (p * r' + r * s') * (q * p' + s * q') := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hm11.1, hm11.2, hm22.1, hm22.2]
      _ = 1 := by norm_num
  have hdet_pm : p * s - q * r = 1 ∨ p * s - q * r = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hW_eq : conjR D hsq h3 (u * (a₁ : 𝓞 (KD D))) * (u * betaF D h3 b₁) =
      conjR D hsq h3 (v * ((p : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * betaF D h3 b₂)) *
        (v * ((q : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * betaF D h3 b₂)) := by
    rw [h_ua₁, h_uβ₁]
  have hW_lhs : c1 D hsq h3 (conjR D hsq h3 (u * (a₁ : 𝓞 (KD D))) * (u * betaF D h3 b₁)) =
      normR D hsq h3 u * a₁ := by
    have h1 : conjR D hsq h3 (u * (a₁ : 𝓞 (KD D))) * (u * betaF D h3 b₁) =
        (((normR D hsq h3 u * a₁ * ((b₁ - 1) / 2) : ℤ)) : 𝓞 (KD D)) +
        (((normR D hsq h3 u * a₁ : ℤ)) : 𝓞 (KD D)) * omegaR D h3 := by
      rw [conjR_mul]
      have ha₁_conj : conjR D hsq h3 (a₁ : 𝓞 (KD D)) = (a₁ : 𝓞 (KD D)) := by
        unfold conjR; rw [c0_intCast, c1_intCast]; simp
      rw [ha₁_conj]
      have huu : conjR D hsq h3 u * u = (normR D hsq h3 u : 𝓞 (KD D)) := by
        rw [mul_comm, mul_conjR]
      calc
        conjR D hsq h3 u * (a₁ : 𝓞 (KD D)) * (u * betaF D h3 b₁)
            = (conjR D hsq h3 u * u) * (a₁ : 𝓞 (KD D)) * betaF D h3 b₁ := by ring
        _ = (normR D hsq h3 u : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) *
            ((((b₁ - 1) / 2 : ℤ) : 𝓞 (KD D)) + omegaR D h3) := by rw [huu]; rfl
        _ = _ := by push_cast; ring
    rw [h1, c1_mk]
  have hW_rhs : c1 D hsq h3
      (conjR D hsq h3 (v * ((p : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * betaF D h3 b₂)) *
        (v * ((q : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * betaF D h3 b₂))) =
      normR D hsq h3 v * (p * s - q * r) * a₂ := by
    let X₁ : ℤ := p * a₂ + r * ((b₂ - 1) / 2)
    let X₂ : ℤ := q * a₂ + s * ((b₂ - 1) / 2)
    have h1 : (p : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * betaF D h3 b₂ =
        (X₁ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * omegaR D h3 := by
      dsimp [X₁]; unfold betaF; push_cast; ring
    have h2 : (q : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * betaF D h3 b₂ =
        (X₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * omegaR D h3 := by
      dsimp [X₂]; unfold betaF; push_cast; ring
    rw [conjR_mul, h1, h2]
    have hvv : conjR D hsq h3 v * v = (normR D hsq h3 v : 𝓞 (KD D)) := by
      rw [mul_comm, mul_conjR]
    have hconj1 : conjR D hsq h3 ((X₁ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * omegaR D h3) =
        (((X₁ + r : ℤ)) : 𝓞 (KD D)) + (((-r : ℤ)) : 𝓞 (KD D)) * omegaR D h3 := by
      unfold conjR; rw [c0_mk, c1_mk]
    have hprod : conjR D hsq h3 v * conjR D hsq h3 ((X₁ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * omegaR D h3) *
        (v * ((X₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * omegaR D h3)) =
        (normR D hsq h3 v : 𝓞 (KD D)) *
          ((((X₁ + r : ℤ)) : 𝓞 (KD D)) + (((-r : ℤ)) : 𝓞 (KD D)) * omegaR D h3) *
          ((X₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * omegaR D h3) := by
      rw [← hconj1, ← hvv]; ring
    rw [hprod, mul_assoc, c1_mul, c0_intCast, c1_intCast, zero_mul, zero_mul, add_zero, add_zero,
      c1_mul, c0_mk, c1_mk, c0_mk, c1_mk]
    dsimp [X₁, X₂]
    ring
  have hnorm_rel : normR D hsq h3 u * a₁ = normR D hsq h3 v * (p * s - q * r) * a₂ := by
    have := congrArg (c1 D hsq h3) hW_eq
    rw [hW_lhs, hW_rhs] at this
    exact this
  have hnu_pos : 0 < normR D hsq h3 u := normR_pos_of_ne_zero D hsq h3 hu_ne
  have hnv_pos : 0 < normR D hsq h3 v := normR_pos_of_ne_zero D hsq h3 hv_ne
  have hdet1 : p * s - q * r = 1 := by
    rcases hdet_pm with h1 | hm1
    · exact h1
    · rw [hm1] at hnorm_rel; nlinarith
  have hnorm_eq : normR D hsq h3 u * a₁ = normR D hsq h3 v * a₂ := by
    rw [hdet1, mul_one] at hnorm_rel; exact hnorm_rel
  have hform_eq : ∀ x y : ℤ, a₁ * x ^ 2 + b₁ * x * y + c₁ * y ^ 2 =
      a₂ * (p * x + q * y) ^ 2 + b₂ * (p * x + q * y) * (r * x + s * y) + c₂ * (r * x + s * y) ^ 2 := by
    intro x y
    have hz_eq : u * ((x : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b₁) =
        v * (((p * x + q * y : ℤ) : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) +
          ((r * x + s * y : ℤ) : 𝓞 (KD D)) * betaF D h3 b₂) := by
      calc
        u * ((x : 𝓞 (KD D)) * (a₁ : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b₁)
            = (x : 𝓞 (KD D)) * (u * (a₁ : 𝓞 (KD D))) + (y : 𝓞 (KD D)) * (u * betaF D h3 b₁) := by ring
        _ = (x : 𝓞 (KD D)) * (v * ((p : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (r : 𝓞 (KD D)) * betaF D h3 b₂)) +
            (y : 𝓞 (KD D)) * (v * ((q : 𝓞 (KD D)) * (a₂ : 𝓞 (KD D)) + (s : 𝓞 (KD D)) * betaF D h3 b₂)) := by
            rw [h_ua₁, h_uβ₁]
        _ = _ := by push_cast; ring
    have hn := congrArg (normR D hsq h3) hz_eq
    rw [normR_mul, normR_mul, normR_form_eval D hsq h3 hdisc₁, normR_form_eval D hsq h3 hdisc₂,
      ← mul_assoc, ← mul_assoc, hnorm_eq] at hn
    exact mul_left_cancel₀ (mul_pos hnv_pos ha₂).ne' hn
  exact reduced_unique_of_sl2 (by omega) hred₁ hred₂ hdet1 hform_eq

private lemma exists_reduced_of_form (hsq : Squarefree D) (h3 : D % 4 = 3) :
    ∀ n : ℕ, ∀ (a b c : ℤ) (ha : 0 < a), a.toNat = n → b ^ 2 - 4 * a * c = -(D : ℤ) →
      ∃ a' b' c' : ℤ, ∃ ha' : 0 < a', PartitionParity.IsReducedForm D a' b' c' ∧
        ClassGroup.mk0 (formIdeal0 D h3 a' b' ha') = ClassGroup.mk0 (formIdeal0 D h3 a b ha) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c ha hn hdisc
    let m : ℤ := -((b + a - 1) / (2 * a))
    let b₁ : ℤ := b + 2 * a * m
    let c₁ : ℤ := c + b * m + a * m ^ 2
    have hdisc₁ : b₁ ^ 2 - 4 * a * c₁ = -(D : ℤ) := by
      dsimp [b₁, c₁]; linear_combination hdisc
    have hb₁_bounds : -a < b₁ ∧ b₁ ≤ a := by
      have hdiv := Int.mul_ediv_add_emod (b + a - 1) (2 * a)
      have hmod0 : 0 ≤ (b + a - 1) % (2 * a) := Int.emod_nonneg _ (by omega)
      have hmod1 : (b + a - 1) % (2 * a) < 2 * a :=
        Int.emod_lt_of_pos (b + a - 1) (by omega : 0 < 2 * a)
      have hb₁_eq : b₁ = (b + a - 1) % (2 * a) - a + 1 := by
        dsimp [b₁, m]; linarith
      omega
    have hshift : ClassGroup.mk0 (formIdeal0 D h3 a b ha) =
        ClassGroup.mk0 (formIdeal0 D h3 a b₁ ha) := by
      congr 1
      apply Subtype.ext
      exact (formIdeal_shift D h3 a b m).symm
    have hc₁_pos : 0 < c₁ := form_pos_c h3 ha hdisc₁
    by_cases hlt : c₁ < a
    · have hdisc₂ : (-b₁) ^ 2 - 4 * c₁ * a = -(D : ℤ) := by linear_combination hdisc₁
      have hswap := formIdeal_swap_equiv D hsq h3 ha hdisc₁
      have hcn_lt : c₁.toNat < n := by omega
      obtain ⟨a', b', c', ha', hred', heq'⟩ := ih c₁.toNat hcn_lt c₁ (-b₁) a hc₁_pos rfl hdisc₂
      exact ⟨a', b', c', ha', hred', heq'.trans (hswap.symm.trans hshift.symm)⟩
    · by_cases heq_ac : a = c₁
      · by_cases hb_nn : 0 ≤ b₁
        · refine ⟨a, b₁, c₁, ha, ?_, hshift.symm⟩
          exact ⟨hdisc₁, abs_le.mpr ⟨by omega, by omega⟩, by omega,
            form_gcd_one hsq hdisc₁, fun _ => hb_nn⟩
        · have hdisc₂ : (-b₁) ^ 2 - 4 * c₁ * a = -(D : ℤ) := by linear_combination hdisc₁
          have hswap := formIdeal_swap_equiv D hsq h3 ha hdisc₁
          refine ⟨c₁, -b₁, a, hc₁_pos, ?_, hswap.symm.trans hshift.symm⟩
          exact ⟨hdisc₂, abs_le.mpr ⟨by omega, by omega⟩, by omega,
            form_gcd_one hsq hdisc₂, fun _ => by omega⟩
      · refine ⟨a, b₁, c₁, ha, ?_, hshift.symm⟩
        refine ⟨hdisc₁, abs_le.mpr ⟨by omega, by omega⟩, by omega,
          form_gcd_one hsq hdisc₁, ?_⟩
        rintro (habs | heqa)
        · by_cases hpos : 0 ≤ b₁
          · exact hpos
          · rw [abs_of_neg (by omega)] at habs; omega
        · exact absurd heqa heq_ac

private lemma phi_surjective (hsq : Squarefree D) (h3 : D % 4 = 3) (C : ClassGroup (𝓞 (KD D))) :
    ∃ a b c : ℤ, ∃ ha : 0 < a, PartitionParity.IsReducedForm D a b c ∧
      ClassGroup.mk0 (formIdeal0 D h3 a b ha) = C := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  have hI_ne : (I : Ideal (𝓞 (KD D))) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  obtain ⟨z0, hz0_mem, hz0_ne⟩ : ∃ z ∈ (I : Ideal (𝓞 (KD D))), z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hI_ne
    ext w
    simp only [Ideal.mem_bot]
    exact ⟨fun hw => hall w hw, fun h0 => h0 ▸ Ideal.zero_mem _⟩
  let m0 : ℕ := (normR D hsq h3 z0).toNat
  have hm0_pos : 0 < m0 := by
    have := normR_pos_of_ne_zero D hsq h3 hz0_ne
    dsimp [m0]; omega
  have hm0_eq : (m0 : ℤ) = normR D hsq h3 z0 :=
    Int.toNat_of_nonneg (normR_pos_of_ne_zero D hsq h3 hz0_ne).le
  have hm0_mem : ((m0 : ℤ) : 𝓞 (KD D)) ∈ (I : Ideal (𝓞 (KD D))) := by
    rw [hm0_eq, ← mul_conjR D hsq h3 z0]
    exact Ideal.mul_mem_right _ _ hz0_mem
  have hS_ne : ∃ d : ℕ, 0 < d ∧ ∃ r : ℤ,
      (r : 𝓞 (KD D)) + (d : 𝓞 (KD D)) * omegaR D h3 ∈ (I : Ideal (𝓞 (KD D))) := by
    refine ⟨m0, hm0_pos, 0, ?_⟩
    simp only [Int.cast_zero, zero_add]
    have hmul := Ideal.mul_mem_right (omegaR D h3) _ hm0_mem
    simpa [mul_comm] using hmul
  let d : ℕ := Nat.find hS_ne
  have hd_spec := Nat.find_spec hS_ne
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨r0, hr0_mem⟩ := hd_spec.2
  let β0 : 𝓞 (KD D) := (r0 : 𝓞 (KD D)) + (d : 𝓞 (KD D)) * omegaR D h3
  have hd_dvd_c1 : ∀ z ∈ (I : Ideal (𝓞 (KD D))), (d : ℤ) ∣ c1 D hsq h3 z := by
    intro z hz
    have hrem_mem : z - ((c1 D hsq h3 z / (d : ℤ) : ℤ) : 𝓞 (KD D)) * β0 ∈ (I : Ideal (𝓞 (KD D))) :=
      Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hr0_mem)
    set w := z - ((c1 D hsq h3 z / (d : ℤ) : ℤ) : 𝓞 (KD D)) * β0
    have hw_c1 : c1 D hsq h3 w = c1 D hsq h3 z % (d : ℤ) := by
      dsimp [w]
      rw [c1_sub, c1_mul, c0_intCast, c1_intCast, zero_mul, zero_mul, add_zero, add_zero]
      have hβ0_c1 : c1 D hsq h3 β0 = (d : ℤ) := by
        simpa [β0] using c1_mk D hsq h3 r0 (d : ℤ)
      rw [hβ0_c1]
      have hdiv := Int.mul_ediv_add_emod (c1 D hsq h3 z) (d : ℤ)
      linarith
    have hmod_nn : 0 ≤ c1 D hsq h3 z % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : c1 D hsq h3 z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hmod0 : c1 D hsq h3 z % (d : ℤ) = 0 := by
      by_contra hne
      let e : ℕ := (c1 D hsq h3 z % (d : ℤ)).toNat
      have he_eq : (e : ℤ) = c1 D hsq h3 z % (d : ℤ) := Int.toNat_of_nonneg hmod_nn
      have he_pos : 0 < e := by omega
      have he_lt : e < d := by omega
      have hmin := Nat.find_min hS_ne he_lt
      apply hmin
      refine ⟨he_pos, c0 D hsq h3 w, ?_⟩
      have hdec := ring_decomp D hsq h3 w
      rw [hw_c1, ← he_eq] at hdec
      have hdec' : (c0 D hsq h3 w : 𝓞 (KD D)) + (e : 𝓞 (KD D)) * omegaR D h3 = w := by
        simpa using hdec.symm
      rw [hdec']
      exact hrem_mem
    exact Int.dvd_of_emod_eq_zero hmod0
  have hT_ne : ∃ a0 : ℕ, 0 < a0 ∧ ((a0 : ℤ) : 𝓞 (KD D)) ∈ (I : Ideal (𝓞 (KD D))) :=
    ⟨m0, hm0_pos, hm0_mem⟩
  let a0 : ℕ := Nat.find hT_ne
  have ha0_spec := Nat.find_spec hT_ne
  have ha0_pos : 0 < a0 := ha0_spec.1
  have ha0_mem : ((a0 : ℤ) : 𝓞 (KD D)) ∈ (I : Ideal (𝓞 (KD D))) := ha0_spec.2
  have ha0_dvd : ∀ t : ℤ, (t : 𝓞 (KD D)) ∈ (I : Ideal (𝓞 (KD D))) → (a0 : ℤ) ∣ t := by
    intro t ht
    have hrem_mem : ((t % (a0 : ℤ) : ℤ) : 𝓞 (KD D)) ∈ (I : Ideal (𝓞 (KD D))) := by
      have hdiv : t % (a0 : ℤ) = t - (t / (a0 : ℤ)) * (a0 : ℤ) := by
        have := Int.mul_ediv_add_emod t (a0 : ℤ); linarith
      rw [hdiv]
      push_cast
      exact Ideal.sub_mem _ ht (Ideal.mul_mem_left _ _ ha0_mem)
    have hmod_nn : 0 ≤ t % (a0 : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : t % (a0 : ℤ) < (a0 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hmod0 : t % (a0 : ℤ) = 0 := by
      by_contra hne
      let e : ℕ := (t % (a0 : ℤ)).toNat
      have he_eq : (e : ℤ) = t % (a0 : ℤ) := Int.toNat_of_nonneg hmod_nn
      have he_pos : 0 < e := by omega
      have he_lt : e < a0 := by omega
      have hmin := Nat.find_min hT_ne he_lt
      apply hmin
      refine ⟨he_pos, ?_⟩
      rwa [he_eq]
    exact Int.dvd_of_emod_eq_zero hmod0
  have hd_dvd_a0 : (d : ℤ) ∣ (a0 : ℤ) := by
    have hmem : ((a0 : ℤ) : 𝓞 (KD D)) * omegaR D h3 ∈ (I : Ideal (𝓞 (KD D))) :=
      Ideal.mul_mem_right _ _ ha0_mem
    have := hd_dvd_c1 _ hmem
    have hc1 : c1 D hsq h3 (((a0 : ℤ) : 𝓞 (KD D)) * omegaR D h3) = (a0 : ℤ) := by
      simpa using c1_mk D hsq h3 0 (a0 : ℤ)
    rwa [hc1] at this
  have hd_dvd_r0 : (d : ℤ) ∣ r0 := by
    have hmem : β0 * omegaR D h3 ∈ (I : Ideal (𝓞 (KD D))) :=
      Ideal.mul_mem_right _ _ hr0_mem
    have h1 := hd_dvd_c1 _ hmem
    have hc1 : c1 D hsq h3 (β0 * omegaR D h3) = r0 + (d : ℤ) := by
      rw [c1_mul]
      have hβ0_c0 : c0 D hsq h3 β0 = r0 := by simpa [β0] using c0_mk D hsq h3 r0 (d : ℤ)
      have hβ0_c1 : c1 D hsq h3 β0 = (d : ℤ) := by simpa [β0] using c1_mk D hsq h3 r0 (d : ℤ)
      have hw_c0 : c0 D hsq h3 (omegaR D h3) = 0 := by simpa using c0_mk D hsq h3 0 1
      have hw_c1 : c1 D hsq h3 (omegaR D h3) = 1 := by simpa using c1_mk D hsq h3 0 1
      rw [hβ0_c0, hβ0_c1, hw_c0, hw_c1]; ring
    rw [hc1] at h1
    exact (dvd_add_left (dvd_refl (d : ℤ))).mp h1
  obtain ⟨a, ha_eq⟩ := hd_dvd_a0
  obtain ⟨r, hr_eq⟩ := hd_dvd_r0
  have ha_pos : 0 < a := by nlinarith
  let b : ℤ := 2 * r + 1
  have hβ0_eq : β0 = ((d : ℤ) : 𝓞 (KD D)) * betaF D h3 b := by
    dsimp [β0, b]; unfold betaF
    have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hdiv, hr_eq]; push_cast; ring
  have ha_dvd_norm : a ∣ normR D hsq h3 (betaF D h3 b) := by
    have hmem : β0 * conjR D hsq h3 (betaF D h3 b) ∈ (I : Ideal (𝓞 (KD D))) :=
      Ideal.mul_mem_right _ _ hr0_mem
    have hval : β0 * conjR D hsq h3 (betaF D h3 b) =
        (((d : ℤ) * normR D hsq h3 (betaF D h3 b) : ℤ) : 𝓞 (KD D)) := by
      rw [hβ0_eq, mul_assoc, mul_conjR]; push_cast; rfl
    rw [hval] at hmem
    have hdvd := ha0_dvd _ hmem
    rw [ha_eq] at hdvd
    exact (mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp hdvd
  obtain ⟨c, hc_eq⟩ := ha_dvd_norm
  have hdisc : b ^ 2 - 4 * a * c = -(D : ℤ) := by
    have hnb : normR D hsq h3 (betaF D h3 b) = r ^ 2 + r + kD D := by
      unfold normR betaF
      have hdiv : (b - 1) / 2 = r := by dsimp [b]; omega
      rw [hdiv, show (r : 𝓞 (KD D)) + omegaR D h3 =
          (r : 𝓞 (KD D)) + ((1 : ℤ) : 𝓞 (KD D)) * omegaR D h3 by simp]
      rw [c0_mk, c1_mk]; ring
    have hD := four_mul_kD D h3
    dsimp [b]
    nlinarith
  have hI_eq : Ideal.span {(1 : 𝓞 (KD D))} * (I : Ideal (𝓞 (KD D))) =
      Ideal.span {((d : ℤ) : 𝓞 (KD D))} * formIdeal D h3 a b := by
    rw [Ideal.span_singleton_one, Ideal.top_mul]
    ext z
    rw [mem_span_singleton_mul_iff]
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := hd_dvd_c1 z hz
      have hdiff_mem : z - (y : 𝓞 (KD D)) * β0 ∈ (I : Ideal (𝓞 (KD D))) :=
        Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hr0_mem)
      have hdiff_c1 : c1 D hsq h3 (z - (y : 𝓞 (KD D)) * β0) = 0 := by
        rw [c1_sub, c1_mul, c0_intCast, c1_intCast, zero_mul, zero_mul, add_zero, add_zero]
        have hβ0_c1 : c1 D hsq h3 β0 = (d : ℤ) := by simpa [β0] using c1_mk D hsq h3 r0 (d : ℤ)
        rw [hβ0_c1, hy]; ring
      let t := c0 D hsq h3 (z - (y : 𝓞 (KD D)) * β0)
      have hdiff_eq : z - (y : 𝓞 (KD D)) * β0 = (t : 𝓞 (KD D)) := by
        have hdec := ring_decomp D hsq h3 (z - (y : 𝓞 (KD D)) * β0)
        rw [hdiff_c1] at hdec
        simpa [t] using hdec
      rw [hdiff_eq] at hdiff_mem
      obtain ⟨x, hx⟩ := ha0_dvd t hdiff_mem
      refine ⟨(x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b,
        (mem_formIdeal_iff D hsq h3 hdisc _).mpr ⟨x, y, rfl⟩, ?_⟩
      have hz' : z = (t : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * β0 := by linear_combination hdiff_eq
      rw [hz', hx, ha_eq, hβ0_eq]
      push_cast; ring
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, y, rfl⟩ := (mem_formIdeal_iff D hsq h3 hdisc w).mp hw
      have heq : ((d : ℤ) : 𝓞 (KD D)) *
          ((x : 𝓞 (KD D)) * (a : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * betaF D h3 b) =
          (x : 𝓞 (KD D)) * ((a0 : ℤ) : 𝓞 (KD D)) + (y : 𝓞 (KD D)) * β0 := by
        rw [ha_eq, hβ0_eq]; push_cast; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha0_mem) (Ideal.mul_mem_left _ _ hr0_mem)
  have hmk_eq : ClassGroup.mk0 (formIdeal0 D h3 a b ha_pos) = ClassGroup.mk0 I := by
    symm
    exact ClassGroup.mk0_eq_mk0_iff.mpr
      ⟨1, ((d : ℤ) : 𝓞 (KD D)), one_ne_zero, Int.cast_ne_zero.mpr (by omega), hI_eq⟩
  obtain ⟨a', b', c', ha', hred', heq'⟩ :=
    exists_reduced_of_form D hsq h3 a.toNat a b c ha_pos rfl hdisc
  exact ⟨a', b', c', ha', hred', heq'.trans hmk_eq⟩

private theorem classNumber_eq_ncard_reduced (hsq : Squarefree D) (h3 : D % 4 = 3) :
    NumberField.classNumber (KD D) =
      {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D q.1 q.2.1 q.2.2}.ncard := by
  let S : Set (ℤ × ℤ × ℤ) := {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D q.1 q.2.1 q.2.2}
  have hDpos : 0 < D := by omega
  let Φ : S → ClassGroup (𝓞 (KD D)) := fun q =>
    ClassGroup.mk0 (formIdeal0 D h3 q.1.1 q.1.2.1 (isReducedForm_pos_a hDpos q.2))
  have hbij : Function.Bijective Φ := by
    constructor
    · intro ⟨⟨a₁, b₁, c₁⟩, h₁⟩ ⟨⟨a₂, b₂, c₂⟩, h₂⟩ heq
      have ⟨ha, hb, hc⟩ := phi_injective D hsq h3 h₁ h₂
        (isReducedForm_pos_a hDpos h₁) (isReducedForm_pos_a hDpos h₂) heq
      exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
    · intro C
      obtain ⟨a, b, c, ha, hred, heq⟩ := phi_surjective D hsq h3 C
      refine ⟨⟨(a, b, c), hred⟩, ?_⟩
      simpa [Φ] using heq
  let e : S ≃ ClassGroup (𝓞 (KD D)) := Equiv.ofBijective Φ hbij
  have hfin : Finite S := Finite.of_equiv (ClassGroup (𝓞 (KD D))) e.symm
  let _ : Fintype S := Fintype.ofFinite S
  rw [NumberField.classNumber, ← Fintype.card_congr e, ← Nat.card_eq_fintype_card, Set.ncard_def]
  exact (Nat.card_coe_set_eq S).symm

end InjectivityAndSurjectivity

end GaussClassNumber

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H2 := by
  intro D hsq h3 hf
  let _ : Fact (Irreducible (GaussClassNumber.minPolyD D)) := hf
  exact GaussClassNumber.classNumber_eq_ncard_reduced D hsq h3
