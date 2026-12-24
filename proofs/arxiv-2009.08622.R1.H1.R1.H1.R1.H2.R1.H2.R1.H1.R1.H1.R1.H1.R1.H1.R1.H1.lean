import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Polynomial

theorem rep (z : RatFunc ℚ) : ∃ a b : ℤ[X], b ≠ 0 ∧
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) b * z =
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) a := by
  obtain ⟨n1, hn1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.num
  obtain ⟨n2, hn2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.denom
  set A1 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.num
  set B1 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.denom
  have hn1' : n1 ≠ 0 := nonZeroDivisors.ne_zero hn1
  have hn2' : n2 ≠ 0 := nonZeroDivisors.ne_zero hn2
  rw [algebraMap_int_eq] at h1 h2
  have hA : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) A1
      = (n1 : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) z.num := by
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    rw [h1, map_zsmul, zsmul_eq_mul]
  have hB : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) B1
      = (n2 : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) z.denom := by
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    rw [h2, map_zsmul, zsmul_eq_mul]
  have hden : algebraMap ℚ[X] (RatFunc ℚ) z.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr (RatFunc.denom_ne_zero z)
  have hB1 : B1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at h2
    rcases smul_eq_zero.mp h2.symm with h | h
    · exact hn2' h
    · exact RatFunc.denom_ne_zero z h
  have hz := RatFunc.num_div_denom z
  refine ⟨(n2 : ℤ[X]) * A1, (n1 : ℤ[X]) * B1, mul_ne_zero (Int.cast_ne_zero.mpr hn1') hB1, ?_⟩
  rw [map_mul, map_mul, map_intCast, map_intCast, hA, hB]
  generalize algebraMap ℚ[X] (RatFunc ℚ) z.num = N at hz ⊢
  generalize algebraMap ℚ[X] (RatFunc ℚ) z.denom = D at hz hden ⊢
  subst hz
  field_simp

theorem split (p : ℕ) (hp : p.Prime) (f : ℤ[X]) (hf : f ≠ 0) : ∃ (i : ℕ) (f0 : ℤ[X]),
    f0.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ f = (p : ℤ[X]) ^ i * f0 := by
  have hnu : ¬ IsUnit (p : ℤ[X]) := by
    rw [← Polynomial.C_eq_natCast, Polynomial.isUnit_C, Int.isUnit_iff]
    have := hp.two_le
    omega
  obtain ⟨n, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor' hf hnu
  refine ⟨n, a, ?_, rfl⟩
  intro h0
  apply ha
  rw [← Polynomial.C_eq_natCast, Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have := congrArg (fun q => q.coeff i) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this

theorem nf (p : ℕ) (hp : p.Prime) (z : RatFunc ℚ) :
    (∃ a b : ℤ[X], b.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) b * z =
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) a) ∨
    (∃ (k : ℕ) (a b : ℤ[X]), 1 ≤ k ∧ a.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      b.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
        ((p : ℤ[X]) ^ k * b) * z =
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) a) := by
  set ψ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hψ
  have hψinj : Function.Injective ψ := by
    intro a b hab
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) =
        algebraMap ℚ[X] (RatFunc ℚ) (b.map (Int.castRingHom ℚ)) := hab
    exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h1)
  have hp0 : (p : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq : ψ (p : ℤ[X]) ≠ 0 := fun h => hp0 (hψinj (by rw [h, map_zero]))
  obtain ⟨a, b, hb, h⟩ := rep z
  rw [← hψ] at h
  obtain ⟨j, b0, hb0, rfl⟩ := split p hp b hb
  by_cases ha : a = 0
  · left
    refine ⟨0, b0, hb0, ?_⟩
    rw [ha, map_zero, map_mul, map_pow, mul_assoc] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hq)
  · obtain ⟨i, a0, ha0, rfl⟩ := split p hp a ha
    rw [map_mul, map_mul, map_pow, map_pow] at h
    by_cases hij : j ≤ i
    · left
      obtain ⟨r, rfl⟩ : ∃ r, i = j + r := ⟨i - j, by omega⟩
      refine ⟨(p : ℤ[X]) ^ r * a0, b0, hb0, ?_⟩
      rw [map_mul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero j hq)
      rw [pow_add] at h
      linear_combination h
    · right
      obtain ⟨r, rfl⟩ : ∃ r, j = i + (r + 1) := ⟨j - i - 1, by omega⟩
      refine ⟨r + 1, a0, b0, by omega, ha0, hb0, ?_⟩
      rw [map_mul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero i hq)
      rw [pow_add] at h
      linear_combination h

theorem modp_contra (p : ℕ) (u π r : ℤ[X]) (hπ : π.map (Int.castRingHom (ZMod p)) = 0)
    (hu : u.map (Int.castRingHom (ZMod p)) ≠ 0) (h : u = π * r) : False := by
  apply hu
  rw [h, Polynomial.map_mul, hπ, zero_mul]

theorem map_p_pow (p k : ℕ) (hk : 1 ≤ k) :
    ((p : ℤ[X]) ^ k).map (Int.castRingHom (ZMod p)) = 0 := by
  rw [Polynomial.map_pow, Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ZMod.natCast_self,
    Polynomial.C_0, zero_pow (by omega)]

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Polynomial
open OMA.S_arxiv_2009_08622

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro P hP
  dsimp only
  intro x y hxy hy p hp
  have : Fact p.Prime := ⟨hp⟩
  have hnx := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.nf p hp x
  have hny := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.nf p hp y
  set ψ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hψ
  have hψinj : Function.Injective ψ := by
    intro a b hab
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) =
        algebraMap ℚ[X] (RatFunc ℚ) (b.map (Int.castRingHom ℚ)) := hab
    exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h1)
  have he := (WeierstrassCurve.Affine.equation_iff x y).mp hxy.1
  have ha1 : (genericCurve P).a₁ = 0 := rfl
  have ha2 : (genericCurve P).a₂ = 0 := rfl
  have ha3 : (genericCurve P).a₃ = 0 := rfl
  have ha4 : (genericCurve P).a₄ = ψ P.1 := rfl
  have ha6 : (genericCurve P).a₆ = ψ P.2 := rfl
  rw [ha1, ha2, ha3, ha4, ha6] at he
  have he' : y ^ 2 = x ^ 3 + ψ P.1 * x + ψ P.2 := by linear_combination he
  have hp0 : (p : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hρp : (p : ℤ[X]).map (Int.castRingHom (ZMod p)) = 0 := by
    have := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.map_p_pow p 1 le_rfl
    rwa [pow_one] at this
  rcases hnx with ⟨a, b, hb, hx⟩ | ⟨k, a, b, hk, ha, hb, hx⟩ <;>
  rcases hny with ⟨c, e, hee, hy'⟩ | ⟨j, c, e, hj, hc, hee, hy'⟩
  · -- both integral
    refine ⟨0, a * e, c * b, b * e, ?_, ?_, ?_, Or.inl rfl⟩
    · rw [Polynomial.map_mul]; exact mul_ne_zero hb hee
    · simp only [pow_zero, one_pow, one_mul, map_mul]
      linear_combination (ψ e) * hx
    · simp only [pow_zero, one_pow, one_mul, map_mul]
      linear_combination (ψ b) * hy'
  · -- x integral, y has a pole: impossible
    exfalso
    simp only [map_mul, map_pow, map_natCast] at hx hy'
    have hid : c ^ 2 * b ^ 3 = (p : ℤ[X]) ^ j *
        ((p : ℤ[X]) ^ j * (e ^ 2 * (a ^ 3 + P.1 * a * b ^ 2 + P.2 * b ^ 3))) := by
      apply hψinj
      simp only [map_mul, map_pow, map_add, map_natCast]
      rw [← hx, ← hy']
      linear_combination ((p : RatFunc ℚ) ^ j) ^ 2 * ψ e ^ 2 * ψ b ^ 3 * he'
    refine OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.modp_contra
      p _ _ _ (OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.map_p_pow
        p j hj) ?_ hid
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hb)
  · -- x has a pole, y integral: impossible
    exfalso
    simp only [map_mul, map_pow, map_natCast] at hx hy'
    have hid : e ^ 2 * a ^ 3 = (p : ℤ[X]) ^ k *
        (((p : ℤ[X]) ^ k) ^ 2 * b ^ 3 * c ^ 2 - e ^ 2 *
          (P.1 * a * (p : ℤ[X]) ^ k * b ^ 2 + P.2 * ((p : ℤ[X]) ^ k) ^ 2 * b ^ 3)) := by
      apply hψinj
      simp only [map_mul, map_pow, map_add, map_sub, map_natCast]
      rw [← hx, ← hy']
      linear_combination (-(ψ e ^ 2 * ((p : RatFunc ℚ) ^ k) ^ 3 * ψ b ^ 3)) * he'
    refine OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.modp_contra
      p _ _ _ (OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.map_p_pow
        p k hk) ?_ hid
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    exact mul_ne_zero (pow_ne_zero _ hee) (pow_ne_zero _ ha)
  · -- both poles
    simp only [map_mul, map_pow, map_natCast] at hx hy'
    have hid : ((p : ℤ[X]) ^ k) ^ 3 * (b ^ 3 * c ^ 2) = ((p : ℤ[X]) ^ j) ^ 2 *
        (e ^ 2 * (a ^ 3 + P.1 * a * ((p : ℤ[X]) ^ k) ^ 2 * b ^ 2 +
          P.2 * ((p : ℤ[X]) ^ k) ^ 3 * b ^ 3)) := by
      apply hψinj
      simp only [map_mul, map_pow, map_add, map_natCast]
      rw [← hx, ← hy']
      linear_combination ((p : RatFunc ℚ) ^ k) ^ 3 * ψ b ^ 3 * ((p : RatFunc ℚ) ^ j) ^ 2 *
        ψ e ^ 2 * he'
    rcases lt_trichotomy (3 * k) (2 * j) with hlt | heq | hgt
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, 2 * j = 3 * k + (r + 1) := ⟨2 * j - 3 * k - 1, by omega⟩
      have hpow : ((p : ℤ[X]) ^ j) ^ 2 = ((p : ℤ[X]) ^ k) ^ 3 * (p : ℤ[X]) ^ (r + 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      have key : ((p : ℤ[X]) ^ k) ^ 3 * (b ^ 3 * c ^ 2) = ((p : ℤ[X]) ^ k) ^ 3 *
          ((p : ℤ[X]) ^ (r + 1) * (e ^ 2 * (a ^ 3 + P.1 * a * ((p : ℤ[X]) ^ k) ^ 2 * b ^ 2 +
          P.2 * ((p : ℤ[X]) ^ k) ^ 3 * b ^ 3))) := by
        linear_combination hid + (e ^ 2 * (a ^ 3 + P.1 * a * ((p : ℤ[X]) ^ k) ^ 2 * b ^ 2 +
          P.2 * ((p : ℤ[X]) ^ k) ^ 3 * b ^ 3)) * hpow
      have key' := mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero k hp0)) key
      refine OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.modp_contra
        p _ _ _ (OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.map_p_pow
          p (r + 1) (by omega)) ?_ key'
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
      exact mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hc)
    · -- 3k = 2j: the normal form with m = k / 2
      obtain ⟨m, rfl, rfl⟩ : ∃ m, k = 2 * m ∧ j = 3 * m := ⟨k / 2, by omega, by omega⟩
      refine ⟨m, a * e, c * b, b * e, ?_, ?_, ?_, Or.inr ?_⟩
      · rw [Polynomial.map_mul]; exact mul_ne_zero hb hee
      · rw [map_mul, map_mul, ← hx, pow_mul, ← pow_mul, mul_comm m 2, pow_mul]
        ring
      · rw [map_mul, map_mul, ← hy', ← pow_mul, mul_comm m 3, pow_mul]
        ring
      · rw [Polynomial.map_mul]; exact mul_ne_zero ha hee
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, 3 * k = 2 * j + (r + 1) := ⟨3 * k - 2 * j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hpow : ((p : ℤ[X]) ^ (k' + 1)) ^ 3 = ((p : ℤ[X]) ^ j) ^ 2 * (p : ℤ[X]) ^ (r + 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      have key : ((p : ℤ[X]) ^ j) ^ 2 * ((p : ℤ[X]) ^ (r + 1) * (b ^ 3 * c ^ 2)) =
          ((p : ℤ[X]) ^ j) ^ 2 * (e ^ 2 * (a ^ 3 + P.1 * a * ((p : ℤ[X]) ^ (k' + 1)) ^ 2 * b ^ 2 +
          P.2 * ((p : ℤ[X]) ^ (k' + 1)) ^ 3 * b ^ 3)) := by
        linear_combination hid - (b ^ 3 * c ^ 2) * hpow
      have key' := mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero j hp0)) key
      have hfin : e ^ 2 * a ^ 3 = (p : ℤ[X]) * ((p : ℤ[X]) ^ r * (b ^ 3 * c ^ 2) - e ^ 2 *
          (P.1 * a * (p : ℤ[X]) ^ k' * (p : ℤ[X]) ^ (k' + 1) * b ^ 2 +
            P.2 * (p : ℤ[X]) ^ k' * ((p : ℤ[X]) ^ (k' + 1)) ^ 2 * b ^ 3)) := by
        rw [pow_succ] at key' ⊢
        linear_combination -key'
      refine OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.modp_contra
        p _ _ _ hρp ?_ hfin
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
      exact mul_ne_zero (pow_ne_zero _ hee) (pow_ne_zero _ ha)
