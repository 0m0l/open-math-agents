import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the cubic field case (no root of `g = X³ + A X + B` in `K = ℚ(T)`) of the
ramification step by the constant field `k` of `L = K[θ]/(g)` (the elements of `L` integral
over `ℚ`).  Since `[k(T) : K] = [k : ℚ]` divides `3`, either `k = ℚ` or `k` is cubic.
H1 (rational constants): a rational constant `q = e v²` with `e` a Gauss `p`-unit has even
`p`-adic valuation.  Proof idea: `q³ = N(e) N(v)²` with `N = N_{L/K}`, and `N(e)` is a Gauss
`p`-unit of `K` (norms of elements integral over `ℤ[T]` lie in `ℤ[T]`; Gauss lemma), so
`3 v_p(q)` is even.  No ramification bound is needed (`N₂ = 1`).
H2 (cubic constants): some constant is not rational, so `L = k(T)` and the integral closure
of `ℤ` in `L` is the ring of integers of `k`.
The file proves that the two cases give the cubic field case.  In the rational case the
integral closure part is explicit: `z = num(q) den(q) = ± p^(2k) w` with `p ∤ w`,
`a = (p^k)` and `d = w`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Rational constant field: a rational constant `q = e v²` with `e` a Gauss `p`-unit has
even `p`-adic valuation (norm to `K`: `q³ = N(e) N(v)²`, and `N(e)` is a Gauss `p`-unit). -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 →
      ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
        e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
        φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
        algebraMap ℚ (AdjoinRoot g) q = e * v ^ 2 →
        Even (padicValRat p q)

/-- Cubic constant field: some constant of `L` is not rational, so `L = k(T)` with `k` a
cubic number field and `O` its ring of integers. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ¬ (∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q) →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ c : AdjoinRoot g, IsIntegral ℚ c → IsUnit c →
        ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
          ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
            e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
            c = e * v ^ 2 →
            ∃ z u : AdjoinRoot g, c = z * u ^ 2 ∧
              ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
                (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (d : ℕ), ¬ p ∣ d ∧
                Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} *
                    Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 ∧
                Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} * a ^ 2 ≤
                    Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))}

/-- Integer step: a nonzero integer with even `p`-adic valuation is `± p^(2k) w`, `p ∤ w`. -/
lemma int_split (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0)
    (hev : Even (padicValInt p n)) :
    ∃ k w : ℕ, ¬ p ∣ w ∧ n.natAbs = p ^ (2 * k) * w := by
  have := Fact.mk hp
  have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  obtain ⟨j, w, hw, hjw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn' p hp.ne_one
  have hv : padicValInt p n = j := by
    rw [padicValInt, hjw, padicValNat.mul (pow_ne_zero _ hp.ne_zero)
      (by rintro rfl; apply hn'; rw [hjw, mul_zero]), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hw, add_zero]
  rw [hv] at hev
  obtain ⟨k, hk⟩ := hev
  exact ⟨k, w, hw, by rw [hjw, hk, two_mul]⟩

lemma ideal_step {O : Type*} [CommRing O] (p : ℕ) (n : ℤ) (k w : ℕ)
    (hnw : n.natAbs = p ^ (2 * k) * w) :
    Ideal.span {(w : O)} * Ideal.span {(n : O)} ≤ (Ideal.span {((p : O) ^ k)}) ^ 2 ∧
      Ideal.span {(w : O)} * (Ideal.span {((p : O) ^ k)}) ^ 2 ≤ Ideal.span {(n : O)} := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]
  constructor
  · apply Ideal.span_singleton_le_span_singleton.mpr
    have h1 : ((p : ℤ) ^ k) ^ 2 ∣ (w : ℤ) * n := by
      apply Dvd.dvd.mul_left
      rw [← Int.natAbs_dvd_natAbs, hnw]
      simp only [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
      rw [mul_comm k 2]
      exact dvd_mul_right _ _
    have := map_dvd (Int.castRingHom O) h1
    rw [map_mul, map_pow, map_pow, map_natCast, map_natCast] at this
    exact this
  · apply Ideal.span_singleton_le_span_singleton.mpr
    have h1 : n ∣ (w : ℤ) * ((p : ℤ) ^ k) ^ 2 := by
      rw [← Int.natAbs_dvd_natAbs, hnw]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
      rw [mul_comm k 2, mul_comm]
    have := map_dvd (Int.castRingHom O) h1
    rw [map_mul, map_pow, map_pow, map_natCast, map_natCast] at this
    exact this

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 P hP g h0 φ
  by_cases hk : ∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q
  · refine ⟨1, one_pos, ?_⟩
    intro c hc hcu p hp _ e e' v b hee hb hi hi' hcv
    obtain ⟨q, rfl⟩ := hk c hc
    have hdeg : g.degree = 3 := by
      show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).degree = 3
      compute_degree!
    letI : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by rw [hdeg]; norm_num)
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcu
      exact not_isUnit_zero hcu
    have hev : Even (padicValRat p q) := h1 P hP p hp q hq0 e e' v b hee hb hi hi' hcv
    have := Fact.mk hp
    have key : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    set n : ℤ := q.num * q.den with hn
    have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
    have hn0 : n ≠ 0 := mul_ne_zero hnum (by exact_mod_cast q.den_nz)
    have hvn : (padicValInt p n : ℤ) = padicValRat p q + 2 * padicValNat p q.den := by
      have h := padicValRat.mul (p := p) (q := q) (r := (q.den : ℚ) ^ 2) hq0 (pow_ne_zero _ hden)
      have hqn : q * (q.den : ℚ) ^ 2 = (n : ℚ) := by
        rw [hn]; push_cast; rw [key]; ring
      rw [hqn, padicValRat.pow, padicValRat.of_int, padicValRat.of_nat] at h
      push_cast at h
      rw [padicValRat.of_nat] at h
      exact h
    have hev' : Even (padicValInt p n) := by
      have : Even ((padicValInt p n : ℕ) : ℤ) := by
        rw [hvn]; exact hev.add (even_two_mul _)
      exact (Int.even_coe_nat _).mp this
    obtain ⟨k, w, hw, hnw⟩ := int_split p hp n hn0 hev'
    have hzO : ((n : ℤ) : AdjoinRoot g) ∈ integralClosure ℤ (AdjoinRoot g) :=
      intCast_mem _ n
    refine ⟨(n : AdjoinRoot g), algebraMap ℚ (AdjoinRoot g) (1 / (q.den : ℚ)), ?_, hzO,
      Ideal.span {((p : integralClosure ℤ (AdjoinRoot g)) ^ k)}, w, hw, ?_⟩
    · have hq' : q = (n : ℚ) * (1 / (q.den : ℚ)) ^ 2 := by
        rw [hn, Int.cast_mul, Int.cast_natCast, key]
        field_simp
      conv_lhs => rw [hq']
      rw [map_mul, map_pow, map_intCast]
    · have heq : (⟨(n : AdjoinRoot g), hzO⟩ : integralClosure ℤ (AdjoinRoot g)) =
          ((n : ℤ) : integralClosure ℤ (AdjoinRoot g)) := Subtype.ext (by simp)
      rw [heq]
      exact ideal_step p n k w hnw
  · exact h2 P hP h0 hk

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
