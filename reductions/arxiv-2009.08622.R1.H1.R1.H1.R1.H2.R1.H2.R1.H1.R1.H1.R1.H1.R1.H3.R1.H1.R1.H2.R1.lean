import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the one root case (`g = X³ + A X + B` has exactly one root in `K = ℚ(T)`, so
`L = K[θ]/(g) ≅ K × M` with `M` a quadratic extension of `K`) of the ramification step by
the constant field `k` of `M`.
H1 (rational constants): `L` has a nontrivial idempotent `ε` (the projection to the factor
`K`).  A constant `q₁ ε + q₂ (1 - ε)` with `q₁, q₂ ∈ ℚ` that is `e v²` with `e` a Gauss
`p`-unit has `v_p(q₁)` and `v_p(q₂)` even, for `p` prime to a bound `N₂` (the Gauss place
`p` is unramified in `M`).  Proof idea: compare valuations in each factor.
H2 (quadratic constants): the constants of `L` are not all of the form `q₁ ε + q₂ (1 - ε)`,
so the constant field of `M` is a quadratic number field.
The file proves that the two cases give the one root case.  In the rational case the
integral closure part is explicit: with `num(qᵢ) den(qᵢ) = p^(2kᵢ) mᵢ` and `p ∤ mᵢ`,
take `z = n₁ ε + n₂ (1 - ε)`, `a = (p^k₁ ε + p^k₂ (1 - ε))` and `d = |m₁ m₂|`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Rational constants: a constant `q₁ ε + q₂ (1 - ε)` on a nontrivial idempotent `ε`
that is `e v²` with `e` a Gauss `p`-unit has even `p`-adic valuations, for `p ∤ N₂`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
        ∀ ε : AdjoinRoot g, ε * ε = ε → ε ≠ 0 → ε ≠ 1 →
          ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
            ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
              e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
              φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
              algebraMap ℚ (AdjoinRoot g) q₁ * ε + algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε) =
                e * v ^ 2 →
              Even (padicValRat p q₁) ∧ Even (padicValRat p q₂)

/-- Quadratic constants: the constants of `L` are not all `q₁ ε + q₂ (1 - ε)` for one
nontrivial idempotent `ε`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ¬ (∃ ε : AdjoinRoot g, ε * ε = ε ∧ ε ≠ 0 ∧ ε ≠ 1 ∧
        ∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q₁ q₂ : ℚ,
          c = algebraMap ℚ (AdjoinRoot g) q₁ * ε + algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε)) →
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

/-- Products on an idempotent are computed coordinatewise. -/
lemma idem_mul {R : Type*} [CommRing R] (E : R) (hE : E * E = E) (a b a' b' : R) :
    (a * E + b * (1 - E)) * (a' * E + b' * (1 - E)) = (a * a') * E + (b * b') * (1 - E) := by
  linear_combination (a * a' - a * b' - b * a' + b * b') * hE

lemma idem_sq {R : Type*} [CommRing R] (E : R) (hE : E * E = E) (a b x y : R) :
    a * x ^ 2 * E + b * y ^ 2 * (1 - E) = (a * E + b * (1 - E)) * (x * E + y * (1 - E)) ^ 2 := by
  rw [pow_two (x * E + y * (1 - E)), idem_mul E hE, idem_mul E hE]
  ring

lemma ideal_idem {R : Type*} [CommRing R] (E : R) (hE : E * E = E) (A B M₁ M₂ D T : R)
    (hD : D = M₁ * M₂ * T) :
    Ideal.span {D} * Ideal.span {(A ^ 2 * M₁) * E + (B ^ 2 * M₂) * (1 - E)} ≤
        (Ideal.span {A * E + B * (1 - E)}) ^ 2 ∧
      Ideal.span {D} * (Ideal.span {A * E + B * (1 - E)}) ^ 2 ≤
        Ideal.span {(A ^ 2 * M₁) * E + (B ^ 2 * M₂) * (1 - E)} := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]
  constructor
  · apply Ideal.span_singleton_le_span_singleton.mpr
    refine ⟨D * M₁ * E + D * M₂ * (1 - E), ?_⟩
    rw [pow_two (A * E + B * (1 - E)), idem_mul E hE, idem_mul E hE]
    ring
  · apply Ideal.span_singleton_le_span_singleton.mpr
    refine ⟨M₂ * T * E + M₁ * T * (1 - E), ?_⟩
    rw [pow_two (A * E + B * (1 - E)), idem_mul E hE, idem_mul E hE, hD]
    ring

/-- A nonzero rational with even `p`-adic valuation is `p^(2k) m s²` with `p ∤ m`. -/
lemma rat_split (p : ℕ) (hp : p.Prime) (q : ℚ) (hq0 : q ≠ 0) (hev : Even (padicValRat p q)) :
    ∃ (k : ℕ) (m : ℤ) (s : ℚ), ¬ p ∣ m.natAbs ∧ q = (((p : ℤ) ^ (2 * k) * m : ℤ) : ℚ) * s ^ 2 := by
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
  have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  obtain ⟨j, w, hw, hjw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn' p hp.ne_one
  have hv : padicValInt p n = j := by
    rw [padicValInt, hjw, padicValNat.mul (pow_ne_zero _ hp.ne_zero)
      (by rintro rfl; apply hn'; rw [hjw, mul_zero]), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hw, add_zero]
  rw [hv] at hev'
  obtain ⟨k, hk⟩ := hev'
  have hdvd : ((p : ℤ) ^ (2 * k)) ∣ n := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, hjw, hk, ← two_mul]
    exact dvd_mul_right _ _
  obtain ⟨m, hm⟩ := hdvd
  have hmw : m.natAbs = w := by
    have h1 : n.natAbs = p ^ (2 * k) * m.natAbs := by
      rw [hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hjw, hk, ← two_mul] at h1
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1).symm
  refine ⟨k, m, 1 / (q.den : ℚ), by rw [hmw]; exact hw, ?_⟩
  rw [← hm, hn, Int.cast_mul, Int.cast_natCast, key]
  field_simp

lemma idem_integral {L : Type*} [CommRing L] [Algebra ℤ L] (ε : L) (hε : ε * ε = ε) :
    ε ∈ integralClosure ℤ L := by
  refine ⟨X ^ 2 - X, ?_, ?_⟩
  · have : (X ^ 2 - X : ℤ[X]) = X ^ (1 + 1) - X := rfl
    rw [this]
    exact monic_X_pow_sub (by
      rw [degree_X]
      first
        | exact WithBot.coe_lt_coe.mpr (by norm_num)
        | norm_num
        | decide)
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_X]
    linear_combination hε

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 P hP g hcard φ
  by_cases hk : ∃ ε : AdjoinRoot g, ε * ε = ε ∧ ε ≠ 0 ∧ ε ≠ 1 ∧
      ∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q₁ q₂ : ℚ,
        c = algebraMap ℚ (AdjoinRoot g) q₁ * ε + algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε)
  · obtain ⟨N₂, hN, hpar⟩ := h1 P hP hcard
    obtain ⟨ε, hε, hε0, hε1, hrep⟩ := hk
    refine ⟨N₂, hN, ?_⟩
    intro c hc hcu p hp hpN e e' v b hee hb hi hi' hcv
    obtain ⟨q₁, q₂, rfl⟩ := hrep c hc
    have hq₁ : q₁ ≠ 0 := by
      rintro rfl
      apply hε0
      have h : (algebraMap ℚ (AdjoinRoot g) (0 : ℚ) * ε +
          algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε)) * ε = 0 := by
        rw [map_zero]
        linear_combination (-(algebraMap ℚ (AdjoinRoot g) q₂)) * hε
      exact (hcu.mul_right_eq_zero).mp h
    have hq₂ : q₂ ≠ 0 := by
      rintro rfl
      apply hε1
      have h : (algebraMap ℚ (AdjoinRoot g) q₁ * ε +
          algebraMap ℚ (AdjoinRoot g) (0 : ℚ) * (1 - ε)) * (1 - ε) = 0 := by
        rw [map_zero]
        linear_combination (-(algebraMap ℚ (AdjoinRoot g) q₁)) * hε
      exact (sub_eq_zero.mp ((hcu.mul_right_eq_zero).mp h)).symm
    obtain ⟨hev₁, hev₂⟩ := hpar p hp hpN ε hε hε0 hε1 q₁ q₂ hq₁ hq₂ e e' v b hee hb hi hi' hcv
    obtain ⟨k₁, m₁, s₁, hm₁, hs₁⟩ := rat_split p hp q₁ hq₁ hev₁
    obtain ⟨k₂, m₂, s₂, hm₂, hs₂⟩ := rat_split p hp q₂ hq₂ hev₂
    have hεO := idem_integral ε hε
    set z : AdjoinRoot g := (((p : ℤ) ^ (2 * k₁) * m₁ : ℤ) : AdjoinRoot g) * ε +
      (((p : ℤ) ^ (2 * k₂) * m₂ : ℤ) : AdjoinRoot g) * (1 - ε) with hzdef
    have hz : z ∈ integralClosure ℤ (AdjoinRoot g) :=
      add_mem (mul_mem (intCast_mem _ _) hεO)
        (mul_mem (intCast_mem _ _) (sub_mem (one_mem _) hεO))
    set E : integralClosure ℤ (AdjoinRoot g) := ⟨ε, hεO⟩ with hEdef
    have hE : E * E = E := Subtype.ext hε
    obtain ⟨t, ht⟩ : m₁ * m₂ ∣ ((m₁ * m₂).natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have hD : (((m₁ * m₂).natAbs : ℕ) : integralClosure ℤ (AdjoinRoot g)) =
        (m₁ : integralClosure ℤ (AdjoinRoot g)) * (m₂ : integralClosure ℤ (AdjoinRoot g)) *
          (t : integralClosure ℤ (AdjoinRoot g)) := by
      rw [← Int.cast_natCast, ht]
      push_cast
      ring
    have hzE : (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) =
        (((p : integralClosure ℤ (AdjoinRoot g)) ^ k₁) ^ 2 *
            (m₁ : integralClosure ℤ (AdjoinRoot g))) * E +
          (((p : integralClosure ℤ (AdjoinRoot g)) ^ k₂) ^ 2 *
            (m₂ : integralClosure ℤ (AdjoinRoot g))) * (1 - E) := by
      apply Subtype.ext
      show z = _
      rw [hzdef, hEdef]
      push_cast
      ring
    refine ⟨z, algebraMap ℚ (AdjoinRoot g) s₁ * ε + algebraMap ℚ (AdjoinRoot g) s₂ * (1 - ε),
      ?_, hz, Ideal.span {(p : integralClosure ℤ (AdjoinRoot g)) ^ k₁ * E +
        (p : integralClosure ℤ (AdjoinRoot g)) ^ k₂ * (1 - E)}, (m₁ * m₂).natAbs, ?_, ?_⟩
    · rw [hzdef, ← idem_sq ε hε, hs₁, hs₂, map_mul, map_mul, map_pow, map_pow, map_intCast,
        map_intCast]
    · rw [Int.natAbs_mul]
      intro hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
      · exact hm₁ h
      · exact hm₂ h
    · rw [hzE]
      exact ideal_idem E hE _ _ _ _ _ _ hD
  · exact h2 P hP hcard hk

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
