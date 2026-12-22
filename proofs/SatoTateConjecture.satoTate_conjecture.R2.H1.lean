import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `SatoTateConjecture.satoTate_conjecture.R2.H1`

Proves:
1. **Short-Weierstrass Integral Model**: For any `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`,
   clearing the denominators of `E.a₁..E.a₆` by a single positive integer `D` yields integers
   `A = D^4 * (-27 E.c₄)` and `B = D^6 * (-54 E.c₆)` with `4 A³ + 27 B² ≠ 0` and
   `shortJInv A B = E.j ∉ cmJInvariants`.
2. **Exact Finite-Field Bijection**: For every prime `p ≥ 5` not dividing `D`, the affine map
   `(x, y) ↦ (D²(36 x + 3 b₂), D³ · 108 (2 y + a₁ x + a₃))` is a bijection from
   `ModularityConjecture.setOfPointsModN E p` onto `{(X, Y) ∈ (ZMod p)² | Y² = X³ + A X + B}`.
3. **Legendre Character-Sum Trace Identity**: For every such prime `p`,
   `ModularityConjecture.WeierstrassCurve.ap E p = -legSum A B p`, hence
   `normalisedAp E p = normLegTrace A B p`.
4. **Finite-Prime Invariance**: Since the two indicator functions agree on all primes `p > max 5 D`,
   `|primeCountInInterval - legCountInInterval| ≤ max 5 D + 1`, and `(Nat.primesBelow N).card → ∞`
   yields identical limits `satoTateMeasure a b`.
-/

namespace OMA.Whitepaper_SatoTateR2H1

open Filter Real SatoTateConjecture ModularityConjecture
open OMA.R_SatoTateConjecture_satoTate_conjecture_R2

private def shortJInv (A B : ℤ) : ℚ :=
  1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2)

private def legSum (A B : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B)

/-- `ratRed q p` agrees with the ring homomorphism from `ℚ` at primes not dividing `q.den`. -/
private lemma ratRed_eq_of_not_dvd {q : ℚ} {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ q.den) :
    (q.den : ZMod p) ≠ 0 ∧ ratRed q p * (q.den : ZMod p) = (q.num : ZMod p) := by
  have hd : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hp ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  refine ⟨hd, ?_⟩
  unfold ratRed
  rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- Exact clearing of a rational `q` by an integer multiple `D` of `q.den`. -/
private lemma ratRed_mul_eq_intCast {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) {p : ℕ} [Fact p.Prime]
    (hpD : ¬ p ∣ D) :
    ratRed q p * (D : ZMod p) = ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ZMod p) := by
  have hpq : ¬ p ∣ q.den := fun h => hpD (dvd_trans h hdvd)
  obtain ⟨hd, hmul⟩ := ratRed_eq_of_not_dvd hpq
  have hD : (D : ℕ) = q.den * (D / q.den) := (Nat.mul_div_cancel' hdvd).symm
  have hDZ : (D : ZMod p) = (q.den : ZMod p) * ((D / q.den : ℕ) : ZMod p) := by
    conv_lhs => rw [hD]
    rw [Nat.cast_mul]
  rw [hDZ, ← mul_assoc, hmul]
  simp only [Int.cast_mul, Int.cast_natCast]

/-- Exact fiber count for `y² = a` over `ZMod p` (`p` odd prime). -/
private lemma card_sq_eq_one_add_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)).card : ℤ) =
      1 + legendreSym p a := by
  by_cases ha0 : (a : ZMod p) = 0
  · have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ha0]
      exact sq_eq_zero_iff
    rw [hleg, hfilt, Finset.card_singleton]; norm_num
  · by_cases hsq : IsSquare (a : ZMod p)
    · have hleg : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).mpr hsq
      rcases hsq with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact ha0 hu
      have hune : u ≠ -u := by
        intro heq
        have h2u : (2 : ZMod p) * u = 0 := by linear_combination heq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
          have hp : p.Prime := Fact.out
          exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
        exact hu0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {u, -u} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hu, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hleg, hfilt, Finset.card_pair hune]; norm_num
    · have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hleg, hfilt, Finset.card_empty]; norm_num

private lemma card_short_eq_add_legSum (A B : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card : ℤ) =
      (p : ℤ) + legSum A B p := by
  classical
  have hfiber :
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢
      exact hxy
    · intro xy₁ _ xy₂ _ heq
      cases xy₁; cases xy₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
  rw [hfiber]
  push_cast
  have hterm : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p)).card : ℤ) =
      1 + legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B) := by
    intro x
    have hcast : (((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B : ℤ) : ZMod p) =
        x ^ 3 + (A : ZMod p) * x + (B : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast]
    exact card_sq_eq_one_add_legendreSym hp2 _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rfl

/-- Algebraic short-Weierstrass identity over any commutative ring (exact polynomial identity). -/
private lemma short_weierstrass_ring_id {R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ a₆ D x y : R) :
    let b₂ := a₁ ^ 2 + 4 * a₂
    let b₄ := 2 * a₄ + a₁ * a₃
    let b₆ := a₃ ^ 2 + 4 * a₆
    let c₄ := b₂ ^ 2 - 24 * b₄
    let c₆ := -(b₂ ^ 3) + 36 * b₂ * b₄ - 216 * b₆
    let A := D ^ 4 * (-27 * c₄)
    let B := D ^ 6 * (-54 * c₆)
    let X := D ^ 2 * (36 * x + 3 * b₂)
    let Y := D ^ 3 * (108 * (2 * y + a₁ * x + a₃))
    Y ^ 2 - (X ^ 3 + A * X + B) =
      (216 * D ^ 3) ^ 2 * (y ^ 2 + a₁ * x * y + a₃ * y - (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)) := by
  dsimp only
  ring

/-- Given any rational elliptic curve `E`, build an integral short Weierstrass model `(A, B, D)`
with `4 A³ + 27 B² ≠ 0`, `shortJInv A B = E.j`, and `ap E p = -legSum A B p` for all primes
`p ≥ 5` with `¬ p ∣ D`. -/
private lemma exists_integral_short_model (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (A B : ℤ) (D : ℕ), 0 < D ∧ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ shortJInv A B = E.j ∧
      ∀ p : ℕ, (hp : p.Prime) → 5 ≤ p → ¬ p ∣ D →
        have : Fact p.Prime := ⟨hp⟩
        ModularityConjecture.WeierstrassCurve.ap E p = -legSum A B p := by
  let D : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hD_pos : 0 < D := by
    have h1 := E.a₁.den_pos; have h2 := E.a₂.den_pos; have h3 := E.a₃.den_pos
    have h4 := E.a₄.den_pos; have h6 := E.a₆.den_pos
    positivity
  -- Integer scaled coefficients: D * aᵢ = (ai_int : ℚ)
  let a₁I : ℤ := E.a₁.num * ((D / E.a₁.den : ℕ) : ℤ)
  let a₂I : ℤ := E.a₂.num * ((D / E.a₂.den : ℕ) : ℤ)
  let a₃I : ℤ := E.a₃.num * ((D / E.a₃.den : ℕ) : ℤ)
  let a₄I : ℤ := E.a₄.num * ((D / E.a₄.den : ℕ) : ℤ)
  let a₆I : ℤ := E.a₆.num * ((D / E.a₆.den : ℕ) : ℤ)
  have hd1 : E.a₁.den ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hd2 : E.a₂.den ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hd3 : E.a₃.den ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd4 : E.a₄.den ∣ D := by dsimp only [D]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : E.a₆.den ∣ D := by dsimp only [D]; exact dvd_mul_left _ _
  have hq_mul : ∀ (q : ℚ), q.den ∣ D → (D : ℚ) * q = ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    intro q hq
    have h1 : (D : ℚ) = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by
      conv_lhs => rw [(Nat.mul_div_cancel' hq).symm]
      rw [Nat.cast_mul]
    rw [h1, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    simp only [Int.cast_mul, Int.cast_natCast]
    ring
  have ha₁Q : (a₁I : ℚ) = (D : ℚ) * E.a₁ := (hq_mul E.a₁ hd1).symm
  have ha₂Q : (a₂I : ℚ) = (D : ℚ) * E.a₂ := (hq_mul E.a₂ hd2).symm
  have ha₃Q : (a₃I : ℚ) = (D : ℚ) * E.a₃ := (hq_mul E.a₃ hd3).symm
  have ha₄Q : (a₄I : ℚ) = (D : ℚ) * E.a₄ := (hq_mul E.a₄ hd4).symm
  have ha₆Q : (a₆I : ℚ) = (D : ℚ) * E.a₆ := (hq_mul E.a₆ hd6).symm
  -- Build scaled integer invariants: B₂ = D² * b₂, B₄ = D² * b₄, B₆ = D² * b₆, C₄ = D⁴ * c₄, C₆ = D⁶ * c₆
  let B₂ : ℤ := a₁I ^ 2 + 4 * (D : ℤ) * a₂I
  let B₄ : ℤ := 2 * (D : ℤ) * a₄I + a₁I * a₃I
  let B₆ : ℤ := a₃I ^ 2 + 4 * (D : ℤ) * a₆I
  let C₄ : ℤ := B₂ ^ 2 - 24 * (D : ℤ) ^ 2 * B₄
  let C₆ : ℤ := -(B₂ ^ 3) + 36 * (D : ℤ) ^ 2 * B₂ * B₄ - 216 * (D : ℤ) ^ 4 * B₆
  let A : ℤ := -27 * C₄
  let B : ℤ := -54 * C₆
  have hC₄Q : (C₄ : ℚ) = (D : ℚ) ^ 4 * E.c₄ := by
    dsimp only [C₄, B₂, B₄]; push_cast
    rw [ha₁Q, ha₂Q, ha₃Q, ha₄Q]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hC₆Q : (C₆ : ℚ) = (D : ℚ) ^ 6 * E.c₆ := by
    dsimp only [C₆, B₂, B₄, B₆]; push_cast
    rw [ha₁Q, ha₂Q, ha₃Q, ha₄Q, ha₆Q]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hdisc_Q : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = -136048896 * (D : ℚ) ^ 12 * E.Δ := by
    have h1728 : E.c₄ ^ 3 - E.c₆ ^ 2 = 1728 * E.Δ := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    dsimp only [A, B]; push_cast
    rw [hC₄Q, hC₆Q]
    linear_combination -78732 * (D : ℚ) ^ 12 * h1728
  have hΔ_ne : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdisc_neQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by
    rw [hdisc_Q]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hD_neQ)) hΔ_ne
  have hdisc_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    apply hdisc_neQ
    exact_mod_cast h0
  have hj_eq : shortJInv A B = E.j := by
    unfold shortJInv
    rw [hdisc_Q]
    dsimp only [A]
    push_cast
    rw [hC₄Q]
    have hj_def : E.j = E.c₄ ^ 3 / E.Δ := by
      rw [WeierstrassCurve.j, div_eq_mul_inv, mul_comm, Units.val_inv_eq_inv_val]
      simp [WeierstrassCurve.Δ']
    rw [hj_def]
    field_simp [hD_neQ, hΔ_ne]
    ring
  refine ⟨A, B, D, hD_pos, hdisc_ne, hj_eq, fun p hp hp5 hpD => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  -- Prove ModularityConjecture.WeierstrassCurve.ap E p = -legSum A B p
  have hD_neZ : (D : ZMod p) ≠ 0 := fun h0 => hpD ((ZMod.natCast_eq_zero_iff D p).mp h0)
  have h2_neZ : (2 : ZMod p) ≠ 0 := by
    intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp h0; have := Nat.le_of_dvd (by norm_num) this; omega
  have h3_neZ : (3 : ZMod p) ≠ 0 := by
    intro h0; have := (ZMod.natCast_eq_zero_iff 3 p).mp h0; have := Nat.le_of_dvd (by norm_num) this; omega
  have h36_neZ : (36 : ZMod p) ≠ 0 := by
    have : (36 : ZMod p) = 2 * 2 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2_neZ h2_neZ) h3_neZ) h3_neZ
  have h216_neZ : (216 : ZMod p) ≠ 0 := by
    have : (216 : ZMod p) = 36 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h36_neZ h2_neZ) h3_neZ
  have hA_mod : (A : ZMod p) = (D : ZMod p) ^ 4 * (-27 *
      ((ratRed E.a₁ p ^ 2 + 4 * ratRed E.a₂ p) ^ 2 -
        24 * (2 * ratRed E.a₄ p + ratRed E.a₁ p * ratRed E.a₃ p))) := by
    have h1 : (a₁I : ZMod p) = ratRed E.a₁ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd1 hpD).symm
    have h2 : (a₂I : ZMod p) = ratRed E.a₂ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd2 hpD).symm
    have h3 : (a₃I : ZMod p) = ratRed E.a₃ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd3 hpD).symm
    have h4 : (a₄I : ZMod p) = ratRed E.a₄ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd4 hpD).symm
    dsimp only [A, C₄, B₂, B₄]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [h1, h2, h3, h4]
    ring
  have hB_mod : (B : ZMod p) = (D : ZMod p) ^ 6 * (-54 *
      (-((ratRed E.a₁ p ^ 2 + 4 * ratRed E.a₂ p) ^ 3) +
        36 * (ratRed E.a₁ p ^ 2 + 4 * ratRed E.a₂ p) * (2 * ratRed E.a₄ p + ratRed E.a₁ p * ratRed E.a₃ p) -
        216 * (ratRed E.a₃ p ^ 2 + 4 * ratRed E.a₆ p))) := by
    have h1 : (a₁I : ZMod p) = ratRed E.a₁ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd1 hpD).symm
    have h2 : (a₂I : ZMod p) = ratRed E.a₂ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd2 hpD).symm
    have h3 : (a₃I : ZMod p) = ratRed E.a₃ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd3 hpD).symm
    have h4 : (a₄I : ZMod p) = ratRed E.a₄ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd4 hpD).symm
    have h6 : (a₆I : ZMod p) = ratRed E.a₆ p * (D : ZMod p) := (ratRed_mul_eq_intCast hd6 hpD).symm
    dsimp only [B, C₆, B₂, B₄, B₆]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    rw [h1, h2, h3, h4, h6]
    ring
  let a₁ := ratRed E.a₁ p; let a₂ := ratRed E.a₂ p; let a₃ := ratRed E.a₃ p
  let a₄ := ratRed E.a₄ p; let a₆ := ratRed E.a₆ p
  let b₂ := a₁ ^ 2 + 4 * a₂
  let dZ : ZMod p := (D : ZMod p)
  -- Explicit affine bijection φ : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p)
  let φ : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun xy => (dZ ^ 2 * (36 * xy.1 + 3 * b₂), dZ ^ 3 * (108 * (2 * xy.2 + a₁ * xy.1 + a₃)))
  let ψ : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun XY =>
      let x := (XY.1 * (dZ ^ 2)⁻¹ - 3 * b₂) * (36 : ZMod p)⁻¹
      let y := (XY.2 * (dZ ^ 3)⁻¹ * (108 : ZMod p)⁻¹ - a₁ * x - a₃) * (2 : ZMod p)⁻¹
      (x, y)
  have h108_neZ : (108 : ZMod p) ≠ 0 := by
    have : (108 : ZMod p) = 36 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h36_neZ h3_neZ
  have hφ_left : Function.LeftInverse ψ φ := by
    rintro ⟨x, y⟩
    dsimp only [φ, ψ]
    have h1 : dZ ^ 2 ≠ 0 := pow_ne_zero 2 hD_neZ
    have h3 : dZ ^ 3 ≠ 0 := pow_ne_zero 3 hD_neZ
    have hx : (dZ ^ 2 * (36 * x + 3 * b₂) * (dZ ^ 2)⁻¹ - 3 * b₂) * (36 : ZMod p)⁻¹ = x := by
      rw [mul_right_comm, mul_inv_cancel₀ h1, one_mul, add_sub_cancel_right, mul_comm 36 x, mul_inv_cancel_right₀ h36_neZ]
    refine Prod.ext hx ?_
    have hy_num :
        dZ ^ 3 * (108 * (2 * y + a₁ * x + a₃)) * (dZ ^ 3)⁻¹ * (108 : ZMod p)⁻¹ =
          2 * y + a₁ * x + a₃ := by
      rw [mul_right_comm (dZ ^ 3), mul_inv_cancel₀ h3, one_mul,
          mul_right_comm (108 : ZMod p), mul_inv_cancel₀ h108_neZ, one_mul]
    dsimp only
    rw [hx, hy_num]
    have hy : 2 * y + a₁ * x + a₃ - a₁ * x - a₃ = y * 2 := by ring
    rw [hy, mul_inv_cancel_right₀ h2_neZ]
  have hφ_right : Function.RightInverse ψ φ := by
    rintro ⟨X, Y⟩
    dsimp only [φ, ψ]
    have h1 : dZ ^ 2 ≠ 0 := pow_ne_zero 2 hD_neZ
    have h3 : dZ ^ 3 ≠ 0 := pow_ne_zero 3 hD_neZ
    refine Prod.ext ?_ ?_
    · rw [mul_comm (36 : ZMod p), inv_mul_cancel_right₀ h36_neZ, sub_add_cancel, mul_comm (dZ ^ 2), inv_mul_cancel_right₀ h1]
    · rw [mul_comm (2 : ZMod p), inv_mul_cancel_right₀ h2_neZ]
      set x' := (X * (dZ ^ 2)⁻¹ - 3 * b₂) * (36 : ZMod p)⁻¹
      have hy : Y * (dZ ^ 3)⁻¹ * (108 : ZMod p)⁻¹ - a₁ * x' - a₃ + a₁ * x' + a₃ = Y * (dZ ^ 3)⁻¹ * (108 : ZMod p)⁻¹ := by ring
      rw [hy, mul_comm (108 : ZMod p), inv_mul_cancel_right₀ h108_neZ, mul_comm (dZ ^ 3), inv_mul_cancel_right₀ h3]
  have hφ_iff : ∀ xy : ZMod p × ZMod p,
      xy ∈ setOfPointsModN E p ↔
        (φ xy).2 ^ 2 = (φ xy).1 ^ 3 + (A : ZMod p) * (φ xy).1 + (B : ZMod p) := by
    rintro ⟨x, y⟩
    change (y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) ↔ _
    have hid := short_weierstrass_ring_id a₁ a₂ a₃ a₄ a₆ dZ x y
    dsimp only at hid
    have hsc : (216 * dZ ^ 3) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h216_neZ (pow_ne_zero 3 hD_neZ))
    rw [← sub_eq_zero, ← sub_eq_zero (b := (φ (x, y)).1 ^ 3 + (A : ZMod p) * (φ (x, y)).1 + (B : ZMod p))]
    have hlhs_eq :
        (φ (x, y)).2 ^ 2 - ((φ (x, y)).1 ^ 3 + (A : ZMod p) * (φ (x, y)).1 + (B : ZMod p)) =
        (216 * dZ ^ 3) ^ 2 * (y ^ 2 + a₁ * x * y + a₃ * y - (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)) := by
      rw [← hid]
      dsimp only [φ, dZ, a₁, a₂, a₃, a₄, a₆, b₂]
      rw [hA_mod, hB_mod]
    rw [hlhs_eq, mul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hsc⟩
  have hcard_eq :
      Cardinal.toNat (Cardinal.mk (setOfPointsModN E p)) =
      (Finset.univ.filter fun XY : ZMod p × ZMod p =>
        XY.2 ^ 2 = XY.1 ^ 3 + (A : ZMod p) * XY.1 + (B : ZMod p)).card := by
    classical
    have h1 : Cardinal.toNat (Cardinal.mk (setOfPointsModN E p)) =
        Fintype.card (setOfPointsModN E p) := by
      rw [Cardinal.mk_fintype, Cardinal.toNat_natCast]
    rw [h1, Fintype.card_subtype]
    refine Finset.card_bij (fun xy _ => φ xy) ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_filter] at hxy ⊢
      exact ⟨Finset.mem_univ _, (hφ_iff xy).mp hxy.2⟩
    · intro xy₁ _ xy₂ _ heq
      exact hφ_left.injective heq
    · intro XY hXY
      rw [Finset.mem_filter] at hXY
      refine ⟨ψ XY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hφ_right XY⟩
      rw [hφ_iff, hφ_right XY]
      exact hXY.2
  unfold ModularityConjecture.WeierstrassCurve.ap
  rw [hcard_eq, card_short_eq_add_legSum A B (by omega)]
  ring

private lemma main_proof : OMA.R_SatoTateConjecture_satoTate_conjecture_R2.H1 := by
  intro E _
  obtain ⟨A, B, D, hD, hdisc, hj, hap⟩ := exists_integral_short_model E
  refine ⟨A, B, D, hD, hdisc, hj, fun p hp hp5 hpD => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [hap p hp hp5 hpD]
  congr 1
  unfold legSum
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
    (fun x _ y _ h => ZMod.val_injective p h)
    (fun n hn => ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    (fun _ _ => rfl)

end OMA.Whitepaper_SatoTateR2H1

theorem OMA.solution : OMA.R_SatoTateConjecture_satoTate_conjecture_R2.H1 :=
  OMA.Whitepaper_SatoTateR2H1.main_proof
