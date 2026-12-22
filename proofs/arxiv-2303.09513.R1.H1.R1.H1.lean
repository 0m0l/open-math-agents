import OMAReductions.R_arxiv_2303_09513_R1_H1_R1

/-!
# Proof of `arxiv-2303.09513.R1.H1.R1.H1`

We prove that for every natural number `k ≥ 3` with `Squarefree (2 * k)`, `k % 4 = 1`,
and no prime divisor `p ∣ k` satisfying `p % 3 = 2`, there is a finite 4-chromatic
subgraph of the rational distance graph at squared distance `2 * k` in `ℚ³`.

The proof has two self-contained parts:

1. **Quadratic representation `k = x² + 3 y²` (`x, y ∈ ℤ`):**
   Every odd prime `p ≡ 1 (mod 3)` admits an element of order `3` in `(ZMod p)ˣ`, yielding
   `a ∈ ℤ` with `p ∣ a² + 3`. Thue's pigeonhole lemma on `Fin (√p + 1) × Fin (√p + 1)`
   produces a nonzero `(u, v)` with `u² + 3 v² = t * p` and `t ∈ {1, 2, 3}`; mod-4 and
   mod-3 reductions exclude `t = 2` and reduce `t = 3` to `t = 1`. Together with
   `3 = 0² + 3 * 1²` and Brahmagupta's identity for `x² + 3 y²`, strong induction yields
   integers `x, y` with `k = x² + 3 y²`.

2. **Universal 13-vertex rational obstruction at squared distance `2 * (x² + 3 y²)`:**
   Any orthogonal pair `a, b ∈ ℚ³` with `‖a‖² = 6` and `‖b‖² = 18` yields a 4-vertex
   rational diamond gadget whose five edges all have squared length `2 * (x² + 3 y²)` and
   whose opposite endpoints are separated by `v = a * x + b * y`, forcing them to receive
   the same color in any proper 3-coloring. Chaining four explicit gadgets whose diagonal
   vectors sum to `u = (x + y, -x + y, -2 * y)` (of squared norm `2 * (x² + 3 y²)`) gives
   a 13-vertex graph in `ℚ³` that admits no proper 3-coloring.
-/

namespace OMA.Proof_arxiv_2303_09513_R1_H1_R1_H1

/-! ### Part 1: Representation `k = x² + 3 y²` -/

private lemma exists_sq_add_three_dvd_of_prime_mod_three_eq_one {p : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 + 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [hcard]
    have hp2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  let z : ZMod p := (ζ : ZMod p)
  have hz3 : z ^ 3 = 1 := by
    have hpow : ζ ^ 3 = 1 := by
      rw [← hζ]
      exact pow_orderOf_eq_one ζ
    calc
      z ^ 3 = ((ζ ^ 3 : (ZMod p)ˣ) : ZMod p) := (Units.val_pow_eq_pow_val ζ 3).symm
      _ = 1 := by rw [hpow]; rfl
  have hz1 : z ≠ 1 := by
    intro h
    have hζ1 : ζ = 1 := Units.ext h
    rw [hζ1, orderOf_one] at hζ
    omega
  have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by
    linear_combination hz3
  have hquad : z ^ 2 + z + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz1)
  have hsq : (2 * z + 1) ^ 2 + 3 = 0 := by
    linear_combination 4 * hquad
  refine ⟨((2 * z + 1).val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hsq

private lemma prime_eq_sq_add_three_sq {p : ℕ}
    (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_sq_add_three_dvd_of_prime_mod_three_eq_one hp hmod
  let m : ℕ := Nat.sqrt p
  have hm_lt : m * m < p := by
    have hle : m * m ≤ p := Nat.sqrt_le p
    by_contra hnot
    have heq : m * m = p := by omega
    rcases hp.eq_one_or_self_of_dvd m ⟨m, heq.symm⟩ with hm1 | hmp
    · rw [hm1] at heq
      have := hp.two_le
      omega
    · have hp2 : 2 ≤ p := hp.two_le
      nlinarith
  have hp_lt : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p :=
    fun q => ((q.1 : ℕ) : ZMod p) - (a : ZMod p) * ((q.2 : ℕ) : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hp_lt
  obtain ⟨q₁, q₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let u : ℤ := (q₁.1 : ℤ) - (q₂.1 : ℤ)
  let v : ℤ := (q₁.2 : ℤ) - (q₂.2 : ℤ)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext <;> omega
  have hu_sq : u ^ 2 ≤ (m : ℤ) ^ 2 := by
    have h1 : (q₁.1 : ℤ) ≤ m := by omega
    have h2 : (q₂.1 : ℤ) ≤ m := by omega
    have h1' : 0 ≤ (q₁.1 : ℤ) := Int.natCast_nonneg _
    have h2' : 0 ≤ (q₂.1 : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hv_sq : v ^ 2 ≤ (m : ℤ) ^ 2 := by
    have h1 : (q₁.2 : ℤ) ≤ m := by omega
    have h2 : (q₂.2 : ℤ) ≤ m := by omega
    have h1' : 0 ≤ (q₁.2 : ℤ) := Int.natCast_nonneg _
    have h2' : 0 ≤ (q₂.2 : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hdiv_lin : (p : ℤ) ∣ u - a * v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsub : f q₁ - f q₂ = 0 := sub_eq_zero.mpr hfeq
    simpa [f, u, v, sub_eq_add_neg, mul_add, add_mul, add_assoc, add_left_comm, add_comm] using
      hsub
  have hdiv_quad : (p : ℤ) ∣ u ^ 2 + 3 * v ^ 2 := by
    have hid : u ^ 2 + 3 * v ^ 2 = (u - a * v) * (u + a * v) + (a ^ 2 + 3) * v ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hdiv_lin _) (dvd_mul_of_dvd_left ha _)
  obtain ⟨t, ht⟩ := hdiv_quad
  have hpos : 0 < u ^ 2 + 3 * v ^ 2 := by
    rcases huv_ne with hu | hv
    · have : 0 < u ^ 2 := sq_pos_of_ne_zero hu
      nlinarith
    · have : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      nlinarith
  have hupper : u ^ 2 + 3 * v ^ 2 < 4 * (p : ℤ) := by
    have hm_lt_z : (m : ℤ) ^ 2 < (p : ℤ) := by
      have : ((m * m : ℕ) : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hm_lt
      push_cast at this
      linarith
    nlinarith
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by
    have ht1 : 1 ≤ t := by nlinarith
    have ht3 : t ≤ 3 := by nlinarith
    omega
  rcases ht_cases with rfl | rfl | rfl
  · exact ⟨u, v, by linarith⟩
  · exfalso
    have hp_ne2 : p ≠ 2 := by omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp_ne2
      · exact hodd
    have hsq_mod4 : ∀ z : ℤ, (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
      intro z
      have hdiv := Int.emod_add_mul_ediv z 2
      have hr : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z
      rcases hr with hr | hr
      · left
        have hz : z = 2 * (z / 2) := by omega
        rw [hz]
        have : (2 * (z / 2)) ^ 2 = 4 * ((z / 2) ^ 2) := by ring
        omega
      · right
        have hz : z = 2 * (z / 2) + 1 := by omega
        rw [hz]
        have : (2 * (z / 2) + 1) ^ 2 = 4 * ((z / 2) ^ 2 + (z / 2)) + 1 := by ring
        omega
    rcases hsq_mod4 u with hu4 | hu4 <;> rcases hsq_mod4 v with hv4 | hv4 <;> omega
  · have hdiv3 : 3 ∣ u := by
      have hdiv := Int.emod_add_mul_ediv u 3
      have hr : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · exact Int.dvd_of_emod_eq_zero hr
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q : ℤ, u = 3 * q + 1 := ⟨u / 3, by omega⟩
        have : u ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hq]; ring
        omega
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q : ℤ, u = 3 * q + 2 := ⟨u / 3, by omega⟩
        have : u ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hq]; ring
        omega
    obtain ⟨u', hu'⟩ := hdiv3
    refine ⟨v, u', ?_⟩
    rw [hu'] at ht
    linarith [show (3 * u') ^ 2 = 9 * u' ^ 2 by ring]

private lemma sq_add_three_sq_mul {a b : ℤ}
    (ha : ∃ x y : ℤ, a = x ^ 2 + 3 * y ^ 2)
    (hb : ∃ x y : ℤ, b = x ^ 2 + 3 * y ^ 2) :
    ∃ x y : ℤ, a * b = x ^ 2 + 3 * y ^ 2 := by
  rcases ha with ⟨x₁, y₁, rfl⟩
  rcases hb with ⟨x₂, y₂, rfl⟩
  exact ⟨x₁ * x₂ - 3 * y₁ * y₂, x₁ * y₂ + y₁ * x₂, by ring⟩

private lemma eq_sq_add_three_sq_of_odd_no_mod_three_two :
    ∀ k : ℕ, 0 < k → Odd k → (∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 2) →
      ∃ x y : ℤ, (k : ℤ) = x ^ 2 + 3 * y ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk_pos hk_odd hk_div
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, 0, by norm_num⟩
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      obtain ⟨m, hm⟩ := hpk
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < k := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hm_odd : Odd m := by
        rw [hm] at hk_odd
        exact (Nat.odd_mul.mp hk_odd).2
      have hm_div : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 ≠ 2 := by
        intro q hq hqm
        exact hk_div q hq (dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩)
      have hm_rep : ∃ x y : ℤ, (m : ℤ) = x ^ 2 + 3 * y ^ 2 :=
        ih m hm_lt hm_pos hm_odd hm_div
      have hp_rep : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 := by
        have hp_mod : p % 3 ≠ 2 := hk_div p hp (Nat.minFac_dvd k)
        have hcases : p % 3 = 0 ∨ p % 3 = 1 := by omega
        rcases hcases with h0 | h1
        · have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
          rw [hp3]
          exact ⟨0, 1, by norm_num⟩
        · exact prime_eq_sq_add_three_sq hp h1
      have hmul := sq_add_three_sq_mul hp_rep hm_rep
      rw [hm, Nat.cast_mul]
      exact hmul

/-! ### Part 2: Universal 13-vertex rational 4-chromatic graph -/

private def sqDist (a b : Fin 3 → ℚ) : ℚ :=
  (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2

private def addPt (p q : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => p i + q i

private def diagVec (a b : Fin 3 → ℚ) (x y : ℚ) : Fin 3 → ℚ :=
  fun i => a i * x + b i * y

private def orthVec (a b : Fin 3 → ℚ) (x y : ℚ) : Fin 3 → ℚ :=
  fun i => (-b i * x + 3 * a i * y) / 3

private def apexPlus (a b : Fin 3 → ℚ) (x y : ℚ) : Fin 3 → ℚ :=
  fun i => (diagVec a b x y i + orthVec a b x y i) / 2

private def apexMinus (a b : Fin 3 → ℚ) (x y : ℚ) : Fin 3 → ℚ :=
  fun i => (diagVec a b x y i - orthVec a b x y i) / 2

private lemma diamond_sqDist (P a b : Fin 3 → ℚ) (x y : ℚ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 6)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 18)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) :
    let Q := addPt P (diagVec a b x y)
    let R := addPt P (apexPlus a b x y)
    let S := addPt P (apexMinus a b x y)
    let D := 2 * (x ^ 2 + 3 * y ^ 2)
    sqDist P R = D ∧ sqDist P S = D ∧ sqDist R S = D ∧ sqDist R Q = D ∧ sqDist S Q = D := by
  dsimp only
  have hPR : sqDist P (addPt P (apexPlus a b x y)) = 2 * (x ^ 2 + 3 * y ^ 2) := by
    simp only [sqDist, addPt, apexPlus, diagVec, orthVec]
    linear_combination
      ((x + y) / 2) ^ 2 * ha + ((3 * y - x) / 6) ^ 2 * hb + ((x + y) * (3 * y - x) / 6) * hab
  have hPS : sqDist P (addPt P (apexMinus a b x y)) = 2 * (x ^ 2 + 3 * y ^ 2) := by
    simp only [sqDist, addPt, apexMinus, diagVec, orthVec]
    linear_combination
      ((x - y) / 2) ^ 2 * ha + ((3 * y + x) / 6) ^ 2 * hb + ((x - y) * (3 * y + x) / 6) * hab
  have hRS : sqDist (addPt P (apexPlus a b x y)) (addPt P (apexMinus a b x y)) =
      2 * (x ^ 2 + 3 * y ^ 2) := by
    simp only [sqDist, addPt, apexPlus, apexMinus, diagVec, orthVec]
    linear_combination y ^ 2 * ha + (x / 3) ^ 2 * hb - (2 * x * y / 3) * hab
  have hRQ : sqDist (addPt P (apexPlus a b x y)) (addPt P (diagVec a b x y)) =
      sqDist P (addPt P (apexMinus a b x y)) := by
    simp only [sqDist, addPt, apexPlus, apexMinus, diagVec, orthVec]
    ring
  have hSQ : sqDist (addPt P (apexMinus a b x y)) (addPt P (diagVec a b x y)) =
      sqDist P (addPt P (apexPlus a b x y)) := by
    simp only [sqDist, addPt, apexPlus, apexMinus, diagVec, orthVec]
    ring
  exact ⟨hPR, hPS, hRS, hRQ.trans hPS, hSQ.trans hPR⟩

private lemma diamond_color_eq {α β γ δ : Fin 3}
    (h1 : α ≠ β) (h2 : α ≠ γ) (h3 : β ≠ γ) (h4 : β ≠ δ) (h5 : γ ≠ δ) :
    α = δ := by
  revert α β γ δ
  decide

private def mk3 (c0 c1 c2 : ℚ) : Fin 3 → ℚ
  | 0 => c0
  | 1 => c1
  | 2 => c2

private def a1 : Fin 3 → ℚ := mk3 (-2) (-1) (-1)
private def b1 : Fin 3 → ℚ := mk3 0 3 (-3)
private def a2 : Fin 3 → ℚ := mk3 (-1) (-2) 1
private def b2 : Fin 3 → ℚ := mk3 (-3) 0 (-3)
private def a3 : Fin 3 → ℚ := mk3 (5 / 3) (5 / 3) (2 / 3)
private def b3 : Fin 3 → ℚ := mk3 3 (-3) 0
private def a4 : Fin 3 → ℚ := mk3 (7 / 3) (1 / 3) (-2 / 3)
private def b4 : Fin 3 → ℚ := mk3 1 1 4

private def spine0 : Fin 3 → ℚ := mk3 0 0 0
private def spine1 (x y : ℚ) : Fin 3 → ℚ := addPt spine0 (diagVec a1 b1 x y)
private def spine2 (x y : ℚ) : Fin 3 → ℚ := addPt (spine1 x y) (diagVec a2 b2 x y)
private def spine3 (x y : ℚ) : Fin 3 → ℚ := addPt (spine2 x y) (diagVec a3 b3 x y)
private def spine4 (x y : ℚ) : Fin 3 → ℚ := addPt (spine3 x y) (diagVec a4 b4 x y)

private def pts (x y : ℚ) : Fin 13 → Fin 3 → ℚ :=
  ![spine0,
    spine1 x y,
    spine2 x y,
    spine3 x y,
    spine4 x y,
    addPt spine0 (apexPlus a1 b1 x y),
    addPt spine0 (apexMinus a1 b1 x y),
    addPt (spine1 x y) (apexPlus a2 b2 x y),
    addPt (spine1 x y) (apexMinus a2 b2 x y),
    addPt (spine2 x y) (apexPlus a3 b3 x y),
    addPt (spine2 x y) (apexMinus a3 b3 x y),
    addPt (spine3 x y) (apexPlus a4 b4 x y),
    addPt (spine3 x y) (apexMinus a4 b4 x y)]

private lemma closing_sqDist (x y : ℚ) :
    sqDist spine0 (spine4 x y) = 2 * (x ^ 2 + 3 * y ^ 2) := by
  simp only [sqDist, spine4, spine3, spine2, spine1, spine0, addPt, diagVec,
    a1, b1, a2, b2, a3, b3, a4, b4, mk3]
  ring

private lemma no_three_coloring (x y : ℚ) (c : Fin 13 → Fin 3) :
    ∃ i j : Fin 13, sqDist (pts x y i) (pts x y j) = 2 * (x ^ 2 + 3 * y ^ 2) ∧ c i = c j := by
  by_contra h
  push Not at h
  have hd1 := diamond_sqDist spine0 a1 b1 x y
    (by norm_num [a1, mk3])
    (by norm_num [b1, mk3])
    (by norm_num [a1, b1, mk3])
  have hd2 := diamond_sqDist (spine1 x y) a2 b2 x y
    (by norm_num [a2, mk3])
    (by norm_num [b2, mk3])
    (by norm_num [a2, b2, mk3])
  have hd3 := diamond_sqDist (spine2 x y) a3 b3 x y
    (by norm_num [a3, mk3])
    (by norm_num [b3, mk3])
    (by norm_num [a3, b3, mk3])
  have hd4 := diamond_sqDist (spine3 x y) a4 b4 x y
    (by norm_num [a4, mk3])
    (by norm_num [b4, mk3])
    (by norm_num [a4, b4, mk3])
  have hc01 : c 0 = c 1 := diamond_color_eq
    (h 0 5 hd1.1) (h 0 6 hd1.2.1) (h 5 6 hd1.2.2.1) (h 5 1 hd1.2.2.2.1) (h 6 1 hd1.2.2.2.2)
  have hc12 : c 1 = c 2 := diamond_color_eq
    (h 1 7 hd2.1) (h 1 8 hd2.2.1) (h 7 8 hd2.2.2.1) (h 7 2 hd2.2.2.2.1) (h 8 2 hd2.2.2.2.2)
  have hc23 : c 2 = c 3 := diamond_color_eq
    (h 2 9 hd3.1) (h 2 10 hd3.2.1) (h 9 10 hd3.2.2.1) (h 9 3 hd3.2.2.2.1) (h 10 3 hd3.2.2.2.2)
  have hc34 : c 3 = c 4 := diamond_color_eq
    (h 3 11 hd4.1) (h 3 12 hd4.2.1) (h 11 12 hd4.2.2.1) (h 11 4 hd4.2.2.2.1) (h 12 4 hd4.2.2.2.2)
  have hc04 : c 0 ≠ c 4 := h 0 4 (closing_sqDist x y)
  exact hc04 (hc01.trans (hc12.trans (hc23.trans hc34)))

end OMA.Proof_arxiv_2303_09513_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2303_09513_R1_H1_R1.H1 := by
  intro k hk hsf hmod hdiv
  have hk_pos : 0 < k := by omega
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨x, y, hxy⟩ :=
    OMA.Proof_arxiv_2303_09513_R1_H1_R1_H1.eq_sq_add_three_sq_of_odd_no_mod_three_two
      k hk_pos hk_odd hdiv
  refine ⟨13, OMA.Proof_arxiv_2303_09513_R1_H1_R1_H1.pts (x : ℚ) (y : ℚ), fun c => ?_⟩
  obtain ⟨i, j, hd, hc⟩ :=
    OMA.Proof_arxiv_2303_09513_R1_H1_R1_H1.no_three_coloring (x : ℚ) (y : ℚ) c
  refine ⟨i, j, ?_, hc⟩
  have hxy_q : ((2 * k : ℕ) : ℚ) = 2 * ((x : ℚ) ^ 2 + 3 * (y : ℚ) ^ 2) := by
    have hq : (k : ℚ) = (x : ℚ) ^ 2 + 3 * (y : ℚ) ^ 2 := by
      exact_mod_cast hxy
    push_cast
    linarith
  exact hd.trans hxy_q.symm
