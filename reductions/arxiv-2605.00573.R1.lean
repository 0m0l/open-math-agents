import OMAStatements.S_arxiv_2605_00573

namespace OMA.R_arxiv_2605_00573_R1

open OMA.S_arxiv_2605_00573

/-! ## Hypotheses: Canonical Non-Pythagoreity (Conjecture E1) and Primitive Blocker Lift -/

/-- Conjecture E1 (Conjecture 4.12 / Open Question 1 of Peschmann, arXiv:2605.00573):
for every Master-Hit `(a, b, m, n)`, the coprime canonical reduced pair
`ξ = (w a b * u m n) / gcd(w a b * u m n, u a b * v m n)` and
`η = (u a b * v m n) / gcd(w a b * u m n, u a b * v m n)` never forms the legs of a
Pythagorean triple. -/
def H1 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n →
    ∀ r : ℕ,
      ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
        ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 ≠ r ^ 2

/-- Primitive unramified split-blocker lift (Section 4.6 of Peschmann, arXiv:2605.00573,
with all 29 canonical-parameter coprimality conditions eliminated unconditionally below):
whenever the canonical reduced norm `ξ^2 + η^2` of a Master-Hit admits a split prime
divisor `p₀ ≡ 1 (mod 4)` of odd `p₀`-adic valuation, it admits a prime divisor `p` of
`p`-adic valuation `1` coprime to `g₀ = gcd(w a b * u m n, u a b * v m n)`. -/
def H2 : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n →
    (∃ p₀ : ℕ, p₀.Prime ∧ p₀ % 4 = 1 ∧
      Odd (padicValNat p₀
        (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
          ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2))) →
    ∃ p : ℕ, p.Prime ∧
      padicValNat p
        (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
          ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2) = 1 ∧
      p.Coprime (Nat.gcd (w a b * u m n) (u a b * v m n))

/-! ## Section 1: Euclid-Pair Arithmetic and Three-Way Space-Diagonal Norm Identities -/

lemma u_eq_mul_add_sub (a b : ℕ) : u a b = (a + b) * (a - b) := by
  simpa [u] using Nat.sq_sub_sq a b

lemma u_pos {a b : ℕ} (hab : b < a) : 0 < u a b := by
  rw [u_eq_mul_add_sub]
  exact Nat.mul_pos (by omega) (by omega)

lemma v_pos {a b : ℕ} (hb : 0 < b) (hab : b < a) : 0 < v a b := by
  unfold v
  have ha : 0 < a := by omega
  positivity

lemma w_pos {a b : ℕ} (hab : b < a) : 0 < w a b := by
  unfold w
  have ha : 0 < a := by omega
  positivity

lemma pythagorean_u_v_w {a b : ℕ} (hab : b ≤ a) :
    (u a b) ^ 2 + (v a b) ^ 2 = (w a b) ^ 2 := by
  unfold u v w
  have hsq : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab 2
  zify [hsq]
  ring

/-- Slot-swap dual norm identity: `(W₁ U₂)^2 + (U₁ V₂)^2 = (W₂ U₁)^2 + (V₁ U₂)^2`. -/
theorem spaceDiagonalSquared_dual {a b m n : ℕ} (hab : b ≤ a) (hnm : n ≤ m) :
    spaceDiagonalSquared a b m n = (w m n * u a b) ^ 2 + (v a b * u m n) ^ 2 := by
  unfold spaceDiagonalSquared
  calc
    (w a b * u m n) ^ 2 + (u a b * v m n) ^ 2
      = (w a b) ^ 2 * (u m n) ^ 2 + (u a b) ^ 2 * (v m n) ^ 2 := by ring
    _ = ((u a b) ^ 2 + (v a b) ^ 2) * (u m n) ^ 2 + (u a b) ^ 2 * (v m n) ^ 2 := by
        rw [← pythagorean_u_v_w hab]
    _ = ((u m n) ^ 2 + (v m n) ^ 2) * (u a b) ^ 2 + (v a b * u m n) ^ 2 := by ring
    _ = (w m n * u a b) ^ 2 + (v a b * u m n) ^ 2 := by
        rw [pythagorean_u_v_w hnm]
        ring

/-- Exact symmetry of `spaceDiagonalSquared` under the slot-swap involution `(a, b) ↔ (m, n)`. -/
theorem spaceDiagonalSquared_symm {a b m n : ℕ} (hab : b ≤ a) (hnm : n ≤ m) :
    spaceDiagonalSquared a b m n = spaceDiagonalSquared m n a b := by
  rw [spaceDiagonalSquared_dual hab hnm]
  unfold spaceDiagonalSquared
  ring

/-- Third face-diagonal cuboid identity: when `q^2 = (V₁ U₂)^2 + (U₁ V₂)^2`,
the space-diagonal norm satisfies `D = q^2 + (U₁ U₂)^2`. -/
theorem spaceDiagonalSquared_eq_sq_add_mul_u_sq {a b m n q : ℕ} (hab : b ≤ a)
    (hq : q ^ 2 = (v a b * u m n) ^ 2 + (u a b * v m n) ^ 2) :
    spaceDiagonalSquared a b m n = q ^ 2 + (u a b * u m n) ^ 2 := by
  unfold spaceDiagonalSquared
  calc
    (w a b * u m n) ^ 2 + (u a b * v m n) ^ 2
      = (w a b) ^ 2 * (u m n) ^ 2 + (u a b * v m n) ^ 2 := by ring
    _ = ((u a b) ^ 2 + (v a b) ^ 2) * (u m n) ^ 2 + (u a b * v m n) ^ 2 := by
        rw [← pythagorean_u_v_w hab]
    _ = ((v a b * u m n) ^ 2 + (u a b * v m n) ^ 2) + (u a b * u m n) ^ 2 := by ring
    _ = q ^ 2 + (u a b * u m n) ^ 2 := by rw [← hq]

lemma odd_add_of_le_of_odd_sub {a b : ℕ} (hab : b ≤ a) (hodd : Odd (a - b)) :
    Odd (a + b) := by
  rcases hodd with ⟨k, hk⟩
  refine ⟨b + k, ?_⟩
  omega

lemma odd_u_of_le_of_odd_sub {a b : ℕ} (hab : b ≤ a) (hodd : Odd (a - b)) :
    Odd (u a b) := by
  rw [u_eq_mul_add_sub]
  exact (odd_add_of_le_of_odd_sub hab hodd).mul hodd

lemma w_mod_four_eq_one {a b : ℕ} (hab : b ≤ a) (hodd : Odd (a - b)) :
    w a b % 4 = 1 := by
  rcases hodd with ⟨k, hk⟩
  have ha : a = b + (2 * k + 1) := by omega
  rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst ha
    have hb : b = 2 * r := by omega
    subst hb
    unfold w
    have hval : (2 * r + (2 * k + 1)) ^ 2 + (2 * r) ^ 2 =
        4 * (2 * r ^ 2 + 2 * r * k + r + k ^ 2 + k) + 1 := by ring
    rw [hval]
    omega
  · subst ha
    unfold w
    subst hr
    have hval : (2 * r + 1 + (2 * k + 1)) ^ 2 + (2 * r + 1) ^ 2 =
        4 * (2 * r ^ 2 + 2 * r * k + 3 * r + k ^ 2 + 2 * k + 1) + 1 := by ring
    rw [hval]
    omega

lemma odd_w_of_le_of_odd_sub {a b : ℕ} (hab : b ≤ a) (hodd : Odd (a - b)) :
    Odd (w a b) := by
  have hm := w_mod_four_eq_one hab hodd
  exact Nat.odd_iff.mpr (by omega)

lemma four_dvd_v_of_le_of_odd_sub {a b : ℕ} (hab : b ≤ a) (hodd : Odd (a - b)) :
    4 ∣ v a b := by
  rcases hodd with ⟨k, hk⟩
  have ha : a = b + (2 * k + 1) := by omega
  rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst ha
    have hb : b = 2 * r := by omega
    subst hb
    unfold v
    refine ⟨r * (2 * r + 2 * k + 1), ?_⟩
    ring
  · subst ha
    subst hr
    unfold v
    refine ⟨(r + k + 1) * (2 * r + 1), ?_⟩
    ring

lemma odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  rcases hx with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk : k = 2 * r := by omega
    subst hk
    have hval : (2 * (2 * r) + 1) ^ 2 = 8 * (2 * r ^ 2 + r) + 1 := by ring
    rw [hval]
    omega
  · subst hr
    have hval : (2 * (2 * r + 1) + 1) ^ 2 = 8 * (2 * r ^ 2 + 3 * r + 1) + 1 := by ring
    rw [hval]
    omega

/-- Exact 2-adic / mod-8 invariant: for every Euclid-like tuple, `D ≡ 1 (mod 8)`. -/
theorem spaceDiagonalSquared_mod_eight {a b m n : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (hab_odd : Odd (a - b)) (hnm_odd : Odd (m - n)) :
    spaceDiagonalSquared a b m n % 8 = 1 := by
  have hw1 : Odd (w a b) := odd_w_of_le_of_odd_sub hab hab_odd
  have hu2 : Odd (u m n) := odd_u_of_le_of_odd_sub hnm hnm_odd
  have hx : Odd (w a b * u m n) := hw1.mul hu2
  have hx8 : (w a b * u m n) ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  rcases four_dvd_v_of_le_of_odd_sub hnm hnm_odd with ⟨t, ht⟩
  have hy16 : 16 ∣ (u a b * v m n) ^ 2 := by
    refine ⟨(u a b * t) ^ 2, ?_⟩
    rw [ht]
    ring
  rcases hy16 with ⟨s, hs⟩
  unfold spaceDiagonalSquared
  rw [hs]
  omega

theorem spaceDiagonalSquared_odd {a b m n : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (hab_odd : Odd (a - b)) (hnm_odd : Odd (m - n)) :
    Odd (spaceDiagonalSquared a b m n) := by
  have h8 := spaceDiagonalSquared_mod_eight hab hnm hab_odd hnm_odd
  exact Nat.odd_iff.mpr (by omega)

theorem spaceDiagonalSquared_pos {a b m n : ℕ} (hab : b < a) (hnm : n < m) :
    0 < spaceDiagonalSquared a b m n := by
  unfold spaceDiagonalSquared
  have h1 : 0 < w a b * u m n := Nat.mul_pos (w_pos hab) (u_pos hnm)
  positivity

/-! ## Section 2: Unconditional Elimination of All 29 Canonical Parameters & Exclusion of `p = 3, 5` -/

/-- Fundamental square-divisibility lemma on sums of two squares: any prime dividing `x^2 + y^2`
that divides `x` must divide `x^2 + y^2` to at least its square `p^2`. -/
lemma sq_dvd_add_sq_of_prime_dvd_left {p x y : ℕ} (hp : p.Prime)
    (hdvd : p ∣ x ^ 2 + y ^ 2) (hx : p ∣ x) : p ^ 2 ∣ x ^ 2 + y ^ 2 := by
  have hx2 : p ^ 2 ∣ x ^ 2 := pow_dvd_pow_of_dvd hx 2
  have hpx2 : p ∣ x ^ 2 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hx2
  have hpy2 : p ∣ y ^ 2 := (Nat.dvd_add_right hpx2).mp hdvd
  have hy : p ∣ y := hp.dvd_of_dvd_pow hpy2
  have hy2 : p ^ 2 ∣ y ^ 2 := pow_dvd_pow_of_dvd hy 2
  exact dvd_add hx2 hy2

lemma sq_dvd_add_sq_of_prime_dvd_right {p x y : ℕ} (hp : p.Prime)
    (hdvd : p ∣ x ^ 2 + y ^ 2) (hy : p ∣ y) : p ^ 2 ∣ x ^ 2 + y ^ 2 := by
  rw [add_comm] at hdvd ⊢
  exact sq_dvd_add_sq_of_prime_dvd_left hp hdvd hy

lemma coprime_summands_of_prime_dvd_add_sq {p x y : ℕ} (hp : p.Prime)
    (hdvd : p ∣ x ^ 2 + y ^ 2) (hndvd2 : ¬ p ^ 2 ∣ x ^ 2 + y ^ 2) :
    p.Coprime x ∧ p.Coprime y := by
  refine ⟨hp.coprime_iff_not_dvd.mpr ?_, hp.coprime_iff_not_dvd.mpr ?_⟩
  · exact fun hx => hndvd2 (sq_dvd_add_sq_of_prime_dvd_left hp hdvd hx)
  · exact fun hy => hndvd2 (sq_dvd_add_sq_of_prime_dvd_right hp hdvd hy)

/-- Unconditional elimination of all 29 canonical expressions in `canonicalValues a b m n`:
because `D = (W₁ U₂)^2 + (U₁ V₂)^2 = (W₂ U₁)^2 + (V₁ U₂)^2`, NO prime divisor `p` of `D`
with `¬ p^2 ∣ D` can ever divide any of the 29 canonical expressions. -/
theorem coprime_canonicalValues_of_prime_dvd_not_sq_dvd {a b m n p : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (hp : p.Prime)
    (hdvd : p ∣ spaceDiagonalSquared a b m n)
    (hndvd2 : ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n) :
    ∀ z ∈ canonicalValues a b m n, p.Coprime z := by
  have h1 : p.Coprime (w a b * u m n) ∧ p.Coprime (u a b * v m n) :=
    coprime_summands_of_prime_dvd_add_sq hp hdvd hndvd2
  have hdvd_dual : p ∣ (w m n * u a b) ^ 2 + (v a b * u m n) ^ 2 := by
    rwa [← spaceDiagonalSquared_dual hab hnm]
  have hndvd2_dual : ¬ p ^ 2 ∣ (w m n * u a b) ^ 2 + (v a b * u m n) ^ 2 := by
    rwa [← spaceDiagonalSquared_dual hab hnm]
  have h2 : p.Coprime (w m n * u a b) ∧ p.Coprime (v a b * u m n) :=
    coprime_summands_of_prime_dvd_add_sq hp hdvd_dual hndvd2_dual
  have h_w1 : p.Coprime (w a b) := (Nat.coprime_mul_iff_right.mp h1.1).1
  have h_u2 : p.Coprime (u m n) := (Nat.coprime_mul_iff_right.mp h1.1).2
  have h_u1 : p.Coprime (u a b) := (Nat.coprime_mul_iff_right.mp h1.2).1
  have h_v2 : p.Coprime (v m n) := (Nat.coprime_mul_iff_right.mp h1.2).2
  have h_w2 : p.Coprime (w m n) := (Nat.coprime_mul_iff_right.mp h2.1).1
  have h_v1 : p.Coprime (v a b) := (Nat.coprime_mul_iff_right.mp h2.2).1
  have h_u1_fac : p.Coprime ((a + b) * (a - b)) := by rwa [← u_eq_mul_add_sub]
  have h_apb : p.Coprime (a + b) := (Nat.coprime_mul_iff_right.mp h_u1_fac).1
  have h_amb : p.Coprime (a - b) := (Nat.coprime_mul_iff_right.mp h_u1_fac).2
  have h_u2_fac : p.Coprime ((m + n) * (m - n)) := by rwa [← u_eq_mul_add_sub]
  have h_mpn : p.Coprime (m + n) := (Nat.coprime_mul_iff_right.mp h_u2_fac).1
  have h_mmn : p.Coprime (m - n) := (Nat.coprime_mul_iff_right.mp h_u2_fac).2
  have h_v1_fac : p.Coprime (2 * (a * b)) := by
    have hv1 : v a b = 2 * (a * b) := by unfold v; ring
    rwa [← hv1]
  have h_ab : p.Coprime (a * b) := (Nat.coprime_mul_iff_right.mp h_v1_fac).2
  have h_a : p.Coprime a := (Nat.coprime_mul_iff_right.mp h_ab).1
  have h_b : p.Coprime b := (Nat.coprime_mul_iff_right.mp h_ab).2
  have h_v2_fac : p.Coprime (2 * (m * n)) := by
    have hv2 : v m n = 2 * (m * n) := by unfold v; ring
    rwa [← hv2]
  have h_mn : p.Coprime (m * n) := (Nat.coprime_mul_iff_right.mp h_v2_fac).2
  have h_m : p.Coprime m := (Nat.coprime_mul_iff_right.mp h_mn).1
  have h_n : p.Coprime n := (Nat.coprime_mul_iff_right.mp h_mn).2
  intro z hz
  simp only [canonicalValues, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_a
  · exact h_b
  · exact h_m
  · exact h_n
  · exact h_apb
  · exact h_amb
  · exact h_mpn
  · exact h_mmn
  · exact h_w1
  · exact h_u1
  · exact h_w2
  · exact h_u2
  · exact h_ab
  · exact h_mn
  · exact h_v1
  · exact h_v2
  · exact h1.1
  · exact h1.2
  · exact h_w1.mul_right h_v2
  · exact h2.2
  · exact h_u1.mul_right h_u2
  · exact h_v1.mul_right h_v2
  · exact h_w1.mul_right h_w2
  · exact h_u1
  · exact h_v1
  · exact h_w1
  · exact h_u2
  · exact h_v2
  · exact h_w2

/-- Any exponent-one prime divisor of `D` is also coprime to the third face diagonal `q`. -/
theorem coprime_faceDiagonal_of_prime_dvd_not_sq_dvd {a b m n q p : ℕ}
    (hab : b ≤ a)
    (hq : q ^ 2 = (v a b * u m n) ^ 2 + (u a b * v m n) ^ 2)
    (hp : p.Prime)
    (hdvd : p ∣ spaceDiagonalSquared a b m n)
    (hndvd2 : ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n) :
    p.Coprime q := by
  have hd : p ∣ q ^ 2 + (u a b * u m n) ^ 2 := by
    rwa [← spaceDiagonalSquared_eq_sq_add_mul_u_sq hab hq]
  have hnd : ¬ p ^ 2 ∣ q ^ 2 + (u a b * u m n) ^ 2 := by
    rwa [← spaceDiagonalSquared_eq_sq_add_mul_u_sq hab hq]
  exact (coprime_summands_of_prime_dvd_add_sq hp hd hnd).1

/-- Fermat/Euler criterion in `ZMod p`: an odd prime dividing `x^2 + y^2` without dividing `x`
satisfies `p % 4 = 1`. -/
lemma prime_mod_four_eq_one_of_dvd_add_sq {p x y : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ x ^ 2 + y ^ 2) (hx : ¬ p ∣ x) :
    p % 4 = 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  by_contra hmod1
  have hp3 : p % 4 = 3 := by omega
  have hk : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : (x : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hsum0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (x ^ 2 + y ^ 2) p).mpr hdvd
  push_cast at hsum0
  have hsq : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
  have hy0 : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx_mul0 : (x : ZMod p) * (x : ZMod p) = 0 := by
      calc
        (x : ZMod p) * (x : ZMod p) = (x : ZMod p) ^ 2 := (sq _).symm
        _ = -((y : ZMod p) ^ 2) := hsq
        _ = 0 := by rw [hy]; ring
    exact hx0 (mul_self_eq_zero.mp hx_mul0)
  have hflt_x : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hflt_y : (y : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hodd_exp : Odd (2 * (p / 4) + 1) := ⟨p / 4, rfl⟩
  have hcalc : (x : ZMod p) ^ (p - 1) = -1 := by
    calc
      (x : ZMod p) ^ (p - 1)
        = ((x : ZMod p) ^ 2) ^ (2 * (p / 4) + 1) := by rw [hk, pow_mul]
      _ = (-((y : ZMod p) ^ 2)) ^ (2 * (p / 4) + 1) := by rw [hsq]
      _ = -(((y : ZMod p) ^ 2) ^ (2 * (p / 4) + 1)) := hodd_exp.neg_pow _
      _ = -((y : ZMod p) ^ (p - 1)) := by rw [← pow_mul, ← hk]
      _ = -1 := by rw [hflt_y]
  have hone_eq_neg : (1 : ZMod p) = -1 := hflt_x.symm.trans hcalc
  have htwo0 : ((2 : ℕ) : ZMod p) = 0 := by
    have h2 : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = -1 + 1 := by congr 1
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using h2
  have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo0
  have hple2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
  omega

/-- Exhaustive mod-3 partition: for every `b ≤ a`, `3` divides `a`, `b`, `a + b`, or `a - b`. -/
lemma three_dvd_canonical_atom {a b : ℕ} (hab : b ≤ a) :
    3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ a + b ∨ 3 ∣ a - b := by
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha3 with ha | ha | ha
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  all_goals
    rcases hb3 with hb | hb | hb
    · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hb))
    all_goals
      first
      | exact Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero (by omega))))
      | exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega))))

/-- Whenever `3 ∣ spaceDiagonalSquared a b m n`, automatically `9 ∣ spaceDiagonalSquared a b m n`. -/
theorem nine_dvd_of_three_dvd_spaceDiagonalSquared {a b m n : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (h3 : 3 ∣ spaceDiagonalSquared a b m n) :
    9 ∣ spaceDiagonalSquared a b m n := by
  by_contra h9
  have hp3 : Nat.Prime 3 := by decide
  have h9' : ¬ 3 ^ 2 ∣ spaceDiagonalSquared a b m n := by simpa using h9
  have hcop := coprime_canonicalValues_of_prime_dvd_not_sq_dvd hab hnm hp3 h3 h9'
  have not_cop_of_dvd : ∀ x : ℕ, 3 ∣ x → ¬ (3 : ℕ).Coprime x :=
    fun x hx hcx => hp3.not_dvd_one (Nat.dvd_gcd (dvd_refl 3) hx |>.trans (by simp [hcx.gcd_eq_one]))
  rcases three_dvd_canonical_atom hab with h | h | h | h
  · exact not_cop_of_dvd a h (hcop a (by simp [canonicalValues]))
  · exact not_cop_of_dvd b h (hcop b (by simp [canonicalValues]))
  · exact not_cop_of_dvd (a + b) h (hcop (a + b) (by simp [canonicalValues]))
  · exact not_cop_of_dvd (a - b) h (hcop (a - b) (by simp [canonicalValues]))

/-- Exhaustive mod-5 partition: for every `b ≤ a`, `5` divides at least one of
`a`, `b`, `a + b`, `a - b`, or `w a b = a^2 + b^2`. -/
lemma five_dvd_canonical_atom {a b : ℕ} (hab : b ≤ a) :
    5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ a + b ∨ 5 ∣ a - b ∨ 5 ∣ w a b := by
  have ha5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases ha5 with ha | ha | ha | ha | ha
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  all_goals
    rcases hb5 with hb | hb | hb | hb | hb
    · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero hb))
    all_goals
      first
      | exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))))
      | exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega))))
      | ( right; right; right; right
          unfold w
          have hqa : a = 5 * (a / 5) + a % 5 := (Nat.div_add_mod a 5).symm
          have hqb : b = 5 * (b / 5) + b % 5 := (Nat.div_add_mod b 5).symm
          rw [ha] at hqa
          rw [hb] at hqb
          apply Nat.dvd_of_mod_eq_zero
          rw [hqa, hqb]
          ring_nf
          omega )

/-- Unconditional proof of Peschmann's empirical observation (Remark 4.9 of arXiv:2605.00573):
`5` never appears as an exponent-one divisor of `spaceDiagonalSquared a b m n`; whenever
`5 ∣ D`, automatically `25 ∣ D`. -/
theorem twentyfive_dvd_of_five_dvd_spaceDiagonalSquared {a b m n : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (h5 : 5 ∣ spaceDiagonalSquared a b m n) :
    25 ∣ spaceDiagonalSquared a b m n := by
  by_contra h25
  have hp5 : Nat.Prime 5 := by decide
  have h25' : ¬ 5 ^ 2 ∣ spaceDiagonalSquared a b m n := by simpa using h25
  have hcop := coprime_canonicalValues_of_prime_dvd_not_sq_dvd hab hnm hp5 h5 h25'
  have not_cop_of_dvd : ∀ x : ℕ, 5 ∣ x → ¬ (5 : ℕ).Coprime x :=
    fun x hx hcx => hp5.not_dvd_one (Nat.dvd_gcd (dvd_refl 5) hx |>.trans (by simp [hcx.gcd_eq_one]))
  rcases five_dvd_canonical_atom hab with h | h | h | h | h
  · exact not_cop_of_dvd a h (hcop a (by simp [canonicalValues]))
  · exact not_cop_of_dvd b h (hcop b (by simp [canonicalValues]))
  · exact not_cop_of_dvd (a + b) h (hcop (a + b) (by simp [canonicalValues]))
  · exact not_cop_of_dvd (a - b) h (hcop (a - b) (by simp [canonicalValues]))
  · exact not_cop_of_dvd (w a b) h (hcop (w a b) (by simp [canonicalValues]))

/-- Every exponent-one prime divisor `p` of `spaceDiagonalSquared a b m n` satisfies
`p % 4 = 1`, `p ≠ 5`, and `13 ≤ p`. -/
theorem mod_four_and_ge_thirteen_of_prime_dvd_not_sq_dvd {a b m n p : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m) (hab_odd : Odd (a - b)) (hnm_odd : Odd (m - n))
    (hp : p.Prime)
    (hdvd : p ∣ spaceDiagonalSquared a b m n)
    (hndvd2 : ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n) :
    p % 4 = 1 ∧ p ≠ 5 ∧ 13 ≤ p := by
  have hoddD : Odd (spaceDiagonalSquared a b m n) :=
    spaceDiagonalSquared_odd hab hnm hab_odd hnm_odd
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hdvd with ⟨k, hk⟩
    rcases hoddD with ⟨t, ht⟩
    omega
  have hcop1 := coprime_summands_of_prime_dvd_add_sq hp hdvd hndvd2
  have hnx : ¬ p ∣ w a b * u m n := hp.coprime_iff_not_dvd.mp hcop1.1
  have hmod4 : p % 4 = 1 := prime_mod_four_eq_one_of_dvd_add_sq hp hp2 hdvd hnx
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hndvd2 (by simpa using twentyfive_dvd_of_five_dvd_spaceDiagonalSquared hab hnm hdvd)
  have hge13 : 13 ≤ p := by
    by_contra hlt
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨
        p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
    rcases hp_cases with h | h | h | h | h | h | h | h | h | h | h
    · exact hp2 h
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hmod4; norm_num at hmod4
    · exact hp5 h
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hp; exact absurd hp (by decide)
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hmod4; norm_num at hmod4
    · rw [h] at hmod4; norm_num at hmod4
  exact ⟨hmod4, hp5, hge13⟩

/-! ## Section 3: Canonical Decomposition `D = g₀^2 (ξ^2 + η^2)` & Proof of Proposition 4.13 -/

lemma gcd_summands_pos {a b m n : ℕ} (hab : b < a) (hnm : n < m) :
    0 < Nat.gcd (w a b * u m n) (u a b * v m n) := by
  have hx : 0 < w a b * u m n := Nat.mul_pos (w_pos hab) (u_pos hnm)
  exact Nat.gcd_pos_of_pos_left _ hx

lemma coprime_div_gcd_summands {a b m n : ℕ} (hab : b < a) (hnm : n < m) :
    Nat.Coprime
      ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n))
      ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) :=
  Nat.coprime_div_gcd_div_gcd (gcd_summands_pos hab hnm)

/-- Peschmann's Lemma 4.10 (Canonical Decomposition): `D = g₀^2 * (ξ^2 + η^2)`. -/
theorem canonical_decomposition (a b m n : ℕ) :
    spaceDiagonalSquared a b m n =
      (Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 *
        (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
          ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2) := by
  unfold spaceDiagonalSquared
  set X := w a b * u m n
  set Y := u a b * v m n
  set g₀ := Nat.gcd X Y
  have hX : g₀ * (X / g₀) = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have hY : g₀ * (Y / g₀) = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  calc
    X ^ 2 + Y ^ 2 = (g₀ * (X / g₀)) ^ 2 + (g₀ * (Y / g₀)) ^ 2 := by rw [hX, hY]
    _ = g₀ ^ 2 * ((X / g₀) ^ 2 + (Y / g₀) ^ 2) := by ring

lemma reduced_norm_odd {a b m n : ℕ}
    (hab : b < a) (hnm : n < m) (hab_odd : Odd (a - b)) (hnm_odd : Odd (m - n)) :
    Odd (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
      ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2) := by
  have hoddD : Odd (spaceDiagonalSquared a b m n) :=
    spaceDiagonalSquared_odd hab.le hnm.le hab_odd hnm_odd
  rw [canonical_decomposition] at hoddD
  exact (Nat.odd_mul.mp hoddD).2

lemma reduced_norm_pos {a b m n : ℕ} (hab : b < a) (hnm : n < m) :
    0 < ((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
      ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 := by
  have hposD : 0 < spaceDiagonalSquared a b m n := spaceDiagonalSquared_pos hab hnm
  rw [canonical_decomposition] at hposD
  exact Nat.pos_of_mul_pos_left hposD

/-- Every positive non-square natural number has at least one prime divisor of odd
`p`-adic valuation. -/
lemma exists_prime_odd_padicValNat_of_forall_ne_sq :
    ∀ N : ℕ, 0 < N → (∀ r : ℕ, N ≠ r ^ 2) → ∃ p : ℕ, p.Prime ∧ Odd (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN hnsq
    by_cases h1 : N = 1
    · exact absurd (by simp [h1] : N = 1 ^ 2) (hnsq 1)
    · have h2 : 2 ≤ N := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have : Fact p.Prime := ⟨hp⟩
      by_cases hp2 : p ^ 2 ∣ N
      · rcases hp2 with ⟨M, hM⟩
        have hp_gt1 : 1 < p := hp.one_lt
        have hp2_gt1 : 1 < p ^ 2 := by nlinarith
        have hM_pos : 0 < M := by
          by_contra hM0
          have hM0' : M = 0 := by omega
          rw [hM0', mul_zero] at hM
          omega
        have hM_lt : M < N := by nlinarith
        have hM_nsq : ∀ r : ℕ, M ≠ r ^ 2 := by
          intro r hr
          apply hnsq (p * r)
          rw [hM, hr]
          ring
        rcases ih M hM_lt hM_pos hM_nsq with ⟨q, hq, hq_odd⟩
        have : Fact q.Prime := ⟨hq⟩
        refine ⟨q, hq, ?_⟩
        have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
        have hM_ne : M ≠ 0 := by omega
        rw [hM, padicValNat.mul hp2_ne hM_ne, padicValNat.pow p 2]
        rcases hq_odd with ⟨k, hk⟩
        refine ⟨padicValNat q p + k, ?_⟩
        omega
      · refine ⟨p, hp, ?_⟩
        rcases hp_dvd with ⟨m, hm⟩
        have hm_ne : m ≠ 0 := by
          intro hm0
          rw [hm0, mul_zero] at hm
          omega
        have hnp_m : ¬ p ∣ m := by
          intro hpm
          rcases hpm with ⟨t, ht⟩
          apply hp2
          refine ⟨t, ?_⟩
          rw [hm, ht]
          ring
        have hval_m : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hnp_m
        have hval_p : padicValNat p p = 1 := padicValNat.self hp.one_lt
        have hval_N : padicValNat p N = 1 := by
          rw [hm, padicValNat.mul hp.ne_zero hm_ne, hval_p, hval_m]
        rw [hval_N]
        exact odd_one

/-- Peschmann's Proposition 4.13: Conjecture E1 (`H1`) implies that for every Master-Hit,
the canonical reduced norm `ξ^2 + η^2` admits a split prime factor `p₀ ≡ 1 (mod 4)` of
odd `p₀`-adic valuation (which therefore also has odd valuation in `D`, obstructing `D`
from being a square). -/
theorem exists_split_blocker_of_H1 (hH1 : H1) {a b m n : ℕ} (hM : IsMasterHit a b m n) :
    ∃ p₀ : ℕ, p₀.Prime ∧ p₀ % 4 = 1 ∧
      Odd (padicValNat p₀
        (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
          ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2)) := by
  rcases hM with ⟨hb, hab, hn, hnm, hcop_ab, hcop_mn, hab_odd, hnm_odd, hq⟩
  have hM' : IsMasterHit a b m n :=
    ⟨hb, hab, hn, hnm, hcop_ab, hcop_mn, hab_odd, hnm_odd, hq⟩
  set g₀ := Nat.gcd (w a b * u m n) (u a b * v m n)
  set ξ := (w a b * u m n) / g₀
  set η := (u a b * v m n) / g₀
  have hpos : 0 < ξ ^ 2 + η ^ 2 := reduced_norm_pos hab hnm
  have hodd_norm : Odd (ξ ^ 2 + η ^ 2) := reduced_norm_odd hab hnm hab_odd hnm_odd
  have hcop_ξη : ξ.Coprime η := coprime_div_gcd_summands hab hnm
  rcases exists_prime_odd_padicValNat_of_forall_ne_sq (ξ ^ 2 + η ^ 2) hpos (hH1 a b m n hM') with
    ⟨p₀, hp₀, hp₀_odd⟩
  have hp₀_dvd : p₀ ∣ ξ ^ 2 + η ^ 2 := by
    by_contra hnd
    have hz : padicValNat p₀ (ξ ^ 2 + η ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd hnd
    rw [hz] at hp₀_odd
    rcases hp₀_odd with ⟨k, hk⟩
    omega
  have hp₀_ne2 : p₀ ≠ 2 := by
    rintro rfl
    rcases hp₀_dvd with ⟨k, hk⟩
    rcases hodd_norm with ⟨t, ht⟩
    omega
  have hnp₀_ξ : ¬ p₀ ∣ ξ := by
    intro hξ
    have hξ2 : p₀ ∣ ξ ^ 2 := dvd_trans hξ (dvd_pow_self ξ (by decide : 2 ≠ 0))
    have hη2 : p₀ ∣ η ^ 2 := (Nat.dvd_add_right hξ2).mp hp₀_dvd
    have hη : p₀ ∣ η := hp₀.dvd_of_dvd_pow hη2
    exact hp₀.not_dvd_one (hcop_ξη.gcd_eq_one ▸ Nat.dvd_gcd hξ hη)
  have hmod4 : p₀ % 4 = 1 :=
    prime_mod_four_eq_one_of_dvd_add_sq hp₀ hp₀_ne2 hp₀_dvd hnp₀_ξ
  exact ⟨p₀, hp₀, hmod4, hp₀_odd⟩

/-- Valuation bridge: a prime `p` with `padicValNat p (ξ^2 + η^2) = 1` and `p.Coprime g₀`
divides `D = g₀^2 (ξ^2 + η^2)` to exponent `1` (`p ∣ D` and `¬ p^2 ∣ D`). -/
lemma dvd_and_not_sq_dvd_of_padicVal_eq_one {a b m n p : ℕ}
    (hab : b < a) (hnm : n < m) (hp : p.Prime)
    (hval : padicValNat p
      (((w a b * u m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2 +
        ((u a b * v m n) / Nat.gcd (w a b * u m n) (u a b * v m n)) ^ 2) = 1)
    (hcop_g0 : p.Coprime (Nat.gcd (w a b * u m n) (u a b * v m n))) :
    p ∣ spaceDiagonalSquared a b m n ∧ ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n := by
  have : Fact p.Prime := ⟨hp⟩
  set g₀ := Nat.gcd (w a b * u m n) (u a b * v m n)
  set R := ((w a b * u m n) / g₀) ^ 2 + ((u a b * v m n) / g₀) ^ 2
  have hR_pos : 0 < R := reduced_norm_pos hab hnm
  have hp_dvd_R : p ∣ R := by
    by_contra hnd
    have hz : padicValNat p R = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have hnp2_R : ¬ p ^ 2 ∣ R := by
    intro hp2
    rcases hp2 with ⟨t, ht⟩
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      omega
    have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have hval_p : padicValNat p p = 1 := padicValNat.self hp.one_lt
    have hval2 : 2 ≤ padicValNat p R := by
      rw [ht, padicValNat.mul hp2_ne ht_ne, padicValNat.pow p 2, hval_p]
      omega
    omega
  have hp_dvd_D : p ∣ spaceDiagonalSquared a b m n := by
    rw [canonical_decomposition]
    exact dvd_mul_of_dvd_right hp_dvd_R (g₀ ^ 2)
  have hnp2_D : ¬ p ^ 2 ∣ spaceDiagonalSquared a b m n := by
    rw [canonical_decomposition]
    intro hp2D
    have hcop_pow : (p ^ 2).Coprime (g₀ ^ 2) := hcop_g0.pow 2 2
    exact hnp2_R (hcop_pow.dvd_of_dvd_mul_left hp2D)
  exact ⟨hp_dvd_D, hnp2_D⟩

/-! ## Section 4: Complete Semi-Scaled `(g₊, g₋)` Structural Theorem (Lemma 6.1 & Prop. 4.17) -/

/-- Complete formalization of Peschmann's Proposition 4.17 and Lemma 6.1 (all four steps):
for coprime opposite-parity pairs `(a, b)` and `(m, n)`, the Gaussian-gcd invariants
`g₊ = gcd(am + bn, an + bm)` and `g₋ = gcd(|am - bn|, |an - bm|)` satisfy
`g₊.Coprime g₋`, `g₊ * g₋ = gcd(u a b, u m n)`, `g₊^2 ∣ D`, and `g₋^2 ∣ D`. -/
theorem gaussian_gcds_structural_identity {a b m n : ℕ}
    (hab : b ≤ a) (hnm : n ≤ m)
    (hcop_ab : a.Coprime b) (hcop_mn : m.Coprime n)
    (hab_odd : Odd (a - b)) (hnm_odd : Odd (m - n)) :
    let gPlus := Nat.gcd (a * m + b * n) (a * n + b * m)
    let gMinus := Int.gcd ((a : ℤ) * m - (b : ℤ) * n) ((a : ℤ) * n - (b : ℤ) * m)
    gPlus.Coprime gMinus ∧
      gPlus * gMinus = Nat.gcd (u a b) (u m n) ∧
      gPlus ^ 2 ∣ spaceDiagonalSquared a b m n ∧
      gMinus ^ 2 ∣ spaceDiagonalSquared a b m n := by
  dsimp only
  set A_nat := a * m + b * n
  set B_nat := a * n + b * m
  set gPlus := Nat.gcd A_nat B_nat
  set A : ℤ := (a : ℤ) * m + (b : ℤ) * n
  set B : ℤ := (a : ℤ) * n + (b : ℤ) * m
  set C : ℤ := (a : ℤ) * m - (b : ℤ) * n
  set D : ℤ := (a : ℤ) * n - (b : ℤ) * m
  set gMinus := Int.gcd C D
  have hA_cast : ((A_nat : ℕ) : ℤ) = A := by simp [A_nat, A]
  have hB_cast : ((B_nat : ℕ) : ℤ) = B := by simp [B_nat, B]
  have hgP_A : (gPlus : ℤ) ∣ A := by
    rw [← hA_cast]
    exact Nat.cast_dvd_cast (Nat.gcd_dvd_left A_nat B_nat)
  have hgP_B : (gPlus : ℤ) ∣ B := by
    rw [← hB_cast]
    exact Nat.cast_dvd_cast (Nat.gcd_dvd_right A_nat B_nat)
  have hgM_C : (gMinus : ℤ) ∣ C := Int.gcd_dvd_left C D
  have hgM_D : (gMinus : ℤ) ∣ D := Int.gcd_dvd_right C D
  have hsq_ab : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab 2
  have hsq_mn : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
  have hu1_Z : ((u a b : ℕ) : ℤ) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
    unfold u; exact Nat.cast_sub hsq_ab
  have hu2_Z : ((u m n : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
    unfold u; exact Nat.cast_sub hsq_mn
  have hgP_dvd : gPlus ∣ Nat.gcd (u a b) (u m n) := by
    have h1 : (gPlus : ℤ) ∣ (a : ℤ) * ((u m n : ℕ) : ℤ) := by
      have heq : (a : ℤ) * ((u m n : ℕ) : ℤ) = (m : ℤ) * A - (n : ℤ) * B := by
        rw [hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgP_A _) (dvd_mul_of_dvd_right hgP_B _)
    have h2 : (gPlus : ℤ) ∣ (b : ℤ) * ((u m n : ℕ) : ℤ) := by
      have heq : (b : ℤ) * ((u m n : ℕ) : ℤ) = (m : ℤ) * B - (n : ℤ) * A := by
        rw [hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgP_B _) (dvd_mul_of_dvd_right hgP_A _)
    have h3 : (gPlus : ℤ) ∣ (m : ℤ) * ((u a b : ℕ) : ℤ) := by
      have heq : (m : ℤ) * ((u a b : ℕ) : ℤ) = (a : ℤ) * A - (b : ℤ) * B := by
        rw [hu1_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgP_A _) (dvd_mul_of_dvd_right hgP_B _)
    have h4 : (gPlus : ℤ) ∣ (n : ℤ) * ((u a b : ℕ) : ℤ) := by
      have heq : (n : ℤ) * ((u a b : ℕ) : ℤ) = (a : ℤ) * B - (b : ℤ) * A := by
        rw [hu1_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgP_B _) (dvd_mul_of_dvd_right hgP_A _)
    have h1N : gPlus ∣ a * u m n := by exact_mod_cast h1
    have h2N : gPlus ∣ b * u m n := by exact_mod_cast h2
    have h3N : gPlus ∣ m * u a b := by exact_mod_cast h3
    have h4N : gPlus ∣ n * u a b := by exact_mod_cast h4
    have hgu2 : gPlus ∣ u m n := by
      have hgcd : gPlus ∣ Nat.gcd (a * u m n) (b * u m n) := Nat.dvd_gcd h1N h2N
      rwa [Nat.gcd_mul_right, hcop_ab.gcd_eq_one, one_mul] at hgcd
    have hgu1 : gPlus ∣ u a b := by
      have hgcd : gPlus ∣ Nat.gcd (m * u a b) (n * u a b) := Nat.dvd_gcd h3N h4N
      rwa [Nat.gcd_mul_right, hcop_mn.gcd_eq_one, one_mul] at hgcd
    exact Nat.dvd_gcd hgu1 hgu2
  have hgM_dvd : gMinus ∣ Nat.gcd (u a b) (u m n) := by
    have h1 : (gMinus : ℤ) ∣ (a : ℤ) * ((u m n : ℕ) : ℤ) := by
      have heq : (a : ℤ) * ((u m n : ℕ) : ℤ) = (m : ℤ) * C - (n : ℤ) * D := by
        rw [hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgM_C _) (dvd_mul_of_dvd_right hgM_D _)
    have h2 : (gMinus : ℤ) ∣ (b : ℤ) * ((u m n : ℕ) : ℤ) := by
      have heq : (b : ℤ) * ((u m n : ℕ) : ℤ) = (n : ℤ) * C - (m : ℤ) * D := by
        rw [hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hgM_C _) (dvd_mul_of_dvd_right hgM_D _)
    have h3 : (gMinus : ℤ) ∣ (m : ℤ) * ((u a b : ℕ) : ℤ) := by
      have heq : (m : ℤ) * ((u a b : ℕ) : ℤ) = (a : ℤ) * C + (b : ℤ) * D := by
        rw [hu1_Z]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hgM_C _) (dvd_mul_of_dvd_right hgM_D _)
    have h4 : (gMinus : ℤ) ∣ (n : ℤ) * ((u a b : ℕ) : ℤ) := by
      have heq : (n : ℤ) * ((u a b : ℕ) : ℤ) = (b : ℤ) * C + (a : ℤ) * D := by
        rw [hu1_Z]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hgM_C _) (dvd_mul_of_dvd_right hgM_D _)
    have h1N : gMinus ∣ a * u m n := by exact_mod_cast h1
    have h2N : gMinus ∣ b * u m n := by exact_mod_cast h2
    have h3N : gMinus ∣ m * u a b := by exact_mod_cast h3
    have h4N : gMinus ∣ n * u a b := by exact_mod_cast h4
    have hgu2 : gMinus ∣ u m n := by
      have hgcd : gMinus ∣ Nat.gcd (a * u m n) (b * u m n) := Nat.dvd_gcd h1N h2N
      rwa [Nat.gcd_mul_right, hcop_ab.gcd_eq_one, one_mul] at hgcd
    have hgu1 : gMinus ∣ u a b := by
      have hgcd : gMinus ∣ Nat.gcd (m * u a b) (n * u a b) := Nat.dvd_gcd h3N h4N
      rwa [Nat.gcd_mul_right, hcop_mn.gcd_eq_one, one_mul] at hgcd
    exact Nat.dvd_gcd hgu1 hgu2
  have hodd_u1 : Odd (u a b) := odd_u_of_le_of_odd_sub hab hab_odd
  have hgP_odd : Odd gPlus := by
    have hd : gPlus ∣ u a b := dvd_trans hgP_dvd (Nat.gcd_dvd_left _ _)
    rcases hd with ⟨t, ht⟩
    rw [ht] at hodd_u1
    exact (Nat.odd_mul.mp hodd_u1).1
  have hcop_PM : gPlus.Coprime gMinus := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpP hpM
    have hp_odd : Odd p := by
      rcases hpP with ⟨t, ht⟩
      rw [ht] at hgP_odd
      exact (Nat.odd_mul.mp hgP_odd).1
    have hp_cop2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h2p => by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2p
      have hp_ge2 : 2 ≤ p := hp.two_le
      rcases hp_odd with ⟨t, ht⟩
      omega)
    have hpA : (p : ℤ) ∣ A := dvd_trans (by exact_mod_cast hpP) hgP_A
    have hpB : (p : ℤ) ∣ B := dvd_trans (by exact_mod_cast hpP) hgP_B
    have hpC : (p : ℤ) ∣ C := dvd_trans (by exact_mod_cast hpM) hgM_C
    have hpD : (p : ℤ) ∣ D := dvd_trans (by exact_mod_cast hpM) hgM_D
    have hp_2am : p ∣ 2 * (a * m) := by
      have hz : (p : ℤ) ∣ 2 * ((a : ℤ) * m) := by
        have heq : 2 * ((a : ℤ) * m) = A + C := by ring
        rw [heq]; exact dvd_add hpA hpC
      exact_mod_cast hz
    have hp_2an : p ∣ 2 * (a * n) := by
      have hz : (p : ℤ) ∣ 2 * ((a : ℤ) * n) := by
        have heq : 2 * ((a : ℤ) * n) = B + D := by ring
        rw [heq]; exact dvd_add hpB hpD
      exact_mod_cast hz
    have hp_2bn : p ∣ 2 * (b * n) := by
      have hz : (p : ℤ) ∣ 2 * ((b : ℤ) * n) := by
        have heq : 2 * ((b : ℤ) * n) = A - C := by ring
        rw [heq]; exact dvd_sub hpA hpC
      exact_mod_cast hz
    have hp_2bm : p ∣ 2 * (b * m) := by
      have hz : (p : ℤ) ∣ 2 * ((b : ℤ) * m) := by
        have heq : 2 * ((b : ℤ) * m) = B - D := by ring
        rw [heq]; exact dvd_sub hpB hpD
      exact_mod_cast hz
    have hp_am : p ∣ a * m := hp_cop2.dvd_of_dvd_mul_left hp_2am
    have hp_an : p ∣ a * n := hp_cop2.dvd_of_dvd_mul_left hp_2an
    have hp_bm : p ∣ b * m := hp_cop2.dvd_of_dvd_mul_left hp_2bm
    have hp_bn : p ∣ b * n := hp_cop2.dvd_of_dvd_mul_left hp_2bn
    have hp_a : p ∣ a := by
      have hgcd : p ∣ Nat.gcd (a * m) (a * n) := Nat.dvd_gcd hp_am hp_an
      rwa [Nat.gcd_mul_left, hcop_mn.gcd_eq_one, mul_one] at hgcd
    have hp_b : p ∣ b := by
      have hgcd : p ∣ Nat.gcd (b * m) (b * n) := Nat.dvd_gcd hp_bm hp_bn
      rwa [Nat.gcd_mul_left, hcop_mn.gcd_eq_one, mul_one] at hgcd
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hp_a hp_b)
  have hmul_dvd : gPlus * gMinus ∣ Nat.gcd (u a b) (u m n) :=
    hcop_PM.mul_dvd_of_dvd_of_dvd hgP_dvd hgM_dvd
  have hdvd_mul : Nat.gcd (u a b) (u m n) ∣ gPlus * gMinus := by
    set g := Nat.gcd (u a b) (u m n)
    have hg1 : (g : ℤ) ∣ ((u a b : ℕ) : ℤ) := Nat.cast_dvd_cast (Nat.gcd_dvd_left _ _)
    have hg2 : (g : ℤ) ∣ ((u m n : ℕ) : ℤ) := Nat.cast_dvd_cast (Nat.gcd_dvd_right _ _)
    have hgAC : (g : ℤ) ∣ A * C := by
      have heq : A * C = (m : ℤ) ^ 2 * ((u a b : ℕ) : ℤ) + (b : ℤ) ^ 2 * ((u m n : ℕ) : ℤ) := by
        rw [hu1_Z, hu2_Z]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hgAD : (g : ℤ) ∣ A * D := by
      have heq : A * D = ((m : ℤ) * n) * ((u a b : ℕ) : ℤ) - ((a : ℤ) * b) * ((u m n : ℕ) : ℤ) := by
        rw [hu1_Z, hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hgBC : (g : ℤ) ∣ B * C := by
      have heq : B * C = ((m : ℤ) * n) * ((u a b : ℕ) : ℤ) + ((a : ℤ) * b) * ((u m n : ℕ) : ℤ) := by
        rw [hu1_Z, hu2_Z]; ring
      rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hgBD : (g : ℤ) ∣ B * D := by
      have heq : B * D = (n : ℤ) ^ 2 * ((u a b : ℕ) : ℤ) - (b : ℤ) ^ 2 * ((u m n : ℕ) : ℤ) := by
        rw [hu1_Z, hu2_Z]; ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
    have hbez1 : (gPlus : ℤ) = A * Nat.gcdA A_nat B_nat + B * Nat.gcdB A_nat B_nat := by
      rw [← hA_cast, ← hB_cast]
      exact Nat.gcd_eq_gcd_ab A_nat B_nat
    have hbez2 : (gMinus : ℤ) = C * Int.gcdA C D + D * Int.gcdB C D :=
      Int.gcd_eq_gcd_ab C D
    have hg_prodZ : (g : ℤ) ∣ ((gPlus * gMinus : ℕ) : ℤ) := by
      push_cast
      rw [hbez1, hbez2]
      have hexp :
          (A * Nat.gcdA A_nat B_nat + B * Nat.gcdB A_nat B_nat) *
            (C * Int.gcdA C D + D * Int.gcdB C D) =
          (A * C) * (Nat.gcdA A_nat B_nat * Int.gcdA C D) +
          (A * D) * (Nat.gcdA A_nat B_nat * Int.gcdB C D) +
          (B * C) * (Nat.gcdB A_nat B_nat * Int.gcdA C D) +
          (B * D) * (Nat.gcdB A_nat B_nat * Int.gcdB C D) := by ring
      rw [hexp]
      exact dvd_add (dvd_add (dvd_add
        (dvd_mul_of_dvd_left hgAC _)
        (dvd_mul_of_dvd_left hgAD _))
        (dvd_mul_of_dvd_left hgBC _))
        (dvd_mul_of_dvd_left hgBD _)
    exact_mod_cast hg_prodZ
  have sq_dvd_D_of_dvd_gcd : ∀ k : ℕ, k ∣ Nat.gcd (u a b) (u m n) →
      k ^ 2 ∣ spaceDiagonalSquared a b m n := by
    intro k hk
    have hu1 : k ∣ u a b := dvd_trans hk (Nat.gcd_dvd_left _ _)
    have hu2 : k ∣ u m n := dvd_trans hk (Nat.gcd_dvd_right _ _)
    have hX : k ^ 2 ∣ (w a b * u m n) ^ 2 :=
      pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hu2 _) 2
    have hY : k ^ 2 ∣ (u a b * v m n) ^ 2 :=
      pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hu1 _) 2
    exact dvd_add hX hY
  exact ⟨hcop_PM, Nat.dvd_antisymm hmul_dvd hdvd_mul,
    sq_dvd_D_of_dvd_gcd gPlus hgP_dvd, sq_dvd_D_of_dvd_gcd gMinus hgM_dvd⟩

/-! ## Section 5: Saunderson Algebraic Family, Elliptic Lift & Certified Counterexample Witnesses -/

/-- Universal Saunderson Euler-brick identities: for any Pythagorean triple `U^2 + V^2 = W^2`,
the Saunderson edges `x = U(3V^2 - U^2)`, `y = V(3U^2 - V^2)`, `z = 4UVW` have three explicit
polynomial face diagonals and space-diagonal square `W^2 (W^4 + 16 U^2 V^2)`. -/
theorem saunderson_family_identities {U V W : ℤ} (hpyth : U ^ 2 + V ^ 2 = W ^ 2) :
    (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (V * (3 * U ^ 2 - V ^ 2)) ^ 2 = (W ^ 3) ^ 2 ∧
      (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (4 * U * V * W) ^ 2 = (U * (U ^ 2 + 5 * V ^ 2)) ^ 2 ∧
      (V * (3 * U ^ 2 - V ^ 2)) ^ 2 + (4 * U * V * W) ^ 2 = (V * (5 * U ^ 2 + V ^ 2)) ^ 2 ∧
      (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (V * (3 * U ^ 2 - V ^ 2)) ^ 2 + (4 * U * V * W) ^ 2 =
        W ^ 2 * (W ^ 4 + 16 * U ^ 2 * V ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (V * (3 * U ^ 2 - V ^ 2)) ^ 2
        = (U ^ 2 + V ^ 2) ^ 3 := by ring
      _ = (W ^ 2) ^ 3 := by rw [hpyth]
      _ = (W ^ 3) ^ 2 := by ring
  · calc
      (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (4 * U * V * W) ^ 2
        = U ^ 2 * (3 * V ^ 2 - U ^ 2) ^ 2 + 16 * U ^ 2 * V ^ 2 * W ^ 2 := by ring
      _ = U ^ 2 * (3 * V ^ 2 - U ^ 2) ^ 2 + 16 * U ^ 2 * V ^ 2 * (U ^ 2 + V ^ 2) := by rw [← hpyth]
      _ = (U * (U ^ 2 + 5 * V ^ 2)) ^ 2 := by ring
  · calc
      (V * (3 * U ^ 2 - V ^ 2)) ^ 2 + (4 * U * V * W) ^ 2
        = V ^ 2 * (3 * U ^ 2 - V ^ 2) ^ 2 + 16 * U ^ 2 * V ^ 2 * W ^ 2 := by ring
      _ = V ^ 2 * (3 * U ^ 2 - V ^ 2) ^ 2 + 16 * U ^ 2 * V ^ 2 * (U ^ 2 + V ^ 2) := by rw [← hpyth]
      _ = (V * (5 * U ^ 2 + V ^ 2)) ^ 2 := by ring
  · calc
      (U * (3 * V ^ 2 - U ^ 2)) ^ 2 + (V * (3 * U ^ 2 - V ^ 2)) ^ 2 + (4 * U * V * W) ^ 2
        = (U ^ 2 + V ^ 2) ^ 3 + 16 * U ^ 2 * V ^ 2 * W ^ 2 := by ring
      _ = (W ^ 2) ^ 3 + 16 * U ^ 2 * V ^ 2 * W ^ 2 := by rw [hpyth]
      _ = W ^ 2 * (W ^ 4 + 16 * U ^ 2 * V ^ 2) := by ring

/-- Explicit Weierstrass-to-quartic lift for Peschmann's elliptic fibration `E_{m,n}`
(Lemma 3.1 of arXiv:2605.00573): every rational point `(X, Y)` on
`Y^2 = (X + B) * (X^2 - 4 * γ^4)` (`B = 4 U₂^2 - 2 γ^2`, `γ = V₂ ≠ 0`, `Y ≠ 0`) lifts via
`t = 2 * γ * (X + B) / Y` and `s = t^2 * X / (2 * γ) - γ` to a rational solution of the
Master-Hit genus-one quartic `s^2 = γ^2 * t^4 + B * t^2 + γ^2`. -/
theorem weierstrass_lift_master_quartic {γ B X Y : ℚ}
    (hγ : γ ≠ 0) (hY : Y ≠ 0)
    (hE : Y ^ 2 = (X + B) * (X ^ 2 - 4 * γ ^ 4)) :
    let t := 2 * γ * (X + B) / Y
    let s := t ^ 2 * X / (2 * γ) - γ
    s ^ 2 = γ ^ 2 * t ^ 4 + B * t ^ 2 + γ ^ 2 := by
  dsimp only
  have hY2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  have ht2 : (2 * γ * (X + B) / Y) ^ 2 = 4 * γ ^ 2 * (X + B) ^ 2 / Y ^ 2 := by ring
  have ht4 : (2 * γ * (X + B) / Y) ^ 4 = (4 * γ ^ 2 * (X + B) ^ 2 / Y ^ 2) ^ 2 := by ring
  have hE2 : Y ^ 4 = ((X + B) * (X ^ 2 - 4 * γ ^ 4)) ^ 2 := by
    calc
      Y ^ 4 = (Y ^ 2) ^ 2 := by ring
      _ = ((X + B) * (X ^ 2 - 4 * γ ^ 4)) ^ 2 := by rw [hE]
  rw [ht2, ht4]
  field_simp [hY2, h2γ]
  rw [hE, hE2]
  ring

/-- Unconditional verification of Conjecture 4.1 on the smallest Saunderson single-blocker
Master-Hit `(46, 9, 24, 13)` (`id = 167` in Peschmann's ancillary `single_blocker_hits.csv`),
with unique exponent-one blocker prime `p = 86161 = (3^2 + 2^2)^4 + 16 * 5^2 * 12^2`. -/
theorem main_saunderson_46_9_24_13 :
    IsMasterHit 46 9 24 13 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ spaceDiagonalSquared 46 9 24 13 ∧
        ¬ p ^ 2 ∣ spaceDiagonalSquared 46 9 24 13 ∧
        ∀ z ∈ canonicalValues 46 9 24 13, p.Coprime z := by
  have hM : IsMasterHit 46 9 24 13 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨18, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1313796, by norm_num [u, v]⟩⟩
  refine ⟨hM, 86161, by norm_num, ?_, ?_, ?_⟩
  · norm_num [spaceDiagonalSquared, u, v, w]
  · norm_num [spaceDiagonalSquared, u, v, w]
  · exact coprime_canonicalValues_of_prime_dvd_not_sq_dvd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [spaceDiagonalSquared, u, v, w])
      (by norm_num [spaceDiagonalSquared, u, v, w])

/-- Formal certification of Peschmann's Remark 4.4 phenomenon on `(55, 48, 44, 9)` (hit 200):
its smallest outside-`P` blocker `13` has odd multiplicity `3` (`13^3 ∣ D` and `¬ 13^4 ∣ D`),
refuting the naive smallest-blocker-has-exponent-1 strengthening, while `p = 61` provides the
true exponent-one blocker required by Conjecture 4.1. -/
theorem remark_4_4_witness_55_48_44_9 :
    IsMasterHit 55 48 44 9 ∧
      13 ^ 3 ∣ spaceDiagonalSquared 55 48 44 9 ∧
      ¬ 13 ^ 4 ∣ spaceDiagonalSquared 55 48 44 9 ∧
      (∀ z ∈ canonicalValues 55 48 44 9, (13 : ℕ).Coprime z) ∧
      (61 : ℕ).Prime ∧ 61 ∣ spaceDiagonalSquared 55 48 44 9 ∧
      ¬ 61 ^ 2 ∣ spaceDiagonalSquared 55 48 44 9 ∧
      (∀ z ∈ canonicalValues 55 48 44 9, (61 : ℕ).Coprime z) := by
  refine ⟨?_, by norm_num [spaceDiagonalSquared, u, v, w],
    by norm_num [spaceDiagonalSquared, u, v, w], ?_, by norm_num,
    by norm_num [spaceDiagonalSquared, u, v, w],
    by norm_num [spaceDiagonalSquared, u, v, w], ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨3, by norm_num⟩, ⟨17, by norm_num⟩, ⟨9811032, by norm_num [u, v]⟩⟩
  · intro z hz
    simp only [canonicalValues, u, v, w, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact coprime_canonicalValues_of_prime_dvd_not_sq_dvd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [spaceDiagonalSquared, u, v, w])
      (by norm_num [spaceDiagonalSquared, u, v, w])

/-- Formal certification that `gcd(g₀, ξ^2 + η^2) > 1` occurs on genuine Master-Hits:
for `(96, 91, 13, 4)`, `g₀ = 17` divides `ξ^2 + η^2` to odd power `17^3` (`17^5 ∣ D`),
demonstrating that `p.Coprime g₀` in `H2` is non-redundant, while `p = 29` is an
unramified exponent-one blocker. -/
theorem noncoprime_g0_reduced_norm_witness_96_91_13_4 :
    IsMasterHit 96 91 13 4 ∧
      Nat.gcd (w 96 91 * u 13 4) (u 96 91 * v 13 4) = 17 ∧
      17 ^ 3 ∣ (((w 96 91 * u 13 4) / 17) ^ 2 + ((u 96 91 * v 13 4) / 17) ^ 2) ∧
      (29 : ℕ).Prime ∧ 29 ∣ spaceDiagonalSquared 96 91 13 4 ∧
      ¬ 29 ^ 2 ∣ spaceDiagonalSquared 96 91 13 4 ∧
      (∀ z ∈ canonicalValues 96 91 13 4, (29 : ℕ).Coprime z) := by
  refine ⟨?_, by norm_num [u, v, w], by norm_num [u, v, w], by norm_num,
    by norm_num [spaceDiagonalSquared, u, v, w],
    by norm_num [spaceDiagonalSquared, u, v, w], ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨2674984, by norm_num [u, v]⟩⟩
  · exact coprime_canonicalValues_of_prime_dvd_not_sq_dvd (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [spaceDiagonalSquared, u, v, w])
      (by norm_num [spaceDiagonalSquared, u, v, w])

/-! ## Section 6: Final Assembly of the Reduction Theorem -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_00573.main := by
  intro hH1 hH2 a b m n hM
  have hsplit := exists_split_blocker_of_H1 hH1 hM
  rcases hH2 a b m n hM hsplit with ⟨p, hp, hval, hcop_g0⟩
  rcases hM with ⟨_, hab, _, hnm, _, _, _, _, _⟩
  rcases dvd_and_not_sq_dvd_of_padicVal_eq_one hab hnm hp hval hcop_g0 with ⟨hdvd, hndvd2⟩
  refine ⟨p, hp, hdvd, hndvd2, ?_⟩
  exact coprime_canonicalValues_of_prime_dvd_not_sq_dvd hab.le hnm.le hp hdvd hndvd2

end OMA.R_arxiv_2605_00573_R1
