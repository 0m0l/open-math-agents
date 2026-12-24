import OMAStatements.S_mo_91350

/-!
# A local obstruction for the Wagstaff quartic test

For prime W = (2^p+1)/3 with p congruent to 1 mod 4, quadratic
reciprocity makes 5 a square modulo W. The two roots of x² - x - 1
then represent the even-indexed Lucas trace by the sum of their powers.
Fermat's theorem gives the test congruence. Conversely, the penultimate
quadratic trace of any passing candidate is a square root of 5 modulo W.
Thus a nonsplit prime divisor rules out a candidate immediately. The
remaining cases concern squarefree candidates and repeated prime factors.

Source: https://mathoverflow.net/questions/91350
Credit: pedja (question), Zander (quadratic recurrence reformulation), Tony Reix (necessary direction).
-/

namespace OMA.R_mo_91350_R1

open OMA.S_mo_91350 (S)

private def wag (p : ℕ) : ℕ := (2 ^ p + 1) / 3

private def trace (n : ℕ) : ℤ :=
  match n with
  | 0 => 3
  | k + 1 => trace k ^ 2 - 2

private theorem pow_split {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℕ) ^ p = 2 ^ (p - 1) * 2 := by
  rw [← pow_succ, show p - 1 + 1 = p by omega]

private theorem wag_info {p : ℕ} (hp : 5 ≤ p) (hp4 : p % 4 = 1) :
    3 * wag p = 2 ^ p + 1 ∧ (wag p) % 2 = 1 ∧ (wag p) % 5 = 1 := by
  have hpow : (2 : ℕ) ^ p = 16 ^ (p / 4) * 2 := by
    calc
      (2 : ℕ) ^ p = 2 ^ (4 * (p / 4) + 1) := congrArg (fun e : ℕ => 2 ^ e) (by omega)
      _ = 16 ^ (p / 4) * 2 := by rw [pow_add, pow_mul]; norm_num
  have h3 : (2 ^ p + 1 : ℕ) % 3 = 0 := by
    rw [hpow]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have h5 : (2 ^ p + 1 : ℕ) % 5 = 3 := by
    rw [hpow]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have h2 : (2 ^ p + 1 : ℕ) % 2 = 1 := by rw [pow_split (by omega)]; omega
  have hw : 3 * wag p = 2 ^ p + 1 := by unfold wag; omega
  exact ⟨hw, by omega, by omega⟩

private theorem paired_trace {R : Type} [CommRing R] (a b : R)
    (hsum : a + b = 1) (hprod : a * b = -1) (n : ℕ) :
    (trace n : R) = (a ^ 2) ^ (2 ^ n) + (b ^ 2) ^ (2 ^ n) := by
  have hs : a ^ 2 + b ^ 2 = 3 := by
    calc
      a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by ring
      _ = 3 := by rw [hsum, hprod]; ring
  have hp : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hprod]; ring
  induction n with
  | zero => simpa [trace] using hs.symm
  | succ n ih =>
    have h : (a ^ 2) ^ (2 ^ n) * (b ^ 2) ^ (2 ^ n) = 1 := by rw [← mul_pow, hp, one_pow]
    simp only [trace, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ih, pow_succ (2 : ℕ) n, pow_mul]
    calc
      ((a ^ 2) ^ (2 ^ n) + (b ^ 2) ^ (2 ^ n)) ^ 2 - 2 =
          ((a ^ 2) ^ (2 ^ n)) ^ 2 + ((b ^ 2) ^ (2 ^ n)) ^ 2 +
          2 * ((a ^ 2) ^ (2 ^ n) * (b ^ 2) ^ (2 ^ n) - 1) := by ring
      _ = _ := by rw [h]; ring

private theorem two_mul_inv {N : ℕ} (hN : N % 2 = 1) :
    (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 := by
  exact ZMod.coe_mul_inv_eq_one 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))

private theorem twice_quartic {N : ℕ} (hN : N % 2 = 1) (i : ℕ) :
    2 * S N i = (trace (2 * i) : ZMod N) := by
  have hunit := two_mul_inv hN
  induction i with
  | zero =>
    simp only [S, trace, Int.cast_ofNat]
    linear_combination (3 : ZMod N) * hunit
  | succ i ih =>
    simp only [S]
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    simp only [trace, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
    rw [← ih]
    ring

private theorem test_iff {p : ℕ} (hp4 : p % 4 = 1) (hN : wag p % 2 = 1) :
    S (wag p) ((p - 1) / 2) = 3 * (2 : ZMod (wag p))⁻¹ ↔
      (trace (p - 1) : ZMod (wag p)) = 3 := by
  have hunit := two_mul_inv hN
  have h := twice_quartic hN ((p - 1) / 2)
  rw [show 2 * ((p - 1) / 2) = p - 1 by omega] at h
  have hc : (2 : ZMod (wag p)) * (3 * (2 : ZMod (wag p))⁻¹) = 3 := by
    linear_combination (3 : ZMod (wag p)) * hunit
  constructor
  · intro ht
    rw [ht, hc] at h
    exact h.symm
  · intro ht
    have eq : (2 : ZMod (wag p)) * S (wag p) ((p - 1) / 2) =
        2 * (3 * (2 : ZMod (wag p))⁻¹) := by rw [h, ht, hc]
    calc
      _ = (2 : ZMod (wag p))⁻¹ * (2 * S (wag p) ((p - 1) / 2)) := by
        rw [← mul_assoc, mul_comm ((2 : ZMod (wag p))⁻¹), hunit, one_mul]
      _ = (2 : ZMod (wag p))⁻¹ * (2 * (3 * (2 : ZMod (wag p))⁻¹)) :=
        congrArg (fun x : ZMod (wag p) => (2 : ZMod (wag p))⁻¹ * x) eq
      _ = _ := by rw [← mul_assoc, mul_comm ((2 : ZMod (wag p))⁻¹), hunit, one_mul]

private theorem prime_passes {p : ℕ} (hp : 5 ≤ p) (hp4 : p % 4 = 1)
    (hN : (wag p).Prime) : (trace (p - 1) : ZMod (wag p)) = 3 := by
  obtain ⟨hwn, hNodd, hNmod5⟩ := wag_info hp hp4
  let N := wag p
  have : Fact N.Prime := ⟨hN⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hN2 : N ≠ 2 := by change N % 2 = 1 at hNodd; omega
  have hreduce : (N : ZMod 5) = 1 := by
    change N % 5 = 1 at hNmod5
    rw [← ZMod.natCast_mod N 5, hNmod5]
    norm_num
  have square : IsSquare (5 : ZMod N) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := N) rfl hN2).mp
    rw [hreduce]
    exact ⟨1, by norm_num⟩
  obtain ⟨d, hd⟩ := square
  have hd' : d ^ 2 = (5 : ZMod N) := by simpa [pow_two] using hd.symm
  have hz2 : (2 : ZMod N) ≠ 0 := by
    rw [← Nat.cast_two]
    intro hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 N).mp hz)
    exact hN2 (by have := hN.two_le; omega)
  let a : ZMod N := (1 + d) / 2
  let b : ZMod N := (1 - d) / 2
  have hs : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hab : a * b = -1 := by
    dsimp [a, b]
    field_simp
    linear_combination -hd'
  have ha : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact one_ne_zero (neg_eq_zero.mp hab.symm)
  have hb : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact one_ne_zero (neg_eq_zero.mp hab.symm)
  have hexp : 2 * 2 ^ (p - 1) = 3 * (N - 1) + 2 := by
    rw [pow_split (by omega)] at hwn
    change 3 * N = _ at hwn
    omega
  change (trace (p - 1) : ZMod N) = 3
  rw [paired_trace a b hs hab, ← pow_mul, ← pow_mul, hexp, pow_add, pow_add,
    mul_comm 3 (N - 1), pow_mul, pow_mul, ZMod.pow_card_sub_one_eq_one ha,
    ZMod.pow_card_sub_one_eq_one hb, one_pow, one_mul, one_mul]
  calc
    a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by ring
    _ = 3 := by rw [hs, hab]; ring

private theorem pass_maps {N d : ℕ} (hdiv : d ∣ N) {i : ℕ}
    (h : (trace i : ZMod N) = 3) :
    (trace i : ZMod d) = 3 := by
  let f := ZMod.castHom hdiv (ZMod d)
  simpa only [map_intCast, map_ofNat] using congrArg f h

private theorem split_at_factors {p : ℕ} (hp : 5 ≤ p)
    (h : (trace (p - 1) : ZMod (wag p)) = 3) {q : ℕ} (hdiv : q ∣ wag p) :
    IsSquare (5 : ZMod q) := by
  have hq := pass_maps hdiv h
  rw [show p - 1 = (p - 2) + 1 by omega] at hq
  change ((trace (p - 2) ^ 2 - 2 : ℤ) : ZMod q) = 3 at hq
  refine ⟨(trace (p - 2) : ZMod q), ?_⟩
  push_cast at hq
  rw [← pow_two]
  linear_combination -hq

private theorem local_branches {q : ℕ} [Fact q.Prime] {i : ℕ} (a b : ZMod q)
    (hsum : a + b = 1) (hprod : a * b = -1) (hpass : (trace i : ZMod q) = 3) :
    (a ^ 2) ^ (2 ^ i) = a ^ 2 ∨ (a ^ 2) ^ (2 ^ i) = b ^ 2 := by
  let u := a ^ 2
  let v := b ^ 2
  let z := u ^ (2 ^ i)
  let w := v ^ (2 ^ i)
  have hu : u + v = 3 := by
    change a ^ 2 + b ^ 2 = 3
    calc
      a ^ 2 + b ^ 2 = (a + b) ^ 2 - 2 * (a * b) := by ring
      _ = 3 := by rw [hsum, hprod]; ring
  have huv : u * v = 1 := by dsimp [u, v]; rw [← mul_pow, hprod]; ring
  have hz : z + w = 3 := (paired_trace a b hsum hprod i).symm.trans hpass
  have hzw : z * w = 1 := by dsimp [z,w]; rw [← mul_pow, huv, one_pow]
  have he : (z - u) * (z - v) = 0 := by
    linear_combination z * (hz - hu) + huv - hzw
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

/-- In the squarefree case, one split prime factor must fail both power equalities. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (wag p).Prime → Squarefree (wag p) →
    (∀ q : ℕ, q.Prime → q ∣ wag p → IsSquare (5 : ZMod q)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ wag p ∧
      ∃ a b : ZMod q, a + b = 1 ∧ a * b = -1 ∧
        (a ^ 2) ^ (2 ^ (p - 1)) ≠ a ^ 2 ∧ (a ^ 2) ^ (2 ^ (p - 1)) ≠ b ^ 2

/-- When a prime factor is repeated, a local prime-power trace can certify failure. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (wag p).Prime → ¬ Squarefree (wag p) →
    (∀ q : ℕ, q.Prime → q ∣ wag p → IsSquare (5 : ZMod q)) →
    ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ q ^ k ∣ wag p ∧ (trace (p - 1) : ZMod (q ^ k)) ≠ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_91350.main := by
  intro h1 h2 p pp hp4
  have hp : 5 ≤ p := by have := pp.two_le; omega
  obtain ⟨_, hodd, _⟩ := wag_info hp hp4
  change (wag p).Prime ↔ S (wag p) ((p - 1) / 2) = 3 * (2 : ZMod (wag p))⁻¹
  rw [test_iff hp4 hodd]
  constructor
  · exact prime_passes hp hp4
  · intro passes
    by_contra hn
    have split (q : ℕ) (_ : q.Prime) (hq : q ∣ wag p) : IsSquare (5 : ZMod q) :=
      split_at_factors hp passes hq
    by_cases hsq : Squarefree (wag p)
    · obtain ⟨q, hq, hqd, a, b, ha, hb, hna, hnb⟩ := h1 p pp hp4 hn hsq split
      have : Fact q.Prime := ⟨hq⟩
      exact (local_branches a b ha hb (pass_maps hqd passes)).elim hna hnb
    · obtain ⟨q, k, _, _, hd, hfail⟩ := h2 p pp hp4 hn hsq split
      exact hfail (pass_maps hd passes)

end OMA.R_mo_91350_R1
