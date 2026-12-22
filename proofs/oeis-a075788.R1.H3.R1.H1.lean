import OMAReductions.R_oeis_a075788_R1_H3_R1
import Mathlib

/-!
# Step `oeis-a075788.R1.H3.R1.H1`: nine Mordell equations

For `k ∈ {14, 34, 42, 50, 58, 70, 78, 86, 90}`, `x^2 = y^3 + k` has no solution in natural numbers.

* Eight values (all but `50`): after `y` is fixed modulo `8` (and modulo the odd primes of the
  relevant discriminants), write `m^3 x^2 + E = (m y + c)(m^2 y^2 - m c y + c^2)` with
  `E = c^3 - m^3 k`, `-m E = s^2 e`. Every prime `p` dividing a positive odd factor `N` coprime to
  `s` has `(e | p) = 1`, so `J(e | N) = 1`; but `N` lies in a residue class with `J(e | N) = -1`.
  The certificates `(m, c, factor, s, e)` were found by a computer search; the case split is
  generated mechanically, every step checked by Lean (`decide` on `ZMod`, `norm_num` for the
  Jacobi symbols).
* `k = 50`: a cube descent in `ℤ√2` (norm-Euclidean, proved here). `x + 5√2` and `x - 5√2` are
  coprime, so `x + 5√2 = u γ^3` with `u = ±(1 + √2)^m` (units via the Pell equation, fundamental
  solution `3 + 2√2`). For `m ≡ 0 (mod 3)` the `√2`-coefficient forces `x = 7`, `y^3 = -1`; for
  `m ≡ 1, 2` the coefficient equation has no solution modulo `5`.
-/

namespace A075788Mordell

theorem jac_one (D : ℤ) (N : ℕ) (hodd : Odd N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → IsSquare (D : ZMod p) ∧ (D : ZMod p) ≠ 0) :
    jacobiSym D N = 1 := by
  induction N using Nat.recOnMul with
  | zero => exact absurd hodd (by decide)
  | one => exact jacobiSym.one_right D
  | prime p hp =>
    have := Fact.mk hp
    obtain ⟨hsq, hne⟩ := h p hp dvd_rfl
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff p hne).mpr hsq
  | mul a b iha ihb =>
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp hodd
    rw [jacobiSym.mul_right' D (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at ha)).ne'
      (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hb)).ne',
      iha ha (fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b)),
      ihb hb (fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a)), mul_one]

theorem obstruct (u s e : ℤ) (N : ℕ) (hodd : Odd N)
    (hdiv : (N : ℤ) ∣ u ^ 2 - s ^ 2 * e)
    (hcop : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s * e)
    (hJ : jacobiSym e N = -1) : False := by
  have h1 : jacobiSym e N = 1 := by
    apply jac_one e N hodd
    intro p hp hpN
    have := Fact.mk hp
    have hse := hcop p hp hpN
    have hs : (s : ZMod p) ≠ 0 := fun h0 =>
      hse (Dvd.dvd.mul_right ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h0) e)
    have he : (e : ZMod p) ≠ 0 := fun h0 =>
      hse (Dvd.dvd.mul_left ((ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp h0) s)
    have hz : ((u ^ 2 - s ^ 2 * e : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_trans (by exact_mod_cast hpN) hdiv)
    push_cast at hz
    refine ⟨⟨(u : ZMod p) * (s : ZMod p)⁻¹, ?_⟩, he⟩
    have hss : (s : ZMod p) * (s : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hs
    linear_combination (-(s : ZMod p)⁻¹ ^ 2) * hz
      - (e : ZMod p) * (1 + (s : ZMod p) * (s : ZMod p)⁻¹) * hss
  rw [h1] at hJ; norm_num at hJ

/-- As `obstruct`, needing coprimality only to `s` (coprimality to `e` follows from `J(e | N) ≠ 0`). -/
theorem obstruct2 (u s e : ℤ) (N : ℕ) (hodd : Odd N)
    (hdiv : (N : ℤ) ∣ u ^ 2 - s ^ 2 * e)
    (hs : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s)
    (hJ : jacobiSym e N = -1) : False := by
  apply obstruct u s e N hodd hdiv _ hJ
  intro p hp hpN hse
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hse with h | h
  · exact hs p hp hpN h
  · have : NeZero N := ⟨by rintro rfl; exact absurd hodd (by decide)⟩
    have h0 : jacobiSym e N = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hg
      have hd := Int.dvd_gcd h (Int.natCast_dvd_natCast.mpr hpN)
      rw [hg] at hd
      have h1 : p ∣ 1 := by simpa using hd
      exact hp.ne_one (Nat.dvd_one.mp h1)
    rw [h0] at hJ; norm_num at hJ

/-- One certificate: `N ∈ {m y + c, m^2 y^2 - m c y + c^2}` with `s^2 e = -m (c^3 - m^3 k)`. -/
theorem cert_kill (x y k m : ℕ) (c s e : ℤ) (N : ℕ) (hk : x ^ 2 = y ^ 3 + k)
    (hD : s ^ 2 * e = -(m : ℤ) * (c ^ 3 - (m : ℤ) ^ 3 * k))
    (hN : (N : ℤ) = m * y + c ∨ (N : ℤ) = (m : ℤ) ^ 2 * y ^ 2 - m * c * y + c ^ 2)
    (hodd : Odd N) (hs : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s)
    (hJ : jacobiSym e N = -1) : False := by
  have hk' : ((x : ℕ) : ℤ) ^ 2 = (y : ℤ) ^ 3 + k := by exact_mod_cast hk
  apply obstruct2 ((m : ℤ) ^ 2 * x) s e N hodd _ hs hJ
  rcases hN with hN | hN
  · exact ⟨(m : ℤ) * ((m : ℤ) ^ 2 * y ^ 2 - m * c * y + c ^ 2),
      by rw [hN]; linear_combination (m : ℤ) ^ 4 * hk' - hD⟩
  · exact ⟨(m : ℤ) * (m * y + c), by rw [hN]; linear_combination (m : ℤ) ^ 4 * hk' - hD⟩

theorem nat_dvd_of_int {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  have := Int.natAbs_dvd_natAbs.mpr h; simpa using this

theorem y_mod8 (k r : ℕ) (key : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + (k : ZMod 8) → b = (r : ZMod 8))
    (hr : r < 8) (x y : ℕ) (h : x ^ 2 = y ^ 3 + k) : y % 8 = r := by
  have hz : (x : ZMod 8) ^ 2 = (y : ZMod 8) ^ 3 + (k : ZMod 8) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) h
  have := (ZMod.natCast_eq_natCast_iff' y r 8).mp (key _ _ hz)
  rw [this]; exact Nat.mod_eq_of_lt hr

/-- `y mod p` lies in the finite list `S` of residues compatible with `x^2 = y^3 + K`. -/
theorem y_modp (p K : ℕ) [NeZero p] (S : List ℕ)
    (key : ∀ a b : ZMod p, a ^ 2 = b ^ 3 + (K : ZMod p) → ∃ s ∈ S, b = (s : ZMod p))
    (hS : ∀ s ∈ S, s < p) (x y : ℕ) (h : x ^ 2 = y ^ 3 + K) : y % p ∈ S := by
  have hz : (x : ZMod p) ^ 2 = (y : ZMod p) ^ 3 + (K : ZMod p) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) h
  obtain ⟨s, hs, hb⟩ := key _ _ hz
  rw [(ZMod.natCast_eq_natCast_iff' y s p).mp hb, Nat.mod_eq_of_lt (hS s hs)]
  exact hs

/-- An odd `N` not divisible by the odd prime `q` is coprime to any `s` with `|s| = 2^a q^b`. -/
theorem cop_gen {N q : ℕ} (hq : q.Prime) (hodd : Odd N) (hqN : ¬ q ∣ N) (s : ℤ) (a b : ℕ)
    (hs : s.natAbs = 2 ^ a * q ^ b) : ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s := by
  intro p hp hpN hps
  have h1 := nat_dvd_of_int hps
  rw [hs] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)] at hpN
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpN)
  · exact hqN ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h2) ▸ hpN)

/-- An odd `N` is coprime to any `s` with `|s| = 2^a`. -/
theorem cop_two {N : ℕ} (hodd : Odd N) (s : ℤ) (a : ℕ) (hs : s.natAbs = 2 ^ a) :
    ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s := by
  intro p hp hpN hps
  have h1 := nat_dvd_of_int hps
  rw [hs] at h1
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)] at hpN
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpN)

/-- `s` with a single odd prime factor `q`: an odd `N` not divisible by `q` is coprime to `s`. -/
theorem cop_one {N q a : ℕ} (hq : q.Prime) (hodd : Odd N) (hqN : ¬ q ∣ N) (s : ℤ)
    (hs : s.natAbs = 2 ^ a * q ^ 1 ∨ s.natAbs = q) :
    ∀ p : ℕ, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ s := by
  intro p hp hpN hps
  have h1 := nat_dvd_of_int hps
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpN)
  have hpq : p = q := by
    rcases hs with hs | hs <;> rw [hs] at h1
    · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)) hp2
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (by simpa using h2)
    · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h1
  exact hqN (hpq ▸ hpN)

theorem k14 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 14) : False := by
  have hy8 := y_mod8 14 3 (by decide) (by norm_num) x y h
  have hr : y % 8 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 3) 14 1 (4) (5) (-2) (64 * t ^ 2 + 16 * t + 13) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩
    (cop_gen (q := 5) (by norm_num) ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 5, 4 * b ^ 2 + 1 * b + 3 ≠ 0) (t : ZMod 5) (by have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr hd; push_cast at hz; exact hz)) (5) 0 1 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 16 * t + 13)) _ ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩, show (64 * t ^ 2 + 16 * t + 13) % (4 * (-2 : ℤ).natAbs) = 5 from by
        rw [show 4 * (-2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k34 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 34) : False := by
  have hy8 := y_mod8 34 7 (by decide) (by norm_num) x y h
  have h5 := y_modp 5 34 [0, 1, 3] (by decide) (by decide) x y h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h5
  have hcase : y % 40 = 15 ∨ y % 40 = 23 ∨ y % 40 = 31 := by omega
  rcases hcase with hr | hr | hr
  · obtain ⟨t, rfl⟩ : ∃ t, y = 40 * t + 15 := ⟨y / 40, by omega⟩
    by_cases hq : 7 ∣ (6400 * t ^ 2 + 4560 * t + 819)
    · -- 7 divides the first factor: second certificate
      exact cert_kill x (40 * t + 15) 34 2 (3) (7) (10) (0 * t ^ 2 + 80 * t + 33) h (by norm_num)
        (Or.inl (by push_cast; ring)) ⟨0 * t ^ 2 + 40 * t + 16, by ring⟩
        (cop_gen (q := 7) (by norm_num) ⟨0 * t ^ 2 + 40 * t + 16, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 7, 2 * b ^ 2 + 3 * b + 0 = 0 → 0 * b ^ 2 + 3 * b + 5 ≠ 0) (t : ZMod 7) (by have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hq; push_cast at hz; exact hz) (by have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hd; push_cast at hz; exact hz)) (7) 0 1 (by norm_num))
        (by rw [jacobiSym.mod_right (b := (0 * t ^ 2 + 80 * t + 33)) _ ⟨0 * t ^ 2 + 40 * t + 16, by ring⟩, show (0 * t ^ 2 + 80 * t + 33) % (4 * (10 : ℤ).natAbs) = 33 from by
            rw [show 4 * (10 : ℤ).natAbs = 40 by norm_num]; omega]; norm_num)
    · -- first certificate
      exact cert_kill x (40 * t + 15) 34 2 (3) (7) (10) (6400 * t ^ 2 + 4560 * t + 819) h (by norm_num)
        (Or.inr (by push_cast; ring)) ⟨3200 * t ^ 2 + 2280 * t + 409, by ring⟩
        (cop_gen (q := 7) (by norm_num) ⟨3200 * t ^ 2 + 2280 * t + 409, by ring⟩ hq (7) 0 1 (by norm_num))
        (by rw [jacobiSym.mod_right (b := (6400 * t ^ 2 + 4560 * t + 819)) _ ⟨3200 * t ^ 2 + 2280 * t + 409, by ring⟩, show (6400 * t ^ 2 + 4560 * t + 819) % (4 * (10 : ℤ).natAbs) = 19 from by
            rw [show 4 * (10 : ℤ).natAbs = 40 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 40 * t + 23 := ⟨y / 40, by omega⟩
    exact cert_kill x (40 * t + 23) 34 1 (-6) (5) (10) (1600 * t ^ 2 + 2080 * t + 703) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨800 * t ^ 2 + 1040 * t + 351, by ring⟩
      (cop_gen (q := 5) (by norm_num) ⟨800 * t ^ 2 + 1040 * t + 351, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 5, 0 * b ^ 2 + 0 * b + 3 ≠ 0) (t : ZMod 5) (by have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr hd; push_cast at hz; exact hz)) (5) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (1600 * t ^ 2 + 2080 * t + 703)) _ ⟨800 * t ^ 2 + 1040 * t + 351, by ring⟩, show (1600 * t ^ 2 + 2080 * t + 703) % (4 * (10 : ℤ).natAbs) = 23 from by
          rw [show 4 * (10 : ℤ).natAbs = 40 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 40 * t + 31 := ⟨y / 40, by omega⟩
    exact cert_kill x (40 * t + 31) 34 1 (-6) (5) (10) (1600 * t ^ 2 + 2720 * t + 1183) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨800 * t ^ 2 + 1360 * t + 591, by ring⟩
      (cop_gen (q := 5) (by norm_num) ⟨800 * t ^ 2 + 1360 * t + 591, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 5, 0 * b ^ 2 + 0 * b + 3 ≠ 0) (t : ZMod 5) (by have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr hd; push_cast at hz; exact hz)) (5) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (1600 * t ^ 2 + 2720 * t + 1183)) _ ⟨800 * t ^ 2 + 1360 * t + 591, by ring⟩, show (1600 * t ^ 2 + 2720 * t + 1183) % (4 * (10 : ℤ).natAbs) = 23 from by
          rw [show 4 * (10 : ℤ).natAbs = 40 by norm_num]; omega]; norm_num)

theorem k42 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 42) : False := by
  have hy8 := y_mod8 42 7 (by decide) (by norm_num) x y h
  have hr : y % 8 = 7 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 7) 42 1 (-2) (5) (2) (64 * t ^ 2 + 128 * t + 67) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 64 * t + 33, by ring⟩
    (cop_gen (q := 5) (by norm_num) ⟨32 * t ^ 2 + 64 * t + 33, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 5, 4 * b ^ 2 + 3 * b + 2 ≠ 0) (t : ZMod 5) (by have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr hd; push_cast at hz; exact hz)) (5) 0 1 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 128 * t + 67)) _ ⟨32 * t ^ 2 + 64 * t + 33, by ring⟩, show (64 * t ^ 2 + 128 * t + 67) % (4 * (2 : ℤ).natAbs) = 3 from by
        rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k58 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 58) : False := by
  have hy8 := y_mod8 58 7 (by decide) (by norm_num) x y h
  have hr : y % 8 = 7 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 7) 58 1 (-10) (23) (2) (64 * t ^ 2 + 192 * t + 219) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 96 * t + 109, by ring⟩
    (cop_gen (q := 23) (by norm_num) ⟨32 * t ^ 2 + 96 * t + 109, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 23, 18 * b ^ 2 + 8 * b + 12 ≠ 0) (t : ZMod 23) (by have hz := (ZMod.natCast_eq_zero_iff _ 23).mpr hd; push_cast at hz; exact hz)) (23) 0 1 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 192 * t + 219)) _ ⟨32 * t ^ 2 + 96 * t + 109, by ring⟩, show (64 * t ^ 2 + 192 * t + 219) % (4 * (2 : ℤ).natAbs) = 3 from by
        rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k70 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 70) : False := by
  have hy8 := y_mod8 70 3 (by decide) (by norm_num) x y h
  have hr : y % 8 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  by_cases hq : 13 ∣ (0 * t ^ 2 + 16 * t + 15)
  · -- 13 divides the first factor: second certificate
    exact cert_kill x (8 * t + 3) 70 2 (9) (13) (-2) (256 * t ^ 2 + 48 * t + 63) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨128 * t ^ 2 + 24 * t + 31, by ring⟩
      (cop_gen (q := 13) (by norm_num) ⟨128 * t ^ 2 + 24 * t + 31, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 13, 0 * b ^ 2 + 3 * b + 2 = 0 → 9 * b ^ 2 + 9 * b + 11 ≠ 0) (t : ZMod 13) (by have hz := (ZMod.natCast_eq_zero_iff _ 13).mpr hq; push_cast at hz; exact hz) (by have hz := (ZMod.natCast_eq_zero_iff _ 13).mpr hd; push_cast at hz; exact hz)) (13) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (256 * t ^ 2 + 48 * t + 63)) _ ⟨128 * t ^ 2 + 24 * t + 31, by ring⟩, show (256 * t ^ 2 + 48 * t + 63) % (4 * (-2 : ℤ).natAbs) = 7 from by
          rw [show 4 * (-2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)
  · -- first certificate
    exact cert_kill x (8 * t + 3) 70 2 (9) (13) (-2) (0 * t ^ 2 + 16 * t + 15) h (by norm_num)
      (Or.inl (by push_cast; ring)) ⟨0 * t ^ 2 + 8 * t + 7, by ring⟩
      (cop_gen (q := 13) (by norm_num) ⟨0 * t ^ 2 + 8 * t + 7, by ring⟩ hq (13) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (0 * t ^ 2 + 16 * t + 15)) _ ⟨0 * t ^ 2 + 8 * t + 7, by ring⟩, show (0 * t ^ 2 + 16 * t + 15) % (4 * (-2 : ℤ).natAbs) = 7 from by
          rw [show 4 * (-2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k78 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 78) : False := by
  have hy8 := y_mod8 78 3 (by decide) (by norm_num) x y h
  have hr : y % 8 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 3) 78 2 (-1) (25) (2) (256 * t ^ 2 + 208 * t + 43) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨128 * t ^ 2 + 104 * t + 21, by ring⟩
    (cop_gen (q := 5) (by norm_num) ⟨128 * t ^ 2 + 104 * t + 21, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 5, 1 * b ^ 2 + 3 * b + 3 ≠ 0) (t : ZMod 5) (by have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr hd; push_cast at hz; exact hz)) (25) 0 2 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (256 * t ^ 2 + 208 * t + 43)) _ ⟨128 * t ^ 2 + 104 * t + 21, by ring⟩, show (256 * t ^ 2 + 208 * t + 43) % (4 * (2 : ℤ).natAbs) = 3 from by
        rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k86 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 86) : False := by
  have hy8 := y_mod8 86 3 (by decide) (by norm_num) x y h
  have h3 := y_modp 3 86 [1, 2] (by decide) (by decide) x y h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
  have h11 := y_modp 11 86 [0, 3, 6, 7, 8, 9] (by decide) (by decide) x y h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h11
  have hcase : y % 264 = 11 ∨ y % 264 = 19 ∨ y % 264 = 83 ∨ y % 264 = 91 ∨ y % 264 = 107 ∨ y % 264 = 139 ∨ y % 264 = 163 ∨ y % 264 = 179 ∨ y % 264 = 187 ∨ y % 264 = 227 ∨ y % 264 = 251 ∨ y % 264 = 259 := by omega
  rcases hcase with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 11 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 11) 86 1 (4) (1) (22) (69696 * t ^ 2 + 4752 * t + 93) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 2376 * t + 46, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 2376 * t + 46, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 4752 * t + 93)) _ ⟨34848 * t ^ 2 + 2376 * t + 46, by ring⟩, show (69696 * t ^ 2 + 4752 * t + 93) % (4 * (22 : ℤ).natAbs) = 5 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 19 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 19) 86 1 (4) (1) (22) (69696 * t ^ 2 + 8976 * t + 301) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 4488 * t + 150, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 4488 * t + 150, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 8976 * t + 301)) _ ⟨34848 * t ^ 2 + 4488 * t + 150, by ring⟩, show (69696 * t ^ 2 + 8976 * t + 301) % (4 * (22 : ℤ).natAbs) = 37 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 83 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 83) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 367488 * t + 54691) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 183744 * t + 27345, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 183744 * t + 27345, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 5 * b + 38 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 367488 * t + 54691)) _ ⟨313632 * t ^ 2 + 183744 * t + 27345, by ring⟩, show (627264 * t ^ 2 + 367488 * t + 54691) % (4 * (-66 : ℤ).natAbs) = 43 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 91 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 91) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 405504 * t + 66403) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 202752 * t + 33201, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 202752 * t + 33201, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 14 * b + 24 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 405504 * t + 66403)) _ ⟨313632 * t ^ 2 + 202752 * t + 33201, by ring⟩, show (627264 * t ^ 2 + 405504 * t + 66403) % (4 * (-66 : ℤ).natAbs) = 139 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 107 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 107) 86 1 (4) (1) (22) (69696 * t ^ 2 + 55440 * t + 11037) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 27720 * t + 5518, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 27720 * t + 5518, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 55440 * t + 11037)) _ ⟨34848 * t ^ 2 + 27720 * t + 5518, by ring⟩, show (69696 * t ^ 2 + 55440 * t + 11037) % (4 * (22 : ℤ).natAbs) = 37 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 139 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 139) 86 1 (4) (1) (22) (69696 * t ^ 2 + 72336 * t + 18781) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 36168 * t + 9390, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 36168 * t + 9390, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 72336 * t + 18781)) _ ⟨34848 * t ^ 2 + 36168 * t + 9390, by ring⟩, show (69696 * t ^ 2 + 72336 * t + 18781) % (4 * (22 : ℤ).natAbs) = 37 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 163 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 163) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 747648 * t + 223651) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 373824 * t + 111825, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 373824 * t + 111825, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 13 * b + 37 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 747648 * t + 223651)) _ ⟨313632 * t ^ 2 + 373824 * t + 111825, by ring⟩, show (627264 * t ^ 2 + 747648 * t + 223651) % (4 * (-66 : ℤ).natAbs) = 43 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 179 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 179) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 823680 * t + 271267) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 411840 * t + 135633, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 411840 * t + 135633, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 31 * b + 11 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 823680 * t + 271267)) _ ⟨313632 * t ^ 2 + 411840 * t + 135633, by ring⟩, show (627264 * t ^ 2 + 823680 * t + 271267) % (4 * (-66 : ℤ).natAbs) = 139 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 187 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 187) 86 1 (4) (1) (22) (69696 * t ^ 2 + 97680 * t + 34237) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 48840 * t + 17118, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 48840 * t + 17118, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 97680 * t + 34237)) _ ⟨34848 * t ^ 2 + 48840 * t + 17118, by ring⟩, show (69696 * t ^ 2 + 97680 * t + 34237) % (4 * (22 : ℤ).natAbs) = 5 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 227 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 227) 86 1 (4) (1) (22) (69696 * t ^ 2 + 118800 * t + 50637) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨34848 * t ^ 2 + 59400 * t + 25318, by ring⟩
      (cop_two ⟨34848 * t ^ 2 + 59400 * t + 25318, by ring⟩ (1) 0 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (69696 * t ^ 2 + 118800 * t + 50637)) _ ⟨34848 * t ^ 2 + 59400 * t + 25318, by ring⟩, show (69696 * t ^ 2 + 118800 * t + 50637) % (4 * (22 : ℤ).natAbs) = 37 from by
          rw [show 4 * (22 : ℤ).natAbs = 88 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 251 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 251) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 1165824 * t + 542563) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 582912 * t + 271281, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 582912 * t + 271281, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 30 * b + 10 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 1165824 * t + 542563)) _ ⟨313632 * t ^ 2 + 582912 * t + 271281, by ring⟩, show (627264 * t ^ 2 + 1165824 * t + 542563) % (4 * (-66 : ℤ).natAbs) = 43 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 264 * t + 259 := ⟨y / 264, by omega⟩
    exact cert_kill x (264 * t + 259) 86 3 (34) (41) (-66) (627264 * t ^ 2 + 1203840 * t + 578467) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨313632 * t ^ 2 + 601920 * t + 289233, by ring⟩
      (cop_gen (q := 41) (by norm_num) ⟨313632 * t ^ 2 + 601920 * t + 289233, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 41, 5 * b ^ 2 + 39 * b + 39 ≠ 0) (t : ZMod 41) (by have hz := (ZMod.natCast_eq_zero_iff _ 41).mpr hd; push_cast at hz; exact hz)) (41) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (627264 * t ^ 2 + 1203840 * t + 578467)) _ ⟨313632 * t ^ 2 + 601920 * t + 289233, by ring⟩, show (627264 * t ^ 2 + 1203840 * t + 578467) % (4 * (-66 : ℤ).natAbs) = 43 from by
          rw [show 4 * (-66 : ℤ).natAbs = 264 by norm_num]; omega]; norm_num)

theorem k90 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 90) : False := by
  have hy8 := y_mod8 90 7 (by decide) (by norm_num) x y h
  have h3 := y_modp 3 90 [0, 1] (by decide) (by decide) x y h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
  have h7 := y_modp 7 90 [1, 2, 4] (by decide) (by decide) x y h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h7
  have hcase : y % 168 = 15 ∨ y % 168 = 39 ∨ y % 168 = 79 ∨ y % 168 = 127 ∨ y % 168 = 135 ∨ y % 168 = 151 := by omega
  rcases hcase with hr | hr | hr | hr | hr | hr
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 15 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 15) 90 4 (17) (22) (7) (451584 * t ^ 2 + 69216 * t + 2869) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨225792 * t ^ 2 + 34608 * t + 1434, by ring⟩
      (cop_gen (q := 11) (by norm_num) ⟨225792 * t ^ 2 + 34608 * t + 1434, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 11, 1 * b ^ 2 + 4 * b + 9 ≠ 0) (t : ZMod 11) (by have hz := (ZMod.natCast_eq_zero_iff _ 11).mpr hd; push_cast at hz; exact hz)) (22) 1 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (451584 * t ^ 2 + 69216 * t + 2869)) _ ⟨225792 * t ^ 2 + 34608 * t + 1434, by ring⟩, show (451584 * t ^ 2 + 69216 * t + 2869) % (4 * (7 : ℤ).natAbs) = 13 from by
          rw [show 4 * (7 : ℤ).natAbs = 28 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 39 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 39) 90 3 (37) (83) (-21) (254016 * t ^ 2 + 99288 * t + 10729) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨127008 * t ^ 2 + 49644 * t + 5364, by ring⟩
      (cop_gen (q := 83) (by norm_num) ⟨127008 * t ^ 2 + 49644 * t + 5364, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 83, 36 * b ^ 2 + 20 * b + 22 ≠ 0) (t : ZMod 83) (by have hz := (ZMod.natCast_eq_zero_iff _ 83).mpr hd; push_cast at hz; exact hz)) (83) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (254016 * t ^ 2 + 99288 * t + 10729)) _ ⟨127008 * t ^ 2 + 49644 * t + 5364, by ring⟩, show (254016 * t ^ 2 + 99288 * t + 10729) % (4 * (-21 : ℤ).natAbs) = 61 from by
          rw [show 4 * (-21 : ℤ).natAbs = 84 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 79 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 79) 90 1 (-2) (7) (2) (28224 * t ^ 2 + 26880 * t + 6403) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨14112 * t ^ 2 + 13440 * t + 3201, by ring⟩
      (cop_gen (q := 7) (by norm_num) ⟨14112 * t ^ 2 + 13440 * t + 3201, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 7, 0 * b ^ 2 + 0 * b + 5 ≠ 0) (t : ZMod 7) (by have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hd; push_cast at hz; exact hz)) (7) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (28224 * t ^ 2 + 26880 * t + 6403)) _ ⟨14112 * t ^ 2 + 13440 * t + 3201, by ring⟩, show (28224 * t ^ 2 + 26880 * t + 6403) % (4 * (2 : ℤ).natAbs) = 3 from by
          rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 127 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 127) 90 4 (17) (22) (7) (451584 * t ^ 2 + 671328 * t + 249717) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨225792 * t ^ 2 + 335664 * t + 124858, by ring⟩
      (cop_gen (q := 11) (by norm_num) ⟨225792 * t ^ 2 + 335664 * t + 124858, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 11, 1 * b ^ 2 + 9 * b + 6 ≠ 0) (t : ZMod 11) (by have hz := (ZMod.natCast_eq_zero_iff _ 11).mpr hd; push_cast at hz; exact hz)) (22) 1 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (451584 * t ^ 2 + 671328 * t + 249717)) _ ⟨225792 * t ^ 2 + 335664 * t + 124858, by ring⟩, show (451584 * t ^ 2 + 671328 * t + 249717) % (4 * (7 : ℤ).natAbs) = 13 from by
          rw [show 4 * (7 : ℤ).natAbs = 28 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 135 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 135) 90 1 (-2) (7) (2) (28224 * t ^ 2 + 45696 * t + 18499) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨14112 * t ^ 2 + 22848 * t + 9249, by ring⟩
      (cop_gen (q := 7) (by norm_num) ⟨14112 * t ^ 2 + 22848 * t + 9249, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 7, 0 * b ^ 2 + 0 * b + 5 ≠ 0) (t : ZMod 7) (by have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hd; push_cast at hz; exact hz)) (7) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (28224 * t ^ 2 + 45696 * t + 18499)) _ ⟨14112 * t ^ 2 + 22848 * t + 9249, by ring⟩, show (28224 * t ^ 2 + 45696 * t + 18499) % (4 * (2 : ℤ).natAbs) = 3 from by
          rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)
  · obtain ⟨t, rfl⟩ : ∃ t, y = 168 * t + 151 := ⟨y / 168, by omega⟩
    exact cert_kill x (168 * t + 151) 90 3 (37) (83) (-21) (254016 * t ^ 2 + 437976 * t + 189817) h (by norm_num)
      (Or.inr (by push_cast; ring)) ⟨127008 * t ^ 2 + 218988 * t + 94908, by ring⟩
      (cop_gen (q := 83) (by norm_num) ⟨127008 * t ^ 2 + 218988 * t + 94908, by ring⟩ (fun hd => (by decide : ∀ b : ZMod 83, 36 * b ^ 2 + 68 * b + 79 ≠ 0) (t : ZMod 83) (by have hz := (ZMod.natCast_eq_zero_iff _ 83).mpr hd; push_cast at hz; exact hz)) (83) 0 1 (by norm_num))
      (by rw [jacobiSym.mod_right (b := (254016 * t ^ 2 + 437976 * t + 189817)) _ ⟨127008 * t ^ 2 + 218988 * t + 94908, by ring⟩, show (254016 * t ^ 2 + 437976 * t + 189817) % (4 * (-21 : ℤ).natAbs) = 61 from by
          rw [show 4 * (-21 : ℤ).natAbs = 84 by norm_num]; omega]; norm_num)



open Zsqrtd

/-! ## `ℤ√2` is a Euclidean domain (norm-Euclidean). -/

/-- Rounded division: some `q` with `2 |A - n q| ≤ |n|`. -/
theorem round_div (A n : ℤ) (hn : n ≠ 0) : ∃ q : ℤ, 2 * |A - n * q| ≤ |n| := by
  have h1 := Int.emod_nonneg A hn
  have h2 : A % n < |n| := by
    have := Int.emod_lt A hn
    rwa [← Int.abs_eq_natAbs] at this
  have h3 := Int.emod_def A n
  by_cases hc : 2 * (A % n) ≤ |n|
  · refine ⟨A / n, ?_⟩
    rw [show A - n * (A / n) = A % n by linear_combination (-1 : ℤ) * h3, abs_of_nonneg h1]
    exact hc
  · rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨A / n - 1, ?_⟩
      rw [abs_of_neg hneg] at hc h2 ⊢
      rw [show A - n * (A / n - 1) = A % n + n by linear_combination (-1 : ℤ) * h3,
        abs_of_neg (by linarith)]
      linarith
    · refine ⟨A / n + 1, ?_⟩
      rw [abs_of_pos hpos] at hc h2 ⊢
      rw [show A - n * (A / n + 1) = A % n - n by linear_combination (-1 : ℤ) * h3,
        abs_of_neg (by linarith)]
      linarith

theorem two_nonsquare : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n * n = 2 := h.symm
  have : n.natAbs * n.natAbs = 2 := by
    have := congrArg Int.natAbs h1; simpa [Int.natAbs_mul] using this
  have hle : n.natAbs ≤ 2 := by nlinarith
  interval_cases (n.natAbs) <;> omega

theorem norm_ne_zero_of_ne {b : ℤ√2} (hb : b ≠ 0) : b.norm ≠ 0 :=
  fun h => hb ((Zsqrtd.norm_eq_zero two_nonsquare b).mp h)

/-- Division with small remainder in `ℤ√2`. -/
theorem zsqrt2_div (a b : ℤ√2) (hb : b ≠ 0) : ∃ q : ℤ√2, |(a - b * q).norm| < |b.norm| := by
  set n := b.norm with hn
  have hn0 : n ≠ 0 := norm_ne_zero_of_ne hb
  set w := a * star b with hw
  obtain ⟨qa, hqa⟩ := round_div w.re n hn0
  obtain ⟨qb, hqb⟩ := round_div w.im n hn0
  refine ⟨⟨qa, qb⟩, ?_⟩
  set r := a - b * ⟨qa, qb⟩ with hr
  have hbb : b * star b = (n : ℤ√2) := (Zsqrtd.norm_eq_mul_conj b).symm
  have hrs : r * star b = ⟨w.re - n * qa, w.im - n * qb⟩ := by
    have : r * star b = w - (b * star b) * ⟨qa, qb⟩ := by rw [hr, hw]; ring
    rw [this, hbb]; ext <;> simp
  have hnorm : r.norm * n = (w.re - n * qa) ^ 2 - 2 * (w.im - n * qb) ^ 2 := by
    have := congrArg Zsqrtd.norm hrs
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at this
    rw [this]; simp [Zsqrtd.norm_def]; ring
  set α := w.re - n * qa
  set β := w.im - n * qb
  have hα : 4 * α ^ 2 ≤ n ^ 2 := by
    have h1 : (2 * |α|) ^ 2 ≤ |n| ^ 2 := pow_le_pow_left₀ (by positivity) hqa 2
    rw [mul_pow, sq_abs, sq_abs] at h1; linarith
  have hβ : 4 * β ^ 2 ≤ n ^ 2 := by
    have h1 : (2 * |β|) ^ 2 ≤ |n| ^ 2 := pow_le_pow_left₀ (by positivity) hqb 2
    rw [mul_pow, sq_abs, sq_abs] at h1; linarith
  have hn2 : 0 < n ^ 2 := by positivity
  -- |N(r)| * |n| ≤ n^2 / 2 < n^2
  have hb1 : 2 * |r.norm * n| ≤ n ^ 2 := by
    rw [hnorm]
    rcases abs_cases (α ^ 2 - 2 * β ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg α, sq_nonneg β]
  rw [abs_mul] at hb1
  have hpos : 0 < |n| := abs_pos.mpr hn0
  have hsq : n ^ 2 = |n| * |n| := by rw [← sq, sq_abs]
  rw [hsq] at hb1
  have h3 : 2 * |r.norm| * |n| ≤ |n| * |n| := by linarith
  have h2 : 2 * |r.norm| ≤ |n| := le_of_mul_le_mul_right h3 hpos
  linarith [abs_nonneg r.norm]

noncomputable instance : EuclideanDomain (ℤ√2) where
  quotient a b := if hb : b = 0 then 0 else Classical.choose (zsqrt2_div a b hb)
  quotient_zero a := by simp
  remainder a b := a - b * (if hb : b = 0 then 0 else Classical.choose (zsqrt2_div a b hb))
  quotient_mul_add_remainder_eq a b := by ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure fun a : ℤ√2 => a.norm.natAbs).wf
  remainder_lt a b hb := by
    simp only [dif_neg hb]
    have := Classical.choose_spec (zsqrt2_div a b hb)
    zify; exact this
  mul_left_not_lt a b hb := by
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, not_lt]
    have : 1 ≤ b.norm.natAbs := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; exact norm_ne_zero_of_ne hb (Int.natAbs_eq_zero.mp h0))
    exact Nat.le_mul_of_pos_right _ this

/-! ## Units of `ℤ√2`: `±(1 + √2)^m`. -/

/-- `ε = 1 + √2` as a unit (inverse `-1 + √2`). -/
def eps : (ℤ√2)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨-1, 1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

theorem eps_sq : ((eps ^ 2 : (ℤ√2)ˣ) : ℤ√2) = ⟨3, 2⟩ := by
  rw [Units.val_pow_eq_pow_val]
  show (⟨1, 1⟩ : ℤ√2) ^ 2 = ⟨3, 2⟩
  ext <;> simp [pow_two]

/-- The fundamental solution `3 + 2√2` of `x^2 - 2 y^2 = 1`. -/
def a1 : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

theorem a1_fund : Pell.IsFundamental a1 := by
  refine ⟨by simp [a1], by simp [a1], fun {b} hb => ?_⟩
  simp only [a1, Pell.Solution₁.x_mk]
  by_contra hlt
  have hb2 : b.x = 2 := by omega
  have := b.prop
  rw [hb2] at this
  have : (2 : ℤ) * b.y ^ 2 = 3 := by linarith
  omega

/-- Every unit of `ℤ√2` is `± ε^m`. -/
theorem unit_eq (u : (ℤ√2)ˣ) : ∃ m : ℤ, u = eps ^ m ∨ u = -eps ^ m := by
  have hnorm : (u : ℤ√2).norm = 1 ∨ (u : ℤ√2).norm = -1 := by
    have h := (Zsqrtd.norm_eq_one_iff (x := (u : ℤ√2))).mpr u.isUnit
    rcases Int.natAbs_eq_iff.mp h with h | h
    · left; simpa using h
    · right; simpa using h
  -- reduce to norm one: multiply by `ε` if needed
  have main : ∀ v : (ℤ√2)ˣ, (v : ℤ√2).norm = 1 → ∃ n : ℤ, v = eps ^ (2 * n) ∨ v = -eps ^ (2 * n) := by
    intro v hv
    have hmem : (v : ℤ√2) ∈ unitary (ℤ√2) := Zsqrtd.norm_eq_one_iff_mem_unitary.mp hv
    obtain ⟨n, hn⟩ := a1_fund.eq_zpow_or_neg_zpow ⟨(v : ℤ√2), hmem⟩
    refine ⟨n, ?_⟩
    have ha1 : Unitary.toUnits a1 = eps ^ 2 := by
      apply Units.ext; rw [eps_sq]; rfl
    have e1 : Unitary.toUnits (a1 ^ n) = (Unitary.toUnits a1) ^ n := map_zpow Unitary.toUnits a1 n
    rcases hn with hn | hn
    · left
      have e0 := congrArg Unitary.toUnits hn
      rw [e1, ha1, ← zpow_natCast, ← zpow_mul] at e0
      apply Units.ext
      have e2 := congrArg (fun w : (ℤ√2)ˣ => (w : ℤ√2)) e0
      simp only [Nat.cast_ofNat] at e2
      exact e2
    · right
      have e0 := congrArg Unitary.toUnits hn
      have e1n : Unitary.toUnits (-(a1 ^ n)) = -(Unitary.toUnits (a1 ^ n)) := by
        apply Units.ext; rfl
      rw [e1n, e1, ha1, ← zpow_natCast, ← zpow_mul] at e0
      apply Units.ext
      have e2 := congrArg (fun w : (ℤ√2)ˣ => (w : ℤ√2)) e0
      simp only [Nat.cast_ofNat] at e2
      exact e2
  rcases hnorm with h1 | h1
  · obtain ⟨n, hn⟩ := main u h1; exact ⟨2 * n, hn⟩
  · have hue : ((u * eps : (ℤ√2)ˣ) : ℤ√2).norm = 1 := by
      rw [Units.val_mul, Zsqrtd.norm_mul, h1]; simp [eps, Zsqrtd.norm_def]
    obtain ⟨n, hn⟩ := main (u * eps) hue
    refine ⟨2 * n - 1, ?_⟩
    rcases hn with hn | hn
    · left; rw [zpow_sub_one, ← hn]; group
    · right; rw [zpow_sub_one, ← neg_mul, ← hn]; group

/-! ## The descent for `x^2 = y^3 + 50`. -/

/-- Coefficients of `(a + b√2)^3 (1 + √2)^r`. -/
theorem cube_eps (a b : ℤ) (r : ℕ) (hr : r < 3) :
    ((⟨a, b⟩ : ℤ√2) ^ 3 * (⟨1, 1⟩ : ℤ√2) ^ r).im =
      (if r = 0 then 3 * a ^ 2 * b + 2 * b ^ 3
       else if r = 1 then (a ^ 3 + 6 * a * b ^ 2) + (3 * a ^ 2 * b + 2 * b ^ 3)
       else 2 * (a ^ 3 + 6 * a * b ^ 2) + 3 * (3 * a ^ 2 * b + 2 * b ^ 3)) := by
  interval_cases r <;> simp [pow_succ] <;> ring

theorem cube_re (a b : ℤ) : ((⟨a, b⟩ : ℤ√2) ^ 3 * (⟨1, 1⟩ : ℤ√2) ^ 0).re = a ^ 3 + 6 * a * b ^ 2 := by
  simp [pow_succ]; ring

theorem k50 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 50) : False := by
  have hy8 : y % 8 = 7 := by
    have key : ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 50 → b = 7 := by decide
    have hz : (x : ZMod 8) ^ 2 = (y : ZMod 8) ^ 3 + 50 := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) h
    have := (ZMod.natCast_eq_natCast_iff' y 7 8).mp (by simpa using key _ _ hz)
    simpa using this
  have hy5 : ¬ 5 ∣ y := by
    rintro ⟨z, rfl⟩
    have h5x : 5 ∣ x := by
      have : 5 ∣ x ^ 2 := ⟨25 * z ^ 3 + 10, by rw [h]; ring⟩
      exact Nat.Prime.dvd_of_dvd_pow (by norm_num) this
    obtain ⟨w, rfl⟩ := h5x
    have hw : w ^ 2 = 5 * z ^ 3 + 2 := by ring_nf at h ⊢; omega
    have hz := congrArg (Nat.cast : ℕ → ZMod 5) hw
    push_cast at hz
    exact (by decide : ∀ a b : ZMod 5, a ^ 2 ≠ 5 * b ^ 3 + 2) _ _ hz
  have hc : ((x : ℕ) : ℤ) ^ 2 = (y : ℤ) ^ 3 + 50 := by exact_mod_cast h
  set α : ℤ√2 := ⟨x, 5⟩ with hα
  set β : ℤ√2 := ⟨x, -5⟩ with hβ
  have hαβ : α * β = ((y : ℤ√2)) ^ 3 := by
    rw [hα, hβ]; ext
    · simp [pow_succ]; nlinarith [hc]
    · simp [pow_succ]; ring
  have hNα : α.norm = (y : ℤ) ^ 3 := by
    rw [hα, Zsqrtd.norm_def]; simp; nlinarith [hc]
  have hcop : IsCoprime α β := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set g := EuclideanDomain.gcd α β
    have hga : g ∣ α := EuclideanDomain.gcd_dvd_left α β
    have hgb : g ∣ β := EuclideanDomain.gcd_dvd_right α β
    have hn1 : g.norm ∣ (y : ℤ) ^ 3 := by
      obtain ⟨c, hcα⟩ := hga
      rw [← hNα, hcα, Zsqrtd.norm_mul]; exact dvd_mul_right _ _
    have hn2 : g.norm ∣ 200 := by
      obtain ⟨c, hcd⟩ := dvd_sub hga hgb
      have e1 : α - β = ⟨0, 10⟩ := by rw [hα, hβ]; ext <;> simp
      have e2 : (α - β).norm = -200 := by rw [e1, Zsqrtd.norm_def]; norm_num
      have := congrArg Zsqrtd.norm hcd
      rw [e2, Zsqrtd.norm_mul] at this
      exact (dvd_neg).mp ⟨c.norm, this⟩
    have hcopz : IsCoprime ((y : ℤ) ^ 3) 200 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcn : Nat.Coprime (y ^ 3) 200 := by
        apply Nat.Coprime.pow_left
        have h2 : Nat.Coprime y 2 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
        have h5 : Nat.Coprime y 5 :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hy5)
        rw [show (200 : ℕ) = 2 ^ 3 * 5 ^ 2 by norm_num]
        exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2) (Nat.Coprime.pow_right _ h5)
      have : Int.gcd ((y ^ 3 : ℕ) : ℤ) ((200 : ℕ) : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcn
      simpa using this
    exact (Zsqrtd.isUnit_iff_norm_isUnit g).mpr (hcopz.isUnit_of_dvd' hn1 hn2)
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hαβ
  obtain ⟨m, hm⟩ := unit_eq u
  have hr0 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hr3 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  obtain ⟨rr, hrr'⟩ : ∃ rr : ℕ, (rr : ℤ) = m % 3 := ⟨(m % 3).toNat, Int.toNat_of_nonneg hr0⟩
  have hrr3 : rr < 3 := by omega
  have hsplit : ((eps ^ m : (ℤ√2)ˣ) : ℤ√2) = (((eps ^ (m / 3) : (ℤ√2)ˣ) : ℤ√2)) ^ 3 * (⟨1, 1⟩ : ℤ√2) ^ rr := by
    have : eps ^ m = (eps ^ (m / 3)) ^ 3 * eps ^ rr := by
      rw [← zpow_natCast (eps ^ (m / 3)) 3, ← zpow_mul, ← zpow_natCast eps rr, ← zpow_add, hrr']
      congr 1; push_cast; omega
    rw [this, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; rfl
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ√2, α = γ ^ 3 * (⟨1, 1⟩ : ℤ√2) ^ rr := by
    rcases hm with hm | hm
    · refine ⟨d * ((eps ^ (m / 3) : (ℤ√2)ˣ) : ℤ√2), ?_⟩
      rw [← hu, hm, hsplit]; ring
    · refine ⟨-(d * ((eps ^ (m / 3) : (ℤ√2)ˣ) : ℤ√2)), ?_⟩
      rw [← hu, hm, Units.val_neg, hsplit]; ring
  obtain ⟨a, b⟩ := γ
  have him := congrArg Zsqrtd.im hγ
  rw [cube_eps a b rr hrr3] at him
  simp only [hα] at him
  interval_cases rr
  · -- r = 0: b (3 a^2 + 2 b^2) = 5 forces b = 1, a = ±1, x = ±7
    simp at him
    have him' : 3 * a ^ 2 * b + 2 * b ^ 3 = 5 := by linarith
    have hre := congrArg Zsqrtd.re hγ
    rw [cube_re] at hre
    simp only [hα] at hre
    have hb0 : b ≠ 0 := by rintro rfl; simp at him'
    have hbd : 3 * a ^ 2 + 2 * b ^ 2 ≤ 5 := by
      rcases lt_or_gt_of_ne hb0 with hb | hb
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -b - 1 by omega) (sq_nonneg a),
          mul_nonneg (show (0 : ℤ) ≤ -b - 1 by omega) (sq_nonneg b), sq_nonneg a, sq_nonneg b]
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ b - 1 by omega) (sq_nonneg a),
          mul_nonneg (show (0 : ℤ) ≤ b - 1 by omega) (sq_nonneg b)]
    have ha1 : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have hb1 : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    obtain ⟨ha1, ha2⟩ := ha1
    obtain ⟨hb1, hb2⟩ := hb1
    interval_cases a <;> interval_cases b
    all_goals norm_num at him'
    all_goals norm_num at hb0
    all_goals norm_num at hre
    all_goals
      have hx : x = 7 := by omega
      subst hx
      norm_num at h
  · -- r = 1: dies modulo 5
    simp at him
    have him' : a ^ 3 + 6 * a * b ^ 2 + (3 * a ^ 2 * b + 2 * b ^ 3) = 5 := by linarith
    have hz : (a : ZMod 5) ^ 3 + 6 * (a : ZMod 5) * (b : ZMod 5) ^ 2
        + (3 * (a : ZMod 5) ^ 2 * (b : ZMod 5) + 2 * (b : ZMod 5) ^ 3) = 5 := by
      have := congrArg (Int.cast : ℤ → ZMod 5) him'
      push_cast at this
      linear_combination this
    obtain ⟨ha5, hb5⟩ := (by decide : ∀ p q : ZMod 5,
      p ^ 3 + 6 * p * q ^ 2 + (3 * p ^ 2 * q + 2 * q ^ 3) = 5 → p = 0 ∧ q = 0) _ _ hz
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha5
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb5
    ring_nf at him'; omega
  · -- r = 2: dies modulo 5
    simp at him
    have him' : 2 * (a ^ 3 + 6 * a * b ^ 2) + 3 * (3 * a ^ 2 * b + 2 * b ^ 3) = 5 := by linarith
    have hz : 2 * ((a : ZMod 5) ^ 3 + 6 * (a : ZMod 5) * (b : ZMod 5) ^ 2)
        + 3 * (3 * (a : ZMod 5) ^ 2 * (b : ZMod 5) + 2 * (b : ZMod 5) ^ 3) = 5 := by
      have := congrArg (Int.cast : ℤ → ZMod 5) him'
      push_cast at this
      linear_combination this
    obtain ⟨ha5, hb5⟩ := (by decide : ∀ p q : ZMod 5,
      2 * (p ^ 3 + 6 * p * q ^ 2) + 3 * (3 * p ^ 2 * q + 2 * q ^ 3) = 5 → p = 0 ∧ q = 0) _ _ hz
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha5
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb5
    ring_nf at him'; omega

end A075788Mordell

theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H1 := by
  intro k hk x y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A075788Mordell.k14 x y h
  · exact A075788Mordell.k34 x y h
  · exact A075788Mordell.k42 x y h
  · exact A075788Mordell.k50 x y h
  · exact A075788Mordell.k58 x y h
  · exact A075788Mordell.k70 x y h
  · exact A075788Mordell.k78 x y h
  · exact A075788Mordell.k86 x y h
  · exact A075788Mordell.k90 x y h
