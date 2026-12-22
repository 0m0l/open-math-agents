import OMAReductions.R_oeis_a075788_R1
import Mathlib

/-!
# Step `oeis-a075788.R1.H1`: `y^3 + 6`, `y^3 + 62`, `y^3 + 66` are never squares

Parity fixes `y` modulo `8` (`y ≡ 3` for `6, 62`; `y ≡ 7` for `66`). Then
`x^2 + 2 = (y + 2)(y^2 - 2y + 4)` (`k = 6`), `x^2 + 2 = (y + 4)(y^2 - 4y + 16)` (`k = 62`) and
`x^2 - 2 = (y + 4)(y^2 - 4y + 16)` (`k = 66`). Every prime `p` dividing the odd quadratic factor `N`
has `(∓2 | p) = 1`, so the Jacobi symbol `J(∓2 | N) = 1`; but `N ≡ 7, 5, 5 (mod 8)` gives
`J(-2 | N) = -1`, `J(-2 | N) = -1`, `J(2 | N) = -1` respectively.
-/

namespace A075788Six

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

theorem k6 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 6) : False := by
  have hy8 := y_mod8 6 3 (by decide) (by norm_num) x y h
  have hr : y % 8 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 3) 6 1 (2) (1) (-2) (64 * t ^ 2 + 32 * t + 7) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 16 * t + 3, by ring⟩
    (cop_two ⟨32 * t ^ 2 + 16 * t + 3, by ring⟩ (1) 0 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 32 * t + 7)) _ ⟨32 * t ^ 2 + 16 * t + 3, by ring⟩, show (64 * t ^ 2 + 32 * t + 7) % (4 * (-2 : ℤ).natAbs) = 7 from by
        rw [show 4 * (-2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k62 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 62) : False := by
  have hy8 := y_mod8 62 3 (by decide) (by norm_num) x y h
  have hr : y % 8 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 3 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 3) 62 1 (4) (1) (-2) (64 * t ^ 2 + 16 * t + 13) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩
    (cop_two ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩ (1) 0 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 16 * t + 13)) _ ⟨32 * t ^ 2 + 8 * t + 6, by ring⟩, show (64 * t ^ 2 + 16 * t + 13) % (4 * (-2 : ℤ).natAbs) = 5 from by
        rw [show 4 * (-2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)

theorem k66 (x y : ℕ) (h : x ^ 2 = y ^ 3 + 66) : False := by
  have hy8 := y_mod8 66 7 (by decide) (by norm_num) x y h
  have hr : y % 8 = 7 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, y = 8 * t + 7 := ⟨y / 8, by omega⟩
  exact cert_kill x (8 * t + 7) 66 1 (4) (1) (2) (64 * t ^ 2 + 80 * t + 37) h (by norm_num)
    (Or.inr (by push_cast; ring)) ⟨32 * t ^ 2 + 40 * t + 18, by ring⟩
    (cop_two ⟨32 * t ^ 2 + 40 * t + 18, by ring⟩ (1) 0 (by norm_num))
    (by rw [jacobiSym.mod_right (b := (64 * t ^ 2 + 80 * t + 37)) _ ⟨32 * t ^ 2 + 40 * t + 18, by ring⟩, show (64 * t ^ 2 + 80 * t + 37) % (4 * (2 : ℤ).natAbs) = 5 from by
        rw [show 4 * (2 : ℤ).natAbs = 8 by norm_num]; omega]; norm_num)


end A075788Six

theorem OMA.solution : OMA.R_oeis_a075788_R1.H1 := by
  intro x y
  exact ⟨fun h => A075788Six.k6 x y h, fun h => A075788Six.k62 x y h, fun h => A075788Six.k66 x y h⟩
