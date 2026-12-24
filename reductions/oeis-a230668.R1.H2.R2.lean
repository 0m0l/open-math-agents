import OMAReductions.R_oeis_a230668_R1

/-!
# Nearby pseudoprimes with forced factors 3 and 5

In the two remaining residue classes, the multiple of five is at one end or
in position three (zero-based). A different position is a multiple of three.
When the starting value is divisible by three, the two multiples of three are
six apart and one is also divisible by five. Otherwise the multiple of five
is prime to three, and a nearby multiple of three is reached by one of the
signed shifts +2, +4 or -2.

A Good odd number cannot be divisible by 9 or 25. For the multiples of 3 or 5
in these windows, dividing by that prime yields a non-Good composite. These
restrictions leave two sufficient local pair exclusions to prove.
-/

namespace OMA.R_oeis_a230668_R1_H2_R2
open OMA.S_oeis_a230668

private theorem good_pow_zmod {n d : ℕ} (hn : 1 < n) (ho : Odd n) (hd : d ∣ n) (hg : Good n) :
    (2 : ZMod d) ^ (n - 1) = 1 := by
  have hmod : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    rcases hg with hp | ⟨_, htest⟩
    · exact Nat.ModEq.pow_card_sub_one_eq_one hp ho.coprime_two_right.symm
    · change 2 ^ (n - 1) % n = 1 % n
      rwa [Nat.mod_eq_of_lt hn]
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hd)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using he

private theorem pow_reduce {d a e : ℕ} (h : (2 : ZMod d)^e = 1) :
    (2 : ZMod d)^a = (2 : ZMod d)^(a % e) := by
  conv_lhs => rw [← Nat.div_add_mod a e]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

private theorem nine_not_dvd {n : ℕ} (hn : 1 < n) (ho : Odd n) (hg : Good n) : ¬ 9 ∣ n := by
  intro h9
  have h := good_pow_zmod hn ho h9 hg
  rw [pow_reduce (by decide : (2 : ZMod 9)^6 = 1)] at h
  have hm : (n - 1) % 6 = 2 ∨ (n - 1) % 6 = 5 := by omega
  rcases hm with he | he <;> rw [he] at h <;> contradiction

private theorem twenty_five_not_dvd {n : ℕ} (hn : 1 < n) (ho : Odd n) (hg : Good n) : ¬ 25 ∣ n := by
  intro h25
  have h := good_pow_zmod hn ho h25 hg
  rw [pow_reduce (by decide : (2 : ZMod 25)^20 = 1)] at h
  have hm : (n - 1) % 20 = 4 ∨ (n - 1) % 20 = 9 ∨
      (n - 1) % 20 = 14 ∨ (n - 1) % 20 = 19 := by omega
  rcases hm with he | he | he | he <;> rw [he] at h <;> contradiction

private theorem both_good_imply_dvd {c u : ℕ} (hc : 1 ≤ c) (hu : 1 < u) (ho : Odd u)
    (hcodd : Odd c) (hx : Good (c * u)) (hy : Good u) : u ∣ 2^(c - 1) - 1 := by
  have h1x : 1 < c * u := hu.trans_le (Nat.le_mul_of_pos_left u (by omega))
  have hbig := good_pow_zmod h1x (hcodd.mul ho) (dvd_mul_left u c) hx
  have hsmall := good_pow_zmod hu ho (dvd_refl u) hy
  have he : c*u - 1 = (u - 1)*c + (c - 1) := by
    have hsplit : c*u = c * ((u - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    rw [mul_add, mul_one, mul_comm c (u - 1)] at hsplit
    omega
  rw [he, pow_add, pow_mul, hsmall, one_pow, one_mul] at hbig
  have hcast : ((2 ^ (c - 1) - 1 : ℕ) : ZMod u) = 0 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hbig, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private theorem quotient_not_good {n c : ℕ} (hn : 17 ≤ n) (hc : c = 3 ∨ c = 5)
    (ho : Odd n) (hdiv : c ∣ n) (hg : Good n) : ¬ Good (n / c) := by
  intro hq
  set u := n / c with huDef
  have hnEq : c * u = n := Nat.mul_div_cancel' hdiv
  have hcpos : 1 ≤ c := by rcases hc with rfl | rfl <;> decide
  have hcodd : Odd c := by rcases hc with rfl | rfl <;> decide
  have huOdd : Odd u := ((Nat.odd_mul.mp (hnEq ▸ ho)).2 : Odd u)
  have hu : 1 < u := by
    rcases hc with rfl | rfl <;> omega
  have hdu := both_good_imply_dvd hcpos hu huOdd hcodd (show Good (c*u) by rwa [hnEq]) hq
  rcases hc with rfl | rfl
  · have hd3 : u ∣ 3 := hdu
    have hule := Nat.le_of_dvd (by decide : 0 < 3) hd3
    omega
  · have hd15 : u ∣ 15 := hdu
    have h4 : 4 ≤ u := by omega
    have hvalid : ∀ d ∈ Nat.divisors 15, 4 ≤ d → 5 ∣ d := by decide
    have h5 := hvalid u (Nat.mem_divisors.mpr ⟨hd15, by decide⟩) h4
    have h25 : 25 ∣ n := by
      obtain ⟨v, hv⟩ := h5
      refine ⟨v, ?_⟩
      rw [← hnEq, hv]
      ring
    exact twenty_five_not_dvd (by omega) ho hg h25

/-- Exclude a gap-six pair of multiples of three when one is divisible by five. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → n % 9 = 6 → (n % 20 = 5 ∨ n % 20 = 19) →
    ¬ Good (n / 3) → ¬ Good ((n + 6) / 3) → ¬(Good n ∧ Good (n + 6))

/-- Exclude the other oriented pairs of a five-multiple and a three-multiple. -/
def H2 : Prop := ∀ x y : ℕ, 17 ≤ x → 17 ≤ y → x % 20 = 5 → ¬ 3 ∣ x → 3 ∣ y →
    ¬ 25 ∣ x → ¬ 9 ∣ y → (y = x + 2 ∨ y = x + 4 ∨ x = y + 2) →
    ¬ Good (x / 5) → ¬ Good (y / 3) → ¬(Good x ∧ Good y)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1.H2 := by
  intro hSix hOther m hm hres hall
  have hmOdd : Odd m := ⟨m / 2, by omega⟩
  have hOdd (i : ℕ) : Odd (m + 2 * i) := ⟨m / 2 + i, by omega⟩
  have h0 := hall 0 (by decide)
  have h1 := hall 1 (by decide)
  have h2 := hall 2 (by decide)
  have h3 := hall 3 (by decide)
  have h4 := hall 4 (by decide)
  change Good m at h0
  change Good (m + 2) at h1
  change Good (m + 4) at h2
  change Good (m + 6) at h3
  change Good (m + 8) at h4
  by_cases hm3 : 3 ∣ m
  · have hm9 := nine_not_dvd (by omega) hmOdd h0
    have h39 := nine_not_dvd (by omega) (hOdd 3) h3
    have hres9 : m % 9 = 6 := by omega
    exact hSix m hm hres9 hres
      (quotient_not_good hm (Or.inl rfl) hmOdd hm3 h0)
      (quotient_not_good (by omega) (Or.inl rfl) (hOdd 3) (by omega) h3) ⟨h0, h3⟩
  · have hPair {x y : ℕ} (hx : 17 ≤ x) (hy : 17 ≤ y) (hxOdd : Odd x) (hyOdd : Odd y)
        (hx20 : x % 20 = 5) (hx3 : ¬ 3 ∣ x) (hy3 : 3 ∣ y)
        (hshift : y = x + 2 ∨ y = x + 4 ∨ x = y + 2) (hxG : Good x) (hyG : Good y) : False :=
      hOther x y hx hy hx20 hx3 hy3 (twenty_five_not_dvd (by omega) hxOdd hxG)
        (nine_not_dvd (by omega) hyOdd hyG) hshift
        (quotient_not_good hx (Or.inr rfl) hxOdd (by omega) hxG)
        (quotient_not_good hy (Or.inl rfl) hyOdd hy3 hyG) ⟨hxG, hyG⟩
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with hm1 | hm2
    · rcases hres with h5 | h19
      · exact hPair hm (by omega) hmOdd (hOdd 1) h5 hm3 (by omega) (Or.inl rfl) h0 h1
      · exact hPair (by omega) (by omega) (hOdd 3) (hOdd 4) (by omega) (by omega)
          (by omega) (Or.inl (by omega)) h3 h4
    · rcases hres with h5 | h19
      · exact hPair hm (by omega) hmOdd (hOdd 2) h5 hm3 (by omega)
          (Or.inr (Or.inl rfl)) h0 h2
      · exact hPair (by omega) (by omega) (hOdd 3) (hOdd 2) (by omega) (by omega)
          (by omega) (Or.inr (Or.inr (by omega))) h3 h2

end OMA.R_oeis_a230668_R1_H2_R2
