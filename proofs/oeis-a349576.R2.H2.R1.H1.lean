import OMAReductions.R_oeis_a349576_R2_H2_R1
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
Proof of `oeis-a349576.R2.H2.R1.H1`:
Rules out eventual period `p = 3` with `1 < gcd((pair n).2, (pair n).1)` infinitely often
for OEIS A349576 (`a(1) = 1, a(2) = 5, a(n) = (a(n-1)+a(n-2))/gcd(a(n-1),a(n-2)) + 1`).

1. By induction, every term in `pair n` is odd (`pair_odd`), so every pairwise gcd is odd.
2. The only predecessor of `(3, 3)` under the recurrence is `(3, 3)` itself, so `pair n ≠ (3, 3)`
   for all `n` (`pair_ne_three_three`).
3. At any index `n ≥ max N 1` with `g₁ = gcd(y, x) ≥ 3`, the period-3 equations
   `g₁*(z-1) = y+x`, `g₂*(x-1) = z+y`, `g₃*(y-1) = x+z` force `x, y, z ≥ 3` odd:
   - `g₂ = g₃ = 1` gives `x + y - 2 = x + y + 2z`, impossible.
   - Exactly one of `g₂, g₃` equals `1` gives `(g₁-1)(z-1) = 2(y+1)` and `(g₃-1)(y-1) = 2(z+1)`
     (up to swapping `x, y`), which forces `y, z ≥ 5` and `(y-5)(z-5) + 2(y-5) + 2(z-5) ≤ 4`,
     leaving no valid odd solution (`asym_impossible`).
   - `g₁, g₂, g₃ ≥ 3` gives `3(x + y + z - 3) ≤ 2(x + y + z)`, forcing `x = y = z = 3`,
     contradicting `pair_ne_three_three`.
-/

namespace A349576R2H2R1H1

open OMA.S_oeis_a349576

private lemma odd_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : m % 2 = 1) : d % 2 = 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_mod] at hm
  by_contra h
  have h0 : d % 2 = 0 := by omega
  rw [h0] at hm
  simp at hm

private lemma odd_next {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ((y + x) / Nat.gcd y x + 1) % 2 = 1 := by
  have hdvd : Nat.gcd y x ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  have hgodd : Nat.gcd y x % 2 = 1 := odd_of_dvd_odd (Nat.gcd_dvd_left y x) hy
  obtain ⟨q, hq⟩ := hdvd
  have hqeven : q % 2 = 0 := by
    by_contra h
    have hq1 : q % 2 = 1 := by omega
    have hmul : (Nat.gcd y x * q) % 2 = 1 := by rw [Nat.mul_mod, hgodd, hq1]
    omega
  have hgpos : 0 < Nat.gcd y x := Nat.gcd_pos_of_pos_left x (by omega)
  have hdiv : (y + x) / Nat.gcd y x = q := by rw [hq, Nat.mul_div_cancel_left q hgpos]
  omega

private lemma pair_odd : ∀ n : ℕ, (pair n).1 % 2 = 1 ∧ (pair n).2 % 2 = 1
  | 0 => by simp [pair]
  | n + 1 => by
    have ⟨h1, h2⟩ := pair_odd n
    exact ⟨h2, odd_next h1 h2⟩

private lemma pair_ne_three_three : ∀ n : ℕ, pair n ≠ (3, 3)
  | 0 => by decide
  | n + 1 => by
    intro h
    have hstep : pair (n + 1) = ((pair n).2, ((pair n).2 + (pair n).1) / Nat.gcd (pair n).2 (pair n).1 + 1) := rfl
    rw [hstep] at h
    have hy : (pair n).2 = 3 := congr_arg Prod.fst h
    have hz : ((pair n).2 + (pair n).1) / Nat.gcd (pair n).2 (pair n).1 + 1 = 3 := congr_arg Prod.snd h
    rw [hy] at hz
    have hdiv : (3 + (pair n).1) / Nat.gcd 3 (pair n).1 = 2 := by omega
    have hg : Nat.gcd 3 (pair n).1 ∣ 3 := Nat.gcd_dvd_left 3 (pair n).1
    have hgle : Nat.gcd 3 (pair n).1 ≤ 3 := Nat.le_of_dvd (by omega) hg
    have hgpos : 0 < Nat.gcd 3 (pair n).1 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgodd : Nat.gcd 3 (pair n).1 % 2 = 1 := odd_of_dvd_odd hg (by norm_num)
    have hmul : Nat.gcd 3 (pair n).1 * 2 = 3 + (pair n).1 := by
      have hdvd : Nat.gcd 3 (pair n).1 ∣ 3 + (pair n).1 :=
        Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      rw [← hdiv, Nat.mul_div_cancel' hdvd]
    have hx : (pair n).1 = 3 := by
      have hcases : Nat.gcd 3 (pair n).1 = 1 ∨ Nat.gcd 3 (pair n).1 = 3 := by omega
      rcases hcases with h1 | h3 <;> omega
    exact pair_ne_three_three n (Prod.ext hx hy)

/-- Asymmetric case: `g₁ ≥ 3`, `g₂ = 1`, `g₃ ≥ 3` is impossible for odd `x, y, z ≥ 3`. -/
private lemma asym_impossible {x y z g₁ g₃ : ℕ}
    (hy3 : 3 ≤ y) (hz3 : 3 ≤ z)
    (hyodd : y % 2 = 1) (hzodd : z % 2 = 1)
    (hg₁ : 3 ≤ g₁) (hg₃ : 3 ≤ g₃)
    (hg₁_odd : g₁ % 2 = 1) (hg₃_odd : g₃ % 2 = 1)
    (hg₁_dvd_y : g₁ ∣ y) (hg₃_dvd_z : g₃ ∣ z)
    (heq1 : g₁ * (z - 1) = x + y)
    (heq2 : x - 1 = y + z)
    (heq3 : g₃ * (y - 1) = z + x) : False := by
  have hx_eq : x = y + z + 1 := by omega
  have hA : (g₁ - 1) * (z - 1) = 2 * (y + 1) := by
    have : (g₁ - 1) * (z - 1) + (z - 1) = g₁ * (z - 1) := by
      rw [Nat.sub_mul, one_mul]; omega
    omega
  have hB : (g₃ - 1) * (y - 1) = 2 * (z + 1) := by
    have : (g₃ - 1) * (y - 1) + (y - 1) = g₃ * (y - 1) := by
      rw [Nat.sub_mul, one_mul]; omega
    omega
  have hy5 : 5 ≤ y := by
    by_contra hy_lt
    have hy_eq : y = 3 := by omega
    subst hy_eq
    have : g₃ = z + 2 := by omega
    have hle : g₃ ≤ z := Nat.le_of_dvd (by omega) hg₃_dvd_z
    omega
  have hz5 : 5 ≤ z := by
    by_contra hz_lt
    have hz_eq : z = 3 := by omega
    subst hz_eq
    have : g₁ = y + 2 := by omega
    have hle : g₁ ≤ y := Nat.le_of_dvd (by omega) hg₁_dvd_y
    omega
  by_cases h33 : g₁ = 3 ∧ g₃ = 3
  · rcases h33 with ⟨rfl, rfl⟩
    omega
  · have hprod8 : 8 ≤ (g₁ - 1) * (g₃ - 1) := by
      have : 5 ≤ g₁ ∨ 5 ≤ g₃ := by omega
      rcases this with h5 | h5
      · exact le_trans (by decide : 8 ≤ 4 * 2) (Nat.mul_le_mul (by omega) (by omega))
      · exact le_trans (by decide : 8 ≤ 2 * 4) (Nat.mul_le_mul (by omega) (by omega))
    have hmul : (g₁ - 1) * (g₃ - 1) * ((z - 1) * (y - 1)) = 4 * ((y + 1) * (z + 1)) := by
      calc (g₁ - 1) * (g₃ - 1) * ((z - 1) * (y - 1))
          = ((g₁ - 1) * (z - 1)) * ((g₃ - 1) * (y - 1)) := by ring
        _ = (2 * (y + 1)) * (2 * (z + 1)) := by rw [hA, hB]
        _ = 4 * ((y + 1) * (z + 1)) := by ring
    have hineq : 2 * ((z - 1) * (y - 1)) ≤ (y + 1) * (z + 1) := by
      have h8 : 8 * ((z - 1) * (y - 1)) ≤ 4 * ((y + 1) * (z + 1)) := by
        rw [← hmul]; exact Nat.mul_le_mul_right _ hprod8
      omega
    obtain ⟨a, rfl⟩ : ∃ a, y = a + 5 := ⟨y - 5, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, z = b + 5 := ⟨z - 5, by omega⟩
    have hsimp1 : 2 * ((b + 5 - 1) * (a + 5 - 1)) = 2 * (a * b) + 8 * a + 8 * b + 32 := by
      have : b + 5 - 1 = b + 4 := by omega
      have : a + 5 - 1 = a + 4 := by omega
      rw [show b + 5 - 1 = b + 4 by omega, show a + 5 - 1 = a + 4 by omega]; ring
    have hsimp2 : (a + 5 + 1) * (b + 5 + 1) = a * b + 6 * a + 6 * b + 36 := by ring
    have hab : a * b + 2 * a + 2 * b ≤ 4 := by omega
    have hcases : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
      have ha2 : a = 0 ∨ a = 2 := by omega
      have hb2 : b = 0 ∨ b = 2 := by omega
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩
      · omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : g₁ = 4 := by omega
      omega
    · have : g₁ = 3 := by omega
      subst this
      have : 3 ∣ 5 := hg₁_dvd_y
      omega
    · have : g₃ = 3 := by omega
      subst this
      have : 3 ∣ 5 := hg₃_dvd_z
      omega

end A349576R2H2R1H1

theorem OMA.solution : OMA.R_oeis_a349576_R2_H2_R1.H1 := by
  rintro ⟨N, hper, hinf⟩
  obtain ⟨n, hn, hg1_gt⟩ := hinf (max N 1)
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  set x := (OMA.S_oeis_a349576.pair n).1
  set y := (OMA.S_oeis_a349576.pair n).2
  set z := (OMA.S_oeis_a349576.pair (n + 1)).2
  have hodd0 := A349576R2H2R1H1.pair_odd n
  have hodd1 := A349576R2H2R1H1.pair_odd (n + 1)
  have hxodd : x % 2 = 1 := hodd0.1
  have hyodd : y % 2 = 1 := hodd0.2
  have hzodd : z % 2 = 1 := hodd1.2
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hzpos : 0 < z := by omega
  have hz_eq : (y + x) / Nat.gcd y x + 1 = z := rfl
  have hx_eq : (z + y) / Nat.gcd z y + 1 = x := by
    have h1 : OMA.S_oeis_a349576.a (n + 4) = OMA.S_oeis_a349576.a (n + 1) := hper (n + 1) (by omega)
    simp only [OMA.S_oeis_a349576.a, show n + 4 - 1 = n + 3 by omega,
      show n + 1 - 1 = n by omega] at h1
    change (OMA.S_oeis_a349576.pair (n + 2)).2 = x at h1
    have hp2 : (OMA.S_oeis_a349576.pair (n + 2)).2 = (z + y) / Nat.gcd z y + 1 := rfl
    rw [hp2] at h1
    exact h1
  have hy_eq : (x + z) / Nat.gcd x z + 1 = y := by
    have h1 : OMA.S_oeis_a349576.a (n + 5) = OMA.S_oeis_a349576.a (n + 2) := hper (n + 2) (by omega)
    simp only [OMA.S_oeis_a349576.a, show n + 5 - 1 = n + 4 by omega,
      show n + 2 - 1 = n + 1 by omega] at h1
    change (OMA.S_oeis_a349576.pair (n + 3)).2 = y at h1
    have hp3 : (OMA.S_oeis_a349576.pair (n + 3)).2 =
        ((OMA.S_oeis_a349576.pair (n + 2)).2 + z) / Nat.gcd (OMA.S_oeis_a349576.pair (n + 2)).2 z + 1 := rfl
    have hp2x : (OMA.S_oeis_a349576.pair (n + 2)).2 = x := by
      have hp2 : (OMA.S_oeis_a349576.pair (n + 2)).2 = (z + y) / Nat.gcd z y + 1 := rfl
      rw [hp2]; exact hx_eq
    rw [hp3, hp2x] at h1
    exact h1
  have hmul1 : Nat.gcd y x * (z - 1) = y + x ∧ 3 ≤ z := by
    have hdvd : Nat.gcd y x ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hm : Nat.gcd y x * (z - 1) = y + x := by
      have : (y + x) / Nat.gcd y x = z - 1 := by omega
      rw [← this, Nat.mul_div_cancel' hdvd]
    have hz3 : 3 ≤ z := by
      by_contra h; have : z = 1 := by omega
      rw [this] at hm; simp at hm; omega
    exact ⟨hm, hz3⟩
  have hmul2 : Nat.gcd z y * (x - 1) = z + y ∧ 3 ≤ x := by
    have hdvd : Nat.gcd z y ∣ z + y := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hm : Nat.gcd z y * (x - 1) = z + y := by
      have : (z + y) / Nat.gcd z y = x - 1 := by omega
      rw [← this, Nat.mul_div_cancel' hdvd]
    have hx3 : 3 ≤ x := by
      by_contra h; have : x = 1 := by omega
      rw [this] at hm; simp at hm; omega
    exact ⟨hm, hx3⟩
  have hmul3 : Nat.gcd x z * (y - 1) = x + z ∧ 3 ≤ y := by
    have hdvd : Nat.gcd x z ∣ x + z := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hm : Nat.gcd x z * (y - 1) = x + z := by
      have : (x + z) / Nat.gcd x z = y - 1 := by omega
      rw [← this, Nat.mul_div_cancel' hdvd]
    have hy3 : 3 ≤ y := by
      by_contra h; have : y = 1 := by omega
      rw [this] at hm; simp at hm; omega
    exact ⟨hm, hy3⟩
  set g₁ := Nat.gcd y x
  set g₂ := Nat.gcd z y
  set g₃ := Nat.gcd x z
  have hg₁_odd : g₁ % 2 = 1 := A349576R2H2R1H1.odd_of_dvd_odd (Nat.gcd_dvd_left y x) hyodd
  have hg₂_odd : g₂ % 2 = 1 := A349576R2H2R1H1.odd_of_dvd_odd (Nat.gcd_dvd_left z y) hzodd
  have hg₃_odd : g₃ % 2 = 1 := A349576R2H2R1H1.odd_of_dvd_odd (Nat.gcd_dvd_left x z) hxodd
  have hg₁_ge3 : 3 ≤ g₁ := by omega
  by_cases hg₂_1 : g₂ = 1
  · by_cases hg₃_1 : g₃ = 1
    · rw [hg₂_1, one_mul] at hmul2
      rw [hg₃_1, one_mul] at hmul3
      omega
    · have hg₃_ge3 : 3 ≤ g₃ := by omega
      exact A349576R2H2R1H1.asym_impossible (x := x) hmul3.2 hmul1.2 hyodd hzodd
        hg₁_ge3 hg₃_ge3 hg₁_odd hg₃_odd (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right x z)
        (by rw [hmul1.1, add_comm]) (by rw [hg₂_1, one_mul] at hmul2; omega)
        (by rw [hmul3.1, add_comm])
  · have hg₂_ge3 : 3 ≤ g₂ := by omega
    by_cases hg₃_1 : g₃ = 1
    · exact A349576R2H2R1H1.asym_impossible (x := y) hmul2.2 hmul1.2 hxodd hzodd
        hg₁_ge3 hg₂_ge3 hg₁_odd hg₂_odd (Nat.gcd_dvd_right y x) (Nat.gcd_dvd_left z y)
        hmul1.1 (by rw [hg₃_1, one_mul] at hmul3; omega) hmul2.1
    · have hg₃_ge3 : 3 ≤ g₃ := by omega
      have h1 : 3 * (z - 1) ≤ y + x := by
        calc 3 * (z - 1) ≤ g₁ * (z - 1) := Nat.mul_le_mul_right _ hg₁_ge3
          _ = y + x := hmul1.1
      have h2 : 3 * (x - 1) ≤ z + y := by
        calc 3 * (x - 1) ≤ g₂ * (x - 1) := Nat.mul_le_mul_right _ hg₂_ge3
          _ = z + y := hmul2.1
      have h3 : 3 * (y - 1) ≤ x + z := by
        calc 3 * (y - 1) ≤ g₃ * (y - 1) := Nat.mul_le_mul_right _ hg₃_ge3
          _ = x + z := hmul3.1
      have hxy : x = 3 ∧ y = 3 := by omega
      exact A349576R2H2R1H1.pair_ne_three_three n (Prod.ext hxy.1 hxy.2)
