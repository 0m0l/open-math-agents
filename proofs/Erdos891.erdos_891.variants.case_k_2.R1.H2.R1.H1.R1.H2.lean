import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1
import Mathlib

/-! Erdős 891. Proper powers one below a small multiple of a prime power. -/
-- Credit: @pankajarm

open Finset Filter
open scoped ArithmeticFunction.omega

/-- For odd base and odd exponent the alternating geometric factor is odd.
Increasing the exponent by two adds a multiple of twice the linear factor. -/
private theorem odd_geometric_two {x k : ℕ} (hx : Odd x) (hk : Odd k) :
    ∃ j : ℕ, x ^ k + 1 = (x + 1) * (2 * j + 1) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨a, rfl⟩ := hk
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + x ^ (2 * a + 1) * u, ?_⟩
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega, pow_add]
    calc
      _ = x ^ (2 * a + 1) + 1 + x ^ (2 * a + 1) * (x + 1) * (2 * u) := by
        rw [hu]
        ring
      _ = _ := by rw [hj]; ring

theorem two_power_gap : ∀ s c x k : ℕ, 8 ≤ s → (c = 1 ∨ c = 3) →
    2 ≤ x → 2 ≤ k → x ^ k + 1 ≠ c * 2 ^ s := by
  intro s c x k hs hc hx hk h
  have hd : 2 ^ s ∣ x ^ k + 1 := h.symm ▸ dvd_mul_left _ _
  have hd4 : 4 ∣ x ^ k + 1 := (pow_dvd_pow 2 (show 2 ≤ s by omega)).trans hd
  have hxo : Odd x := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have h2 : 2 ∣ x ^ k := dvd_pow (even_iff_two_dvd.mp he) (by omega)
    omega
  have hko : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t, rfl⟩
    rw [pow_add, ← sq] at hd4
    have hsq : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0 := by decide
    apply hsq ((x ^ t : ℕ) : ZMod 4)
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd4
  obtain ⟨j, hj⟩ := odd_geometric_two hxo hko
  rw [hj] at hd
  have hcop : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.mpr ⟨j, rfl⟩
  have hle := Nat.le_of_dvd (Nat.succ_pos x) ((hcop.pow_left s).dvd_of_dvd_mul_right hd)
  have hlo : 256 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hbig : 4 ≤ x := by omega
  have hsq : x ^ 2 ≤ x ^ k := Nat.pow_le_pow_right (by omega) hk
  have hup := Nat.mul_le_mul (show c ≤ 3 by omega) hle
  nlinarith

/-- The gap between odd powers and the size permitted by lifting at 3. -/
private theorem three_gap_growth {x k : ℕ} (hx : 3 ≤ x) (hk : 3 ≤ k) :
    2 * ((x + 1) * k) < x ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
    ring_nf
    omega
  | succ k hk ih =>
    have h := Nat.mul_le_mul_left (2 * (x+1)) (show k+1 ≤ k*x by nlinarith)
    rw [pow_succ]
    exact lt_of_le_of_lt (by simpa only [mul_assoc] using h)
      (Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < x))

/-- A factor on the ternary ray cannot be a proper power. -/
theorem three_power_gap : ∀ s x k : ℕ, 8 ≤ s → 2 ≤ x → 2 ≤ k → x ^ k + 1 ≠ 2 * 3 ^ s := by
  intro s x k hs hx hk he
  have hx3 : 3 ≤ x := by
    by_contra! h
    have hx2 : x = 2 := by omega
    have := dvd_pow_self 2 (by omega : k ≠ 0)
    rw [hx2] at he
    omega
  have hd : 3 ^ s ∣ x ^ k + 1 := by rw [he]; exact dvd_mul_left _ _
  have ht : 3 ∣ x ^ k + 1 := (dvd_pow_self 3 (by omega : s ≠ 0)).trans hd
  have ho : Odd k := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨m, rfl⟩
    rw [pow_add] at ht
    have : ∀ z : ℕ, ¬ 3 ∣ z * z + 1 := by
      intro z hz
      have hm : (z * z + 1) % 3 = (z % 3 * (z % 3) + 1) % 3 := by
        rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
      rw [Nat.dvd_iff_mod_eq_zero, hm] at hz
      have hz3 := Nat.mod_lt z (by decide : 0 < 3)
      interval_cases z % 3 <;> norm_num at hz
    exact this _ ht
  have hu : ¬ 3 ∣ x := fun h => by
    have := dvd_pow h (by omega : k ≠ 0)
    omega
  have hu1 : 3 ∣ x + 1 := by
    by_contra h
    have hm : x ≡ 1 [MOD 3] := by
      change x % 3 = 1 % 3
      omega
    have hz := hm.pow k
    rw [one_pow] at hz
    change x ^ k % 3 = 1 % 3 at hz
    omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval := padicValNat.pow_add_pow (p := 3) (x := x) (y := 1)
    (by decide) hu1 hu ho
  rw [one_pow, ← padicValNat.mul (by omega : x + 1 ≠ 0) (by omega : k ≠ 0)] at hval
  have hdiv : 3 ^ s ∣ (x + 1) * k := by
    rw [Nat.pow_dvd_iff_le_padicValNat (by decide) (by positivity), ← hval]
    exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (by positivity)).mp hd
  have hk3 : 3 ≤ k := by
    obtain ⟨m, hm⟩ := ho
    omega
  have := three_gap_growth hx3 hk3
  have := Nat.le_of_dvd (by positivity) hdiv
  omega

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1.H2 :=
  ⟨two_power_gap, three_power_gap⟩
