import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1
import Mathlib

/- Erdős 891. Powers below a mixed 2,3-smooth number. -/
-- Credit: @pankajarm

-- The alternating sum argument adapts our proof https://lefttosolve.com/r/103202.
/-- For odd base and odd exponent the alternating geometric factor is odd.
Increasing the exponent by two adds a multiple of twice the linear factor. -/
private theorem minus_odd_geometric {x k : ℕ} (hx : Odd x) (hk : Odd k) :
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

/-- The gap between odd powers and the size permitted by lifting at 3. -/
private theorem minus_gap_growth {x k : ℕ} (hx : 3 ≤ x) (hk : 3 ≤ k) :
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

/-- A positive integer divisible only by 2 and 3, and divisible by both,
cannot exceed a proper power by one. The full 2-part divides the linear
factor, and lifting bounds the 3-part by that of the linear factor times
the exponent. -/
theorem minus_gap : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 1 ≤ u → 1 ≤ v →
    x ^ k + 1 ≠ 2 ^ u * 3 ^ v := by
  intro x k u v hx hk hu hv he
  have htwo : 2 ^ u ∣ x ^ k + 1 := by rw [he]; exact dvd_mul_right _ _
  have hthree : 3 ^ v ∣ x ^ k + 1 := by rw [he]; exact dvd_mul_left _ _
  have h2 : 2 ∣ x ^ k + 1 := (dvd_pow_self 2 (by omega : u ≠ 0)).trans htwo
  have ht : 3 ∣ x ^ k + 1 := (dvd_pow_self 3 (by omega : v ≠ 0)).trans hthree
  have hxo : Odd x := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have := dvd_pow (even_iff_two_dvd.mp h) (by omega : k ≠ 0)
    omega
  have ho : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t, rfl⟩
    rw [pow_add, ← sq] at ht
    have hsq : ∀ z : ZMod 3, z ^ 2 + 1 ≠ 0 := by decide
    apply hsq ((x ^ t : ℕ) : ZMod 3)
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr ht
  have d2 : 2 ^ u ∣ (x + 1) * k := by
    obtain ⟨j, hj⟩ := minus_odd_geometric hxo ho
    rw [hj] at htwo
    have hcop : Nat.Coprime 2 (2 * j + 1) := Nat.coprime_two_left.mpr ⟨j, rfl⟩
    exact dvd_mul_of_dvd_left ((hcop.pow_left u).dvd_of_dvd_mul_right htwo) _
  have hu3 : ¬ 3 ∣ x := fun h => by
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
    (by decide) hu1 hu3 ho
  rw [one_pow, ← padicValNat.mul (by omega : x + 1 ≠ 0) (by omega : k ≠ 0)] at hval
  have hdiv : 3 ^ v ∣ (x + 1) * k := by
    rw [Nat.pow_dvd_iff_le_padicValNat (by decide) (by positivity), ← hval]
    exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (by positivity)).mp hthree
  have hk3 : 3 ≤ k := by
    obtain ⟨m, hm⟩ := ho
    omega
  have hx3 : 3 ≤ x := by
    obtain ⟨m, hm⟩ := hxo
    omega
  have h23 : (2 ^ u).Coprime (3 ^ v) :=
    ((by decide : Nat.Coprime 2 3).pow_left u).pow_right v
  have hd := Nat.le_of_dvd (by positivity) (h23.mul_dvd_of_dvd_of_dvd d2 hdiv)
  have hg := minus_gap_growth hx3 hk3
  omega

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1.H1 :=
  minus_gap
