import OMAReductions.R_oeis_a186253_R1

/-!
A terminal decrement `d > 1` that hits zero must be preceded, in the same
constant-sum countdown phase, by a proper gcd drop `g = gcd(v i, i + 1) > 1`
(a reset from zero is impossible). Furthermore:
- `g` divides `i + 1 + v (i + 1)` while `d` divides `i + 2 + v (i + 1)`, so
  `gcd(g, d) = 1`; hence `d < v (i + 1)` strictly (no immediate terminal drop).
- The sum `i + 2 + v (i + 1)` is odd, so `d` is odd (`3 ≤ d` if prime,
  `9 ≤ d` if composite).
- Every `x` in `(d, v (i + 1)]` is coprime to `i + 2 + v (i + 1)`, which
  forces `v (i + 1) < d + d.minFac` for both prime (`v (i + 1) < 2 * d`)
  and composite `d`.
-/

namespace OMA.R_oeis_a186253_R1_H1_R1

open OMA.S_oeis_a186253 (v)
open OMA.R_oeis_a186253_R1 (after_positive after_zero gcd_dvd_landing)

theorem odd_sum_ge_two (k : ℕ) : Odd ((k + 2) + 1 + v (k + 2)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let j := k + 2
    change Odd (j + 1 + v j) at ih
    change Odd ((j + 1) + 1 + v (j + 1))
    by_cases h : v j = 0
    · rw [after_zero j h]
      exact ⟨j + 1, by omega⟩
    · have pos : 0 < v j := by omega
      have oddG := ih.of_dvd_nat (dvd_add (Nat.gcd_dvd_right (v j) (j + 1))
        (Nat.gcd_dvd_left (v j) (j + 1)))
      have h₁ := Nat.odd_iff.mp ih
      have h₂ := Nat.odd_iff.mp oddG
      have h₃ := Nat.gcd_le_left (j + 1) pos
      rw [after_positive j pos, Nat.odd_iff]
      omega

theorem countdown_phase (k : ℕ) (hk : 0 < v k) :
    ∃ j ≤ k, (j = 0 ∨ v (j - 1) = 0 ∨ 1 < Nat.gcd (v (j - 1)) j) ∧
      (∀ i, j ≤ i → i ≤ k → i + v i = k + v k) ∧
      (∀ i, j ≤ i → i < k → Nat.gcd (v i) (i + 1) = 1) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, Or.inl rfl, ?_, ?_⟩
    · intro i _ hi
      obtain rfl : i = 0 := by omega
      rfl
    · intro i _ hi
      omega
  | succ k ih =>
    by_cases hzero : v k = 0
    · refine ⟨k + 1, le_rfl, Or.inr (Or.inl (by simpa using hzero)), ?_, ?_⟩
      · intro i hlo hhi
        obtain rfl : i = k + 1 := by omega
        rfl
      · intro i hlo hhi
        omega
    have hpos : 0 < v k := Nat.pos_of_ne_zero hzero
    by_cases hunit : Nat.gcd (v k) (k + 1) = 1
    · obtain ⟨j, hj, hstart, hsum, hsteps⟩ := ih hpos
      have hnext := after_positive k hpos
      rw [hunit] at hnext
      have hsame : k + 1 + v (k + 1) = k + v k := by omega
      refine ⟨j, by omega, hstart, ?_, ?_⟩
      · intro i hlo hhi
        by_cases hi : i = k + 1
        · subst i
          rfl
        · rw [hsum i hlo (by omega)]
          omega
      · intro i hlo hhi
        by_cases hi : i = k
        · simpa [hi] using hunit
        · exact hsteps i hlo (by omega)
    · have hgpos : 0 < Nat.gcd (v k) (k + 1) := Nat.gcd_pos_of_pos_left _ hpos
      refine ⟨k + 1, le_rfl, Or.inr (Or.inr ?_), ?_, ?_⟩
      · simpa only [Nat.add_sub_cancel] using (show 1 < Nat.gcd (v k) (k + 1) by omega)
      · intro i hlo hhi
        obtain rfl : i = k + 1 := by omega
        rfl
      · intro i hlo hhi
        omega

theorem phase_coprime {j k x : ℕ}
    (hsum : ∀ i, j ≤ i → i ≤ k → i + v i = k + v k)
    (hsteps : ∀ i, j ≤ i → i < k → Nat.gcd (v i) (i + 1) = 1)
    (hj : j ≤ k) (hlo : v k < x) (hhi : x ≤ v j) :
    Nat.gcd x (k + 1 + v k) = 1 := by
  have hstart := hsum j le_rfl hj
  let i := k + v k - x
  have hlo_i : j ≤ i := by dsimp [i]; omega
  have hhi_i : i < k := by dsimp [i]; omega
  have hsum_i := hsum i hlo_i hhi_i.le
  have hv : v i = x := by omega
  have htotal : k + 1 + v k = i + 1 + x := by dsimp [i]; omega
  rw [htotal, Nat.gcd_add_self_right]
  simpa only [hv] using hsteps i hlo_i hhi_i

theorem no_reset_phase {j d : ℕ} (hj : 0 < j) (hreset : v (j - 1) = 0)
    (hd : 1 < d) (hle : d ≤ j) (hdiv : d ∣ 2 * j + 1)
    (hcop : ∀ x, d < x → x ≤ j → Nat.gcd x (2 * j + 1) = 1) : False := by
  obtain ⟨t, ht⟩ := hdiv
  have ht3 : 3 ≤ t := by
    by_contra! h
    have hmul : d * t ≤ d * 2 := Nat.mul_le_mul_left d (by omega)
    omega
  by_cases ht_eq : t = 3
  · have hthree : (3 : ℕ) ∣ 2 * j + 1 := by
      rw [ht, ht_eq, Nat.mul_comm]
      exact dvd_mul_right 3 d
    let x := 3 * (d / 3 + 1)
    by_cases hx : x ≤ j
    · have hg := hcop x (by dsimp [x]; omega) hx
      have hbad : (3 : ℕ) ∣ Nat.gcd x (2 * j + 1) :=
        Nat.dvd_gcd (dvd_mul_right 3 _) hthree
      rw [hg] at hbad
      exact (by decide : ¬ (3 : ℕ) ∣ 1) hbad
    · have hj4 : j = 4 := by dsimp [x] at hx; rw [ht_eq] at ht; omega
      subst j
      exact (by decide : v (4 - 1) ≠ 0) hreset
  · have ht4 : 4 ≤ t := by omega
    have hmul : d * 4 ≤ d * t := Nat.mul_le_mul_left d ht4
    have hx : 2 * d ≤ j := by omega
    have hg := hcop (2 * d) (by omega) hx
    have hbad : d ∣ Nat.gcd (2 * d) (2 * j + 1) :=
      Nat.dvd_gcd (dvd_mul_left d 2) ⟨t, ht⟩
    rw [hg] at hbad
    have := Nat.dvd_one.mp hbad
    omega

theorem drop_coprime_terminal {i d : ℕ} (hdiv : d ∣ i + 2 + v (i + 1)) :
    Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 := by
  let g := Nat.gcd (v i) (i + 1)
  have hg_sum : g ∣ i + 1 + v (i + 1) :=
    dvd_add (Nat.gcd_dvd_right (v i) (i + 1)) (gcd_dvd_landing i)
  have hc_sub : Nat.gcd g d ∣ (i + 2 + v (i + 1)) - (i + 1 + v (i + 1)) :=
    Nat.dvd_sub ((Nat.gcd_dvd_right g d).trans hdiv) ((Nat.gcd_dvd_left g d).trans hg_sum)
  have hone : (i + 2 + v (i + 1)) - (i + 1 + v (i + 1)) = 1 := by omega
  rw [hone] at hc_sub
  exact Nat.dvd_one.mp hc_sub

theorem upper_bound_minFac {N d w : ℕ} (hd : 1 < d) (hdiv : d ∣ N)
    (hcop : ∀ x, d < x → x ≤ w → Nat.gcd x N = 1) :
    w < d + d.minFac := by
  have hfac : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hfac_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  by_contra! hlarge
  have hg := hcop (d + d.minFac) (by have := hfac.two_le; omega) hlarge
  have hbad : d.minFac ∣ Nat.gcd (d + d.minFac) N :=
    Nat.dvd_gcd (dvd_add hfac_dvd (dvd_refl _)) (hfac_dvd.trans hdiv)
  rw [hg] at hbad
  exact hfac.ne_one (Nat.dvd_one.mp hbad)

/-- An odd prime terminal divisor `d` after a proper drop satisfies
`d < v (i + 1) < 2 * d`, `gcd(g, d) = 1`, and coprimality above `d` to the odd
sum `i + 2 + v (i + 1)`; its landing index must be prime. -/
def H1 : Prop :=
  ∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → d.Prime → Odd d →
    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →
    d < v (i + 1) → v (i + 1) < 2 * d → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

/-- An odd composite terminal divisor `d ≥ 9` after a proper drop lies strictly
inside `(v (i + 1) - d.minFac, v (i + 1))`, with `gcd(g, d) = 1` and coprimality
above `d` to the odd sum `i + 2 + v (i + 1)`; its landing index must be prime. -/
def H2 : Prop :=
  ∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → 9 ≤ d → ¬d.Prime → Odd d →
    Odd (i + 2 + v (i + 1)) → Nat.gcd (Nat.gcd (v i) (i + 1)) d = 1 →
    d < v (i + 1) → v (i + 1) < d + d.minFac → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186253_R1.H1 := by
  intro hprime hcomposite k hd hdiv
  obtain ⟨j, hj, hstart, hsum, hsteps⟩ := countdown_phase k (by omega)
  have heq := hsum j le_rfl hj
  have hle : v k ≤ v j := by omega
  have hdivsum : v k ∣ k + 1 + v k := dvd_add hdiv (dvd_refl _)
  have hcop := fun x => phase_coprime hsum hsteps hj (x := x)
  have hj0 : 0 < j := by
    by_contra! h
    have hj_eq : j = 0 := by omega
    subst j
    have hv0 : v 0 = 1 := rfl
    omega
  have hnonzero : v (j - 1) ≠ 0 := by
    intro hz
    have hvj : v j = j := by
      have h := after_zero (j - 1) hz
      rwa [show j - 1 + 1 = j by omega] at h
    have htotal : k + 1 + v k = 2 * j + 1 := by omega
    rw [htotal] at hdivsum
    exact no_reset_phase hj0 hz hd (by omega) hdivsum fun x hx hbound => by
      simpa only [htotal] using hcop x hx (by omega)
  have hdrop : 1 < Nat.gcd (v (j - 1)) j :=
    (hstart.resolve_left (by omega)).resolve_left hnonzero
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hpos : 0 < v i := by simpa using Nat.pos_of_ne_zero hnonzero
  have hproper : 1 < Nat.gcd (v i) (i + 1) := by simpa using hdrop
  have htotal : i + 2 + v (i + 1) = k + 1 + v k := by omega
  have hsize : i + 2 + v (i + 1) - v k + 1 = k + 2 := by omega
  have hdivN : v k ∣ i + 2 + v (i + 1) := by rwa [htotal]
  have hcopN : ∀ x, v k < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1 :=
    fun x hx hx' => by simpa only [htotal] using hcop x hx hx'
  have hcop_gd : Nat.gcd (Nat.gcd (v i) (i + 1)) (v k) = 1 :=
    drop_coprime_terminal hdivN
  have hlt : v k < v (i + 1) := by
    by_contra! hge
    have heq_d : v k = v (i + 1) := by omega
    have hg_d : Nat.gcd (v i) (i + 1) ∣ v k := heq_d ▸ gcd_dvd_landing i
    have hbad : Nat.gcd (v i) (i + 1) = 1 := by
      have h := Nat.dvd_gcd (dvd_refl _) hg_d
      rw [hcop_gd] at h
      exact Nat.dvd_one.mp h
    omega
  have hi2 : 2 ≤ i := by
    by_contra! h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [show v 0 = 1 by decide] at hproper
      omega
    · rw [show v 1 = 0 by decide] at hproper
      omega
  have hodd_prev : Odd (i + 1 + v i) := by
    simpa [Nat.sub_add_cancel hi2] using odd_sum_ge_two (i - 2)
  have hodd_g : Odd (Nat.gcd (v i) (i + 1)) :=
    hodd_prev.of_dvd_nat (dvd_add (Nat.gcd_dvd_right (v i) (i + 1)) (Nat.gcd_dvd_left (v i) (i + 1)))
  have hodd_N : Odd (i + 2 + v (i + 1)) := by
    have hstep : v (i + 1) = v i - Nat.gcd (v i) (i + 1) := after_positive i hpos
    have hgle : Nat.gcd (v i) (i + 1) ≤ v i := Nat.gcd_le_left _ hpos
    have h1 := Nat.odd_iff.mp hodd_prev
    have h2 := Nat.odd_iff.mp hodd_g
    rw [Nat.odd_iff]
    omega
  have hodd_d : Odd (v k) := hodd_N.of_dvd_nat hdivN
  have hbound : v (i + 1) < v k + (v k).minFac := upper_bound_minFac hd hdivN hcopN
  rw [← hsize]
  by_cases hp : (v k).Prime
  · have hbound_p : v (i + 1) < 2 * v k := by
      rw [hp.minFac_eq] at hbound
      omega
    exact hprime i (v k) hpos hproper hp hodd_d hodd_N hcop_gd hlt hbound_p hdivN hcopN
  · have hfac_p : (v k).minFac.Prime := Nat.minFac_prime (by omega)
    have hfac_odd : Odd (v k).minFac := hodd_d.of_dvd_nat (Nat.minFac_dvd (v k))
    have hfac_ge3 : 3 ≤ (v k).minFac := by
      have h2 := hfac_p.two_le
      have ho := Nat.odd_iff.mp hfac_odd
      omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v k) hp
    have hd9 : 9 ≤ v k := by nlinarith
    exact hcomposite i (v k) hpos hproper hd9 hp hodd_d hodd_N hcop_gd hlt hbound hdivN hcopN

end OMA.R_oeis_a186253_R1_H1_R1
