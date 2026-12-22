import OMAReductions.R_oeis_a087717_R8_H2_R1

/-!
# The two remaining returns in the least-factor-13 branch

After the existing gate the orbit is at the prime `s = (2*w-1)/3`,
where `w = (4*m-3)/5` and `m = (32*p-31)/13`. A composite among its first
three Cunningham successors gives descent except for a division by five
at `8*s-7`. If all three are prime, the original seed and these primes
force `16*s-15` to have least factor eleven. Each residual return then
has two further forced steps unless it already drops below the seed.
-/

-- The initial quotient gate and the prime/composite step lemmas are due to @ilpoli and @MBimrose.
namespace OMA.R_oeis_a087717_R8_H2_R1_H2_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R8

private theorem no_mod {x p : ℕ} (hx : x.Prime) (hp : p.Prime) (hlt : p < x) :
    x % p ≠ 0 := by
  intro h
  exact (ne_of_gt hlt) (prime_dvd_prime_eq hp hx (Nat.dvd_of_mod_eq_zero h))

private theorem chain_mod_five {s : ℕ} (h : 11 < s) (h0 : s.Prime)
    (h1 : (2 * s - 1).Prime) (h2 : (4 * s - 3).Prime) (h3 : (8 * s - 7).Prime) :
    s % 5 = 1 := by
  have a := no_mod h0 Nat.prime_five (by omega)
  have b := no_mod h1 Nat.prime_five (by omega)
  have c := no_mod h2 Nat.prime_five (by omega)
  have d := no_mod h3 Nat.prime_five (by omega)
  have hm : s % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hr : s % 5 <;> omega

private theorem min_three {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1) : 3 ≤ x.minFac := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have := hp.two_le
  have := minFac_ne_two x hodd
  omega

private theorem factor_exclusion {x d : ℕ} (h : x % d ≠ 0) : x.minFac ≠ d := by
  intro e
  exact h (Nat.mod_eq_zero_of_dvd (e ▸ Nat.minFac_dvd x))

private theorem min_five {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (hn : x % 3 ≠ 0) : 5 ≤ x.minFac := by
  have h := min_three hx hodd
  have h3 := factor_exclusion hn
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  by_contra! hlt
  interval_cases hval : x.minFac <;> simp_all
  all_goals norm_num at hp

private theorem min_seven {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) : 7 ≤ x.minFac := by
  have h := min_five hx hodd h3
  have h5' := factor_exclusion h5
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  by_contra! hlt
  interval_cases hval : x.minFac <;> simp_all
  all_goals norm_num at hp

private theorem min_eleven {x : ℕ} (hx : 2 ≤ x) (hodd : x % 2 = 1)
    (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) (h7 : x % 7 ≠ 0) : 11 ≤ x.minFac := by
  have h := min_seven hx hodd h3 h5
  have h7' := factor_exclusion h7
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  by_contra! hlt
  interval_cases hval : x.minFac <;> simp_all
  all_goals norm_num at hp

private theorem forced_step {x d : ℕ} (hx : d < x) (hd : d.Prime) (hdiv : x % d = 0)
    (hmin : d ≤ x.minFac) : step x = x / d := by
  have hdvd := Nat.dvd_of_mod_eq_zero hdiv
  have hle := Nat.minFac_le_of_dvd hd.two_le hdvd
  have hcomp : ¬ x.Prime := by
    intro h
    exact (ne_of_gt hx) (prime_dvd_prime_eq hd h hdvd)
  rw [step_comp x (hd.two_le.trans hx.le) hcomp, le_antisymm hle hmin]

private theorem composite_descent {x p d : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime)
    (hd : d ≤ x.minFac) (hb : x < d * p) : step x < p := by
  rw [step_comp x hx hc, Nat.div_lt_iff_lt_mul (Nat.minFac_pos x)]
  exact hb.trans_le (mul_comm d p ▸ Nat.mul_le_mul_left p hd)

private theorem precompose {p x y n : ℕ} (h : step^[n] x = y)
    (hy : ∃ j : ℕ, step^[j] y < p) : ∃ j : ℕ, step^[j] x < p := by
  obtain ⟨j, hj⟩ := hy
  exact ⟨j + n, by rwa [Function.iterate_add_apply, h]⟩

private theorem drop_or_thirds {p v : ℕ} (hv : 4 ≤ v) (hb : v < 3 * p)
    (hodd : v % 2 = 1) (h3 : v % 3 = 2)
    (h : v.Prime → ((2 * v - 1) / 3).Prime → ∃ j : ℕ, step^[j] ((2 * v - 1) / 3) < p) :
    ∃ j : ℕ, step^[j] v < p := by
  by_cases hvp : v.Prime
  · have hs : step^[2] v = (2 * v - 1) / 3 := by
      change step (step v) = _
      rw [step_prime _ hvp, forced_step (by omega) Nat.prime_three (by omega)
        (min_three (by omega) (by omega))]
    apply precompose hs
    by_cases hq : ((2 * v - 1) / 3).Prime
    · exact h hvp hq
    · exact ⟨1, composite_descent (by omega) hq (min_three (by omega) (by omega)) (by omega)⟩
  · exact ⟨1, composite_descent (by omega) hvp (min_three (by omega) hodd) hb⟩

private theorem prime_pair_or_descent {p z : ℕ} (hz : z.Prime) (hz0 : 11 < z)
    (hzBound : 2 * z < 3 * p) :
    (∃ j : ℕ, step^[j] z < p) ∨ (2 * z - 1).Prime ∧ (4 * z - 3).Prime := by
  by_cases ht : (2 * z - 1).Prime
  swap
  · left
    refine ⟨2, ?_⟩
    change step (step z) < p
    rw [step_prime _ hz]
    exact composite_descent (by omega) ht (min_three (by omega) (by omega)) (by omega)
  by_cases hu : (4 * z - 3).Prime
  · exact Or.inr ⟨ht, hu⟩
  left
  have hzThree : z % 3 = 1 := by
    have hz' := no_mod hz Nat.prime_three (by omega)
    have ht' := no_mod ht Nat.prime_three (by omega)
    omega
  have h2 : step^[2] z = 4 * z - 3 := by
    change step (step z) = _
    rw [step_prime _ hz, step_prime _ ht]
    omega
  apply precompose h2
  by_cases hdiv : (4 * z - 3) % 5 = 0
  · let q := (4 * z - 3) / 5
    have hq : 5 * q = 4 * z - 3 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    have hstep : step^[1] (4 * z - 3) = q :=
      forced_step (by omega) Nat.prime_five hdiv (min_five (by omega) (by omega) (by omega))
    apply precompose hstep
    apply drop_or_thirds (by omega) (by omega) (by omega) (by omega)
    intro _ _
    exact ⟨0, by change (2 * q - 1) / 3 < p; omega⟩
  · exact ⟨1, composite_descent (by omega) hu
      (min_seven (by omega) (by omega) (by omega) hdiv) (by omega)⟩

private theorem residue_two_descent {p z : ℕ} (hz : z.Prime) (hz0 : 11 < z)
    (hzBound : 2 * z < 3 * p) (hzFive : z % 5 = 2) : ∃ j : ℕ, step^[j] z < p := by
  rcases prime_pair_or_descent hz hz0 hzBound with hd | ⟨_, hp⟩
  · exact hd
  · have hnot := no_mod hp Nat.prime_five (by omega)
    omega

set_option maxHeartbeats 1500000 in
private theorem force_eleven {p m : ℕ} (hp0 : 19 < p) (hP : p.Prime) (hp5 : p % 5 = 1)
    (hp1 : (2 * p - 1).Prime) (hp2 : (4 * p - 3).Prime) (hp3 : (8 * p - 7).Prime)
    (hp4 : (16 * p - 15).Prime) (he : 13 * m = 32 * p - 31) (hm1 : (2 * m - 1).Prime)
    (hW : ((4 * m - 3) / 5).Prime) (hOdd : p % 2 = 1) (h3 : p % 3 = 1) :
    let s := (2 * ((4 * m - 3) / 5) - 1) / 3
    s.Prime → (2 * s - 1).Prime → (4 * s - 3).Prime → (8 * s - 7).Prime →
    (16 * s - 15) % 11 = 0 := by
  intro s hS h1 h2 h3p
  let w := (4 * m - 3) / 5
  have hp : p = 390 * (p / 390) + 211 := by omega
  have hm : m = 960 * (p / 390) + 517 := by omega
  have hw : w = 768 * (p / 390) + 413 := by dsimp [w]; omega
  have hs : s = 512 * (p / 390) + 275 := by dsimp [s]; omega
  have h11 : Nat.Prime 11 := by decide
  have b0 := no_mod hP h11 (by omega)
  have b1 := no_mod hp1 h11 (by omega)
  have b2 := no_mod hp2 h11 (by omega)
  have b3 := no_mod hp3 h11 (by omega)
  have b4 := no_mod hp4 h11 (by omega)
  have bm1 := no_mod hm1 h11 (by omega)
  have bw := no_mod hW h11 (by change 11 < w; omega)
  have bs := no_mod hS h11 (by omega)
  have c1 := no_mod h1 h11 (by omega)
  have c2 := no_mod h2 h11 (by omega)
  have c3 := no_mod h3p h11 (by omega)
  change s % 11 ≠ 0 at bs
  change w % 11 ≠ 0 at bw
  change (2 * s - 1) % 11 ≠ 0 at c1
  change (4 * s - 3) % 11 ≠ 0 at c2
  change (8 * s - 7) % 11 ≠ 0 at c3
  change (16 * s - 15) % 11 = 0
  let t := p / 390
  change p = 390 * t + 211 at hp
  change m = 960 * t + 517 at hm
  change w = 768 * t + 413 at hw
  change s = 512 * t + 275 at hs
  have ht : t % 11 < 11 := Nat.mod_lt _ (by decide)
  interval_cases hr : t % 11 <;> omega


private theorem gate_arithmetic {p m : ℕ} (hp : 19 < p) (hOdd : p % 2 = 1)
    (hThree : p % 3 = 1) (hFive : p % 5 = 1) (he : 13 * m = 32 * p - 31) :
    let w := (4 * m - 3) / 5
    let s := (2 * w - 1) / 3
    (4 ≤ m ∧ m % 2 = 1 ∧ m % 3 = 1 ∧ m % 5 = 2) ∧
    (5 * w = 4 * m - 3) ∧ (4 ≤ w ∧ w % 2 = 1 ∧ w % 3 = 2) ∧ (3 * s = 2 * w - 1) ∧
    (20 < s ∧ s % 2 = 1 ∧ 2 * s < 3 * p ∧ 8 * s - 7 < 11 * p ∧ 16 * s - 15 < 22 * p) := by
  intro w s
  have hm : 4 ≤ m ∧ m % 2 = 1 ∧ m % 3 = 1 ∧ m % 5 = 2 := by omega
  have hw : 5 * w = 4 * m - 3 := by dsimp [w]; omega
  have hwBounds : 4 ≤ w ∧ w % 2 = 1 ∧ w % 3 = 2 := by omega
  have hs : 3 * s = 2 * w - 1 := by dsimp [s]; omega
  exact ⟨hm, hw, hwBounds, hs, by omega⟩

private theorem eleven_return_descends {p s v : ℕ} (hs0 : 20 < s)
    (hb : 16 * s - 15 < 22 * p) (h3s : s % 3 = 1) (h5s : s % 5 = 1)
    (hvEq : 11 * v = 16 * s - 15) (hz : ((2 * v - 1) / 3).Prime) :
    ∃ j : ℕ, step^[j] ((2 * v - 1) / 3) < p := by
  have hMod : v % 3 = 2 ∧ v % 5 = 1 := by omega
  let z := (2 * v - 1) / 3
  have hzEq : 3 * z = 2 * v - 1 := by dsimp [z]; omega
  exact residue_two_descent hz (by omega : 11 < z) (by omega) (by omega)

/-- The third successor divides by five and the two following quotients are prime. -/
def H1 : Prop :=
  ∀ p m : ℕ, 19 < p → p.Prime → p % 5 = 1 → (2 * p - 1).Prime →
    (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime →
    13 * m = 32 * p - 31 → m.Prime → (2 * m - 1).Prime →
    let w := (4 * m - 3) / 5
    let s := (2 * w - 1) / 3
    w.Prime → s.Prime → (2 * s - 1).Prime → (4 * s - 3).Prime →
    (8 * s - 7) % 5 = 0 →
    let v := (8 * s - 7) / 5
    let z := (2 * v - 1) / 3
    v.Prime → z.Prime → (2 * z - 1).Prime → (4 * z - 3).Prime →
    ∃ j : ℕ, step^[j] z < p

/-- The fourth successor divides by eleven after three successive prime values. -/
def H2 : Prop :=
  ∀ p m : ℕ, 19 < p → p.Prime → p % 5 = 1 → (2 * p - 1).Prime →
    (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime →
    13 * m = 32 * p - 31 → m.Prime → (2 * m - 1).Prime →
    let w := (4 * m - 3) / 5
    let s := (2 * w - 1) / 3
    w.Prime → s.Prime → (2 * s - 1).Prime → (4 * s - 3).Prime →
    (8 * s - 7).Prime →
    let v := (16 * s - 15) / 11
    v.Prime → ((2 * v - 1) / 3).Prime →
    ∃ j : ℕ, step^[j] ((2 * v - 1) / 3) < p

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a087717_R8_H2_R1.H2 := by
  intro lowerReturn upperReturn p hp0 hp hp5 hp1 hp2 hp3 hp4 hd
  let m := (32 * p - 31) / 13
  let w := (4 * m - 3) / 5
  let s := (2 * w - 1) / 3
  change m.Prime → (2 * m - 1).Prime → w.Prime → s.Prime → _
  intro hm hm1 hw hs
  have hdiv : 13 ∣ 32 * p - 31 := hd ▸ Nat.minFac_dvd _
  have he : 13 * m = 32 * p - 31 := Nat.mul_div_cancel' hdiv
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpThree := mod_three p hp hp1 hp2 hpOdd
  obtain ⟨hmBounds, hwEq, hwBounds, hsEq, hsBounds⟩ :=
    gate_arithmetic hp0 hpOdd hpThree hp5 he
  have hm3 : step^[3] m = w := by
    change step (step (step m)) = w
    rw [step_prime _ hm, step_prime _ hm1,
      show 2 * (2 * m - 1) - 1 = 4 * m - 3 by omega,
      forced_step (by omega) Nat.prime_five (by omega) (min_five (by omega) (by omega) (by omega))]
  have hw2 : step^[2] w = s := by
    change step (step w) = s
    rw [step_prime _ hw, forced_step (by omega) Nat.prime_three (by omega)
      (min_three (by omega) (by omega))]
  have hm5 : step^[5] m = s := by
    change step^[2 + 3] m = s
    rw [Function.iterate_add_apply, hm3, hw2]
  apply precompose hm5
  rcases prime_pair_or_descent (p := p) hs (by omega) (by omega) with hdrop | ⟨hs1, hs2⟩
  · exact hdrop
  have h3s : s % 3 = 1 := by
    have a := no_mod hs Nat.prime_three (by omega)
    have b := no_mod hs1 Nat.prime_three (by omega)
    omega
  have ht2 : step^[2] s = 4 * s - 3 := by
    change step (step s) = _
    rw [step_prime _ hs, step_prime _ hs1]
    omega
  have ht3 : step^[3] s = 8 * s - 7 := by
    rw [Function.iterate_succ_apply' step 2 s, ht2, step_prime _ hs2]
    omega
  have h7s : (8 * s - 7) % 7 ≠ 0 := by
    have h := no_mod hs (by decide : Nat.Prime 7) (by omega)
    omega
  by_cases hs3 : (8 * s - 7).Prime
  swap
  · by_cases hfive : (8 * s - 7) % 5 = 0
    · let v := (8 * s - 7) / 5
      have hvEq : 5 * v = 8 * s - 7 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hfive)
      have hx : step (8 * s - 7) = v :=
        forced_step (by omega) Nat.prime_five hfive (min_five (by omega) (by omega) (by omega))
      have ht4 : step^[4] s = v := by rw [Function.iterate_succ_apply' step 3 s, ht3, hx]
      apply precompose ht4
      apply drop_or_thirds (by omega) (by omega) (by omega) (by omega)
      intro hv hz
      let z := (2 * v - 1) / 3
      change z.Prime at hz
      have hb : 11 < z ∧ 2 * z < 3 * p := by dsimp [z]; omega
      rcases prime_pair_or_descent (p := p) hz hb.1 hb.2 with hdrop | ⟨hz1, hz2⟩
      · exact hdrop
      · exact lowerReturn p m hp0 hp hp5 hp1 hp2 hp3 hp4 he hm hm1 hw hs hs1 hs2 hfive hv hz hz1 hz2
    · apply precompose ht3
      exact ⟨1, composite_descent (by omega) hs3
        (min_eleven (by omega) (by omega) (by omega) hfive h7s) (by omega)⟩
  have h5s := chain_mod_five (by omega : 11 < s) hs hs1 hs2 hs3
  have h7t : (16 * s - 15) % 7 ≠ 0 := by
    have h := no_mod hs1 (by decide : Nat.Prime 7) (by omega)
    omega
  let v := (16 * s - 15) / 11
  have h11 := force_eleven hp0 hp hp5 hp1 hp2 hp3 hp4 he hm1 hw hpOdd hpThree hs hs1 hs2 hs3
  change (16 * s - 15) % 11 = 0 at h11
  have hvEq : 11 * v = 16 * s - 15 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h11)
  have ht4 : step^[4] s = 16 * s - 15 := by
    rw [Function.iterate_succ_apply' step 3 s, ht3, step_prime _ hs3]
    omega
  have hx : step (16 * s - 15) = v :=
    forced_step (by omega) (by decide : Nat.Prime 11) h11
      (min_eleven (by omega) (by omega) (by omega) (by omega) h7t)
  have ht5 : step^[5] s = v := by rw [Function.iterate_succ_apply' step 4 s, ht4, hx]
  apply precompose ht5
  apply drop_or_thirds (by omega) (by omega) (by omega) (by omega)
  exact upperReturn p m hp0 hp hp5 hp1 hp2 hp3 hp4 he hm hm1 hw hs hs1 hs2 hs3

set_option maxHeartbeats 1900000 in
/-- The factor-eleven branch always returns below the original seed. -/
theorem upper_return : H2 := by
  intro p m hp0 hp hp5 hp1 hp2 hp3 hp4 he _ hm1 w s hw hs hs1 hs2 hs3 v _ hz
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpThree := mod_three p hp hp1 hp2 hpOdd
  obtain ⟨_, _, _, _, hsBounds⟩ := gate_arithmetic hp0 hpOdd hpThree hp5 he
  change 20 < s ∧ s % 2 = 1 ∧ 2 * s < 3 * p ∧ 8 * s - 7 < 11 * p ∧
    16 * s - 15 < 22 * p at hsBounds
  have h5s := chain_mod_five (by omega : 11 < s) hs hs1 hs2 hs3
  have h11 := force_eleven hp0 hp hp5 hp1 hp2 hp3 hp4 he hm1 hw hpOdd hpThree hs hs1 hs2 hs3
  change (16 * s - 15) % 11 = 0 at h11
  have hvEq : 11 * v = 16 * s - 15 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h11)
  have h3s : s % 3 = 1 := by
    have a := no_mod hs Nat.prime_three (by omega)
    have b := no_mod hs1 Nat.prime_three (by omega)
    omega
  exact eleven_return_descends hsBounds.1 hsBounds.2.2.2.2 h3s h5s hvEq hz

end OMA.R_oeis_a087717_R8_H2_R1_H2_R1
