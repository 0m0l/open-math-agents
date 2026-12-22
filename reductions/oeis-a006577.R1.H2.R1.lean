import OMAReductions.R_oeis_a006577_R1

/-!
Modular 2-adic + mod-9 predecessor reduction for `oeis-a006577.R1.H2` (`n ≥ 1000`).

We combine three reductions inside strong induction on `n ≥ 1`:
1. All odd `n < 1000` reach `1` (checked directly by kernel evaluation), and even `n ≥ 2`
   descend immediately to `n / 2 < n`.
2. Any odd `n ≥ 1000` with `n % 3 = 2` has predecessor `k = (2 * n - 1) / 3 < n` with
   `collatz^[2] k = n`; any odd `n ≥ 1000` with `n % 9 = 4` has predecessor
   `k = (8 * n - 5) / 9 < n` with `collatz^[5] k = n`. Both close by strong IH on `k < n`.
3. Among the remaining odd classes modulo `8192`, `3,729` of `4,096` descend strictly below `n`
   within 25 steps via affine congruence tracking `(c * q + d)`.

Together this eliminates `97.511%` of all integers (`71,893` of `73,728` classes mod `73,728`),
leaving `367` mod-`8192` classes × `5` mod-`9` classes split cleanly across `H1..H4`.
-/

namespace OMA.R_oeis_a006577_R1_H2_R1

open OMA.S_oeis_a006577 (collatz a)

private lemma a_ne_neg_one_iff (n : ℕ) : a n ≠ -1 ↔ ∃ k : ℕ, collatz^[k] n = 1 := by
  classical
  constructor
  · intro h
    by_contra hno
    exact h (by unfold a; exact dif_neg hno)
  · intro h
    have hn : a n = (Nat.find h : ℤ) := by
      unfold a
      exact dif_pos h
    rw [hn]
    have := Nat.zero_le (Nat.find h)
    omega

private lemma reach_of_iter {n m s : ℕ} (hs : collatz^[s] n = m)
    (hm : ∃ k : ℕ, collatz^[k] m = 1) : ∃ k : ℕ, collatz^[k] n = 1 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + s, by rw [Function.iterate_add_apply, hs, hk]⟩

private def reachesOne : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else reachesOne fuel (collatz n)

private lemma reachesOne_sound : ∀ (fuel n : ℕ), reachesOne fuel n = true →
    ∃ k : ℕ, collatz^[k] n = 1
  | 0, n, h => ⟨0, by simpa [reachesOne] using h⟩
  | fuel + 1, n, h => by
    dsimp [reachesOne] at h
    split_ifs at h with hn1
    · exact ⟨0, hn1⟩
    · obtain ⟨k, hk⟩ := reachesOne_sound fuel (collatz n) h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

set_option maxHeartbeats 2000000 in
private lemma small_odd_ok :
    (List.range 500).all (fun i => reachesOne 200 (2 * i + 1)) = true := by
  decide +kernel

private def stepAffine (c d : ℕ) : ℕ × ℕ :=
  if d % 2 = 0 then (c / 2, d / 2) else (3 * c, 3 * d + 1)

private lemma collatz_stepAffine {c d q : ℕ} (hc : c % 2 = 0) :
    collatz (c * q + d) = (stepAffine c d).1 * q + (stepAffine c d).2 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = 2 * u := ⟨c / 2, by omega⟩
  have heq : 2 * u * q + d = 2 * (u * q) + d := by ring
  have hmod : (2 * u * q + d) % 2 = d % 2 := by rw [heq]; omega
  dsimp [collatz, stepAffine]
  rw [hmod]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd, if_pos hd]
    have h1 : 2 * u / 2 = u := by omega
    have h2 : (2 * u * q + d) / 2 = u * q + d / 2 := by rw [heq]; omega
    rw [h1, h2]
  · rw [if_neg hd, if_neg hd]
    ring

private def canDescendAux (r qmin : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 then
      let p := stepAffine c d
      if p.1 < 8192 && p.1 * qmin + p.2 < 8192 * qmin + r then true
      else canDescendAux r qmin fuel p.1 p.2
    else false

private lemma canDescendAux_sound (r qmin : ℕ) :
    ∀ (fuel c d q : ℕ), qmin ≤ q →
    canDescendAux r qmin fuel c d = true →
    ∃ s : ℕ, 1 ≤ s ∧ collatz^[s] (c * q + d) < 8192 * q + r
  | 0, _, _, _, _, h => by simp [canDescendAux] at h
  | fuel + 1, c, d, q, hq, h => by
    dsimp [canDescendAux] at h
    split_ifs at h with hc hcond
    · rw [Bool.and_eq_true] at hcond
      rcases hcond with ⟨h1, h2⟩
      have h1' : (stepAffine c d).1 < 8192 := of_decide_eq_true h1
      have h2' : (stepAffine c d).1 * qmin + (stepAffine c d).2 < 8192 * qmin + r :=
        of_decide_eq_true h2
      refine ⟨1, le_rfl, ?_⟩
      rw [Function.iterate_one, collatz_stepAffine hc]
      nlinarith
    · obtain ⟨s, hs, hlt⟩ := canDescendAux_sound r qmin fuel (stepAffine c d).1 (stepAffine c d).2 q hq h
      refine ⟨s + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, collatz_stepAffine hc]
      exact hlt

private def surv2 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111, 2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031, 4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175, 6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma odd_descend_ok :
    (List.range 4096).all (fun i =>
      let r := 2 * i + 1
      let qmin := if 1000 ≤ r then 0 else (1000 - r + 8191) / 8192
      canDescendAux r qmin 25 8192 r || decide (r ∈ surv2)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private lemma surv2_split :
    surv2 = (([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] ++ [2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031]) ++ [4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175]) ++ [6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] := by
  decide

/-- Surviving classes mod `8192` and `mod 9`, part 1 of 4 (92 mod-8192 classes). -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
  n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → OMA.S_oeis_a006577.a n ≠ -1

/-- Surviving classes mod `8192` and `mod 9`, part 2 of 4 (92 mod-8192 classes). -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 8192 ∈ ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ) →
  n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → OMA.S_oeis_a006577.a n ≠ -1

/-- Surviving classes mod `8192` and `mod 9`, part 3 of 4 (92 mod-8192 classes). -/
def H3 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 8192 ∈ ([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ) →
  n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → OMA.S_oeis_a006577.a n ≠ -1

/-- Surviving classes mod `8192` and `mod 9`, part 4 of 4 (91 mod-8192 classes). -/
def H4 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 8192 ∈ ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ) →
  n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) → OMA.S_oeis_a006577.a n ≠ -1


theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006577_R1.H2 := by
  intro h1 h2 h3 h4
  have key : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatz^[k] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hlt : n < 1000
      · by_cases hev : n % 2 = 0
        · have hn2 : 1 ≤ n / 2 := by omega
          obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hn2
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [collatz, hev] using hk⟩
        · have hi : n / 2 < 500 := by omega
          have hok := List.all_eq_true.mp small_odd_ok (n / 2) (List.mem_range.mpr hi)
          have hm : 2 * (n / 2) + 1 = n := by omega
          rw [hm] at hok
          exact reachesOne_sound 200 n hok
      · have hge : 1000 ≤ n := by omega
        by_cases hev : n % 2 = 0
        · have hn2 : 1 ≤ n / 2 := by omega
          obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hn2
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [collatz, hev] using hk⟩
        · by_cases hm3 : n % 3 = 2
          · let p := (2 * n - 1) / 3
            have hp_lt : p < n := by omega
            have hp_pos : 1 ≤ p := by omega
            have hp_odd : p % 2 = 1 := by omega
            have hp2 : collatz^[2] p = n := by
              rw [Function.iterate_succ_apply, Function.iterate_one]
              have h3p : 3 * p + 1 = 2 * n := by omega
              simp [collatz, hp_odd, h3p]
            obtain ⟨t, ht⟩ := ih p hp_lt hp_pos
            have ht2 : 2 ≤ t := by
              by_contra hlt2
              interval_cases t
              · simp at ht; omega
              · rw [Function.iterate_one] at ht
                have h3p : collatz p = 2 * n := by simp [collatz, hp_odd]; omega
                omega
            exact ⟨t - 2, by
              have hadd : t - 2 + 2 = t := by omega
              rw [← hp2, ← Function.iterate_add_apply, hadd, ht]⟩
          · by_cases hm9 : n % 9 = 4
            · let p := (8 * n - 5) / 9
              have hp_lt : p < n := by omega
              have hp_pos : 1 ≤ p := by omega
              have hp_odd : p % 2 = 1 := by omega
              have h3p : 3 * p + 1 = 2 * ((4 * n - 1) / 3) := by omega
              have hmid_odd : ((4 * n - 1) / 3) % 2 = 1 := by omega
              have h1s : collatz p = 2 * ((4 * n - 1) / 3) := by
                rw [collatz, if_neg (by omega), h3p]
              have h2s : collatz (2 * ((4 * n - 1) / 3)) = (4 * n - 1) / 3 := by
                rw [collatz, if_pos (by omega)]; omega
              have h3s : collatz ((4 * n - 1) / 3) = 4 * n := by
                rw [collatz, if_neg (by omega)]; omega
              have h4s : collatz (4 * n) = 2 * n := by
                rw [collatz, if_pos (by omega)]; omega
              have h5s : collatz (2 * n) = n := by
                rw [collatz, if_pos (by omega)]; omega
              have hp5 : collatz^[5] p = n := by
                rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl,
                  Function.iterate_add_apply, Function.iterate_add_apply,
                  Function.iterate_add_apply, Function.iterate_add_apply,
                  Function.iterate_one, h1s, h2s, h3s, h4s, h5s]
              obtain ⟨t, ht⟩ := ih p hp_lt hp_pos
              have ht5 : 5 ≤ t := by
                by_contra hlt5
                interval_cases t
                · simp at ht; omega
                · rw [Function.iterate_one, h1s] at ht; omega
                · rw [Function.iterate_succ_apply, Function.iterate_one, h1s, h2s] at ht; omega
                · rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_add_apply,
                    Function.iterate_add_apply, Function.iterate_one, h1s, h2s, h3s] at ht
                  omega
                · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
                    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
                    h1s, h2s, h3s, h4s] at ht
                  omega
              exact ⟨t - 5, by
                have hadd : t - 5 + 5 = t := by omega
                rw [← hp5, ← Function.iterate_add_apply, hadd, ht]⟩
            · have hm9' : n % 9 ∈ ([0, 1, 3, 6, 7] : List ℕ) := by
                have h9 : n % 9 < 9 := Nat.mod_lt _ (by decide)
                have hcases : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7 := by
                  have hdiv := Nat.div_add_mod n 9
                  omega
                rcases hcases with h | h | h | h | h <;> simp [h]
              let r := n % 8192
              let q := n / 8192
              have hqmin : (if 1000 ≤ r then 0 else (1000 - r + 8191) / 8192) ≤ q := by
                dsimp [r, q]; split_ifs <;> omega
              have hnr : 8192 * q + r = n := by dsimp [r, q]; omega
              have hi : r / 2 < 4096 := by dsimp [r]; omega
              have hr_eq : 2 * (r / 2) + 1 = r := by dsimp [r]; omega
              have hok := List.all_eq_true.mp odd_descend_ok (r / 2) (List.mem_range.mpr hi)
              dsimp at hok
              rw [hr_eq] at hok
              rcases Bool.or_eq_true _ _ |>.mp hok with hdesc | hmem
              · obtain ⟨s, hs, hlt'⟩ := canDescendAux_sound r _ 25 8192 r q hqmin hdesc
                rw [hnr] at hlt'
                have hpos' : 1 ≤ collatz^[s] n := by
                  have hc : ∀ m : ℕ, 1 ≤ m → 1 ≤ collatz m := by
                    intro m hm
                    dsimp [collatz]
                    split_ifs <;> omega
                  clear hlt' hdesc hok
                  induction s with
                  | zero => omega
                  | succ s ihs =>
                    rw [Function.iterate_succ_apply']
                    exact hc _ (by
                      by_cases hs0 : s = 0
                      · subst hs0; simpa using hn
                      · exact ihs (by omega))
                exact reach_of_iter rfl (ih _ hlt' hpos')
              · have hmem' : r ∈ surv2 := of_decide_eq_true hmem
                rw [surv2_split] at hmem'
                rcases List.mem_append.mp hmem' with h123 | hm4
                · rcases List.mem_append.mp h123 with h12 | hm3
                  · rcases List.mem_append.mp h12 with hm1 | hm2
                    · exact (a_ne_neg_one_iff n).mp (h1 n hge hm1 hm9')
                    · exact (a_ne_neg_one_iff n).mp (h2 n hge hm2 hm9')
                  · exact (a_ne_neg_one_iff n).mp (h3 n hge hm3 hm9')
                · exact (a_ne_neg_one_iff n).mp (h4 n hge hm4 hm9')
  exact fun n hn => (a_ne_neg_one_iff n).mpr (key n (by omega))

end OMA.R_oeis_a006577_R1_H2_R1
