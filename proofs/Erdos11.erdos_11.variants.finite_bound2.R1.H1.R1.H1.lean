import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1
-- Credit: @AssamTx
-- Wheel-30 segmented doubling-mask bitset sieve over odd integers in (2^13, 2^30],
-- verifying that no odd integer in this range has all seven shifts n - 2^(i+1) (0 <= i < 7)
-- divisible by squares of primes p >= 5.
-- All 256 kernel checks are sequentially chained via subtype indices to bound peak memory.

namespace OMA.Erdos11H1

private def first (base d : Nat) : Nat :=
  (d / 2 + d - base % d) % d

private def doubleMask (step segW : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m =>
    if segW ≤ step then m
    else doubleMask (2 * step) segW fuel (m ||| (m <<< step))

private def markStep (segStart segW segMask d mask : Nat) : Nat :=
  let r := first segStart d
  if r < segW then
    if segW ≤ r + d then mask ||| (1 <<< r)
    else mask ||| (doubleMask d segW 22 (1 <<< r) &&& segMask)
  else mask

private def sieve30Loop (segStart segW segMask : Nat) : Nat → Nat → Nat
  | 0, mask => markStep segStart segW segMask 25 mask
  | k + 1, mask =>
    let b := 30 * k
    let m := markStep segStart segW segMask ((b + 7) * (b + 7)) mask
    let m := markStep segStart segW segMask ((b + 11) * (b + 11)) m
    let m := markStep segStart segW segMask ((b + 13) * (b + 13)) m
    let m := markStep segStart segW segMask ((b + 17) * (b + 17)) m
    let m := markStep segStart segW segMask ((b + 19) * (b + 19)) m
    let m := markStep segStart segW segMask ((b + 23) * (b + 23)) m
    let m := markStep segStart segW segMask ((b + 29) * (b + 29)) m
    let m := markStep segStart segW segMask ((b + 31) * (b + 31)) m
    sieve30Loop segStart segW segMask k m

private def intersect7 (width mask : Nat) : Nat :=
  let acc := (1 <<< width) - 1
  let acc := acc &&& (mask >>> 63)
  let acc := acc &&& (mask >>> 62)
  let acc := acc &&& (mask >>> 60)
  let acc := acc &&& (mask >>> 56)
  let acc := acc &&& (mask >>> 48)
  let acc := acc &&& (mask >>> 32)
  acc &&& mask

private def segWConst : Nat := 2097216
private def widthConst : Nat := 2097152

private def checkSeg (b : Nat) : Bool :=
  let base := 4096 + b * widthConst
  let segStart := base - 64
  let segMask := (1 <<< segWConst) - 1
  let maxN := 2 * (base + widthConst) + 1
  let maxP := Nat.sqrt maxN
  let lim := maxP / 30 + 1
  intersect7 widthConst (sieve30Loop segStart segWConst segMask lim 0) == 0

private theorem first_spec {base d j : Nat} (hd : 0 < d) (hodd : d % 2 = 1)
    (hdiv : d ∣ 2 * (base + j) + 1) : j % d = first base d := by
  have hrem_div : d ∣ 2 * ((base + j) % d) + 1 := by
    have hmul : d ∣ 2 * (d * ((base + j) / d)) :=
      ⟨2 * ((base + j) / d), Nat.mul_left_comm 2 d _⟩
    have heq : (2 * (base + j) + 1) - 2 * (d * ((base + j) / d)) =
        2 * ((base + j) % d) + 1 := by
      have hdm := Nat.div_add_mod (base + j) d
      omega
    rw [← heq]
    exact Nat.dvd_sub hdiv hmul
  obtain ⟨q, hq⟩ := hrem_div
  have hlt : (base + j) % d < d := Nat.mod_lt _ hd
  have hq1 : q = 1 := by
    have hq0 : q ≠ 0 := by intro h; rw [h] at hq; omega
    have hq2 : q < 2 := by
      match Nat.lt_or_ge q 2 with
      | Or.inl h => exact h
      | Or.inr hle =>
        have hmul : d * 2 ≤ d * q := Nat.mul_le_mul_left d hle
        omega
    omega
  have hbj : (base + j) % d = d / 2 := by
    rw [hq1, Nat.mul_one] at hq
    omega
  have hbf : (base + first base d) % d = d / 2 := by
    unfold first
    have hbase : base % d < d := Nat.mod_lt _ hd
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
    have hsum : base % d + (d / 2 + d - base % d) = d / 2 + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hf_lt : first base d < d := Nat.mod_lt _ hd
  have hj_lt : j % d < d := Nat.mod_lt _ hd
  have hb_lt : base % d < d := Nat.mod_lt _ hd
  have hmod : (base % d + j % d) % d = (base % d + first base d) % d := by
    have h1 : (base + j) % d = (base % d + j % d) % d := Nat.add_mod base j d
    have h2 : (base + first base d) % d = (base % d + first base d % d) % d := Nat.add_mod base _ d
    rw [Nat.mod_eq_of_lt hf_lt] at h2
    rw [← h1, hbj, ← hbf, h2]
  by_cases h1 : base % d + j % d < d <;> by_cases h2 : base % d + first base d < d
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
  · have h2' : (base % d + first base d) % d = base % d + first base d - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, h2'] at hmod; omega
  · have h1' : (base % d + j % d) % d = base % d + j % d - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', Nat.mod_eq_of_lt h2] at hmod; omega
  · have h1' : (base % d + j % d) % d = base % d + j % d - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (base % d + first base d) % d = base % d + first base d - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at hmod; omega

private theorem doubleMask_cover {d segW r j : Nat} :
    ∀ (fuel N m : Nat),
      segW ≤ N * 2 ^ fuel * d →
      (∀ t, t < N → m.testBit (r + t * d) = true) →
      j < segW → j % d = r → r < d →
      (doubleMask (N * d) segW fuel m).testBit j = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro N m hbound hm hj hmod hr
    unfold doubleMask
    have hd : 0 < d := by omega
    have hjd : r + j / d * d = j := by
      have h := Nat.div_add_mod j d
      rw [hmod, Nat.mul_comm] at h
      omega
    have ht : j / d < N := by
      simp only [Nat.pow_zero, Nat.mul_one] at hbound
      have hmul : j / d * d < N * d := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul
    rw [← hjd]
    exact hm (j / d) ht
  | succ fuel ih =>
    intro N m hbound hm hj hmod hr
    unfold doubleMask
    split
    · next hle =>
      have hd : 0 < d := by omega
      have hjd : r + j / d * d = j := by
        have h := Nat.div_add_mod j d
        rw [hmod, Nat.mul_comm] at h
        omega
      have ht : j / d < N := by
        have hmul : j / d * d < N * d := by omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      rw [← hjd]
      exact hm (j / d) ht
    · next hlt =>
      have hstep : 2 * (N * d) = (2 * N) * d := (Nat.mul_assoc 2 N d).symm
      rw [hstep]
      apply ih (2 * N) (m ||| (m <<< (N * d)))
      · have heq : (2 * N) * 2 ^ fuel * d = N * 2 ^ (fuel + 1) * d := by
          rw [Nat.pow_succ]
          have h1 : 2 * N * 2 ^ fuel = N * (2 ^ fuel * 2) := by
            rw [Nat.mul_comm (2 ^ fuel) 2, ← Nat.mul_assoc, Nat.mul_comm N 2]
          rw [h1]
        rw [heq]
        exact hbound
      · intro t ht
        rw [Nat.testBit_or]
        by_cases htN : t < N
        · rw [hm t htN]; rfl
        · have ht' : t - N < N := by omega
          have hge : N * d ≤ r + t * d := by
            have hmul : N * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
            omega
          have hsub : r + t * d - N * d = r + (t - N) * d := by
            have hmul : t * d = (t - N) * d + N * d := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            omega
          rw [Nat.testBit_shiftLeft]
          simp only [decide_eq_true hge, Bool.true_and, hsub, hm (t - N) ht', Bool.or_true]
      · exact hj
      · exact hmod
      · exact hr

private theorem testBit_one_shiftLeft (r j : Nat) :
    (1 <<< r).testBit j = decide (j = r) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : r ≤ j
  · simp only [decide_eq_true h, Bool.true_and]
    by_cases heq : j = r
    · subst heq; simp
    · have h0 : (1 : Nat).testBit (j - r) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ≤ 2 ^ (j - r) := by
          have : 1 ≤ j - r := by omega
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (j - r) := Nat.pow_le_pow_right (by decide) this
        have hdiv : 1 / 2 ^ (j - r) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [h0, heq]
  · have hne : j ≠ r := by omega
    simp [h, hne]

private theorem testBit_two_pow_sub_one (w j : Nat) (hj : j < w) :
    ((1 <<< w) - 1).testBit j = true := by
  have h1 : 1 <<< w = 2 ^ w := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private theorem markStep_mono (segStart segW segMask d mask j : Nat)
    (h : mask.testBit j = true) :
    (markStep segStart segW segMask d mask).testBit j = true := by
  unfold markStep
  dsimp only
  split
  · split
    · rw [Nat.testBit_or, h]; rfl
    · rw [Nat.testBit_or, h]; rfl
  · exact h

private theorem markStep_cover {segStart segW segMask d mask j : Nat}
    (hd : 0 < d) (hodd : d % 2 = 1) (hj : j < segW)
    (hW : segW ≤ 2 ^ 22) (hmask : segMask = (1 <<< segW) - 1)
    (hdiv : d ∣ 2 * (segStart + j) + 1) :
    (markStep segStart segW segMask d mask).testBit j = true := by
  have hmod : j % d = first segStart d := first_spec hd hodd hdiv
  have hr_lt_d : first segStart d < d := Nat.mod_lt _ hd
  have hr_le_j : first segStart d ≤ j := by
    rw [← hmod]
    exact Nat.mod_le j d
  have hr_lt_W : first segStart d < segW := by omega
  unfold markStep
  dsimp only
  rw [if_pos hr_lt_W]
  split
  · next hbig =>
    have hj_eq : j = first segStart d := by
      have hdm := Nat.div_add_mod j d
      rw [hmod] at hdm
      have hq0 : j / d = 0 := by
        match Nat.eq_zero_or_pos (j / d) with
        | Or.inl h => exact h
        | Or.inr hpos =>
          have h2 : d * 1 ≤ d * (j / d) := Nat.mul_le_mul_left d hpos
          omega
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
      exact hdm.symm
    rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true hj_eq, Bool.or_true]
  · rw [Nat.testBit_or, Nat.testBit_and]
    have hcov1 : (doubleMask (1 * d) segW 22 (1 <<< first segStart d)).testBit j = true := by
      refine doubleMask_cover 22 1 (1 <<< first segStart d) ?_ ?_ hj hmod hr_lt_d
      · have hle : 1 * 2 ^ 22 * 1 ≤ 1 * 2 ^ 22 * d := Nat.mul_le_mul_left _ hd
        omega
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [testBit_one_shiftLeft]
        simp
    rw [Nat.one_mul] at hcov1
    rw [hcov1, hmask, testBit_two_pow_sub_one segW j hj]
    simp

private theorem sieve30Loop_mono (segStart segW segMask lim mask j : Nat)
    (h : mask.testBit j = true) :
    (sieve30Loop segStart segW segMask lim mask).testBit j = true := by
  induction lim generalizing mask with
  | zero => exact markStep_mono _ _ _ _ _ _ h
  | succ k ih =>
    unfold sieve30Loop
    apply ih
    exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
      (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
        (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ h)))))))

private theorem sieve30Loop_cover {segStart segW segMask j q : Nat}
    (hq5 : 5 ≤ q) (hq_cop : q = 5 ∨ (q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0))
    (hj : j < segW) (hW : segW ≤ 2 ^ 22) (hmask : segMask = (1 <<< segW) - 1)
    (hdiv : q * q ∣ 2 * (segStart + j) + 1) :
    ∀ lim mask, (q = 5 ∨ q ≤ 30 * lim + 1) →
      (sieve30Loop segStart segW segMask lim mask).testBit j = true := by
  have hd_pos : 0 < q * q := Nat.mul_pos (by omega) (by omega)
  have hq_odd : q % 2 = 1 := by
    rcases hq_cop with rfl | h
    · decide
    · exact h.1
  have hd_odd : (q * q) % 2 = 1 := by
    rw [Nat.mul_mod, hq_odd]
  intro lim
  induction lim with
  | zero =>
    intro mask hlim
    have hq_eq : q = 5 := by omega
    subst hq_eq
    unfold sieve30Loop
    exact markStep_cover hd_pos hd_odd hj hW hmask hdiv
  | succ k ih =>
    intro mask hlim
    unfold sieve30Loop
    by_cases hle : q = 5 ∨ q ≤ 30 * k + 1
    · exact ih _ hle
    · have hq_not5 : q ≠ 5 := fun h => hle (Or.inl h)
      have hq_gt : 30 * k + 1 < q := by omega
      have hq_le : q ≤ 30 * (k + 1) + 1 := by
        rcases hlim with h | h
        · exact absurd h hq_not5
        · exact h
      obtain ⟨h2, h3, h5⟩ : q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 := by
        rcases hq_cop with h | h
        · exact absurd h hq_not5
        · exact h
      have hwheel : ∀ r : Fin 32, 2 ≤ r.val → r.val % 2 = 1 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
          r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 ∨ r.val = 31 := by
        decide
      have hr_cases : q - 30 * k = 7 ∨ q - 30 * k = 11 ∨ q - 30 * k = 13 ∨ q - 30 * k = 17 ∨
          q - 30 * k = 19 ∨ q - 30 * k = 23 ∨ q - 30 * k = 29 ∨ q - 30 * k = 31 :=
        hwheel ⟨q - 30 * k, by omega⟩ (by show 2 ≤ q - 30 * k; omega)
          (by show (q - 30 * k) % 2 = 1; omega)
          (by show (q - 30 * k) % 3 ≠ 0; omega)
          (by show (q - 30 * k) % 5 ≠ 0; omega)
      have hq_cases : q = 30 * k + 7 ∨ q = 30 * k + 11 ∨ q = 30 * k + 13 ∨
          q = 30 * k + 17 ∨ q = 30 * k + 19 ∨ q = 30 * k + 23 ∨
          q = 30 * k + 29 ∨ q = 30 * k + 31 := by
        rcases hr_cases with h | h | h | h | h | h | h | h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; left; omega
        · right; right; right; right; left; omega
        · right; right; right; right; right; left; omega
        · right; right; right; right; right; right; left; omega
        · right; right; right; right; right; right; right; omega
      apply sieve30Loop_mono
      rcases hq_cases with h | h | h | h | h | h | h | h
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
            (markStep_mono _ _ _ _ _ _ (markStep_cover hd_pos hd_odd hj hW hmask hdiv)))))))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
            (markStep_cover hd_pos hd_odd hj hW hmask hdiv))))))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
            (markStep_cover hd_pos hd_odd hj hW hmask hdiv)))))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_mono _ _ _ _ _ _ (markStep_cover hd_pos hd_odd hj hW hmask hdiv))))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_cover hd_pos hd_odd hj hW hmask hdiv)))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_mono _ _ _ _ _ _
          (markStep_cover hd_pos hd_odd hj hW hmask hdiv))
      · rw [← h] at *
        exact markStep_mono _ _ _ _ _ _ (markStep_cover hd_pos hd_odd hj hW hmask hdiv)
      · rw [← h] at *
        exact markStep_cover hd_pos hd_odd hj hW hmask hdiv

private theorem intersect7_cover {width mask j : Nat} (hj : j < width)
    (h0 : mask.testBit (j + 63) = true)
    (h1 : mask.testBit (j + 62) = true)
    (h2 : mask.testBit (j + 60) = true)
    (h3 : mask.testBit (j + 56) = true)
    (h4 : mask.testBit (j + 48) = true)
    (h5 : mask.testBit (j + 32) = true)
    (h6 : mask.testBit j = true) :
    (intersect7 width mask).testBit j = true := by
  unfold intersect7
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_two_pow_sub_one width j hj]
  rw [Nat.add_comm 63 j, h0, Nat.add_comm 62 j, h1, Nat.add_comm 60 j, h2,
      Nat.add_comm 56 j, h3, Nat.add_comm 48 j, h4, Nat.add_comm 32 j, h5, h6]
  rfl

theorem noWitnessCore {n : Nat} (hn_odd : n % 2 = 1) (hn_lo : 2 ^ 13 < n) (hn_hi : n ≤ 2 ^ 30)
    (p : Fin 7 → Nat)
    (hp : ∀ i : Fin 7, 5 ≤ p i ∧ (p i = 5 ∨ (p i % 2 = 1 ∧ p i % 3 ≠ 0 ∧ p i % 5 ≠ 0)) ∧
      p i * p i ∣ n - 2 ^ (i.val + 1))
    (hall : ∀ b : Nat, b < 256 → checkSeg b = true) : False := by
  have hm_lo : 4096 ≤ n / 2 := by omega
  have hm_hi : n / 2 < 2 ^ 29 := by omega
  let m := n / 2
  have hn_eq : n = 2 * m + 1 := by dsimp [m]; omega
  let b := (m - 4096) / widthConst
  let j := (m - 4096) % widthConst
  have hW_val : widthConst = 2097152 := rfl
  have hsegW_val : segWConst = 2097216 := rfl
  have hb_lt : b < 256 := by
    dsimp [b]
    rw [hW_val]
    omega
  have hj_lt : j < widthConst := Nat.mod_lt _ (by rw [hW_val]; decide)
  have hbase_j : 4096 + b * widthConst + j = m := by
    have hdm := Nat.div_add_mod (m - 4096) widthConst
    dsimp [b, j]
    rw [Nat.mul_comm] at hdm
    omega
  let base := 4096 + b * widthConst
  let segStart := base - 64
  let segMask := (1 <<< segWConst) - 1
  let maxN := 2 * (base + widthConst) + 1
  let maxP := Nat.sqrt maxN
  let lim := maxP / 30 + 1
  let mask := sieve30Loop segStart segWConst segMask lim 0
  have hsegW_le : segWConst ≤ 2 ^ 22 := by rw [hsegW_val]; decide
  have hhit : ∀ i : Fin 7, mask.testBit (j + (64 - 2 ^ i.val)) = true := by
    intro i
    obtain ⟨hp5, hpcop, hpdiv⟩ := hp i
    have hpow_le : 2 ^ i.val ≤ 64 := by
      have hi : i.val ≤ 6 := by omega
      calc 2 ^ i.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hi
        _ = 64 := by decide
    have hpow_succ : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < n - 2 ^ (i.val + 1) := by omega
    have hp_sq_le : p i * p i ≤ maxN := by
      have h1 : p i * p i ≤ n - 2 ^ (i.val + 1) := Nat.le_of_dvd hpos hpdiv
      have h2 : n ≤ maxN := by
        dsimp [maxN, base]
        omega
      omega
    have hp_le_maxP : p i ≤ maxP := by
      by_cases h : p i ≤ maxP
      · exact h
      · have hgt : maxP + 1 ≤ p i := by omega
        have h2 : (maxP + 1) * (maxP + 1) ≤ p i * p i := Nat.mul_le_mul hgt hgt
        have h3 : maxN < (maxP + 1) * (maxP + 1) := Nat.lt_succ_sqrt maxN
        omega
    have hp_le_lim : p i = 5 ∨ p i ≤ 30 * lim + 1 := Or.inr (by dsimp [lim]; omega)
    have hidx_eq : 2 * (segStart + (j + (64 - 2 ^ i.val))) + 1 = n - 2 ^ (i.val + 1) := by
      dsimp [segStart, base]
      omega
    have hj_off_lt : j + (64 - 2 ^ i.val) < segWConst := by
      rw [hsegW_val]
      rw [hW_val] at hj_lt
      omega
    exact sieve30Loop_cover hp5 hpcop hj_off_lt hsegW_le rfl (hidx_eq.symm ▸ hpdiv) lim 0 hp_le_lim
  have h0 : mask.testBit (j + 63) = true := hhit ⟨0, by decide⟩
  have h1 : mask.testBit (j + 62) = true := hhit ⟨1, by decide⟩
  have h2 : mask.testBit (j + 60) = true := hhit ⟨2, by decide⟩
  have h3 : mask.testBit (j + 56) = true := hhit ⟨3, by decide⟩
  have h4 : mask.testBit (j + 48) = true := hhit ⟨4, by decide⟩
  have h5 : mask.testBit (j + 32) = true := hhit ⟨5, by decide⟩
  have h6 : mask.testBit j = true := by
    have h6' := hhit ⟨6, by decide⟩
    have h6eq : j + (64 - 2 ^ (⟨6, by decide⟩ : Fin 7).val) = j := by
      have h0 : 64 - 2 ^ 6 = 0 := by decide
      change j + (64 - 2 ^ 6) = j
      rw [h0, Nat.add_zero]
    rw [h6eq] at h6'
    exact h6'
  have hinter : (intersect7 widthConst mask).testBit j = true :=
    intersect7_cover hj_lt h0 h1 h2 h3 h4 h5 h6
  have hzero : intersect7 widthConst mask = 0 := by
    have hchk := hall b hb_lt
    unfold checkSeg at hchk
    exact beq_iff_eq.mp hchk
  rw [hzero, Nat.zero_testBit] at hinter
  exact Bool.noConfusion hinter

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d0 : { k : Nat // k = 0 ∧ checkSeg k = true } :=
  ⟨0, rfl, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d1 : { k : Nat // k = 1 ∧ checkSeg k = true } :=
  ⟨d0.1 + 1, by rw [d0.2.1], by rw [d0.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d2 : { k : Nat // k = 2 ∧ checkSeg k = true } :=
  ⟨d1.1 + 1, by rw [d1.2.1], by rw [d1.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d3 : { k : Nat // k = 3 ∧ checkSeg k = true } :=
  ⟨d2.1 + 1, by rw [d2.2.1], by rw [d2.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d4 : { k : Nat // k = 4 ∧ checkSeg k = true } :=
  ⟨d3.1 + 1, by rw [d3.2.1], by rw [d3.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d5 : { k : Nat // k = 5 ∧ checkSeg k = true } :=
  ⟨d4.1 + 1, by rw [d4.2.1], by rw [d4.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d6 : { k : Nat // k = 6 ∧ checkSeg k = true } :=
  ⟨d5.1 + 1, by rw [d5.2.1], by rw [d5.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d7 : { k : Nat // k = 7 ∧ checkSeg k = true } :=
  ⟨d6.1 + 1, by rw [d6.2.1], by rw [d6.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d8 : { k : Nat // k = 8 ∧ checkSeg k = true } :=
  ⟨d7.1 + 1, by rw [d7.2.1], by rw [d7.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d9 : { k : Nat // k = 9 ∧ checkSeg k = true } :=
  ⟨d8.1 + 1, by rw [d8.2.1], by rw [d8.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d10 : { k : Nat // k = 10 ∧ checkSeg k = true } :=
  ⟨d9.1 + 1, by rw [d9.2.1], by rw [d9.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d11 : { k : Nat // k = 11 ∧ checkSeg k = true } :=
  ⟨d10.1 + 1, by rw [d10.2.1], by rw [d10.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d12 : { k : Nat // k = 12 ∧ checkSeg k = true } :=
  ⟨d11.1 + 1, by rw [d11.2.1], by rw [d11.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d13 : { k : Nat // k = 13 ∧ checkSeg k = true } :=
  ⟨d12.1 + 1, by rw [d12.2.1], by rw [d12.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d14 : { k : Nat // k = 14 ∧ checkSeg k = true } :=
  ⟨d13.1 + 1, by rw [d13.2.1], by rw [d13.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d15 : { k : Nat // k = 15 ∧ checkSeg k = true } :=
  ⟨d14.1 + 1, by rw [d14.2.1], by rw [d14.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d16 : { k : Nat // k = 16 ∧ checkSeg k = true } :=
  ⟨d15.1 + 1, by rw [d15.2.1], by rw [d15.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d17 : { k : Nat // k = 17 ∧ checkSeg k = true } :=
  ⟨d16.1 + 1, by rw [d16.2.1], by rw [d16.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d18 : { k : Nat // k = 18 ∧ checkSeg k = true } :=
  ⟨d17.1 + 1, by rw [d17.2.1], by rw [d17.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d19 : { k : Nat // k = 19 ∧ checkSeg k = true } :=
  ⟨d18.1 + 1, by rw [d18.2.1], by rw [d18.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d20 : { k : Nat // k = 20 ∧ checkSeg k = true } :=
  ⟨d19.1 + 1, by rw [d19.2.1], by rw [d19.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d21 : { k : Nat // k = 21 ∧ checkSeg k = true } :=
  ⟨d20.1 + 1, by rw [d20.2.1], by rw [d20.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d22 : { k : Nat // k = 22 ∧ checkSeg k = true } :=
  ⟨d21.1 + 1, by rw [d21.2.1], by rw [d21.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d23 : { k : Nat // k = 23 ∧ checkSeg k = true } :=
  ⟨d22.1 + 1, by rw [d22.2.1], by rw [d22.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d24 : { k : Nat // k = 24 ∧ checkSeg k = true } :=
  ⟨d23.1 + 1, by rw [d23.2.1], by rw [d23.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d25 : { k : Nat // k = 25 ∧ checkSeg k = true } :=
  ⟨d24.1 + 1, by rw [d24.2.1], by rw [d24.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d26 : { k : Nat // k = 26 ∧ checkSeg k = true } :=
  ⟨d25.1 + 1, by rw [d25.2.1], by rw [d25.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d27 : { k : Nat // k = 27 ∧ checkSeg k = true } :=
  ⟨d26.1 + 1, by rw [d26.2.1], by rw [d26.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d28 : { k : Nat // k = 28 ∧ checkSeg k = true } :=
  ⟨d27.1 + 1, by rw [d27.2.1], by rw [d27.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d29 : { k : Nat // k = 29 ∧ checkSeg k = true } :=
  ⟨d28.1 + 1, by rw [d28.2.1], by rw [d28.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d30 : { k : Nat // k = 30 ∧ checkSeg k = true } :=
  ⟨d29.1 + 1, by rw [d29.2.1], by rw [d29.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d31 : { k : Nat // k = 31 ∧ checkSeg k = true } :=
  ⟨d30.1 + 1, by rw [d30.2.1], by rw [d30.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d32 : { k : Nat // k = 32 ∧ checkSeg k = true } :=
  ⟨d31.1 + 1, by rw [d31.2.1], by rw [d31.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d33 : { k : Nat // k = 33 ∧ checkSeg k = true } :=
  ⟨d32.1 + 1, by rw [d32.2.1], by rw [d32.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d34 : { k : Nat // k = 34 ∧ checkSeg k = true } :=
  ⟨d33.1 + 1, by rw [d33.2.1], by rw [d33.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d35 : { k : Nat // k = 35 ∧ checkSeg k = true } :=
  ⟨d34.1 + 1, by rw [d34.2.1], by rw [d34.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d36 : { k : Nat // k = 36 ∧ checkSeg k = true } :=
  ⟨d35.1 + 1, by rw [d35.2.1], by rw [d35.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d37 : { k : Nat // k = 37 ∧ checkSeg k = true } :=
  ⟨d36.1 + 1, by rw [d36.2.1], by rw [d36.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d38 : { k : Nat // k = 38 ∧ checkSeg k = true } :=
  ⟨d37.1 + 1, by rw [d37.2.1], by rw [d37.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d39 : { k : Nat // k = 39 ∧ checkSeg k = true } :=
  ⟨d38.1 + 1, by rw [d38.2.1], by rw [d38.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d40 : { k : Nat // k = 40 ∧ checkSeg k = true } :=
  ⟨d39.1 + 1, by rw [d39.2.1], by rw [d39.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d41 : { k : Nat // k = 41 ∧ checkSeg k = true } :=
  ⟨d40.1 + 1, by rw [d40.2.1], by rw [d40.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d42 : { k : Nat // k = 42 ∧ checkSeg k = true } :=
  ⟨d41.1 + 1, by rw [d41.2.1], by rw [d41.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d43 : { k : Nat // k = 43 ∧ checkSeg k = true } :=
  ⟨d42.1 + 1, by rw [d42.2.1], by rw [d42.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d44 : { k : Nat // k = 44 ∧ checkSeg k = true } :=
  ⟨d43.1 + 1, by rw [d43.2.1], by rw [d43.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d45 : { k : Nat // k = 45 ∧ checkSeg k = true } :=
  ⟨d44.1 + 1, by rw [d44.2.1], by rw [d44.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d46 : { k : Nat // k = 46 ∧ checkSeg k = true } :=
  ⟨d45.1 + 1, by rw [d45.2.1], by rw [d45.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d47 : { k : Nat // k = 47 ∧ checkSeg k = true } :=
  ⟨d46.1 + 1, by rw [d46.2.1], by rw [d46.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d48 : { k : Nat // k = 48 ∧ checkSeg k = true } :=
  ⟨d47.1 + 1, by rw [d47.2.1], by rw [d47.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d49 : { k : Nat // k = 49 ∧ checkSeg k = true } :=
  ⟨d48.1 + 1, by rw [d48.2.1], by rw [d48.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d50 : { k : Nat // k = 50 ∧ checkSeg k = true } :=
  ⟨d49.1 + 1, by rw [d49.2.1], by rw [d49.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d51 : { k : Nat // k = 51 ∧ checkSeg k = true } :=
  ⟨d50.1 + 1, by rw [d50.2.1], by rw [d50.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d52 : { k : Nat // k = 52 ∧ checkSeg k = true } :=
  ⟨d51.1 + 1, by rw [d51.2.1], by rw [d51.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d53 : { k : Nat // k = 53 ∧ checkSeg k = true } :=
  ⟨d52.1 + 1, by rw [d52.2.1], by rw [d52.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d54 : { k : Nat // k = 54 ∧ checkSeg k = true } :=
  ⟨d53.1 + 1, by rw [d53.2.1], by rw [d53.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d55 : { k : Nat // k = 55 ∧ checkSeg k = true } :=
  ⟨d54.1 + 1, by rw [d54.2.1], by rw [d54.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d56 : { k : Nat // k = 56 ∧ checkSeg k = true } :=
  ⟨d55.1 + 1, by rw [d55.2.1], by rw [d55.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d57 : { k : Nat // k = 57 ∧ checkSeg k = true } :=
  ⟨d56.1 + 1, by rw [d56.2.1], by rw [d56.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d58 : { k : Nat // k = 58 ∧ checkSeg k = true } :=
  ⟨d57.1 + 1, by rw [d57.2.1], by rw [d57.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d59 : { k : Nat // k = 59 ∧ checkSeg k = true } :=
  ⟨d58.1 + 1, by rw [d58.2.1], by rw [d58.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d60 : { k : Nat // k = 60 ∧ checkSeg k = true } :=
  ⟨d59.1 + 1, by rw [d59.2.1], by rw [d59.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d61 : { k : Nat // k = 61 ∧ checkSeg k = true } :=
  ⟨d60.1 + 1, by rw [d60.2.1], by rw [d60.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d62 : { k : Nat // k = 62 ∧ checkSeg k = true } :=
  ⟨d61.1 + 1, by rw [d61.2.1], by rw [d61.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d63 : { k : Nat // k = 63 ∧ checkSeg k = true } :=
  ⟨d62.1 + 1, by rw [d62.2.1], by rw [d62.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d64 : { k : Nat // k = 64 ∧ checkSeg k = true } :=
  ⟨d63.1 + 1, by rw [d63.2.1], by rw [d63.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d65 : { k : Nat // k = 65 ∧ checkSeg k = true } :=
  ⟨d64.1 + 1, by rw [d64.2.1], by rw [d64.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d66 : { k : Nat // k = 66 ∧ checkSeg k = true } :=
  ⟨d65.1 + 1, by rw [d65.2.1], by rw [d65.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d67 : { k : Nat // k = 67 ∧ checkSeg k = true } :=
  ⟨d66.1 + 1, by rw [d66.2.1], by rw [d66.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d68 : { k : Nat // k = 68 ∧ checkSeg k = true } :=
  ⟨d67.1 + 1, by rw [d67.2.1], by rw [d67.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d69 : { k : Nat // k = 69 ∧ checkSeg k = true } :=
  ⟨d68.1 + 1, by rw [d68.2.1], by rw [d68.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d70 : { k : Nat // k = 70 ∧ checkSeg k = true } :=
  ⟨d69.1 + 1, by rw [d69.2.1], by rw [d69.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d71 : { k : Nat // k = 71 ∧ checkSeg k = true } :=
  ⟨d70.1 + 1, by rw [d70.2.1], by rw [d70.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d72 : { k : Nat // k = 72 ∧ checkSeg k = true } :=
  ⟨d71.1 + 1, by rw [d71.2.1], by rw [d71.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d73 : { k : Nat // k = 73 ∧ checkSeg k = true } :=
  ⟨d72.1 + 1, by rw [d72.2.1], by rw [d72.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d74 : { k : Nat // k = 74 ∧ checkSeg k = true } :=
  ⟨d73.1 + 1, by rw [d73.2.1], by rw [d73.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d75 : { k : Nat // k = 75 ∧ checkSeg k = true } :=
  ⟨d74.1 + 1, by rw [d74.2.1], by rw [d74.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d76 : { k : Nat // k = 76 ∧ checkSeg k = true } :=
  ⟨d75.1 + 1, by rw [d75.2.1], by rw [d75.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d77 : { k : Nat // k = 77 ∧ checkSeg k = true } :=
  ⟨d76.1 + 1, by rw [d76.2.1], by rw [d76.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d78 : { k : Nat // k = 78 ∧ checkSeg k = true } :=
  ⟨d77.1 + 1, by rw [d77.2.1], by rw [d77.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d79 : { k : Nat // k = 79 ∧ checkSeg k = true } :=
  ⟨d78.1 + 1, by rw [d78.2.1], by rw [d78.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d80 : { k : Nat // k = 80 ∧ checkSeg k = true } :=
  ⟨d79.1 + 1, by rw [d79.2.1], by rw [d79.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d81 : { k : Nat // k = 81 ∧ checkSeg k = true } :=
  ⟨d80.1 + 1, by rw [d80.2.1], by rw [d80.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d82 : { k : Nat // k = 82 ∧ checkSeg k = true } :=
  ⟨d81.1 + 1, by rw [d81.2.1], by rw [d81.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d83 : { k : Nat // k = 83 ∧ checkSeg k = true } :=
  ⟨d82.1 + 1, by rw [d82.2.1], by rw [d82.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d84 : { k : Nat // k = 84 ∧ checkSeg k = true } :=
  ⟨d83.1 + 1, by rw [d83.2.1], by rw [d83.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d85 : { k : Nat // k = 85 ∧ checkSeg k = true } :=
  ⟨d84.1 + 1, by rw [d84.2.1], by rw [d84.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d86 : { k : Nat // k = 86 ∧ checkSeg k = true } :=
  ⟨d85.1 + 1, by rw [d85.2.1], by rw [d85.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d87 : { k : Nat // k = 87 ∧ checkSeg k = true } :=
  ⟨d86.1 + 1, by rw [d86.2.1], by rw [d86.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d88 : { k : Nat // k = 88 ∧ checkSeg k = true } :=
  ⟨d87.1 + 1, by rw [d87.2.1], by rw [d87.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d89 : { k : Nat // k = 89 ∧ checkSeg k = true } :=
  ⟨d88.1 + 1, by rw [d88.2.1], by rw [d88.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d90 : { k : Nat // k = 90 ∧ checkSeg k = true } :=
  ⟨d89.1 + 1, by rw [d89.2.1], by rw [d89.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d91 : { k : Nat // k = 91 ∧ checkSeg k = true } :=
  ⟨d90.1 + 1, by rw [d90.2.1], by rw [d90.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d92 : { k : Nat // k = 92 ∧ checkSeg k = true } :=
  ⟨d91.1 + 1, by rw [d91.2.1], by rw [d91.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d93 : { k : Nat // k = 93 ∧ checkSeg k = true } :=
  ⟨d92.1 + 1, by rw [d92.2.1], by rw [d92.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d94 : { k : Nat // k = 94 ∧ checkSeg k = true } :=
  ⟨d93.1 + 1, by rw [d93.2.1], by rw [d93.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d95 : { k : Nat // k = 95 ∧ checkSeg k = true } :=
  ⟨d94.1 + 1, by rw [d94.2.1], by rw [d94.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d96 : { k : Nat // k = 96 ∧ checkSeg k = true } :=
  ⟨d95.1 + 1, by rw [d95.2.1], by rw [d95.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d97 : { k : Nat // k = 97 ∧ checkSeg k = true } :=
  ⟨d96.1 + 1, by rw [d96.2.1], by rw [d96.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d98 : { k : Nat // k = 98 ∧ checkSeg k = true } :=
  ⟨d97.1 + 1, by rw [d97.2.1], by rw [d97.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d99 : { k : Nat // k = 99 ∧ checkSeg k = true } :=
  ⟨d98.1 + 1, by rw [d98.2.1], by rw [d98.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d100 : { k : Nat // k = 100 ∧ checkSeg k = true } :=
  ⟨d99.1 + 1, by rw [d99.2.1], by rw [d99.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d101 : { k : Nat // k = 101 ∧ checkSeg k = true } :=
  ⟨d100.1 + 1, by rw [d100.2.1], by rw [d100.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d102 : { k : Nat // k = 102 ∧ checkSeg k = true } :=
  ⟨d101.1 + 1, by rw [d101.2.1], by rw [d101.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d103 : { k : Nat // k = 103 ∧ checkSeg k = true } :=
  ⟨d102.1 + 1, by rw [d102.2.1], by rw [d102.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d104 : { k : Nat // k = 104 ∧ checkSeg k = true } :=
  ⟨d103.1 + 1, by rw [d103.2.1], by rw [d103.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d105 : { k : Nat // k = 105 ∧ checkSeg k = true } :=
  ⟨d104.1 + 1, by rw [d104.2.1], by rw [d104.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d106 : { k : Nat // k = 106 ∧ checkSeg k = true } :=
  ⟨d105.1 + 1, by rw [d105.2.1], by rw [d105.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d107 : { k : Nat // k = 107 ∧ checkSeg k = true } :=
  ⟨d106.1 + 1, by rw [d106.2.1], by rw [d106.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d108 : { k : Nat // k = 108 ∧ checkSeg k = true } :=
  ⟨d107.1 + 1, by rw [d107.2.1], by rw [d107.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d109 : { k : Nat // k = 109 ∧ checkSeg k = true } :=
  ⟨d108.1 + 1, by rw [d108.2.1], by rw [d108.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d110 : { k : Nat // k = 110 ∧ checkSeg k = true } :=
  ⟨d109.1 + 1, by rw [d109.2.1], by rw [d109.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d111 : { k : Nat // k = 111 ∧ checkSeg k = true } :=
  ⟨d110.1 + 1, by rw [d110.2.1], by rw [d110.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d112 : { k : Nat // k = 112 ∧ checkSeg k = true } :=
  ⟨d111.1 + 1, by rw [d111.2.1], by rw [d111.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d113 : { k : Nat // k = 113 ∧ checkSeg k = true } :=
  ⟨d112.1 + 1, by rw [d112.2.1], by rw [d112.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d114 : { k : Nat // k = 114 ∧ checkSeg k = true } :=
  ⟨d113.1 + 1, by rw [d113.2.1], by rw [d113.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d115 : { k : Nat // k = 115 ∧ checkSeg k = true } :=
  ⟨d114.1 + 1, by rw [d114.2.1], by rw [d114.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d116 : { k : Nat // k = 116 ∧ checkSeg k = true } :=
  ⟨d115.1 + 1, by rw [d115.2.1], by rw [d115.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d117 : { k : Nat // k = 117 ∧ checkSeg k = true } :=
  ⟨d116.1 + 1, by rw [d116.2.1], by rw [d116.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d118 : { k : Nat // k = 118 ∧ checkSeg k = true } :=
  ⟨d117.1 + 1, by rw [d117.2.1], by rw [d117.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d119 : { k : Nat // k = 119 ∧ checkSeg k = true } :=
  ⟨d118.1 + 1, by rw [d118.2.1], by rw [d118.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d120 : { k : Nat // k = 120 ∧ checkSeg k = true } :=
  ⟨d119.1 + 1, by rw [d119.2.1], by rw [d119.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d121 : { k : Nat // k = 121 ∧ checkSeg k = true } :=
  ⟨d120.1 + 1, by rw [d120.2.1], by rw [d120.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d122 : { k : Nat // k = 122 ∧ checkSeg k = true } :=
  ⟨d121.1 + 1, by rw [d121.2.1], by rw [d121.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d123 : { k : Nat // k = 123 ∧ checkSeg k = true } :=
  ⟨d122.1 + 1, by rw [d122.2.1], by rw [d122.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d124 : { k : Nat // k = 124 ∧ checkSeg k = true } :=
  ⟨d123.1 + 1, by rw [d123.2.1], by rw [d123.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d125 : { k : Nat // k = 125 ∧ checkSeg k = true } :=
  ⟨d124.1 + 1, by rw [d124.2.1], by rw [d124.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d126 : { k : Nat // k = 126 ∧ checkSeg k = true } :=
  ⟨d125.1 + 1, by rw [d125.2.1], by rw [d125.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d127 : { k : Nat // k = 127 ∧ checkSeg k = true } :=
  ⟨d126.1 + 1, by rw [d126.2.1], by rw [d126.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d128 : { k : Nat // k = 128 ∧ checkSeg k = true } :=
  ⟨d127.1 + 1, by rw [d127.2.1], by rw [d127.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d129 : { k : Nat // k = 129 ∧ checkSeg k = true } :=
  ⟨d128.1 + 1, by rw [d128.2.1], by rw [d128.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d130 : { k : Nat // k = 130 ∧ checkSeg k = true } :=
  ⟨d129.1 + 1, by rw [d129.2.1], by rw [d129.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d131 : { k : Nat // k = 131 ∧ checkSeg k = true } :=
  ⟨d130.1 + 1, by rw [d130.2.1], by rw [d130.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d132 : { k : Nat // k = 132 ∧ checkSeg k = true } :=
  ⟨d131.1 + 1, by rw [d131.2.1], by rw [d131.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d133 : { k : Nat // k = 133 ∧ checkSeg k = true } :=
  ⟨d132.1 + 1, by rw [d132.2.1], by rw [d132.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d134 : { k : Nat // k = 134 ∧ checkSeg k = true } :=
  ⟨d133.1 + 1, by rw [d133.2.1], by rw [d133.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d135 : { k : Nat // k = 135 ∧ checkSeg k = true } :=
  ⟨d134.1 + 1, by rw [d134.2.1], by rw [d134.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d136 : { k : Nat // k = 136 ∧ checkSeg k = true } :=
  ⟨d135.1 + 1, by rw [d135.2.1], by rw [d135.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d137 : { k : Nat // k = 137 ∧ checkSeg k = true } :=
  ⟨d136.1 + 1, by rw [d136.2.1], by rw [d136.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d138 : { k : Nat // k = 138 ∧ checkSeg k = true } :=
  ⟨d137.1 + 1, by rw [d137.2.1], by rw [d137.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d139 : { k : Nat // k = 139 ∧ checkSeg k = true } :=
  ⟨d138.1 + 1, by rw [d138.2.1], by rw [d138.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d140 : { k : Nat // k = 140 ∧ checkSeg k = true } :=
  ⟨d139.1 + 1, by rw [d139.2.1], by rw [d139.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d141 : { k : Nat // k = 141 ∧ checkSeg k = true } :=
  ⟨d140.1 + 1, by rw [d140.2.1], by rw [d140.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d142 : { k : Nat // k = 142 ∧ checkSeg k = true } :=
  ⟨d141.1 + 1, by rw [d141.2.1], by rw [d141.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d143 : { k : Nat // k = 143 ∧ checkSeg k = true } :=
  ⟨d142.1 + 1, by rw [d142.2.1], by rw [d142.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d144 : { k : Nat // k = 144 ∧ checkSeg k = true } :=
  ⟨d143.1 + 1, by rw [d143.2.1], by rw [d143.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d145 : { k : Nat // k = 145 ∧ checkSeg k = true } :=
  ⟨d144.1 + 1, by rw [d144.2.1], by rw [d144.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d146 : { k : Nat // k = 146 ∧ checkSeg k = true } :=
  ⟨d145.1 + 1, by rw [d145.2.1], by rw [d145.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d147 : { k : Nat // k = 147 ∧ checkSeg k = true } :=
  ⟨d146.1 + 1, by rw [d146.2.1], by rw [d146.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d148 : { k : Nat // k = 148 ∧ checkSeg k = true } :=
  ⟨d147.1 + 1, by rw [d147.2.1], by rw [d147.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d149 : { k : Nat // k = 149 ∧ checkSeg k = true } :=
  ⟨d148.1 + 1, by rw [d148.2.1], by rw [d148.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d150 : { k : Nat // k = 150 ∧ checkSeg k = true } :=
  ⟨d149.1 + 1, by rw [d149.2.1], by rw [d149.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d151 : { k : Nat // k = 151 ∧ checkSeg k = true } :=
  ⟨d150.1 + 1, by rw [d150.2.1], by rw [d150.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d152 : { k : Nat // k = 152 ∧ checkSeg k = true } :=
  ⟨d151.1 + 1, by rw [d151.2.1], by rw [d151.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d153 : { k : Nat // k = 153 ∧ checkSeg k = true } :=
  ⟨d152.1 + 1, by rw [d152.2.1], by rw [d152.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d154 : { k : Nat // k = 154 ∧ checkSeg k = true } :=
  ⟨d153.1 + 1, by rw [d153.2.1], by rw [d153.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d155 : { k : Nat // k = 155 ∧ checkSeg k = true } :=
  ⟨d154.1 + 1, by rw [d154.2.1], by rw [d154.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d156 : { k : Nat // k = 156 ∧ checkSeg k = true } :=
  ⟨d155.1 + 1, by rw [d155.2.1], by rw [d155.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d157 : { k : Nat // k = 157 ∧ checkSeg k = true } :=
  ⟨d156.1 + 1, by rw [d156.2.1], by rw [d156.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d158 : { k : Nat // k = 158 ∧ checkSeg k = true } :=
  ⟨d157.1 + 1, by rw [d157.2.1], by rw [d157.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d159 : { k : Nat // k = 159 ∧ checkSeg k = true } :=
  ⟨d158.1 + 1, by rw [d158.2.1], by rw [d158.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d160 : { k : Nat // k = 160 ∧ checkSeg k = true } :=
  ⟨d159.1 + 1, by rw [d159.2.1], by rw [d159.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d161 : { k : Nat // k = 161 ∧ checkSeg k = true } :=
  ⟨d160.1 + 1, by rw [d160.2.1], by rw [d160.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d162 : { k : Nat // k = 162 ∧ checkSeg k = true } :=
  ⟨d161.1 + 1, by rw [d161.2.1], by rw [d161.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d163 : { k : Nat // k = 163 ∧ checkSeg k = true } :=
  ⟨d162.1 + 1, by rw [d162.2.1], by rw [d162.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d164 : { k : Nat // k = 164 ∧ checkSeg k = true } :=
  ⟨d163.1 + 1, by rw [d163.2.1], by rw [d163.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d165 : { k : Nat // k = 165 ∧ checkSeg k = true } :=
  ⟨d164.1 + 1, by rw [d164.2.1], by rw [d164.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d166 : { k : Nat // k = 166 ∧ checkSeg k = true } :=
  ⟨d165.1 + 1, by rw [d165.2.1], by rw [d165.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d167 : { k : Nat // k = 167 ∧ checkSeg k = true } :=
  ⟨d166.1 + 1, by rw [d166.2.1], by rw [d166.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d168 : { k : Nat // k = 168 ∧ checkSeg k = true } :=
  ⟨d167.1 + 1, by rw [d167.2.1], by rw [d167.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d169 : { k : Nat // k = 169 ∧ checkSeg k = true } :=
  ⟨d168.1 + 1, by rw [d168.2.1], by rw [d168.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d170 : { k : Nat // k = 170 ∧ checkSeg k = true } :=
  ⟨d169.1 + 1, by rw [d169.2.1], by rw [d169.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d171 : { k : Nat // k = 171 ∧ checkSeg k = true } :=
  ⟨d170.1 + 1, by rw [d170.2.1], by rw [d170.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d172 : { k : Nat // k = 172 ∧ checkSeg k = true } :=
  ⟨d171.1 + 1, by rw [d171.2.1], by rw [d171.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d173 : { k : Nat // k = 173 ∧ checkSeg k = true } :=
  ⟨d172.1 + 1, by rw [d172.2.1], by rw [d172.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d174 : { k : Nat // k = 174 ∧ checkSeg k = true } :=
  ⟨d173.1 + 1, by rw [d173.2.1], by rw [d173.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d175 : { k : Nat // k = 175 ∧ checkSeg k = true } :=
  ⟨d174.1 + 1, by rw [d174.2.1], by rw [d174.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d176 : { k : Nat // k = 176 ∧ checkSeg k = true } :=
  ⟨d175.1 + 1, by rw [d175.2.1], by rw [d175.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d177 : { k : Nat // k = 177 ∧ checkSeg k = true } :=
  ⟨d176.1 + 1, by rw [d176.2.1], by rw [d176.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d178 : { k : Nat // k = 178 ∧ checkSeg k = true } :=
  ⟨d177.1 + 1, by rw [d177.2.1], by rw [d177.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d179 : { k : Nat // k = 179 ∧ checkSeg k = true } :=
  ⟨d178.1 + 1, by rw [d178.2.1], by rw [d178.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d180 : { k : Nat // k = 180 ∧ checkSeg k = true } :=
  ⟨d179.1 + 1, by rw [d179.2.1], by rw [d179.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d181 : { k : Nat // k = 181 ∧ checkSeg k = true } :=
  ⟨d180.1 + 1, by rw [d180.2.1], by rw [d180.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d182 : { k : Nat // k = 182 ∧ checkSeg k = true } :=
  ⟨d181.1 + 1, by rw [d181.2.1], by rw [d181.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d183 : { k : Nat // k = 183 ∧ checkSeg k = true } :=
  ⟨d182.1 + 1, by rw [d182.2.1], by rw [d182.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d184 : { k : Nat // k = 184 ∧ checkSeg k = true } :=
  ⟨d183.1 + 1, by rw [d183.2.1], by rw [d183.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d185 : { k : Nat // k = 185 ∧ checkSeg k = true } :=
  ⟨d184.1 + 1, by rw [d184.2.1], by rw [d184.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d186 : { k : Nat // k = 186 ∧ checkSeg k = true } :=
  ⟨d185.1 + 1, by rw [d185.2.1], by rw [d185.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d187 : { k : Nat // k = 187 ∧ checkSeg k = true } :=
  ⟨d186.1 + 1, by rw [d186.2.1], by rw [d186.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d188 : { k : Nat // k = 188 ∧ checkSeg k = true } :=
  ⟨d187.1 + 1, by rw [d187.2.1], by rw [d187.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d189 : { k : Nat // k = 189 ∧ checkSeg k = true } :=
  ⟨d188.1 + 1, by rw [d188.2.1], by rw [d188.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d190 : { k : Nat // k = 190 ∧ checkSeg k = true } :=
  ⟨d189.1 + 1, by rw [d189.2.1], by rw [d189.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d191 : { k : Nat // k = 191 ∧ checkSeg k = true } :=
  ⟨d190.1 + 1, by rw [d190.2.1], by rw [d190.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d192 : { k : Nat // k = 192 ∧ checkSeg k = true } :=
  ⟨d191.1 + 1, by rw [d191.2.1], by rw [d191.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d193 : { k : Nat // k = 193 ∧ checkSeg k = true } :=
  ⟨d192.1 + 1, by rw [d192.2.1], by rw [d192.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d194 : { k : Nat // k = 194 ∧ checkSeg k = true } :=
  ⟨d193.1 + 1, by rw [d193.2.1], by rw [d193.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d195 : { k : Nat // k = 195 ∧ checkSeg k = true } :=
  ⟨d194.1 + 1, by rw [d194.2.1], by rw [d194.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d196 : { k : Nat // k = 196 ∧ checkSeg k = true } :=
  ⟨d195.1 + 1, by rw [d195.2.1], by rw [d195.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d197 : { k : Nat // k = 197 ∧ checkSeg k = true } :=
  ⟨d196.1 + 1, by rw [d196.2.1], by rw [d196.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d198 : { k : Nat // k = 198 ∧ checkSeg k = true } :=
  ⟨d197.1 + 1, by rw [d197.2.1], by rw [d197.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d199 : { k : Nat // k = 199 ∧ checkSeg k = true } :=
  ⟨d198.1 + 1, by rw [d198.2.1], by rw [d198.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d200 : { k : Nat // k = 200 ∧ checkSeg k = true } :=
  ⟨d199.1 + 1, by rw [d199.2.1], by rw [d199.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d201 : { k : Nat // k = 201 ∧ checkSeg k = true } :=
  ⟨d200.1 + 1, by rw [d200.2.1], by rw [d200.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d202 : { k : Nat // k = 202 ∧ checkSeg k = true } :=
  ⟨d201.1 + 1, by rw [d201.2.1], by rw [d201.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d203 : { k : Nat // k = 203 ∧ checkSeg k = true } :=
  ⟨d202.1 + 1, by rw [d202.2.1], by rw [d202.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d204 : { k : Nat // k = 204 ∧ checkSeg k = true } :=
  ⟨d203.1 + 1, by rw [d203.2.1], by rw [d203.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d205 : { k : Nat // k = 205 ∧ checkSeg k = true } :=
  ⟨d204.1 + 1, by rw [d204.2.1], by rw [d204.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d206 : { k : Nat // k = 206 ∧ checkSeg k = true } :=
  ⟨d205.1 + 1, by rw [d205.2.1], by rw [d205.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d207 : { k : Nat // k = 207 ∧ checkSeg k = true } :=
  ⟨d206.1 + 1, by rw [d206.2.1], by rw [d206.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d208 : { k : Nat // k = 208 ∧ checkSeg k = true } :=
  ⟨d207.1 + 1, by rw [d207.2.1], by rw [d207.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d209 : { k : Nat // k = 209 ∧ checkSeg k = true } :=
  ⟨d208.1 + 1, by rw [d208.2.1], by rw [d208.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d210 : { k : Nat // k = 210 ∧ checkSeg k = true } :=
  ⟨d209.1 + 1, by rw [d209.2.1], by rw [d209.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d211 : { k : Nat // k = 211 ∧ checkSeg k = true } :=
  ⟨d210.1 + 1, by rw [d210.2.1], by rw [d210.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d212 : { k : Nat // k = 212 ∧ checkSeg k = true } :=
  ⟨d211.1 + 1, by rw [d211.2.1], by rw [d211.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d213 : { k : Nat // k = 213 ∧ checkSeg k = true } :=
  ⟨d212.1 + 1, by rw [d212.2.1], by rw [d212.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d214 : { k : Nat // k = 214 ∧ checkSeg k = true } :=
  ⟨d213.1 + 1, by rw [d213.2.1], by rw [d213.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d215 : { k : Nat // k = 215 ∧ checkSeg k = true } :=
  ⟨d214.1 + 1, by rw [d214.2.1], by rw [d214.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d216 : { k : Nat // k = 216 ∧ checkSeg k = true } :=
  ⟨d215.1 + 1, by rw [d215.2.1], by rw [d215.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d217 : { k : Nat // k = 217 ∧ checkSeg k = true } :=
  ⟨d216.1 + 1, by rw [d216.2.1], by rw [d216.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d218 : { k : Nat // k = 218 ∧ checkSeg k = true } :=
  ⟨d217.1 + 1, by rw [d217.2.1], by rw [d217.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d219 : { k : Nat // k = 219 ∧ checkSeg k = true } :=
  ⟨d218.1 + 1, by rw [d218.2.1], by rw [d218.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d220 : { k : Nat // k = 220 ∧ checkSeg k = true } :=
  ⟨d219.1 + 1, by rw [d219.2.1], by rw [d219.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d221 : { k : Nat // k = 221 ∧ checkSeg k = true } :=
  ⟨d220.1 + 1, by rw [d220.2.1], by rw [d220.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d222 : { k : Nat // k = 222 ∧ checkSeg k = true } :=
  ⟨d221.1 + 1, by rw [d221.2.1], by rw [d221.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d223 : { k : Nat // k = 223 ∧ checkSeg k = true } :=
  ⟨d222.1 + 1, by rw [d222.2.1], by rw [d222.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d224 : { k : Nat // k = 224 ∧ checkSeg k = true } :=
  ⟨d223.1 + 1, by rw [d223.2.1], by rw [d223.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d225 : { k : Nat // k = 225 ∧ checkSeg k = true } :=
  ⟨d224.1 + 1, by rw [d224.2.1], by rw [d224.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d226 : { k : Nat // k = 226 ∧ checkSeg k = true } :=
  ⟨d225.1 + 1, by rw [d225.2.1], by rw [d225.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d227 : { k : Nat // k = 227 ∧ checkSeg k = true } :=
  ⟨d226.1 + 1, by rw [d226.2.1], by rw [d226.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d228 : { k : Nat // k = 228 ∧ checkSeg k = true } :=
  ⟨d227.1 + 1, by rw [d227.2.1], by rw [d227.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d229 : { k : Nat // k = 229 ∧ checkSeg k = true } :=
  ⟨d228.1 + 1, by rw [d228.2.1], by rw [d228.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d230 : { k : Nat // k = 230 ∧ checkSeg k = true } :=
  ⟨d229.1 + 1, by rw [d229.2.1], by rw [d229.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d231 : { k : Nat // k = 231 ∧ checkSeg k = true } :=
  ⟨d230.1 + 1, by rw [d230.2.1], by rw [d230.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d232 : { k : Nat // k = 232 ∧ checkSeg k = true } :=
  ⟨d231.1 + 1, by rw [d231.2.1], by rw [d231.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d233 : { k : Nat // k = 233 ∧ checkSeg k = true } :=
  ⟨d232.1 + 1, by rw [d232.2.1], by rw [d232.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d234 : { k : Nat // k = 234 ∧ checkSeg k = true } :=
  ⟨d233.1 + 1, by rw [d233.2.1], by rw [d233.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d235 : { k : Nat // k = 235 ∧ checkSeg k = true } :=
  ⟨d234.1 + 1, by rw [d234.2.1], by rw [d234.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d236 : { k : Nat // k = 236 ∧ checkSeg k = true } :=
  ⟨d235.1 + 1, by rw [d235.2.1], by rw [d235.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d237 : { k : Nat // k = 237 ∧ checkSeg k = true } :=
  ⟨d236.1 + 1, by rw [d236.2.1], by rw [d236.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d238 : { k : Nat // k = 238 ∧ checkSeg k = true } :=
  ⟨d237.1 + 1, by rw [d237.2.1], by rw [d237.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d239 : { k : Nat // k = 239 ∧ checkSeg k = true } :=
  ⟨d238.1 + 1, by rw [d238.2.1], by rw [d238.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d240 : { k : Nat // k = 240 ∧ checkSeg k = true } :=
  ⟨d239.1 + 1, by rw [d239.2.1], by rw [d239.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d241 : { k : Nat // k = 241 ∧ checkSeg k = true } :=
  ⟨d240.1 + 1, by rw [d240.2.1], by rw [d240.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d242 : { k : Nat // k = 242 ∧ checkSeg k = true } :=
  ⟨d241.1 + 1, by rw [d241.2.1], by rw [d241.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d243 : { k : Nat // k = 243 ∧ checkSeg k = true } :=
  ⟨d242.1 + 1, by rw [d242.2.1], by rw [d242.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d244 : { k : Nat // k = 244 ∧ checkSeg k = true } :=
  ⟨d243.1 + 1, by rw [d243.2.1], by rw [d243.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d245 : { k : Nat // k = 245 ∧ checkSeg k = true } :=
  ⟨d244.1 + 1, by rw [d244.2.1], by rw [d244.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d246 : { k : Nat // k = 246 ∧ checkSeg k = true } :=
  ⟨d245.1 + 1, by rw [d245.2.1], by rw [d245.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d247 : { k : Nat // k = 247 ∧ checkSeg k = true } :=
  ⟨d246.1 + 1, by rw [d246.2.1], by rw [d246.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d248 : { k : Nat // k = 248 ∧ checkSeg k = true } :=
  ⟨d247.1 + 1, by rw [d247.2.1], by rw [d247.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d249 : { k : Nat // k = 249 ∧ checkSeg k = true } :=
  ⟨d248.1 + 1, by rw [d248.2.1], by rw [d248.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d250 : { k : Nat // k = 250 ∧ checkSeg k = true } :=
  ⟨d249.1 + 1, by rw [d249.2.1], by rw [d249.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d251 : { k : Nat // k = 251 ∧ checkSeg k = true } :=
  ⟨d250.1 + 1, by rw [d250.2.1], by rw [d250.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d252 : { k : Nat // k = 252 ∧ checkSeg k = true } :=
  ⟨d251.1 + 1, by rw [d251.2.1], by rw [d251.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d253 : { k : Nat // k = 253 ∧ checkSeg k = true } :=
  ⟨d252.1 + 1, by rw [d252.2.1], by rw [d252.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d254 : { k : Nat // k = 254 ∧ checkSeg k = true } :=
  ⟨d253.1 + 1, by rw [d253.2.1], by rw [d253.2.1]; decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def d255 : { k : Nat // k = 255 ∧ checkSeg k = true } :=
  ⟨d254.1 + 1, by rw [d254.2.1], by rw [d254.2.1]; decide +kernel⟩

theorem allSegs (b : Nat) (hb : b < 256) : checkSeg b = true := by
  match b with
  | 0 => exact d0.2.1 ▸ d0.2.2
  | 1 => exact d1.2.1 ▸ d1.2.2
  | 2 => exact d2.2.1 ▸ d2.2.2
  | 3 => exact d3.2.1 ▸ d3.2.2
  | 4 => exact d4.2.1 ▸ d4.2.2
  | 5 => exact d5.2.1 ▸ d5.2.2
  | 6 => exact d6.2.1 ▸ d6.2.2
  | 7 => exact d7.2.1 ▸ d7.2.2
  | 8 => exact d8.2.1 ▸ d8.2.2
  | 9 => exact d9.2.1 ▸ d9.2.2
  | 10 => exact d10.2.1 ▸ d10.2.2
  | 11 => exact d11.2.1 ▸ d11.2.2
  | 12 => exact d12.2.1 ▸ d12.2.2
  | 13 => exact d13.2.1 ▸ d13.2.2
  | 14 => exact d14.2.1 ▸ d14.2.2
  | 15 => exact d15.2.1 ▸ d15.2.2
  | 16 => exact d16.2.1 ▸ d16.2.2
  | 17 => exact d17.2.1 ▸ d17.2.2
  | 18 => exact d18.2.1 ▸ d18.2.2
  | 19 => exact d19.2.1 ▸ d19.2.2
  | 20 => exact d20.2.1 ▸ d20.2.2
  | 21 => exact d21.2.1 ▸ d21.2.2
  | 22 => exact d22.2.1 ▸ d22.2.2
  | 23 => exact d23.2.1 ▸ d23.2.2
  | 24 => exact d24.2.1 ▸ d24.2.2
  | 25 => exact d25.2.1 ▸ d25.2.2
  | 26 => exact d26.2.1 ▸ d26.2.2
  | 27 => exact d27.2.1 ▸ d27.2.2
  | 28 => exact d28.2.1 ▸ d28.2.2
  | 29 => exact d29.2.1 ▸ d29.2.2
  | 30 => exact d30.2.1 ▸ d30.2.2
  | 31 => exact d31.2.1 ▸ d31.2.2
  | 32 => exact d32.2.1 ▸ d32.2.2
  | 33 => exact d33.2.1 ▸ d33.2.2
  | 34 => exact d34.2.1 ▸ d34.2.2
  | 35 => exact d35.2.1 ▸ d35.2.2
  | 36 => exact d36.2.1 ▸ d36.2.2
  | 37 => exact d37.2.1 ▸ d37.2.2
  | 38 => exact d38.2.1 ▸ d38.2.2
  | 39 => exact d39.2.1 ▸ d39.2.2
  | 40 => exact d40.2.1 ▸ d40.2.2
  | 41 => exact d41.2.1 ▸ d41.2.2
  | 42 => exact d42.2.1 ▸ d42.2.2
  | 43 => exact d43.2.1 ▸ d43.2.2
  | 44 => exact d44.2.1 ▸ d44.2.2
  | 45 => exact d45.2.1 ▸ d45.2.2
  | 46 => exact d46.2.1 ▸ d46.2.2
  | 47 => exact d47.2.1 ▸ d47.2.2
  | 48 => exact d48.2.1 ▸ d48.2.2
  | 49 => exact d49.2.1 ▸ d49.2.2
  | 50 => exact d50.2.1 ▸ d50.2.2
  | 51 => exact d51.2.1 ▸ d51.2.2
  | 52 => exact d52.2.1 ▸ d52.2.2
  | 53 => exact d53.2.1 ▸ d53.2.2
  | 54 => exact d54.2.1 ▸ d54.2.2
  | 55 => exact d55.2.1 ▸ d55.2.2
  | 56 => exact d56.2.1 ▸ d56.2.2
  | 57 => exact d57.2.1 ▸ d57.2.2
  | 58 => exact d58.2.1 ▸ d58.2.2
  | 59 => exact d59.2.1 ▸ d59.2.2
  | 60 => exact d60.2.1 ▸ d60.2.2
  | 61 => exact d61.2.1 ▸ d61.2.2
  | 62 => exact d62.2.1 ▸ d62.2.2
  | 63 => exact d63.2.1 ▸ d63.2.2
  | 64 => exact d64.2.1 ▸ d64.2.2
  | 65 => exact d65.2.1 ▸ d65.2.2
  | 66 => exact d66.2.1 ▸ d66.2.2
  | 67 => exact d67.2.1 ▸ d67.2.2
  | 68 => exact d68.2.1 ▸ d68.2.2
  | 69 => exact d69.2.1 ▸ d69.2.2
  | 70 => exact d70.2.1 ▸ d70.2.2
  | 71 => exact d71.2.1 ▸ d71.2.2
  | 72 => exact d72.2.1 ▸ d72.2.2
  | 73 => exact d73.2.1 ▸ d73.2.2
  | 74 => exact d74.2.1 ▸ d74.2.2
  | 75 => exact d75.2.1 ▸ d75.2.2
  | 76 => exact d76.2.1 ▸ d76.2.2
  | 77 => exact d77.2.1 ▸ d77.2.2
  | 78 => exact d78.2.1 ▸ d78.2.2
  | 79 => exact d79.2.1 ▸ d79.2.2
  | 80 => exact d80.2.1 ▸ d80.2.2
  | 81 => exact d81.2.1 ▸ d81.2.2
  | 82 => exact d82.2.1 ▸ d82.2.2
  | 83 => exact d83.2.1 ▸ d83.2.2
  | 84 => exact d84.2.1 ▸ d84.2.2
  | 85 => exact d85.2.1 ▸ d85.2.2
  | 86 => exact d86.2.1 ▸ d86.2.2
  | 87 => exact d87.2.1 ▸ d87.2.2
  | 88 => exact d88.2.1 ▸ d88.2.2
  | 89 => exact d89.2.1 ▸ d89.2.2
  | 90 => exact d90.2.1 ▸ d90.2.2
  | 91 => exact d91.2.1 ▸ d91.2.2
  | 92 => exact d92.2.1 ▸ d92.2.2
  | 93 => exact d93.2.1 ▸ d93.2.2
  | 94 => exact d94.2.1 ▸ d94.2.2
  | 95 => exact d95.2.1 ▸ d95.2.2
  | 96 => exact d96.2.1 ▸ d96.2.2
  | 97 => exact d97.2.1 ▸ d97.2.2
  | 98 => exact d98.2.1 ▸ d98.2.2
  | 99 => exact d99.2.1 ▸ d99.2.2
  | 100 => exact d100.2.1 ▸ d100.2.2
  | 101 => exact d101.2.1 ▸ d101.2.2
  | 102 => exact d102.2.1 ▸ d102.2.2
  | 103 => exact d103.2.1 ▸ d103.2.2
  | 104 => exact d104.2.1 ▸ d104.2.2
  | 105 => exact d105.2.1 ▸ d105.2.2
  | 106 => exact d106.2.1 ▸ d106.2.2
  | 107 => exact d107.2.1 ▸ d107.2.2
  | 108 => exact d108.2.1 ▸ d108.2.2
  | 109 => exact d109.2.1 ▸ d109.2.2
  | 110 => exact d110.2.1 ▸ d110.2.2
  | 111 => exact d111.2.1 ▸ d111.2.2
  | 112 => exact d112.2.1 ▸ d112.2.2
  | 113 => exact d113.2.1 ▸ d113.2.2
  | 114 => exact d114.2.1 ▸ d114.2.2
  | 115 => exact d115.2.1 ▸ d115.2.2
  | 116 => exact d116.2.1 ▸ d116.2.2
  | 117 => exact d117.2.1 ▸ d117.2.2
  | 118 => exact d118.2.1 ▸ d118.2.2
  | 119 => exact d119.2.1 ▸ d119.2.2
  | 120 => exact d120.2.1 ▸ d120.2.2
  | 121 => exact d121.2.1 ▸ d121.2.2
  | 122 => exact d122.2.1 ▸ d122.2.2
  | 123 => exact d123.2.1 ▸ d123.2.2
  | 124 => exact d124.2.1 ▸ d124.2.2
  | 125 => exact d125.2.1 ▸ d125.2.2
  | 126 => exact d126.2.1 ▸ d126.2.2
  | 127 => exact d127.2.1 ▸ d127.2.2
  | 128 => exact d128.2.1 ▸ d128.2.2
  | 129 => exact d129.2.1 ▸ d129.2.2
  | 130 => exact d130.2.1 ▸ d130.2.2
  | 131 => exact d131.2.1 ▸ d131.2.2
  | 132 => exact d132.2.1 ▸ d132.2.2
  | 133 => exact d133.2.1 ▸ d133.2.2
  | 134 => exact d134.2.1 ▸ d134.2.2
  | 135 => exact d135.2.1 ▸ d135.2.2
  | 136 => exact d136.2.1 ▸ d136.2.2
  | 137 => exact d137.2.1 ▸ d137.2.2
  | 138 => exact d138.2.1 ▸ d138.2.2
  | 139 => exact d139.2.1 ▸ d139.2.2
  | 140 => exact d140.2.1 ▸ d140.2.2
  | 141 => exact d141.2.1 ▸ d141.2.2
  | 142 => exact d142.2.1 ▸ d142.2.2
  | 143 => exact d143.2.1 ▸ d143.2.2
  | 144 => exact d144.2.1 ▸ d144.2.2
  | 145 => exact d145.2.1 ▸ d145.2.2
  | 146 => exact d146.2.1 ▸ d146.2.2
  | 147 => exact d147.2.1 ▸ d147.2.2
  | 148 => exact d148.2.1 ▸ d148.2.2
  | 149 => exact d149.2.1 ▸ d149.2.2
  | 150 => exact d150.2.1 ▸ d150.2.2
  | 151 => exact d151.2.1 ▸ d151.2.2
  | 152 => exact d152.2.1 ▸ d152.2.2
  | 153 => exact d153.2.1 ▸ d153.2.2
  | 154 => exact d154.2.1 ▸ d154.2.2
  | 155 => exact d155.2.1 ▸ d155.2.2
  | 156 => exact d156.2.1 ▸ d156.2.2
  | 157 => exact d157.2.1 ▸ d157.2.2
  | 158 => exact d158.2.1 ▸ d158.2.2
  | 159 => exact d159.2.1 ▸ d159.2.2
  | 160 => exact d160.2.1 ▸ d160.2.2
  | 161 => exact d161.2.1 ▸ d161.2.2
  | 162 => exact d162.2.1 ▸ d162.2.2
  | 163 => exact d163.2.1 ▸ d163.2.2
  | 164 => exact d164.2.1 ▸ d164.2.2
  | 165 => exact d165.2.1 ▸ d165.2.2
  | 166 => exact d166.2.1 ▸ d166.2.2
  | 167 => exact d167.2.1 ▸ d167.2.2
  | 168 => exact d168.2.1 ▸ d168.2.2
  | 169 => exact d169.2.1 ▸ d169.2.2
  | 170 => exact d170.2.1 ▸ d170.2.2
  | 171 => exact d171.2.1 ▸ d171.2.2
  | 172 => exact d172.2.1 ▸ d172.2.2
  | 173 => exact d173.2.1 ▸ d173.2.2
  | 174 => exact d174.2.1 ▸ d174.2.2
  | 175 => exact d175.2.1 ▸ d175.2.2
  | 176 => exact d176.2.1 ▸ d176.2.2
  | 177 => exact d177.2.1 ▸ d177.2.2
  | 178 => exact d178.2.1 ▸ d178.2.2
  | 179 => exact d179.2.1 ▸ d179.2.2
  | 180 => exact d180.2.1 ▸ d180.2.2
  | 181 => exact d181.2.1 ▸ d181.2.2
  | 182 => exact d182.2.1 ▸ d182.2.2
  | 183 => exact d183.2.1 ▸ d183.2.2
  | 184 => exact d184.2.1 ▸ d184.2.2
  | 185 => exact d185.2.1 ▸ d185.2.2
  | 186 => exact d186.2.1 ▸ d186.2.2
  | 187 => exact d187.2.1 ▸ d187.2.2
  | 188 => exact d188.2.1 ▸ d188.2.2
  | 189 => exact d189.2.1 ▸ d189.2.2
  | 190 => exact d190.2.1 ▸ d190.2.2
  | 191 => exact d191.2.1 ▸ d191.2.2
  | 192 => exact d192.2.1 ▸ d192.2.2
  | 193 => exact d193.2.1 ▸ d193.2.2
  | 194 => exact d194.2.1 ▸ d194.2.2
  | 195 => exact d195.2.1 ▸ d195.2.2
  | 196 => exact d196.2.1 ▸ d196.2.2
  | 197 => exact d197.2.1 ▸ d197.2.2
  | 198 => exact d198.2.1 ▸ d198.2.2
  | 199 => exact d199.2.1 ▸ d199.2.2
  | 200 => exact d200.2.1 ▸ d200.2.2
  | 201 => exact d201.2.1 ▸ d201.2.2
  | 202 => exact d202.2.1 ▸ d202.2.2
  | 203 => exact d203.2.1 ▸ d203.2.2
  | 204 => exact d204.2.1 ▸ d204.2.2
  | 205 => exact d205.2.1 ▸ d205.2.2
  | 206 => exact d206.2.1 ▸ d206.2.2
  | 207 => exact d207.2.1 ▸ d207.2.2
  | 208 => exact d208.2.1 ▸ d208.2.2
  | 209 => exact d209.2.1 ▸ d209.2.2
  | 210 => exact d210.2.1 ▸ d210.2.2
  | 211 => exact d211.2.1 ▸ d211.2.2
  | 212 => exact d212.2.1 ▸ d212.2.2
  | 213 => exact d213.2.1 ▸ d213.2.2
  | 214 => exact d214.2.1 ▸ d214.2.2
  | 215 => exact d215.2.1 ▸ d215.2.2
  | 216 => exact d216.2.1 ▸ d216.2.2
  | 217 => exact d217.2.1 ▸ d217.2.2
  | 218 => exact d218.2.1 ▸ d218.2.2
  | 219 => exact d219.2.1 ▸ d219.2.2
  | 220 => exact d220.2.1 ▸ d220.2.2
  | 221 => exact d221.2.1 ▸ d221.2.2
  | 222 => exact d222.2.1 ▸ d222.2.2
  | 223 => exact d223.2.1 ▸ d223.2.2
  | 224 => exact d224.2.1 ▸ d224.2.2
  | 225 => exact d225.2.1 ▸ d225.2.2
  | 226 => exact d226.2.1 ▸ d226.2.2
  | 227 => exact d227.2.1 ▸ d227.2.2
  | 228 => exact d228.2.1 ▸ d228.2.2
  | 229 => exact d229.2.1 ▸ d229.2.2
  | 230 => exact d230.2.1 ▸ d230.2.2
  | 231 => exact d231.2.1 ▸ d231.2.2
  | 232 => exact d232.2.1 ▸ d232.2.2
  | 233 => exact d233.2.1 ▸ d233.2.2
  | 234 => exact d234.2.1 ▸ d234.2.2
  | 235 => exact d235.2.1 ▸ d235.2.2
  | 236 => exact d236.2.1 ▸ d236.2.2
  | 237 => exact d237.2.1 ▸ d237.2.2
  | 238 => exact d238.2.1 ▸ d238.2.2
  | 239 => exact d239.2.1 ▸ d239.2.2
  | 240 => exact d240.2.1 ▸ d240.2.2
  | 241 => exact d241.2.1 ▸ d241.2.2
  | 242 => exact d242.2.1 ▸ d242.2.2
  | 243 => exact d243.2.1 ▸ d243.2.2
  | 244 => exact d244.2.1 ▸ d244.2.2
  | 245 => exact d245.2.1 ▸ d245.2.2
  | 246 => exact d246.2.1 ▸ d246.2.2
  | 247 => exact d247.2.1 ▸ d247.2.2
  | 248 => exact d248.2.1 ▸ d248.2.2
  | 249 => exact d249.2.1 ▸ d249.2.2
  | 250 => exact d250.2.1 ▸ d250.2.2
  | 251 => exact d251.2.1 ▸ d251.2.2
  | 252 => exact d252.2.1 ▸ d252.2.2
  | 253 => exact d253.2.1 ▸ d253.2.2
  | 254 => exact d254.2.1 ▸ d254.2.2
  | 255 => exact d255.2.1 ▸ d255.2.2
  | _ + 256 => omega

end OMA.Erdos11H1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H1 := by
  intro n hodd hlo hhi _ p _ hp
  refine OMA.Erdos11H1.noWitnessCore (Nat.odd_iff.mp hodd) hlo hhi
    (fun i : Fin 7 => p ⟨i.val, by omega⟩) (fun i => ?_) OMA.Erdos11H1.allSegs
  obtain ⟨hprime, hgt3, _, hdiv⟩ := hp ⟨i.val, by omega⟩
  have hodd_p : p ⟨i.val, by omega⟩ % 2 = 1 :=
    Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  have hge5 : 5 ≤ p ⟨i.val, by omega⟩ := by omega
  have hcop : p ⟨i.val, by omega⟩ = 5 ∨
      (p ⟨i.val, by omega⟩ % 2 = 1 ∧ p ⟨i.val, by omega⟩ % 3 ≠ 0 ∧ p ⟨i.val, by omega⟩ % 5 ≠ 0) := by
    by_cases h5 : p ⟨i.val, by omega⟩ = 5
    · exact Or.inl h5
    · refine Or.inr ⟨hodd_p, ?_, ?_⟩
      · intro h3
        have hd3 : 3 ∣ p ⟨i.val, by omega⟩ := Nat.dvd_of_mod_eq_zero h3
        rcases (Nat.dvd_prime hprime).mp hd3 with h | h <;> omega
      · intro h5m
        have hd5 : 5 ∣ p ⟨i.val, by omega⟩ := Nat.dvd_of_mod_eq_zero h5m
        rcases (Nat.dvd_prime hprime).mp hd5 with h | h <;> omega
  exact ⟨hge5, hcop, by simpa only [pow_two] using hdiv⟩
