import OMAStatements.S_mo_477262

/-!
A reduction of Zhi-Wei Sun's MathOverflow question 477262. The two remaining
families consist of odd square denominators and denominators one below
`2^k * m` for odd multiples of three `m ≤ k`. Each hypothesis asks for a
product of the original generators.
-/

namespace OMA.R_mo_477262_R1

open OMA.S_mo_477262

/-- Represent adjacent ratios at odd square denominators. -/
def H1 : Prop :=
  ∀ t : ℕ, 1 < t → Odd t →
    ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map (fun n : ℕ => ((n : ℚ) + 1) / n)).prod = (((t ^ 2 : ℕ) : ℚ) + 1) / (t ^ 2 : ℕ)

/-- Represent the adjacent ratios with upper endpoint `2^k m`, where the
odd multiple of three `m` is at most the exponent `k`. -/
def H2 : Prop :=
  ∀ m k : ℕ, Odd m → 3 ∣ m → m ≤ k →
    ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map (fun n : ℕ => ((n : ℚ) + 1) / n)).prod = ((2 ^ k * m : ℕ) : ℚ) / (((2 ^ k * m : ℕ) : ℚ) - 1)

section

private theorem subsum {a : ℕ} (ha : Practical a) {t : ℕ} (ht : t ≤ a) :
    ∃ s ⊆ a.divisors, ∑ i ∈ s, i = t := by
  rcases t with _ | t
  · exact ⟨∅, by simp, by simp⟩
  · exact ha.2 _ (by omega) ht

/-- The small-multiplier case of Margenstern's lemma. The quotient and
remainder argument follows @timzbinden08-afk's proof in
`proofs/oeis-a373421.R1.H2.R1.H1.lean`. -/
private theorem practical_mul {a b : ℕ} (ha : Practical a) (hb : 0 < b)
    (bound : b ≤ a + 1) : Practical (a * b) := by
  have hab := Nat.mul_pos ha.1 hb
  refine ⟨hab, ?_⟩
  intro N _ hN
  have hr := Nat.mod_lt N hb
  have hq : N / b ≤ a := Nat.div_le_of_le_mul (by simpa only [mul_comm b a] using hN)
  obtain ⟨R, hR, hrSum⟩ := subsum ha (show N % b ≤ a by omega)
  obtain ⟨Q, hQ, hqSum⟩ := subsum ha hq
  refine ⟨R ∪ Q.image (b * ·), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hi)) b, hab.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨by
        rw [mul_comm a b]
        exact Nat.mul_dvd_mul_left b (Nat.dvd_of_mem_divisors (hQ hd)), hab.ne'⟩
  · have hd : Disjoint R (Q.image (b * ·)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hiQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hiQ
      have dpos := Nat.pos_of_mem_divisors (hQ hd)
      have hle : b * d ≤ N % b := by
        rw [← hrSum]
        exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hi
      have := Nat.le_mul_of_pos_right b dpos
      omega
    rw [Finset.sum_union hd,
      Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left hb h),
      ← Finset.mul_sum, hrSum, hqSum]
    have := Nat.div_add_mod N b
    omega

private theorem practical_one : Practical 1 := by
  refine ⟨by decide, ?_⟩
  intro n hn h
  have : n = 1 := by omega
  subst n
  exact ⟨{1}, by simp, by simp⟩

private theorem two_times_power {p : ℕ} (hp : 0 < p) (h : p ≤ 3) (k : ℕ) :
    Practical (2 * p ^ k) := by
  induction k with
  | zero => simpa using practical_mul practical_one (b := 2) (by decide) (by decide)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hpow : 0 < p ^ k := pow_pos hp _
    exact practical_mul ih hp (by omega)

private theorem practical_square {x : ℕ} (h : Practical (2 * x)) :
    Practical (2 * x ^ 2) := by
  have hpos := h.1
  have hp := practical_mul h (b := x) (by omega) (by omega)
  convert hp using 1
  ring

private theorem practical_cube {x : ℕ} (h : Practical (2 * x)) :
    Practical (2 * x ^ 3) := by
  have hpos := h.1
  have hp := practical_mul (practical_square h) (b := x) (by omega) (by nlinarith)
  convert hp using 1
  ring

/-- For `y = 1 (mod 3)`, the two cyclotomic factors in a tripling
are `y²-y+1` and `y²+y+1`. The second supplies one reserved factor
of three. Both remaining multipliers fit the practical divisor. -/
private theorem practical_triple_step (k y : ℕ) (hy : 1 < y) (hy3 : y % 3 = 1)
    (hp : Practical (2 * 3 ^ (k + 1) * (y ^ 2 - 1))) :
    Practical (2 * 3 ^ k * ((y ^ 3) ^ 2 - 1)) := by
  obtain ⟨u, hu⟩ : ∃ u, y = 3 * u + 1 := ⟨y / 3, by omega⟩
  let A := 9 * u ^ 2 + 3 * u + 1
  let B := 3 * u ^ 2 + 3 * u + 1
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hbase : y ^ 2 - 1 = 9 * u ^ 2 + 6 * u := by
    have : y ^ 2 = 9 * u ^ 2 + 6 * u + 1 := by rw [hu]; ring
    omega
  have hfactor : 3 * (y ^ 2 - 1) * A * B = (y ^ 3) ^ 2 - 1 := by
    have : 3 * (y ^ 2 - 1) * A * B + 1 = (y ^ 3) ^ 2 := by
      rw [hbase, hu]
      dsimp [A, B]
      ring
    omega
  let M := 2 * 3 ^ (k + 1) * (y ^ 2 - 1)
  have hM : y ^ 2 - 1 ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hMA : M ≤ M * A := Nat.le_mul_of_pos_right _ hA
  have hs := practical_mul hp hA (by change A ≤ M + 1; rw [hbase] at hM; dsimp [A]; omega)
  have ht := practical_mul hs hB (by change B ≤ M * A + 1; rw [hbase] at hM; dsimp [B]; omega)
  convert ht using 1
  rw [← hfactor, pow_succ 3 k]
  ring

private theorem previous_from_practical (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2 * n) → ((n : ℚ) + 1) / n ∈ S)
    {x : ℕ} (hx : 1 < x) (hp : Practical (2 * (x - 1))) :
    (x : ℚ) / ((x : ℚ) - 1) ∈ S := by
  simpa [Nat.cast_sub (show 1 ≤ x by omega)] using allowed (x - 1) hp

private theorem square_factor_rat {x : ℚ} (hx : 1 < x) :
    x / (x - 1) = (x + 1) / x * (x ^ 2 / (x ^ 2 - 1)) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- In any submonoid containing the allowed factors and the odd square
cases, generation of `2a/(2a-1)` implies generation of `a/(a-1)`. -/
theorem descend_double (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2 * n) → ((n : ℚ) + 1) / n ∈ S)
    (squares : ∀ t : ℕ, 1 < t → Odd t →
      (((t ^ 2 : ℕ) : ℚ) + 1) / (t ^ 2 : ℕ) ∈ S)
    {a : ℕ} (ha : 1 < a) (h : ((2 * a : ℕ) : ℚ) / (((2 * a : ℕ) : ℚ) - 1) ∈ S) :
    (a : ℚ) / ((a : ℚ) - 1) ∈ S := by
  let step (n : ℕ) := ((n : ℚ) + 1) / n
  let previous (x : ℕ) := (x : ℚ) / ((x : ℚ) - 1)
  have square_factor {x : ℕ} (hx : 1 < x) :
      previous x = step x * previous (x ^ 2) := by
    simpa [previous, step] using (square_factor_rat (x := (x : ℚ)) (by exact_mod_cast hx))
  have previous_succ (n : ℕ) : previous (n + 1) = step n := by simp [step, previous]
  -- Each squaring spends one reserved factor of two on the new factor x + 1.
  have odd_ladder (k x : ℕ) (hx : 1 < x) (ho : Odd x)
      (hp : Practical (2 * 2 ^ k * (x - 1))) (hg : step x ∈ S) :
      previous x ∈ S := by
    induction k generalizing x with
    | zero => exact previous_from_practical S allowed hx (by simpa using hp)
    | succ k ih =>
      obtain ⟨v, hv⟩ := ho
      have hsub : x - 1 + 1 = x := by omega
      have hsq : x ^ 2 - 1 + 1 = x ^ 2 := Nat.sub_add_cancel (by nlinarith)
      have hp2 : Practical (2 * 2 ^ k * (x ^ 2 - 1)) := by
        have hk : 0 < 2 ^ (k + 1) := by positivity
        have hbase : x - 1 ≤ 2 * 2 ^ (k + 1) * (x - 1) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have hc := practical_mul hp (b := v + 1) (by omega) (by omega)
        convert hc using 1
        have hi : x ^ 2 - 1 = (x - 1) * (2 * (v + 1)) := by
          nlinarith [congrArg (fun z : ℕ => z * (x - 1)) hv]
        rw [hi, pow_succ 2 k]
        ring
      rw [square_factor hx]
      exact S.mul_mem hg (ih (x ^ 2) (by nlinarith) ((show Odd x from ⟨v, hv⟩).pow)
        hp2 (squares x hx ⟨v, hv⟩))
  have odd_previous {x : ℕ} (hx : 1 < x) (ho : Odd x)
      (hg : step x ∈ S) : previous x ∈ S := by
    have bound := x.lt_two_pow_self
    exact odd_ladder x x hx ho
      (practical_mul (two_times_power (p := 2) (by decide) (by decide) x)
        (by omega) (by omega)) hg
  have hprev : 2 * a - 1 + 1 = 2 * a := by omega
  have hodd : Odd (2 * a - 1) := ⟨a - 1, by omega⟩
  have hs : step (2 * a - 1) ∈ S := by rwa [← previous_succ, hprev]
  have hmid := odd_previous (by omega : 1 < 2 * a - 1) hodd hs
  have heq : previous a = previous (2 * a) * previous (2 * a - 1) := by
    have hcast : ((2 * a - 1 : ℕ) : ℚ) = 2 * (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * a)]
      push_cast
      ring
    have hq : (1 : ℚ) < a := by exact_mod_cast ha
    simp only [previous, hcast, Nat.cast_mul, Nat.cast_ofNat]
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (by linarith)
      (mul_ne_zero (by linarith) (by linarith))).2
    ring
  change previous a ∈ S
  rw [heq]
  exact S.mul_mem h hmid

/-- If `2x` is practical and `3 ∤ x`, the ratio `x/(x-1)` belongs to
every submonoid containing the allowed generators. -/
theorem previous_of_three_free (S : Submonoid ℚ)
    (allowed : ∀ n : ℕ, Practical (2 * n) → ((n : ℚ) + 1) / n ∈ S)
    {x : ℕ} (hx : 1 < x) (h3 : ¬ 3 ∣ x) (hp : Practical (2 * x)) :
    (x : ℚ) / ((x : ℚ) - 1) ∈ S := by
  let step (n : ℕ) := ((n : ℚ) + 1) / n
  let previous (x : ℕ) := (x : ℚ) / ((x : ℚ) - 1)
  have square_factor {x : ℕ} (hx : 1 < x) :
      previous x = step x * previous (x ^ 2) := by
    simpa [previous, step] using (square_factor_rat (x := (x : ℚ)) (by exact_mod_cast hx))
  have cube_factor {z : ℕ} (hz : 1 < z) :
      previous z = step z * step (z * (z + 1)) * previous (z ^ 3) := by
    have hq : (1 : ℚ) < z := by exact_mod_cast hz
    have hq3 : (1 : ℚ) < (z : ℚ) ^ 3 := one_lt_pow₀ hq (by decide)
    simp only [previous, step, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [div_mul_div_comm, div_mul_div_comm]
    apply (div_eq_div_iff (by linarith) (mul_ne_zero (by positivity) (by linarith))).2
    ring
  -- Tripling spends one reserved factor of three at each stage.
  have triple_ladder (k y : ℕ) (hy : 1 < y) (hy3 : y % 3 = 1)
      (hpr : Practical (2 * y)) (hp : Practical (2 * 3 ^ k * (y ^ 2 - 1))) :
      previous (y ^ 2) ∈ S := by
    induction k generalizing y with
    | zero => exact previous_from_practical S allowed (by nlinarith) (by simpa using hp)
    | succ k ih =>
      have hnext3 : y ^ 3 % 3 = 1 := by rw [Nat.pow_mod, hy3]
      have hnext := ih (y ^ 3) (one_lt_pow₀ hy (by decide)) hnext3
        (practical_cube hpr) (practical_triple_step k y hy hy3 hp)
      have hsq := practical_square hpr
      have hsq' : Practical (2 * (y ^ 2 * (y ^ 2 + 1))) := by
        rw [← mul_assoc]
        exact practical_mul hsq (by positivity) (by omega)
      rw [cube_factor (by nlinarith : 1 < y ^ 2)]
      apply S.mul_mem (S.mul_mem (allowed _ hsq) (allowed _ hsq'))
      convert hnext using 2
      ring
  let y := x ^ 2
  have hy : 1 < y := one_lt_pow₀ hx (by decide)
  have hy3 : y % 3 = 1 := by
    change x ^ 2 % 3 = 1
    rw [Nat.pow_mod]
    have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hx3 with h | h <;> rw [h]
  let k := y ^ 2
  have hbig : k < 3 ^ k := Nat.lt_pow_self (by decide)
  have hstart : Practical (2 * 3 ^ k * (y ^ 2 - 1)) :=
    practical_mul (two_times_power (p := 3) (by decide) (by decide) k)
      (Nat.sub_pos_of_lt (one_lt_pow₀ hy (by decide)))
      (by change k - 1 ≤ 2 * 3 ^ k + 1; omega)
  have htail := triple_ladder k y hy hy3 (practical_square hp) hstart
  change previous x ∈ S
  rw [square_factor hx]
  apply S.mul_mem (allowed _ hp)
  change previous y ∈ S
  rw [square_factor hy]
  exact S.mul_mem (allowed _ (practical_square hp)) htail

theorem main : H1 → H2 → type_of% @OMA.S_mo_477262.main := by
  intro h1 h2
  let step (n : ℕ) := ((n : ℚ) + 1) / n
  let previous (x : ℕ) := (x : ℚ) / ((x : ℚ) - 1)
  let S : Submonoid ℚ := {
    carrier := fun r => ∃ l : List ℕ, (∀ n ∈ l, 0 < n ∧ Practical (2 * n)) ∧
      (l.map step).prod = r
    one_mem' := ⟨[], by simp, by simp⟩
    mul_mem' := by
      intro r s hr hs
      obtain ⟨l, hl, rfl⟩ := hr
      obtain ⟨j, hj, rfl⟩ := hs
      refine ⟨l ++ j, ?_, by simp⟩
      intro n hn
      exact (List.mem_append.mp hn).elim (hl n) (hj n) }
  have allowed (n : ℕ) (hn : Practical (2 * n)) : step n ∈ S := by
    have hpos := hn.1
    exact ⟨[n], by simpa using And.intro (show 0 < n by omega) hn, by simp⟩
  have previous_succ (n : ℕ) : previous (n + 1) = step n := by simp [step, previous]
  have climb {a : ℕ} (ha : 1 < a) (d : ℕ)
      (h : previous (2 ^ d * a) ∈ S) : previous a ∈ S := by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      apply ih
      have hpos : 0 < 2 ^ d := by positivity
      apply descend_double S allowed h1 (lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ hpos))
      simpa only [pow_succ', mul_assoc] using h
  have all_steps (n : ℕ) (hn : 0 < n) :
      step n ∈ S := by
    let a := n + 1
    have ha : 1 < a := by dsimp [a]; omega
    obtain ⟨j, m, hm, haj⟩ := Nat.exists_eq_two_pow_mul_odd (show a ≠ 0 by omega)
    have hm0 : 0 < m := by obtain ⟨v, hv⟩ := hm; omega
    let d := m + 1
    let k := d + j
    have hmk : m ≤ k := by dsimp [k, d]; omega
    have hmd : m ≤ 2 ^ k := hmk.trans k.lt_two_pow_self.le
    have hx : 2 ^ d * a = 2 ^ k * m := by rw [haj, ← mul_assoc, ← pow_add]
    have hlarge : 1 < 2 ^ k * m := by
      rw [← hx]
      exact lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ (by positivity))
    rw [← previous_succ]
    apply climb ha d
    rw [hx]
    by_cases h3 : 3 ∣ m
    · exact h2 m k hm h3 hmk
    · apply previous_of_three_free S allowed hlarge
      · intro h
        rcases Nat.prime_three.dvd_mul.mp h with hpow | hm3
        · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)
        · exact h3 hm3
      · rw [← mul_assoc]
        exact practical_mul (two_times_power (p := 2) (by decide) (by decide) k) hm0 (by omega)
  have ratio_of_steps (b : ℕ) (hb : 0 < b) (j : ℕ) : (((b + j : ℕ) : ℚ) / b) ∈ S := by
    induction j with
    | zero =>
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      exact ⟨[], by simp, by simp [hbq]⟩
    | succ j ih =>
      have hbj : 0 < b + j := by omega
      have hbjq : ((b + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hbj.ne'
      have heq : (((b + j.succ : ℕ) : ℚ) / b) =
          step (b + j) * (((b + j : ℕ) : ℚ) / b) := by
        dsimp only [step]
        rw [div_mul_div_comm]
        push_cast at hbjq ⊢
        field_simp
        ring
      exact heq ▸ S.mul_mem (all_steps _ hbj) ih
  intro r hr
  have hnum := Rat.num_pos.mpr (lt_trans (by norm_num : (0 : ℚ) < 1) hr)
  have hd := r.den_pos
  have he : ((r.num.toNat : ℕ) : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    exact r.num_div_den
  have hden : (0 : ℚ) < r.den := by exact_mod_cast hd
  have hlt : r.den < r.num.toNat := by
    have hq := (lt_div_iff₀ hden).mp (he.symm ▸ hr)
    exact_mod_cast (show (r.den : ℚ) < (r.num.toNat : ℚ) by simpa using hq)
  change r ∈ S
  rw [← he]
  have hsum : r.den + (r.num.toNat - r.den) = r.num.toNat := by omega
  simpa only [hsum] using ratio_of_steps r.den hd (r.num.toNat - r.den)

end

end OMA.R_mo_477262_R1
