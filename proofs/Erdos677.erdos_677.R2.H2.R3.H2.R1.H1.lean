import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3_H2_R1

private lemma partial_frac (k : ℕ) (hk : 0 < k) :
    ∀ x : ℚ, (∀ i ∈ Finset.range k, x + i ≠ 0) →
      ((k - 1).factorial : ℚ) / (∏ i ∈ Finset.range k, (x + i)) =
        ∑ i ∈ Finset.range k, (-1 : ℚ) ^ i * ((k - 1).choose i : ℚ) / (x + i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx
    cases k with
    | zero =>
      simp
    | succ k =>
      have hx0 : ∀ i ∈ Finset.range (k + 1), x + i ≠ 0 :=
        fun i hi => hx i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
      have hx1 : ∀ i ∈ Finset.range (k + 1), (x + 1) + i ≠ 0 := by
        intro i hi
        have h := hx (i + 1) (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
        simpa [add_assoc, add_comm, add_left_comm] using h
      have ih0 := ih (by omega) x hx0
      have ih1 := ih (by omega) (x + 1) hx1
      have htel :
          ((k + 1).factorial : ℚ) / (∏ i ∈ Finset.range (k + 2), (x + i)) =
            ((k).factorial : ℚ) / (∏ i ∈ Finset.range (k + 1), (x + i)) -
            ((k).factorial : ℚ) / (∏ i ∈ Finset.range (k + 1), ((x + 1) + i)) := by
        have hL : ∏ i ∈ Finset.range (k + 2), (x + i) =
            (∏ i ∈ Finset.range (k + 1), (x + i)) * (x + (k + 1 : ℕ)) :=
          Finset.prod_range_succ _ _
        have hR : ∏ i ∈ Finset.range (k + 2), (x + i) =
            x * ∏ i ∈ Finset.range (k + 1), ((x + 1) + i) := by
          rw [Finset.prod_range_succ']
          simp [add_assoc, add_comm, add_left_comm, mul_comm]
        have hp0 : ∏ i ∈ Finset.range (k + 1), (x + i) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 hx0
        have hp1 : ∏ i ∈ Finset.range (k + 1), ((x + 1) + i) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 hx1
        have hxk : x + ((k + 1 : ℕ) : ℚ) ≠ 0 := hx (k + 1) (Finset.mem_range.2 (by omega))
        have hx00 : x ≠ 0 := by simpa using hx 0 (Finset.mem_range.2 (by omega))
        rw [Nat.factorial_succ]
        push_cast
        rw [hL]
        have hR' : (∏ i ∈ Finset.range (k + 1), (x + i)) * (x + ((k + 1 : ℕ) : ℚ)) =
            x * ∏ i ∈ Finset.range (k + 1), ((x + 1) + i) := by
          rw [← hL, hR]
        push_cast at hR'
        field_simp [hp0, hp1, hxk, hx00]
        push_cast
        nlinarith [hR']
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      rw [htel, show k + 1 - 1 = k by omega] at *
      rw [ih0, ih1]
      rw [Finset.sum_range_succ' (f := fun i => (-1 : ℚ) ^ i * ((k + 1).choose i : ℚ) / (x + i))]
      rw [Finset.sum_range_succ' (f := fun i => (-1 : ℚ) ^ i * (k.choose i : ℚ) / (x + i))]
      rw [Finset.sum_range_succ (f := fun i => (-1 : ℚ) ^ i * (k.choose i : ℚ) / ((x + 1) + i))]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
        Nat.add_zero]
      rw [show ∑ i ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℚ) / (x + ↑(i + 1)) =
          ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (i + 1) * (k.choose (i + 1) : ℚ) / (x + ↑(i + 1)) -
             (-1 : ℚ) ^ i * (k.choose i : ℚ) / ((x + 1) + ↑i)) by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ]
        push_cast
        have hEq : (x + 1) + (i : ℚ) = x + ((i : ℚ) + 1) := by ring
        rw [hEq, pow_succ]
        ring]
      rw [Finset.sum_sub_distrib]
      have hlast : k.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [Finset.sum_range_succ (f := fun i => (-1 : ℚ) ^ i * (k.choose i : ℚ) / ((x + 1) + i))]
      simp [Finset.sum_range_succ, hlast]
      ring

private lemma lower_dvd (t k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
    k * t.choose k ∣ Finset.lcmInterval (t - k) k := by
  set L := Finset.lcmInterval (t - k) k
  have hprod : ∏ i ∈ Finset.range k, ((t - k + 1 + i : ℕ) : ℚ) =
      ((k.factorial * t.choose k : ℕ) : ℚ) := by
    have hnat : ∏ i ∈ Finset.range k, (t - k + 1 + i) = t.descFactorial k := by
      have : ∀ i ∈ Finset.range k, t - k + 1 + i = (t - (k - 1 - i)) := fun i hi => by
        have := Finset.mem_range.1 hi; omega
      rw [Finset.prod_congr rfl this]
      rw [Finset.prod_range_reflect (fun i => t - i) k]
      exact (Nat.descFactorial_eq_prod_range t k).symm
    have hchoose : t.descFactorial k = k.factorial * t.choose k := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial t k)]
    rw [← hchoose, ← hnat]
    push_cast
    rfl
  have hpf := partial_frac k hk ((t - k + 1 : ℕ) : ℚ) (fun i _ => by positivity)
  set q : ℤ := ∑ i ∈ Finset.range k,
      (-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((L / (t - k + 1 + i) : ℕ) : ℤ)
  have hq : (L : ℚ) / ((k * t.choose k : ℕ) : ℚ) = (q : ℚ) := by
    have hLhs : (L : ℚ) / ((k * t.choose k : ℕ) : ℚ) =
        (L : ℚ) * (((k - 1).factorial : ℚ) /
          ∏ i ∈ Finset.range k, (((t - k + 1 : ℕ) : ℚ) + i)) := by
      have hcast : ∏ i ∈ Finset.range k, (((t - k + 1 : ℕ) : ℚ) + i) =
          ∏ i ∈ Finset.range k, ((t - k + 1 + i : ℕ) : ℚ) := by
        refine Finset.prod_congr rfl fun i _ => ?_; push_cast; ring
      rw [hcast, hprod]
      have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
        have := Nat.mul_factorial_pred (by omega : k ≠ 0)
        exact_mod_cast this.symm
      have hfnz : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
      have hknz : (k : ℚ) ≠ 0 := by positivity
      have hcnz : (t.choose k : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hkt).ne'
      push_cast
      rw [hkf]
      field_simp [hfnz, hknz, hcnz]
    rw [hLhs, hpf, Finset.mul_sum]
    change ∑ i ∈ Finset.range k, _ =
      ((∑ i ∈ Finset.range k,
          (-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((L / (t - k + 1 + i) : ℕ) : ℤ) : ℤ) : ℚ)
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k := Finset.mem_range.1 hi
    have hmem : t - k + 1 + i ∈ Finset.Ioc (t - k) (t - k + k) := by
      simp only [Finset.mem_Ioc]; omega
    have hdvd : t - k + 1 + i ∣ L := Finset.dvd_lcm hmem
    have hdiv : (L : ℚ) / ((t - k + 1 + i : ℕ) : ℚ) = ((L / (t - k + 1 + i) : ℕ) : ℚ) := by
      have hne : ((t - k + 1 + i : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hne]
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hadd : ((t - k + 1 : ℕ) : ℚ) + (i : ℚ) = ((t - k + 1 + i : ℕ) : ℚ) := by
      push_cast; ring
    rw [hadd]
    calc (L : ℚ) * ((-1 : ℚ) ^ i * ((k - 1).choose i : ℚ) / ((t - k + 1 + i : ℕ) : ℚ))
        = (-1 : ℚ) ^ i * ((k - 1).choose i : ℚ) * ((L : ℚ) / ((t - k + 1 + i : ℕ) : ℚ)) := by
          ring
      _ = (-1 : ℚ) ^ i * ((k - 1).choose i : ℚ) * ((L / (t - k + 1 + i) : ℕ) : ℚ) := by
          rw [hdiv]
      _ = (((-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((L / (t - k + 1 + i) : ℕ) : ℤ) : ℤ) : ℚ) := by
          push_cast; rfl
  have hne : ((k * t.choose k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hk (Nat.choose_pos hkt)).ne'
  have hmul : (L : ℚ) = ((k * t.choose k : ℕ) : ℚ) * (q : ℚ) := by
    rw [← hq, mul_div_cancel₀ _ hne]
  have hmulZ : (L : ℤ) = ((k * t.choose k : ℕ) : ℤ) * q := by exact_mod_cast hmul
  exact Int.natCast_dvd_natCast.1 ⟨q, hmulZ⟩

private lemma term_dvd (t k i : ℕ) (hk : 0 < k) (hkt : k ≤ t) (hi : i < k) :
    (t - i) ∣ k * (k - 1).choose i * t.choose k := by
  refine ⟨t.choose i * (t - i - 1).choose (k - 1 - i), ?_⟩
  have hpos : 0 < i.factorial * (k - 1 - i).factorial * (t - k).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have c1 : (k - 1).choose i * i.factorial * (k - 1 - i).factorial = (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have c2 : t.choose k * k.factorial * (t - k).factorial = t.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkt
  have c3 : t.choose i * i.factorial * (t - i).factorial = t.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have c4 : (t - i - 1).choose (k - 1 - i) * (k - 1 - i).factorial * (t - k).factorial =
      (t - i - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - 1 - i ≤ t - i - 1 by omega)
    rw [show t - i - 1 - (k - 1 - i) = t - k by omega] at this
    exact this
  have kf : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
  have tf : (t - i) * (t - i - 1).factorial = (t - i).factorial :=
    Nat.mul_factorial_pred (by omega)
  calc k * (k - 1).choose i * t.choose k * (i.factorial * (k - 1 - i).factorial * (t - k).factorial)
      = k * ((k - 1).choose i * i.factorial * (k - 1 - i).factorial) *
          (t.choose k * (t - k).factorial) := by ring
    _ = (k * (k - 1).factorial) * (t.choose k * (t - k).factorial) := by rw [c1]
    _ = t.choose k * k.factorial * (t - k).factorial := by rw [kf]; ring
    _ = t.factorial := c2
    _ = t.choose i * i.factorial * (t - i).factorial := c3.symm
    _ = t.choose i * i.factorial * ((t - i) * (t - i - 1).factorial) := by rw [tf]
    _ = (t - i) * (t.choose i * i.factorial *
          ((t - i - 1).choose (k - 1 - i) * (k - 1 - i).factorial * (t - k).factorial)) := by
        rw [c4]; ring
    _ = (t - i) * (t.choose i * (t - i - 1).choose (k - 1 - i)) *
          (i.factorial * (k - 1 - i).factorial * (t - k).factorial) := by ring

private lemma upper_dvd (t k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
    Finset.lcmInterval (t - k) k ∣
      k * (Finset.range k).lcm (fun i => Nat.choose (k - 1) i) * t.choose k := by
  refine Finset.lcm_dvd fun m hm => ?_
  simp only [Finset.mem_Ioc] at hm
  set i := t - m
  have hi : i < k := by omega
  have hmi : m = t - i := by omega
  rw [hmi]
  have h1 : (t - i) ∣ k * (k - 1).choose i * t.choose k := term_dvd t k i hk hkt hi
  have h2 : (k - 1).choose i ∣ (Finset.range k).lcm (fun j => Nat.choose (k - 1) j) :=
    Finset.dvd_lcm (Finset.mem_range.2 hi)
  refine h1.trans ?_
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left k h2) (t.choose k)

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R3_H2_R1.H1 := by
  intro t k hk hkt
  have hlow := lower_dvd t k hk hkt
  have hup := upper_dvd t k hk hkt
  obtain ⟨a, ha⟩ := hlow
  refine ⟨a, ?_, ?_, by rw [ha]; ring⟩
  · by_contra h0
    push_neg at h0
    have hLpos : 0 < Finset.lcmInterval (t - k) k := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      have hne : ∀ m ∈ Finset.Ioc (t - k) (t - k + k), m ≠ 0 := fun m hm => by
        simp only [Finset.mem_Ioc] at hm; omega
      have h0mem := (Finset.lcm_eq_zero_iff (s := Finset.Ioc (t - k) (t - k + k)) (f := id)).1 hz
      obtain ⟨m, hm, hm0⟩ := h0mem
      exact hne m hm hm0
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha
    omega
  · rw [ha] at hup
    have hkc : 0 < k * t.choose k := Nat.mul_pos hk (Nat.choose_pos hkt)
    rw [show k * (Finset.range k).lcm (fun i => Nat.choose (k - 1) i) * t.choose k =
          k * t.choose k * (Finset.range k).lcm (fun i => Nat.choose (k - 1) i) by ring] at hup
    exact (Nat.mul_dvd_mul_iff_left hkc).1 hup
