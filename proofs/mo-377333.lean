import OMAStatements.S_mo_377333

open OMA.S_mo_377333

lemma e_add (N : ℕ) (x y : ℤ) : e N (x + y) = e N x * e N y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero (N : ℕ) : e N 0 = 1 := by
  simp [e]

lemma e_mul_N (N : ℕ) (hN : N ≠ 0) (m : ℤ) : e N ((N : ℤ) * m) = 1 := by
  unfold e
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) = m * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma e_period (N : ℕ) (hN : N ≠ 0) (x m : ℤ) : e N (x + (N : ℤ) * m) = e N x := by
  rw [e_add, e_mul_N N hN, mul_one]

lemma e_scale (N k : ℕ) (hN : N ≠ 0) (hk : k ≠ 0) (x : ℤ) : e (N * k) ((k : ℤ) * x) = e N x := by
  unfold e
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  congr 1
  push_cast
  field_simp

lemma e_nsmul (N : ℕ) (t : ℤ) (y : ℕ) : e N (t * y) = (e N t) ^ y := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sum_range_mul' (f : ℕ → ℂ) (A B : ℕ) :
    ∑ c ∈ Finset.range (A * B), f c = ∑ y ∈ Finset.range B, ∑ x ∈ Finset.range A, f (A * y + x) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma geom_e (p : ℕ) (hp : p.Prime) (t : ℤ) :
    ∑ y ∈ Finset.range p, e p (t * y) = if (p : ℤ) ∣ t then (p : ℂ) else 0 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    have : ∀ y ∈ Finset.range p, e p ((p : ℤ) * s * (y : ℕ)) = 1 := by
      intro y _
      have := e_mul_N p hp0 (s * y)
      rw [← mul_assoc] at this
      exact this
    rw [Finset.sum_congr rfl this]
    simp
  · have hz : e p t ≠ 1 := by
      intro h1
      unfold e at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply h
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
      field_simp at hn
      exact ⟨n, by exact_mod_cast hn⟩
    have hpow : (e p t) ^ p = 1 := by
      have := e_nsmul p t p
      rw [← this]
      have h2 := e_mul_N p hp0 t
      rw [mul_comm] at h2
      exact h2
    have : ∀ y ∈ Finset.range p, e p (t * y) = (e p t) ^ y := fun y _ => e_nsmul p t y
    rw [Finset.sum_congr rfl this, geom_sum_eq hz, hpow]
    simp

lemma shift_one (N : ℕ) (hN : N ≠ 0) (g : ℤ → ℂ) (hg : ∀ x, g (x + N) = g x) :
    ∑ c ∈ Finset.range N, g ((c : ℤ) + 1) = ∑ c ∈ Finset.range N, g c := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h1 := Finset.sum_range_succ' (fun c : ℕ => g (c : ℤ)) (M.succ)
  have h2 := Finset.sum_range_succ (fun c : ℕ => g (c : ℤ)) (M.succ)
  have h3 := hg 0
  push_cast at h1 h2 h3 ⊢
  simp only [zero_add] at h3
  linear_combination (-1) * h1 + h2 + h3

lemma shift_all (N : ℕ) (hN : N ≠ 0) (g : ℤ → ℂ) (hg : ∀ x, g (x + N) = g x) (h : ℤ) :
    ∑ c ∈ Finset.range N, g ((c : ℤ) + h) = ∑ c ∈ Finset.range N, g c := by
  have step : ∀ k : ℤ, ∑ c ∈ Finset.range N, g ((c : ℤ) + (k + 1)) =
      ∑ c ∈ Finset.range N, g ((c : ℤ) + k) := by
    intro k
    have := shift_one N hN (fun x => g (x + k)) (fun x => by
      show g (x + N + k) = g (x + k)
      rw [show x + (N : ℤ) + k = (x + k) + N by ring]; exact hg _)
    rw [← this]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ring
  induction h using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step]; apply Finset.sum_congr rfl; intro c _; congr 1; ring


lemma gs_step (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a)) :
    ∑ c ∈ Finset.range (p ^ (k + 2)), e (p ^ (k + 2)) (a * (c : ℤ) ^ 2) =
      (p : ℂ) * ∑ c ∈ Finset.range (p ^ k), e (p ^ k) (a * (c : ℤ) ^ 2) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hM : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp0
  have hN : p ^ (k + 2) ≠ 0 := pow_ne_zero _ hp0
  have e1 : p ^ (k + 2) = p ^ (k + 1) * p := pow_succ _ _
  have e2 : p ^ (k + 1) = p * p ^ k := pow_succ' _ _
  have e3 : p ^ (k + 2) = p * p ^ (k + 1) := pow_succ' _ _
  have key : ∀ x : ℕ, ∑ y ∈ Finset.range p, e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + x : ℕ) : ℤ) ^ 2) =
      e (p ^ (k + 2)) (a * (x : ℤ) ^ 2) * (if (p : ℤ) ∣ 2 * a * x then (p : ℂ) else 0) := by
    intro x
    have term : ∀ y ∈ Finset.range p, e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + x : ℕ) : ℤ) ^ 2) =
        e (p ^ (k + 2)) (a * (x : ℤ) ^ 2) * e p (2 * a * x * y) := by
      intro y _
      have h1 : a * ((p ^ (k + 1) * y + x : ℕ) : ℤ) ^ 2 =
          (a * (x : ℤ) ^ 2 + ((p ^ (k + 1) : ℕ) : ℤ) * (2 * a * x * y)) +
            ((p ^ (k + 2) : ℕ) : ℤ) * (a * (p : ℤ) ^ k * (y : ℤ) ^ 2) := by
        push_cast
        ring
      rw [h1, e_period _ hN, e_add]
      congr 1
      have := e_scale p (p ^ (k + 1)) hp0 hM (2 * a * x * y)
      rw [← e3] at this
      exact this
    rw [Finset.sum_congr rfl term, ← Finset.mul_sum, geom_e p hp]
  have hdiv : ∀ (w r : ℕ), r < p → (p : ℤ) ∣ 2 * a * ((p * w + r : ℕ) : ℤ) → r = 0 := by
    intro w r hr hd
    push_cast at hd
    rcases hpp.dvd_or_dvd hd with h | h
    · rcases hpp.dvd_or_dvd h with h | h
      · exfalso
        have h2' : p ∣ 2 := by exact_mod_cast h
        have := Nat.le_of_dvd (by norm_num) h2'
        have := hp.two_le
        omega
      · exact absurd h ha
    · have h' : (p : ℤ) ∣ (r : ℤ) := by
        have : (p : ℤ) ∣ (p : ℤ) * w := dvd_mul_right _ _
        have := dvd_sub h this
        simpa using this
      have : p ∣ r := by exact_mod_cast h'
      exact Nat.eq_zero_of_dvd_of_lt this hr
  have h0 := sum_range_mul' (fun c => e (p ^ (k + 2)) (a * (c : ℤ) ^ 2)) (p ^ (k + 1)) p
  rw [← e1] at h0
  rw [h0]
  have h2 : ∀ y : ℕ, ∑ x ∈ Finset.range (p ^ (k + 1)), e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + x : ℕ) : ℤ) ^ 2) =
      ∑ w ∈ Finset.range (p ^ k), ∑ r ∈ Finset.range p,
        e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + (p * w + r) : ℕ) : ℤ) ^ 2) := by
    intro y
    have := sum_range_mul' (fun x => e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + x : ℕ) : ℤ) ^ 2)) p (p ^ k)
    rw [← e2] at this
    exact this
  simp only [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ w ∈ Finset.range (p ^ k), ∑ y ∈ Finset.range p, ∑ r ∈ Finset.range p,
        e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + (p * w + r) : ℕ) : ℤ) ^ 2) =
      (p : ℂ) * e (p ^ k) (a * (w : ℤ) ^ 2) := by
    intro w _
    rw [Finset.sum_comm]
    have h4 : ∀ r ∈ Finset.range p, ∑ y ∈ Finset.range p,
        e (p ^ (k + 2)) (a * ((p ^ (k + 1) * y + (p * w + r) : ℕ) : ℤ) ^ 2) =
        e (p ^ (k + 2)) (a * ((p * w + r : ℕ) : ℤ) ^ 2) *
          (if (p : ℤ) ∣ 2 * a * ((p * w + r : ℕ) : ℤ) then (p : ℂ) else 0) :=
      fun r _ => key (p * w + r)
    rw [Finset.sum_congr rfl h4, Finset.sum_eq_single 0]
    · have hd : (p : ℤ) ∣ 2 * a * ((p * w + 0 : ℕ) : ℤ) := by
        push_cast
        exact Dvd.dvd.mul_left (by simp) _
      rw [if_pos hd, mul_comm]
      congr 1
      have := e_scale (p ^ k) (p ^ 2) (pow_ne_zero _ hp0) (pow_ne_zero _ hp0) (a * (w : ℤ) ^ 2)
      rw [← pow_add] at this
      have eq : a * ((p * w + 0 : ℕ) : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) * (a * (w : ℤ) ^ 2) := by
        push_cast
        ring
      rw [eq]
      exact this
    · intro r hr hr0
      rw [if_neg, mul_zero]
      intro hd
      exact hr0 (hdiv w r (Finset.mem_range.mp hr) hd)
    · intro h
      exact absurd (Finset.mem_range.mpr hp.pos) h
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]

lemma gs_even (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a)) (m : ℕ) :
    ∑ c ∈ Finset.range (p ^ (2 * m)), e (p ^ (2 * m)) (a * (c : ℤ) ^ 2) = (p : ℂ) ^ m := by
  induction m with
  | zero => simp [e]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, gs_step p _ hp hp2 a ha, ih, pow_succ]
    ring

lemma gs_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a)) (m : ℕ) :
    ∑ c ∈ Finset.range (p ^ (2 * m + 1)), e (p ^ (2 * m + 1)) (a * (c : ℤ) ^ 2) =
      (p : ℂ) ^ m * ∑ c ∈ Finset.range p, e p (a * (c : ℤ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, gs_step p _ hp hp2 a ha, ih, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_377333.main := by
  intro p n a2 a1 a0 h hp hp2 ha hn hdvd
  obtain ⟨s, hs⟩ := hdvd
  have hN : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have step1 : ∀ c : ℕ, e (p ^ n) (a2 * (c : ℤ) ^ 2 + a1 * c + a0) =
      e (p ^ n) (a0 - a2 * h ^ 2) * e (p ^ n) (a2 * ((c : ℤ) + h) ^ 2) := by
    intro c
    have : a2 * (c : ℤ) ^ 2 + a1 * c + a0 =
        (a2 * ((c : ℤ) + h) ^ 2 + (a0 - a2 * h ^ 2)) + ((p ^ n : ℕ) : ℤ) * (s * c) := by
      push_cast
      linear_combination (c : ℤ) * hs
    rw [this, e_period _ hN, e_add, mul_comm]
  have hper : ∀ x : ℤ, (fun x : ℤ => e (p ^ n) (a2 * x ^ 2)) (x + ((p ^ n : ℕ) : ℤ)) =
      (fun x : ℤ => e (p ^ n) (a2 * x ^ 2)) x := by
    intro x
    show e (p ^ n) (a2 * (x + ((p ^ n : ℕ) : ℤ)) ^ 2) = e (p ^ n) (a2 * x ^ 2)
    have : a2 * (x + ((p ^ n : ℕ) : ℤ)) ^ 2 =
        a2 * x ^ 2 + ((p ^ n : ℕ) : ℤ) * (a2 * (2 * x + ((p ^ n : ℕ) : ℤ))) := by ring
    rw [this, e_period _ hN]
  have hshift : ∑ c ∈ Finset.range (p ^ n), e (p ^ n) (a2 * ((c : ℤ) + h) ^ 2) =
      ∑ c ∈ Finset.range (p ^ n), e (p ^ n) (a2 * (c : ℤ) ^ 2) :=
    shift_all (p ^ n) hN (fun x : ℤ => e (p ^ n) (a2 * x ^ 2)) hper h
  rw [Finset.sum_congr rfl (fun c _ => step1 c), ← Finset.mul_sum, hshift]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), show 2 * m / 2 = m by omega, gs_even p hp hp2 a2 ha m]
    ring
  · rw [if_neg (by simp), show (2 * m + 1) / 2 = m by omega,
      gs_odd p hp hp2 a2 ha m]
    ring
