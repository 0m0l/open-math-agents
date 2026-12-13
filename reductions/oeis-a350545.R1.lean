import OMAStatements.S_oeis_a350545

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def cfDP (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i + 1 => (OMA.S_oeis_a350545.cfState k i).2

private def cfP (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let pq := cfP k i
    let s := OMA.S_oeis_a350545.cfState k i
    let a0 := (Nat.sqrt k + s.1) / s.2
    (pq.2, a0 * pq.2 + pq.1)

private def cfQ (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 =>
    let pq := cfQ k i
    let s := OMA.S_oeis_a350545.cfState k i
    let a0 := (Nat.sqrt k + s.1) / s.2
    (pq.2, a0 * pq.2 + pq.1)

private lemma not_isSquare_bounds {k : ℕ} (hnsq : ¬ IsSquare k) :
    2 ≤ k ∧ 1 ≤ Nat.sqrt k ∧
      Nat.sqrt k * Nat.sqrt k < k ∧
      k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
  have hk0 : k ≠ 0 := by intro rfl; exact hnsq ⟨0, rfl⟩
  have hk1 : k ≠ 1 := by intro rfl; exact hnsq ⟨1, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hle : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hne : Nat.sqrt k * Nat.sqrt k ≠ k := by
    intro heq; exact hnsq ⟨Nat.sqrt k, heq.symm⟩
  have hlt_succ : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hs1 : 1 ≤ Nat.sqrt k := by
    by_contra hs0
    have hz : Nat.sqrt k = 0 := by omega
    rw [hz] at hlt_succ
    omega
  exact ⟨hk2, hs1, lt_of_le_of_ne hle hne, hlt_succ⟩

private lemma cf_lagrange_inv {k : ℕ} (hnsq : ¬ IsSquare k) :
    ∀ i : ℕ,
      0 < (OMA.S_oeis_a350545.cfState k i).2 ∧
      (OMA.S_oeis_a350545.cfState k i).1 ≤ Nat.sqrt k ∧
      (OMA.S_oeis_a350545.cfState k i).2 ≤ Nat.sqrt k + (OMA.S_oeis_a350545.cfState k i).1 ∧
      (OMA.S_oeis_a350545.cfState k i).2 * cfDP k i =
        k - (OMA.S_oeis_a350545.cfState k i).1 * (OMA.S_oeis_a350545.cfState k i).1 ∧
      ((cfP k i).2 : ℤ) ^ 2 - (k : ℤ) * ((cfQ k i).2 : ℤ) ^ 2 =
        (-1 : ℤ) ^ i * ((OMA.S_oeis_a350545.cfState k i).2 : ℤ) ∧
      ((cfP k i).1 : ℤ) ^ 2 - (k : ℤ) * ((cfQ k i).1 : ℤ) ^ 2 =
        - ((-1 : ℤ) ^ i * (cfDP k i : ℤ)) ∧
      ((cfP k i).2 : ℤ) * ((cfP k i).1 : ℤ) -
          (k : ℤ) * ((cfQ k i).2 : ℤ) * ((cfQ k i).1 : ℤ) =
        - ((-1 : ℤ) ^ i * ((OMA.S_oeis_a350545.cfState k i).1 : ℤ)) := by
  obtain ⟨hk2, hs1, hsq_lt, hlt_succ⟩ := not_isSquare_bounds hnsq
  intro i
  induction i with
  | zero =>
    dsimp [OMA.S_oeis_a350545.cfState, cfDP, cfP, cfQ]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> ring
  | succ i ih =>
    rcases ih with ⟨hd_pos, hm_le, hd_le, hddp, hpc, hpp, hcross⟩
    set m := (OMA.S_oeis_a350545.cfState k i).1
    set d := (OMA.S_oeis_a350545.cfState k i).2
    set dp := cfDP k i
    set pp := (cfP k i).1
    set pc := (cfP k i).2
    set qp := (cfQ k i).1
    set qc := (cfQ k i).2
    set s0 := Nat.sqrt k
    set a0 := (s0 + m) / d
    set r := (s0 + m) % d
    have hdiv_mod : d * a0 + r = s0 + m := Nat.div_add_mod (s0 + m) d
    have hr_lt : r < d := Nat.mod_lt (s0 + m) hd_pos
    have hm_le_da : m ≤ d * a0 := by
      by_cases hds : d ≤ s0
      · omega
      · have ha0_pos : 1 ≤ a0 := Nat.div_pos hd_le hd_pos
        have h1 : d * 1 ≤ d * a0 := Nat.mul_le_mul_left d ha0_pos
        omega
    set m' := d * a0 - m
    have hm'_add_r : m' + r = s0 := by omega
    have hm'_le : m' ≤ s0 := by omega
    have hm2_le : m * m ≤ s0 * s0 := Nat.mul_le_mul hm_le hm_le
    have hm'2_le : m' * m' ≤ s0 * s0 := Nat.mul_le_mul hm'_le hm'_le
    have hm2_lt : m * m < k := lt_of_le_of_lt hm2_le hsq_lt
    have hm'2_lt : m' * m' < k := lt_of_le_of_lt hm'2_le hsq_lt
    have hddp_z : (d : ℤ) * (dp : ℤ) = (k : ℤ) - (m : ℤ) ^ 2 := by
      have hk_eq : k = d * dp + m * m := by omega
      have hcast : (k : ℤ) = (d : ℤ) * (dp : ℤ) + (m : ℤ) * (m : ℤ) := by exact_mod_cast hk_eq
      linarith
    have hm'_z : (m' : ℤ) = (d : ℤ) * (a0 : ℤ) - (m : ℤ) := by
      have hsum : m' + m = d * a0 := by omega
      have hcast : (m' : ℤ) + (m : ℤ) = (d : ℤ) * (a0 : ℤ) := by exact_mod_cast hsum
      linarith
    have hdvd_z : (d : ℤ) ∣ ((k : ℤ) - (m' : ℤ) * (m' : ℤ)) := by
      refine ⟨(dp : ℤ) + (2 * (m : ℤ) - (d : ℤ) * (a0 : ℤ)) * (a0 : ℤ), ?_⟩
      rw [hm'_z]
      linear_combination -hddp_z
    have hdvd_nat : d ∣ (k - m' * m') := by
      have hsub_eq : k - m' * m' + m' * m' = k := by omega
      have hcast : ((k - m' * m' : ℕ) : ℤ) = (k : ℤ) - (m' : ℤ) * (m' : ℤ) := by
        have hc : ((k - m' * m' : ℕ) : ℤ) + (m' : ℤ) * (m' : ℤ) = (k : ℤ) := by
          exact_mod_cast hsub_eq
        linarith
      rw [← hcast] at hdvd_z
      exact Int.ofNat_dvd.mp hdvd_z
    set d' := (k - m' * m') / d
    have hd'd : d' * d = k - m' * m' := Nat.div_mul_cancel hdvd_nat
    have hd'_pos : 0 < d' := by
      by_contra hd0
      have hz : d' = 0 := Nat.eq_zero_of_not_pos hd0
      rw [hz, Nat.zero_mul] at hd'd
      omega
    have hd'_le : d' ≤ s0 + m' := by
      have hlt1 : s0 + 1 ≤ m' + d := by omega
      have hfactor : (s0 + 1 - m') * (s0 + 1 + m') = (s0 + 1) * (s0 + 1) - m' * m' := by
        have hle_sm : m' ≤ s0 + 1 := by omega
        zify [hle_sm, Nat.mul_le_mul hle_sm hle_sm]
        ring
      have hle_d : s0 + 1 - m' ≤ d := by omega
      have hmul_le : (s0 + 1 - m') * (s0 + 1 + m') ≤ d * (s0 + m' + 1) := by
        have : s0 + 1 + m' = s0 + m' + 1 := by omega
        rw [this]
        exact Nat.mul_le_mul_right (s0 + m' + 1) hle_d
      have hlt_prod : d' * d < d * (s0 + m' + 1) := by omega
      rw [Nat.mul_comm d' d] at hlt_prod
      have hlt_d' : d' < s0 + m' + 1 := lt_of_mul_lt_mul_left hlt_prod (Nat.zero_le d)
      omega
    change 0 < d' ∧ m' ≤ s0 ∧ d' ≤ s0 + m' ∧ d' * d = k - m' * m' ∧
      ((a0 * pc + pp : ℕ) : ℤ) ^ 2 - (k : ℤ) * ((a0 * qc + qp : ℕ) : ℤ) ^ 2 =
        (-1 : ℤ) ^ (i + 1) * (d' : ℤ) ∧
      (pc : ℤ) ^ 2 - (k : ℤ) * (qc : ℤ) ^ 2 = - ((-1 : ℤ) ^ (i + 1) * (d : ℤ)) ∧
      ((a0 * pc + pp : ℕ) : ℤ) * (pc : ℤ) - (k : ℤ) * ((a0 * qc + qp : ℕ) : ℤ) * (qc : ℤ) =
        - ((-1 : ℤ) ^ (i + 1) * (m' : ℤ))
    refine ⟨hd'_pos, hm'_le, hd'_le, hd'd, ?_, ?_, ?_⟩
    · have hd'd_z : (d' : ℤ) * (d : ℤ) = (k : ℤ) - (m' : ℤ) ^ 2 := by
        have hk_eq : k = d' * d + m' * m' := by omega
        have hcast : (k : ℤ) = (d' : ℤ) * (d : ℤ) + (m' : ℤ) * (m' : ℤ) := by exact_mod_cast hk_eq
        linarith
      have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      apply mul_left_cancel₀ hd_ne
      push_cast
      rw [pow_succ (-1 : ℤ) i]
      have hcalc :
          (d : ℤ) * (((a0 : ℤ) * (pc : ℤ) + (pp : ℤ)) ^ 2 -
              (k : ℤ) * ((a0 : ℤ) * (qc : ℤ) + (qp : ℤ)) ^ 2) =
            (a0 : ℤ) ^ 2 * (d : ℤ) * ((pc : ℤ) ^ 2 - (k : ℤ) * (qc : ℤ) ^ 2) +
              2 * (a0 : ℤ) * (d : ℤ) * ((pc : ℤ) * (pp : ℤ) - (k : ℤ) * (qc : ℤ) * (qp : ℤ)) +
              (d : ℤ) * ((pp : ℤ) ^ 2 - (k : ℤ) * (qp : ℤ) ^ 2) := by
        ring
      rw [hcalc, hpc, hcross, hpp]
      have hcalc2 :
          (a0 : ℤ) ^ 2 * (d : ℤ) * ((-1 : ℤ) ^ i * (d : ℤ)) +
              2 * (a0 : ℤ) * (d : ℤ) * -((-1 : ℤ) ^ i * (m : ℤ)) +
              (d : ℤ) * -((-1 : ℤ) ^ i * (dp : ℤ)) =
            (-1 : ℤ) ^ i * (((d : ℤ) * (a0 : ℤ) - (m : ℤ)) ^ 2 -
              ((d : ℤ) * (dp : ℤ) + (m : ℤ) ^ 2)) := by
        ring
      rw [hcalc2, ← hm'_z]
      have hk_sum : (d : ℤ) * (dp : ℤ) + (m : ℤ) ^ 2 = (k : ℤ) := by linarith
      rw [hk_sum]
      have hsub : (m' : ℤ) ^ 2 - (k : ℤ) = - ((d' : ℤ) * (d : ℤ)) := by linarith
      rw [hsub]
      ring
    · rw [pow_succ (-1 : ℤ) i, hpc]
      ring
    · push_cast
      rw [pow_succ (-1 : ℤ) i]
      have hcalc :
          ((a0 : ℤ) * (pc : ℤ) + (pp : ℤ)) * (pc : ℤ) -
              (k : ℤ) * ((a0 : ℤ) * (qc : ℤ) + (qp : ℤ)) * (qc : ℤ) =
            (a0 : ℤ) * ((pc : ℤ) ^ 2 - (k : ℤ) * (qc : ℤ) ^ 2) +
              ((pc : ℤ) * (pp : ℤ) - (k : ℤ) * (qc : ℤ) * (qp : ℤ)) := by
        ring
      rw [hcalc, hpc, hcross]
      have : (a0 : ℤ) * ((-1 : ℤ) ^ i * (d : ℤ)) + -((-1 : ℤ) ^ i * (m : ℤ)) =
          - ((-1 : ℤ) ^ i * -1 * ((d : ℤ) * (a0 : ℤ) - (m : ℤ))) := by
        ring
      rw [this, ← hm'_z]

private lemma neg_pell_of_odd_cfState_one {k p : ℕ} (hnsq : ¬ IsSquare k)
    (hp_odd : Odd p) (hd1 : (OMA.S_oeis_a350545.cfState k p).2 = 1) :
    ∃ x y : ℕ, x ^ 2 + 1 = k * y ^ 2 := by
  obtain ⟨_, _, _, _, hpell, _, _⟩ := cf_lagrange_inv hnsq p
  rw [hd1, Odd.neg_one_pow hp_odd] at hpell
  norm_num at hpell
  refine ⟨(cfP k p).2, (cfQ k p).2, ?_⟩
  have hz : ((cfP k p).2 : ℤ) ^ 2 + 1 = (k : ℤ) * ((cfQ k p).2 : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

private lemma sq_add_one_mod4_fin : ∀ r : Fin 4, (r.val * r.val + 1) % 4 ≠ 0 := by decide
private lemma sq_mod8_odd_fin : ∀ r : Fin 8, r.val % 2 = 1 → (r.val * r.val) % 8 = 1 := by decide
private lemma sq_add_one_mod8_fin :
    ∀ r : Fin 8, (r.val * r.val + 1) % 8 = 1 ∨ (r.val * r.val + 1) % 8 = 2 ∨
      (r.val * r.val + 1) % 8 = 5 := by decide

private lemma pell_neg_one_mod8 {k x y : ℕ} (heq : x ^ 2 + 1 = k * y ^ 2) :
    k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 5 := by
  have hx4 : (x ^ 2 + 1) % 4 ≠ 0 := by
    have hlt : x % 4 < 4 := Nat.mod_lt x (by omega)
    have hm : (x ^ 2 + 1) % 4 = ((x % 4) * (x % 4) + 1) % 4 := by
      rw [sq, Nat.add_mod, Nat.mul_mod]
      omega
    rw [hm]
    exact sq_add_one_mod4_fin ⟨x % 4, hlt⟩
  have hy_odd : y % 2 = 1 := by
    by_contra hy_ev
    obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
    have hdiv4 : (k * (2 * m) ^ 2) % 4 = 0 := by
      have : k * (2 * m) ^ 2 = 4 * (k * m ^ 2) := by ring
      omega
    rw [← heq] at hdiv4
    exact hx4 hdiv4
  have hy8 : y ^ 2 % 8 = 1 := by
    have hlt : y % 8 < 8 := Nat.mod_lt y (by omega)
    have hm : y ^ 2 % 8 = ((y % 8) * (y % 8)) % 8 := by rw [sq, Nat.mul_mod]
    rw [hm]
    exact sq_mod8_odd_fin ⟨y % 8, hlt⟩ (by dsimp; omega)
  have hky8 : (k * y ^ 2) % 8 = k % 8 := by
    rw [Nat.mul_mod, hy8]
    omega
  have hx8 : (x ^ 2 + 1) % 8 = 1 ∨ (x ^ 2 + 1) % 8 = 2 ∨ (x ^ 2 + 1) % 8 = 5 := by
    have hlt : x % 8 < 8 := Nat.mod_lt x (by omega)
    have hm : (x ^ 2 + 1) % 8 = ((x % 8) * (x % 8) + 1) % 8 := by
      rw [sq, Nat.add_mod, Nat.mul_mod]
      omega
    rw [hm]
    exact sq_add_one_mod8_fin ⟨x % 8, hlt⟩
  rwa [heq, hky8] at hx8

private lemma pell_neg_one_prime_dvd {k x y r : ℕ} (heq : x ^ 2 + 1 = k * y ^ 2)
    (hr : r.Prime) (hdvd : r ∣ k) :
    r = 2 ∨ r % 4 = 1 := by
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  · right
    have hr_odd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with rfl | hodd
      · contradiction
      · exact hodd
    have hdvd_x : r ∣ (x ^ 2 + 1) := by
      rw [heq]
      exact dvd_mul_of_dvd_left hdvd (y ^ 2)
    have : Fact r.Prime := ⟨hr⟩
    have hcast : ((x ^ 2 + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) r).mpr hdvd_x
    push_cast at hcast
    have hsq : IsSquare (-1 : ZMod r) := by
      refine ⟨(x : ZMod r), ?_⟩
      have : (x : ZMod r) * (x : ZMod r) + 1 = 0 := by simpa [sq] using hcast
      linear_combination -this
    have hne3 : r % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega

private lemma period_mem_of_pos {k p : ℕ} (hp_pos : 0 < p)
    (hper : OMA.S_oeis_a350545.period k = p) :
    (OMA.S_oeis_a350545.cfState k p).2 = 1 := by
  unfold OMA.S_oeis_a350545.period at hper
  set S := {q : ℕ | 0 < q ∧ (OMA.S_oeis_a350545.cfState k q).2 = 1}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : sInf S = 0 := by rw [hemp, Nat.sInf_empty]
    omega
  have hmem := Nat.sInf_mem hne
  rw [hper] at hmem
  exact hmem.2

private lemma odd_period_mod8 {k p : ℕ} (hnsq : ¬ IsSquare k) (hp_odd : Odd p)
    (hper : OMA.S_oeis_a350545.period k = p) :
    k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 5 := by
  have hp_pos : 0 < p := by rcases hp_odd with ⟨m, rfl⟩; omega
  obtain ⟨x, y, heq⟩ := neg_pell_of_odd_cfState_one hnsq hp_odd (period_mem_of_pos hp_pos hper)
  exact pell_neg_one_mod8 heq

private lemma odd_period_prime_dvd {k p r : ℕ} (hnsq : ¬ IsSquare k) (hp_odd : Odd p)
    (hper : OMA.S_oeis_a350545.period k = p) (hr : r.Prime) (hdvd : r ∣ k) :
    r = 2 ∨ r % 4 = 1 := by
  have hp_pos : 0 < p := by rcases hp_odd with ⟨m, rfl⟩; omega
  obtain ⟨x, y, heq⟩ := neg_pell_of_odd_cfState_one hnsq hp_odd (period_mem_of_pos hp_pos hper)
  exact pell_neg_one_prime_dvd heq hr hdvd

private def isqrtGo (k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | t + 1, r => if (r + 1) * (r + 1) ≤ k then isqrtGo k t (r + 1) else r

private def isqrt29 (k : ℕ) : ℕ := isqrtGo k 29 0

private lemma isqrt29_spec_chunk (base : ℕ)
    (h : ∀ j : Fin 32,
      let k := j.val + base
      let s := isqrt29 k
      s * s ≤ k ∧ k < (s + 1) * (s + 1))
    {k : ℕ} (hlo : base ≤ k) (hhi : k < base + 32) :
    isqrt29 k = Nat.sqrt k := by
  let j : Fin 32 := ⟨k - base, by omega⟩
  have hj := h j
  have hjk : j.val + base = k := by dsimp [j]; omega
  rw [hjk] at hj
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  by_contra hne
  rcases lt_trichotomy (isqrt29 k) (Nat.sqrt k) with hlt | heq | hgt
  · have hle : isqrt29 k + 1 ≤ Nat.sqrt k := hlt
    have hm : (isqrt29 k + 1) * (isqrt29 k + 1) ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul hle hle
    omega
  · exact hne heq
  · have hle : Nat.sqrt k + 1 ≤ isqrt29 k := hgt
    have hm : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ isqrt29 k * isqrt29 k := Nat.mul_le_mul hle hle
    omega

private lemma isqrt_c0 : ∀ j : Fin 32, (let k := j.val + 0; let s := isqrt29 k; decide (s * s ≤ k ∧ k < (s + 1) * (s + 1))) = true := by decide
private lemma isqrt_c1 : ∀ j : Fin 32, (let k := j.val + 32; let s := isqrt29 k; decide (s * s ≤ k ∧ k < (s + 1) * (s + 1))) = true := by decide
private lemma isqrt_c2 : ∀ j : Fin 32, (let k := j.val + 64; let s := isqrt29 k; decide (s * s ≤ k ∧ k < (s + 1) * (s + 1))) = true := by decide

private lemma isqrt29_eq_sqrt {k : ℕ} (hk : k < 96) : isqrt29 k = Nat.sqrt k := by
  by_cases h0 : k < 32
  · exact isqrt29_spec_chunk 0 (fun j => of_decide_eq_true (isqrt_c0 j)) (Nat.zero_le k) h0
  · by_cases h1 : k < 64
    · exact isqrt29_spec_chunk 32 (fun j => of_decide_eq_true (isqrt_c1 j)) (by omega) h1
    · exact isqrt29_spec_chunk 64 (fun j => of_decide_eq_true (isqrt_c2 j)) (by omega) hk

private def cfM (s0 k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | t + 1, m, d =>
    match d * ((s0 + m) / d) - m with
    | m' =>
      match (k - m' * m') / d with
      | d' => cfM s0 k t m' d'

private def cfD (s0 k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, d => d
  | t + 1, m, d =>
    match d * ((s0 + m) / d) - m with
    | m' =>
      match (k - m' * m') / d with
      | d' => cfD s0 k t m' d'

private lemma cfMD_shift (s0 k : ℕ) :
    ∀ t a m d : ℕ,
      cfM s0 k (a + t) m d = cfM s0 k t (cfM s0 k a m d) (cfD s0 k a m d) ∧
      cfD s0 k (a + t) m d = cfD s0 k t (cfM s0 k a m d) (cfD s0 k a m d) := by
  intro t a
  induction a with
  | zero =>
    intro m d
    simp [cfM, cfD]
  | succ a ih =>
    intro m d
    rw [Nat.succ_add]
    dsimp [cfM, cfD]
    exact ih _ _

private lemma cfState_eq_cfMD (k : ℕ) :
    ∀ i : ℕ, OMA.S_oeis_a350545.cfState k i =
      (cfM (Nat.sqrt k) k i 0 1, cfD (Nat.sqrt k) k i 0 1) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hsh := cfMD_shift (Nat.sqrt k) k 1 i 0 1
    dsimp only [OMA.S_oeis_a350545.cfState]
    rw [ih]
    dsimp only [cfM, cfD] at hsh
    exact Prod.ext hsh.1.symm hsh.2.symm

private def cfDAt (k p : ℕ) : ℕ :=
  let s0 := isqrt29 k
  if p ≤ 15 then cfD s0 k p 0 1
  else
    let m15 := cfM s0 k 15 0 1
    let d15 := cfD s0 k 15 0 1
    cfD s0 k (p - 15) m15 d15

private lemma cfDAt_eq {k : ℕ} (hk : k < 96) (p : ℕ) :
    cfDAt k p = (OMA.S_oeis_a350545.cfState k p).2 := by
  rw [cfState_eq_cfMD]
  dsimp [cfDAt]
  rw [isqrt29_eq_sqrt hk]
  by_cases hp : p ≤ 15
  · rw [if_pos hp]
  · rw [if_neg hp]
    have hsh := (cfMD_shift (Nat.sqrt k) k (p - 15) 15 0 1).2
    have hsum : 15 + (p - 15) = p := by omega
    rw [hsum] at hsh
    exact hsh.symm

private def excludedBelow (p k : ℕ) : Bool :=
  let r8 := k % 8
  if !(r8 == 1 || r8 == 2 || r8 == 5) then true
  else
    let s0 := isqrt29 k
    if s0 * s0 == k then true
    else if k % 3 == 0 || k % 7 == 0 || k % 11 == 0 || k % 19 == 0 || k % 23 == 0 then true
    else cfDAt k 1 == 1 || cfDAt k p != 1

private lemma excludedBelow_sound {p k : ℕ} (hk : k < 96) (hp_gt1 : 1 < p) (hp_odd : Odd p)
    (hexc : excludedBelow p k = true) :
    ¬ (¬ IsSquare k ∧ OMA.S_oeis_a350545.period k = p) := by
  rintro ⟨hnsq, hper⟩
  unfold excludedBelow at hexc
  dsimp only at hexc
  have hmod8 := odd_period_mod8 hnsq hp_odd hper
  have hr8_false : (!(k % 8 == 1 || k % 8 == 2 || k % 8 == 5)) = false := by
    rcases hmod8 with h1 | h2 | h5
    · simp [h1]
    · simp [h2]
    · simp [h5]
  rw [hr8_false] at hexc
  dsimp at hexc
  have hsq_false : (isqrt29 k * isqrt29 k == k) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    exact hnsq ⟨isqrt29 k, heq.symm⟩
  rw [hsq_false] at hexc
  dsimp at hexc
  have hno_bad_prime : ∀ r : ℕ, r.Prime → r % 4 = 3 → k % r ≠ 0 := by
    intro r hr hr4 hmod0
    have hdvd : r ∣ k := Nat.dvd_of_mod_eq_zero hmod0
    rcases odd_period_prime_dvd hnsq hp_odd hper hr hdvd with rfl | hr1 <;> omega
  have hp3 : (k % 3 == 0) = false := beq_eq_false_iff_ne.mpr (hno_bad_prime 3 (by decide) (by decide))
  have hp7 : (k % 7 == 0) = false := beq_eq_false_iff_ne.mpr (hno_bad_prime 7 (by decide) (by decide))
  have hp11 : (k % 11 == 0) = false := beq_eq_false_iff_ne.mpr (hno_bad_prime 11 (by decide) (by decide))
  have hp19 : (k % 19 == 0) = false := beq_eq_false_iff_ne.mpr (hno_bad_prime 19 (by decide) (by decide))
  have hp23 : (k % 23 == 0) = false := beq_eq_false_iff_ne.mpr (hno_bad_prime 23 (by decide) (by decide))
  rw [hp3, hp7, hp11, hp19, hp23] at hexc
  dsimp at hexc
  rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hexc
  rcases hexc with hd1 | hdp
  · rw [cfDAt_eq hk] at hd1
    have hle1 : OMA.S_oeis_a350545.period k ≤ 1 :=
      Nat.sInf_le ⟨by omega, hd1⟩
    omega
  · rw [cfDAt_eq hk] at hdp
    exact hdp (period_mem_of_pos (by omega) hper)

private def isExactPeriod (k p : ℕ) : Bool :=
  cfDAt k p == 1 && ((List.range (p - 1)).all fun q => cfDAt k (q + 1) != 1)

private lemma period_eq_of_isExactPeriod {k p : ℕ} (hk : k < 96) (hp_pos : 0 < p)
    (hex : isExactPeriod k p = true) :
    OMA.S_oeis_a350545.period k = p := by
  unfold isExactPeriod at hex
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hex
  rcases hex with ⟨hdp, hall⟩
  rw [cfDAt_eq hk] at hdp
  unfold OMA.S_oeis_a350545.period
  set S := {q : ℕ | 0 < q ∧ (OMA.S_oeis_a350545.cfState k q).2 = 1}
  have hp_mem : p ∈ S := ⟨hp_pos, hdp⟩
  have hle : sInf S ≤ p := Nat.sInf_le hp_mem
  have hs_mem : sInf S ∈ S := Nat.sInf_mem ⟨p, hp_mem⟩
  have hs_pos : 0 < sInf S := hs_mem.1
  have hs_eq1 : (OMA.S_oeis_a350545.cfState k (sInf S)).2 = 1 := hs_mem.2
  by_contra hne
  have hq_mem : sInf S - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
  have hneq := hall (sInf S - 1) hq_mem
  have hsub : sInf S - 1 + 1 = sInf S := by omega
  rw [hsub, bne_iff_ne, cfDAt_eq hk] at hneq
  exact hneq hs_eq1

private lemma nth_prime_eq {p m : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = m) :
    Nat.nth Nat.Prime m = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma a_eq_of_witness {n p k0 : ℕ}
    (hp_nth : Nat.nth Nat.Prime (n - 1) = p)
    (hk0_nsq : ¬ IsSquare k0)
    (hk0_per : OMA.S_oeis_a350545.period k0 = p)
    (hbelow : ∀ k : ℕ, k < k0 → ¬ (¬ IsSquare k ∧ OMA.S_oeis_a350545.period k = p)) :
    OMA.S_oeis_a350545.a n = k0 := by
  unfold OMA.S_oeis_a350545.a
  rw [hp_nth]
  set S := {k : ℕ | ¬ IsSquare k ∧ OMA.S_oeis_a350545.period k = p}
  have hk0_mem : k0 ∈ S := ⟨hk0_nsq, hk0_per⟩
  have hle : sInf S ≤ k0 := Nat.sInf_le hk0_mem
  have hs_mem : sInf S ∈ S := Nat.sInf_mem ⟨k0, hk0_mem⟩
  by_contra hne
  exact hbelow (sInf S) (by omega) hs_mem

private lemma not_isSquare_of_isqrt_ne {k : ℕ} (hk : k < 96) (hne : isqrt29 k * isqrt29 k ≠ k) :
    ¬ IsSquare k := by
  rw [isqrt29_eq_sqrt hk] at hne
  rintro ⟨r, rfl⟩
  rw [Nat.sqrt_eq] at hne
  exact hne rfl

private lemma cfState_two_one : (OMA.S_oeis_a350545.cfState 2 1).2 = 1 := by
  rw [← cfDAt_eq (by omega : 2 < 96) 1]
  decide

private lemma a_one_prime : Nat.Prime (OMA.S_oeis_a350545.a 1) := by
  have hp2 : Nat.nth Nat.Prime (1 - 1) = 2 := nth_prime_eq (by decide) (by decide)
  have hper3 : OMA.S_oeis_a350545.period 3 = 2 :=
    period_eq_of_isExactPeriod (by omega) (by omega) (by decide)
  have ha1 : OMA.S_oeis_a350545.a 1 = 3 := by
    refine a_eq_of_witness hp2 (not_isSquare_of_isqrt_ne (by omega) (by decide)) hper3 ?_
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨0, rfl⟩
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨1, rfl⟩
    · rintro ⟨_, hper⟩
      have hle1 : OMA.S_oeis_a350545.period 2 ≤ 1 :=
        Nat.sInf_le ⟨by omega, cfState_two_one⟩
      omega
  rw [ha1]
  decide

private lemma exc_n2_c0 : ∀ j : Fin 32, excludedBelow 3 (j.val + 2) = true := by decide
private lemma exc_n2_c1 : ∀ j : Fin 7, excludedBelow 3 (j.val + 34) = true := by decide
private lemma exact_per_n2 : isExactPeriod 41 3 = true := by decide
private lemma a_2_prime : Nat.Prime (OMA.S_oeis_a350545.a 2) := by
  have hp : Nat.nth Nat.Prime (2 - 1) = 3 := nth_prime_eq (by decide) (by decide)
  have hper : OMA.S_oeis_a350545.period 41 = 3 :=
    period_eq_of_isExactPeriod (by omega) (by omega) exact_per_n2
  have ha : OMA.S_oeis_a350545.a 2 = 41 := by
    refine a_eq_of_witness hp (not_isSquare_of_isqrt_ne (by omega) (by decide)) hper ?_
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨0, rfl⟩
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨1, rfl⟩
    · have hexc : excludedBelow 3 k = true := by
        by_cases hb0 : k < 34
        · let j : Fin 32 := ⟨k - 2, by omega⟩
          have hv := exc_n2_c0 j
          have hj : j.val + 2 = k := by dsimp [j]; omega
          rwa [hj] at hv
        · let j : Fin 7 := ⟨k - 34, by omega⟩
          have hv := exc_n2_c1 j
          have hj : j.val + 34 = k := by dsimp [j]; omega
          rwa [hj] at hv
      exact excludedBelow_sound (by omega) (by omega) ⟨1, by omega⟩ hexc
  rw [ha]
  decide

private lemma exc_n3_c0 : ∀ j : Fin 11, excludedBelow 5 (j.val + 2) = true := by decide
private lemma exact_per_n3 : isExactPeriod 13 5 = true := by decide
private lemma a_3_prime : Nat.Prime (OMA.S_oeis_a350545.a 3) := by
  have hp : Nat.nth Nat.Prime (3 - 1) = 5 := nth_prime_eq (by decide) (by decide)
  have hper : OMA.S_oeis_a350545.period 13 = 5 :=
    period_eq_of_isExactPeriod (by omega) (by omega) exact_per_n3
  have ha : OMA.S_oeis_a350545.a 3 = 13 := by
    refine a_eq_of_witness hp (not_isSquare_of_isqrt_ne (by omega) (by decide)) hper ?_
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨0, rfl⟩
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨1, rfl⟩
    · have hexc : excludedBelow 5 k = true := by
        let j : Fin 11 := ⟨k - 2, by omega⟩
        have hv := exc_n3_c0 j
        have hj : j.val + 2 = k := by dsimp [j]; omega
        rwa [hj] at hv
      exact excludedBelow_sound (by omega) (by omega) ⟨2, by omega⟩ hexc
  rw [ha]
  decide

private lemma exc_n5_c0 : ∀ j : Fin 32, excludedBelow 11 (j.val + 2) = true := by decide
private lemma exc_n5_c1 : ∀ j : Fin 27, excludedBelow 11 (j.val + 34) = true := by decide
private lemma exact_per_n5 : isExactPeriod 61 11 = true := by decide
private lemma a_5_prime : Nat.Prime (OMA.S_oeis_a350545.a 5) := by
  have hp : Nat.nth Nat.Prime (5 - 1) = 11 := nth_prime_eq (by decide) (by decide)
  have hper : OMA.S_oeis_a350545.period 61 = 11 :=
    period_eq_of_isExactPeriod (by omega) (by omega) exact_per_n5
  have ha : OMA.S_oeis_a350545.a 5 = 61 := by
    refine a_eq_of_witness hp (not_isSquare_of_isqrt_ne (by omega) (by decide)) hper ?_
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨0, rfl⟩
    · rintro ⟨hnsq, _⟩; exact hnsq ⟨1, rfl⟩
    · have hexc : excludedBelow 11 k = true := by
        by_cases hb0 : k < 34
        · let j : Fin 32 := ⟨k - 2, by omega⟩
          have hv := exc_n5_c0 j
          have hj : j.val + 2 = k := by dsimp [j]; omega
          rwa [hj] at hv
        · let j : Fin 27 := ⟨k - 34, by omega⟩
          have hv := exc_n5_c1 j
          have hj : j.val + 34 = k := by dsimp [j]; omega
          rwa [hj] at hv
      exact excludedBelow_sound (by omega) (by omega) ⟨5, by omega⟩ hexc
  rw [ha]
  decide

private lemma small_n_le_5 {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (hne4 : n ≠ 4) :
    Nat.Prime (OMA.S_oeis_a350545.a n) := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl
  · exact a_one_prime
  · exact a_2_prime
  · exact a_3_prime
  · exact a_5_prime

private lemma nth_prime_odd_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    Odd (Nat.nth Nat.Prime (n - 1)) := by
  have hp : Nat.Prime (Nat.nth Nat.Prime (n - 1)) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq (by decide) (by decide)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma main_from_hyps
    (h1 : ∀ n : ℕ, 6 ≤ n → n ≠ 9 → ¬ 2 ∣ OMA.S_oeis_a350545.a n)
    (h2 : ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
      ¬ ∃ d : ℕ, d % 4 = 1 ∧ 1 < d ∧ d < OMA.S_oeis_a350545.a n ∧ d ∣ OMA.S_oeis_a350545.a n) :
    type_of% @OMA.S_oeis_a350545.main := by
  intro n hn1 hne4 hne9
  by_cases hle5 : n ≤ 5
  · exact small_n_le_5 hn1 hle5 hne4
  · have hn6 : 6 ≤ n := by omega
    have hnot2 : ¬ 2 ∣ OMA.S_oeis_a350545.a n := h1 n hn6 hne9
    have hnodiv : ¬ ∃ d : ℕ, d % 4 = 1 ∧ 1 < d ∧ d < OMA.S_oeis_a350545.a n ∧
        d ∣ OMA.S_oeis_a350545.a n := h2 n hn6 hne9
    have ha_ne0 : OMA.S_oeis_a350545.a n ≠ 0 := by
      intro h0
      apply hnot2
      rw [h0]
      exact dvd_zero 2
    have ha_mem : ¬ IsSquare (OMA.S_oeis_a350545.a n) ∧
        OMA.S_oeis_a350545.period (OMA.S_oeis_a350545.a n) = Nat.nth Nat.Prime (n - 1) := by
      set S := {k : ℕ | ¬ IsSquare k ∧ OMA.S_oeis_a350545.period k = Nat.nth Nat.Prime (n - 1)}
      have hdef : OMA.S_oeis_a350545.a n = sInf S := rfl
      have hne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hdef, hemp, Nat.sInf_empty] at ha_ne0
        exact ha_ne0 rfl
      rw [hdef]
      exact Nat.sInf_mem hne
    have ha_ne1 : OMA.S_oeis_a350545.a n ≠ 1 := by
      intro h1_eq
      apply ha_mem.1
      rw [h1_eq]
      exact ⟨1, rfl⟩
    set r := (OMA.S_oeis_a350545.a n).minFac
    have hr_prime : r.Prime := Nat.minFac_prime ha_ne1
    have hr_dvd : r ∣ OMA.S_oeis_a350545.a n := Nat.minFac_dvd _
    have hr_le : r ≤ OMA.S_oeis_a350545.a n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero ha_ne0) hr_dvd
    have hp_odd : Odd (Nat.nth Nat.Prime (n - 1)) := nth_prime_odd_of_ge_two (by omega)
    have hr_cases := odd_period_prime_dvd ha_mem.1 hp_odd ha_mem.2 hr_prime hr_dvd
    rcases hr_cases with hr2 | hr1mod4
    · exfalso
      apply hnot2
      rwa [← hr2]
    · by_cases hlt : r < OMA.S_oeis_a350545.a n
      · exfalso
        exact hnodiv ⟨r, hr1mod4, hr_prime.one_lt, hlt, hr_dvd⟩
      · have heq : OMA.S_oeis_a350545.a n = r := by omega
        rwa [heq]

namespace OMA.R_oeis_a350545_R1

/-- For every `n ≥ 6` with `n ≠ 9`, the minimal witness `a(n)` for continued-fraction period `prime(n)` is odd. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 → ¬ 2 ∣ OMA.S_oeis_a350545.a n

/-- For every `n ≥ 6` with `n ≠ 9`, `a(n)` has no proper divisor `d ≡ 1 (mod 4)` with `1 < d < a(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
    ¬ ∃ d : ℕ, d % 4 = 1 ∧ 1 < d ∧ d < OMA.S_oeis_a350545.a n ∧ d ∣ OMA.S_oeis_a350545.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350545.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a350545.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n hn6 hne9 hdvd2
    have hpr : Nat.Prime (OMA.S_oeis_a350545.a n) := hmain n (by omega) (by omega) hne9
    rcases (Nat.dvd_prime hpr).mp hdvd2 with h2_eq_1 | h2_eq_a
    · omega
    · have ha_ne0 : OMA.S_oeis_a350545.a n ≠ 0 := hpr.ne_zero
      have ha_mem : ¬ IsSquare (OMA.S_oeis_a350545.a n) ∧
          OMA.S_oeis_a350545.period (OMA.S_oeis_a350545.a n) = Nat.nth Nat.Prime (n - 1) := by
        set S := {k : ℕ | ¬ IsSquare k ∧ OMA.S_oeis_a350545.period k = Nat.nth Nat.Prime (n - 1)}
        have hdef : OMA.S_oeis_a350545.a n = sInf S := rfl
        have hne : S.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have h0 : OMA.S_oeis_a350545.a n = 0 := by
            rw [hdef, hemp, Nat.sInf_empty]
          exact ha_ne0 h0
        rw [hdef]
        exact Nat.sInf_mem hne
      rw [← h2_eq_a] at ha_mem
      have hper2 : OMA.S_oeis_a350545.period 2 ≤ 1 :=
        Nat.sInf_le ⟨by omega, cfState_two_one⟩
      have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_eq (by decide) (by decide)
      have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      omega
  · intro n hn6 hne9 ⟨d, _, hd1, hd_lt, hd_dvd⟩
    have hpr : Nat.Prime (OMA.S_oeis_a350545.a n) := hmain n (by omega) (by omega) hne9
    rcases (Nat.dvd_prime hpr).mp hd_dvd with rfl | rfl <;> omega

end OMA.R_oeis_a350545_R1
