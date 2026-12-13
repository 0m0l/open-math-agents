import OMAReductions.R_arxiv_2506_06463_R1

-- Step arxiv-2506.06463.R1.H1: hypothesis H1 of reduction arxiv-2506.06463.R1
-- Credit: @sonyafarmer54-art
-- H1 := ∀ n : ℕ, 2 ≤ n → ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → c * (T ^ (n ^ 2 - n) * Real.log T) ≤ (Nat.card {B : Matrix (Fin n) (Fin n) ℤ // (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ)

/-- `∑_{d ≤ D} φ(d) * ⌊D / d⌋ = ∑_{e ≤ D} e`: count pairs `d ∣ e ≤ D` both ways. -/
theorem OMA.katz_totient_sum (D : ℕ) :
    ∑ d ∈ Finset.Ioc 0 D, Nat.totient d * (D / d) = ∑ e ∈ Finset.Ioc 0 D, e := by
  have h1 : ∀ e ∈ Finset.Ioc 0 D,
      ∑ d ∈ (Finset.Ioc 0 D).filter (· ∣ e), Nat.totient d = e := by
    intro e he
    rw [Finset.mem_Ioc] at he
    have h2 : (Finset.Ioc 0 D).filter (· ∣ e) = e.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd he.1, (Nat.le_of_dvd he.1 hd).trans he.2⟩, hd⟩
    rw [h2, Nat.sum_totient]
  calc ∑ d ∈ Finset.Ioc 0 D, Nat.totient d * (D / d)
      = ∑ d ∈ Finset.Ioc 0 D, ∑ e ∈ (Finset.Ioc 0 D).filter (d ∣ ·), Nat.totient d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ = ∑ e ∈ Finset.Ioc 0 D, ∑ d ∈ (Finset.Ioc 0 D).filter (· ∣ e), Nat.totient d := by
        refine Finset.sum_comm' fun d e => ?_
        simp only [Finset.mem_filter]
        tauto
    _ = ∑ e ∈ Finset.Ioc 0 D, e := Finset.sum_congr rfl h1

theorem OMA.katz_gauss (D : ℕ) : ∑ e ∈ Finset.Ioc 0 D, (e : ℝ) = (D : ℝ) * (D + 1) / 2 := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih]
    push_cast
    ring

/-- On average `φ(d) / d` is at least `1 / 2`. -/
theorem OMA.katz_avg (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) / 2 ≤ ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d := by
  have h1 := OMA.katz_totient_sum D
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (D : ℝ) * (((D : ℝ) + 1) / 2) ≤
      (D : ℝ) * ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d := by
    have h3 : (D : ℝ) * (((D : ℝ) + 1) / 2) =
        ∑ d ∈ Finset.Ioc 0 D, ((Nat.totient d * (D / d) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, h1, Nat.cast_sum, OMA.katz_gauss]
      ring
    rw [h3, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have h4 : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := Nat.cast_div_le
    rw [Nat.cast_mul]
    calc (Nat.totient d : ℝ) * ((D / d : ℕ) : ℝ)
        ≤ (Nat.totient d : ℝ) * ((D : ℝ) / d) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = (D : ℝ) * ((Nat.totient d : ℝ) / d) := by ring
  exact le_of_mul_le_mul_left h2 hDpos

/-- `∑_{d ≤ D} φ(d) / d ^ 2 ≥ (log D) / 2`, by Abel summation from `katz_avg`. -/
theorem OMA.katz_density (D : ℕ) (hD : 1 ≤ D) :
    Real.log D / 2 ≤ ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
  have key : ∀ D : ℕ, 1 ≤ D →
      (∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d) / D + Real.log D / 2 ≤
        ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
    intro D hD
    induction D, hD using Nat.le_induction with
    | base =>
      rw [show Finset.Ioc 0 1 = {1} by decide]
      simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), Finset.sum_Ioc_succ_top (Nat.zero_le n)]
      have hA := OMA.katz_avg n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
        rw [← Real.log_div hn1.ne' hnpos.ne']
        have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
        have e : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by
          push_cast
          field_simp
          ring
        linarith
      have h5 : (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / ((n + 1 : ℕ) : ℝ) + 1 / (2 * n) ≤
          (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / n := by
        rw [div_add_div _ _ hn1.ne' (by positivity), div_le_div_iff₀ (by positivity) hnpos]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hA hnpos.le, mul_pos hnpos hnpos]
      have h6 : (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d +
            (Nat.totient (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
          (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / ((n + 1 : ℕ) : ℝ) +
            (Nat.totient (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        field_simp
      have h8 : 1 / (2 * (n : ℝ)) = (1 / n) / 2 := by ring
      rw [h6]
      linarith
  have h := key D hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h9 : 0 ≤ (∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d) / D := by positivity
  linarith

/-- A matrix whose lower-right block is strictly diagonally dominant determines the
direction `a / d` of a kernel vector `(-d, a)`. -/
theorem OMA.katz_unique (k M : ℕ) (hk : 1 ≤ k) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hoff : ∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |B r j.succ| ≤ (M : ℤ))
    (hdiag : ∀ j : Fin k, (k : ℤ) * M - M < B j.succ j.succ)
    (d d' : ℕ) (a a' : Fin k → ℕ)
    (h1 : ∀ r, (d : ℤ) * B r 0 = ∑ j : Fin k, (a j : ℤ) * B r j.succ)
    (h2 : ∀ r, (d' : ℤ) * B r 0 = ∑ j : Fin k, (a' j : ℤ) * B r j.succ) :
    ∀ j, (d' : ℤ) * a j = d * a' j := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin k) (Fin k) ℤ, ∀ i j, N i j = B i.succ j.succ :=
    ⟨Matrix.of (fun i j => B i.succ j.succ), fun _ _ => rfl⟩
  have hdet : N.det ≠ 0 := by
    intro h0
    have hreal : (N.map (fun x : ℤ => (x : ℝ))).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro i
      simp only [Matrix.map_apply, hN, Real.norm_eq_abs]
      have hd := hdiag i
      have hsum : ∑ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)| ≤
          ((k - 1 : ℕ) : ℝ) * M := by
        have h3 : ∀ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)| ≤ (M : ℝ) := by
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have := hoff i.succ j (fun h => hji (Fin.succ_injective _ h))
          exact_mod_cast this
        have h4 := Finset.sum_le_card_nsmul _ _ _ h3
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h4
        exact h4
      have hd' : ((k - 1 : ℕ) : ℝ) * M < ((B i.succ i.succ : ℤ) : ℝ) := by
        have h5 : (k : ℝ) * M - M < ((B i.succ i.succ : ℤ) : ℝ) := by exact_mod_cast hd
        rw [Nat.cast_sub hk]
        push_cast
        linarith
      calc ∑ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)|
          ≤ ((k - 1 : ℕ) : ℝ) * M := hsum
        _ < ((B i.succ i.succ : ℤ) : ℝ) := hd'
        _ ≤ |((B i.succ i.succ : ℤ) : ℝ)| := le_abs_self _
    apply hreal
    rw [← Int.cast_det, h0, Int.cast_zero]
  have hv : Matrix.mulVec N (fun j => (d' : ℤ) * a j - d * a' j) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hN, Pi.zero_apply]
    have e1 := h1 i.succ
    have e2 := h2 i.succ
    calc ∑ j, B i.succ j.succ * ((d' : ℤ) * a j - d * a' j)
        = (d' : ℤ) * ∑ j, (a j : ℤ) * B i.succ j.succ -
            d * ∑ j, (a' j : ℤ) * B i.succ j.succ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [← e1, ← e2]; ring
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  intro j
  have h6 := congrFun hzero j
  simp only [Pi.zero_apply] at h6
  linarith

/-- For a kernel vector `(-d, a)` there are at least `((M + 1) ^ k / d) ^ (k + 1)` integer
matrices annihilating it, with entries bounded by `k (k + 2) M` and a strictly diagonally
dominant lower-right block. Rows are differences inside one residue class (pigeonhole). -/
theorem OMA.katz_family (k M : ℕ) (hk : 1 ≤ k) (d : ℕ) (a : Fin k → ℕ) :
    ∃ S : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ),
      1 ≤ d → d ≤ M → (∀ j, a j < d) →
      ((M + 1) ^ k / d) ^ (k + 1) ≤ S.card ∧
      ∀ B ∈ S,
        (∀ r, (d : ℤ) * B r 0 = ∑ j : Fin k, (a j : ℤ) * B r j.succ) ∧
        (∀ r i, |B r i| ≤ ((k * (k + 2) * M : ℕ) : ℤ)) ∧
        (∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |B r j.succ| ≤ (M : ℤ)) ∧
        (∀ j : Fin k, (k : ℤ) * M - M < B j.succ j.succ) := by
  classical
  by_cases hcond : 1 ≤ d ∧ d ≤ M ∧ ∀ j, a j < d
  swap
  · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hcond⟩
  obtain ⟨hd, hdM, ha⟩ := hcond
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Q, hQmem, hQ⟩ : ∃ Q : Finset (Fin k → ℕ), (∀ z ∈ Q, ∀ j, z j ≤ M) ∧
      Q.card = (M + 1) ^ k := by
    refine ⟨Fintype.piFinset (fun _ => Finset.range (M + 1)), ?_, ?_⟩
    · intro z hz j
      have := Fintype.mem_piFinset.1 hz j
      rw [Finset.mem_range] at this
      omega
    · rw [Fintype.card_piFinset]
      simp
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Q) (t := (Finset.univ : Finset (ZMod d)))
    (f := fun z => ((∑ j, a j * z j : ℕ) : ZMod d)) (n := (M + 1) ^ k / d)
    (fun z _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ, ZMod.card, hQ]; exact Nat.mul_div_le _ _)
  have hdle : d ≤ (M + 1) ^ k := by
    calc d ≤ M + 1 := by omega
      _ = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hPpos : 0 < (Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ)).card :=
    lt_of_lt_of_le (Nat.div_pos hdle (by omega)) hρ
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.1 hPpos
  obtain ⟨cN, hc1, hc2, hdc⟩ : ∃ cN : ℕ, k * M < cN ∧ cN ≤ k * M + d ∧ d ∣ cN := by
    refine ⟨d * (k * M / d + 1), Nat.lt_mul_div_succ _ (by omega), ?_, dvd_mul_right _ _⟩
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (k + 1) → (Fin k → ℕ) → Fin k → ℤ, ∀ r z j,
      Y r z j = (z j : ℤ) - (z₀ j : ℤ) + (if j.succ = r then (cN : ℤ) else 0) :=
    ⟨fun r z j => (z j : ℤ) - (z₀ j : ℤ) + (if j.succ = r then (cN : ℤ) else 0),
      fun _ _ _ => rfl⟩
  obtain ⟨mk, hmk0, hmks⟩ : ∃ mk : (Fin (k + 1) → (Fin k → ℕ)) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      (∀ g r, mk g r 0 = (∑ j, (a j : ℤ) * Y r (g r) j) / (d : ℤ)) ∧
      (∀ g r (j : Fin k), mk g r j.succ = Y r (g r) j) :=
    ⟨fun g => Matrix.of (fun r =>
      (Fin.cons ((∑ j, (a j : ℤ) * Y r (g r) j) / (d : ℤ)) (Y r (g r)) : Fin (k + 1) → ℤ)),
      fun g r => rfl, fun g r j => rfl⟩
  have hz₀M : ∀ j, z₀ j ≤ M := hQmem z₀ (Finset.mem_filter.1 hz₀).1
  have hdvd : ∀ z ∈ Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ), ∀ r,
      (d : ℤ) ∣ ∑ j, (a j : ℤ) * Y r z j := by
    intro z hz r
    have e1 : ((∑ j, a j * z j : ℕ) : ZMod d) = ((∑ j, a j * z₀ j : ℕ) : ZMod d) := by
      rw [(Finset.mem_filter.1 hz).2, (Finset.mem_filter.1 hz₀).2]
    have e2 : (d : ℤ) ∣ ((∑ j, a j * z j : ℕ) : ℤ) - ((∑ j, a j * z₀ j : ℕ) : ℤ) :=
      Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e1).symm
    have e3 : ∑ j, (a j : ℤ) * Y r z j =
        (((∑ j, a j * z j : ℕ) : ℤ) - ((∑ j, a j * z₀ j : ℕ) : ℤ)) +
          ∑ j, (a j : ℤ) * (if j.succ = r then (cN : ℤ) else 0) := by
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hY]; ring
    rw [e3]
    refine dvd_add e2 (Finset.dvd_sum fun j _ => ?_)
    split_ifs
    · exact Dvd.dvd.mul_left (by exact_mod_cast hdc) _
    · simp
  have hYoff : ∀ z ∈ Q, ∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |Y r z j| ≤ (M : ℤ) := by
    intro z hz r j hjr
    have h1 := hQmem z hz j
    have h2 := hz₀M j
    rw [hY, if_neg hjr, abs_le]
    constructor <;> omega
  have hYall : ∀ z ∈ Q, ∀ (r : Fin (k + 1)) (j : Fin k),
      |Y r z j| ≤ (((k + 2) * M : ℕ) : ℤ) := by
    intro z hz r j
    have h1 := hQmem z hz j
    have h2 := hz₀M j
    have h3 : ((k * M : ℕ) : ℤ) = (k : ℤ) * M := by push_cast; ring
    have h4 : (((k + 2) * M : ℕ) : ℤ) = (k : ℤ) * M + 2 * M := by push_cast; ring
    rw [hY, h4, abs_le]
    split_ifs <;> constructor <;> nlinarith [h3, hc2, hdM, h1, h2]
  refine ⟨(Fintype.piFinset (fun _ : Fin (k + 1) =>
    Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ))).image mk, fun _ _ _ => ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    · exact Nat.pow_le_pow_left hρ _
    · intro g hg g' hg' h
      funext r j
      have h1 := congrFun (congrFun h r) j.succ
      rw [hmks, hmks, hY, hY] at h1
      have h2 : (g r j : ℤ) = (g' r j : ℤ) := by linarith
      exact_mod_cast h2
  · intro B hB
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hB
    have hgP := fun r => Fintype.mem_piFinset.1 hg r
    have hgQ := fun r => (Finset.mem_filter.1 (hgP r)).1
    have hP1 : ∀ r, (d : ℤ) * mk g r 0 = ∑ j : Fin k, (a j : ℤ) * mk g r j.succ := by
      intro r
      rw [hmk0, Int.mul_ediv_cancel' (hdvd _ (hgP r) r)]
      exact Finset.sum_congr rfl fun j _ => by rw [hmks]
    have hbig : (((k + 2) * M : ℕ) : ℤ) ≤ ((k * (k + 2) * M : ℕ) : ℤ) := by
      have : (k + 2) * M ≤ k * (k + 2) * M := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hk
      exact_mod_cast this
    refine ⟨hP1, ?_, ?_, ?_⟩
    · intro r i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
        have h1 : (d : ℤ) * |mk g r 0| ≤ (d : ℤ) * ((k * (k + 2) * M : ℕ) : ℤ) := by
          rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos, hP1 r]
          calc |∑ j : Fin k, (a j : ℤ) * mk g r j.succ|
              ≤ ∑ j : Fin k, |(a j : ℤ) * mk g r j.succ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, (d : ℤ) * (((k + 2) * M : ℕ) : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, hmks]
                have h2 : |(a j : ℤ)| ≤ (d : ℤ) := by
                  rw [abs_of_nonneg (Int.natCast_nonneg _)]
                  exact_mod_cast (ha j).le
                exact mul_le_mul h2 (hYall _ (hgQ r) r j) (abs_nonneg _) hdpos.le
            _ = (d : ℤ) * ((k * (k + 2) * M : ℕ) : ℤ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring
        exact le_of_mul_le_mul_left h1 hdpos
      · rw [hmks]
        exact (hYall _ (hgQ r) r j).trans hbig
    · intro r j hjr
      rw [hmks]
      exact hYoff _ (hgQ r) r j hjr
    · intro j
      rw [hmks, hY, if_pos rfl]
      have h1 := hQmem _ (hgQ j.succ) j
      have h2 := hz₀M j
      have h3 : (k : ℤ) * M < (cN : ℤ) := by exact_mod_cast hc1
      have h4 : (0 : ℤ) ≤ (g j.succ j : ℤ) := Int.natCast_nonneg _
      have h5 : (z₀ j : ℤ) ≤ M := by exact_mod_cast h2
      linarith

/-- Summing the disjoint families over all `d ≤ M` and all `a` with `gcd (a 0) d = 1`. -/
theorem OMA.katz_count (k M : ℕ) (hk : 1 ≤ k) (T : ℝ)
    (hT : ((k * (k + 2) * M : ℕ) : ℝ) ≤ T) :
    ∑ d ∈ Finset.Ioc 0 M, Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) ≤
      Nat.card {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} := by
  classical
  choose S hS using fun x : (Σ _ : ℕ, Fin k → ℕ) => OMA.katz_family k M hk x.1 x.2
  obtain ⟨Aset, hAmem, hAcard⟩ : ∃ Aset : ℕ → Finset (Fin k → ℕ),
      (∀ d, ∀ a ∈ Aset d, (∀ j, a j < d) ∧ d.Coprime (a ⟨0, hk⟩)) ∧
      ∀ d, (Aset d).card = Nat.totient d * d ^ (k - 1) := by
    refine ⟨fun d => Fintype.piFinset (fun j : Fin k =>
      if (j : ℕ) = 0 then (Finset.range d).filter (fun x => d.Coprime x) else Finset.range d),
      ?_, ?_⟩
    · intro d a ha
      have h := Fintype.mem_piFinset.1 ha
      constructor
      · intro j
        have hj := h j
        split_ifs at hj
        · exact Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        · exact Finset.mem_range.1 hj
      · have h0 := h ⟨0, hk⟩
        rw [if_pos rfl] at h0
        exact (Finset.mem_filter.1 h0).2
    · intro d
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Fintype.card_piFinset, Fin.prod_univ_succ]
      simp [Nat.totient_eq_card_coprime]
  have hdisj : (((Finset.Ioc 0 M).sigma Aset : Finset (Σ _ : ℕ, Fin k → ℕ)) :
      Set (Σ _ : ℕ, Fin k → ℕ)).PairwiseDisjoint S := by
    intro x hx y hy hxy
    show Disjoint (S x) (S y)
    rw [Finset.disjoint_left]
    intro B hBx hBy
    apply hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hy)
    rw [Finset.mem_Ioc] at hx1 hy1
    obtain ⟨hax, hcx⟩ := hAmem _ _ hx2
    obtain ⟨hay, hcy⟩ := hAmem _ _ hy2
    obtain ⟨px1, -, px3, px4⟩ := (hS x hx1.1 hx1.2 hax).2 B hBx
    obtain ⟨py1, -, -, -⟩ := (hS y hy1.1 hy1.2 hay).2 B hBy
    have key := OMA.katz_unique k M hk B px3 px4 x.1 y.1 x.2 y.2 px1 py1
    have key' : ∀ j, y.1 * x.2 j = x.1 * y.2 j := fun j => by exact_mod_cast key j
    have h0 := key' ⟨0, hk⟩
    have hd1 : x.1 ∣ y.1 := hcx.dvd_of_dvd_mul_right ⟨y.2 ⟨0, hk⟩, h0⟩
    have hd2 : y.1 ∣ x.1 := hcy.dvd_of_dvd_mul_right ⟨x.2 ⟨0, hk⟩, h0.symm⟩
    have hdd : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    obtain ⟨d, a⟩ := x
    obtain ⟨d', a'⟩ := y
    simp only at hdd key' hx1
    subst hdd
    have haa : a = a' := funext fun j => (Nat.eq_of_mul_eq_mul_left hx1.1 (key' j))
    rw [haa]
  have hUcard : ∑ d ∈ Finset.Ioc 0 M,
      Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) ≤
      (((Finset.Ioc 0 M).sigma Aset).biUnion S).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_sigma]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← hAcard d, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ioc] at hd
    exact (hS ⟨d, a⟩ hd.1 hd.2 (hAmem d a ha).1).1
  have hUmem : ∀ B ∈ ((Finset.Ioc 0 M).sigma Aset).biUnion S,
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0 := by
    intro B hB
    obtain ⟨x, hx, hBx⟩ := Finset.mem_biUnion.1 hB
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 hx
    rw [Finset.mem_Ioc] at hx1
    obtain ⟨hax, -⟩ := hAmem _ _ hx2
    obtain ⟨p1, p2, -, -⟩ := (hS x hx1.1 hx1.2 hax).2 B hBx
    constructor
    · intro i j
      have h2 : |(B i j : ℝ)| ≤ ((k * (k + 2) * M : ℕ) : ℝ) := by exact_mod_cast p2 i j
      exact h2.trans hT
    · apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨Fin.cons (-(x.1 : ℤ)) (fun j => (x.2 j : ℤ)), ?_, ?_⟩
      · intro h
        have h3 := congrFun h 0
        simp only [Fin.cons_zero, Pi.zero_apply, neg_eq_zero] at h3
        have h4 : x.1 = 0 := by exact_mod_cast h3
        omega
      · funext r
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply]
        have h5 := p1 r
        have e : ∑ j : Fin k, B r j.succ * (x.2 j : ℤ) =
            ∑ j : Fin k, (x.2 j : ℤ) * B r j.succ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [e, ← h5]
        ring
  have hfin : Finite {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} :=
    ((OMA.R_arxiv_2506_06463_R1.finite_box (k + 1) T).subset fun A h => h.1).to_subtype
  calc ∑ d ∈ Finset.Ioc 0 M, Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1)
      ≤ (((Finset.Ioc 0 M).sigma Aset).biUnion S).card := hUcard
    _ = Nat.card (((Finset.Ioc 0 M).sigma Aset).biUnion S) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} :=
        Nat.card_le_card_of_injective (fun B => ⟨B.1, hUmem B.1 B.2⟩)
          (fun B B' h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext h')

/-- One summand of the count is at least a fixed multiple of `φ(d) / d ^ 2`. -/
theorem OMA.katz_term (k M d : ℕ) (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) ≤
      ((Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hXd0 : d ≤ (M + 1) ^ k :=
    calc d ≤ M + 1 := by omega
      _ = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hpow0 : ((M : ℝ) + 1) ^ (k * (k + 1)) = (((M + 1) ^ k : ℕ) : ℝ) ^ (k + 1) := by
    rw [pow_mul]; push_cast; ring
  rw [hpow0]
  generalize (M + 1) ^ k = X at hXd0 ⊢
  have hq1 : 1 ≤ X / d := (Nat.one_le_div_iff (by omega)).2 hXd0
  have hlt : X < d * (X / d + 1) := Nat.lt_mul_div_succ X (by omega)
  have hq : (X : ℝ) / (2 * d) ≤ ((X / d : ℕ) : ℝ) := by
    have h1 : (X : ℝ) < d * (((X / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have h2 : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hq1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hdpos.le (sub_nonneg.2 h2)]
  have hd : (d : ℝ) ^ (k + 1) = (d : ℝ) ^ (k - 1) * (d : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h2 : ((X : ℝ) / (2 * d)) ^ (k + 1) =
      (X : ℝ) ^ (k + 1) / (2 ^ (k + 1) * ((d : ℝ) ^ (k - 1) * (d : ℝ) ^ 2)) := by
    rw [div_pow, mul_pow, hd]
  have hEq : (X : ℝ) ^ (k + 1) / 2 ^ (k + 1) * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) =
      (Nat.totient d : ℝ) * (d : ℝ) ^ (k - 1) * ((X : ℝ) / (2 * d)) ^ (k + 1) := by
    rw [h2]; field_simp
  rw [hEq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)

/-- Katznelson's lower bound: at least `c T ^ (n ^ 2 - n) log T` singular integer matrices
in the box of side `T`.  The matrices counted are those whose kernel contains a vector
`(-d, a₁, …, a_k)` with `gcd(a₁, d) = 1`, `0 ≤ a_j < d`, `d ≤ M ≈ T / (k (k + 2))`. -/
theorem OMA.solution : OMA.R_arxiv_2506_06463_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = k * (k + 2) := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by rw [hm]; nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  refine ⟨1 / ((m : ℝ) ^ (k * (k + 1)) * 2 ^ (k + 3)), 4 * (m : ℝ) ^ 2,
    one_div_pos.2 (mul_pos (pow_pos hmpos _) (by positivity)), by nlinarith, ?_⟩
  intro T hT
  have hTpos : 0 < T := by nlinarith
  have hT1 : 1 ≤ T := by nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊T / m⌋₊ := ⟨_, rfl⟩
  have hTm : 0 ≤ T / m := div_nonneg hTpos.le hmpos.le
  have hMle : (M : ℝ) ≤ T / m := by rw [hM]; exact Nat.floor_le hTm
  have hMlt : T / m < (M : ℝ) + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
  have hs2m : 2 * (m : ℝ) ≤ Real.sqrt T := by
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith [mul_self_lt_mul_self hs0 hc']
  have hs1 : 1 ≤ Real.sqrt T := by linarith
  have h2s : 2 * Real.sqrt T ≤ T / m := by
    rw [le_div_iff₀ hmpos]
    nlinarith [mul_le_mul_of_nonneg_left hs2m hs0]
  have hsqrt : Real.sqrt T ≤ (M : ℝ) := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := le_trans hs1 hsqrt
    exact_mod_cast this
  have hlog : Real.log T / 2 ≤ Real.log M := by
    have h := Real.log_le_log (Real.sqrt_pos.2 hTpos) hsqrt
    rwa [Real.log_sqrt hTpos.le] at h
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hcount := OMA.katz_count k M hk T (by
    rw [← hm, Nat.cast_mul]
    have := (le_div_iff₀ hmpos).1 hMle
    linarith)
  have hsum : ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2) ≤
      ((∑ d ∈ Finset.Ioc 0 M,
        Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2)
        ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) *
            ∑ d ∈ Finset.Ioc 0 M, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (OMA.katz_density M hM1) (by positivity)
      _ = ∑ d ∈ Finset.Ioc 0 M, ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) *
            ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun d hd => by
          have h := Finset.mem_Ioc.1 hd
          exact OMA.katz_term k M d hk (by omega) h.2)
  refine le_trans ?_ (le_trans hsum (Nat.cast_le.2 hcount))
  have hexp : (k + 1) ^ 2 - (k + 1) = k * (k + 1) := by
    have : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
    omega
  rw [hexp]
  have hpow : (T / m) ^ (k * (k + 1)) ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) :=
    pow_le_pow_left₀ hTm hMlt.le _
  have h23 : (2 : ℝ) ^ (k + 3) = 2 ^ (k + 1) * 4 := by ring
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  calc 1 / ((m : ℝ) ^ (k * (k + 1)) * 2 ^ (k + 3)) * (T ^ (k * (k + 1)) * Real.log T)
      = (T / m) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log T / 2 / 2) := by
        rw [div_pow, h23]; field_simp; ring
    _ ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity)) (by linarith)
          (by linarith) (by positivity)
