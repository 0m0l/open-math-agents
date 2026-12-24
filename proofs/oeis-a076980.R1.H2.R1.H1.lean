import OMAReductions.R_oeis_a076980_R1_H2_R1

-- Step oeis-a076980.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a076980.R1.H2.R1
-- Credit: @chrisneeley

private lemma pow_le_pow_swap {x y : ℕ} (hx : 10 ≤ x) (hxy : x ≤ y) : y ^ x ≤ x ^ y := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hstep_r : ((y + 1 : ℕ) : ℝ) ^ x ≤ (x : ℝ) * (y : ℝ) ^ x := by
      have h1 : (1 : ℝ) + 1 / (y : ℝ) ≤ Real.exp (1 / (y : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (1 / (y : ℝ))
      have h2 : ((1 : ℝ) + 1 / (y : ℝ)) ^ x ≤ (Real.exp (1 / (y : ℝ))) ^ x :=
        pow_le_pow_left₀ (by positivity) h1 x
      have h3 : (Real.exp (1 / (y : ℝ))) ^ x = Real.exp ((x : ℝ) / (y : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h4 : Real.exp ((x : ℝ) / (y : ℝ)) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [div_le_one hy_pos]
        exact_mod_cast hxy
      have h5 : Real.exp 1 ≤ (x : ℝ) := by
        have he := Real.exp_one_lt_d9
        have hx10 : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        linarith
      have h6 : ((1 : ℝ) + 1 / (y : ℝ)) ^ x ≤ (x : ℝ) := h2.trans (h3.trans_le (h4.trans h5))
      have h7 : ((y + 1 : ℕ) : ℝ) = (y : ℝ) * (1 + 1 / (y : ℝ)) := by
        push_cast; field_simp
      rw [h7, mul_pow]
      calc (y : ℝ) ^ x * (1 + 1 / (y : ℝ)) ^ x
          ≤ (y : ℝ) ^ x * (x : ℝ) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (x : ℝ) * (y : ℝ) ^ x := mul_comm _ _
    have hstep : (y + 1) ^ x ≤ x * y ^ x := by exact_mod_cast hstep_r
    calc (y + 1) ^ x ≤ x * y ^ x := hstep
      _ ≤ x * x ^ y := Nat.mul_le_mul_left x ih
      _ = x ^ (y + 1) := by rw [pow_succ']

private def stepTen (xy k tenK : ℕ) : ℕ → ℕ × ℕ
  | 0 => (k, tenK)
  | fuel + 1 => if xy < tenK then (k, tenK) else stepTen xy (k + 1) (10 * tenK) fuel

private lemma stepTen_spec : ∀ fuel xy k tenK,
    tenK = 10 ^ k → xy < 10 ^ (k + fuel) →
    let res := stepTen xy k tenK fuel
    res.2 = 10 ^ res.1 ∧ xy < res.2 ∧ (res.1 = k ∨ 10 ^ (res.1 - 1) ≤ xy) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xy k tenK hten hlt
    simp only [stepTen, add_zero] at hlt ⊢
    exact ⟨hten, hten ▸ hlt, Or.inl trivial⟩
  | succ fuel ih =>
    intro xy k tenK hten hlt
    simp only [stepTen]
    split_ifs with h
    · exact ⟨hten, h, Or.inl rfl⟩
    · have hge : tenK ≤ xy := Nat.le_of_not_lt h
      have h10 : 10 * tenK = 10 ^ (k + 1) := by rw [hten, pow_succ']
      have hlt' : xy < 10 ^ ((k + 1) + fuel) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hlt
      rcases ih xy (k + 1) (10 * tenK) h10 hlt' with ⟨r1, r2, r3⟩
      refine ⟨r1, r2, Or.inr ?_⟩
      rcases r3 with heq | hprev
      · rw [heq]; simpa [hten] using hge
      · exact hprev

private def checkRow (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, y, xy, k, tenK =>
    let p := stepTen xy k tenK 260
    let k' := p.1
    let tenK' := p.2
    if 256 < k' then true
    else
      let ok :=
        if 11 ≤ k' ∧ tenK' ≤ 2 * xy then
          let s := xy + y ^ x
          if tenK' ≤ s then decide (tenK' + k' ^ 10 ≤ s) else true
        else true
      ok && checkRow x fuel (y + 1) (xy * x) k' tenK'

private lemma checkRow_sound (x : ℕ) (hx : 10 ≤ x) :
    ∀ fuel y xy k tenK,
      x ≤ y → xy = x ^ y → tenK = 10 ^ k → k ≤ 256 →
      (k = 0 ∨ 10 ^ (k - 1) ≤ xy) →
      checkRow x fuel y xy k tenK = true →
      ∀ y' k', y ≤ y' → y' < y + fuel → 11 ≤ k' → k' ≤ 256 →
        x ^ y' < 10 ^ k' → 10 ^ k' ≤ x ^ y' + y' ^ x →
        10 ^ k' + k' ^ 10 ≤ x ^ y' + y' ^ x := by
  intro fuel
  induction fuel with
  | zero =>
    intro y xy k tenK _ _ _ _ _ _ y' k' h1 h2
    omega
  | succ fuel ih =>
    intro y xy k tenK hxy_le hxy hten hk256 hlo hchk y' k' hle hlt hk11 hk'256 hxy_lt hsum
    simp only [checkRow] at hchk
    set p := stepTen xy k tenK 260
    by_cases hbig : 10 ^ 256 ≤ xy
    · have hmono : x ^ y ≤ x ^ y' := Nat.pow_le_pow_right (by omega) hle
      have hkpow : 10 ^ k' ≤ 10 ^ 256 := Nat.pow_le_pow_right (by decide) hk'256
      omega
    · have hxy_lt_260 : xy < 10 ^ (k + 260) :=
        lt_of_lt_of_le (Nat.lt_of_not_le hbig) (Nat.pow_le_pow_right (by decide) (by omega))
      rcases stepTen_spec 260 xy k tenK hten hxy_lt_260 with ⟨hp2, hlt_p, hlo_p⟩
      change p.2 = 10 ^ p.1 at hp2
      change xy < p.2 at hlt_p
      change p.1 = k ∨ 10 ^ (p.1 - 1) ≤ xy at hlo_p
      have hlo_p' : p.1 = 0 ∨ 10 ^ (p.1 - 1) ≤ xy := by
        rcases hlo_p with heq | hge
        · rw [heq]; exact hlo
        · exact Or.inr hge
      by_cases hp256 : 256 < p.1
      · rcases hlo_p' with hp0 | hge
        · omega
        · have : 10 ^ 256 ≤ 10 ^ (p.1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · simp only [hp256, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hok, hrest⟩
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · have hswap : y ^ x ≤ x ^ y := pow_le_pow_swap hx hxy_le
          have h2xy : 10 ^ k' ≤ 2 * xy := by omega
          have hk_eq : k' = p.1 := by
            rcases lt_trichotomy k' p.1 with hlt_k | heq_k | hgt_k
            · rcases hlo_p' with hp0 | hge
              · omega
              · have : 10 ^ k' ≤ 10 ^ (p.1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
            · exact heq_k
            · have h10 : 10 * 10 ^ p.1 ≤ 10 ^ k' := by
                calc 10 * 10 ^ p.1 = 10 ^ (p.1 + 1) := by rw [pow_succ']
                  _ ≤ 10 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
              have hlt_p' : xy < 10 ^ p.1 := hp2 ▸ hlt_p
              omega
          rw [hk_eq] at hk11 h2xy hsum ⊢
          have hcond : 11 ≤ p.1 ∧ p.2 ≤ 2 * xy := ⟨hk11, hp2 ▸ h2xy⟩
          have hscond : p.2 ≤ xy + y ^ x := by rw [hp2]; omega
          simp only [hcond, and_self, ↓reduceIte, hscond, decide_eq_true_eq] at hok
          rw [hp2] at hok
          omega
        · exact ih (y + 1) (xy * x) p.1 p.2 (by omega) (by rw [hxy, pow_succ]) hp2 (by omega)
            (by rcases hlo_p' with h0 | hge
                · exact Or.inl h0
                · exact Or.inr (hge.trans (Nat.le_mul_of_pos_right xy (by omega))))
            hrest y' k' hgt (by omega) hk11 hk'256 hxy_lt hsum

private def checkAll : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let x := 10 + i
    checkRow x (256 - x) x (x ^ x) 0 1 && checkAll i

private lemma checkAll_sound : ∀ m, checkAll m = true →
    ∀ x y k, 10 ≤ x → x < 10 + m → x ≤ y → y < 256 → 11 ≤ k → k ≤ 256 →
      x ^ y < 10 ^ k → 10 ^ k ≤ x ^ y + y ^ x →
      10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  intro m
  induction m with
  | zero => intro _ x _ _ hx hlt; omega
  | succ m ih =>
    intro hchk x y k hx hlt hxy hy hk11 hk256 hxy_lt hsum
    simp only [checkAll, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hrow, hrest⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : x < (10 + m) + 1)) with rfl | hlt'
    · exact checkRow_sound (10 + m) (by omega) (256 - (10 + m)) (10 + m) ((10 + m) ^ (10 + m))
        0 1 le_rfl rfl rfl (by decide) (Or.inl rfl) hrow y k hxy (by omega) hk11 hk256 hxy_lt hsum
    · exact ih hrest x y k hx hlt' hxy hy hk11 hk256 hxy_lt hsum

private lemma checkAll_246 : checkAll 246 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a076980_R1_H2_R1.H1 := by
  intro k x y hk11 hk256 hx hxy hmax hsum
  have hxy_lt : x ^ y < 10 ^ k := lt_of_le_of_lt (le_max_left _ _) hmax
  have hy_lt_k : y < k := by
    have h10y : 10 ^ y < 10 ^ k := lt_of_le_of_lt (Nat.pow_le_pow_left hx y) hxy_lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp h10y
  exact checkAll_sound 246 checkAll_246 x y k hx (by omega) hxy (by omega) hk11 hk256 hxy_lt hsum
