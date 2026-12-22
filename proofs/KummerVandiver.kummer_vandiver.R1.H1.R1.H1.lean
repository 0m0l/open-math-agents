import OMAReductions.R_KummerVandiver_kummer_vandiver_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `KummerVandiver.kummer_vandiver.R1.H1.R1.H1`

Writes `w = z ^ a` with `1 ≤ a < n` and modular inverse `b` modulo `n`, defines the signed
multiplication bijection `σ c = min ((a * c) % n) (n - (a * c) % n)` on `Icc 1 ((n - 1) / 2)` with
inverse `τ` from `b`, and uses `Even ((q - 1) / n)` and `Even (n - 1 - r)` together with Fermat's
little theorem in `ZMod q` to show `P(w) = P(z) ^ (b ^ (n - 1 - r)) = 1`.
-/

theorem OMA.solution : OMA.R_KummerVandiver_kummer_vandiver_R1_H1_R1.H1 := by
  intro n r q hn hn2 hr2 hru hre hq hnd z w hz hw hz1
  have : Fact q.Prime := ⟨hq⟩
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  have hn5 : 5 ≤ n := by omega
  have hn_odd : n % 2 = 1 := by
    rcases hn.eq_two_or_odd with h | h
    · exact absurd h hn2
    · exact h
  have hq_ge : 6 ≤ q := by
    have hq2 : 2 ≤ q := hq.two_le
    have hle : n ≤ q - 1 := Nat.le_of_dvd (by omega) hnd
    omega
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  let m : ℕ := (q - 1) / n
  have hnm : n * m = q - 1 := Nat.mul_div_cancel' hnd
  have hm_even : Even m := by
    have hq1_even : (q - 1) % 2 = 0 := by omega
    have hm_mod : m % 2 = 0 := by
      have hmul : (n * m) % 2 = 0 := by rw [hnm]; exact hq1_even
      rw [Nat.mul_mod, hn_odd, one_mul] at hmul
      omega
    exact ⟨m / 2, by omega⟩
  have hneg1_m : (-1 : ZMod q) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm_even
    rw [hk, ← two_mul, pow_mul]
    norm_num
  have hpow_n_one : ∀ u : ZMod q, u ≠ 0 → (u ^ m) ^ n = 1 := by
    intro u hu
    rw [← pow_mul, mul_comm, hnm]
    exact ZMod.pow_card_sub_one_eq_one hu
  have heven_exp : Even (n - 1 - r) := by
    obtain ⟨k, rfl⟩ := hre
    exact ⟨(n - 1) / 2 - k, by omega⟩
  obtain ⟨a, ha_lt, ha_eq⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exfalso
      have hw1 : w = 1 := by simpa using ha_eq.symm
      have hd1 : n ∣ 1 := hw.dvd_of_pow_eq_one 1 (by simp [hw1])
      have hle : n ≤ 1 := Nat.le_of_dvd zero_lt_one hd1
      omega
    · exact hpos
  let aZ : ZMod n := (a : ZMod n)
  have haZ_ne : aZ ≠ 0 := by
    intro h0
    have hd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp h0
    have hle : n ≤ a := Nat.le_of_dvd ha_pos hd
    omega
  let b : ℕ := (aZ⁻¹).val
  have hb_lt : b < n := ZMod.val_lt _
  have hbZ : (b : ZMod n) = aZ⁻¹ := ZMod.natCast_zmod_val _
  have habZ : aZ * (b : ZMod n) = 1 := by
    rw [hbZ, mul_inv_cancel₀ haZ_ne]
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hpos
    · exfalso
      rw [hb0, Nat.cast_zero, mul_zero] at habZ
      exact zero_ne_one habZ
    · exact hpos
  let s : Finset ℕ := Finset.Icc 1 ((n - 1) / 2)
  let σ : ℕ → ℕ := fun c => if (a * c) % n ≤ (n - 1) / 2 then (a * c) % n else n - (a * c) % n
  let τ : ℕ → ℕ := fun c => if (b * c) % n ≤ (n - 1) / 2 then (b * c) % n else n - (b * c) % n
  have hfold_mem : ∀ x c : ℕ, 0 < x → x < n → c ∈ s →
      (if (x * c) % n ≤ (n - 1) / 2 then (x * c) % n else n - (x * c) % n) ∈ s := by
    intro x c hx0 hxn hc
    have hc' := Finset.mem_Icc.mp hc
    have hmod_ne : (x * c) % n ≠ 0 := by
      intro h0
      have hd : n ∣ x * c := Nat.dvd_of_mod_eq_zero h0
      rcases hn.dvd_mul.mp hd with hdx | hdc
      · have := Nat.le_of_dvd hx0 hdx; omega
      · have := Nat.le_of_dvd (by omega) hdc; omega
    have hmod_lt : (x * c) % n < n := Nat.mod_lt _ hn.pos
    rw [Finset.mem_Icc]
    split_ifs <;> omega
  have hfold_cast : ∀ x c : ℕ,
      let y := if (x * c) % n ≤ (n - 1) / 2 then (x * c) % n else n - (x * c) % n
      (y : ZMod n) = (x : ZMod n) * (c : ZMod n) ∨
        (y : ZMod n) = -((x : ZMod n) * (c : ZMod n)) := by
    intro x c
    dsimp only
    split_ifs with hle
    · left
      rw [ZMod.natCast_mod, Nat.cast_mul]
    · right
      have hlt : (x * c) % n < n := Nat.mod_lt _ hn.pos
      have hadd : (n - (x * c) % n) + (x * c) % n = n := Nat.sub_add_cancel hlt.le
      have haddZ : ((n - (x * c) % n : ℕ) : ZMod n) + (((x * c) % n : ℕ) : ZMod n) = 0 := by
        rw [← Nat.cast_add, hadd, ZMod.natCast_self]
      rw [ZMod.natCast_mod, Nat.cast_mul] at haddZ
      exact eq_neg_of_add_eq_zero_left haddZ
  have hsame_of_pm : ∀ u v : ℕ, u ∈ s → v ∈ s →
      ((u : ZMod n) = (v : ZMod n) ∨ (u : ZMod n) = -(v : ZMod n)) → u = v := by
    intro u v hu hv hpm
    have hu' := Finset.mem_Icc.mp hu
    have hv' := Finset.mem_Icc.mp hv
    rcases hpm with hpos | hneg
    · have hval := congrArg ZMod.val hpos
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
    · exfalso
      have hsum0 : ((u + v : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, hneg, neg_add_cancel]
      have hd : n ∣ u + v := (ZMod.natCast_eq_zero_iff (u + v) n).mp hsum0
      have hle : n ≤ u + v := Nat.le_of_dvd (by omega) hd
      omega
  have hσ_mem : ∀ c ∈ s, σ c ∈ s := fun c hc => hfold_mem a c ha_pos ha_lt hc
  have hτ_mem : ∀ c ∈ s, τ c ∈ s := fun c hc => hfold_mem b c hb_pos hb_lt hc
  have hleft : ∀ c ∈ s, τ (σ c) = c := by
    intro c hc
    apply hsame_of_pm (τ (σ c)) c (hτ_mem _ (hσ_mem c hc)) hc
    rcases hfold_cast b (σ c) with h1 | h1 <;> rcases hfold_cast a c with h2 | h2
    · left; rw [h1, h2, ← mul_assoc, mul_comm (b : ZMod n) aZ, habZ, one_mul]
    · right; rw [h1, h2, mul_neg, ← mul_assoc, mul_comm (b : ZMod n) aZ, habZ, one_mul]
    · right; rw [h1, h2, ← mul_assoc, mul_comm (b : ZMod n) aZ, habZ, one_mul]
    · left; rw [h1, h2, mul_neg, neg_neg, ← mul_assoc, mul_comm (b : ZMod n) aZ, habZ, one_mul]
  have hright : ∀ c ∈ s, σ (τ c) = c := by
    intro c hc
    apply hsame_of_pm (σ (τ c)) c (hσ_mem _ (hτ_mem c hc)) hc
    rcases hfold_cast a (τ c) with h1 | h1 <;> rcases hfold_cast b c with h2 | h2
    · left; rw [h1, h2, ← mul_assoc, habZ, one_mul]
    · right; rw [h1, h2, mul_neg, ← mul_assoc, habZ, one_mul]
    · right; rw [h1, h2, ← mul_assoc, habZ, one_mul]
    · left; rw [h1, h2, mul_neg, neg_neg, ← mul_assoc, habZ, one_mul]
  have hz_ne0 : z ≠ 0 := by
    intro h0
    have h1 := hz.pow_eq_one
    rw [h0, zero_pow hn.ne_zero] at h1
    exact zero_ne_one h1
  have hterm_ne0 : ∀ c ∈ s,
      let d := (c * ((n + 1) / 2)) % n
      z ^ d - (z ^ d)⁻¹ ≠ 0 := by
    intro c hc
    have hc' := Finset.mem_Icc.mp hc
    dsimp only
    set d := (c * ((n + 1) / 2)) % n
    have hd_pos : 0 < d := by
      have hne0 : d ≠ 0 := by
        intro h0
        have hdvd : n ∣ c * ((n + 1) / 2) := Nat.dvd_of_mod_eq_zero h0
        rcases hn.dvd_mul.mp hdvd with h1 | h2
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (by omega) h2; omega
      omega
    have hd_lt : d < n := Nat.mod_lt _ hn.pos
    intro hsub
    have heq : z ^ d = (z ^ d)⁻¹ := sub_eq_zero.mp hsub
    have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne0
    have hsq : z ^ (2 * d) = 1 := by
      rw [two_mul, pow_add]
      conv_rhs => rw [← mul_inv_cancel₀ hzd_ne]
      rw [← heq]
    have hdvd2 : n ∣ 2 * d := hz.dvd_of_pow_eq_one (2 * d) hsq
    rcases hn.dvd_mul.mp hdvd2 with h2 | hd'
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := Nat.le_of_dvd hd_pos hd'; omega
  have hterm_eq : ∀ c ∈ s,
      let d := (c * ((n + 1) / 2)) % n
      let d' := (σ c * ((n + 1) / 2)) % n
      ((w ^ d - (w ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ m =
        (((z ^ d' - (z ^ d')⁻¹) ^ (σ c ^ (n - 1 - r))) ^ m) ^ (b ^ (n - 1 - r)) := by
    intro c hc
    dsimp only
    set d := (c * ((n + 1) / 2)) % n
    set d' := (σ c * ((n + 1) / 2)) % n
    have hbase : (w ^ d - (w ^ d)⁻¹) ^ m = (z ^ d' - (z ^ d')⁻¹) ^ m := by
      rw [← ha_eq, ← pow_mul]
      have hdZ : (d : ZMod n) = (c : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) := by
        dsimp only [d]; rw [ZMod.natCast_mod, Nat.cast_mul]
      have hd'Z : (d' : ZMod n) = (σ c : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) := by
        dsimp only [d']; rw [ZMod.natCast_mod, Nat.cast_mul]
      rcases hfold_cast a c with hpos | hneg
      · have hmodZ : ((a * d : ℕ) : ZMod n) = (d' : ZMod n) := by
          rw [Nat.cast_mul, hdZ, hd'Z, hpos, mul_assoc]
        have hmod : (a * d) % n = d' := by
          have hv := congrArg ZMod.val hmodZ
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hn.pos)] at hv
          exact hv
        rw [pow_eq_pow_mod (a * d) hz.pow_eq_one, hmod]
      · have hsum0 : ((a * d + d' : ℕ) : ZMod n) = 0 := by
          rw [Nat.cast_add, Nat.cast_mul, hdZ, hd'Z, hneg]
          ring
        have hmul1 : z ^ (a * d) * z ^ d' = 1 := by
          have hdvd : n ∣ a * d + d' := (ZMod.natCast_eq_zero_iff (a * d + d') n).mp hsum0
          obtain ⟨t, ht⟩ := hdvd
          rw [← pow_add, ht, pow_mul, hz.pow_eq_one, one_pow]
        have hinv : z ^ (a * d) = (z ^ d')⁻¹ := eq_inv_of_mul_eq_one_left hmul1
        rw [hinv, inv_inv, show (z ^ d')⁻¹ - z ^ d' = (-1 : ZMod q) * (z ^ d' - (z ^ d')⁻¹) by ring,
          mul_pow, hneg1_m, one_mul]
    have hexp_mod : (c ^ (n - 1 - r)) % n = (b ^ (n - 1 - r) * σ c ^ (n - 1 - r)) % n := by
      have hpowZ : ((σ c : ZMod n)) ^ (n - 1 - r) =
          aZ ^ (n - 1 - r) * (c : ZMod n) ^ (n - 1 - r) := by
        rcases hfold_cast a c with hpos | hneg
        · rw [hpos, mul_pow]
        · rw [hneg, heven_exp.neg_pow, mul_pow]
      have heqZ : ((c ^ (n - 1 - r) : ℕ) : ZMod n) =
          ((b ^ (n - 1 - r) * σ c ^ (n - 1 - r) : ℕ) : ZMod n) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hpowZ, ← mul_assoc,
          ← mul_pow, mul_comm (b : ZMod n) aZ, habZ, one_pow, one_mul]
      have hv := congrArg ZMod.val heqZ
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    set u : ZMod q := (z ^ d' - (z ^ d')⁻¹) ^ m
    have hu_n : u ^ n = 1 := hpow_n_one _ (hterm_ne0 (σ c) (hσ_mem c hc))
    calc ((w ^ d - (w ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ m
        = ((w ^ d - (w ^ d)⁻¹) ^ m) ^ (c ^ (n - 1 - r)) := pow_right_comm _ _ _
      _ = u ^ (c ^ (n - 1 - r)) := by rw [hbase]
      _ = u ^ ((c ^ (n - 1 - r)) % n) := pow_eq_pow_mod _ hu_n
      _ = u ^ ((b ^ (n - 1 - r) * σ c ^ (n - 1 - r)) % n) := by rw [hexp_mod]
      _ = u ^ (b ^ (n - 1 - r) * σ c ^ (n - 1 - r)) := (pow_eq_pow_mod _ hu_n).symm
      _ = (u ^ (σ c ^ (n - 1 - r))) ^ (b ^ (n - 1 - r)) := by rw [mul_comm, pow_mul]
      _ = (((z ^ d' - (z ^ d')⁻¹) ^ (σ c ^ (n - 1 - r))) ^ m) ^ (b ^ (n - 1 - r)) := by
          dsimp only [u]
          rw [pow_right_comm (z ^ d' - (z ^ d')⁻¹) m (σ c ^ (n - 1 - r))]
  change (∏ c ∈ s, ((w ^ ((c * ((n + 1) / 2)) % n) -
    (w ^ ((c * ((n + 1) / 2)) % n))⁻¹) ^ (c ^ (n - 1 - r)))) ^ m = 1
  rw [← Finset.prod_pow]
  have hbij :
      ∏ c ∈ s, ((w ^ ((c * ((n + 1) / 2)) % n) -
        (w ^ ((c * ((n + 1) / 2)) % n))⁻¹) ^ (c ^ (n - 1 - r))) ^ m =
      ∏ c ∈ s, (((z ^ ((c * ((n + 1) / 2)) % n) -
        (z ^ ((c * ((n + 1) / 2)) % n))⁻¹) ^ (c ^ (n - 1 - r))) ^ m) ^ (b ^ (n - 1 - r)) := by
    refine Finset.prod_bij' (fun c _ => σ c) (fun c _ => τ c) hσ_mem hτ_mem hleft hright ?_
    exact fun c hc => hterm_eq c hc
  rw [hbij, Finset.prod_pow, Finset.prod_pow, hz1, one_pow]
