import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R1

/-!
Shell packing. For each `j` with `h ≤ j ≤ 2 h`, where `4 ^ (2 h) ≤ m`, a window of length `4 ^ j`
holds at least `|B| 4 ^ j / (2 m)` points of `B`. Move that window into the shell
`[2 * 4 ^ j, 3 * 4 ^ j)`. A progression of length at least three whose largest term is in a shell
stays in that shell, because the step is then smaller than `4 ^ j` and the shells are a factor
four apart. So the union is free of `k`-term progressions. Each shell gives at least
`|B| (log N / 8) ^ s / (6 m)` to the weighted sum, and there are at least `log N / 12` shells.
-/

namespace OMA.E142F3

/-- A set whose points all move into `A` under one integer shift is free of `k`-term progressions
when `A` is. -/
theorem translate_free (A : Set ℕ) (k : ℕ) (hA : A.IsAPOfLengthFree k) (t : ℤ)
    (B : Set ℕ) (hB : ∀ x ∈ B, ∃ y ∈ A, (y : ℤ) = x + t) : B.IsAPOfLengthFree k := by
  intro s hs hAP
  obtain ⟨a', d', hcard, heq⟩ := hAP
  by_contra hk1
  push Not at hk1
  have hval : ∀ x ∈ s, 0 ≤ (x : ℤ) + t ∧ ((x : ℤ) + t).toNat ∈ A := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hB x (hs hx)
    have h0 : 0 ≤ (x : ℤ) + t := by omega
    have h1 : ((x : ℤ) + t).toNat = y := by omega
    exact ⟨h0, h1 ▸ hy⟩
  have ha' : a' ∈ s := by
    rw [heq]
    exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩
  have hinj : Set.InjOn (fun x : ℕ => ((x : ℤ) + t).toNat) s := by
    intro x hx y hy hxy
    have h1 := (hval x hx).1
    have h2 := (hval y hy).1
    have h3 : ((x : ℤ) + t).toNat = ((y : ℤ) + t).toNat := hxy
    omega
  have hsub : (fun x : ℕ => ((x : ℤ) + t).toNat) '' s ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hval x hx).2
  have h0 := (hval a' ha').1
  have key : ∀ n : ℕ, (((a' + n • d' : ℕ) : ℤ) + t).toNat = ((a' : ℤ) + t).toNat + n • d' := by
    intro n
    rw [smul_eq_mul]
    generalize n * d' = w
    push_cast
    omega
  have hAP' : ((fun x : ℕ => ((x : ℤ) + t).toNat) '' s).IsAPOfLength k := by
    refine ⟨((a' : ℤ) + t).toNat, d', ?_, ?_⟩
    · rw [ENat.card_image_of_injOn hinj]
      exact hcard
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [heq] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨n, hn, (key n).symm⟩
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a' + n • d', ?_, key n⟩
        rw [heq]
        exact ⟨n, hn, rfl⟩
  exact absurd (hA _ hsub hAP') (not_le.mpr hk1)

/-- Some window of length `l` holds its share of `B`; the window is moved to `[2 l, 3 l)`. -/
theorem window (m l : ℕ) (hl : 1 ≤ l) (hlm : l ≤ m) (B : Finset ℕ)
    (hB : B ⊆ Finset.Icc m (2 * m)) :
    ∃ P : Finset ℕ, (∀ y ∈ P, 2 * l ≤ y ∧ y < 3 * l) ∧ B.card * l ≤ P.card * (2 * m) ∧
      ∃ T : ℤ, ∀ y ∈ P, ∃ x ∈ B, (x : ℤ) = y + T := by
  have hmap : ∀ x ∈ B, (x - m) / l ∈ Finset.range (m / l + 1) := by
    intro x hx
    have h1 := Finset.mem_Icc.mp (hB hx)
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image (Finset.range (m / l + 1))
    (fun t => (B.filter (fun x => (x - m) / l = t)).card)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hsum : B.card ≤ (m / l + 1) * (B.filter (fun x => (x - m) / l = t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc ∑ b ∈ Finset.range (m / l + 1), (B.filter (fun x => (x - m) / l = b)).card
        ≤ (Finset.range (m / l + 1)).card • (B.filter (fun x => (x - m) / l = t)).card :=
          Finset.sum_le_card_nsmul _ _ _ hmax
      _ = (m / l + 1) * (B.filter (fun x => (x - m) / l = t)).card := by
          rw [Finset.card_range, smul_eq_mul]
  have hwin : (m / l + 1) * l ≤ 2 * m := by
    have h1 : m / l * l ≤ m := Nat.div_mul_le_self m l
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = B.filter (fun x => (x - m) / l = t) := ⟨_, rfl⟩
  rw [← hF] at hsum
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = m + t * l := ⟨_, rfl⟩
  have hFmem : ∀ x ∈ F, x ∈ B ∧ u ≤ x ∧ x < u + l := by
    intro x hx
    rw [hF, Finset.mem_filter] at hx
    obtain ⟨hxB, hdiv⟩ := hx
    have h1 := Finset.mem_Icc.mp (hB hxB)
    have h2 : l * ((x - m) / l) ≤ x - m := Nat.mul_div_le _ _
    have h3 : x - m < l * ((x - m) / l + 1) := Nat.lt_mul_div_succ _ (by omega)
    rw [hdiv] at h2 h3
    have h4 : l * (t + 1) = t * l + l := by ring
    have h5 : l * t = t * l := Nat.mul_comm _ _
    exact ⟨hxB, by omega, by omega⟩
  refine ⟨F.image (fun x => x - u + 2 * l), ?_, ?_, (u : ℤ) - 2 * l, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    have h1 := hFmem x hx
    have hxy' : x - u + 2 * l = y := hxy
    constructor <;> omega
  · have hinj : Set.InjOn (fun x => x - u + 2 * l) (F : Set ℕ) := by
      intro x hx x' hx' h
      have h1 := hFmem x hx
      have h2 := hFmem x' hx'
      have h' : x - u + 2 * l = x' - u + 2 * l := h
      omega
    rw [Finset.card_image_of_injOn hinj]
    calc B.card * l ≤ (m / l + 1) * F.card * l := Nat.mul_le_mul_right l hsum
      _ = F.card * ((m / l + 1) * l) := by ring
      _ ≤ F.card * (2 * m) := Nat.mul_le_mul_left _ hwin
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    have h1 := hFmem x hx
    have hxy' : x - u + 2 * l = y := hxy
    refine ⟨x, h1.1, ?_⟩
    omega

end OMA.E142F3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R1.H1 := by
  intro s hs k hk
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  refine ⟨72 * (8 : ℝ) ^ s, mul_pos (by norm_num) h8pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ⌈Real.exp 16⌉₊] with N hN
  intro m hm B hB hfree
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hLg]
  have hNr : Real.exp 16 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hNr
  have hL16 : 16 ≤ Lg := by rw [hLg]; exact (Real.le_log_iff_exp_le hNpos).mpr hNr
  have hLpos : 0 < Lg := by linarith
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have hNm : N < m * m := by
    have h1 : N < Nat.succ (Nat.sqrt N) * Nat.succ (Nat.sqrt N) := Nat.lt_succ_sqrt N
    have h2 : Nat.succ (Nat.sqrt N) * Nat.succ (Nat.sqrt N) ≤ m * m := Nat.mul_le_mul hm1 hm1
    exact lt_of_lt_of_le h1 h2
  have hlogm : Lg ≤ 2 * Real.log (m : ℝ) := by
    have h1 : (N : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hNm.le
    have h2 : Real.log (N : ℝ) ≤ Real.log ((m : ℝ) * m) := Real.log_le_log hNpos h1
    rw [Real.log_mul hmr.ne' hmr.ne'] at h2
    rw [hLg]
    linarith
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, j₁ = Nat.log 4 m := ⟨_, rfl⟩
  have hj₁a : 4 ^ j₁ ≤ m := by rw [hj₁]; exact Nat.pow_log_le_self 4 (by omega)
  have hj₁b : m < 4 ^ (j₁ + 1) := by
    rw [hj₁]; exact Nat.lt_pow_succ_log_self (by norm_num) m
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = j₁ / 2 := ⟨_, rfl⟩
  have hh1 : 2 * h ≤ j₁ := by omega
  have hh2 : j₁ ≤ 2 * h + 1 := by omega
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl4pos : 0 < Real.log 4 := by rw [hl4]; linarith
  have hl4le : Real.log 4 ≤ 1.4 := by rw [hl4]; linarith
  have hj₁log : Real.log (m : ℝ) ≤ ((j₁ : ℝ) + 1) * Real.log 4 := by
    have h1 : (m : ℝ) ≤ (4 : ℝ) ^ (j₁ + 1) := by exact_mod_cast hj₁b.le
    have h2 := Real.log_le_log hmr h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hj₁r : (j₁ : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hh2
  have hjh : ((j₁ : ℝ) + 1) * Real.log 4 ≤ (2 * (h : ℝ) + 2) * Real.log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) hl4pos.le
  have hexp : (2 * (h : ℝ) + 2) * Real.log 4 = 2 * ((h : ℝ) * Real.log 4) + 2 * Real.log 4 := by
    ring
  have hhlog : Lg / 8 ≤ (h : ℝ) * Real.log 4 := by linarith
  have hhcount : Lg / 12 ≤ (h : ℝ) + 1 := by
    have h3 : (2 * (h : ℝ) + 2) * Real.log 4 ≤ (2 * (h : ℝ) + 2) * 1.4 :=
      mul_le_mul_of_nonneg_left hl4le (by positivity)
    linarith
  -- the pieces
  have hpiece : ∀ j : ℕ, ∃ P : Finset ℕ, j ∈ Finset.Icc h (2 * h) →
      (∀ y ∈ P, 2 * 4 ^ j ≤ y ∧ y < 3 * 4 ^ j) ∧ B.card * 4 ^ j ≤ P.card * (2 * m) ∧
      (P : Set ℕ).IsAPOfLengthFree k := by
    intro j
    by_cases hj : j ∈ Finset.Icc h (2 * h)
    · have hj' := Finset.mem_Icc.mp hj
      have hlm : 4 ^ j ≤ m :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hj₁a
      obtain ⟨P, hP1, hP2, T, hP3⟩ := OMA.E142F3.window m (4 ^ j)
        (Nat.succ_le_of_lt (pow_pos (by norm_num) j)) hlm B hB
      refine ⟨P, fun _ => ⟨hP1, hP2, ?_⟩⟩
      apply OMA.E142F3.translate_free (B : Set ℕ) k hfree T
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hP3 y (Finset.mem_coe.mp hy)
      exact ⟨x, Finset.mem_coe.mpr hx, hxy⟩
    · exact ⟨∅, fun hcon => absurd hcon hj⟩
  choose P hP using hpiece
  have hshell : ∀ j ∈ Finset.Icc h (2 * h), ∀ y ∈ P j, 2 * 4 ^ j ≤ y ∧ y < 3 * 4 ^ j :=
    fun j hj => (hP j hj).1
  have hexcl : ∀ i ∈ Finset.Icc h (2 * h), ∀ j ∈ Finset.Icc h (2 * h), ∀ v ∈ P i,
      4 ^ j ≤ v → v < 3 * 4 ^ j → i = j := by
    intro i hi j hj v hv hlo hhi
    have h1 := hshell i hi v hv
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at h2
      omega
    · have h2 : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at h2
      omega
  have hAfree : (((Finset.Icc h (2 * h)).biUnion P : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    obtain ⟨a, d, hcard, heq⟩ := hAP
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : 2 ≤ k' := by omega
    have helem : ∀ n, n ≤ k' → a + n * d ∈ (Finset.Icc h (2 * h)).biUnion P := by
      intro n hn
      apply Finset.mem_coe.mp
      apply ht
      rw [heq]
      exact ⟨n, by exact_mod_cast Nat.lt_succ_of_le hn, by rw [smul_eq_mul]⟩
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp (helem k' le_rfl)
    have hzs := hshell j hj _ hz
    have hin : ∀ v ∈ (Finset.Icc h (2 * h)).biUnion P, 4 ^ j ≤ v → v < 3 * 4 ^ j →
        v ∈ P j := by
      intro v hv hlo hhi
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      have hij := hexcl i hi j hj v hvi hlo hhi
      rw [← hij]
      exact hvi
    have hk'd : k' * d = (k' - 1) * d + d := by
      obtain ⟨c, hc⟩ : ∃ c, k' = c + 1 := ⟨k' - 1, by omega⟩
      have hc' : k' - 1 = c := by omega
      rw [hc', hc]
      ring
    have h2d : 2 * d ≤ k' * d := Nat.mul_le_mul_right d hk2
    have hy : a + (k' - 1) * d ∈ P j :=
      hin _ (helem (k' - 1) (by omega)) (by omega) (by omega)
    have hys := hshell j hj _ hy
    have hdlt : d < 4 ^ j := by omega
    have hall : ∀ n, n ≤ k' → a + (k' - n) * d ∈ P j := by
      intro n
      induction n with
      | zero =>
        intro _
        exact hz
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hps := hshell j hj _ hprev
        have hstep : (k' - n) * d = (k' - (n + 1)) * d + d := by
          obtain ⟨c, hc⟩ : ∃ c, k' - n = c + 1 := ⟨k' - n - 1, by omega⟩
          have hc' : k' - (n + 1) = c := by omega
          rw [hc, hc']
          ring
        exact hin _ (helem (k' - (n + 1)) (by omega)) (by omega) (by omega)
    have hsub : t ⊆ (P j : Set ℕ) := by
      intro x hx
      rw [heq] at hx
      obtain ⟨n, hn, hnx⟩ := hx
      have hn' : n < k' + 1 := by exact_mod_cast hn
      have h1 := hall (k' - n) (by omega)
      have e : k' - (k' - n) = n := by omega
      rw [e] at h1
      rw [← hnx, smul_eq_mul]
      exact Finset.mem_coe.mpr h1
    exact (hP j hj).2.2 t hsub ⟨a, d, hcard, heq⟩
  refine ⟨(Finset.Icc h (2 * h)).biUnion P, hAfree, ?_⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc h (2 * h)) : Set ℕ) P := by
    intro i hi j hj hne
    show Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have h1 := hshell j (Finset.mem_coe.mp hj) v hvj
    exact hne (hexcl i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) v hvi (by omega) h1.2)
  rw [Finset.sum_biUnion hdisj]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (Lg / 8) ^ s := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Real.rpow_nonneg (by linarith) s
  have h6m : (0 : ℝ) < 6 * (m : ℝ) := by linarith
  have hper : ∀ j ∈ Finset.Icc h (2 * h), (B.card : ℝ) * κ / (6 * m) ≤
      ∑ a ∈ P j, Real.log (a : ℝ) ^ s / (a : ℝ) := by
    intro j hj
    obtain ⟨hsh, hcardP, _⟩ := hP j hj
    have hjh' : h ≤ j := (Finset.mem_Icc.mp hj).1
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    have h34pos : (0 : ℝ) < 3 * (4 : ℝ) ^ j := by positivity
    have hlogl : Lg / 8 ≤ Real.log ((4 : ℝ) ^ j) := by
      rw [Real.log_pow]
      have h1 : (h : ℝ) * Real.log 4 ≤ (j : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjh') hl4pos.le
      linarith
    have hterm : ∀ a ∈ P j, κ / (3 * (4 : ℝ) ^ j) ≤ Real.log (a : ℝ) ^ s / (a : ℝ) := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := hsh a ha
      have ha1r : (4 : ℝ) ^ j ≤ (a : ℝ) := by
        have h1 : 4 ^ j ≤ a := by omega
        exact_mod_cast h1
      have ha2r : (a : ℝ) ≤ 3 * (4 : ℝ) ^ j := by
        have h1 : a ≤ 3 * 4 ^ j := by omega
        exact_mod_cast h1
      have hapos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le h4pos ha1r
      have hloga : Lg / 8 ≤ Real.log (a : ℝ) :=
        le_trans hlogl (Real.log_le_log h4pos ha1r)
      have hpow : κ ≤ Real.log (a : ℝ) ^ s := by
        rw [hκ]; exact Real.rpow_le_rpow (by linarith) hloga hs.le
      rw [div_le_div_iff₀ h34pos hapos]
      calc κ * (a : ℝ) ≤ κ * (3 * (4 : ℝ) ^ j) := mul_le_mul_of_nonneg_left ha2r hκ0
        _ ≤ Real.log (a : ℝ) ^ s * (3 * (4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hpow h34pos.le
    have hsum : ((P j).card : ℝ) * (κ / (3 * (4 : ℝ) ^ j)) ≤
        ∑ a ∈ P j, Real.log (a : ℝ) ^ s / (a : ℝ) := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have hcr : (B.card : ℝ) * (4 : ℝ) ^ j ≤ ((P j).card : ℝ) * (2 * m) := by
      exact_mod_cast hcardP
    refine le_trans ?_ hsum
    rw [← mul_div_assoc, div_le_div_iff₀ h6m h34pos]
    calc (B.card : ℝ) * κ * (3 * (4 : ℝ) ^ j) = 3 * κ * ((B.card : ℝ) * (4 : ℝ) ^ j) := by ring
      _ ≤ 3 * κ * (((P j).card : ℝ) * (2 * m)) :=
        mul_le_mul_of_nonneg_left hcr (mul_nonneg (by norm_num) hκ0)
      _ = ((P j).card : ℝ) * κ * (6 * m) := by ring
  have htotal : ((h : ℝ) + 1) * ((B.card : ℝ) * κ / (6 * m)) ≤
      ∑ j ∈ Finset.Icc h (2 * h), ∑ a ∈ P j, Real.log (a : ℝ) ^ s / (a : ℝ) := by
    have h1 := Finset.sum_le_sum hper
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have e : ((2 * h + 1 - h : ℕ) : ℝ) = (h : ℝ) + 1 := by
      have e' : 2 * h + 1 - h = h + 1 := by omega
      rw [e', Nat.cast_add, Nat.cast_one]
    rw [e] at h1
    exact h1
  have hBm : 0 ≤ (B.card : ℝ) * κ / (6 * m) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ0) h6m.le
  have hκeq : κ = Lg ^ s / (8 : ℝ) ^ s := by
    rw [hκ]; exact Real.div_rpow hLpos.le (by norm_num) s
  have hLs : Lg ^ (1 + s) = Lg * Lg ^ s := by rw [Real.rpow_add hLpos, Real.rpow_one]
  have h72 : (0 : ℝ) ≤ 72 * (8 : ℝ) ^ s := mul_nonneg (by norm_num) h8pos.le
  have e1 : 72 * (8 : ℝ) ^ s * (Lg / 12 * ((B.card : ℝ) * (Lg ^ s / (8 : ℝ) ^ s) / (6 * m))) =
      ((8 : ℝ) ^ s / (8 : ℝ) ^ s) * ((B.card : ℝ) / m * (Lg * Lg ^ s)) := by ring
  rw [div_self h8pos.ne', one_mul] at e1
  calc (B.card : ℝ) / m * Lg ^ (1 + s)
      = 72 * (8 : ℝ) ^ s * (Lg / 12 * ((B.card : ℝ) * κ / (6 * m))) := by
        rw [hLs, hκeq]; exact e1.symm
    _ ≤ 72 * (8 : ℝ) ^ s * (((h : ℝ) + 1) * ((B.card : ℝ) * κ / (6 * m))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhcount hBm) h72
    _ ≤ 72 * (8 : ℝ) ^ s * ∑ j ∈ Finset.Icc h (2 * h), ∑ a ∈ P j,
          Real.log (a : ℝ) ^ s / (a : ℝ) := mul_le_mul_of_nonneg_left htotal h72
