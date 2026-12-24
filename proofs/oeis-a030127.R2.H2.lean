import OMAReductions.R_oeis_a030127_R2

-- Step oeis-a030127.R2.H2: hypothesis H2 of reduction oeis-a030127.R2
-- Credit: @josephabickel

namespace OeisA030127R2H2

private lemma two_pow_zmod3 (r : ℕ) :
    ((2 : ZMod 3) ^ r) = if r % 2 = 0 then 1 else 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ, ih]
    by_cases h : r % 2 = 0
    · have h' : (r + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (r + 1) % 2 = 0 := by omega
      simp [h, h']; decide

private lemma sum_Icc_split_first {α : Type*} [AddCommMonoid α] (a b : ℕ) (h : a ≤ b) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc a b, f j = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  have h1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert]
  simp only [Finset.mem_Icc]; omega

private lemma sum_Icc_split_last {α : Type*} [AddCommMonoid α] (a b : ℕ) (ha : a ≤ b) (hb : 1 ≤ b)
    (f : ℕ → α) :
    ∑ j ∈ Finset.Icc a b, f j = (∑ j ∈ Finset.Icc a (b - 1), f j) + f b := by
  cases b with
  | zero => omega
  | succ b' =>
    have h1 : Finset.Icc a (b' + 1) = insert (b' + 1) (Finset.Icc a b') := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert, add_comm]
    · simp only [Nat.add_sub_cancel]
    · simp only [Finset.mem_Icc]; omega

private lemma sum_Icc_shift_one {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j = ∑ j ∈ Finset.Icc a b, f (j + 1) := by
  refine Finset.sum_nbij' (fun x => x - 1) (fun y => y + 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro y _; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega

private def cSeq (k : ℕ) : ℕ → ZMod 3
  | 0 => 2
  | j + 1 => if (k / 2 ^ j) % 2 = 0 then cSeq k j else -cSeq k j

/-- Dyadic recursion lemma over `ZMod 3`: if `Δ k = 2`, `Δ r = 0` for `r > k`, and
`Δ r = Δ (2r) - Δ (2r + 1)` for `1 ≤ r < k`, then the sum of `Δ u` over odd `u ∈ [1, k]`
is `0` or `2` (never `1`). -/
private lemma dyadic_odd_sum_mem (k : ℕ) (hk : 1 ≤ k) (Δ : ℕ → ZMod 3)
    (hΔ_gt : ∀ r, k < r → Δ r = 0)
    (hΔ_k : Δ k = 2)
    (hΔ_rec : ∀ r, 1 ≤ r → r < k → Δ r = Δ (2 * r) - Δ (2 * r + 1)) :
    (∑ u ∈ (Finset.Icc 1 k).filter (fun u => u % 2 = 1), Δ u) = 0 ∨
    (∑ u ∈ (Finset.Icc 1 k).filter (fun u => u % 2 = 1), Δ u) = 2 := by
  have hc_nz : ∀ j, cSeq k j = 1 ∨ cSeq k j = 2 := by
    intro j
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      simp only [cSeq]
      split_ifs
      · exact ih
      · rcases ih with h | h <;> rw [h] <;> decide
  have hdiv_step : ∀ j, k / 2 ^ (j + 1) = (k / 2 ^ j) / 2 := fun j => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hdiv_mono : ∀ m j, m ≤ j → k / 2 ^ j ≤ k / 2 ^ m := fun m j hmj =>
    Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hmj) (by positivity)
  have hdiv_two : ∀ m j, m < j → 2 * (k / 2 ^ j) ≤ k / 2 ^ m := by
    intro m j hmj
    have h1 : k / 2 ^ j ≤ k / 2 ^ (m + 1) := hdiv_mono (m + 1) j hmj
    have h2 : k / 2 ^ (m + 1) = (k / 2 ^ m) / 2 := hdiv_step m
    omega
  have hΔ_above : ∀ j,
      (∀ r, k / 2 ^ (j + 1) < r → (∀ m ≤ j, r ≠ k / 2 ^ m) → Δ r = 0) ∧
      (∀ m ≤ j, 0 < k / 2 ^ m → Δ (k / 2 ^ m) = cSeq k m) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro r hr hne
        simp only [zero_add, pow_one] at hr
        have hrk : r ≠ k := by simpa using hne 0 le_rfl
        by_cases hgt : k < r
        · exact hΔ_gt r hgt
        · rw [hΔ_rec r (by omega) (by omega),
              hΔ_gt (2 * r) (by omega), hΔ_gt (2 * r + 1) (by omega), sub_self]
      · intro m hm _
        have hm0 : m = 0 := by omega
        subst hm0; simpa [cSeq] using hΔ_k
    | succ j ih =>
      have hstep : ∀ r, k / 2 ^ (j + 2) < r → r ≤ k / 2 ^ (j + 1) →
          Δ r = if r = k / 2 ^ (j + 1) then cSeq k (j + 1) else 0 := by
        intro r hr1 hr2
        have hdj : k / 2 ^ (j + 1) = (k / 2 ^ j) / 2 := hdiv_step j
        have hdj1 : k / 2 ^ (j + 2) = (k / 2 ^ (j + 1)) / 2 := hdiv_step (j + 1)
        have hrl : r < k := by
          have : 2 * (k / 2 ^ (j + 1)) ≤ k / 2 ^ 0 := hdiv_two 0 (j + 1) (by omega)
          simp only [pow_zero, Nat.div_one] at this
          omega
        rw [hΔ_rec r (by omega) hrl]
        have h2r_lo : k / 2 ^ (j + 1) < 2 * r := by omega
        have h2r1_lo : k / 2 ^ (j + 1) < 2 * r + 1 := by omega
        by_cases hreq : r = k / 2 ^ (j + 1)
        · rw [if_pos hreq]; subst hreq
          have hkj_ge2 : 2 ≤ k / 2 ^ j := by omega
          simp only [cSeq]
          by_cases hpar : (k / 2 ^ j) % 2 = 0
          · rw [if_pos hpar]
            have heq : 2 * (k / 2 ^ (j + 1)) = k / 2 ^ j := by omega
            have h1 : Δ (2 * (k / 2 ^ (j + 1))) = cSeq k j := by
              rw [heq]; exact ih.2 j le_rfl (by omega)
            have h2 : Δ (2 * (k / 2 ^ (j + 1)) + 1) = 0 := by
              apply ih.1 _ h2r1_lo
              intro m hm
              by_cases hmj : m = j
              · subst hmj; omega
              · have := hdiv_two m j (by omega)
                omega
            rw [h1, h2, sub_zero]
          · rw [if_neg hpar]
            have heq : 2 * (k / 2 ^ (j + 1)) + 1 = k / 2 ^ j := by omega
            have h1 : Δ (2 * (k / 2 ^ (j + 1))) = 0 := by
              apply ih.1 _ h2r_lo
              intro m hm
              have := hdiv_mono m j hm
              omega
            have h2 : Δ (2 * (k / 2 ^ (j + 1)) + 1) = cSeq k j := by
              rw [heq]; exact ih.2 j le_rfl (by omega)
            rw [h1, h2, zero_sub]
        · rw [if_neg hreq]
          have h1 : Δ (2 * r) = 0 := by
            apply ih.1 _ h2r_lo
            intro m hm
            have := hdiv_mono m j hm
            omega
          have h2 : Δ (2 * r + 1) = 0 := by
            apply ih.1 _ h2r1_lo
            intro m hm
            have := hdiv_mono m j hm
            omega
          rw [h1, h2, sub_self]
      refine ⟨?_, ?_⟩
      · intro r hr hne
        by_cases hle : r ≤ k / 2 ^ (j + 1)
        · rw [hstep r hr hle, if_neg (hne (j + 1) le_rfl)]
        · exact ih.1 r (by omega) (fun m hm => hne m (by omega))
      · intro m hm hpos
        by_cases hmj : m = j + 1
        · subst hmj
          have hdj1 : k / 2 ^ (j + 2) = (k / 2 ^ (j + 1)) / 2 := hdiv_step (j + 1)
          rw [hstep (k / 2 ^ (j + 1)) (by omega) le_rfl, if_pos rfl]
        · exact ih.2 m (by omega) hpos
  -- Now sum Δ u over odd u ∈ (k / 2^m, k] by induction on m
  have hsum_ind : ∀ m,
      (∀ i < m, 0 < k / 2 ^ i) →
      (∑ u ∈ (Finset.Icc (k / 2 ^ m + 1) k).filter (fun u => u % 2 = 1), Δ u) =
        if cSeq k m = 2 then (0 : ZMod 3) else 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.Icc (k / 2 ^ 0 + 1) k = ∅ := by
        rw [pow_zero, Nat.div_one, Finset.Icc_eq_empty (by omega)]
      rw [hemp, Finset.filter_empty, Finset.sum_empty]
      simp [cSeq]
    | succ m ih =>
      intro hpos
      have hm_pos : 0 < k / 2 ^ m := hpos m (by omega)
      have hdm : k / 2 ^ (m + 1) = (k / 2 ^ m) / 2 := hdiv_step m
      have hsplit : (Finset.Icc (k / 2 ^ (m + 1) + 1) k).filter (fun u => u % 2 = 1) =
          (Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1) ∪
          (Finset.Icc (k / 2 ^ m + 1) k).filter (fun u => u % 2 = 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        have hkm_le : k / 2 ^ m ≤ k := Nat.div_le_self k (2 ^ m)
        omega
      have hdisj : Disjoint
          ((Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1))
          ((Finset.Icc (k / 2 ^ m + 1) k).filter (fun u => u % 2 = 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, ih (fun i hi => hpos i (by omega))]
      have hslice_zero : ∀ u ∈ (Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1),
          u ≠ k / 2 ^ m → Δ u = 0 := by
        intro u hu hne
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu
        apply (hΔ_above m).1 u (by omega)
        intro i hi
        have := hdiv_mono i m hi
        omega
      have hval_km : Δ (k / 2 ^ m) = cSeq k m := (hΔ_above m).2 m le_rfl hm_pos
      by_cases hpar : (k / 2 ^ m) % 2 = 0
      · have hzero : ∑ u ∈ (Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1), Δ u = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          apply hslice_zero u hu
          simp only [Finset.mem_filter] at hu
          omega
        simp only [hzero, zero_add, cSeq, hpar, if_true]
      · have hmem : k / 2 ^ m ∈ (Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hsingle : ∑ u ∈ (Finset.Icc (k / 2 ^ (m + 1) + 1) (k / 2 ^ m)).filter (fun u => u % 2 = 1), Δ u = cSeq k m := by
          rw [Finset.sum_eq_single (k / 2 ^ m) hslice_zero (fun h => (h hmem).elim), hval_km]
        simp only [hsingle, cSeq, hpar, if_false]
        rcases hc_nz m with hcm | hcm <;> rw [hcm] <;> decide
  let M := Nat.log 2 k + 1
  have hM_zero : k / 2 ^ M = 0 := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) k)
  have hM_pos : ∀ i < M, 0 < k / 2 ^ i := by
    intro i hi
    have hle : 2 ^ i ≤ k :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ Nat.log 2 k)).trans
        (Nat.pow_log_le_self 2 (by omega))
    exact Nat.div_pos hle (by positivity)
  have hfin := hsum_ind M hM_pos
  rw [hM_zero, zero_add] at hfin
  rw [hfin]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Core mod-3 analysis for `n = 2k + 1` with `k ≥ 5` and `k % 3 = 2`: establishes
the recurrence `f r + f (r + 1) = f (2r) - f (2r + 1)` and proves `f 1 ≠ 0` in `ZMod 3`. -/
private lemma h2_core_mod3 (n k : ℕ) (hn_eq : n = 2 * k + 1) (hk_ge : 5 ≤ k)
    (T : ℕ → ℤ)
    (hT_init : ∀ i, i < n → T i = 1)
    (hT_rec : ∀ m, n ≤ m → m < 2 * n →
      T m = ∑ j ∈ Finset.Icc 1 k, T (m - j) * T (m - n + j))
    (hT_z3 : ∀ r, r ≤ k → ((T (n + r) : ℤ) : ZMod 3) = if r % 2 = 0 then 2 else 0) :
    let f : ℕ → ZMod 3 := fun r => ((T (2 * n - r) : ℤ) : ZMod 3)
    (∀ r, k + 1 ≤ r → r ≤ 2 * k + 1 → f r = if r % 2 = 1 then 2 else 0) ∧
    (∀ r, 1 ≤ r → r ≤ k → f r + f (r + 1) = f (2 * r) - f (2 * r + 1)) ∧
    f 1 ≠ 0 := by
  intro f
  have hT_init_z3 : ∀ i, i < n → ((T i : ℤ) : ZMod 3) = 1 := fun i hi => by
    rw [hT_init i hi]; rfl
  have hT_diff2 : ∀ u, 2 ≤ u → u ≤ n + k →
      ((T u : ℤ) : ZMod 3) - ((T (u - 2) : ℤ) : ZMod 3) =
        if u = n then 1 else if u = n + 1 then 2 else 0 := by
    intro u hu1 hu2
    by_cases hlt : u < n
    · rw [hT_init_z3 u hlt, hT_init_z3 (u - 2) (by omega), if_neg (by omega), if_neg (by omega), sub_self]
    · by_cases hun : u = n
      · rw [hun, if_pos rfl, hT_init_z3 (n - 2) (by omega), show n = n + 0 from rfl, hT_z3 0 (by omega)]
        decide
      · by_cases hun1 : u = n + 1
        · rw [hun1, if_neg (by omega), if_pos rfl, hT_init_z3 (n + 1 - 2) (by omega), hT_z3 1 (by omega)]
          decide
        · rw [if_neg hun, if_neg hun1]
          have h1 : ((T u : ℤ) : ZMod 3) = if (u - n) % 2 = 0 then 2 else 0 := by
            have h := hT_z3 (u - n) (by omega)
            rwa [show n + (u - n) = u by omega] at h
          have h2 : ((T (u - 2) : ℤ) : ZMod 3) = if (u - 2 - n) % 2 = 0 then 2 else 0 := by
            have h := hT_z3 (u - 2 - n) (by omega)
            rwa [show n + (u - 2 - n) = u - 2 by omega] at h
          rw [h1, h2]
          have hpar : (u - n) % 2 = (u - 2 - n) % 2 := by omega
          rw [hpar, sub_self]
  have hf_first : ∀ r, k + 1 ≤ r → r ≤ 2 * k + 1 → f r = if r % 2 = 1 then 2 else 0 := by
    intro r hr1 hr2
    dsimp only [f]
    have hidx : 2 * n - r = n + (n - r) := by omega
    rw [hidx, hT_z3 (n - r) (by omega)]
    have hpar : (n - r) % 2 = 0 ↔ r % 2 = 1 := by omega
    by_cases h : r % 2 = 1
    · rw [if_pos (hpar.mpr h), if_pos h]
    · rw [if_neg (fun h0 => h (hpar.mp h0)), if_neg h]
  have hf_rec : ∀ r, 1 ≤ r → r ≤ k → f r + f (r + 1) = f (2 * r) - f (2 * r + 1) := by
    intro r hr1 hrk
    set m : ℕ := 2 * n - r with hm_def
    have hm_ge : n + k + 1 ≤ m := by omega
    have hm_lt : m < 2 * n := by omega
    have hTm := hT_rec m (by omega) hm_lt
    have hTm1 := hT_rec (m - 1) (by omega) (by omega)
    rw [sum_Icc_split_first 1 k (by omega)] at hTm
    have hTm1_shift : T (m - 1) =
        (∑ j ∈ Finset.Icc 2 k, T (m - j) * T (m - n + j - 2)) +
        T (m - k - 1) * T (m - n + k - 1) := by
      rw [hTm1, sum_Icc_split_last 1 k (by omega) (by omega)]
      congr 1
      · have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1]
        rw [sum_Icc_shift_one 1 (k - 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        congr 1
        · congr 1; omega
        · congr 1; omega
      · congr 1
        · congr 1; omega
        · congr 1; omega
    have hsub_z3 : ((T m : ℤ) : ZMod 3) - ((T (m - 1) : ℤ) : ZMod 3) =
        ((T (m - 1) : ℤ) : ZMod 3) * ((T (m - n + 1) : ℤ) : ZMod 3) -
        ((T (m - k - 1) : ℤ) : ZMod 3) * ((T (m - n + k - 1) : ℤ) : ZMod 3) +
        ∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
          (((T (m - n + j) : ℤ) : ZMod 3) - ((T (m - n + j - 2) : ℤ) : ZMod 3)) := by
      have hint_eq : T m - T (m - 1) =
          T (m - 1) * T (m - n + 1) - T (m - k - 1) * T (m - n + k - 1) +
          ∑ j ∈ Finset.Icc 2 k, T (m - j) * (T (m - n + j) - T (m - n + j - 2)) := by
        have hsum_sub : ∑ j ∈ Finset.Icc 2 k, T (m - j) * (T (m - n + j) - T (m - n + j - 2)) =
            (∑ j ∈ Finset.Icc 2 k, T (m - j) * T (m - n + j)) -
            ∑ j ∈ Finset.Icc 2 k, T (m - j) * T (m - n + j - 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_sub, hTm, hTm1_shift]
        ring
      have hcast := congrArg (Int.cast (R := ZMod 3)) hint_eq
      push_cast at hcast
      exact hcast
    have hsum_simp : (∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
          (((T (m - n + j) : ℤ) : ZMod 3) - ((T (m - n + j - 2) : ℤ) : ZMod 3))) =
        ∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
          (if j = r then (1 : ZMod 3) else if j = r + 1 then 2 else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hT_diff2 (m - n + j) (by omega) (by omega)]
      have h1 : m - n + j = n ↔ j = r := by omega
      have h2 : m - n + j = n + 1 ↔ j = r + 1 := by omega
      simp only [h1, h2]
    rw [hsum_simp] at hsub_z3
    have hfr : ((T m : ℤ) : ZMod 3) = f r := rfl
    have hfr1 : ((T (m - 1) : ℤ) : ZMod 3) = f (r + 1) := rfl
    by_cases hr_one : r = 1
    · subst hr_one
      have h1 : ((T (m - n + 1) : ℤ) : ZMod 3) = 2 := by
        have : m - n + 1 = n + 0 := by omega
        rw [this, hT_z3 0 (by omega)]; decide
      have h2 : ((T (m - k - 1) : ℤ) : ZMod 3) * ((T (m - n + k - 1) : ℤ) : ZMod 3) = 0 := by
        have ha : m - k - 1 = n + (k - 1) := by omega
        have hb : m - n + k - 1 = n + (k - 2) := by omega
        rw [ha, hb, hT_z3 (k - 1) (by omega), hT_z3 (k - 2) (by omega)]
        by_cases hp : (k - 1) % 2 = 0
        · have hp' : (k - 2) % 2 ≠ 0 := by omega
          simp [hp, hp']
        · have hp' : (k - 2) % 2 = 0 := by omega
          simp [hp, hp']
      have h3 : (∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
          (if j = 1 then (1 : ZMod 3) else if j = 1 + 1 then 2 else 0)) =
          2 * f 3 := by
        rw [Finset.sum_eq_single 2]
        · have : m - 2 = 2 * n - 3 := by omega
          simp only [show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
          rw [this]; dsimp only [f]; ring
        · intro j hj hne
          rw [Finset.mem_Icc] at hj
          have h1' : j ≠ 1 := by omega
          have h2' : j ≠ 1 + 1 := by omega
          simp [h1', h2']
        · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
      rw [hfr, hfr1, h1, h2, h3] at hsub_z3
      have h3z : (3 : ZMod 3) = 0 := by decide
      calc f 1 + f 2 = (f 1 - f 2) + 2 * f 2 := by ring
        _ = (f 2 * 2 - 0 + 2 * f 3) + 2 * f 2 := by rw [hsub_z3]
        _ = f 2 - f 3 + 3 * (f 2 + f 3) := by ring
        _ = f 2 - f 3 := by rw [h3z]; ring
    · by_cases hr_k : r = k
      · have h1 : ((T (m - n + 1) : ℤ) : ZMod 3) = 1 := hT_init_z3 (m - n + 1) (by omega)
        have h2 : ((T (m - k - 1) : ℤ) : ZMod 3) * ((T (m - n + k - 1) : ℤ) : ZMod 3) = 2 := by
          have ha : m - k - 1 = n + 0 := by omega
          rw [ha, hT_z3 0 (by omega), hT_init_z3 (m - n + k - 1) (by omega)]; decide
        have h3 : (∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
            (if j = r then (1 : ZMod 3) else if j = r + 1 then 2 else 0)) = 0 := by
          rw [Finset.sum_eq_single k]
          · rw [hr_k, if_pos rfl, mul_one]
            have : m - k = n + 1 := by omega
            rw [this, hT_z3 1 (by omega)]; decide
          · intro j hj hne
            rw [Finset.mem_Icc] at hj
            have h1' : j ≠ r := by omega
            have h2' : j ≠ r + 1 := by omega
            simp [h1', h2']
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim
        rw [hfr, hfr1, h1, h2, h3] at hsub_z3
        rw [hr_k] at hsub_z3 ⊢
        have hf2k : f (2 * k) = 0 := by rw [hf_first (2 * k) (by omega) (by omega)]; simp
        have hf2k1 : f (2 * k + 1) = 2 := by rw [hf_first (2 * k + 1) (by omega) (by omega)]; simp
        rw [hf2k, hf2k1]
        have h3z : (3 : ZMod 3) = 0 := by decide
        calc f k + f (k + 1) = (f k - f (k + 1)) - f (k + 1) + 3 * f (k + 1) := by ring
          _ = (f (k + 1) * 1 - 2 + 0) - f (k + 1) + 0 * f (k + 1) := by rw [hsub_z3, h3z]
          _ = 0 - 2 := by ring
      · have h1 : ((T (m - n + 1) : ℤ) : ZMod 3) = 1 := hT_init_z3 (m - n + 1) (by omega)
        have h2 : ((T (m - k - 1) : ℤ) : ZMod 3) * ((T (m - n + k - 1) : ℤ) : ZMod 3) = 0 := by
          have ha : m - k - 1 = n + (k - r) := by omega
          have hb : m - n + k - 1 = n + (k - r - 1) := by omega
          rw [ha, hb, hT_z3 (k - r) (by omega), hT_z3 (k - r - 1) (by omega)]
          by_cases hp : (k - r) % 2 = 0
          · have hp' : (k - r - 1) % 2 ≠ 0 := by omega
            simp [hp, hp']
          · have hp' : (k - r - 1) % 2 = 0 := by omega
            simp [hp, hp']
        have h3 : (∑ j ∈ Finset.Icc 2 k, ((T (m - j) : ℤ) : ZMod 3) *
            (if j = r then (1 : ZMod 3) else if j = r + 1 then 2 else 0)) =
            f (2 * r) - f (2 * r + 1) := by
          rw [Finset.sum_eq_add r (r + 1) (by omega)]
          · have hmr : m - r = 2 * n - 2 * r := by omega
            have hmr1 : m - (r + 1) = 2 * n - (2 * r + 1) := by omega
            have hrne : r + 1 ≠ r := by omega
            simp only [if_true, if_neg hrne]
            rw [hmr, hmr1]
            dsimp only [f]
            have h3z : (3 : ZMod 3) = 0 := by decide
            calc ((T (2 * n - 2 * r) : ℤ) : ZMod 3) * 1 + ((T (2 * n - (2 * r + 1)) : ℤ) : ZMod 3) * 2
                = ((T (2 * n - 2 * r) : ℤ) : ZMod 3) - ((T (2 * n - (2 * r + 1)) : ℤ) : ZMod 3) +
                  3 * ((T (2 * n - (2 * r + 1)) : ℤ) : ZMod 3) := by ring
              _ = ((T (2 * n - 2 * r) : ℤ) : ZMod 3) - ((T (2 * n - (2 * r + 1)) : ℤ) : ZMod 3) := by
                  rw [h3z]; ring
          · intro j _ ⟨hjr, hjr1⟩
            simp [hjr, hjr1]
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
          · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
        rw [hfr, hfr1, h1, h2, h3] at hsub_z3
        have h3z : (3 : ZMod 3) = 0 := by decide
        calc f r + f (r + 1) = (f r - f (r + 1)) - f (r + 1) + 3 * f (r + 1) := by ring
          _ = (f (r + 1) * 1 - 0 + (f (2 * r) - f (2 * r + 1))) - f (r + 1) + 0 * f (r + 1) := by
              rw [hsub_z3, h3z]
          _ = f (2 * r) - f (2 * r + 1) := by ring
  let Δ : ℕ → ZMod 3 := fun r => if r ≤ k then f r - f (r + 2) else 0
  have hΔ_eq : ∀ r, 1 ≤ r → r ≤ 2 * k - 1 → Δ r = f r - f (r + 2) := by
    intro r hr1 hr2
    dsimp only [Δ]
    split_ifs with hle
    · rfl
    · rw [hf_first r (by omega) (by omega), hf_first (r + 2) (by omega) (by omega)]
      have hpar : (r + 2) % 2 = r % 2 := by omega
      rw [hpar, sub_self]
  have hΔ_gt : ∀ r, k < r → Δ r = 0 := by
    intro r hr; dsimp only [Δ]; rw [if_neg (by omega)]
  have hΔ_k : Δ k = 2 := by
    rw [hΔ_eq k (by omega) (by omega)]
    have hfk := hf_rec k (by omega) le_rfl
    have hf2k : f (2 * k) = 0 := by rw [hf_first (2 * k) (by omega) (by omega)]; simp
    have hf2k1 : f (2 * k + 1) = 2 := by rw [hf_first (2 * k + 1) (by omega) (by omega)]; simp
    rw [hf2k, hf2k1] at hfk
    have hfk12 : f (k + 1) + f (k + 2) = 2 := by
      rw [hf_first (k + 1) (by omega) (by omega), hf_first (k + 2) (by omega) (by omega)]
      by_cases hp : (k + 1) % 2 = 1
      · have hp' : (k + 2) % 2 ≠ 1 := by omega
        rw [if_pos hp, if_neg hp']; decide
      · have hp' : (k + 2) % 2 = 1 := by omega
        rw [if_neg hp, if_pos hp']; decide
    calc f k - f (k + 2) = (f k + f (k + 1)) - (f (k + 1) + f (k + 2)) := by ring
      _ = (0 - 2) - 2 := by rw [hfk, hfk12]
      _ = 2 := by decide
  have hΔ_rec : ∀ r, 1 ≤ r → r < k → Δ r = Δ (2 * r) - Δ (2 * r + 1) := by
    intro r hr1 hrk
    rw [hΔ_eq r hr1 (by omega), hΔ_eq (2 * r) (by omega) (by omega), hΔ_eq (2 * r + 1) (by omega) (by omega)]
    have h1 := hf_rec r hr1 (by omega)
    have h2 := hf_rec (r + 1) (by omega) (by omega)
    have hidx1 : 2 * (r + 1) = 2 * r + 2 := by omega
    have hidx2 : 2 * (r + 1) + 1 = 2 * r + 1 + 2 := by omega
    have hidx3 : r + 1 + 1 = r + 2 := by omega
    rw [hidx2, hidx1, hidx3] at h2
    calc f r - f (r + 2) = (f r + f (r + 1)) - (f (r + 1) + f (r + 2)) := by ring
      _ = (f (2 * r) - f (2 * r + 1)) - (f (2 * r + 2) - f (2 * r + 1 + 2)) := by rw [h1, h2]
      _ = (f (2 * r) - f (2 * r + 2)) - (f (2 * r + 1) - f (2 * r + 1 + 2)) := by ring
  have hodd_sum := dyadic_odd_sum_mem k (by omega) Δ hΔ_gt hΔ_k hΔ_rec
  let t := (k + 1) / 2
  have ht_tele : ∀ m, m ≤ t →
      (∑ i ∈ Finset.range m, Δ (2 * i + 1)) = f 1 - f (2 * m + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), hΔ_eq (2 * m + 1) (by omega) (by omega)]
      have : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by omega
      rw [this]; ring
  have hodd_eq : ∑ u ∈ (Finset.Icc 1 k).filter (fun u => u % 2 = 1), Δ u =
      ∑ i ∈ Finset.range t, Δ (2 * i + 1) := by
    symm
    refine Finset.sum_nbij' (fun i => 2 * i + 1) (fun u => (u - 1) / 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
    · intro i _; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_Icc] at hu; omega
    · intro _ _; rfl
  have hf1_ne0 : f 1 ≠ 0 := by
    have htele := ht_tele t le_rfl
    rw [← hodd_eq] at htele
    have hft : f (2 * t + 1) = 2 := by
      rw [hf_first (2 * t + 1) (by omega) (by omega)]
      have : (2 * t + 1) % 2 = 1 := by omega
      simp [this]
    rw [hft] at htele
    rcases hodd_sum with hs0 | hs2
    · rw [hs0] at htele
      have hf1 : f 1 = 2 := by
        calc f 1 = (f 1 - 2) + 2 := by ring
          _ = 0 + 2 := by rw [← htele]
          _ = 2 := by ring
      rw [hf1]; decide
    · rw [hs2] at htele
      have hf1 : f 1 = 1 := by
        calc f 1 = (f 1 - 2) + 2 := by ring
          _ = 2 + 2 := by rw [← htele]
          _ = 1 := by decide
      rw [hf1]; decide
  exact ⟨hf_first, hf_rec, hf1_ne0⟩

end OeisA030127R2H2

open OeisA030127R2H2 in
theorem OMA.solution : OMA.R_oeis_a030127_R2.H2 := by
  intro n hn hn6 S hinit hrec ⟨⟨z, hz⟩, ⟨z1, hz1⟩⟩
  set k : ℕ := n / 2 with hk_def
  have hn_eq : n = 2 * k + 1 := by omega
  have hk_ge : 5 ≤ k := by omega
  have hk_mod3 : k % 3 = 2 := by omega
  have hk_z3 : (k : ZMod 3) = 2 := by
    have h : k = 3 * (k / 3) + 2 := by omega
    conv_lhs => rw [h]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
  have hint := HannaSomos.Common.integral_before hn hinit hrec
  let T : ℕ → ℤ := fun m => if h : m < 2 * n then (hint m h).choose else 0
  have hST : ∀ m, m < 2 * n → S m = (T m : ℚ) := fun m hm => by
    simp only [T, dif_pos hm]
    exact (hint m hm).choose_spec
  have hT_init : ∀ i, i < n → T i = 1 := by
    intro i hi
    have hq : (T i : ℚ) = (1 : ℤ) := by rw [← hST i (by omega), hinit i hi]; norm_num
    exact_mod_cast hq
  have hT_rec : ∀ m, n ≤ m → m < 2 * n →
      T m = ∑ j ∈ Finset.Icc 1 k, T (m - j) * T (m - n + j) := by
    intro m hm1 hm2
    have hq : (T m : ℚ) = ((∑ j ∈ Finset.Icc 1 k, T (m - j) * T (m - n + j) : ℤ) : ℚ) := by
      rw [← hST m hm2, hrec m hm1, hinit (m - n) (by omega), div_one]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hST (m - j) (by omega), hST (m - n + j) (by omega)]
    exact_mod_cast hq
  have hT_lin : ∀ r, r ≤ k → T (n + r) = 2 ^ r * ((k : ℤ) - 1) + 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [add_zero, hT_rec n le_rfl (by omega)]
      have hterm : ∀ j ∈ Finset.Icc 1 k, T (n - j) * T (n - n + j) = 1 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n - j) (by omega), hT_init (n - n + j) (by omega), one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one, pow_zero, one_mul]
      omega
    | succ r ih =>
      intro hr
      have h_prev : T (n + r) = ∑ j ∈ Finset.Icc 1 k, T (n + r - j) := by
        rw [hT_rec (n + r) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + r - n + j) (by omega), mul_one]
      have h_curr : T (n + (r + 1)) = ∑ j ∈ Finset.Icc 1 k, T (n + r + 1 - j) := by
        rw [hT_rec (n + (r + 1)) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + (r + 1) - n + j) (by omega), mul_one]
        rfl
      rw [sum_Icc_split_first 1 k (by omega)] at h_curr
      have hshift : ∑ j ∈ Finset.Icc 2 k, T (n + r + 1 - j) =
          ∑ j ∈ Finset.Icc 1 (k - 1), T (n + r - j) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1]
        rw [sum_Icc_shift_one 1 (k - 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; omega
      rw [sum_Icc_split_last 1 k (by omega) (by omega)] at h_prev
      have hlast : T (n + r - k) = 1 := hT_init (n + r - k) (by omega)
      have hfirst : T (n + r + 1 - 1) = T (n + r) := rfl
      have hstep : T (n + (r + 1)) = 2 * T (n + r) - 1 := by
        rw [h_curr, hfirst, hshift]
        linarith [h_prev, hlast]
      rw [hstep, ih (by omega), pow_succ']
      ring
  have hT_z3 : ∀ r, r ≤ k → ((T (n + r) : ℤ) : ZMod 3) = if r % 2 = 0 then 2 else 0 := by
    intro r hr
    rw [hT_lin r hr]
    push_cast
    rw [hk_z3, two_pow_zmod3 r]
    split_ifs <;> decide
  let f : ℕ → ZMod 3 := fun r => ((T (2 * n - r) : ℤ) : ZMod 3)
  obtain ⟨hf_first, hf_rec, hf1_ne0⟩ := h2_core_mod3 n k hn_eq hk_ge T hT_init hT_rec hT_z3
  change ∀ r, k + 1 ≤ r → r ≤ 2 * k + 1 → f r = if r % 2 = 1 then 2 else 0 at hf_first
  change ∀ r, 1 ≤ r → r ≤ k → f r + f (r + 1) = f (2 * r) - f (2 * r + 1) at hf_rec
  change f 1 ≠ 0 at hf1_ne0
  let num2n : ℤ := ∑ j ∈ Finset.Icc 1 k, T (2 * n - j) * T (n + j)
  have hkz : (k : ℤ) * z = num2n := by
    have hSn : S n = (k : ℚ) := by
      rw [hST n (by omega)]
      have hTn : T n = k := by simpa using hT_lin 0 (by omega)
      rw [hTn]; norm_cast
    have hk_ne : (k : ℚ) ≠ 0 := by positivity
    have hrec2n := hrec (2 * n) (by omega)
    rw [hz, show 2 * n - n = n by omega, hSn] at hrec2n
    have hmul : (z : ℚ) * (k : ℚ) = ∑ j ∈ Finset.Icc 1 k, S (2 * n - j) * S (n + j) := by
      rw [hrec2n, div_mul_cancel₀ _ hk_ne]
    have hq : (((k : ℤ) * z : ℤ) : ℚ) = (num2n : ℚ) := by
      have hsum : ∑ j ∈ Finset.Icc 1 k, S (2 * n - j) * S (n + j) = (num2n : ℚ) := by
        simp only [num2n]; push_cast
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hST (2 * n - j) (by omega), hST (n + j) (by omega)]
      push_cast; linarith [hmul, hsum]
    exact_mod_cast hq
  have hnum2n_z3 : (num2n : ZMod 3) = f 1 := by
    have h1 : num2n = T (2 * n - 1) * T (n + 1) +
        ∑ j ∈ Finset.Icc 2 k, T (2 * n - j) * T (n + j) := by
      dsimp only [num2n]; exact sum_Icc_split_first 1 k (by omega) _
    have h2 : T (2 * n - 1) = (∑ j ∈ Finset.Icc 1 (k - 1), T (2 * n - 1 - j) * T (n - 1 + j)) +
        T (2 * n - 1 - k) * T (n - 1 + k) := by
      rw [hT_rec (2 * n - 1) (by omega) (by omega), sum_Icc_split_last 1 k (by omega) (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_; congr 2; omega
      · congr 1; congr 1; omega
    have hcast1 : (num2n : ZMod 3) = ((T (2 * n - 1) : ℤ) : ZMod 3) * ((T (n + 1) : ℤ) : ZMod 3) +
        ∑ j ∈ Finset.Icc 2 k, ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3) := by
      rw [h1]; push_cast; rfl
    have hcast2 : f 1 = (∑ j ∈ Finset.Icc 1 (k - 1), ((T (2 * n - 1 - j) : ℤ) : ZMod 3) *
          ((T (n - 1 + j) : ℤ) : ZMod 3)) +
        ((T (2 * n - 1 - k) : ℤ) : ZMod 3) * ((T (n - 1 + k) : ℤ) : ZMod 3) := by
      dsimp only [f]; rw [h2]; push_cast; rfl
    have hTn1 : ((T (n + 1) : ℤ) : ZMod 3) = 0 := by rw [hT_z3 1 (by omega)]; decide
    have hlast0 : ((T (2 * n - 1 - k) : ℤ) : ZMod 3) * ((T (n - 1 + k) : ℤ) : ZMod 3) = 0 := by
      have ha : 2 * n - 1 - k = n + k := by omega
      have hb : n - 1 + k = n + (k - 1) := by omega
      rw [ha, hb, hT_z3 k le_rfl, hT_z3 (k - 1) (by omega)]
      by_cases hp : k % 2 = 0
      · have hp' : (k - 1) % 2 ≠ 0 := by omega
        simp [hp, hp']
      · have hp' : (k - 1) % 2 = 0 := by omega
        simp [hp, hp']
    have hmid : (∑ j ∈ Finset.Icc 2 k, ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3)) =
        ∑ j ∈ Finset.Icc 1 (k - 1), ((T (2 * n - 1 - j) : ℤ) : ZMod 3) * ((T (n - 1 + j) : ℤ) : ZMod 3) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [sum_Icc_shift_one 1 (k - 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have ha : 2 * n - (j + 1) = 2 * n - 1 - j := by omega
      have hb : n - 1 + j = n + (j - 1) := by omega
      rw [ha, hb, hT_z3 (j + 1) (by omega), hT_z3 (j - 1) (by omega)]
      have hpar : (j + 1) % 2 = (j - 1) % 2 := by omega
      rw [hpar]
    rw [hcast1, hTn1, mul_zero, zero_add, hmid, hcast2, hlast0, add_zero]
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  have hz_z3 : (z : ZMod 3) = 2 * f 1 := by
    have h := congrArg (Int.cast (R := ZMod 3)) hkz
    push_cast at h
    rw [hk_z3, hnum2n_z3] at h
    calc (z : ZMod 3) = (2 * 2) * (z : ZMod 3) := by rw [h22, one_mul]
      _ = 2 * (2 * (z : ZMod 3)) := by ring
      _ = 2 * f 1 := by rw [h]
  let num2n1 : ℤ := z * T (n + 2) + ∑ j ∈ Finset.Icc 2 k, T (2 * n + 1 - j) * T (n + 1 + j)
  have h2k1_z1 : (2 * (k : ℤ) - 1) * z1 = num2n1 := by
    have hSn1 : S (n + 1) = ((2 * (k : ℤ) - 1 : ℤ) : ℚ) := by
      rw [hST (n + 1) (by omega), hT_lin 1 (by omega)]
      push_cast; ring
    have hne : ((2 * (k : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (2 * (k : ℤ) - 1 : ℤ) := by
        exact_mod_cast (by omega : (0 : ℤ) < 2 * (k : ℤ) - 1)
      linarith
    have hrec2n1 := hrec (2 * n + 1) (by omega)
    rw [hz1, show 2 * n + 1 - n = n + 1 by omega, hSn1] at hrec2n1
    have hmul : (z1 : ℚ) * ((2 * (k : ℤ) - 1 : ℤ) : ℚ) =
        ∑ j ∈ Finset.Icc 1 k, S (2 * n + 1 - j) * S (n + 1 + j) := by
      rw [hrec2n1, div_mul_cancel₀ _ hne]
    have hsum : ∑ j ∈ Finset.Icc 1 k, S (2 * n + 1 - j) * S (n + 1 + j) = (num2n1 : ℚ) := by
      rw [sum_Icc_split_first 1 k (by omega)]
      simp only [num2n1]; push_cast
      congr 1
      · rw [hz, show n + 1 + 1 = n + 2 by omega, hST (n + 2) (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hST (2 * n + 1 - j) (by omega), hST (n + 1 + j) (by omega)]
    have hq : (((2 * (k : ℤ) - 1) * z1 : ℤ) : ℚ) = (num2n1 : ℚ) := by
      push_cast at hmul ⊢; linarith [hmul, hsum]
    exact_mod_cast hq
  have htail_eq : (∑ j ∈ Finset.Icc 2 k, ((T (2 * n + 1 - j) : ℤ) : ZMod 3) *
        ((T (n + 1 + j) : ℤ) : ZMod 3)) = (num2n : ZMod 3) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    rw [sum_Icc_shift_one 1 (k - 1), sum_Icc_split_last 1 (k - 1) (by omega) (by omega)]
    have hnum_split : (num2n : ZMod 3) =
        (∑ j ∈ Finset.Icc 1 (k - 2), ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3)) +
        ((T (2 * n - (k - 1)) : ℤ) : ZMod 3) * ((T (n + (k - 1)) : ℤ) : ZMod 3) +
        ((T (2 * n - k) : ℤ) : ZMod 3) * ((T (n + k) : ℤ) : ZMod 3) := by
      dsimp only [num2n]
      rw [sum_Icc_split_last 1 k (by omega) (by omega),
          sum_Icc_split_last 1 (k - 1) (by omega) (by omega)]
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2]; push_cast; rfl
    rw [hnum_split]
    have hbulk : (∑ j ∈ Finset.Icc 1 (k - 1 - 1),
          ((T (2 * n + 1 - (j + 1)) : ℤ) : ZMod 3) * ((T (n + 1 + (j + 1)) : ℤ) : ZMod 3)) =
        ∑ j ∈ Finset.Icc 1 (k - 2), ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3) := by
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have ha : 2 * n + 1 - (j + 1) = 2 * n - j := by omega
      have hb : n + 1 + (j + 1) = n + (j + 2) := by omega
      rw [ha, hb, hT_z3 (j + 2) (by omega), hT_z3 j (by omega)]
      have hpar : (j + 2) % 2 = j % 2 := by omega
      rw [hpar]
    rw [hbulk]
    have hfk := hf_rec k (by omega) le_rfl
    have hfkm1 := hf_rec (k - 1) (by omega) (by omega)
    have hf2k : f (2 * k) = 0 := by rw [hf_first (2 * k) (by omega) (by omega)]; simp
    have hf2k1 : f (2 * k + 1) = 2 := by rw [hf_first (2 * k + 1) (by omega) (by omega)]; simp
    have hf2km2 : f (2 * (k - 1)) = 0 := by
      rw [hf_first (2 * (k - 1)) (by omega) (by omega)]; simp
    have hf2km1 : f (2 * (k - 1) + 1) = 2 := by
      rw [hf_first (2 * (k - 1) + 1) (by omega) (by omega)]; simp
    rw [hf2k, hf2k1] at hfk
    rw [show k - 1 + 1 = k by omega, hf2km2, hf2km1] at hfkm1
    have hfk_eq : f k = 1 - f (k + 1) := by
      have h02 : (0 : ZMod 3) - 2 = 1 := by decide
      calc f k = (f k + f (k + 1)) - f (k + 1) := by ring
        _ = (0 - 2) - f (k + 1) := by rw [hfk]
        _ = 1 - f (k + 1) := by rw [h02]
    have hfkm1_eq : f (k - 1) = f (k + 1) := by
      have h02 : (0 : ZMod 3) - 2 = 1 := by decide
      calc f (k - 1) = (f (k - 1) + f k) - f k := by ring
        _ = (0 - 2) - (1 - f (k + 1)) := by rw [hfkm1, hfk_eq]
        _ = 1 - (1 - f (k + 1)) := by rw [h02]
        _ = f (k + 1) := by ring
    have hfa : ((T (2 * n + 1 - (k - 1 + 1)) : ℤ) : ZMod 3) = f (k - 1) := by
      dsimp only [f]; congr 2; omega
    have hfb : ((T (n + 1 + (k - 1 + 1)) : ℤ) : ZMod 3) = f k := by
      dsimp only [f]; congr 2; omega
    have hfc : ((T (2 * n - (k - 1)) : ℤ) : ZMod 3) = f (k - 1) := rfl
    have hfd : ((T (n + (k - 1)) : ℤ) : ZMod 3) = f (k + 2) := by
      dsimp only [f]; congr 2; omega
    have hfe : ((T (2 * n - k) : ℤ) : ZMod 3) = f k := rfl
    have hff : ((T (n + k) : ℤ) : ZMod 3) = f (k + 1) := by
      dsimp only [f]; congr 2; omega
    rw [hfa, hfb, hfc, hfd, hfe, hff, hfkm1_eq, hfk_eq]
    have hfk1_cases : (f (k + 1) = 2 ∧ f (k + 2) = 0) ∨ (f (k + 1) = 0 ∧ f (k + 2) = 2) := by
      rw [hf_first (k + 1) (by omega) (by omega), hf_first (k + 2) (by omega) (by omega)]
      by_cases hp : (k + 1) % 2 = 1
      · have hp' : (k + 2) % 2 ≠ 1 := by omega
        exact Or.inl ⟨by rw [if_pos hp], by rw [if_neg hp']⟩
      · have hp' : (k + 2) % 2 = 1 := by omega
        exact Or.inr ⟨by rw [if_neg hp], by rw [if_pos hp']⟩
    rcases hfk1_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; ring_nf
    · rw [h1, h2]; ring_nf
  have hnum2n1_z3 : (num2n1 : ZMod 3) = 0 := by
    have h := congrArg (Int.cast (R := ZMod 3)) h2k1_z1
    rw [← h]
    push_cast
    have h0 : ((2 : ZMod 3) * (k : ZMod 3) - 1) = 0 := by rw [hk_z3]; decide
    rw [h0, zero_mul]
  have hnum2n1_val : (num2n1 : ZMod 3) = 2 * f 1 := by
    have hcast : (num2n1 : ZMod 3) = (z : ZMod 3) * ((T (n + 2) : ℤ) : ZMod 3) +
        ∑ j ∈ Finset.Icc 2 k, ((T (2 * n + 1 - j) : ℤ) : ZMod 3) * ((T (n + 1 + j) : ℤ) : ZMod 3) := by
      dsimp only [num2n1]; push_cast; rfl
    have hTn2 : ((T (n + 2) : ℤ) : ZMod 3) = 2 := by rw [hT_z3 2 (by omega)]; decide
    rw [hcast, hTn2, htail_eq, hz_z3, hnum2n_z3]
    have h3z : (3 : ZMod 3) = 0 := by decide
    calc 2 * f 1 * 2 + f 1 = 2 * f 1 + 3 * f 1 := by ring
      _ = 2 * f 1 := by rw [h3z]; ring
  rw [hnum2n1_z3] at hnum2n1_val
  apply hf1_ne0
  calc f 1 = (2 * 2) * f 1 := by rw [h22, one_mul]
    _ = 2 * (2 * f 1) := by ring
    _ = 2 * 0 := by rw [← hnum2n1_val]
    _ = 0 := by ring
