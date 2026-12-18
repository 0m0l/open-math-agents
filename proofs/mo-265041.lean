import OMAStatements.S_mo_265041
import Mathlib

open MeasureTheory OMA.S_mo_265041

theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  intro μ _ Q hatom hint h0 hall
  have mass : ∀ i, ∑ x ∈ (Q i).support, Q i x = 1 := by
    intro i
    have h := h0 i 1 (by simp)
    simpa [Finsupp.sum] using h
  have g1 : ∀ (l : ℕ) (y : ℝ), grid Q 1 l (fun _ => y) = Q l y := by
    intro l y
    show ∑ k ∈ Finset.range (l+1), delta Q k y * 1 = Q l y
    induction l with
    | zero => simp [delta]
    | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [delta]
      ring
  by_cases hneg : ∃ y, Q 0 y < 0
  · obtain ⟨y, hy⟩ := hneg
    exact ⟨1, 0, fun _ => y, by rw [g1]; exact hy⟩
  have hpos : ∀ y, 0 ≤ Q 0 y := fun y => le_of_not_gt (fun h => hneg ⟨y, h⟩)
  have hne : ∃ i, Q i ≠ Q 0 := by
    by_contra hc
    have heq : ∀ i, Q i = Q 0 := fun i => by_contra (fun h => hc ⟨i, h⟩)
    set s := (Q 0).support with hs
    set p : Polynomial ℝ := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)^2 with hp
    have ev : ∀ x, p.eval x = ∏ a ∈ s, (x - a)^2 := by
      intro x; simp [hp, Polynomial.eval_prod]
    obtain ⟨i, hi⟩ := hall p.natDegree
    have h := hi p le_rfl
    rw [heq i] at h
    have hz : (Q 0).sum (fun x w => w * p.eval x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have : p.eval x = 0 := by
        rw [ev]
        exact Finset.prod_eq_zero hx (by simp)
      simp [this]
    rw [hz] at h
    have hnn : 0 ≤ fun x => p.eval x := by
      intro x
      show 0 ≤ p.eval x
      rw [ev]
      exact Finset.prod_nonneg (fun a _ => sq_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hint p)).mp h.symm
    have hsub : ∀ᵐ x ∂μ, x ∈ (s : Set ℝ) := by
      filter_upwards [hae] with x hx
      have hx' : p.eval x = 0 := hx
      rw [ev, Finset.prod_eq_zero_iff] at hx'
      obtain ⟨a, ha, h2⟩ := hx'
      have : x - a = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
      rw [sub_eq_zero.mp this]
      exact ha
    have hn : ∀ᵐ x ∂μ, x ∉ (s : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp (hatom s)
    have : ∀ᵐ x ∂μ, False := by
      filter_upwards [hsub, hn] with x h1 h2
      exact h2 h1
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
    exact IsProbabilityMeasure.ne_zero μ this
  classical
  set i := Nat.find hne with hidef
  have hi : Q i ≠ Q 0 := Nat.find_spec hne
  have hmin : ∀ k < i, Q k = Q 0 := fun k hk => by_contra (Nat.find_min hne hk)
  have hi0 : i ≠ 0 := fun h => hi (by rw [h])
  have hy : ∃ y, Q i y < Q 0 y := by
    by_contra hc
    have hge : ∀ y, 0 ≤ (Q i - Q 0) y := by
      intro y
      rw [Finsupp.sub_apply, sub_nonneg]
      exact le_of_not_gt (fun h => hc ⟨y, h⟩)
    have hsum : (Q i - Q 0).sum (fun _ w => w) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
      simp only [Finsupp.sum, mass]
      ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hge y)).mp hsum
    apply hi
    rw [← sub_eq_zero]
    ext y
    by_cases h : y ∈ (Q i - Q 0).support
    · exact hz y h
    · exact Finsupp.notMem_support_iff.mp h
  obtain ⟨y, hy⟩ := hy
  rcases (hpos y).lt_or_eq with hq | hq
  swap
  · exact ⟨1, i, fun _ => y, by rw [g1]; linarith⟩
  set q := Q 0 y with hqd
  set d := Q i y - q with hdd
  have hd : d < 0 := by rw [hdd]; linarith
  have d0 : delta Q 0 y = q := rfl
  have dmid : ∀ k, k ≠ 0 → k < i → delta Q k y = 0 := by
    intro k hk hki
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    show Q (j+1) y - Q j y = 0
    rw [hmin (j+1) hki, hmin j (by omega), sub_self]
  have di : delta Q i y = d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [hdd, hqd, hj]
    show Q (j+1) y - Q j y = Q (j+1) y - Q 0 y
    rw [hmin j (by omega)]
  have hrec : ∀ n l, grid Q (n+1) l (fun _ => y)
      = ∑ k ∈ Finset.range (l+1), delta Q k y * grid Q n (l-k) (fun _ => y) := fun _ _ => rfl
  have low : ∀ n l, l < i → grid Q n l (fun _ => y) = q^n := by
    intro n
    induction n with
    | zero => intro l _; simp [grid]
    | succ n ih =>
      intro l hl
      rw [hrec, Finset.sum_eq_single 0]
      · rw [d0, Nat.sub_zero, ih l hl, pow_succ']
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        rw [dmid k hk0 (by omega), zero_mul]
      · simp
  have top : ∀ n : ℕ, grid Q (n+1) i (fun _ => y) = q^n * (q + (n+1) * d) := by
    have step : ∀ n, grid Q (n+1) i (fun _ => y)
        = q * grid Q n i (fun _ => y) + d * q^n := by
      intro n
      rw [hrec, Finset.sum_eq_add 0 i (Ne.symm hi0)]
      · rw [d0, di, Nat.sub_zero, Nat.sub_self, low n 0 (Nat.pos_of_ne_zero hi0)]
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        rw [dmid k hk0.1 (by have := hk0.2; omega), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    intro n
    induction n with
    | zero =>
      rw [step]
      simp [grid]
    | succ n ih =>
      rw [step, ih]
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (q / (-d))
  refine ⟨n+1, i, fun _ => y, ?_⟩
  rw [top]
  apply mul_neg_of_pos_of_neg (pow_pos hq n)
  rw [div_lt_iff₀ (by linarith)] at hn
  nlinarith
