import OMAReductions.R_oeis_a222761_R1

-- Step oeis-a222761.R1.H3: hypothesis H3 of reduction oeis-a222761.R1
-- Credit: @survexman
-- H3 := ∀ k : ℕ, 0 < k → k ≤ 5040 →   (sigmaNat k : ℝ) ≤ harmonicR k + Real.exp (harmonicR k) * Real.log (harmonicR k)
-- Method: one kernel-checked certificate loop over k = 1..5040 with scaled-integer lower bounds
-- a ≤ 2^30·H_k, e ≤ 2^30·exp(H_k) (Taylor-12 lower bound of exp(1/n) per step) and
-- log H_k ≥ j/1025 whenever (1025/1024)^j ≤ H_k; sigma via the d ↔ k/d pairing over d ≤ √k.

open OMA.S_oeis_a222761

namespace A222

def cS : ℕ := 1073741824
def cM : ℕ := 1024

def tP (n : ℕ) : ℕ :=
  479001600 * n ^ 12 + 479001600 * n ^ 11 + 239500800 * n ^ 10 + 79833600 * n ^ 9 +
  19958400 * n ^ 8 + 3991680 * n ^ 7 + 665280 * n ^ 6 + 95040 * n ^ 5 + 11880 * n ^ 4 +
  1320 * n ^ 3 + 132 * n ^ 2 + 12 * n + 1

def tQ (n : ℕ) : ℕ := 479001600 * n ^ 12

def gd (k d : ℕ) : ℕ := if k % d = 0 then (if d * d = k then d else d + k / d) else 0

def sloop (k n : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + gd k (i + 1)) n

def go (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ => false)
    (fun _ ih k s a e j U =>
      if (U * (cM + 1) + (cM - 1)) / cM ≤ a then ih k s a e (j + 1) ((U * (cM + 1) + (cM - 1)) / cM)
      else if sloop k s * cS * (cM + 1) ≤ a * (cM + 1) + e * j then
        (if 5040 ≤ k then true else
          ih (k + 1) (if (s + 1) * (s + 1) ≤ k + 1 then s + 1 else s) (a + cS / (k + 1))
            (e * tP (k + 1) / tQ (k + 1)) j U)
      else false) f

theorem go_succ (f k s a e j U : ℕ) : go (f + 1) k s a e j U =
    (if (U * (cM + 1) + (cM - 1)) / cM ≤ a then go f k s a e (j + 1) ((U * (cM + 1) + (cM - 1)) / cM)
      else if sloop k s * cS * (cM + 1) ≤ a * (cM + 1) + e * j then
        (if 5040 ≤ k then true else
          go f (k + 1) (if (s + 1) * (s + 1) ≤ k + 1 then s + 1 else s) (a + cS / (k + 1))
            (e * tP (k + 1) / tQ (k + 1)) j U)
      else false) := rfl

theorem go_zero (k s a e j U : ℕ) : go 0 k s a e j U = false := rfl

/-- sum of divisors via pairing d ↔ k/d over d ≤ √k -/
def sig2 (k : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (Nat.sqrt k), if d ∣ k then (if d * d = k then d else d + k / d) else 0

theorem sq_large_reflect (k d : ℕ) (hk : 0 < k) (hd : d ∈ k.divisors) :
    (k < (k / d) * (k / d)) ↔ d * d < k := by
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  obtain ⟨e, rfl⟩ := hdk
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  rw [Nat.mul_div_cancel_left e hd0]
  constructor
  · intro h
    have : d < e := by
      by_contra h'
      have : e * e ≤ d * e := Nat.mul_le_mul_right e (Nat.le_of_not_lt h')
      omega
    exact Nat.mul_lt_mul_of_pos_left this hd0
  · intro h
    have : d < e := by
      by_contra h'
      have : d * e ≤ d * d := Nat.mul_le_mul_left d (Nat.le_of_not_lt h')
      omega
    have : d * e < e * e := Nat.mul_lt_mul_of_pos_right this he0
    exact this

theorem sigmaNat_eq_sig2 (k : ℕ) : sigmaNat k = sig2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sigmaNat, sig2]
  have hset : (Finset.Icc 1 (Nat.sqrt k)).filter (· ∣ k) =
      k.divisors.filter (fun d => d * d ≤ k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.le_sqrt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, hk.ne'⟩, h2⟩
    · rintro ⟨⟨h3, -⟩, h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h3 hk, h2⟩, h3⟩
  have hsplit : sigmaNat k = ∑ d ∈ k.divisors, (if d * d ≤ k then d else 0) +
      ∑ d ∈ k.divisors, (if k < d * d then d else 0) := by
    unfold sigmaNat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h : d * d ≤ k
    · rw [if_pos h, if_neg (by omega)]; simp
    · rw [if_neg h, if_pos (by omega)]; simp
  have hrefl : ∑ d ∈ k.divisors, (if k < d * d then d else 0) =
      ∑ d ∈ k.divisors, (if d * d < k then k / d else 0) := by
    rw [← Nat.sum_div_divisors k (fun d => if k < d * d then d else 0)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [sq_large_reflect k d hk hd]
  rw [hsplit, hrefl, ← Finset.sum_add_distrib]
  unfold sig2
  rw [← Finset.sum_filter, hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  by_cases h1 : d * d ≤ k
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : d * d = k
    · rw [if_pos h2, if_neg (by omega)]; simp
    · rw [if_neg h2, if_pos (by omega)]
  · rw [if_neg h1, if_neg h1, if_neg (by omega)]; simp

theorem sloop_eq_sum (k n : ℕ) : sloop k n =
    ∑ d ∈ Finset.Icc 1 n, (if d ∣ k then (if d * d = k then d else d + k / d) else 0) := by
  induction n with
  | zero => simp [sloop]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    show sloop k n + gd k (n + 1) = _
    simp only [gd, Nat.dvd_iff_mod_eq_zero]

theorem sloop_eq (k s : ℕ) (h1 : s * s ≤ k) (h2 : k < (s + 1) * (s + 1)) :
    sloop k s = sigmaNat k := by
  have hs : s = Nat.sqrt k := Nat.eq_sqrt.mpr ⟨h1, h2⟩
  rw [sloop_eq_sum, sigmaNat_eq_sig2]
  unfold sig2
  rw [← hs]

noncomputable def FF (k : ℕ) : ℝ :=
  harmonicR k + Real.exp (harmonicR k) * Real.log (harmonicR k)

theorem harm_succ (k : ℕ) : harmonicR (k + 1) = harmonicR k + 1 / ((k : ℝ) + 1) := by
  unfold harmonicR; rw [Finset.sum_range_succ]

theorem harm_one : harmonicR 1 = 1 := by
  simp [harmonicR]

theorem harm_ge_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ harmonicR k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [harm_one]
    · rw [harm_succ]
      have := ih h
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith

theorem tP_le (n : ℕ) (hn : 1 ≤ n) : (tP n : ℝ) / (tQ n) ≤ Real.exp (1 / (n : ℝ)) := by
  have hx : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h := Real.sum_le_exp_of_nonneg hx 13
  refine le_trans (le_of_eq ?_) h
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, tP, tQ]
  push_cast
  field_simp
  ring

def Inv (k s a e j U : ℕ) : Prop :=
  1 ≤ k ∧ s * s ≤ k ∧ k < (s + 1) * (s + 1) ∧ (a : ℝ) ≤ cS * harmonicR k ∧
    (e : ℝ) ≤ cS * Real.exp (harmonicR k) ∧ (cS : ℝ) * ((1025 : ℝ) / 1024) ^ j ≤ U ∧ U ≤ a

theorem key (k s a e j U : ℕ) (hI : Inv k s a e j U)
    (hc : sloop k s * cS * (cM + 1) ≤ a * (cM + 1) + e * j) :
    (sigmaNat k : ℝ) ≤ FF k := by
  obtain ⟨hk, hs1, hs2, ha, he, hU, hUa⟩ := hI
  rw [sloop_eq k s hs1 hs2] at hc
  have hH := harm_ge_one k hk
  set H := harmonicR k with hHdef
  have hc' : (sigmaNat k : ℝ) * cS * 1025 ≤ (a : ℝ) * 1025 + (e : ℝ) * j := by
    have : ((sigmaNat k * cS * (cM + 1) : ℕ) : ℝ) ≤ ((a * (cM + 1) + e * j : ℕ) : ℝ) := by
      exact_mod_cast hc
    simpa [cM] using this
  have hcS : (0 : ℝ) < cS := by norm_num [cS]
  -- r^j ≤ H
  have hUa' : (U : ℝ) ≤ a := by exact_mod_cast hUa
  have hrj : ((1025 : ℝ) / 1024) ^ j ≤ H := by
    have : (cS : ℝ) * ((1025 : ℝ) / 1024) ^ j ≤ cS * H := by linarith
    exact le_of_mul_le_mul_left this hcS
  -- log H ≥ j / 1025
  have hlog : (j : ℝ) / 1025 ≤ Real.log H := by
    have h1 : Real.log (((1025 : ℝ) / 1024) ^ j) ≤ Real.log H :=
      Real.log_le_log (by positivity) hrj
    rw [Real.log_pow] at h1
    have h2 : 1 - ((1025 : ℝ) / 1024)⁻¹ ≤ Real.log ((1025 : ℝ) / 1024) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h3 : (j : ℝ) * (1 - ((1025 : ℝ) / 1024)⁻¹) ≤ (j : ℝ) * Real.log ((1025 : ℝ) / 1024) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (j : ℝ) * (1 - ((1025 : ℝ) / 1024)⁻¹) = (j : ℝ) / 1025 := by ring
    linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / 1025 := by positivity
  have he0 : (0 : ℝ) ≤ (e : ℝ) := by positivity
  have hprod : (e : ℝ) * ((j : ℝ) / 1025) ≤ (cS * Real.exp H) * Real.log H :=
    mul_le_mul he hlog hj0 (by positivity)
  unfold FF
  rw [← hHdef]
  have hfin : (sigmaNat k : ℝ) * cS * 1025 ≤ (H + Real.exp H * Real.log H) * cS * 1025 := by
    have : (e : ℝ) * j = 1025 * ((e : ℝ) * ((j : ℝ) / 1025)) := by ring
    nlinarith
  have hpos : (0 : ℝ) < (cS : ℝ) * 1025 := by positivity
  have hfin2 : (sigmaNat k : ℝ) * ((cS : ℝ) * 1025) ≤
      (H + Real.exp H * Real.log H) * ((cS : ℝ) * 1025) := by
    rw [← mul_assoc, ← mul_assoc]; exact hfin
  exact le_of_mul_le_mul_right hfin2 hpos

theorem inv_adv (k s a e j U : ℕ) (hI : Inv k s a e j U)
    (h : (U * (cM + 1) + (cM - 1)) / cM ≤ a) :
    Inv k s a e (j + 1) ((U * (cM + 1) + (cM - 1)) / cM) := by
  obtain ⟨hk, hs1, hs2, ha, he, hU, hUa⟩ := hI
  refine ⟨hk, hs1, hs2, ha, he, ?_, h⟩
  have hn : U * 1025 ≤ (U * (cM + 1) + (cM - 1)) / cM * 1024 := by
    simp only [cM]; omega
  have hn' : (U : ℝ) * 1025 ≤ (((U * (cM + 1) + (cM - 1)) / cM : ℕ) : ℝ) * 1024 := by
    exact_mod_cast hn
  rw [pow_succ]
  have : (cS : ℝ) * ((1025 : ℝ) / 1024) ^ j * ((1025 : ℝ) / 1024) ≤ (U : ℝ) * ((1025 : ℝ) / 1024) :=
    mul_le_mul_of_nonneg_right hU (by norm_num)
  have h2 : (U : ℝ) * ((1025 : ℝ) / 1024) ≤ (((U * (cM + 1) + (cM - 1)) / cM : ℕ) : ℝ) := by
    linarith
  linarith

theorem inv_next (k s a e j U : ℕ) (hI : Inv k s a e j U) :
    Inv (k + 1) (if (s + 1) * (s + 1) ≤ k + 1 then s + 1 else s) (a + cS / (k + 1))
      (e * tP (k + 1) / tQ (k + 1)) j U := by
  obtain ⟨hk, hs1, hs2, ha, he, hU, hUa⟩ := hI
  refine ⟨by omega, ?_, ?_, ?_, ?_, hU, ?_⟩
  · split_ifs with h
    · exact h
    · omega
  · split_ifs with h
    · nlinarith
    · omega
  · rw [harm_succ]
    push_cast
    have h1 : (((cS / (k + 1) : ℕ)) : ℝ) ≤ (cS : ℝ) / ((k + 1 : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h1
    have h2 : (cS : ℝ) / ((k : ℝ) + 1) = (cS : ℝ) * (1 / ((k : ℝ) + 1)) := by ring
    linarith
  · rw [harm_succ, Real.exp_add]
    have h1 : (((e * tP (k + 1) / tQ (k + 1) : ℕ)) : ℝ) ≤ ((e * tP (k + 1) : ℕ) : ℝ) / ((tQ (k + 1) : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 := tP_le (k + 1) (by omega)
    have hQ : (0 : ℝ) < (tQ (k + 1) : ℝ) := by
      unfold tQ; positivity
    push_cast at h1 h2
    have he0 : (0 : ℝ) ≤ e := by positivity
    have h3 : ((e : ℝ) * (tP (k + 1) : ℝ)) / (tQ (k + 1) : ℝ) = (e : ℝ) * ((tP (k + 1) : ℝ) / (tQ (k + 1) : ℝ)) := by
      ring
    have h4 : (e : ℝ) * ((tP (k + 1) : ℝ) / (tQ (k + 1) : ℝ)) ≤ (cS * Real.exp (harmonicR k)) * Real.exp (1 / ((k : ℝ) + 1)) :=
      mul_le_mul he h2 (by positivity) (by positivity)
    have h5 : (cS * Real.exp (harmonicR k)) * Real.exp (1 / ((k : ℝ) + 1)) =
      (cS : ℝ) * (Real.exp (harmonicR k) * Real.exp (1 / ((k : ℝ) + 1))) := by ring
    linarith
  · exact le_trans hUa (Nat.le_add_right _ _)

theorem go_sound : ∀ f k s a e j U, Inv k s a e j U → go f k s a e j U = true →
    ∀ k', k ≤ k' → k' ≤ 5040 → (sigmaNat k' : ℝ) ≤ FF k' := by
  intro f
  induction f with
  | zero => intro k s a e j U _ h; rw [go_zero] at h; exact absurd h (by simp)
  | succ f ih =>
    intro k s a e j U hI h k' hk1 hk2
    rw [go_succ] at h
    by_cases h1 : (U * (cM + 1) + (cM - 1)) / cM ≤ a
    · rw [if_pos h1] at h
      exact ih k s a e (j + 1) _ (inv_adv k s a e j U hI h1) h k' hk1 hk2
    · rw [if_neg h1] at h
      by_cases h2 : sloop k s * cS * (cM + 1) ≤ a * (cM + 1) + e * j
      · rw [if_pos h2] at h
        by_cases h3 : 5040 ≤ k
        · have : k' = k := by omega
          subst this
          exact key k' s a e j U hI h2
        · rw [if_neg h3] at h
          rcases Nat.eq_or_lt_of_le hk1 with h4 | h4
          · subst h4
            exact key k s a e j U hI h2
          · exact ih _ _ _ _ _ _ (inv_next k s a e j U hI) h k' (by omega) hk2
      · rw [if_neg h2] at h
        exact absurd h (by simp)

theorem go_run : go 8000 1 1 cS (cS * tP 1 / tQ 1) 0 cS = true := by decide +kernel

theorem inv_init : Inv 1 1 cS (cS * tP 1 / tQ 1) 0 cS := by
  refine ⟨le_refl _, by norm_num, by norm_num, ?_, ?_, ?_, le_refl _⟩
  · rw [harm_one]; simp
  · rw [harm_one]
    have h1 : (((cS * tP 1 / tQ 1 : ℕ)) : ℝ) ≤ ((cS * tP 1 : ℕ) : ℝ) / ((tQ 1 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 := tP_le 1 le_rfl
    push_cast at h1 h2
    have hQ : (0 : ℝ) < (tQ 1 : ℝ) := by unfold tQ; positivity
    have h3 : ((cS : ℝ) * (tP 1 : ℝ)) / (tQ 1 : ℝ) = (cS : ℝ) * ((tP 1 : ℝ) / (tQ 1 : ℝ)) := by ring
    have h4 : (cS : ℝ) * ((tP 1 : ℝ) / (tQ 1 : ℝ)) ≤ (cS : ℝ) * Real.exp 1 := by
      rw [div_one] at h2
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · simp

end A222

theorem OMA.solution : OMA.R_oeis_a222761_R1.H3 := by
  intro k hk hk2
  exact A222.go_sound 8000 1 1 A222.cS _ 0 A222.cS A222.inv_init A222.go_run k hk hk2
