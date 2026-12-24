import OMAReductions.R_mo_207565_R1

-- Reduction mo-207565.R1.H1.R1 of step mo-207565.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_207565_R1_H1_R1

open Finset

/- View each integer level of the binomial row as an ordinary interval.
In particular, no estimate on the tails of a Gaussian is needed. -/
private lemma layer_interval (n t : ℕ) (ht : t < n.choose (n/2)) :
    ∃ r ≤ n/2, (range (n+1)).filter (fun i => t < n.choose i) = Ico r (n+1-r) := by
  have hex : ∃ r : ℕ, t < n.choose r := ⟨_,ht⟩
  let r := Nat.find hex
  have hr : r ≤ n/2 := Nat.find_min' hex ht
  have mono (j : ℕ) (h : r ≤ j) (hj : j ≤ n/2) : t < n.choose j := by
    induction j, h using Nat.le_induction with
    | base => exact Nat.find_spec hex
    | succ i _ ih => exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left hj)
  refine ⟨r, hr, ?_⟩
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hi,h⟩
    have hi' : r ≤ i := Nat.find_min' hex h
    have hrev : r ≤ n-i := Nat.find_min' hex (by rw [Nat.choose_symm (by omega : i ≤ n)]; exact h)
    omega
  · rintro ⟨hlo,hhi⟩
    refine ⟨by omega, ?_⟩
    by_cases h : i ≤ n/2
    · exact mono i hlo h
    · rw [← Nat.choose_symm (by omega : i ≤ n)]
      exact mono _ (by omega) (by omega)

/-- Summing a deficit over the integer levels transfers a uniform bound
on unweighted centered intervals to the weighted row. -/
private lemma transfer (n : ℕ) (f : ℕ → ℝ) (T : ℝ)
    (h : ∀ r ≤ n/2, (n.choose (n/2) : ℝ) * (∑ i ∈ Ico r (n+1-r), f i) ≤ 2^n*T) :
    let avg (g : ℕ → ℝ) (i : ℕ) := (g i + g (i+1)) / 2
    (avg^[n] f) 0 ≤ T := by
  intro avg
  have row (m : ℕ) (g : ℕ → ℝ) :
      2^m * (avg^[m] g) 0 = ∑ i ∈ range (m+1), (m.choose i : ℝ) * g i := by
    induction m generalizing g with
    | zero => simp
    | succ m ih =>
      have step := Finset.sum_choose_succ_mul (fun i _ => g i) m
      rw [step, Function.iterate_succ_apply, pow_succ]
      rw [show (2:ℝ)^m * 2 * (avg^[m] (avg g)) 0 = 2 * (2^m * (avg^[m] (avg g)) 0) by ring,
        ih, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [avg]
      ring
  let C := n.choose (n/2)
  let W := fun t => (range (n+1)).filter (fun i => t < n.choose i)
  have decomp : (∑ t ∈ range C, ∑ i ∈ W t, f i) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * f i := by
    simp only [W, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have he : (range C).filter (fun t => t < n.choose i) = range (n.choose i) := by
      ext t
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun ht => ⟨ht.trans_le (Nat.choose_le_middle i n),ht⟩⟩
    rw [← sum_filter, he, sum_const, card_range, nsmul_eq_mul]
  have hs : (C : ℝ) * (∑ t ∈ range C, ∑ i ∈ W t, f i) ≤ (C : ℝ) * (2^n*T) := by
    calc
      _ = ∑ t ∈ range C, (C : ℝ) * (∑ i ∈ W t, f i) := mul_sum _ _ _
      _ ≤ ∑ _t ∈ range C, 2^n*T := by
        apply sum_le_sum
        intro t ht
        obtain ⟨r,hr,he⟩ := layer_interval n t (mem_range.mp ht)
        unfold W
        rw [he]
        exact h r hr
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [decomp, ← row] at hs
  have hc : 0 < (C : ℝ) := by exact_mod_cast Nat.choose_pos (show n/2 ≤ n by omega)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hs hc) (by positivity)

private lemma affine_mean (n : ℕ) (a b c : ℝ) (f g : ℕ → ℝ) :
    let avg (u : ℕ → ℝ) (i : ℕ) := (u i + u (i+1)) / 2
    (avg^[n] (fun i => a*f i + b*g i + c)) 0 =
      a * (avg^[n] f) 0 + b * (avg^[n] g) 0 + c := by
  intro avg
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : avg (fun i => a*f i + b*g i + c) = fun i => a*avg f i + b*avg g i + c := by
      funext i
      dsimp [avg]
      ring
    simp only [Function.iterate_succ_apply, h, ih]

/-- A lower bound on prime spans, with an additive allowance for
intervals shorter than the effective width of the binomial row. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r ≤ n/2,
    let g (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - Nat.nth Nat.Prime i
    let L := Real.log ((n : ℝ) + 1)
    (n.choose (n/2) : ℝ) * (∑ i ∈ Ico r (n+1-r), (7*L - 8*g i)) ≤ 2^n*L

/-- An upper bound for the sum of squared gaps relative to the span
of the same interval. Neither bound involves signed differences. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r ≤ n/2,
    let g (i : ℕ) := (Nat.nth Nat.Prime (i+1) : ℝ) - Nat.nth Nat.Prime i
    let L := Real.log ((n : ℝ) + 1)
    (n.choose (n/2) : ℝ) * (∑ i ∈ Ico r (n+1-r), (4*g i^2 - 11*L*g i)) ≤ 2^n*(3*L^2)

theorem main : H1 → H2 → OMA.R_mo_207565_R1.H1 := by
  intro lower upper k hk _ _ _ avg mean gap z μ V C P hP
  let n := k+2
  let L := Real.log ((n : ℝ) + 1)
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  let Q := mean n (fun i => gap i^2)
  have eq (a b c : ℝ) :
      mean n (fun i => a * gap i^2 + b * gap i + c) = a * Q + b * μ + c :=
    affine_mean n a b c (fun i => gap i^2) gap
  have bounds (a b c T : ℝ)
      (h : ∀ r ≤ n/2, (n.choose (n/2) : ℝ) *
        (∑ i ∈ Ico r (n+1-r), (a*gap i^2 + b*gap i + c)) ≤ 2^n*T) :
      a * Q + b * μ + c ≤ T := by
    rw [← eq]
    exact transfer n _ T h
  have hlo : 0*Q + (-8)*μ + 7*L ≤ L := by
    apply bounds
    intro r hr
    have h := lower n hn r hr
    simp only [zero_mul, zero_add, neg_mul, neg_add_eq_sub]
    exact h
  have hhi : 4*Q + (-(11*L))*μ + 0 ≤ 3*L^2 := by
    apply bounds
    intro r hr
    simp only [neg_mul, ← sub_eq_add_neg, add_zero]
    exact upper n hn r hr
  have hv : V = Q - μ^2 := by
    have e : (fun i => (gap i - μ)^2) = fun i => 1 * gap i^2 + (-2*μ) * gap i + μ^2 := by
      funext i
      ring
    change mean n (fun i => (gap i - μ)^2) = _
    rw [e, eq]
    ring
  have prod := mul_nonneg (show 0 ≤ 4*μ-3*L by linarith) (show 0 ≤ 5*μ+L by linarith)
  exact lt_of_le_of_lt (by nlinarith : V ≤ 4*μ^2) hP

end OMA.R_mo_207565_R1_H1_R1
