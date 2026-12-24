import OMAStatements.S_oeis_a192718

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
A quantitative reduction via second moments of masked translates.
For each sufficiently large length one may use either mask. The masks
can change with the length and no estimate on the larger mask is required.
The first hypothesis supplies arbitrarily large lengths with both masks
larger than the square root of the second-moment allowance by a power.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a192718.R1.lean
-- The progression indexing follows @tarnhold (PR #179872).
private lemma root_lift
    (h : ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
      (∀ m : ℕ, PowerSeries.coeff (16*m+15) g = 0) ∧
      Filter.Tendsto (fun M : ℕ =>
        (Set.ncard {m : ℕ | m < M ∧ PowerSeries.coeff (16*m+7) g ≠ 0} : ℝ) / M)
        Filter.atTop (nhds (1/2))) : type_of% @OMA.S_oeis_a192718.main := by
  intro g hg
  obtain ⟨hz,ht⟩ := h g hg
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε he
  obtain ⟨N,hN⟩ := ht ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  refine ⟨16*N+K+16, fun x hx => ?_⟩
  let M := (x+9)/16
  have hi : {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} =
      (fun m : ℕ => 16*m+7) '' {m : ℕ | m < M ∧ PowerSeries.coeff (16*m+7) g ≠ 0} := by
    ext k
    simp only [Set.mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hle,hc,hr⟩
      have hk : 16*(k/16)+7 = k := by
        by_contra hn
        exact hc (by rw [← show 16*(k/16)+15=k by omega]; exact hz _)
      exact ⟨k/16,⟨by omega,by rwa [hk]⟩,hk⟩
    · rintro ⟨m,⟨hm,hc⟩,rfl⟩
      exact ⟨by omega,hc,by omega⟩
  have hm := hN M (by omega)
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : (x:ℝ) ≤ 16*M + 6 := by exact_mod_cast (show x ≤ 16*M + 6 by omega)
  have hu : 16*(M:ℝ) ≤ x + 9 := by exact_mod_cast (show 16*M ≤ x+9 by omega)
  have hw : 2*(M:ℝ) ≤ x := by exact_mod_cast (show 2*M ≤ x by omega)
  have he' := (div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr (show K ≤ x by omega)))
  rw [hi,Set.ncard_image_of_injective _ (by intro i j h; dsimp at h; omega)]
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hp,div_lt_iff₀ hp] at hm
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hq,div_lt_iff₀ hq]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hw he.le]


open Finset Filter

private lemma mask_limit (s : ℕ → Bool)
    (h1 : ∃ᶠ r : ℕ in atTop, ∀ b : Bool, (r:ℝ)^(80901/100000:ℝ) <
      ((range r).filter (fun h => s h = b)).card)
    (h2 : ∀ᶠ r : ℕ in atTop, ∃ b : Bool, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, (∑ h ∈ (range r).filter (fun h => s h = b),
        if s (i+h) then (1:ℝ) else -1)^2) ≤ n * (r:ℝ)^(1618/1000:ℝ)) :
    Tendsto (fun M : ℕ => (((range M).filter (fun m => s m = true)).card:ℝ) / M)
      atTop (nhds (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨r,hc,⟨b,hv⟩,hr,hl⟩ := (h1.and_eventually (h2.and
    ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop (1/ε)))))).exists
  let S := (range r).filter (fun h => s h = b)
  let f := fun i => if s i then (1:ℝ) else -1
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs : (r:ℝ)^(80901/100000:ℝ) < S.card := hc b
  have hp : (0:ℝ) < S.card := lt_trans (by positivity) hs
  have hb : (r:ℝ)^(809/1000:ℝ) ≤ S.card*ε := by
    have hu : 1 ≤ (r:ℝ)^(1/100000:ℝ)*ε := ((div_lt_iff₀ he).mp hl).le
    have hw := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (r:ℝ)^(809/1000:ℝ))
    rw [mul_one,← mul_assoc,← Real.rpow_add hr',
      show (809:ℝ)/1000+1/100000=80901/100000 by norm_num] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right hs.le he.le)
  filter_upwards [hv,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*(r:ℝ)/ε))] with n hn hn0 hne
  have hpos : (0:ℝ) < n := by exact_mod_cast hn0
  have hsum : |∑ i ∈ range n, ∑ h ∈ S, f (i+h)| ≤ n * (r:ℝ)^(809/1000:ℝ) := by
    have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ))
      (fun i => ∑ a ∈ S, f (i+a))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] at h
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [sq_abs,mul_pow,sq ((r:ℝ)^(809/1000:ℝ)),← Real.rpow_add hr',
      show (809:ℝ)/1000+809/1000=1618/1000 by norm_num,sq (n:ℝ),mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hn hpos.le)
  have hshift (a : ℕ) (ha : a ∈ S) :
      |(∑ i ∈ range n, f i) - ∑ i ∈ range n, f (i+a)| ≤ 2*(r:ℝ) := by
    have hu (k : ℕ) : |∑ i ∈ range a, f (k+i)| ≤ (r:ℝ) := by
      have hfk (i : ℕ) : |f (k+i)| = 1 := by unfold f; split <;> simp
      apply (abs_sum_le_sum_abs _ _).trans
      simp only [hfk,sum_const,card_range,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (mem_range.mp (mem_filter.mp ha).1).le
    have hx := sum_range_add f n a
    rw [add_comm n a,sum_range_add] at hx
    have hu₀ := hu 0
    simp only [zero_add] at hu₀
    simp_rw [add_comm _ a]
    rw [abs_le] at hu₀ ⊢
    constructor <;> linarith [abs_le.mp (hu n)]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hshift)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sum_comm] at hh
  have hz := (abs_add_le _ _).trans (add_le_add hh hsum)
  rw [sub_add_cancel,abs_mul,abs_of_pos hp] at hz
  have hf : (∑ i ∈ range n, f i) = 2*(((range n).filter fun i => s i = true).card:ℝ) - n := by
    have heq (i : ℕ) : f i = 2 * (if s i then (1:ℝ) else 0) - 1 := by
      unfold f; split <;> norm_num
    simp_rw [heq]
    simp only [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_range]
  rw [hf] at hz
  rw [Real.dist_eq,show ∀ x : ℝ, x/n-1/2 = (2*x-n)/(2*n) by intro x; field_simp,
    abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ)),div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hz,mul_le_mul_of_nonneg_left hb hpos.le,
    mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hne) hp]


namespace OMA.R_oeis_a192718_R2
open Finset Filter PowerSeries

/-- Both masks are large on a common unbounded sequence of scales. -/
def H1 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
    (∀ m : ℕ, coeff (16*m+15) g = 0) ∧
    (let s := fun m : ℕ => decide (coeff (16*m+7) g ≠ 0)
     ∃ᶠ r : ℕ in atTop, ∀ b : Bool, (r:ℝ)^(80901/100000:ℝ) <
       ((range r).filter (fun h => s h = b)).card)

/-- A subquadratic second moment for just one of the two masks. -/
def H2 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma*g=1 →
    let s := fun m : ℕ => decide (coeff (16*m+7) g ≠ 0)
    ∀ᶠ r : ℕ in atTop, ∃ b : Bool, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, (∑ h ∈ (range r).filter (fun h => s h = b),
        if s (i+h) then (1:ℝ) else -1)^2) ≤ n * (r:ℝ)^(1618/1000:ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192718.main := by
  intro h₁ h₂
  apply root_lift
  intro g hg
  obtain ⟨h15,hm⟩ := h₁ g hg
  refine ⟨h15,?_⟩
  let s := fun m : ℕ => decide (coeff (16*m+7) g ≠ 0)
  have hc (M : ℕ) : {m : ℕ | m < M ∧ coeff (16*m+7) g ≠ 0} =
      (↑((range M).filter (fun m => s m = true)) : Set ℕ) := by
    ext m
    simp [s]
  simp_rw [hc, Set.ncard_coe_finset]
  exact mask_limit s hm (h₂ g hg)

end OMA.R_oeis_a192718_R2
