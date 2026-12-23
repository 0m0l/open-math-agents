import OMAReductions.R_mse_158293_R1
import Mathlib

-- Credit: @SulkBash (statement), @perturbedmuffin (R1)
/-!
Exact Walsh-character reduction of `OMA.R_mse_158293_R1.H2` (the sublinear dyadic collision
energy hypothesis for the orbit `u k = f^[k] 2`).

Under the dyadic shift law `f^[k] (x + 2^(k+1) * t) = f^[k] x + 2 * 3^k * t`, the 2-bit signs
`sigma (u (k + i)) = if u (k + i) % 4 < 2 then 1 else -1` (`0 <= i < L`) are independent fair
signs on uniform seeds modulo `2^(L+1)`. Their subset products, together with the same products
multiplied by the initial parity sign, form a Walsh basis on residues modulo `2^(L+1)`.

* `Theory158` proves that `OMA.R_mse_158293_R1.H2` implies vanishing of every nonempty Walsh
  correlation (`walsh_necessary`) and that vanishing of all nonempty even-cardinality Walsh
  correlations suffices to force all nonempty Walsh correlations to vanish via a Cauchy-Schwarz
  van der Corput shift-difference argument (`walsh_even_suffices`).
* `Bridge158` proves the exact Parseval collision inequality (`parseval_collision_le`), the
  converse implication from Walsh vanishing back to `OMA.R_mse_158293_R1.H2` (`walsh_sufficient`),
  Cesaro shift invariance (`cesaro_shift`), and the inductive reduction of all nonempty even-order
  Walsh correlations from all lag pair autocorrelations and even-subset pair-factorization
  covariance (`even_walsh_of_pair_and_cov`).
* `OMA.R_mse_158293_R1_H2_R1.all_lags` further collapses all lags `d > 0` to the single
  quantifier-free lag-1 autocorrelation `H1` by applying `H2` two ways to `{0, 1, d, d + 1}`:
  1. `H1`: vanishing of the single lag-1 autocorrelation
     `mean (sigma (u k) * sigma (u (k + 1))) -> 0`;
  2. `H2`: vanishing of even-subset pair-factorization covariances
     `mean chi_{insert i (insert j s)} - (mean chi_{i,j}) * (mean chi_s) -> 0` for all `i < j`
     and nonempty even `s` disjoint from `{i, j}`.
* For general sign words neither test implies the other: constant words (`+1`) and alternating
  words (`(-1)^k`) satisfy `H2` without `H1`, while i.i.d. uniform 4-blocks conditioned on
  product `+1` satisfy `H1` without `H2`.
* `exact_equivalence` certifies `OMA.R_mse_158293_R1.H2 ↔ H1 ∧ H2`, so no strength is lost.
-/

open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical
namespace Theory158

open OMA.R_mse_158293_R1

private theorem pair_toggle (a : ℕ → ℝ) (ha : ∀ x, a (x+2) = -a x)
    (x t : ℕ) : a (x + 2*t) = (-1:ℝ)^t * a x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show x + 2*(t+1) = x + 2*t + 2 by omega, ha, ih, pow_succ]
    ring

private theorem bit_shift (a : ℕ → ℝ) (ha : ∀ x, a (x+2) = -a x)
    (x i m : ℕ) (him : i ≤ m) :
    a (f^[i] (x + 2^(m+1))) =
      if i = m then -a (f^[i] x) else a (f^[i] x) := by
  have ht := iterate_dyadic_shift i x (2^(m-i))
  rw [← pow_add, show i+1+(m-i) = m+1 by omega, Nat.mul_assoc] at ht
  rw [ht, pair_toggle a ha]
  split
  · next hi =>
      subst m
      have ho : Odd ((3:ℕ)^i) := Odd.pow (by decide)
      simp [ho.neg_one_pow]
  · next hi =>
      have he : Even (3^i * 2^(m-i)) := Even.mul_left (Even.pow_of_ne_zero (by decide) (by omega)) _
      rw [he.neg_one_pow, one_mul]

private theorem mask_shift (a : ℕ → ℝ) (ha : ∀ x, a (x+2) = -a x)
    {s : Finset ℕ} (hs : s.Nonempty) (x i j : ℕ) (hij : i ≤ j) :
    (∏ l ∈ s, a (f^[i+l] (x+2^(j+s.max' hs+1)))) =
      if i = j then -(∏ l ∈ s, a (f^[i+l] x)) else ∏ l ∈ s, a (f^[i+l] x) := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl, ← Finset.mul_prod_erase s _ (s.max'_mem hs),
      ← Finset.mul_prod_erase s (fun l => a (f^[i+l] x)) (s.max'_mem hs),
      bit_shift a ha _ _ _ le_rfl, if_pos rfl, neg_mul]
    congr 2
    apply Finset.prod_congr rfl
    intro l hl
    have hne := (Finset.mem_erase.mp hl).1
    have hle := s.le_max' l (Finset.mem_erase.mp hl).2
    rw [bit_shift a ha _ _ _ (by omega), if_neg (by omega)]
  · rw [if_neg e]
    apply Finset.prod_congr rfl
    intro l hl
    have hle := s.le_max' l hl
    rw [bit_shift a ha _ _ _ (by omega), if_neg (by omega)]

private theorem cancel_shift (g : ℕ → ℝ) (d : ℕ) (hg : ∀ x, g (x+2^d) = -g x)
    (m : ℕ) (h : d < m) (x : ℕ) :
    ∑ i ∈ range (2^m), g (x+i) = 0 := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    rcases eq_or_lt_of_le (show d ≤ m by omega) with he|hl
    · subst m
      simp only [show ∀ i, x+(2^d+i) = x+i+2^d from fun i => by omega, hg,
        Finset.sum_neg_distrib, add_neg_cancel]
    · simp only [← Nat.add_assoc, ih hl, zero_add]

private theorem window_energy (N M : ℕ) (g : ℕ → ℕ → ℝ)
    (diag : ∀ i ∈ range N, ∑ r ∈ range M, g i r * g i r = (M : ℝ))
    (cross : ∀ i j : ℕ, i < j → j < N → ∑ r ∈ range M, g i r * g j r = 0) :
    (∑ r ∈ range M, (∑ i ∈ range N, g i r)^2) = (M:ℝ)*N := by
  have pair (i : ℕ) (hi : i ∈ range N) (j : ℕ) (hj : j ∈ range N) :
      ∑ r ∈ range M, g i r * g j r = if i=j then (M:ℝ) else 0 := by
    rcases lt_trichotomy i j with hl|he|hg
    · rw [if_neg hl.ne, cross i j hl (mem_range.mp hj)]
    · subst j; rw [if_pos rfl, diag i hi]
    · rw [if_neg hg.ne']
      simpa only [mul_comm] using cross j i hg (mem_range.mp hi)
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ range N, (M:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun j hj => pair j hj i hi)]
      simp [hi]
    _ = _ := by simp [mul_comm]

private theorem moment (a : ℕ → ℝ) (ha : ∀ x, a (x+2) = -a x)
    (hu : ∀ x, a x ^ 2 = 1) {s : Finset ℕ} (hs : s.Nonempty)
    {N : ℕ} (hN : s.max' hs ≤ N) :
    (∑ r ∈ range (2^(2*N+1)), (∑ i ∈ range N, ∏ l ∈ s, a (f^[i+l] r))^2) =
      ((2^(2*N+1) : ℕ):ℝ) * N := by
  apply window_energy N _ (fun i r => ∏ l ∈ s, a (f^[i+l] r))
  · intro i _
    simp only [← sq, ← Finset.prod_pow, hu, prod_const_one, sum_const, card_range,
      nsmul_eq_mul, mul_one]
  · intro i j hij hj
    have hc := cancel_shift
      (fun r => (∏ l ∈ s, a (f^[i+l] r)) * (∏ l ∈ s, a (f^[j+l] r)))
      (j+s.max' hs+1) (fun x => by
        rw [mask_shift a ha hs x i j hij.le, if_neg hij.ne,
          mask_shift a ha hs x j j le_rfl, if_pos rfl, mul_neg])
      (2*N+1) (by omega) 0
    simpa only [zero_add] using hc

private theorem group_sum (a : ℕ → ℝ) (ha : ∀ x, a (x+2) = -a x)
    {s : Finset ℕ} (hs : s.Nonempty) {N : ℕ} (hN : s.max' hs ≤ N) (K : ℕ) :
    let Q := 2^(2*N+1)
    let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
    let g (r : ℕ) := ∑ i ∈ range N, ∏ l ∈ s, a (f^[i+l] r)
    (∑ r ∈ range Q, h r * g r) =
      ∑ k ∈ range K, ∑ i ∈ range N, ∏ l ∈ s, a (u (k+i+l)) := by
  intro Q h g
  have maps (k : ℕ) (_ : k ∈ range K) : u k % Q ∈ range Q :=
    mem_range.mpr (Nat.mod_lt _ (by dsimp [Q]; positivity))
  calc
    _ = ∑ k ∈ range K, g (u k % Q) := by
      simpa only [h, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' maps g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro l hl
      have him := mem_range.mp hi
      have hlm := s.le_max' l hl
      have ho : u (k+i+l) = f^[i+l] (u k) := by
        rw [Nat.add_assoc, Nat.add_comm k, u, Function.iterate_add_apply]; rfl
      let t := 2^(2*N-(i+l)) * (u k / Q)
      have hd : u k % Q + 2^(i+l+1)*t = u k := by
        dsimp [t]
        rw [← Nat.mul_assoc, ← pow_add, show i+l+1+(2*N-(i+l)) = 2*N+1 by omega]
        exact Nat.mod_add_div _ _
      have hstep := iterate_dyadic_shift (i+l) (u k % Q) t
      rw [hd, Nat.mul_assoc] at hstep
      have he : Even (3^(i+l)*t) := by
        apply Even.mul_left
        apply Even.mul_right
        exact Even.pow_of_ne_zero (by decide) (by omega)
      rw [ho, hstep, pair_toggle a ha, he.neg_one_pow, one_mul]

private theorem signed_window (b : ℕ → ℝ) (hb : ∀ n, b n ^ 2 = 1)
    {N : ℕ} (hN : 0 < N) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, b k) / K -
      (∑ k ∈ range K, ∑ i ∈ range N, b (k+i)) / ((K:ℝ)*N)) atTop (𝓝 0) := by
  let c (n : ℕ) := (b n+1)/2
  have hc0 (n : ℕ) : 0 ≤ c n := by dsimp [c]; nlinarith [hb n, sq_nonneg (b n+1)]
  have hc1 (n : ℕ) : c n ≤ 1 := by dsimp [c]; nlinarith [hb n, sq_nonneg (b n-1)]
  have hw := (window_average c hc0 hc1 hN).const_mul 2
  rw [mul_zero] at hw
  apply hw.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
  simp only [c, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have hK' : (0:ℝ) < K := by positivity
  have hN' : (0:ℝ) < N := by positivity
  field_simp
  ring

private theorem signed_sq (s : Finset ℕ) (k : ℕ) :
    (∏ i ∈ s, if u (k+i) % 4 < 2 then (1:ℝ) else -1)^2 = 1 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split <;> norm_num

theorem walsh_necessary (hc : OMA.R_mse_158293_R1.H2) (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ i ∈ s,
      if u (k+i) % 4 < 2 then (1:ℝ) else -1) / (K:ℝ)) atTop (𝓝 0) := by
  let a (x : ℕ) := if x % 4 < 2 then (1:ℝ) else -1
  let b (k : ℕ) := ∏ l ∈ s, a (u (k+l))
  have ha (x : ℕ) : a (x+2) = -a x := by
    dsimp [a]
    split_ifs <;> first | omega | norm_num
  have hu (x : ℕ) : a x ^ 2 = 1 := by dsimp [a]; split <;> norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε^2 / 16
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hc η (by dsimp [η]; positivity))
  let N := L + s.max' hs + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hmax : s.max' hs ≤ N := by dsimp [N]; omega
  let Q := 2^(2*N+1)
  let g (r : ℕ) := ∑ i ∈ range N, ∏ l ∈ s, a (f^[i+l] r)
  have hQ : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hN' : (0:ℝ) < N := by positivity
  have small : Real.sqrt (1*(2*η)) < ε/2 := by
    apply (Real.sqrt_lt' (by positivity : 0 < ε/2)).mpr
    dsimp [η]
    nlinarith [sq_pos_of_pos hε]
  have hw := (Metric.tendsto_nhds.mp (signed_window b (signed_sq s) hN)) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ), hL (2*N) (by dsimp [N]; omega), hw]
    with K hK hE hwindow
  let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
  have hK' : (0:ℝ) < K := by positivity
  have hh : (∑ r ∈ range Q, h r^2)*(Q:ℝ) ≤ (2*η)*N*(K:ℝ)^2 := by
    rw [show (2*η)*N = η*((↑(2*N) : ℝ)) by push_cast; ring]
    exact hE
  have hg : (∑ r ∈ range Q, g r^2) ≤ 1*(Q:ℝ)*N := by
    rw [one_mul]
    exact (moment a ha hu hs hmax).le
  have hz := bin_cauchy_linear (range Q) h g hQ hK' hN' hh hg
  have hsum : (∑ r ∈ range Q, h r*g r) =
      ∑ k ∈ range K, ∑ i ∈ range N, b (k+i) := group_sum a ha hs hmax K
  rw [hsum] at hz
  simp only [Real.dist_eq, sub_zero] at hwindow ⊢
  have finish := (abs_sub_le ((∑ k ∈ range K, b k)/(K:ℝ))
    ((∑ k ∈ range K, ∑ i ∈ range N, b (k+i))/((K:ℝ)*N)) 0)
  rw [sub_zero, sub_zero] at finish
  change |(∑ k ∈ range K, b k)/(K:ℝ)| < ε
  exact finish.trans_lt (by linarith [hz.trans_lt small])

private theorem pair_mask (s : Finset ℕ) (hs : s.Nonempty) (i j : ℕ) (hij : i < j) :
    ∃ t : Finset ℕ, t.Nonempty ∧ Even t.card ∧
      ∀ a : ℕ → ℝ, (∀ x, a x ^ 2 = 1) →
        (∏ x ∈ s, a (i+x)) * (∏ x ∈ s, a (j+x)) = ∏ x ∈ t, a x := by
  let A := s.image (fun x => i+x)
  let B := s.image (fun x => j+x)
  let t := (A ∪ B) \ (A ∩ B)
  have hc : A ∩ B ⊆ A ∪ B := by
    intro x hx
    exact mem_union_left _ (mem_inter.mp hx).1
  refine ⟨t, ?_, ?_, ?_⟩
  · have hb : j+s.max' hs ∈ B := mem_image_of_mem _ (s.max'_mem hs)
    have ha : j+s.max' hs ∉ A := by
      intro hx
      obtain ⟨x,hx,he⟩ := mem_image.mp hx
      have := s.le_max' x hx
      omega
    exact ⟨_, mem_sdiff.mpr ⟨mem_union_right _ hb, fun h => ha (mem_inter.mp h).1⟩⟩
  · have ha : A.card = s.card :=
      card_image_of_injective s (fun _ _ h => Nat.add_left_cancel h)
    have hb : B.card = s.card :=
      card_image_of_injective s (fun _ _ h => Nat.add_left_cancel h)
    have h := Finset.card_union_add_card_inter A B
    have hc' := Finset.card_le_card hc
    refine ⟨s.card - (A ∩ B).card, ?_⟩
    dsimp only [t]
    rw [card_sdiff_of_subset hc]
    omega
  · intro a ha
    have hi : (∏ x ∈ A, a x) = ∏ x ∈ s, a (i+x) :=
      prod_image (fun _ _ _ _ h => Nat.add_left_cancel h)
    have hj : (∏ x ∈ B, a x) = ∏ x ∈ s, a (j+x) :=
      prod_image (fun _ _ _ _ h => Nat.add_left_cancel h)
    have h2 : (∏ x ∈ A ∩ B, a x)^2 = 1 := by
      simp only [← Finset.prod_pow, ha, prod_const_one]
    rw [← hi, ← hj, ← Finset.prod_union_inter, ← Finset.prod_sdiff (f := a) hc,
      mul_assoc, ← sq, h2, mul_one]

private theorem mean_square (b : ℕ → ℝ) (hb : ∀ n, b n ^ 2 = 1)
    (hc : ∀ i j : ℕ, i < j →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, b (k+i)*b (k+j)) / K) atTop (𝓝 0))
    (N : ℕ) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, (∑ i ∈ range N, b (k+i))^2) / K)
      atTop (𝓝 (N:ℝ)) := by
  have pair (i j : ℕ) : Tendsto (fun K : ℕ =>
        (∑ k ∈ range K, b (k+i)*b (k+j)) / K) atTop (𝓝 (if i=j then 1 else 0)) := by
    rcases lt_trichotomy i j with hl|he|hg
    · rw [if_neg hl.ne]
      exact hc i j hl
    · subst j
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
      simp only [← sq, hb, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [div_self (by positivity : (K:ℝ) ≠ 0)]
    · rw [if_neg hg.ne']
      simpa only [mul_comm] using hc j i hg
  have t := tendsto_finsetSum (range N) fun i _ =>
    tendsto_finsetSum (range N) fun j _ => pair i j
  have he : (∑ i ∈ range N, ∑ j ∈ range N, if i=j then (1:ℝ) else 0) = (N:ℝ) := by
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_congr (s₂ := range N) (g := fun _ => (1:ℝ)) rfl (fun i hi => if_pos hi)]
    simp
  rw [he] at t
  apply t.congr'
  filter_upwards with K
  simp only [← Finset.sum_div]
  congr 1
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := range K)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem mean_zero (b : ℕ → ℝ) (hb : ∀ n, b n ^ 2 = 1)
    (hc : ∀ i j : ℕ, i < j →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, b (k+i)*b (k+j)) / K) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, b k) / K) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hn⟩ := exists_nat_gt (8 / ε^2)
  have hn' : 0 < (N:ℝ) := lt_trans (by positivity) hn
  have hN : 0 < N := by exact_mod_cast hn'
  have hbound := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  let g (k : ℕ) := ∑ i ∈ range N, b (k+i)
  have hw := (Metric.tendsto_nhds.mp (signed_window b hb hN)) (ε/2) (by positivity)
  have hm := (mean_square b hb hc N).eventually
    (gt_mem_nhds (show (N:ℝ) < 2*N by linarith))
  filter_upwards [eventually_gt_atTop (0:ℕ), hw, hm] with K hK ha hm'
  have hK' : (0:ℝ) < K := by positivity
  change (∑ k ∈ range K, (g k)^2) / (K:ℝ) < 2*N at hm'
  have hm2 := (div_lt_iff₀ hK').mp hm'
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1:ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at cs
  have hz : |(∑ k ∈ range K, g k) / ((K:ℝ)*N)| < ε/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (K:ℝ)*N), div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    refine cs.trans_lt ((mul_lt_mul_of_pos_left hm2 hK').trans ?_)
    nlinarith only [mul_lt_mul_of_pos_left hbound
      (show 0 < (K:ℝ)^2 * N / 4 by positivity)]
  simp only [Real.dist_eq, sub_zero] at ha ⊢
  have finish := (abs_sub_le ((∑ k ∈ range K, b k)/(K:ℝ))
    ((∑ k ∈ range K, g k)/((K:ℝ)*N)) 0)
  rw [sub_zero, sub_zero] at finish
  change |(∑ k ∈ range K, b k)/(K:ℝ) - (∑ k ∈ range K, g k)/((K:ℝ)*N)| < ε/2 at ha
  exact finish.trans_lt (by linarith)

theorem walsh_even_suffices
    (he : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ i ∈ s,
        if u (k+i) % 4 < 2 then (1:ℝ) else -1) / (K:ℝ)) atTop (𝓝 0))
    (s : Finset ℕ) (hs : s.Nonempty) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ i ∈ s,
      if u (k+i) % 4 < 2 then (1:ℝ) else -1) / (K:ℝ)) atTop (𝓝 0) := by
  apply mean_zero _ (signed_sq s)
  intro i j hij
  obtain ⟨t,ht,ht2,hprod⟩ := pair_mask s hs i j hij
  apply (he t ht ht2).congr'
  filter_upwards with K
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have h := hprod (fun x => if u (k+x) % 4 < 2 then (1:ℝ) else -1)
    (fun x => by split <;> norm_num)
  simpa only [Nat.add_assoc] using h.symm

end Theory158

namespace Bridge158

open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical

/-- The 2-bit sign of `f^[i] m` depends only on `m % 2^(L+1)` for every `i < L`. -/
theorem mod4_eq_of_mod_pow_eq {L i m₁ m₂ : ℕ} (hi : i < L)
    (hm : m₁ % 2 ^ (L + 1) = m₂ % 2 ^ (L + 1)) :
    f^[i] m₁ % 4 = f^[i] m₂ % 4 := by
  have h1 : f^[i] m₁ % 4 = f^[i] (m₁ % 2 ^ (L + 1)) % 4 := by
    let t := 2 ^ (L - i) * (m₁ / 2 ^ (L + 1))
    have hdecomp : m₁ % 2 ^ (L + 1) + 2 ^ (i + 1) * t = m₁ := by
      dsimp [t]
      rw [← Nat.mul_assoc, ← pow_add, show i + 1 + (L - i) = L + 1 by omega]
      exact Nat.mod_add_div m₁ (2 ^ (L + 1))
    have hstep := OMA.R_mse_158293_R1.iterate_dyadic_shift i (m₁ % 2 ^ (L + 1)) t
    rw [hdecomp] at hstep
    have h4 : 4 ∣ 2 * 3 ^ i * t := by
      have h2t : 2 ∣ t := by
        dsimp [t]
        have hpos : 1 ≤ L - i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L - i ≠ 0)
        rw [hd, pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) _
      obtain ⟨q, hq⟩ := h2t
      refine ⟨3 ^ i * q, ?_⟩
      rw [hq]; ring
    obtain ⟨q, hq⟩ := h4
    rw [hstep, hq]
    omega
  have h2 : f^[i] m₂ % 4 = f^[i] (m₂ % 2 ^ (L + 1)) % 4 := by
    let t := 2 ^ (L - i) * (m₂ / 2 ^ (L + 1))
    have hdecomp : m₂ % 2 ^ (L + 1) + 2 ^ (i + 1) * t = m₂ := by
      dsimp [t]
      rw [← Nat.mul_assoc, ← pow_add, show i + 1 + (L - i) = L + 1 by omega]
      exact Nat.mod_add_div m₂ (2 ^ (L + 1))
    have hstep := OMA.R_mse_158293_R1.iterate_dyadic_shift i (m₂ % 2 ^ (L + 1)) t
    rw [hdecomp] at hstep
    have h4 : 4 ∣ 2 * 3 ^ i * t := by
      have h2t : 2 ∣ t := by
        dsimp [t]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L - i ≠ 0)
        rw [hd, pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) _
      obtain ⟨q, hq⟩ := h2t
      refine ⟨3 ^ i * q, ?_⟩
      rw [hq]; ring
    obtain ⟨q, hq⟩ := h4
    rw [hstep, hq]
    omega
  rw [h1, h2, hm]

/-- Exact Parseval identity on `{±1}^L`: summing squared Walsh sums over all `2^L` masks in
`range L` equals `2^L` times the count of pairs `(k₁, k₂)` with matching length-`L` 2-bit words. -/
theorem parseval_collision_le (K L : ℕ) :
    let Q := 2 ^ (L + 1)
    let h := fun r : ℕ => (((range K).filter fun k => u k % Q = r).card : ℝ)
    (∑ r ∈ range Q, (h r) ^ 2) * (Q : ℝ) ≤
      2 * ∑ s ∈ (range L).powerset,
        (∑ k ∈ range K, ∏ i ∈ s, (if u (k + i) % 4 < 2 then (1 : ℝ) else -1)) ^ 2 := by
  dsimp only
  let Q := 2 ^ (L + 1)
  let σ : ℕ → ℝ := fun m => if m % 4 < 2 then 1 else -1
  let h : ℕ → ℝ := fun r => (((range K).filter fun k => u k % Q = r).card : ℝ)
  have hcoll_eq : ∑ r ∈ range Q, (h r) ^ 2 =
      ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, if u k₁ % Q = u k₂ % Q then (1 : ℝ) else 0 := by
    have hr_sq (r : ℕ) : (h r) ^ 2 =
        ∑ k₁ ∈ range K, ∑ k₂ ∈ range K,
          if u k₁ % Q = r ∧ u k₂ % Q = r then (1 : ℝ) else 0 := by
      dsimp [h]
      rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k₂ _
      split_ifs <;> simp_all
    calc ∑ r ∈ range Q, (h r) ^ 2
        = ∑ r ∈ range Q, ∑ k₁ ∈ range K, ∑ k₂ ∈ range K,
            if u k₁ % Q = r ∧ u k₂ % Q = r then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun r _ => hr_sq r)
      _ = ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, ∑ r ∈ range Q,
            if u k₁ % Q = r ∧ u k₂ % Q = r then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k₁ _
          exact Finset.sum_comm
      _ = ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, if u k₁ % Q = u k₂ % Q then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro k₁ _
          apply Finset.sum_congr rfl; intro k₂ _
          have hmem : u k₁ % Q ∈ range Q := Finset.mem_range.mpr (Nat.mod_lt _ (by dsimp [Q]; positivity))
          by_cases heq : u k₁ % Q = u k₂ % Q
          · rw [if_pos heq, Finset.sum_eq_single (u k₁ % Q)]
            · simp [heq]
            · intro r _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd hmem hnot
          · rw [if_neg heq, Finset.sum_eq_zero]
            intro r _
            have : ¬ (u k₁ % Q = r ∧ u k₂ % Q = r) := fun ⟨h1, h2⟩ => heq (h1.trans h2.symm)
            rw [if_neg this]
  have hparseval : ∑ s ∈ (range L).powerset, (∑ k ∈ range K, ∏ i ∈ s, σ (u (k + i))) ^ 2 =
      ∑ k₁ ∈ range K, ∑ k₂ ∈ range K,
        ∏ i ∈ range L, (1 + σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
    calc ∑ s ∈ (range L).powerset, (∑ k ∈ range K, ∏ i ∈ s, σ (u (k + i))) ^ 2
        = ∑ s ∈ (range L).powerset, ∑ k₁ ∈ range K, ∑ k₂ ∈ range K,
            ∏ i ∈ s, (σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
          apply Finset.sum_congr rfl; intro s _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k₂ _
          rw [← Finset.prod_mul_distrib]
      _ = ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, ∑ s ∈ (range L).powerset,
            ∏ i ∈ s, (σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k₁ _
          exact Finset.sum_comm
      _ = ∑ k₁ ∈ range K, ∑ k₂ ∈ range K,
            ∏ i ∈ range L, (1 + σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
          apply Finset.sum_congr rfl; intro k₁ _
          apply Finset.sum_congr rfl; intro k₂ _
          rw [Finset.prod_one_add]
  have hterm (k₁ k₂ : ℕ) :
      (if u k₁ % Q = u k₂ % Q then (1 : ℝ) else 0) * (2 : ℝ) ^ L ≤
        ∏ i ∈ range L, (1 + σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
    by_cases heq : u k₁ % Q = u k₂ % Q
    · rw [if_pos heq, one_mul]
      have hmatch : ∀ i ∈ range L, 1 + σ (u (k₁ + i)) * σ (u (k₂ + i)) = 2 := by
        intro i hi
        have horb1 : u (k₁ + i) = f^[i] (u k₁) := by
          rw [u, Nat.add_comm k₁ i, Function.iterate_add_apply]; rfl
        have horb2 : u (k₂ + i) = f^[i] (u k₂) := by
          rw [u, Nat.add_comm k₂ i, Function.iterate_add_apply]; rfl
        have hmod : u (k₁ + i) % 4 = u (k₂ + i) % 4 := by
          rw [horb1, horb2]
          exact mod4_eq_of_mod_pow_eq (Finset.mem_range.mp hi) heq
        dsimp [σ]
        rw [hmod]
        split_ifs <;> norm_num
      rw [Finset.prod_congr rfl hmatch, Finset.prod_const, Finset.card_range]
    · rw [if_neg heq, zero_mul]
      apply Finset.prod_nonneg
      intro i _
      dsimp [σ]
      split_ifs <;> norm_num
  have hQ_cast : (Q : ℝ) = 2 * (2 : ℝ) ^ L := by
    dsimp [Q]; push_cast; rw [pow_succ]; ring
  rw [hcoll_eq, hparseval, hQ_cast]
  have hsum_le :
      (∑ k₁ ∈ range K, ∑ k₂ ∈ range K, if u k₁ % Q = u k₂ % Q then (1 : ℝ) else 0) * (2 : ℝ) ^ L ≤
        ∑ k₁ ∈ range K, ∑ k₂ ∈ range K, ∏ i ∈ range L, (1 + σ (u (k₁ + i)) * σ (u (k₂ + i))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro k₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro k₂ _
    exact hterm k₁ k₂
  nlinarith

/-- Vanishing of every nonempty Walsh correlation implies the normalized collision bound
`OMA.R_mse_158293_R1.H2`. -/
theorem walsh_sufficient
    (hw : ∀ s : Finset ℕ, s.Nonempty →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ i ∈ s,
        if u (k + i) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) atTop (𝓝 0)) :
    OMA.R_mse_158293_R1.H2 := by
  intro η hη
  filter_upwards [eventually_ge_atTop (Nat.ceil (3 / η) + 1)] with L hL
  have hL_real : 3 / η < (L : ℝ) := by
    have h1 : 3 / η ≤ (Nat.ceil (3 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 / η) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h3_le : (3 : ℝ) ≤ η * (L : ℝ) := by
    have := (div_lt_iff₀ hη).mp hL_real
    linarith
  let S_ne := (range L).powerset.erase ∅
  have htend_sum : Tendsto (fun K : ℕ => ∑ s ∈ S_ne,
      ((∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _s ∈ S_ne, (0 : ℝ) := by simp
    rw [hzero]
    apply tendsto_finsetSum
    intro s hs
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
    simpa using (hw s hsne).pow 2
  have hev := (Metric.tendsto_nhds.mp htend_sum) (1 / 2) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hev] with K hK hsmall
  dsimp only
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hbound : ∑ s ∈ S_ne,
      ((∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) ^ 2 < 1 / 2 := by
    simp only [Real.dist_eq, sub_zero] at hsmall
    exact lt_of_le_of_lt (le_abs_self _) hsmall
  have hsplit : ∑ s ∈ (range L).powerset,
      (∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) ^ 2 =
      (K : ℝ) ^ 2 + ∑ s ∈ S_ne,
        (∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) ^ 2 := by
    have hmem : (∅ : Finset ℕ) ∈ (range L).powerset := Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ hmem]
    simp [S_ne]
  have hsum_ne_le : ∑ s ∈ S_ne,
      (∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) ^ 2 <
      (1 / 2 : ℝ) * (K : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hbound hKsq
    rw [Finset.sum_mul] at hmul
    have hsimp : ∑ s ∈ S_ne,
        ((∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) ^ 2 *
          (K : ℝ) ^ 2 =
        ∑ s ∈ S_ne, (∑ k ∈ range K, ∏ i ∈ s, if u (k + i) % 4 < 2 then (1 : ℝ) else -1) ^ 2 := by
      apply Finset.sum_congr rfl; intro s _
      rw [div_pow, div_mul_cancel₀ _ hKsq.ne']
    rwa [hsimp] at hmul
  have hp := parseval_collision_le K L
  dsimp only at hp
  rw [hsplit] at hp
  nlinarith

/-- Shift invariance of bounded Cesàro means: shifting any bounded `g : ℕ → ℝ` by a fixed offset
`a` preserves `Tendsto (fun K => (∑ k ∈ range K, g k) / K) atTop (𝓝 0)`. -/
theorem cesaro_shift {g : ℕ → ℝ} (hg : ∀ k, |g k| ≤ 1) (a : ℕ)
    (h0 : Tendsto (fun K : ℕ => (∑ k ∈ range K, g k) / (K : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, g (k + a)) / (K : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hshift : Tendsto (fun K : ℕ => (∑ k ∈ range (K + a), g k) / ((K + a : ℕ) : ℝ))
      atTop (𝓝 0) := h0.comp (tendsto_add_atTop_nat a)
  have h2 := (Metric.tendsto_nhds.mp hshift) (ε / 4) (by positivity)
  filter_upwards [eventually_gt_atTop (Nat.ceil (8 * (a + 1 : ℝ) / ε) + a + 1), h2]
    with K hK hKa
  have hKpos : (0 : ℝ) < K := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hKa_pos : (0 : ℝ) < (K + a : ℕ) := by exact_mod_cast (by omega : 0 < K + a)
  have hsum_split : ∑ k ∈ range (K + a), g k =
      (∑ k ∈ range a, g k) + ∑ k ∈ range K, g (k + a) := by
    rw [Nat.add_comm K a, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl; intro k _; rw [Nat.add_comm]
  have htail : |∑ k ∈ range a, g k| ≤ a := by
    calc |∑ k ∈ range a, g k|
        ≤ ∑ k ∈ range a, |g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range a, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hg k)
      _ = a := by simp
  have hsmall_a : (2 * (a : ℝ)) / (K : ℝ) < ε / 2 := by
    have hKbig : 8 * (a + 1 : ℝ) / ε < (K : ℝ) := by
      have hc : 8 * (a + 1 : ℝ) / ε ≤ (Nat.ceil (8 * (a + 1 : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (8 * (a + 1 : ℝ) / ε) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 * (a + 1 : ℝ) / ε) < K)
      linarith
    have hmul := (div_lt_iff₀ hε).mp hKbig
    rw [div_lt_iff₀ hKpos]
    nlinarith
  have hKa_bound : |∑ k ∈ range (K + a), g k| < (ε / 4) * ((K + a : ℕ) : ℝ) := by
    simp only [Real.dist_eq, sub_zero] at hKa
    rw [abs_div, abs_of_pos hKa_pos, div_lt_iff₀ hKa_pos] at hKa
    exact hKa
  have hdiff : |(∑ k ∈ range K, g (k + a)) / (K : ℝ)| < ε := by
    rw [abs_div, abs_of_pos hKpos, div_lt_iff₀ hKpos]
    have hEq : ∑ k ∈ range K, g (k + a) = (∑ k ∈ range (K + a), g k) - ∑ k ∈ range a, g k := by
      linarith
    rw [hEq]
    have htri := abs_sub (∑ k ∈ range (K + a), g k) (∑ k ∈ range a, g k)
    have hKa_cast : ((K + a : ℕ) : ℝ) = (K : ℝ) + (a : ℝ) := by push_cast; ring
    rw [hKa_cast] at hKa_bound
    have haK : (a : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : a ≤ K)
    have h2a : 2 * (a : ℝ) < (ε / 2) * (K : ℝ) := (div_lt_iff₀ hKpos).mp hsmall_a
    have hεK : (ε / 4) * ((K : ℝ) + (a : ℝ)) ≤ (ε / 2) * (K : ℝ) := by nlinarith
    linarith
  rw [Real.dist_eq, sub_zero]
  exact hdiff

/-- Pair autocorrelations `{0, d}` (`d > 0`) imply vanishing of every 2-element Walsh mask `s`. -/
theorem pair_walsh_of_lag
    (hpair : ∀ d : ℕ, 0 < d →
      Tendsto (fun K : ℕ => (∑ k ∈ range K,
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + d) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) atTop (𝓝 0))
    (s : Finset ℕ) (hs2 : s.card = 2) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ i ∈ s,
      if u (k + i) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) atTop (𝓝 0) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
  clear hs2
  wlog hlt : a < b generalizing a b
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    simpa [Finset.pair_comm] using this b a hab.symm hba
  let d := b - a
  have hd : 0 < d := by omega
  have hb : b = a + d := by omega
  have hprod (k : ℕ) : (∏ i ∈ ({a, b} : Finset ℕ), if u (k + i) % 4 < 2 then (1 : ℝ) else -1) =
      (if u (k + a) % 4 < 2 then (1 : ℝ) else -1) *
      (if u ((k + a) + d) % 4 < 2 then (1 : ℝ) else -1) := by
    rw [Finset.prod_pair hab, hb, Nat.add_assoc]
  simp_rw [hprod]
  exact cesaro_shift (g := fun m =>
    (if u m % 4 < 2 then (1 : ℝ) else -1) * (if u (m + d) % 4 < 2 then (1 : ℝ) else -1))
    (fun m => by split_ifs <;> norm_num) a (hpair d hd)

/-- Lag pair autocorrelations (`d > 0`) together with even-subset pair-factorization covariance
imply vanishing of every nonempty even-order Walsh correlation by induction on cardinality. -/
theorem even_walsh_of_pair_and_cov
    (hpair : ∀ d : ℕ, 0 < d →
      Tendsto (fun K : ℕ => (∑ k ∈ range K,
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + d) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) atTop (𝓝 0))
    (hcov : ∀ i j : ℕ, i < j → ∀ s : Finset ℕ, s.Nonempty → Even s.card → i ∉ s → j ∉ s →
      Tendsto (fun K : ℕ =>
        (∑ k ∈ range K, ∏ t ∈ insert i (insert j s),
          if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ) -
        ((∑ k ∈ range K,
          (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
          (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) *
        ((∑ k ∈ range K, ∏ t ∈ s,
          if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)))
        atTop (𝓝 0))
    (s : Finset ℕ) (hsne : s.Nonempty) (hseven : Even s.card) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ t ∈ s,
      if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) atTop (𝓝 0) := by
  have hind : ∀ m : ℕ, 1 ≤ m → ∀ s : Finset ℕ, s.card = 2 * m →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ t ∈ s,
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ s hcard
      by_cases hm : m = 0
      · subst hm
        exact pair_walsh_of_lag hpair s (by omega)
      · have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        let i := s.min' hs_ne
        have hi_mem : i ∈ s := Finset.min'_mem s hs_ne
        let s1 := s.erase i
        have hs1_card : s1.card = 2 * m + 1 := by
          rw [Finset.card_erase_of_mem hi_mem]; omega
        have hs1_ne : s1.Nonempty := Finset.card_pos.mp (by omega)
        let j := s1.min' hs1_ne
        have hj_mem1 : j ∈ s1 := Finset.min'_mem s1 hs1_ne
        have hj_mem : j ∈ s := (Finset.mem_erase.mp hj_mem1).2
        have hij_ne : j ≠ i := (Finset.mem_erase.mp hj_mem1).1
        have hij : i < j := lt_of_le_of_ne (Finset.min'_le s j hj_mem) hij_ne.symm
        let s' := s1.erase j
        have hs'_card : s'.card = 2 * m := by
          rw [Finset.card_erase_of_mem hj_mem1]; omega
        have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
        have hs'_even : Even s'.card := ⟨m, by omega⟩
        have hi_not : i ∉ s' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hj_not : j ∉ s' := fun h => (Finset.mem_erase.mp h).1 rfl
        have h_ins : insert i (insert j s') = s := by
          rw [Finset.insert_erase hj_mem1, Finset.insert_erase hi_mem]
        have hc := hcov i j hij s' hs'_ne hs'_even hi_not hj_not
        rw [h_ins] at hc
        have hpair_ij : Tendsto (fun K : ℕ =>
            (∑ k ∈ range K,
              (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
              (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) atTop (𝓝 0) := by
          have h2 := pair_walsh_of_lag hpair ({i, j} : Finset ℕ) (Finset.card_pair hij.ne)
          have hrew : ∀ k : ℕ,
              (∏ t ∈ ({i, j} : Finset ℕ), if u (k + t) % 4 < 2 then (1 : ℝ) else -1) =
              (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
              (if u (k + j) % 4 < 2 then (1 : ℝ) else -1) :=
            fun k => Finset.prod_pair hij.ne
          simpa only [hrew] using h2
        have hs'_lim := ih (by omega) s' hs'_card
        have hprod := hpair_ij.mul hs'_lim
        simp only [mul_zero] at hprod
        have hadd := hc.add hprod
        simpa only [sub_add_cancel, zero_add] using hadd
  rcases hseven with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    have hpos := hsne.card_pos
    omega
  exact hind m hm1 s (by omega)

/-- Vanishing of every nonempty Walsh correlation implies both lag pair autocorrelations and
even-subset pair-factorization covariance. -/
theorem pair_and_cov_of_walsh
    (hw : ∀ s : Finset ℕ, s.Nonempty →
      Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ t ∈ s,
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)) atTop (𝓝 0)) :
    (∀ d : ℕ, 0 < d →
      Tendsto (fun K : ℕ => (∑ k ∈ range K,
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + d) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) atTop (𝓝 0)) ∧
    (∀ i j : ℕ, i < j → ∀ s : Finset ℕ, s.Nonempty → Even s.card → i ∉ s → j ∉ s →
      Tendsto (fun K : ℕ =>
        (∑ k ∈ range K, ∏ t ∈ insert i (insert j s),
          if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ) -
        ((∑ k ∈ range K,
          (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
          (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) *
        ((∑ k ∈ range K, ∏ t ∈ s,
          if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)))
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    have h0d : (0 : ℕ) ≠ d := by omega
    have h := hw ({0, d} : Finset ℕ) (by simp)
    have hrew : ∀ k : ℕ,
        (∏ t ∈ ({0, d} : Finset ℕ), if u (k + t) % 4 < 2 then (1 : ℝ) else -1) =
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + d) % 4 < 2 then (1 : ℝ) else -1) := by
      intro k
      rw [Finset.prod_pair h0d, Nat.add_zero]
    simpa only [hrew] using h
  · intro i j hij s hs _ _ _
    have hA := hw (insert i (insert j s)) (Finset.insert_nonempty _ _)
    have hP0 := hw ({i, j} : Finset ℕ) (by simp)
    have hP : Tendsto (fun K : ℕ =>
        (∑ k ∈ range K,
          (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
          (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) atTop (𝓝 0) := by
      have hrew : ∀ k : ℕ,
          (∏ t ∈ ({i, j} : Finset ℕ), if u (k + t) % 4 < 2 then (1 : ℝ) else -1) =
          (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
          (if u (k + j) % 4 < 2 then (1 : ℝ) else -1) :=
        fun k => Finset.prod_pair hij.ne
      simpa only [hrew] using hP0
    have hS := hw s hs
    have hsub := hA.sub (hP.mul hS)
    simpa only [mul_zero, sub_zero] using hsub

end Bridge158

namespace OMA.R_mse_158293_R1_H2_R1

open OMA.S_mse_158293 Filter Topology Finset
open scoped Classical

/-- Lag-1 autocorrelation of the 2-bit sign `sigma (u k) = +-1` vanishes asymptotically. -/
def H1 : Prop :=
  Tendsto (fun K : ℕ =>
      (∑ k ∈ range K,
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + 1) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ))
      atTop (𝓝 0)

/-- Pair-factorization covariance decorrelation for every pair `i < j` and nonempty even mask `s`
disjoint from `{i, j}`. -/
def H2 : Prop :=
  ∀ i j : ℕ, i < j → ∀ s : Finset ℕ, s.Nonempty → Even s.card → i ∉ s → j ∉ s →
    Tendsto (fun K : ℕ =>
      (∑ k ∈ range K, ∏ t ∈ insert i (insert j s),
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ) -
      ((∑ k ∈ range K,
        (if u (k + i) % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + j) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ)) *
      ((∑ k ∈ range K, ∏ t ∈ s,
        if u (k + t) % 4 < 2 then (1 : ℝ) else -1) / (K : ℝ)))
      atTop (𝓝 0)

theorem all_lags (h1 : H1) (h2 : H2) :
    ∀ d : ℕ, 0 < d →
    Tendsto (fun K : ℕ =>
      (∑ k ∈ range K,
        (if u k % 4 < 2 then (1 : ℝ) else -1) *
        (if u (k + d) % 4 < 2 then (1 : ℝ) else -1)) / (K : ℝ))
      atTop (𝓝 0) := by
  intro d hd
  by_cases he : d = 1
  · subst d
    exact h1
  let a := fun k : ℕ => if u k % 4 < 2 then (1:ℝ) else -1
  let g := fun k : ℕ => a k * a (k+d)
  let f := fun k : ℕ => a k * a (k+1)
  have ha (k : ℕ) : |a k| = 1 := by simp [a, apply_ite abs]
  have hg (k : ℕ) : |g k| = 1 := by dsimp [g]; rw [abs_mul, ha, ha, one_mul]
  have hf (k : ℕ) : |f k| ≤ 1 := by dsimp [f]; rw [abs_mul, ha, ha, one_mul]
  have hshift := Bridge158.cesaro_shift hf d h1
  have hc := h2 0 1 (by decide) {d,d+1} (by simp)
    (by rw [card_pair (by omega)]; decide) (by simp; omega) (by simp; omega)
  have ht := h2 0 d hd {1,d+1} (by simp)
    (by rw [card_pair (by omega)]; decide) (by simp) (by simp; omega)
  have heq : ({0,1,d,d+1} : Finset ℕ) = {0,d,1,d+1} := by
    rw [Finset.insert_comm 1 d]
  rw [heq] at hc
  have hsum : Tendsto (fun K : ℕ => (∑ k ∈ range K, ∏ t ∈ ({0,d,1,d+1} : Finset ℕ),
      a (k+t)) / (K:ℝ)) atTop (𝓝 0) := by
    have hprod := (show Tendsto (fun K : ℕ => (∑ k ∈ range K, f k) / (K:ℝ)) atTop (𝓝 0)
      from h1).mul hshift
    simp only [f, a, Nat.add_assoc] at hprod
    simp only [prod_pair (show d ≠ d+1 by omega), Nat.add_zero] at hc
    simpa only [a, sub_add_cancel, mul_zero, zero_add] using hc.add hprod
  have hh : Tendsto (fun K : ℕ => ((∑ k ∈ range K, g k) / (K:ℝ)) *
      ((∑ k ∈ range K, g (k+1)) / (K:ℝ))) atTop (𝓝 0) := by
    simp only [prod_pair (show 1 ≠ d+1 by omega), Nat.add_zero] at ht
    simpa only [g, a, Nat.add_assoc, Nat.add_comm 1 d, sub_sub_cancel, sub_zero] using
      hsum.sub ht
  change Tendsto (fun K : ℕ => (∑ k ∈ range K, g k) / (K:ℝ)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hn⟩ := exists_nat_gt (4 / ε)
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp hh (ε^2/2)
    (by positivity)] with K hK hk
  have hbig := hn.trans_le (show (N:ℝ) ≤ K by exact_mod_cast hK)
  have hpos : 0 < (K:ℝ) := lt_trans (by positivity) hbig
  let x := (∑ k ∈ range K, g k) / (K:ℝ)
  let y := (∑ k ∈ range K, g (k+1)) / (K:ℝ)
  have hdiff : |x - y| < ε/2 := by
    have heq' : (∑ k ∈ range K, g k) - (∑ k ∈ range K, g (k+1)) = g 0 - g K := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub']
    dsimp only [x,y]
    rw [← sub_div, heq', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    have htri := abs_sub (g 0) (g K)
    rw [hg, hg] at htri
    linarith [(div_lt_iff₀ hε).mp hbig]
  rw [Real.dist_eq, sub_zero] at hk ⊢
  change |x*y| < ε^2/2 at hk
  change |x| < ε
  rw [abs_mul] at hk
  by_contra! h
  have hb : ε/2 < |y| := by linarith [abs_sub_abs_le_abs_sub x y]
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg y)]

theorem main : H1 → H2 → OMA.R_mse_158293_R1.H2 := by
  intro h1 h2
  apply Bridge158.walsh_sufficient
  intro s hs
  apply Theory158.walsh_even_suffices
  · intro t ht hte
    exact Bridge158.even_walsh_of_pair_and_cov (all_lags h1 h2) h2 t ht hte
  · exact hs

/-- Exact equivalence: `OMA.R_mse_158293_R1.H2` holds if and only if both `H1` and `H2` hold. -/
theorem exact_equivalence : OMA.R_mse_158293_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro hc
    have both := Bridge158.pair_and_cov_of_walsh (fun s hs => Theory158.walsh_necessary hc s hs)
    exact ⟨both.1 1 (by decide), both.2⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_mse_158293_R1_H2_R1
