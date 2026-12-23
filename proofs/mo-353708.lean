import OMAStatements.S_mo_353708

open OMA.S_mo_353708
open scoped BigOperators ContDiff Topology
open Set Filter Finset Polynomial

namespace OMA.P_mo_353708

noncomputable def t (n : ℕ) : ℝ := (1/2)^(n+1)
noncomputable def u (n : ℕ) (x : ℝ) := t n * max (t n-x) 0
noncomputable def f (x : ℝ) := ∑' n, u n x

lemma tp (n : ℕ) : 0 < t n := by unfold t; positivity
lemma ta : StrictAnti t := by
  intro i j hij
  exact pow_right_strictAnti₀ (by norm_num : 0 < (1/2:ℝ)) (by norm_num) (by omega)
lemma tb (n : ℕ) : t n ≤ 1/2 := by
  have h := ta.antitone (Nat.zero_le n)
  simpa [t] using h
lemma ts : Summable t := by
  change Summable (fun n : ℕ => (1/2:ℝ)^(n+1))
  simp_rw [pow_succ]
  exact summable_geometric_two.mul_right _
lemma tsum_t : ∑' n, t n = 1 := by
  change (∑' n : ℕ, (1/2:ℝ)^(n+1)) = 1
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num
lemma us (x : ℝ) : Summable (fun n => u n x) := by
  refine Summable.of_nonneg_of_le (f := fun n => t n * (1+|x|)) ?_ ?_ ?_
  · intro n; exact mul_nonneg (tp n).le (le_max_right _ _)
  · intro n; unfold u; apply mul_le_mul_of_nonneg_left _ (tp n).le
    apply max_le
    · have := tb n; have := neg_le_abs x; linarith
    · positivity
  · exact ts.mul_right _
lemma lip (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  unfold f
  rw [← (us x).tsum_sub (us y)]
  have h := (ts.mul_right |x-y|).hasSum
  rw [tsum_mul_right, tsum_t, one_mul] at h
  simpa [Real.norm_eq_abs] using (tsum_of_norm_bounded h (f := fun n => u n x - u n y) (fun n => by
    unfold u
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (tp n)]
    apply mul_le_mul_of_nonneg_left _ (tp n).le
    convert abs_max_sub_max_le_abs (t n-x) (t n-y) (0:ℝ) using 1
    rw [show t n-x-(t n-y)=-(x-y) by ring, abs_neg]))
lemma split (m : ℕ) (x : ℝ) :
    f x = (∑ n ∈ range m, u n x) + ∑' n, u (n+m) x :=
  ((us x).sum_add_tsum_nat_add m).symm
lemma localform (n : ℕ) : f =ᶠ[𝓝 (t n)]
    (fun x => (∑ k ∈ range n, t k*(t k-x)) + u n x) := by
  have hlt : ∀ᶠ x in 𝓝 (t n), ∀ k ∈ range n, x < t k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : ∀ᶠ x in 𝓝 (t (n+1)), x < t n := eventually_lt_nhds (ta (Nat.lt_succ_self n))
      filter_upwards [h] with x hx k hk
      exact hx.trans_le (ta.antitone (by simpa using Nat.le_of_lt_succ (mem_range.mp hk)))
  filter_upwards [hlt, eventually_gt_nhds (ta (Nat.lt_succ_self n))] with x hx hx'
  rw [split (n+1), sum_range_succ]
  have hz : (∑' k, u (k+(n+1)) x) = 0 := by
    have H : ∀ k : ℕ, u (k+(n+1)) x = 0 := by
      intro k
      unfold u
      rw [max_eq_right (by have := ta.antitone (show n+1 ≤ k+(n+1) by omega); linarith), mul_zero]
    simp [H]
  rw [hz, add_zero]
  congr 1
  apply sum_congr rfl
  intro k hk
  unfold u
  rw [max_eq_left (by linarith [hx k hk])]
lemma nonsmooth (n : ℕ) : ¬ ContDiffAt ℝ ∞ f (t n) := by
  intro h
  have hd := (h.differentiableAt (by simp)).congr_of_eventuallyEq (localform n).symm
  have hp : DifferentiableAt ℝ (fun x : ℝ => ∑ k ∈ range n, t k*(t k-x)) (t n) := by fun_prop
  have hu : DifferentiableAt ℝ (u n) (t n) := by
    have heq : u n = (fun x : ℝ => (∑ k ∈ range n, t k*(t k-x)) + u n x) -
        (fun x : ℝ => ∑ k ∈ range n, t k*(t k-x)) := by
      funext x; simp
    rw [heq]
    exact hd.sub hp
  have hm : DifferentiableAt ℝ (fun x : ℝ => max (t n-x) 0) (t n) := by
    have heq : (fun x : ℝ => max (t n-x) 0) = (fun x => (t n)⁻¹ * u n x) := by
      funext x
      simp [u, ← mul_assoc, (tp n).ne']
    rw [heq]
    exact hu.const_mul ((t n)⁻¹)
  have ha : DifferentiableAt ℝ (fun x : ℝ => |t n-x|) (t n) := by
    have heq : (fun x : ℝ => |t n-x|) = (fun x => 2*max (t n-x) 0 - (t n-x)) := by
      funext x
      rcases le_total (t n-x) 0 with hs|hs
      · rw [abs_of_nonpos hs,max_eq_right hs]; ring
      · rw [abs_of_nonneg hs,max_eq_left hs]; ring
    rw [heq]
    exact (hm.const_mul (2:ℝ)).sub ((differentiableAt_const (𝕜 := ℝ) (t n)).sub differentiableAt_id)
  have hc0 : DifferentiableAt ℝ (fun x : ℝ => t n-x) 0 :=
    (differentiableAt_const (𝕜 := ℝ) (t n)).sub differentiableAt_id
  have ha' : DifferentiableAt ℝ (fun x : ℝ => |t n-x|) ((fun x : ℝ => t n-x) 0) := by
    simpa using ha
  have hc := ha'.comp 0 hc0
  apply not_differentiableAt_abs_zero
  have heq : (abs : ℝ → ℝ) = (fun x : ℝ => |t n-x|) ∘ (fun x : ℝ => t n-x) := by
    funext x; simp [Function.comp_def]
  rw [heq]
  exact hc
lemma fzero : f (1/2) = 0 := by
  have H : ∀ n : ℕ, u n (1/2) = 0 := by
    intro n
    unfold u
    rw [max_eq_right (sub_nonpos.mpr (tb n)), mul_zero]
  unfold f
  rw [show (fun n : ℕ => u n (1/2)) = fun _ => 0 from funext H]
  simp
lemma nLip (ε : ℝ) (he : 0 < ε) : ¬ InLip 0 (1+ε) 0 1 f := by
  rintro ⟨_, C, hC⟩
  simp only [iteratedDerivWithin_zero] at hC
  have ht : Tendsto (fun n : ℕ => t n) atTop (𝓝 0) := ts.tendsto_atTop_zero
  have ht' : Tendsto (fun n : ℕ => C*(t n)^ε) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 ε (Or.inr he.le)).tendsto.comp ht
    simpa [Function.comp_def, Real.zero_rpow he.ne'] using h.const_mul C
  obtain ⟨n, hn⟩ := (ht'.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).exists
  have hx : (1/2-t n) ∈ Icc (0:ℝ) 1 := ⟨by linarith [tb n], by linarith [tp n]⟩
  have hu : (1/2)*t n ≤ f (1/2-t n) := by
    have h := (us (1/2-t n)).le_tsum 0 (fun k _ => mul_nonneg (tp k).le (le_max_right _ _))
    change u 0 (1/2-t n) ≤ f (1/2-t n) at h
    rw [u, show t 0 = 1/2 by norm_num [t], show 1/2-(1/2-t n)=t n by ring,
      max_eq_left (tp n).le] at h
    exact h
  have h := hC _ hx (1/2) (by norm_num)
  rw [fzero, sub_zero, abs_of_nonneg (by linarith [tp n] : 0 ≤ f (1/2-t n)), show 1/2-t n-1/2 = -t n by ring,
    abs_neg, abs_of_pos (tp n), Real.rpow_add (tp n), Real.rpow_one] at h
  nlinarith [mul_lt_mul_of_pos_left hn (tp n)]

noncomputable def g (N : ℕ) (x : ℝ) :=
    ∑ i ∈ range (N+1), f (i/(N:ℝ)) * max (1-|N*x-i|) 0
lemma grid (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) : g N (i/(N:ℝ)) = f (i/(N:ℝ)) := by
  unfold g
  rw [sum_eq_single i]
  · have hn : (N:ℝ) ≠ 0 := by positivity
    rw [show (N:ℝ)*(i/(N:ℝ)) = i by field_simp]
    simp
  · intro j hj hji
    have hn : (N:ℝ) ≠ 0 := by positivity
    rw [show (N:ℝ)*(i/(N:ℝ)) = i by field_simp]
    have hab : (1:ℝ) ≤ |(i:ℝ)-j| := by
      rcases lt_or_gt_of_ne hji with H|H
      · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt H
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt H
        rw [abs_of_nonpos (by linarith)]; linarith
    simp [max_eq_right (by linarith : 1-|(i:ℝ)-j| ≤ 0)]
  · simp [hi]
lemma cell (N i : ℕ) (hi : i < N) (x : ℝ) (hl : (i:ℝ) ≤ N*x) (hr : N*x ≤ (i:ℝ)+1) :
    g N x = (1-(N*x-i))*f (i/(N:ℝ)) + (N*x-i)*f ((i+1:ℕ)/(N:ℝ)) := by
  unfold g
  rw [← sum_subset (s₁ := {i,i+1}) (s₂ := range (N+1))]
  · simp [Nat.cast_add, abs_of_nonneg (show 0 ≤ N*x-(i:ℝ) by linarith),
      abs_of_nonpos (show N*x-((i:ℝ)+1) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 1-(N*x-(i:ℝ)) by linarith),
      show 1 - -(N*x-((i:ℝ)+1)) = N*x-i by ring,
      max_eq_left (show 0 ≤ N*x-(i:ℝ) by linarith)]
    rw [max_eq_left (show 0 ≤ 1-((i:ℝ)+1-N*x) by linarith)]
    ring
  · intro j hj; simp at hj ⊢; omega
  · intro j hj hj'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
    have hab : (1:ℝ) ≤ |N*x-j| := by
      by_cases H : j < i
      · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt H
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hh : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
        rw [abs_of_nonpos (by linarith)]; linarith
    simp [max_eq_right (by linarith : 1-|N*x-j| ≤ 0)]
lemma spl (N : ℕ) (hN : 0 < N) : IsSplineInterpolant 0 0 1 N f (g N) := by
  have hn : 0 < (N:ℝ) := by positivity
  refine ⟨contDiffOn_zero.mpr (Continuous.continuousOn (by unfold g; fun_prop)), ?_, ?_⟩
  · intro i hi
    simpa [step, div_eq_mul_inv] using grid N i hN hi
  · intro i hi
    let A := f (i/(N:ℝ))
    let B := f ((i+1:ℕ)/(N:ℝ))
    refine ⟨C ((1+(i:ℝ))*A-(i:ℝ)*B) + C ((N:ℝ)*(B-A))*X, ?_, ?_⟩
    · apply (natDegree_add_le _ _).trans
      simp only [natDegree_C, zero_le, max_eq_right]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · intro x hx
      have hx' : (i:ℝ)/(N:ℝ) ≤ x ∧ x ≤ ((i:ℝ)+1)/(N:ℝ) := by
        simpa [step, div_eq_mul_inv] using hx
      rw [cell N i hi x (by nlinarith [(div_le_iff₀ hn).mp hx'.1])
        (by nlinarith [(le_div_iff₀ hn).mp hx'.2])]
      simp [A,B]; ring

end OMA.P_mo_353708

namespace OMA.P_mo_353708
noncomputable def p (m : ℕ) (x : ℝ) := ∑ n ∈ range m, u n x
lemma err (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x-p m x ∧ f x-p m x ≤ ((1/2:ℝ)^m)^2 := by
  rw [split m, p, add_sub_cancel_left]
  refine ⟨tsum_nonneg (fun n => mul_nonneg (tp (n+m)).le (le_max_right _ _)), ?_⟩
  have h := (ts.mul_right (((1/2:ℝ)^m)^2)).hasSum
  rw [tsum_mul_right, tsum_t, one_mul] at h
  have hh := tsum_of_norm_bounded h (f := fun n => u (n+m) x) (fun n => by
    have ht : t (n+m) = t n * (1/2)^m := by
      unfold t; rw [show n+m+1=n+1+m by omega, pow_add]
    rw [Real.norm_eq_abs, u, abs_of_nonneg (mul_nonneg (tp (n+m)).le (le_max_right _ _)), ht]
    have h1 : 0 ≤ (1/2:ℝ)^m := by positivity
    have h2 := tb n
    have h3 : max (t n*(1/2)^m-x) 0 ≤ (1/2:ℝ)^m := by
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_right h2 h1]
      · exact h1
    calc
      _ ≤ (t n*(1/2)^m)*((1/2:ℝ)^m) := mul_le_mul_of_nonneg_left h3 (mul_nonneg (tp n).le h1)
      _ = _ := by ring)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hh)
lemma pcell (m i : ℕ) (x : ℝ) (hl : (i:ℝ) ≤ (2:ℝ)^m*x) (hr : (2:ℝ)^m*x ≤ (i:ℝ)+1) :
    p m x = (1-((2:ℝ)^m*x-i))*p m (i/(2:ℝ)^m) +
      ((2:ℝ)^m*x-i)*p m ((i+1)/(2:ℝ)^m) := by
  have hn : 0 < (2:ℝ)^m := by positivity
  unfold p
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hnm
  have hnm' := mem_range.mp hnm
  let k : ℕ := 2^(m-(n+1))
  have hk : (2:ℝ)^m * t n = (k:ℝ) := by
    have hm : m = m-(n+1)+(n+1) := by omega
    unfold t k
    push_cast
    rw [show (1/2:ℝ)=2⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv]
    apply (div_eq_iff (by positivity : (2:ℝ)^(n+1) ≠ 0)).2
    exact (congrArg (fun j : ℕ => (2:ℝ)^j) hm).trans (pow_add ..)
  unfold u
  by_cases H : k ≤ i
  · have HH : (k:ℝ) ≤ i := by exact_mod_cast H
    have Hx : t n ≤ x := by by_contra! z; nlinarith [mul_lt_mul_of_pos_left z hn]
    have Ha : t n ≤ (i:ℝ)/(2:ℝ)^m := (le_div_iff₀ hn).2 (by nlinarith)
    have Hb : t n ≤ ((i:ℝ)+1)/(2:ℝ)^m := (le_div_iff₀ hn).2 (by nlinarith)
    simp [max_eq_right (sub_nonpos.mpr Hx), max_eq_right (sub_nonpos.mpr Ha),
      max_eq_right (sub_nonpos.mpr Hb)]
  · have HH : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    have Hx : x ≤ t n := by by_contra! z; nlinarith [mul_lt_mul_of_pos_left z hn]
    have Ha : (i:ℝ)/(2:ℝ)^m ≤ t n := (div_le_iff₀ hn).2 (by nlinarith)
    have Hb : ((i:ℝ)+1)/(2:ℝ)^m ≤ t n := (div_le_iff₀ hn).2 (by nlinarith)
    rw [max_eq_left (sub_nonneg.mpr Hx), max_eq_left (sub_nonneg.mpr Ha), max_eq_left (sub_nonneg.mpr Hb)]
    field_simp
    ring

end OMA.P_mo_353708
open OMA.P_mo_353708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353708.main) := by
  intro h
  have hf : InLip 0 1 0 1 f := by
    refine ⟨contDiffOn_zero.mpr (Continuous.continuousOn ?_), 1, ?_⟩
    · rw [Metric.continuous_iff]
      intro x ε he
      refine ⟨ε, he, ?_⟩
      intro y hy
      simp only [Real.dist_eq] at *
      exact (lip y x).trans_lt hy
    · intro x hx y hy
      simpa using lip x y
  have hi : {x ∈ Ioo (0:ℝ) 1 | ¬ ContDiffAt ℝ ∞ f x}.Infinite := by
    apply (Set.infinite_range_of_injective ta.injective).mono
    rintro x ⟨n,rfl⟩
    exact ⟨⟨tp n, (tb n).trans_lt (by norm_num)⟩, nonsmooth n⟩
  obtain ⟨C,hC,h⟩ := h 0 1 0 1 f (by norm_num) (by norm_num) (by norm_num) hf nLip hi g spl
  have ht : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_lt_nhds hC)).exists
  let N : ℕ := 2^m
  have hN : 0 < N := by dsimp [N]; positivity
  have hn : (N:ℝ) = (2:ℝ)^m := by simp [N]
  obtain ⟨x,hx,hx'⟩ := h N hN
  simp [step] at hx'
  by_cases H : x = 1
  · subst x
    have hg := grid N N hN le_rfl
    rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hg
    rw [hg, sub_self, abs_zero] at hx'
    exact (not_le_of_gt (by positivity : 0 < C*(N:ℝ)⁻¹)) hx'
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 H
  have hnx : 0 ≤ (N:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx.1
  let i := ⌊(N:ℝ)*x⌋₊
  have hil : (i:ℝ) ≤ N*x := Nat.floor_le hnx
  have hir : N*x ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hin : i < N := (Nat.floor_lt hnx).2 (by nlinarith [show 0 < (N:ℝ) by positivity])
  rw [cell N i hin x hil hir] at hx'
  have hp := pcell m i x (by simpa [← hn] using hil) (by simpa [← hn] using hir)
  rw [← hn] at hp
  push_cast at hx'
  have e1 := err m x hx.1
  have e2 := err m ((i:ℝ)/N) (by positivity)
  have e3 := err m (((i:ℝ)+1)/N) (by positivity)
  have h1 : 0 ≤ (N:ℝ)*x-i := by linarith
  have h2 : 0 ≤ 1-((N:ℝ)*x-i) := by linarith
  have hbound : |f x - ((1-((N:ℝ)*x-i))*f (i/(N:ℝ)) + ((N:ℝ)*x-i)*f (((i:ℝ)+1)/N))| ≤ ((1/2:ℝ)^m)^2 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h1 e3.1, mul_nonneg h2 e2.1,
      mul_le_mul_of_nonneg_left e3.2 h1, mul_le_mul_of_nonneg_left e2.2 h2]
  have hh : (N:ℝ)⁻¹ = (1/2:ℝ)^m := by rw [hn, ← inv_pow]; norm_num
  rw [hh] at hx'
  nlinarith [mul_lt_mul_of_pos_right hm (show 0 < (1/2:ℝ)^m by positivity)]
