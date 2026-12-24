import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib
section
namespace OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1
open OMA.S_arxiv_2210_00027 Finset
def H1 : Prop := ∀ p : ℝ, 2 < p → ∀ C ∈ boundConstants p,
    ∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p
def H2 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p) →
    ∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p
def H3 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p) → hilbertNorm p ≤ C
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2210_00027_R1_H2_R1.H4 := by
  intro finite parity sharp p hp C hC
  exact sharp p hp C hC.1 (parity p hp C hC.1 (finite p hp C hC))
end OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1
end
section
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology
theorem sub_H1 : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H1 := by
  intro p hp C hC m x b
  let S := (range m).image (fun j : ℕ => (j:ℤ))
  let a : ℤ →₀ ℝ := Finsupp.onFinset S (fun j => if j ∈ S then x j.toNat else 0)
    (by intro j hj; by_contra h; simp [h] at hj)
  have ss : a.support ⊆ S := Finsupp.support_onFinset_subset
  have ha (j : ℕ) (hj : j ∈ range m) : a j = x j := by
    have mem : (j:ℤ) ∈ S := mem_image.mpr ⟨j,hj,rfl⟩
    simp [a,mem]
  have sum (g : ℤ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
      a.sum g = ∑ j ∈ range m, g j (x j) := by
    rw [Finsupp.sum_of_support_subset a ss g (fun i _ => hg i)]
    unfold S
    rw [sum_image (Nat.cast_injective (R := ℤ)).injOn]
    exact sum_congr rfl fun j hj => by rw [ha j hj]
  obtain ⟨hs,hu⟩ := hC.2 a
  have r := (hs.sum_le_tsum ((range m).image (fun i : ℕ => (i:ℤ) + b))
    (fun i _ => by positivity)).trans hu
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega),
    sum (fun _ x => |x| ^ p) (by intro; simp [Real.zero_rpow (by linarith : p ≠ 0)])] at r
  refine le_trans (le_of_eq ?_) r
  apply sum_congr rfl
  intro i _
  rw [R,sum _ (by intro; simp)]
  push_cast <;> rfl
end
section
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology
private theorem parity_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*2), f i =
    (∑ i ∈ range m, f (i*2)) + ∑ i ∈ range m, f (i*2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,show m*2+2 = m*2+1+1 from rfl,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    ring
private theorem avg_sum {p : ℝ} (hp : 2 < p) (m : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ range m, |(f i + g i)/2| ^ p) ≤
      ((∑ i ∈ range m, |f i| ^ p) + ∑ i ∈ range m, |g i| ^ p)/2 := by
  rw [← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro i _
  have h := (convexOn_rpow (show 1 ≤ p by linarith)).2 (x := |f i|) (y := |g i|)
    (abs_nonneg (f i)) (abs_nonneg (g i)) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (show 0 ≤ p by linarith))
    (h.trans_eq (by ring))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (f i) (g i)]
theorem sub_H2 : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H2 := by
  intro p hp C hC hs r
  induction r with
  | zero =>
    intro x
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  | succ r ih =>
    intro x
    rw [pow_succ,parity_sum,parity_sum (2^r) (fun j => |x j| ^ p)]
    let m : ℕ := 2^r
    let a (j : ℕ) := x (j*2)
    let b (j : ℕ) := x (j*2+1)
    let H (y : ℕ → ℝ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / ((i:ℝ) - (j:ℝ))
    let P (y : ℕ → ℝ) (k : ℤ) (i : ℕ) :=
      1 / Real.pi * ∑ j ∈ range m, y j / (((i:ℝ) + (k:ℝ) - (j:ℝ)) + 1/2)
    let L (i : ℕ) := 1 / Real.pi * ∑ j ∈ range (m*2), x j / ((i:ℝ) - (j:ℝ))
    have ev (i) : L (i*2) = (H a i + P b (-1) i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2 - j*2 = 2 * (i-j:ℝ) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2 - (j*2+1) = 2 * ((i:ℝ) + -1 - j + 1/2) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    have od (i) : L (i*2+1) = (H b i + P a 0 i)/2 := by
      unfold L H P a b
      rw [parity_sum]
      push_cast
      simp_rw [show ∀ j : ℕ, (i:ℝ)*2+1 - j*2 = 2 * ((i:ℝ) + 0 - j + 1/2) from fun j => by ring,
        show ∀ j : ℕ, (i:ℝ)*2+1 - (j*2+1) = 2 * (i-j:ℝ) from fun j => by ring,
        div_mul_eq_div_div_swap,← sum_div]
      ring
    let B (y : ℕ → ℝ) := C^p * ∑ j ∈ range m, |y j|^p
    change (∑ i ∈ range m, |L (i*2)| ^ p) + (∑ i ∈ range m, |L (i*2+1)| ^ p) ≤ _
    simp_rw [ev,od]
    rw [mul_add]
    refine le_trans (add_le_add (avg_sum hp m (H a) (P b (-1)))
      (avg_sum hp m (H b) (P a 0))) ?_
    have h₁ : (∑ i ∈ range m, |H a i| ^ p) ≤ B a := ih a
    have h₂ : (∑ i ∈ range m, |H b i| ^ p) ≤ B b := ih b
    have h₃ : (∑ i ∈ range m, |P b (-1) i| ^ p) ≤ B b := hs m b (-1)
    have h₄ : (∑ i ∈ range m, |P a 0 i| ^ p) ≤ B a := hs m a 0
    change _ ≤ B a + B b
    linarith
end
section
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped Topology
private theorem grow {D E : ℕ → ℝ} {a b : ℝ} (hd : Tendsto D atTop atTop)
    (hab : b < a) (h : ∀ᶠ n in atTop, a * (D (n+1) - D n) ≤ E (n+1) - E n) :
    ∀ᶠ n in atTop, b * D n < E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have aux (n) (hn : N ≤ n) : a * (D n - D N) ≤ E n - E N := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih => linarith [hN k hk]
  filter_upwards [eventually_ge_atTop N,hd.eventually
    (eventually_gt_atTop ((a * D N - E N) / (a-b)))] with n hn hm
  have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hm
  linarith [aux n hn]
private theorem power_sum (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ((i:ℝ)+1)^(t-1)) / ((n:ℝ)+1)^t)
      atTop (𝓝 (1/t)) := by
  let D (n : ℕ) := ((n:ℝ)+1)^t
  let E (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)^(t-1)
  have dn (n) : 0 < D n := by unfold D; positivity
  have dlim : Tendsto D atTop atTop :=
    (tendsto_rpow_atTop ht).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall fun n => ne_of_gt (by positivity : 0 < 1 / ((n:ℝ)+1))⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let A (n : ℕ) := (D (n+1)-D n) / (E (n+1)-E n)
  have de (n) : E (n+1)-E n = ((n:ℝ)+1)^(t-1) := by simp [E,sum_range_succ]
  have dp (n) : 0 < E (n+1) - E n := by rw [de]; positivity
  have lim : Tendsto A atTop (𝓝 t) := by
    have r := (Real.hasDerivAt_rpow_const (x := 1) (p := t)
      (Or.inl one_ne_zero)).tendsto_slope_zero.comp hlim
    simp only [Function.comp_def,smul_eq_mul,Real.one_rpow,mul_one] at r
    refine r.congr' (Eventually.of_forall fun n => ?_)
    unfold A
    rw [de]
    unfold D
    push_cast
    set u := (n:ℝ) + 1
    have hu : 0 < u := by unfold u; positivity
    rw [show 1 + 1/u = (u+1)/u by field_simp, Real.div_rpow (by positivity) hu.le,
      Real.rpow_sub_one hu.ne']
    field_simp
  change Tendsto (fun n => E n / D n) _ _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have aux : ∀ᶠ n in atTop, a * (D (n+1)-D n) ≤ E (n+1)-E n := by
      filter_upwards [(lim.const_mul a).eventually (gt_mem_nhds ((lt_div_iff₀ ht).mp ha'))] with n hn
      change a * ((D (n+1)-D n) / (E (n+1)-E n)) < 1 at hn
      rw [← mul_div_assoc,div_lt_iff₀ (dp n),one_mul] at hn
      exact hn.le
    exact (grow dlim ha aux).mono fun n hn => (lt_div_iff₀ (dn n)).mpr hn
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have aux : ∀ᶠ n in atTop, -a * (D (n+1)-D n) ≤ -E (n+1) - -E n := by
      filter_upwards [(lim.const_mul a).eventually (lt_mem_nhds ((div_lt_iff₀ ht).mp ha))] with n hn
      change 1 < a * ((D (n+1)-D n) / (E (n+1)-E n)) at hn
      rw [← mul_div_assoc,lt_div_iff₀ (dp n),one_mul] at hn
      linarith
    filter_upwards [grow (E := fun n => -E n) dlim (neg_lt_neg ha') aux] with n hn
    rw [div_lt_iff₀ (dn n)]
    linarith
private theorem partial_cot (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    Tendsto (fun m : ℕ => 2 * ∑ k ∈ range (m+1),
      (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s))) atTop
      (𝓝 (Real.pi * Real.cot (Real.pi * (s/2)))) := by
  let x := s / 2
  have hx : (x:ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n,hn⟩
    have e : (n:ℝ) = x := by exact_mod_cast hn
    unfold x at e
    have h : (0:ℝ) < n := by linarith
    have g : (n:ℝ) < 1 := by linarith
    have : (0:ℤ) < n := by exact_mod_cast h
    have : n < 1 := by exact_mod_cast g
    omega
  let A (k : ℕ) := 1 / (x + (k:ℝ))
  let B (k : ℕ) := 1 / ((k:ℝ) + 1 - x)
  have hc : Tendsto (fun m => ∑ k ∈ range m, (A (k+1) - B k)) atTop
      (𝓝 (Real.pi * Real.cot (Real.pi*x) - 1/x)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_logDeriv_euler_cot_sub hx)
    have tr (k) : cotTerm x k = ((A (k+1) - B k : ℝ):ℂ) := by
      unfold cotTerm A B
      push_cast
      rw [show (x:ℂ) - (k+1) = -(k+1-(x:ℂ)) by ring,div_neg]
      ring
    simp only [Function.comp_def,tr,← Complex.ofReal_sum,Complex.ofReal_re,← Complex.ofReal_mul,
      ← Complex.ofReal_cot,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub] at h
    exact h
  have hb : Tendsto B atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-x)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h := (hc.const_add (1/x)).sub hb
  rw [sub_zero,add_sub_cancel] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [sum_sub_distrib]
  conv_rhs =>
    rw [sum_sub_distrib,mul_sub,mul_sum,mul_sum,sum_range_succ',sum_range_succ]
  have aa (k : ℕ) : 2 * (1 / (2*(k:ℝ)+s)) = A k := by
    unfold A x
    rw [show 2*(k:ℝ)+s = 2*(s/2+k) by ring,← mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  have bb (k : ℕ) : 2 * (1 / (2*(k:ℝ)+2-s)) = B k := by
    unfold B x
    rw [show 2*(k:ℝ)+2-s = 2*((k:ℝ)+1-s/2) by ring,← mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simp_rw [aa,bb]
  rw [show A 0 = 1/x by simp [A]]
  ring
private noncomputable def pairTerm (s i j : ℝ) :=
  i^(s-1) * (j^(-s)/(j-i) + j^(-s)/(j+i))
private theorem pair_bound (s : ℝ) (hu : s < 1) (i n : ℝ) (hi : 0 < i)
    (hin : i < n) (m : ℕ) :
    2 * (∑ k ∈ range m, (i^(2*(k:ℝ)+s-1) / n^(2*(k:ℝ)+s) -
      i^(2*(k:ℝ)+2-s-1) / n^(2*(k:ℝ)+2-s))) ≤
      n * (pairTerm s i n + pairTerm s n i) := by
  have hn := hi.trans hin
  let r := i/n
  have hr : 0 < r := div_pos hi hn
  have h1 : r < 1 := (div_lt_one hn).mpr hin
  have h2 : 0 < 1-r^2 := by nlinarith
  have eq (a : ℝ) (k : ℕ) :
      i^(2*(k:ℝ)+a-1) / n^(2*(k:ℝ)+a) = (r^2)^k * (r^(a-1) / n) := by
    rw [add_sub_assoc,Real.rpow_add hi,Real.rpow_add hn,← pow_mul,
      ← Real.rpow_natCast]
    push_cast
    unfold r
    rw [Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,Real.rpow_sub_one hn.ne']
    field_simp
  have val : n * (pairTerm s i n + pairTerm s n i) =
      2 * (1/(1-r^2) * (r^(s-1)/n - r^(2-s-1)/n)) := by
    unfold pairTerm r
    rw [show 2-s-1 = 1-s by ring,Real.div_rpow hi.le hn.le,Real.div_rpow hi.le hn.le,
      Real.rpow_sub_one hn.ne',Real.rpow_sub_one hi.ne',Real.rpow_sub hn,Real.rpow_sub hi,
      Real.rpow_one,Real.rpow_one,Real.rpow_neg hi.le,Real.rpow_neg hn.le]
    have hni := sub_pos.mpr hin
    have hij := sub_ne_zero.mpr hin.ne
    have hsq : 0 < n^2 - i^2 := by nlinarith
    field_simp
    ring
  simp_rw [eq s,show ∀ k : ℕ, 2*(k:ℝ)+2-s = 2*k+(2-s) from fun k => by ring,
    eq (2-s),← mul_sub]
  rw [← sum_mul,val]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right
  · rw [le_div_iff₀ h2,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  · apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr h1.le (by linarith)) hn.le
private noncomputable def testEnergy (s : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, pairTerm s (i+1) (j+1)
private theorem inc_bound (s : ℝ) (hu : s < 1) (n m : ℕ) :
    2 * (∑ k ∈ range m, ((∑ i ∈ range n, ((i:ℝ)+1)^(2*(k:ℝ)+s-1)) / ((n:ℝ)+1)^(2*(k:ℝ)+s) -
      (∑ i ∈ range n, ((i:ℝ)+1)^(2*(k:ℝ)+2-s-1)) / ((n:ℝ)+1)^(2*(k:ℝ)+2-s))) ≤
      ((n:ℝ)+1) * (testEnergy s (n+1) - testEnergy s n) := by
  let f (i j : ℕ) := pairTerm s (i+1) (j+1)
  have e : testEnergy s (n+1) - testEnergy s n =
      (∑ i ∈ range n, (f i n + f n i)) + f n n := by
    change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j) - _ = _
    rw [sum_range_succ]
    simp_rw [sum_range_succ,sum_add_distrib]
    unfold testEnergy f
    ring
  have pos : 0 ≤ f n n := by
    unfold f pairTerm
    rw [sub_self,div_zero,zero_add]
    positivity
  simp_rw [sum_div,← sum_sub_distrib]
  rw [sum_comm,mul_sum,e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pos) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact pair_bound s hu _ _ (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right (mem_range.mp hi) 1) m
private theorem energy_low (s : ℝ) (hs : 0 < s) (hu : s < 1) (C : ℝ)
    (bound : ∀ n : ℕ, testEnergy s n ≤ C * ∑ i ∈ range n, 1 / ((i:ℝ)+1)) :
    Real.pi * Real.cot (Real.pi * (s/2)) ≤ C := by
  apply le_of_tendsto (partial_cot s hs hu)
  apply Eventually.of_forall
  intro m
  let l := 2 * ∑ k ∈ range (m+1), (1 / (2*(k:ℝ)+s) - 1 / (2*(k:ℝ)+2-s))
  let v (n : ℕ) (a : ℝ) := (∑ i ∈ range n, ((i:ℝ)+1)^(a-1)) / ((n:ℝ)+1)^a
  let f (n : ℕ) := 2 * ∑ k ∈ range (m+1), (v n (2*k+s) - v n (2*k+2-s))
  have hf : Tendsto f atTop (𝓝 l) := by
    unfold f l
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_)
    exact (power_sum (2*k+s) (by positivity)).sub
      (power_sum (2*k+2-s) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  change l ≤ C
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  let D (n : ℕ) := ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have he : ∀ᶠ n in atTop, a * (D (n+1)-D n) ≤ testEnergy s (n+1) - testEnergy s n := by
    filter_upwards [hf.eventually (lt_mem_nhds ha')] with n hn
    have low := (le_of_lt hn).trans (inc_bound s hu n (m+1))
    unfold D
    rw [sum_range_succ,add_sub_cancel_left,mul_one_div,div_le_iff₀ (by positivity)]
    exact low.trans_eq (mul_comm _ _)
  obtain ⟨n,hn⟩ := (grow Real.tendsto_sum_range_one_div_nat_succ_atTop ha he).exists
  exact (not_lt_of_ge (bound n)) hn
private noncomputable def mirror (n : ℕ) (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then u (n-1-i) else if n < i ∧ i ≤ 2*n then v (i-n-1) else 0
private theorem mirror_sum (n m : ℕ) (hm : 2*n < m) (u v : ℕ → ℝ)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ range m, g i (mirror n u v i)) =
    (∑ i ∈ range n, g (n-1-i) (u i)) + ∑ i ∈ range n, g (n+1+i) (v i) := by
  let f (i) := g i (mirror n u v i)
  have he : (∑ i ∈ range (n+1+n), f i) = ∑ i ∈ range m, f i := by
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ h
    simp only [mem_range] at h
    simp [f,mirror,show ¬i < n by omega,show ¬i ≤ 2*n by omega,hg]
  have hn : f n = 0 := by simp [f,mirror,hg]
  rw [← he,sum_range_add f (n+1),sum_range_succ,hn,add_zero,← sum_range_reflect f n]
  congr 1
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    simp [f,mirror,show n-1-i < n by omega,show n-1-(n-1-i) = i by omega]
  · apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    simp [f,mirror,show ¬n+1+i < n by omega,show n < n+1+i by omega,
      show n+1+i ≤ 2*n by omega,show n+1+i-n-1 = i by omega]
private theorem mirror_mass (n m : ℕ) (hm : 2*n < m)
    (u v : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hu : ∀ i, |u i| ^ p = 1 / ((i:ℝ)+1)) (hv : ∀ i, |v i| = |u i|) :
    (∑ i ∈ range m, |mirror n u v i| ^ p) = 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1) := by
  rw [mirror_sum n m hm u v (fun _ x => |x|^p) (by intro; simp [Real.zero_rpow hp.ne'])]
  simp_rw [hv,hu,two_mul]
private theorem mirror_form (n m : ℕ) (hm : 2*n < m) (s : ℝ) :
    let u (j : ℕ) := ((j:ℝ)+1)^(-s)
    let v (i : ℕ) := ((i:ℝ)+1)^(s-1)
    let x := mirror n u (fun j => -u j)
    let y := mirror n v v
    (∑ i ∈ range m, y i * (1 / Real.pi * ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ)))) =
      2 * (1 / Real.pi * testEnergy s n) := by
  intro u v x y
  let F (i : ℕ) := ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ))
  have split (i : ℕ) : F i =
      (∑ j ∈ range n, u j / ((i:ℝ) - ((n-1-j:ℕ):ℝ))) +
      ∑ j ∈ range n, -u j / ((i:ℝ) - ((n+1+j:ℕ):ℝ)) :=
    mirror_sum n m hm _ _ (fun j a => a / ((i:ℝ) - (j:ℝ))) (by simp)
  have he (i : ℕ) (hi : i ∈ range n) (k : ℕ) (h : k = n-1-i ∨ k = n+1+i) :
      v i * (1 / Real.pi * F k) =
        1 / Real.pi * ∑ j ∈ range n, pairTerm s (i+1) (j+1) := by
    rw [split,← sum_add_distrib,mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have ci (l : ℕ) (hl : l < n) :
        ((n-1-l:ℕ):ℝ) = n - ((l:ℝ)+1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [ci j (mem_range.mp hj)]
    unfold pairTerm v u
    rcases h with rfl | rfl
    · rw [ci i (mem_range.mp hi)]
      push_cast
      rw [show (n:ℝ) - (i+1) - (n - (j+1)) = (j+1:ℝ) - (i+1) by ring,
        show (n:ℝ) - (i+1) - (n+1+j) = -((j+1:ℝ) + (i+1)) by ring,neg_div_neg_eq]
      ring
    · push_cast
      rw [show (n:ℝ)+1+i - (n-(j+1)) = (j+1:ℝ) + (i+1) by ring,
        show (n:ℝ)+1+i - (n+1+j) = -((j+1:ℝ) - (i+1)) by ring,neg_div_neg_eq]
      ring
  rw [mirror_sum n m hm v v (fun i a => a * (1 / Real.pi * F i)) (by simp),two_mul]
  unfold testEnergy
  rw [mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i h => he i h _ (Or.inl rfl)))
    (sum_congr rfl (fun i h => he i h _ (Or.inr rfl)))
theorem sub_H3 : OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.H3 := by
  intro p hp C hC h
  have hp0 : 0 < p := by linarith
  let s := 1/p
  let q := Real.conjExponent p
  have hs : 0 < s := by unfold s; positivity
  have hu : s < 1 := (div_lt_one hp0).mpr (by linarith)
  have hc : Real.HolderConjugate p q :=
    Real.HolderConjugate.conjExponent (by linarith)
  have he : s + 1/q = 1 := by simpa only [s,one_div] using hc.inv_add_inv_eq_one
  have hq : 0 < q := by
    have h' : 0 < 1/q := by linarith
    exact one_div_pos.mp h'
  rw [hilbertNorm,if_neg (not_le.mpr hp),one_div,Real.tan_eq_sin_div_cos,inv_div,
    ← Real.cot_eq_cos_div_sin,show Real.pi / (2*p) = Real.pi * (s/2) by unfold s; ring]
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply energy_low s hs hu
  intro n
  let m := 2^(2*n)
  have hm : 2*n < m := Nat.lt_two_pow_self
  let u (j : ℕ) := ((j:ℝ)+1)^(-s)
  let v (i : ℕ) := ((i:ℝ)+1)^(s-1)
  let x := mirror n u (fun j => -u j)
  let y := mirror n v v
  let F (i : ℕ) := 1 / Real.pi * ∑ j ∈ range m, x j / ((i:ℝ) - (j:ℝ))
  let T := 2 * ∑ i ∈ range n, 1 / ((i:ℝ)+1)
  have ht : 0 ≤ T := by unfold T; positivity
  have hx : (∑ i ∈ range m, |x i|^p) = T := by
    refine mirror_mass n m hm _ _ _ hp0 ?_ (fun _ => abs_neg _)
    intro i
    unfold u
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show -s*p = -1 by unfold s; field_simp,Real.rpow_neg_one,one_div]
  have hy : (∑ i ∈ range m, |y i|^q) = T := by
    refine mirror_mass n m hm _ _ _ hq ?_ (fun _ => rfl)
    intro i
    unfold v
    rw [abs_of_pos (by positivity),← Real.rpow_mul (by positivity),
      show (s-1)*q = -1 by rw [show s-1 = -(1/q) by linarith]; field_simp,
      Real.rpow_neg_one,one_div]
  have hf : (∑ i ∈ range m, |F i| ^ p) ≤ C ^ p * T := by rw [← hx]; exact h (2*n) x
  have a : (∑ i ∈ range m, |F i|^p) ^ (1 / p) ≤ C * T^(1/p) := by
    apply (Real.rpow_le_rpow (by positivity) hf hs.le).trans_eq
    rw [Real.mul_rpow (by positivity) ht,← Real.rpow_mul hC,mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have b : 2 * (1 / Real.pi * testEnergy s n) ≤ C * T := by
    rw [← mirror_form n m hm s]
    refine le_trans (Real.inner_le_Lp_mul_Lq (range m) y F hc.symm) ?_
    rw [hy]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ T^(1/q))).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add_of_nonneg ht (by positivity) (by positivity),
      show 1/q+1/p=1 by unfold s at he; linarith,Real.rpow_one]
  unfold T at b
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ Real.pi_pos] at b
  linarith
end
theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1.H4 :=
  OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1.main sub_H1 sub_H2 sub_H3
