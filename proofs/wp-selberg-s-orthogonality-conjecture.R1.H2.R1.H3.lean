import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1
import Mathlib

/-!
# Removing a Dirichlet weight

Write Xⱼ = 2^(2^j). On a shell (Xₖ, Xₖ₊₁] below Xⱼ, the defect of the
exponential weight from 1 is at most log(Xₖ₊₁)/log(Xⱼ) = 2^(k+1)/2^j.
On the t-th shell above Xⱼ, the weight is at most exp(−2^t) ≤ 2^(−t).
Summing the geometric bounds gives a uniform error of ‖b 2‖ + 4K.
A final partial shell adds at most K to the sharp-sum bound.
-/

namespace SelbergAbel

open Finset

def X (j : ℕ) : ℕ := 2^(2^j)

lemma X_zero : X 0=2 := by decide

lemma X_succ (j : ℕ) : X (j+1) = X j ^ 2 := by
  simp only [X,pow_succ (2:ℕ) j,pow_mul]

lemma X_two (j : ℕ) : 2 ≤ X j := by
  induction j with
  | zero => rw [X_zero]
  | succ j ih => rw [X_succ]; nlinarith

lemma X_lt (j : ℕ) : X j < X (j+1) := by
  rw [X_succ]
  have h := X_two j
  nlinarith

lemma X_mono : Monotone X := (strictMono_nat_of_lt_succ X_lt).monotone

lemma le_X (j : ℕ) : j≤X j := by
  induction j with
  | zero => omega
  | succ j ih => have := X_lt j; omega

def pre {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) : E :=
  ∑ r ∈ range (n+1), f r

lemma pre_split {E : Type*} [AddCommMonoid E] (f : ℕ → E) {a b : ℕ} (h : a≤b) :
    pre f b = pre f a + ∑ r ∈ Ioc a b, f r := by
  have eqs : range (b+1) = range (a+1) ∪ Ioc a b := by
    ext i
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have dj : Disjoint (range (a+1)) (Ioc a b) := by
    rw [disjoint_left]
    intro i hi hin
    have := mem_range.mp hi
    have := (mem_Ioc.mp hin).1
    omega
  simp only [pre,eqs,sum_union dj]

/-- Sum an error with geometrically decaying shell bounds to either side of j. -/
theorem sum_error_blocks (f : ℕ → ℝ) (j : ℕ) (B K : ℝ) (hK : 0≤K)
    (hf : ∀ n, 0≤f n) (base : pre f 2≤B)
    (before : ∀ k, k<j → (∑ n ∈ Ioc (X k) (X (k+1)),f n) ≤
      K*(2:ℝ)^(k+1)/(2:ℝ)^j)
    (after : ∀ t : ℕ, (∑ n ∈ Ioc (X (j+t)) (X (j+t+1)),f n) ≤ K*(1/2:ℝ)^t) :
    Summable f ∧ (∑' n, f n)≤B+4*K := by
  have near (k : ℕ) (hk : k≤j) :
      pre f (X k) ≤ B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j := by
    induction k with
    | zero => simpa [X_zero] using base
    | succ k ih =>
      rw [pre_split f (X_lt k).le]
      calc
        _ ≤ (B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j)+K*(2:ℝ)^(k+1)/(2:ℝ)^j :=
          add_le_add (ih (by omega)) (before k (by omega))
        _ = _ := by rw [pow_succ]; ring
  have center : pre f (X j) ≤ B+2*K := by
    apply (near j le_rfl).trans
    gcongr
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mpr
    nlinarith
  have far (t : ℕ) : pre f (X (j+t)) ≤ B+2*K+2*K*(1-(1/2:ℝ)^t) := by
    induction t with
    | zero => simpa using center
    | succ t ih =>
      rw [Nat.add_succ,pre_split f (X_lt (j+t)).le]
      calc
        _ ≤ (B+2*K+2*K*(1-(1/2:ℝ)^t))+K*(1/2:ℝ)^t := add_le_add ih (after t)
        _ = _ := by rw [pow_succ]; ring
  have cap (s : Finset ℕ) : (∑ n∈s,f n) ≤ B+4*K := by
    let t := s.sup id
    have sub : s ⊆ range (X (j+t)+1) := by
      intro n hn
      have h₁ : n≤t := le_sup (f:=id) hn
      have h₂ := le_X (j+t)
      exact mem_range.mpr (by omega)
    apply (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => hf n)).trans
    apply (far t).trans
    have hpos : 0≤K*(1/2:ℝ)^t := by positivity
    nlinarith
  exact ⟨summable_of_sum_le hf cap,Real.tsum_le_of_sum_le hf cap⟩

noncomputable def ratio (j n : ℕ) : ℝ := Real.log n / Real.log (X j)

noncomputable def weight (j n : ℕ) : ℝ := Real.exp (-ratio j n)

noncomputable def delta (j n : ℕ) : ℝ := weight j n - (if n≤X j then 1 else 0)

def mass (b : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ x : ℕ, 2≤x → (∑ n ∈ Ioc x (x^2), ‖b n‖)≤K

lemma log_X (j : ℕ) : Real.log (X j) = (2:ℝ)^j * Real.log 2 := by
  simp [X,Real.log_pow]

lemma log_X_pos (j : ℕ) : 0 < Real.log (X j) := by
  rw [log_X]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

lemma ratio_nonneg (j n : ℕ) : 0 ≤ ratio j n :=
  div_nonneg (Real.log_natCast_nonneg _) (log_X_pos _).le

lemma weight_le_one (j n : ℕ) : weight j n ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ratio_nonneg _ _))

lemma ratio_X (j k : ℕ) : ratio j (X k) = (2:ℝ)^k / 2^j := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [ratio,log_X,log_X]
  field_simp

lemma ratio_mono {j m n : ℕ} (hm : 0 < m) (hmn : m≤n) : ratio j m ≤ ratio j n := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) (log_X_pos _).le

lemma delta_before {j k n : ℕ} (hk : k<j) (hn : n ∈ Ioc (X k) (X (k+1))) :
    |delta j n| ≤ (2:ℝ)^(k+1)/2^j := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hpos : 0<n := by have := X_two k; omega
  have hcut := hn₂.trans (X_mono (show k+1≤j by omega))
  rw [delta,if_pos hcut,abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
  calc
    _ ≤ ratio j n := by
      have := Real.add_one_le_exp (-ratio j n)
      unfold weight
      linarith
    _ ≤ ratio j (X (k+1)) := ratio_mono hpos hn₂
    _ = _ := ratio_X _ _

lemma delta_after {j t n : ℕ} (hn : n ∈ Ioc (X (j+t)) (X (j+t+1))) :
    |delta j n| ≤ (1/2:ℝ)^t := by
  obtain ⟨hn₁,_⟩ := mem_Ioc.mp hn
  have hcut : ¬ n≤X j := by have := X_mono (show j≤j+t by omega); omega
  have hratio : (2:ℝ)^t ≤ ratio j n := by
    calc
      _ = ratio j (X (j+t)) := by rw [ratio_X,pow_add]; field_simp
      _ ≤ ratio j n := ratio_mono (by have := X_two (j+t); omega) hn₁.le
  rw [delta,if_neg hcut,sub_zero,weight,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    one_div,inv_pow]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp (ratio j n)]

lemma block_bound (b : ℕ → ℂ) {K q : ℝ} (hm : mass b K) (j k : ℕ) (hq : 0≤q)
    (he : ∀ n ∈ Ioc (X k) (X (k+1)), |delta j n|≤q) :
    (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * |delta j n|) ≤ K*q := by
  calc
    _ ≤ ∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * q :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (he n hn) (norm_nonneg _)
    _ = (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖) * q := (sum_mul ..).symm
    _ ≤ K*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      simpa only [X_succ] using hm (X k) (X_two k)

/-- The discrepancy of the Abel weights from the cutoff is absolutely summable
against every sequence with uniformly bounded shell mass. -/
theorem absolute_error (b : ℕ → ℂ) (h0 : b 0=0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖b n‖ * |delta j n|) ∧
    (∑' n, ‖b n‖ * |delta j n|) ≤ ‖b 2‖+4*K := by
  have hK : 0≤K := (sum_nonneg (fun n _ => norm_nonneg _)).trans (hm 2 le_rfl)
  apply sum_error_blocks _ j _ _ hK (fun n => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · have d1 : delta j 1 = 0 := by
      simp [delta,weight,ratio,show 1≤X j by have := X_two j; omega]
    have d2 : |delta j 2| ≤ 1 := by
      rw [delta,if_pos (X_two j),abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
      have h : 0 < weight j 2 := Real.exp_pos _
      linarith
    simpa [pre,sum_range_succ,h0,d1] using
      (mul_le_mul_of_nonneg_left d2 (norm_nonneg (b 2)))
  · intro k hk
    calc
      _ ≤ K * ((2:ℝ)^(k+1)/2^j) := block_bound b hm j k (by positivity)
        (fun _ hn => delta_before hk hn)
      _ = _ := by ring
  · intro t
    exact block_bound b hm j (j+t) (by positivity) (fun _ hn => delta_after hn)

noncomputable def weighted (b : ℕ → ℂ) (j n : ℕ) : ℂ := (weight j n : ℂ) * b n

noncomputable def cut (b : ℕ → ℂ) (N n : ℕ) : ℂ := if n≤N then b n else 0

noncomputable def diff (b : ℕ → ℂ) (j n : ℕ) : ℂ := (delta j n : ℂ) * b n

lemma cut_zero (b : ℕ → ℂ) {N n : ℕ} (hn : n ∉ range (N+1)) : cut b N n = 0 := by
  rw [cut,if_neg]
  have := mem_range.not.mp hn
  omega

lemma cut_sum (b : ℕ → ℂ) (N : ℕ) : HasSum (cut b N) (pre b N) := by
  have hs : HasSum (cut b N) (∑ n ∈ range (N+1), cut b N n) :=
    hasSum_sum_of_ne_finset_zero (f:=cut b N) (s:=range (N+1)) (fun _ => cut_zero b)
  convert hs using 1
  exact sum_congr rfl (fun n h => by rw [cut,if_pos (by have := mem_range.mp h; omega)])

lemma weighted_eq (b : ℕ → ℂ) (j n : ℕ) :
    weighted b j n = diff b j n + cut b (X j) n := by
  by_cases h : n≤X j
  · simp [weighted,diff,delta,cut,h]
    ring
  · simp [weighted,diff,delta,cut,h]

lemma norm_diff (b : ℕ → ℂ) (j n : ℕ) : ‖diff b j n‖ = ‖b n‖*|delta j n| := by
  rw [diff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]

/-- At each double-exponential cutoff, the Abel sum converges absolutely and
differs from the sharp sum by a uniform constant. -/
theorem abel_difference (b : ℕ → ℂ) (h0 : b 0 = 0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖weighted b j n‖) ∧
    ‖(∑' n, weighted b j n) - pre b (X j)‖ ≤ ‖b 2‖ + 4*K := by
  obtain ⟨hs, bound⟩ := absolute_error b h0 hm j
  have H : Summable (fun n => ‖diff b j n‖) := by simpa only [norm_diff] using hs
  have C := cut_sum b (X j)
  have Cn : Summable (fun n => ‖cut b (X j) n‖) :=
    summable_of_ne_finset_zero (s:=range (X j+1)) (fun _ hn => by rw [cut_zero b hn,norm_zero])
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [weighted_eq]; exact norm_add_le _ _) (H.add Cn)
  · simp_rw [weighted_eq]
    rw [H.of_norm.tsum_add C.summable,C.tsum_eq,add_sub_cancel_right]
    exact (norm_tsum_le_tsum_norm H).trans (by simpa only [norm_diff] using bound)

lemma exists_shell {N : ℕ} (hN : 2≤N) : ∃ j, X j≤N ∧ N<X (j+1) := by
  have hex : ∃ j, N < X (j+1) := ⟨N, (Nat.lt_succ_self _).trans_le (le_X _)⟩
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  cases hk : k with
  | zero => simpa only [X_zero] using hN
  | succ t =>
    have u : t<k := by omega
    exact le_of_not_gt (Nat.find_min hex u)

/-- Bounded Abel means along the sparse sequence control the sharp sums
at every integer N≥2. -/
theorem bounded_sharp (b : ℕ → ℂ) (h0 : b 0=0) {K M : ℝ} (hm : mass b K)
    (hM : ∀ j, ‖∑' n, weighted b j n‖ ≤ M) {N : ℕ} (hN : 2≤N) :
    ‖pre b N‖ ≤ M + ‖b 2‖ + 5*K := by
  obtain ⟨j,h₁,h₂⟩ := exists_shell hN
  have bd := (abel_difference b h0 hm j).2
  have center : ‖pre b (X j)‖ ≤ M + (‖b 2‖+4*K) := by
    let A := ∑' n, weighted b j n
    calc
      _ = ‖A - (A-pre b (X j))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A‖ + ‖A-pre b (X j)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hM j) bd
  have tail : ‖∑ n ∈ Ioc (X j) N, b n‖ ≤ K := by
    calc
      _ ≤ ∑ n ∈ Ioc (X j) N, ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc (X j) (X (j+1)), ‖b n‖ := sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right h₂.le) (fun _ _ _ => norm_nonneg _)
      _ ≤ K := by simpa only [X_succ] using hm (X j) (X_two _)
  rw [pre_split b h₁]
  exact (norm_add_le _ _).trans ((add_le_add center tail).trans (by linarith))

end SelbergAbel

theorem OMA.solution : OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R1.H3 := by
  intro b K M h0 hm hM N hN
  exact SelbergAbel.bounded_sharp b h0 hm hM hN
