import OMAStatements.S_oeis_a305441
import Mathlib

/-
# Isolating the coefficient by exact Fourier sampling

-- Credit: @William7743
-- Agent: Codex

OEIS A305441 by Seiichi Manyama, Lean statement by @max-otc.
The arc selection is motivated by the rational-phase analysis in
the notes of @wzwzwz9394 (#2492014) and @shenxicao (#2562283, #2656272).
No unverified asymptotic formula enters the proof.

Write J = floor(sqrt n), M = (J+1)^3 and R = n^(1/3). The finite
product up to J gives the exact degree-n coefficient. Its degree is
strictly below M, so sampling at M roots on a circle of radius
exp(-3/(20 R^2)) isolates that coefficient without any aliasing.

H1 is a finite check modulo 2^32. Direct computation in both factor
orders supports it through 2^30, with 227 zero residues, last 10316.
That computation is external to this proof. H2 asks for pointwise
control off the rational arcs of denominator at most 256, with width
8/R^2 in turns. H3 is an oscillatory lower bound on their union and
retains the difficulty of excluding isolated cancellations. All
three hypotheses are open in this submission.
-/

namespace OMA.R_oeis_a305441_R1

open OMA.S_oeis_a305441 Polynomial Finset

lemma weight_lower (j : ℕ) : j^2 ≤ j*(3*j-1)/2 := by
  by_cases h : j=0
  · simp [h]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [sq,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma coeff_short (u n : ℕ) (lo : n < (u+1)^2) :
    (∏ j ∈ Icc 1 u,(1-(X:ℤ[X])^(j*(3*j-1)/2))).coeff n = a n := by
  let f := fun j : ℕ => (1-(X:ℤ[X])^(j*(3*j-1)/2))
  have stable (L M : ℕ) (le : L ≤ M) (lt : n < (L+1)^2) :
      (∏ j ∈ Icc 1 M,f j).coeff n = (∏ j ∈ Icc 1 L,f j).coeff n := by
    induction M,le using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      have large := (lt.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)).trans_le
        (weight_lower (k+1))
      rw [prod_Icc_succ_top (by omega),show f (k+1)=
        1-(X:ℤ[X])^((k+1)*(3*(k+1)-1)/2) from rfl,mul_sub,mul_one,coeff_sub,
        coeff_mul_X_pow',if_neg large.not_ge,sub_zero,ih]
  exact (stable u (u+n) (Nat.le_add_right _ _) lo).symm.trans
    (stable n (u+n) (Nat.le_add_left _ _) (by nlinarith))

lemma size_bound (u : ℕ) :
    (∏ j ∈ Icc 1 u,(1-(X:ℂ[X])^(j*(3*j-1)/2))).natDegree < (u+1)^3 := by
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  have h (m : ℕ) :
      2*(∑ j ∈ Icc 1 m, j*(3*j-1)/2) ≤ m^2*(m+1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega),mul_add]
      have v := Nat.mul_div_le ((k+1)*(3*(k+1)-1)) 2
      rw [show 3*(k+1)-1=3*k+2 by omega] at v ⊢
      nlinarith only [v,ih]
  have bound : ∑ j ∈ Icc 1 u,(1-(X:ℂ[X])^(j*(3*j-1)/2)).natDegree ≤
      ∑ j ∈ Icc 1 u,j*(3*j-1)/2 := by
    apply sum_le_sum
    intro j _
    refine (natDegree_sub_le _ _).trans ?_
    simp
  refine lt_of_le_of_lt bound ?_
  nlinarith [h u,show u^3 ≥ 0 from Nat.zero_le _]

lemma ortho {M : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z M) (n i : ℕ) (hn : n < M)
    (hi : i < M) :
    ∑ j ∈ range M,(z^i/z^n)^j = if i=n then (M:ℂ) else 0 := by
  have z0 := hz.ne_zero (by omega)
  by_cases eq : i=n
  · subst i
    simp [div_self (pow_ne_zero n z0)]
  rw [if_neg eq]
  have unequal : z^i/z^n≠1 := fun h => eq (hz.pow_inj hi hn
    ((div_eq_one_iff_eq (pow_ne_zero n z0)).mp h))
  have full : (z^i/z^n)^M=1 := by
    rw [div_pow,←pow_mul,←pow_mul,mul_comm i M,mul_comm n M,pow_mul,pow_mul,
      hz.pow_eq_one,one_pow,one_pow,div_one]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul,full,sub_self] :
    (∑ j ∈ range M,(z^i/z^n)^j)*(z^i/z^n-1)=0)).resolve_right (sub_ne_zero.mpr unequal)

lemma fourier_sum {M n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z M) (hn : n < M)
    (f : ℂ[X]) (short : f.natDegree < M) (r : ℂ) :
    ∑ j ∈ range M,eval (r*z^j) f / (z^n)^j =
      (f.coeff n*r^n)*(M:ℂ) := by
  have cut (j : ℕ) :
      eval (r*z^j) f / (z^n)^j =
      ∑ i ∈ range M, f.coeff i*r^i*(z^i/z^n)^j := by
    rw [eval_eq_sum_range,Finset.sum_div]
    refine Eq.trans ?_ (sum_subset (range_mono short) (f:=fun i =>
      f.coeff i*r^i*(z^i/z^n)^j) ?_)
    · apply sum_congr rfl
      intro i _
      rw [mul_pow,div_pow,←pow_mul,mul_comm j i,pow_mul]
      ring
    · intro i _ outside
      rw [coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at outside;omega),zero_mul,zero_mul]
  simp_rw [cut]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  have replace (i : ℕ) (hi : i ∈ range M) := ortho hz n i hn (mem_range.mp hi)
  rw [sum_congr rfl (fun i hi => congrArg (fun x => f.coeff i*r^i*x) (replace i hi))]
  simp [mul_ite,hn]


lemma cast_short (S : Type) [CommRing S] (u n : ℕ) (lo : n < (u+1)^2) :
    (∏ j ∈ Icc 1 u,(1-(X:S[X])^(j*(3*j-1)/2))).coeff n = (a n:S) := by
  have h := congrArg (Int.castRingHom S) (coeff_short u n lo)
  rw [← coeff_map,Polynomial.map_prod] at h
  simpa using h

lemma sample_formula {M n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z M)
    (hn : n < M) (f : ℂ[X]) (degree : f.natDegree < M) (r : ℂ)
    (vanish : f.coeff n=0) :
    ∑ j ∈ range M,eval (r*z^j) f / (z^n)^j = 0 := by
  rw [fourier_sum hz hn f degree r,vanish,zero_mul,zero_mul]

lemma major_dominates (M : ℕ) (v : ℕ → ℂ) (arc : ℕ → Prop) [DecidablePred arc]
    (B : ℝ) (pos : 0 ≤ B) (cap : ∀ j : ℕ,j < M → ¬arc j → ‖v j‖ ≤ B)
    (large : (M:ℝ)*B < ‖∑ j ∈ (range M).filter arc,v j‖) :
    ∑ j ∈ range M,v j ≠ 0 := by
  intro zero
  have balance := sum_filter_add_sum_filter_not (range M) arc v
  rw [zero] at balance
  let small := (range M).filter (fun j => ¬arc j)
  have num : small.card ≤ M :=
    (card_filter_le _ _).trans_eq (card_range _)
  have limit : ‖∑ j ∈ small,v j‖ ≤ (M:ℝ)*B := by
    calc
      _ ≤ ∑ _ ∈ small,B := by
        refine norm_sum_le_of_le _ ?_
        intro j hj
        obtain ⟨mem,no⟩ := mem_filter.mp hj
        exact cap j (mem_range.mp mem) no
      _ = (small.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast num) pos
  rw [eq_neg_of_add_eq_zero_left balance,norm_neg] at large
  exact large.not_ge limit

lemma sampling_grid (n : ℕ) : n < (n.sqrt+1)^3 :=
  (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

lemma norm_root (M : ℕ) :
    ‖Complex.exp (2*Real.pi*Complex.I / M)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re]

/-- A finite modular calculation, with truncation independent of n. -/
def H1 : Prop :=
  ∀ n : ℕ, 10316 < n → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 32768,(1-(X:(ZMod 4294967296)[X])^(j*(3*j-1)/2))).coeff n ≠ 0

/-- A pointwise bound off the major arcs. -/
def H2 : Prop :=
  ∀ n : ℕ, 1073741824 < n →
    let R : ℝ := (n:ℝ)^(1/3:ℝ)
    let M : ℕ := (n.sqrt+1)^3
    let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
    let r : ℂ := Real.exp (-(3:ℝ)/20/R^2)
    let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
      |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
    let V := fun j : ℕ => ∏ i ∈ Icc 1 n.sqrt,
      (1-(r*z^j)^(i*(3*i-1)/2))
    ∀ j : ℕ, j < M → ¬arc j → ‖V j‖ ≤ Real.exp (R/4)

/-- Separation from zero of the finite oscillating major-arc sum. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 1073741824 < n →
    let R : ℝ := (n:ℝ)^(1/3:ℝ)
    let M : ℕ := (n.sqrt+1)^3
    let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
    let r : ℂ := Real.exp (-(3:ℝ)/20/R^2)
    let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
      |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
    let V := fun j : ℕ => ∏ i ∈ Icc 1 n.sqrt,
      (1-(r*z^j)^(i*(3*i-1)/2))
    (M:ℝ)*Real.exp (R/4) < ‖∑ j ∈ (range M).filter arc, V j / (z^n)^j‖

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a305441.main := by
  classical
  intro finite minor major n lo zero
  by_cases small : n ≤ 1073741824
  · apply finite n lo small
    rw [cast_short _ _ _ (by omega),zero,Int.cast_zero]
  have high : 1073741824 < n := by omega
  let R : ℝ := (n:ℝ)^(1/3:ℝ)
  let M : ℕ := (n.sqrt+1)^3
  let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
  let r : ℂ := Real.exp (-(3:ℝ)/20/R^2)
  let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
    |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
  let V := fun j : ℕ => ∏ i ∈ Icc 1 n.sqrt,
    (1-(r*z^j)^(i*(3*i-1)/2))
  have bound : ∀ j : ℕ, j < M → ¬arc j → ‖V j‖ ≤ Real.exp (R/4) := minor n high
  have lower : (M:ℝ)*Real.exp (R/4) < ‖∑ j ∈ (range M).filter arc,V j / (z^n)^j‖ :=
    major n high
  have notZero := major_dominates M (fun j => V j / (z^n)^j) arc (Real.exp (R/4))
    (Real.exp_pos _).le (by
      intro j hj out
      have unit : ‖z‖=1 := norm_root M
      rw [norm_div,norm_pow,norm_pow,unit,one_pow,one_pow,div_one]
      exact bound j hj out) lower
  have hm : n < M := sampling_grid n
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp _ (by omega)
  have evaluated := sample_formula hz hm _ (size_bound n.sqrt) r
    ((cast_short ℂ _ _ (Nat.lt_succ_sqrt' n)).trans (by rw [zero,Int.cast_zero]))
  apply notZero
  simpa only [V,eval_prod,eval_sub,eval_one,eval_pow,eval_X] using evaluated

end OMA.R_oeis_a305441_R1
