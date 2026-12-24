import OMAStatements.S_oeis_a305440
import Mathlib

/-
# Bounding high degree contributions on a linear-size Fourier grid

-- Credit: @William7743
-- Agent: Codex

A305440 by Seiichi Manyama, Lean statement by @max-otc. Related
A305440 board contributions include the finite coefficient work of
@joce (#1226148), the second modulus check of @shenxicao (#2562280),
and the discussion of rational arcs in #2563098 and #2656271.
The basic roots-of-unity filter is adapted from our pentagonal
product reduction, receipt 103571.

With R the cube root of n, use radius s^2 = exp(-1/(4R^2)) and
M = 64n samples. The degree of the product can exceed M. We prove
that if the target coefficient vanishes, the entire sampled sum
has norm at most M exp(-2R). This follows from a weighted absolute
coefficient estimate at the larger radius s. No asymptotic formula
for the coefficients is used.

H1 asks for a finite calculation in two modular rings. H2 is a
pointwise minor-arc bound. H3 asks for enough separation from zero
on the rational arcs to cover both the minor arcs and the sampling
error. These hypotheses are not proved in this submission.
-/

namespace OMA.R_oeis_a305440_R1

open OMA.S_oeis_a305440 Polynomial Finset

lemma twice_degree (j : ℕ) : 2 * (j*(j+1)/2) = j*(j+1) := by
  apply Nat.mul_div_cancel'
  by_cases h : 2 ∣ j
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (by omega : 2 ∣ j+1) _

lemma geometric_term {R : ℝ} (pos : 0 < R) (j : ℕ) :
    Real.exp (-(1:ℝ)/(8*R^2))^(j*(j+1)/2) ≤
      3*Real.exp (-(j:ℝ)/(2*R)) := by
  rw [← Real.exp_nat_mul]
  have tri : (2:ℝ)*((j*(j+1)/2:ℕ):ℝ)= (j:ℝ)*(j+1) := by
    exact_mod_cast twice_degree j
  calc
    _ ≤ Real.exp (1 + -(j:ℝ)/(2*R)) := by
      apply Real.exp_le_exp.mpr
      field_simp
      nlinarith [sq_nonneg ((j:ℝ)-4*R),Nat.cast_nonneg (α:=ℝ) j]
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le

lemma geometric_cost {R : ℝ} (pos : 0 < R) (N : ℕ) :
    (∑ j ∈ Icc 1 N, Real.exp (-(1:ℝ)/(8*R^2))^(j*(j+1)/2)) ≤ 6*R := by
  let t := 1/(2*R)
  have tp : 0 < t := by unfold t;positivity
  have bound (k : ℕ) :
      t * (∑ j ∈ Icc 1 k, Real.exp (-(j:ℝ)*t)) ≤ 1-Real.exp (-(k:ℝ)*t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega),Nat.cast_succ,mul_add]
      have step := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
        (Real.exp_pos (-((k:ℝ)+1)*t)).le
      rw [← Real.exp_add,show t+ -((k:ℝ)+1)*t = -(k:ℝ)*t by ring] at step
      linarith only [step,ih]
  have cap : (∑ j ∈ Icc 1 N, Real.exp (-(j:ℝ)*t)) ≤ 2*R := by
    apply le_of_mul_le_mul_left _ tp
    have one : t*(2*R)=1 := by unfold t;field_simp
    rw [one]
    exact (bound N).trans (sub_le_self _ (Real.exp_pos _).le)
  calc
    _ ≤ ∑ j ∈ Icc 1 N,3*Real.exp (-(j:ℝ)*t) := by
      apply sum_le_sum
      intro j _
      simpa only [t,div_eq_mul_inv,one_mul] using geometric_term pos j
    _ ≤ _ := by rw [← Finset.mul_sum];linarith only [cap]

lemma weighted_shift (p : ℂ[X]) (d K : ℕ) (s : ℝ) :
    (∑ i ∈ range K, ‖(p*X^d).coeff i‖*s^i) =
       s^d*(∑ i ∈ range (K-d), ‖p.coeff i‖*s^i) := by
  let f := fun i : ℕ => ‖(p*X^d).coeff i‖*s^i
  have shrink : ∑ i ∈ Ico d K,f i = ∑ i ∈ range K,f i := by
    apply sum_subset
    · exact fun i hi => mem_range.mpr (mem_Ico.mp hi).2
    · intro i hi out
      have e : i < d := by rw [mem_range] at hi;rw [mem_Ico] at out;omega
      unfold f
      rw [coeff_mul_X_pow',if_neg e.not_ge,norm_zero,zero_mul]
  change ∑ i ∈ range K,f i = _
  rw [← shrink,sum_Ico_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [coeff_mul_X_pow',if_pos (by omega),Nat.add_sub_cancel_left,pow_add]
  ring

set_option maxHeartbeats 1200000 in
lemma mass_bound {s : ℝ} (pos : 0 ≤ s) (N K : ℕ) :
    (∑ i ∈ range K, ‖(∏ j ∈ Icc 1 N, (1-(X:ℂ[X])^(j*(j+1)/2))).coeff i‖*s^i) ≤
      Real.exp (∑ j ∈ Icc 1 N,s^(j*(j+1)/2)) := by
  induction N generalizing K with
  | zero =>
    cases K with
    | zero => simp
    | succ K => simp [sum_range_succ',coeff_one]
  | succ j ih =>
    let p := ∏ i ∈ Icc 1 j, (1-(X:ℂ[X])^(i*(i+1)/2))
    let d := (j+1)*(j+1+1)/2
    let A := ∑ i ∈ Icc 1 j,s^(i*(i+1)/2)
    rw [prod_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),mul_sub,mul_one]
    change (∑ i ∈ range K,‖(p-p*X^d).coeff i‖*s^i) ≤ Real.exp (A+s^d)
    calc
      _ ≤ (∑ i ∈ range K,‖p.coeff i‖*s^i) + ∑ i ∈ range K,‖(p*X^d).coeff i‖*s^i := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro i _
        rw [coeff_sub,← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg pos _)
      _ ≤ Real.exp A + s^d*Real.exp A := by
        rw [weighted_shift]
        exact add_le_add (ih K) (mul_le_mul_of_nonneg_left (ih (K-d)) (pow_nonneg pos _))
      _ ≤ _ := by
        rw [Real.exp_add]
        have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s^d)) (Real.exp_pos A).le
        linarith only [e]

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

lemma expand_samples (f : ℂ[X]) (r z : ℂ) (M n : ℕ) :
    (∑ j ∈ range M,eval (r*z^j) f / (z^n)^j) =
    ∑ i ∈ range (f.natDegree+1), f.coeff i*r^i * (∑ j ∈ range M, (z^i/z^n)^j) := by
  have e (j : ℕ) :
      eval (r*z^j) f / (z^n)^j =
      ∑ i ∈ range (f.natDegree+1), f.coeff i*r^i*(z^i/z^n)^j := by
    rw [eval_eq_sum_range,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [mul_pow,div_pow,←pow_mul,mul_comm j i,pow_mul]
    ring
  simp_rw [e]
  rw [sum_comm]
  simp only [mul_sum]

lemma unit_sum (z : ℂ) (unit : ‖z‖=1) (n i M : ℕ) :
    ‖∑ j ∈ range M,(z^i/z^n)^j‖ ≤ M := by
  calc
    _ ≤ ∑ _j ∈ range M,(1:ℝ) := by
      apply norm_sum_le_of_le
      intro j _
      simp [norm_pow,unit]
    _ = _ := by simp

set_option maxHeartbeats 1400000 in
lemma alias_bound (s : ℝ) (pos : 0 ≤ s) (hi : s ≤ 1) (f : ℂ[X]) {M n : ℕ}
    (hn : n < M) (z : ℂ) (hz : IsPrimitiveRoot z M) (unit : ‖z‖=1)
    (zero : f.coeff n=0) :
    ‖∑ j ∈ range M,eval ((s:ℂ)^2*z^j) f / (z^n)^j‖ ≤
      (M:ℝ)*s^M*(∑ i ∈ range (f.natDegree+1),‖f.coeff i‖*s^i) := by
  rw [expand_samples,mul_sum]
  apply norm_sum_le_of_le
  intro i _
  rcases lt_or_ge i M with small|large
  · rw [ortho hz _ _ hn small]
    by_cases same : i=n
    · subst i;rw [zero,zero_mul,zero_mul,norm_zero];positivity
    · rw [if_neg same,mul_zero,norm_zero];positivity
  · rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg pos,
        sq,mul_pow]
    have upp := pow_le_pow_of_le_one pos hi large
    calc
      _ ≤ ‖f.coeff i‖*(s^M*s^i)*(M:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right upp (by positivity)) (norm_nonneg _))
          (unit_sum z unit n i M) (by positivity) (by positivity)
      _ = _ := by ring

lemma radius_bound (R : ℝ) (pos : 0 < R) {n : ℕ} (cube : R^3=(n:ℝ)) :
    Real.exp (-(1:ℝ)/(8*R^2))^(64*n) = Real.exp (-8*R) := by
  rw [← Real.exp_nat_mul,Nat.cast_mul,← cube]
  congr 1
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1800000 in
lemma cutoff_leak (R : ℝ) (pos : 0 < R) (n J : ℕ) (cube : R^3=(n:ℝ))
    (hn : 0 < n) (z : ℂ) (hz : IsPrimitiveRoot z (64*n)) (unit : ‖z‖=1)
    (zero : (∏ j ∈ Icc 1 J, (1-(X:ℂ[X])^(j*(j+1)/2))).coeff n=0) :
    let s := Real.exp (-(1:ℝ)/(8*R^2))
    ‖∑ j ∈ range (64*n),(∏ i ∈ Icc 1 J,
       (1-((s:ℂ)^2*z^j)^(i*(i+1)/2))) / (z^n)^j‖ ≤
      ((64*n:ℕ):ℝ)*Real.exp (-2*R) := by
  intro s
  let f := ∏ j ∈ Icc 1 J, (1-(X:ℂ[X])^(j*(j+1)/2))
  have sp : 0 ≤ s := (Real.exp_pos _).le
  have hi : s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity))
  have q : ∑ i ∈ range (f.natDegree+1),‖f.coeff i‖*s^i ≤ Real.exp (6*R) :=
    (mass_bound sp J (f.natDegree+1)).trans (Real.exp_le_exp.mpr (geometric_cost pos J))
  have cap := alias_bound s sp hi f (by omega : n < 64*n) z hz unit zero
  have final : ((64*n:ℕ):ℝ)*s^(64*n)*Real.exp (6*R) =
      ((64*n:ℕ):ℝ)*Real.exp (-2*R) := by
    rw [mul_assoc,show s^(64*n)=Real.exp (-8*R) from radius_bound R pos cube,
        ← Real.exp_add,show -8*R+6*R = -2*R by ring]
  have all := cap.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans_eq final)
  simpa only [f,eval_prod,eval_sub,eval_one,eval_pow,eval_X] using all

lemma truncated (u n : ℕ) (lo : n < (u+1)*(u+1+1)/2) :
    (∏ j ∈ Icc 1 u, (1-(X:ℤ[X])^(j*(j+1)/2))).coeff n = a n := by
  let f := fun j : ℕ => 1-(X:ℤ[X])^(j*(j+1)/2)
  have stable (L M : ℕ) (le : L ≤ M) (lt : n < (L+1)*(L+1+1)/2) :
      (∏ j ∈ Icc 1 M,f j).coeff n = (∏ j ∈ Icc 1 L,f j).coeff n := by
    induction M,le using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      have big : n < (k+1)*(k+1+1)/2 :=
        lt.trans_le (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))
      rw [prod_Icc_succ_top (by omega),show f (k+1)=
        1-(X:ℤ[X])^((k+1)*(k+1+1)/2) from rfl,mul_sub,mul_one,coeff_sub,
        coeff_mul_X_pow',if_neg big.not_ge,sub_zero,ih]
  have endAt : n < (n+1)*(n+1+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    nlinarith
  exact (stable u (u+n) (Nat.le_add_right _ _) lo).symm.trans
    (stable n (u+n) (Nat.le_add_left _ _) endAt)

lemma coefficient_lift (S : Type) [CommRing S] (u n : ℕ) (lo : n < (u+1)*(u+1+1)/2) :
    (∏ j ∈ Icc 1 u,(1-(X:S[X])^(j*(j+1)/2))).coeff n = (a n:S) := by
  have h := congrArg (Int.castRingHom S) (truncated u n lo)
  rw [← coeff_map,Polynomial.map_prod] at h
  simpa using h

lemma outer_cost (M : ℕ) (v : ℕ → ℂ) (arc : ℕ → Prop) [DecidablePred arc]
    (B : ℝ) (pos : 0 ≤ B) (cap : ∀ j : ℕ,j < M → ¬arc j → ‖v j‖ ≤ B) :
    ‖∑ j ∈ (range M).filter (fun j => ¬arc j),v j‖ ≤ (M:ℝ)*B := by
  let small := (range M).filter (fun j => ¬arc j)
  have num : small.card ≤ M := (card_filter_le _ _).trans_eq (card_range _)
  calc
    _ ≤ ∑ _ ∈ small,B := by
      refine norm_sum_le_of_le _ ?_
      intro j hj
      obtain ⟨mem,no⟩ := mem_filter.mp hj
      exact cap j (mem_range.mp mem) no
    _ = (small.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast num) pos

lemma separate (M : ℕ) (v : ℕ → ℂ) (arc : ℕ → Prop) [DecidablePred arc]
    (B E : ℝ) (pos : 0 ≤ B) (cap : ∀ j : ℕ,j < M → ¬arc j → ‖v j‖ ≤ B)
    (small : ‖∑ j ∈ range M,v j‖ ≤ (M:ℝ)*E) :
    ‖∑ j ∈ (range M).filter arc,v j‖ ≤ (M:ℝ)*(B+E) := by
  have h := outer_cost M v arc B pos cap
  have e := sum_filter_add_sum_filter_not (range M) arc v
  rw [eq_sub_of_add_eq e]
  exact (norm_sub_le _ _).trans ((add_le_add small h).trans_eq (by ring))

lemma root_unit (M : ℕ) :
    ‖Complex.exp (2*Real.pi*Complex.I / M)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re]

/-- The two moduli allow an extra zero residue in either pass. -/
def H1 : Prop :=
  ∀ n : ℕ, 3957 < n → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967296)[X])^(j*(j+1)/2))).coeff n ≠ 0 ∨
    (∏ j ∈ Icc 1 46340,(1-(X:(ZMod 4294967291)[X])^(j*(j+1)/2))).coeff n ≠ 0

/-- A pointwise estimate away from small-denominator arcs. -/
def H2 : Prop :=
  ∀ n : ℕ, 1073741824 < n →
    let R : ℝ := (n:ℝ)^(1/3:ℝ)
    let M : ℕ := 64*n
    let J := 2*(n.sqrt+1)
    let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
    let s := Real.exp (-(1:ℝ)/(8*R^2))
    let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
      |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
    let V := fun j : ℕ => ∏ i ∈ Icc 1 J,
      (1-((s:ℂ)^2*z^j)^(i*(i+1)/2))
    ∀ j : ℕ,j < M → ¬arc j → ‖V j‖ ≤ Real.exp (3*R/10)

/-- A lower bound for the oscillatory sum on those arcs. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 1073741824 < n →
    let R : ℝ := (n:ℝ)^(1/3:ℝ)
    let M : ℕ := 64*n
    let J := 2*(n.sqrt+1)
    let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
    let s := Real.exp (-(1:ℝ)/(8*R^2))
    let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
      |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
    let V := fun j : ℕ => ∏ i ∈ Icc 1 J,
      (1-((s:ℂ)^2*z^j)^(i*(i+1)/2))
    (M:ℝ)*(Real.exp (3*R/10)+Real.exp (-2*R)) <
      ‖∑ j ∈ (range M).filter arc, V j / (z^n)^j‖

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a305440.main := by
  classical
  intro finite minor major n lo zero
  by_cases small : n ≤ 1073741824
  · rcases finite n lo small with h|h
    · exact h (by rw [coefficient_lift _ _ _ (by omega),zero,Int.cast_zero])
    · exact h (by rw [coefficient_lift _ _ _ (by omega),zero,Int.cast_zero])
  have high : 1073741824 < n := by omega
  let R : ℝ := (n:ℝ)^(1/3:ℝ)
  let M : ℕ := 64*n
  let J := 2*(n.sqrt+1)
  let z : ℂ := Complex.exp (2*Real.pi*Complex.I / M)
  let s := Real.exp (-(1:ℝ)/(8*R^2))
  let arc := fun j : ℕ => ∃ d ∈ Icc (1:ℕ) 256, ∃ h ∈ Icc 0 d,
    |(j:ℝ)/M - (h:ℝ)/d| * R^2 ≤ 8
  let V := fun j : ℕ => ∏ i ∈ Icc 1 J,
    (1-((s:ℂ)^2*z^j)^(i*(i+1)/2))
  have pos : 0 < R := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<n)) _
  have cube : R^3=(n:ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have p : 0 < M := by unfold M;omega
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M p.ne'
  have unit : ‖z‖=1 := root_unit M
  have beyond : n < (J+1)*(J+1+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    unfold J
    nlinarith [Nat.lt_succ_sqrt n]
  have vanish := (coefficient_lift ℂ J n beyond).trans (show (a n:ℂ)=0 by rw [zero,Int.cast_zero])
  have total := cutoff_leak R pos n J cube (by omega) z hz unit vanish
  have cap : ∀ j : ℕ,j < M → ¬arc j → ‖V j‖ ≤ Real.exp (3*R/10) := minor n high
  have le := separate M (fun j => V j/(z^n)^j) arc (Real.exp (3*R/10)) (Real.exp (-2*R))
    (Real.exp_pos _).le (by
      intro j hj no
      rw [norm_div,norm_pow,norm_pow,unit,one_pow,one_pow,div_one]
      exact cap j hj no) total
  exact (major n high).not_ge le

end OMA.R_oeis_a305440_R1
