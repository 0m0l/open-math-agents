import OMAReductions.R_oeis_a335319_R1
import Mathlib

open scoped BigOperators Polynomial
open Polynomial

namespace A335319

def CoeffBound (p q : ℝ[X]) : Prop :=
  ∀ n : ℕ, |p.coeff n| ≤ q.coeff n

theorem CoeffBound.nonneg {p q : ℝ[X]} (h : CoeffBound p q) (n : ℕ) :
    0 ≤ q.coeff n := (abs_nonneg _).trans (h n)

theorem CoeffBound.support_subset {p q : ℝ[X]} (h : CoeffBound p q) :
    p.support ⊆ q.support := by
  intro n hn
  exact mem_support_iff.mpr ((abs_pos.mpr (mem_support_iff.mp hn)).trans_le (h n)).ne'

theorem CoeffBound.sub {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ - p₂) (q₁ + q₂) := by
  intro n
  rw [coeff_sub, coeff_add]
  exact (abs_sub _ _).trans (add_le_add (h₁ n) (h₂ n))

theorem CoeffBound.mul {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ * p₂) (q₁ * q₂) := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ ij.1) (h₂ ij.2) (abs_nonneg _) (h₁.nonneg _)

theorem CoeffBound.one : CoeffBound (1 : ℝ[X]) 1 := by
  intro n
  by_cases hn : n = 0 <;> simp [coeff_one, hn]

theorem CoeffBound.pow {p q : ℝ[X]} (h : CoeffBound p q) (n : ℕ) :
    CoeffBound (p^n) (q^n) := by
  induction n with
  | zero => simpa using CoeffBound.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem CoeffBound.eval_tail {p q : ℝ[X]} (h : CoeffBound p q)
    {N : ℕ} (hvanish : ∀ i < N, p.coeff i = 0) {r x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) (hxr : x ≤ r) :
    |p.eval x| ≤ (x / r)^N * q.eval r := by
  simp only [eval_eq_sum, sum_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h.support_subset ?_)
  · intro i hi
    have hNi : N ≤ i := by
      by_contra! hlt
      exact mem_support_iff.mp hi (hvanish i hlt)
    have hdiv : 0 ≤ x / r := div_nonneg hx hr.le
    have hpow : (x / r)^i ≤ (x / r)^N :=
      pow_le_pow_of_le_one hdiv ((div_le_one hr).mpr hxr) hNi
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx _),
      show x^i = (x/r)^i * r^i by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']]
    calc
      _ = (x/r)^i * (|p.coeff i| * r^i) := by ring
      _ ≤ (x/r)^N * (q.coeff i * r^i) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr.le _))
          (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)) (pow_nonneg hdiv _)
      _ = _ := by ring
  · intro i _ _
    exact mul_nonneg (pow_nonneg (div_nonneg hx hr.le) _) (mul_nonneg (h.nonneg i) (pow_nonneg hr.le _))

theorem CoeffBound.prod {ι : Type*} (S : Finset ι) (p q : ι → ℝ[X])
    (h : ∀ i ∈ S, CoeffBound (p i) (q i)) :
    CoeffBound (∏ i ∈ S, p i) (∏ i ∈ S, q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CoeffBound.one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem CoeffBound.one_sub_X_pow (n : ℕ) :
    CoeffBound (1 - X^n : ℝ[X]) (1 + X^n) := by
  refine CoeffBound.one.sub ?_
  intro i
  by_cases hi : i = n <;> simp [coeff_X_pow, hi]

theorem prod_one_sub_lower {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1) :
    1 - (∑ i ∈ S, d i) ≤ ∏ i ∈ S, (1 - d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hdi := hd i (Finset.mem_insert_self _ _)
    have hrest j hj := hd j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ S, d j := Finset.sum_nonneg fun j hj => (hrest j hj).1
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 - d i) * (1 - ∑ j ∈ S, d j) := by
        nlinarith only [mul_nonneg hdi.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hdi.2)

theorem prod_one_sub_pow_lower {ι : Type*} (S : Finset ι) (x : ι → ℝ) (w : ι → ℕ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - (∑ i ∈ S, (w i : ℝ) * x i) ≤ ∏ i ∈ S, (1 - x i)^w i := by
  let d (i : ι) : ℝ := 1 - (1 - x i)^w i
  have hd (i : ι) (hi : i ∈ S) : 0 ≤ d i ∧ d i ≤ 1 := by
    have h := hx i hi
    have hpow : (1 - x i)^w i ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h.2) (by linarith [h.1])
    exact ⟨sub_nonneg.mpr hpow, by dsimp [d]; linarith [pow_nonneg (sub_nonneg.mpr h.2) (w i)]⟩
  have hsum : (∑ i ∈ S, d i) ≤ ∑ i ∈ S, (w i : ℝ) * x i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x i by linarith [(hx i hi).2]) (w i)
    dsimp [d]
    rw [← sub_eq_add_neg] at h
    linarith
  exact (sub_le_sub_left hsum 1).trans (by simpa only [d, sub_sub_cancel] using (prod_one_sub_lower S d hd))

theorem prod_one_add_pow_upper {ι : Type*} (S : Finset ι) (x : ι → ℝ) (w : ι → ℕ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∏ i ∈ S, (1 + x i)^w i) ≤ Real.exp (∑ i ∈ S, (w i : ℝ) * x i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    positivity [hx i hi]
  · intro i hi
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity [hx i hi]) (by simpa [add_comm] using Real.add_one_le_exp (x i)) _

theorem CoeffBound.add {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ + p₂) (q₁ + q₂) := by
  intro n
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))

theorem CoeffBound.X_pow (n : ℕ) : CoeffBound (X^n : ℝ[X]) (X^n) := by
  intro i
  by_cases hi : i = n <;> simp [coeff_X_pow, hi]

noncomputable def localPolyDen : ℝ[X] := (1-X)^2 * (1+X)

noncomputable def localPolyProd (S : Finset ℕ) (w : ℕ → ℕ) : ℝ[X] :=
  ∏ i ∈ S, (1-X^i)^w i

noncomputable def localPolyMajorant (S : Finset ℕ) (w : ℕ → ℕ) : ℝ[X] :=
  ∏ i ∈ S, (1+X^i)^w i

theorem localPolyProd_coeffBound (S : Finset ℕ) (w : ℕ → ℕ) :
    CoeffBound (localPolyProd S w) (localPolyMajorant S w) :=
  CoeffBound.prod S _ _ fun i _ => (CoeffBound.one_sub_X_pow i).pow (w i)

theorem localPolyMajorant_at_quarter {S : Finset ℕ} {w : ℕ → ℕ}
    (h : (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10) :
    (localPolyMajorant S w).eval (1/4) ≤ 2 := by
  simp only [localPolyMajorant, eval_prod, eval_pow, eval_add, eval_one, eval_X]
  calc
    _ ≤ Real.exp (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) :=
      prod_one_add_pow_upper S _ w (fun _ _ => by positivity)
    _ ≤ Real.exp (1/10) := Real.exp_le_exp.mpr h
    _ ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans (by norm_num)

theorem localPolyProd_lower {S : Finset ℕ} {w : ℕ → ℕ}
    (h : (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10) {x : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ 1/4) :
    9/10 ≤ (localPolyProd S w).eval x := by
  simp only [localPolyProd, eval_prod, eval_pow, eval_sub, eval_one, eval_X]
  have hsum : (∑ i ∈ S, (w i : ℝ) * x^i) ≤ 1/10 :=
    (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr i) (Nat.cast_nonneg _)).trans h
  have hb := prod_one_sub_pow_lower S (fun i => x^i) w
    (fun i _ => ⟨pow_nonneg hx _, pow_le_one₀ hx (by linarith)⟩)
  linarith

set_option maxRecDepth 1024 in
theorem local_tail_error (S : Finset ℕ) (positive negative : ℕ → ℕ)
    (hp : (∑ i ∈ S, (positive i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10)
    (hn : (∑ i ∈ S, (negative i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10)
    (hvanish : ∀ i < 81,
      (((localPolyDen + X^2) * localPolyProd S positive) -
        localPolyDen * localPolyProd S negative).coeff i = 0)
    {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ 1/4) :
    let A := (localPolyDen + X^2) * localPolyProd S positive
    let B := localPolyDen * localPolyProd S negative
    0 < B.eval x ∧ |A.eval x / B.eval x - 1| ≤ 24 * (4*x)^81 := by
  let A := (localPolyDen + X^2) * localPolyProd S positive
  let B := localPolyDen * localPolyProd S negative
  let M := (1+X : ℝ[X])^2 * (1+X)
  have hden : CoeffBound localPolyDen M := by
    simpa only [localPolyDen, M, pow_one] using
      ((CoeffBound.one_sub_X_pow 1).pow 2).mul (CoeffBound.one.add (CoeffBound.X_pow 1))
  let Q := (M+X^2) * localPolyMajorant S positive + M * localPolyMajorant S negative
  have hbound : CoeffBound (A-B) Q :=
    ((hden.add (CoeffBound.X_pow 2)).mul (localPolyProd_coeffBound S positive)).sub
      (hden.mul (localPolyProd_coeffBound S negative))
  have hQ : Q.eval (1/4) ≤ 12 := by
    have hpos := localPolyMajorant_at_quarter hp
    have hneg := localPolyMajorant_at_quarter hn
    simp only [Q, M, eval_add, eval_mul, eval_pow, eval_one, eval_X]
    norm_num
    linarith
  have hD : 9/16 ≤ localPolyDen.eval x := by
    simp only [localPolyDen, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
    have hleft : (3/4 : ℝ)^2 ≤ (1-x)^2 := by gcongr; linarith
    have hright : 1 ≤ 1 + x := by linarith
    have := mul_le_mul hleft hright (by norm_num : (0 : ℝ) ≤ 1)
      (sq_nonneg (1-x))
    norm_num at this
    exact this
  have hB : 1/2 < B.eval x := by
    have hprod := localPolyProd_lower hn hx hxr
    simp only [B, eval_mul]
    have := mul_le_mul hD hprod (by norm_num : (0 : ℝ) ≤ 9/10) (by linarith)
    linarith
  have ht := hbound.eval_tail hvanish (by norm_num : (0 : ℝ) < 1/4) hx hxr
  have hs : (x / (1/4 : ℝ))^81 = (4*x)^81 := by congr 1; ring
  rw [hs, eval_sub] at ht
  change 0 < B.eval x ∧ _
  refine ⟨by linarith, ?_⟩
  have hbpos : 0 < B.eval x := by linarith
  rw [div_sub_one hbpos.ne', abs_div, abs_of_pos hbpos]
  apply (div_le_iff₀ hbpos).mpr
  have hpow : 0 ≤ (4*x)^81 := pow_nonneg (mul_nonneg (by norm_num) hx) _
  calc
    _ ≤ (4*x)^81 * Q.eval (1/4) := ht
    _ ≤ (4*x)^81 * 12 := mul_le_mul_of_nonneg_left hQ hpow
    _ = (24 * (4*x)^81) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB.le (mul_nonneg (by norm_num) hpow)

end A335319

namespace A335319

theorem prod_relative_error {ι : Type*} (S : Finset ι) (r d : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1/2)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hr : ∀ i ∈ S, |r i - 1| ≤ d i)
    (hs : (∑ i ∈ S, d i) ≤ ε) :
    |(∏ i ∈ S, r i) - 1| ≤ 2*ε := by
  classical
  have hdle (i : ι) (hi : i ∈ S) : d i ≤ ε :=
    (Finset.single_le_sum (fun j hj => hd j hj) hi).trans hs
  have hd' i hi : 0 ≤ d i ∧ d i ≤ 1 := ⟨hd i hi, by linarith [hdle i hi]⟩
  have hsub i hi : 0 ≤ 1-d i := sub_nonneg.mpr (hd' i hi).2
  have hr' (i : ι) (hi : i ∈ S) : 1-d i ≤ r i ∧ r i ≤ 1+d i := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hr i hi)
    constructor <;> linarith
  have hr0 i hi : 0 ≤ r i := (hsub i hi).trans (hr' i hi).1
  have hprod0 : 0 ≤ ∏ i ∈ S, r i := Finset.prod_nonneg hr0
  have hlow : 1-ε ≤ ∏ i ∈ S, (1-d i) :=
    (by linarith : 1-ε ≤ 1-∑ i ∈ S, d i).trans (prod_one_sub_lower S d hd')
  have hlo : 1-ε ≤ ∏ i ∈ S, r i :=
    hlow.trans (Finset.prod_le_prod hsub fun i hi => (hr' i hi).1)
  have hmul : (∏ i ∈ S, r i) * (∏ i ∈ S, (1-d i)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · exact fun i hi => mul_nonneg (hr0 i hi) (hsub i hi)
    · intro i hi
      calc
        r i * (1-d i) ≤ (1+d i)*(1-d i) :=
          mul_le_mul_of_nonneg_right (hr' i hi).2 (hsub i hi)
        _ ≤ 1 := by nlinarith only [sq_nonneg (d i)]
  have hu : (∏ i ∈ S, r i) * (1-ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlow hprod0).trans hmul
  have hbig : (∏ i ∈ S, r i) ≤ 1+2*ε := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-ε by linarith)
    refine hu.trans ?_
    have h := mul_nonneg hε (show 0 ≤ 1-2*ε by linarith)
    nlinarith only [h]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem hasProd_relative_error {ι : Type*} (f g d : ι → ℝ) {a b ε : ℝ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : 0 < b)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1/2)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, |f i / g i - 1| ≤ d i)
    (hs : ∀ s : Finset ι, (∑ i ∈ s, d i) ≤ ε) :
    |a-b| ≤ (2*ε)*b := by
  have h := hf.div₀ hg hb.ne'
  have hc : IsClosed {x : ℝ | |x-1| ≤ 2*ε} :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hlim : |a/b-1| ≤ 2*ε :=
    hc.mem_of_tendsto h (Filter.Eventually.of_forall fun s =>
      prod_relative_error s (fun i => f i / g i) d hε hhalf
        (fun i _ => hd i) (fun i _ => hr i) (hs s))
  calc
    |a-b| = |a/b-1| * b := by
      rw [show |a/b-1| * b = |(a/b-1)*b| by rw [abs_mul, abs_of_pos hb],
        sub_mul, div_mul_cancel₀ _ hb.ne']
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlim hb.le

end A335319

open scoped BigOperators Polynomial
open Polynomial

namespace A335319

def TruncRep (a : List ℤ) (p : ℤ[X]) : Prop :=
  ∀ n < 81, a[n]?.getD 0 = p.coeff n

def truncMonomial (k : ℕ) : List ℤ :=
  List.ofFn fun i : Fin 81 => if i.val = k then 1 else 0

def truncAdd (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => a[i.val]?.getD 0 + b[i.val]?.getD 0

def truncSub (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => a[i.val]?.getD 0 - b[i.val]?.getD 0

def truncMul (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i.val,
    let c := b[j.2]?.getD 0
    if c = 0 then 0 else a[j.1]?.getD 0 * c

theorem truncMonomial_rep (k : ℕ) : TruncRep (truncMonomial k) (X^k) := by
  intro n hn
  simp only [truncMonomial, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_X_pow]

theorem truncAdd_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncAdd a b) (p+q) := by
  intro n hn
  simp only [truncAdd, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_add, ha n hn, hb n hn]

theorem truncSub_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncSub a b) (p-q) := by
  intro n hn
  simp only [truncSub, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_sub, ha n hn, hb n hn]

theorem truncMul_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncMul a b) (p*q) := by
  intro n hn
  simp only [truncMul, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [hb _ (by omega)]
  split_ifs with h
  · simp [h]
  · rw [ha _ (by omega)]

def truncPow (a : List ℤ) (k : ℕ) : List ℤ :=
  if h : k = 0 then truncMonomial 0 else
    let half := truncPow a (k / 2)
    let square := truncMul half half
    if k % 2 = 0 then square else truncMul square a
termination_by k
decreasing_by omega

theorem truncPow_rep {a : List ℤ} {p : ℤ[X]} (ha : TruncRep a p) (k : ℕ) :
    TruncRep (truncPow a k) (p^k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [truncPow]
    split_ifs with hk hm
    · simpa [hk] using truncMonomial_rep 0
    · have h := ih (k/2) (by omega)
      have hs : k/2 + k/2 = k := by omega
      simpa only [← pow_add, hs] using truncMul_rep h h
    · have h := ih (k/2) (by omega)
      have hs : k/2 + k/2 + 1 = k := by omega
      simpa only [← pow_add, ← pow_succ, hs] using truncMul_rep (truncMul_rep h h) ha

def truncFactor (i : ℕ) : List ℤ :=
  truncSub (truncMonomial 0) (truncMonomial i)

theorem truncFactor_rep (i : ℕ) : TruncRep (truncFactor i) (1-X^i) := by
  exact truncSub_rep (by simpa using truncMonomial_rep 0) (truncMonomial_rep i)

def truncFactorPow (i k : ℕ) : List ℤ :=
  if i = 0 then
    if k = 0 then truncMonomial 0 else List.ofFn fun _ : Fin 81 => 0
  else
    List.ofFn fun n : Fin 81 =>
      if i ∣ n.val then (-1 : ℤ)^k * (-1 : ℤ)^(k - n.val/i) * (k.choose (n.val/i) : ℤ)
      else 0

theorem truncFactorPow_rep (i k : ℕ) :
    TruncRep (truncFactorPow i k) ((1-X^i : ℤ[X])^k) := by
  intro n hn
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = 0
    · simpa [truncFactorPow, hk] using truncMonomial_rep 0 n hn
    · simp only [truncFactorPow, if_true, if_neg hk, List.getElem?_ofFn, dif_pos hn,
        Option.getD_some, pow_zero, sub_self, zero_pow hk, coeff_zero]
  · have he : (1-X^i : ℤ[X])^k = expand ℤ i ((1-X : ℤ[X])^k) := by
      simp only [map_pow, map_sub, map_one, expand_X]
    rw [he, coeff_expand (Nat.pos_of_ne_zero hi)]
    simp only [truncFactorPow, if_neg hi, List.getElem?_ofFn, dif_pos hn, Option.getD_some]
    split_ifs
    · have h : (1-X : ℤ[X]) = -(X + C (-1)) := by simp; ring
      have hc : (-1 : ℤ[X]) = C (-1) := by simp
      conv_rhs => rw [h, neg_pow, hc, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
      ring
    · rfl

def truncProd (w : ℕ → ℕ) : ℕ → List ℤ
  | 0 => truncMonomial 0
  | k+1 => truncMul (truncProd w k) (truncFactorPow k (w k))

theorem truncProd_rep (w : ℕ → ℕ) (k : ℕ) :
    TruncRep (truncProd w k) (∏ i ∈ Finset.range k, (1-X^i : ℤ[X])^w i) := by
  induction k with
  | zero => simpa [truncProd] using truncMonomial_rep 0
  | succ k ih =>
    rw [truncProd, Finset.prod_range_succ]
    exact truncMul_rep ih (truncFactorPow_rep k (w k))

def h1Exponents : List ℤ :=
  [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,
    3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,
    -44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,
    -345,223,826,1146,920,111,-990,-1870]

def h1Exponent (i : ℕ) : ℤ := h1Exponents[i]?.getD 0

def h1Positive (i : ℕ) : ℕ := (h1Exponent i).toNat

def h1Negative (i : ℕ) : ℕ := (-h1Exponent i).toNat

noncomputable def localIntDen : ℤ[X] := (1-X)^2 * (1+X)

def truncDen : List ℤ :=
  truncMul (truncPow (truncFactor 1) 2) (truncAdd (truncMonomial 0) (truncMonomial 1))

theorem truncDen_rep : TruncRep truncDen localIntDen := by
  apply truncMul_rep (truncPow_rep (by simpa using truncFactor_rep 1) 2)
  simpa using truncAdd_rep (truncMonomial_rep 0) (truncMonomial_rep 1)


-- Evaluate short blocks against literal coefficients to bound kernel memory.

def truncAdvance (w : ℕ → ℕ) (i : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => a
  | k+1 => truncMul (truncAdvance w i a k) (truncFactorPow (i+k) (w (i+k)))

theorem truncAdvance_eq (w : ℕ → ℕ) (i k : ℕ) :
    truncAdvance w i (truncProd w i) k = truncProd w (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncAdvance, ih, Nat.add_succ, truncProd]

private def coeffPositive3 : List ℤ := [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive3_eq : truncProd h1Positive 3 = coeffPositive3 := by
  change truncProd h1Positive (0+3) = coeffPositive3
  rw [← truncAdvance_eq]
  decide +kernel

private def coeffPositive6 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive6_eq : truncProd h1Positive 6 = coeffPositive6 := by
  change truncProd h1Positive (3+3) = coeffPositive6
  rw [← truncAdvance_eq]
  rw [coeffPositive3_eq]
  decide +kernel

private def coeffPositive9 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive9_eq : truncProd h1Positive 9 = coeffPositive9 := by
  change truncProd h1Positive (6+3) = coeffPositive9
  rw [← truncAdvance_eq]
  rw [coeffPositive6_eq]
  decide +kernel

private def coeffPositive12 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive12_eq : truncProd h1Positive 12 = coeffPositive12 := by
  change truncProd h1Positive (9+3) = coeffPositive12
  rw [← truncAdvance_eq]
  rw [coeffPositive9_eq]
  decide +kernel

private def coeffPositive15 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive15_eq : truncProd h1Positive 15 = coeffPositive15 := by
  change truncProd h1Positive (12+3) = coeffPositive15
  rw [← truncAdvance_eq]
  rw [coeffPositive12_eq]
  decide +kernel

private def coeffPositive18 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive18_eq : truncProd h1Positive 18 = coeffPositive18 := by
  change truncProd h1Positive (15+3) = coeffPositive18
  rw [← truncAdvance_eq]
  rw [coeffPositive15_eq]
  decide +kernel

private def coeffPositive21 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive21_eq : truncProd h1Positive 21 = coeffPositive21 := by
  change truncProd h1Positive (18+3) = coeffPositive21
  rw [← truncAdvance_eq]
  rw [coeffPositive18_eq]
  decide +kernel

private def coeffPositive24 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 5, 7, 5, 1, -5, -8, -7, -2, 3, 6, 7, 5, 1, -5, -9, -10, -5, 4, 11, 15, 10, 0, -12, -18, -14, -4, 9, 17, 17, 8, -3, -13, -17, -14, -4, 9, 19, 21, 12, -5, -20, -25, -20, -2, 16, 25, 22, 8, -8, -21, -22, -14, 0, 14, 22, 21, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive24_eq : truncProd h1Positive 24 = coeffPositive24 := by
  change truncProd h1Positive (21+3) = coeffPositive24
  rw [← truncAdvance_eq]
  rw [coeffPositive21_eq]
  decide +kernel

private def coeffPositive27 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -8, -4, 2, 6, 8, 6, 2, -4, -9, -11, -7, 2, 10, 16, 13, 4, -9, -18, -19, -11, 4, 16, 22, 16, 4, -11, -20, -20, -11, 4, 18, 26, 21, 5, -15, -29, -31, -17, 6, 25, 34, 26, 6, -17, -31, -31, -17, 6, 25, 34, 25]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive27_eq : truncProd h1Positive 27 = coeffPositive27 := by
  change truncProd h1Positive (24+3) = coeffPositive27
  rw [← truncAdvance_eq]
  rw [coeffPositive24_eq]
  decide +kernel

private def coeffPositive30 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -8, -4, 2, 6, 8, 6, 2, -4, -9, -11, -7, 2, 10, 16, 13, 4, -9, -18, -19, -11, 4, 16, 22, 16, 4, -11, -20, -20, -11, 4, 18, 26, 21, 5, -15, -29, -31, -17, 6, 25, 34, 26, 6, -17, -31, -31, -17, 6, 25, 34, 25]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive30_eq : truncProd h1Positive 30 = coeffPositive30 := by
  change truncProd h1Positive (27+3) = coeffPositive30
  rw [← truncAdvance_eq]
  rw [coeffPositive27_eq]
  decide +kernel

private def coeffPositive33 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 14, 21, 16, 4, -15, -27, -26, -9, 10, 23, 29, 23, 6, -20, -39, -42, -23, 13, 48, 66, 51, 7, -52, -93, -91, -39, 38, 105, 133, 97, 4, -112, -182, -164, -59, 91, 213, 237, 137, -32, -193, -275, -245, -89, 136, 325, 374, 234]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive33_eq : truncProd h1Positive 33 = coeffPositive33 := by
  change truncProd h1Positive (30+3) = coeffPositive33
  rw [← truncAdvance_eq]
  rw [coeffPositive30_eq]
  decide +kernel

private def coeffPositive36 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -27, -28, -13, 8, 23, 31, 25, 8, -18, -39, -44, -27, 9, 46, 68, 57, 15, -46, -93, -99, -53, 26, 101, 141, 113, 26, -94, -182, -191, -101, 58, 204, 266, 191, 21, -173, -294, -291, -148, 89, 312, 413, 312]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive36_eq : truncProd h1Positive 36 = coeffPositive36 := by
  change truncProd h1Positive (33+3) = coeffPositive36
  rw [← truncAdvance_eq]
  rw [coeffPositive33_eq]
  decide +kernel

private def coeffPositive39 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -28, -12, 9, 24, 31, 24, 6, -19, -39, -43, -26, 10, 47, 68, 56, 13, -48, -94, -98, -50, 30, 104, 141, 109, 19, -100, -184, -187, -93, 69, 213, 266, 179, 0, -191, -300, -278, -121, 117, 325, 405, 289]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive39_eq : truncProd h1Positive 39 = coeffPositive39 := by
  change truncProd h1Positive (36+3) = coeffPositive39
  rw [← truncAdvance_eq]
  rw [coeffPositive36_eq]
  decide +kernel

private def coeffPositive42 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 46, 66, 51, 11, -49, -88, -83, -31, 32, 82, 103, 83, 18, -78, -151, -160, -82, 55, 191, 260, 203, 26, -212, -382, -378, -167, 163, 465, 596, 448, 21, -527, -894, -851, -335, 445, 1138, 1369, 916]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive42_eq : truncProd h1Positive 42 = coeffPositive42 := by
  change truncProd h1Positive (39+3) = coeffPositive42
  rw [← truncAdvance_eq]
  rw [coeffPositive39_eq]
  decide +kernel

private def coeffPositive45 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -88, -87, -39, 28, 82, 107, 87, 22, -74, -151, -164, -90, 47, 187, 264, 215, 42, -200, -382, -394, -195, 139, 457, 612, 480, 65, -491, -894, -899, -419, 373, 1114, 1421, 1028]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive45_eq : truncProd h1Positive 45 = coeffPositive45 := by
  change truncProd h1Positive (42+3) = coeffPositive45
  rw [← truncAdvance_eq]
  rw [coeffPositive42_eq]
  decide +kernel

private def coeffPositive48 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -87, -36, 31, 85, 107, 84, 16, -77, -151, -161, -87, 50, 190, 264, 212, 36, -206, -385, -391, -186, 151, 466, 612, 468, 44, -509, -900, -887, -395, 406, 1141, 1421, 992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive48_eq : truncProd h1Positive 48 = coeffPositive48 := by
  change truncProd h1Positive (45+3) = coeffPositive48
  rw [← truncAdvance_eq]
  rw [coeffPositive45_eq]
  decide +kernel

private def coeffPositive51 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 150, 209, 161, 28, -167, -293, -275, -99, 115, 292, 366, 289, 48, -296, -552, -570, -275, 229, 723, 958, 736, 55, -844, -1478, -1436, -597, 692, 1884, 2382, 1759]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive51_eq : truncProd h1Positive 51 = coeffPositive51 := by
  change truncProd h1Positive (48+3) = coeffPositive51
  rw [← truncAdvance_eq]
  rw [coeffPositive48_eq]
  decide +kernel

private def coeffPositive54 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -293, -287, -123, 103, 292, 378, 301, 60, -284, -552, -582, -299, 205, 711, 970, 772, 103, -808, -1478, -1484, -681, 620, 1860, 2430, 1855]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive54_eq : truncProd h1Positive 54 = coeffPositive54 := by
  change truncProd h1Positive (51+3) = coeffPositive54
  rw [← truncAdvance_eq]
  rw [coeffPositive51_eq]
  decide +kernel

private def coeffPositive57 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -287, -108, 118, 307, 378, 286, 30, -299, -552, -567, -284, 220, 726, 970, 757, 73, -838, -1493, -1469, -636, 680, 1905, 2430, 1795]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive57_eq : truncProd h1Positive 57 = coeffPositive57 := by
  change truncProd h1Positive (54+3) = coeffPositive57
  rw [← truncAdvance_eq]
  rw [coeffPositive54_eq]
  decide +kernel

private def coeffPositive60 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 507, 683, 511, 55, -579, -977, -897, -309, 420, 1031, 1275, 982, 98, -1118, -1998, -1999, -886, 935, 2690, 3465, 2575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive60_eq : truncProd h1Positive 60 = coeffPositive60 := by
  change truncProd h1Positive (57+3) = coeffPositive60
  rw [← truncAdvance_eq]
  rw [coeffPositive57_eq]
  decide +kernel

private def coeffPositive63 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -977, -923, -361, 394, 1031, 1301, 1008, 124, -1092, -1998, -2025, -938, 883, 2664, 3491, 2653]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive63_eq : truncProd h1Positive 63 = coeffPositive63 := by
  change truncProd h1Positive (60+3) = coeffPositive63
  rw [← truncAdvance_eq]
  rw [coeffPositive60_eq]
  decide +kernel

private def coeffPositive66 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -923, -305, 450, 1087, 1301, 952, 12, -1148, -1998, -1969, -882, 939, 2720, 3491, 2597]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive66_eq : truncProd h1Positive 66 = coeffPositive66 := by
  change truncProd h1Positive (63+3) = coeffPositive66
  rw [← truncAdvance_eq]
  rw [coeffPositive63_eq]
  decide +kernel

private def coeffPositive69 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1708, 2232, 1630, 69, -2022, -3297, -2957, -939, 1560, 3651, 4422, 3275]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive69_eq : truncProd h1Positive 69 = coeffPositive69 := by
  change truncProd h1Positive (66+3) = coeffPositive69
  rw [← truncAdvance_eq]
  rw [coeffPositive66_eq]
  decide +kernel

private def coeffPositive72 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3297, -3017, -1059, 1500, 3651, 4482, 3335]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive72_eq : truncProd h1Positive 72 = coeffPositive72 := by
  change truncProd h1Positive (69+3) = coeffPositive72
  rw [← truncAdvance_eq]
  rw [coeffPositive69_eq]
  decide +kernel

private def coeffPositive75 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3017, -836, 1723, 3874, 4482, 3112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive75_eq : truncProd h1Positive 75 = coeffPositive75 := by
  change truncProd h1Positive (72+3) = coeffPositive75
  rw [← truncAdvance_eq]
  rw [coeffPositive72_eq]
  decide +kernel

private def coeffPositive78 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3843, -1982, 1629, 5846, 7374, 5178]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive78_eq : truncProd h1Positive 78 = coeffPositive78 := by
  change truncProd h1Positive (75+3) = coeffPositive78
  rw [← truncAdvance_eq]
  rw [coeffPositive75_eq]
  decide +kernel

private def coeffPositive81 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3843, -1982, 1629, 5735, 7374, 5289]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive81_eq : truncProd h1Positive 81 = coeffPositive81 := by
  change truncProd h1Positive (78+3) = coeffPositive81
  rw [← truncAdvance_eq]
  rw [coeffPositive78_eq]
  decide +kernel

private def coeffNegative3 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative3_eq : truncProd h1Negative 3 = coeffNegative3 := by
  change truncProd h1Negative (0+3) = coeffNegative3
  rw [← truncAdvance_eq]
  decide +kernel

private def coeffNegative6 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative6_eq : truncProd h1Negative 6 = coeffNegative6 := by
  change truncProd h1Negative (3+3) = coeffNegative6
  rw [← truncAdvance_eq]
  rw [coeffNegative3_eq]
  decide +kernel

private def coeffNegative9 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative9_eq : truncProd h1Negative 9 = coeffNegative9 := by
  change truncProd h1Negative (6+3) = coeffNegative9
  rw [← truncAdvance_eq]
  rw [coeffNegative6_eq]
  decide +kernel

private def coeffNegative12 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative12_eq : truncProd h1Negative 12 = coeffNegative12 := by
  change truncProd h1Negative (9+3) = coeffNegative12
  rw [← truncAdvance_eq]
  rw [coeffNegative9_eq]
  decide +kernel

private def coeffNegative15 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative15_eq : truncProd h1Negative 15 = coeffNegative15 := by
  change truncProd h1Negative (12+3) = coeffNegative15
  rw [← truncAdvance_eq]
  rw [coeffNegative12_eq]
  decide +kernel

private def coeffNegative18 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative18_eq : truncProd h1Negative 18 = coeffNegative18 := by
  change truncProd h1Negative (15+3) = coeffNegative18
  rw [← truncAdvance_eq]
  rw [coeffNegative15_eq]
  decide +kernel

private def coeffNegative21 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative21_eq : truncProd h1Negative 21 = coeffNegative21 := by
  change truncProd h1Negative (18+3) = coeffNegative21
  rw [← truncAdvance_eq]
  rw [coeffNegative18_eq]
  decide +kernel

private def coeffNegative24 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative24_eq : truncProd h1Negative 24 = coeffNegative24 := by
  change truncProd h1Negative (21+3) = coeffNegative24
  rw [← truncAdvance_eq]
  rw [coeffNegative21_eq]
  decide +kernel

private def coeffNegative27 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 2, 1, 0, 0, 0, 1, 3, 3, 1, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -6, -5, -1, 1, 0, 0, -2, -2, -1, 4, 4, 3, 0, 0, 0, 1, 4, 5, 6, 3, 2, 0, 0, 3, 5, 6, 4, 1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative27_eq : truncProd h1Negative 27 = coeffNegative27 := by
  change truncProd h1Negative (24+3) = coeffNegative27
  rw [← truncAdvance_eq]
  rw [coeffNegative24_eq]
  decide +kernel

private def coeffNegative30 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 3, 6, 7, 5, 2, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -5, -13, -17, -20, -12, -6, 0, 0, 1, 4, 8, 12, 12, 11, 6, 3, 3, 8, 15, 22, 28]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative30_eq : truncProd h1Negative 30 = coeffNegative30 := by
  change truncProd h1Negative (27+3) = coeffNegative30
  rw [← truncAdvance_eq]
  rw [coeffNegative27_eq]
  decide +kernel

private def coeffNegative33 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 3, 6, 7, 5, 2, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -5, -13, -17, -20, -12, -6, 0, 0, 1, 4, 8, 12, 12, 11, 6, 3, 3, 8, 15, 22, 28]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative33_eq : truncProd h1Negative 33 = coeffNegative33 := by
  change truncProd h1Negative (30+3) = coeffNegative33
  rw [← truncAdvance_eq]
  rw [coeffNegative30_eq]
  decide +kernel

private def coeffNegative36 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, 7, 5, 2, 0, 0, 0, 2, 8, 8, 5, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, -8, -15, -19, -6, 0, -2, -11, -15, -27, -47, -27, -3, 6, 3, 2, -5, -12, -2, 23]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative36_eq : truncProd h1Negative 36 = coeffNegative36 := by
  change truncProd h1Negative (33+3) = coeffNegative36
  rw [← truncAdvance_eq]
  rw [coeffNegative33_eq]
  decide +kernel

private def coeffNegative39 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 8, 16, 19, 13, 5, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -23, -41, -45, -49, -37, -25, -9, 2, -5, -28, -78, -117]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative39_eq : truncProd h1Negative 39 = coeffNegative39 := by
  change truncProd h1Negative (36+3) = coeffNegative39
  rw [← truncAdvance_eq]
  rw [coeffNegative36_eq]
  decide +kernel

private def coeffNegative42 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 8, 16, 19, 13, 5, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -23, -41, -45, -49, -37, -25, -9, 2, -5, -28, -78, -117]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative42_eq : truncProd h1Negative 42 = coeffNegative42 := by
  change truncProd h1Negative (39+3) = coeffNegative42
  rw [← truncAdvance_eq]
  rw [coeffNegative39_eq]
  decide +kernel

private def coeffNegative45 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, 19, 13, 5, 0, 0, -1, 6, 25, 26, 16, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, -16, -36, -58, -25, -9, -6, -34, -41, -49, -88]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative45_eq : truncProd h1Negative 45 = coeffNegative45 := by
  change truncProd h1Negative (42+3) = coeffNegative45
  rw [← truncAdvance_eq]
  rw [coeffNegative42_eq]
  decide +kernel

private def coeffNegative48 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 25, 50, 57, 37, 12, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -65, -90, -81]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative48_eq : truncProd h1Negative 48 = coeffNegative48 := by
  change truncProd h1Negative (45+3) = coeffNegative48
  rw [← truncAdvance_eq]
  rw [coeffNegative45_eq]
  decide +kernel

private def coeffNegative51 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 25, 50, 57, 37, 12, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -65, -90, -81]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative51_eq : truncProd h1Negative 51 = coeffNegative51 := by
  change truncProd h1Negative (48+3) = coeffNegative51
  rw [← truncAdvance_eq]
  rw [coeffNegative48_eq]
  decide +kernel

private def coeffNegative54 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, 57, 37, 12, -3, 0, -2, 22, 81, 85, 59, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 4]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative54_eq : truncProd h1Negative 54 = coeffNegative54 := by
  change truncProd h1Negative (51+3) = coeffNegative54
  rw [← truncAdvance_eq]
  rw [coeffNegative51_eq]
  decide +kernel

private def coeffNegative57 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, 81, 153, 171, 107, 36, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative57_eq : truncProd h1Negative 57 = coeffNegative57 := by
  change truncProd h1Negative (54+3) = coeffNegative57
  rw [← truncAdvance_eq]
  rw [coeffNegative54_eq]
  decide +kernel

private def coeffNegative60 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, 81, 153, 171, 107, 36, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative60_eq : truncProd h1Negative 60 = coeffNegative60 := by
  change truncProd h1Negative (57+3) = coeffNegative60
  rw [← truncAdvance_eq]
  rw [coeffNegative57_eq]
  decide +kernel

private def coeffNegative63 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, 171, 107, 36, -6, -2, -11, 72, 263, 283, 193, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative63_eq : truncProd h1Negative 63 = coeffNegative63 := by
  change truncProd h1Negative (60+3) = coeffNegative63
  rw [← truncAdvance_eq]
  rw [coeffNegative60_eq]
  decide +kernel

private def coeffNegative66 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, 263, 492, 527, 317, 93, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative66_eq : truncProd h1Negative 66 = coeffNegative66 := by
  change truncProd h1Negative (63+3) = coeffNegative66
  rw [← truncAdvance_eq]
  rw [coeffNegative63_eq]
  decide +kernel

private def coeffNegative69 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, 263, 492, 527, 317, 93, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative69_eq : truncProd h1Negative 69 = coeffNegative69 := by
  change truncProd h1Negative (66+3) = coeffNegative69
  rw [← truncAdvance_eq]
  rw [coeffNegative66_eq]
  decide +kernel

private def coeffNegative72 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, 527, 317, 93, -26, -6, -34, 249, 868, 945]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative72_eq : truncProd h1Negative 72 = coeffNegative72 := by
  change truncProd h1Negative (69+3) = coeffNegative72
  rw [← truncAdvance_eq]
  rw [coeffNegative69_eq]
  decide +kernel

private def coeffNegative75 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, 868, 1575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative75_eq : truncProd h1Negative 75 = coeffNegative75 := by
  change truncProd h1Negative (72+3) = coeffNegative75
  rw [← truncAdvance_eq]
  rw [coeffNegative72_eq]
  decide +kernel

private def coeffNegative78 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, 868, 1575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative78_eq : truncProd h1Negative 78 = coeffNegative78 := by
  change truncProd h1Negative (75+3) = coeffNegative78
  rw [← truncAdvance_eq]
  rw [coeffNegative75_eq]
  decide +kernel

private def coeffNegative81 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, -122, -295]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative81_eq : truncProd h1Negative 81 = coeffNegative81 := by
  change truncProd h1Negative (78+3) = coeffNegative81
  rw [← truncAdvance_eq]
  rw [coeffNegative78_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h1_coefficients_checked :
    truncMul (truncAdd truncDen (truncMonomial 2)) (truncProd h1Positive 81) =
      truncMul truncDen (truncProd h1Negative 81) := by
  rw [coeffPositive81_eq, coeffNegative81_eq]
  decide +kernel

end A335319

namespace A335319

theorem h1_int_vanish (i : ℕ) (hi : i < 81) :
    (((localIntDen + X^2) * ∏ j ∈ Finset.range 81, (1-X^j : ℤ[X])^h1Positive j) -
      localIntDen * ∏ j ∈ Finset.range 81, (1-X^j : ℤ[X])^h1Negative j).coeff i = 0 := by
  have ha := truncMul_rep (truncAdd_rep truncDen_rep (truncMonomial_rep 2))
    (truncProd_rep h1Positive 81) i hi
  have hb := truncMul_rep truncDen_rep (truncProd_rep h1Negative 81) i hi
  rw [h1_coefficients_checked] at ha
  rw [coeff_sub, ← ha, hb, sub_self]

theorem h1_real_vanish (i : ℕ) (hi : i < 81) :
    (((localPolyDen + X^2) * localPolyProd (Finset.range 81) h1Positive) -
      localPolyDen * localPolyProd (Finset.range 81) h1Negative).coeff i = 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have h := congrArg f (h1_int_vanish i hi)
  rw [← Polynomial.coeff_map] at h
  simpa only [localPolyDen, localIntDen, localPolyProd, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, map_zero] using h

theorem h1_weight_rat :
    (∑ i ∈ Finset.range 81, ((h1Positive i + h1Negative i : ℕ) : ℚ) * (1/4 : ℚ)^i) ≤ 1/10 := by
  decide +kernel

theorem h1_weight_real :
    (∑ i ∈ Finset.range 81, ((h1Positive i + h1Negative i : ℕ) : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 := by
  have h := Rat.cast_mono (K := ℝ) h1_weight_rat
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using h

theorem h1_weight_positive :
    (∑ i ∈ Finset.range 81, (h1Positive i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 :=
  (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (h1Positive i) (h1Negative i))
      (by positivity)).trans h1_weight_real

theorem h1_weight_negative :
    (∑ i ∈ Finset.range 81, (h1Negative i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 :=
  (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left (h1Negative i) (h1Positive i))
      (by positivity)).trans h1_weight_real

end A335319

open scoped BigOperators
namespace A335319

theorem prime_tail_step {x : ℝ} (hx : 0 < x) :
    1/(x+1)^81 ≤ 1/x^80 - 1/(x+1)^80 := by
  have hp : 0 < x+1 := by positivity
  have hpow : x^79 ≤ (x+1)^79 := by gcongr; linarith
  have hmul := mul_le_mul_of_nonneg_left hpow hx.le
  have hgoal : x^80 ≤ (x+1)^80 - (x+1)^79 := by
    calc
      x^80 = x * x^79 := by ring
      _ ≤ x * (x+1)^79 := hmul
      _ = (x+1)^80 - (x+1)^79 := by ring
  have hd : (x+1)^79 ≤ (x+1)^80 - x^80 := by linarith
  calc
    1/(x+1)^81 = (x+1)^79 / ((x+1)^80 * (x+1)^80) := by
      field_simp
    _ ≤ ((x+1)^80 - x^80) / (x^80 * (x+1)^80) := by
      have hden : x^80 * (x+1)^80 ≤ (x+1)^80 * (x+1)^80 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le (by linarith) 80) (by positivity)
      exact div_le_div₀ ((pow_nonneg hp.le 79).trans hd) hd (by positivity) hden
    _ = 1/x^80 - 1/(x+1)^80 := by field_simp

theorem prime_tail_range (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / ((128 + k : ℕ) : ℝ)^81) ≤ 1/(127 : ℝ)^80 := by
  have hle : (∑ k ∈ Finset.range n, 1 / ((128 + k : ℕ) : ℝ)^81) +
      1 / ((127 + n : ℕ) : ℝ)^80 ≤ 1/(127 : ℝ)^80 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := prime_tail_step (x := ((127 + n : ℕ) : ℝ)) (by positivity)
      have h1 : (↑(128 + n) : ℝ) = ↑(127 + n) + 1 := by push_cast; ring
      have h2 : (↑(127 + (n+1)) : ℝ) = ↑(127 + n) + 1 := by push_cast; ring
      rw [h1, h2]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans hle

theorem prime_tail_sum (s : Finset ℕ) (hs : ∀ p ∈ s, 128 ≤ p) :
    (∑ p ∈ s, 24 * (4/(p : ℝ))^81) ≤ (1 : ℝ)/10^118 := by
  let t := s.image (fun p => p - 128)
  have ht : t ⊆ Finset.range (s.sup id + 1) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hmax : p ≤ s.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ p ∈ s, 1/(p : ℝ)^81) ≤ 1/(127 : ℝ)^80 := by
    calc
      (∑ p ∈ s, 1/(p : ℝ)^81) = ∑ k ∈ t, 1/((128+k : ℕ) : ℝ)^81 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro p hp
          rw [Nat.add_comm, Nat.sub_add_cancel (hs p hp)]
        · intro a ha b hb hab
          have ha' := hs a ha
          have hb' := hs b hb
          change a - 128 = b - 128 at hab
          omega
      _ ≤ ∑ k ∈ Finset.range (s.sup id + 1), 1/((128+k : ℕ) : ℝ)^81 :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
      _ ≤ _ := prime_tail_range _
  calc
    (∑ p ∈ s, 24 * (4/(p : ℝ))^81) = (24 * 4^81) * ∑ p ∈ s, 1/(p : ℝ)^81 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [div_pow]
      simp [div_eq_mul_inv, mul_assoc]
    _ ≤ (24 * 4^81) * (1/(127 : ℝ)^80) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by norm_num

end A335319

open scoped BigOperators
namespace A335319

def smallPrimes : Finset Nat.Primes := (Nat.primesBelow 128).subtype Nat.Prime

abbrev TailPrime := {p : Nat.Primes // p ∉ smallPrimes}

theorem mem_smallPrimes (p : Nat.Primes) : p ∈ smallPrimes ↔ (p : ℕ) < 128 := by
  change (show Subtype Nat.Prime from p) ∈
    (Nat.primesBelow 128).subtype Nat.Prime ↔ (p : ℕ) < 128
  rw [Finset.mem_subtype, Nat.mem_primesBelow]
  exact and_iff_left p.property

theorem prod_smallPrimes (f : ℕ → ℝ) :
    (∏ p ∈ smallPrimes, f (p : ℕ)) = ∏ p ∈ Nat.primesBelow 128, f p := by
  exact Finset.prod_subtype_of_mem f (fun p hp => (Nat.mem_primesBelow.mp hp).2)

noncomputable def zetaTerm (s n : ℕ) : ℝ := 1/(n : ℝ)^s

theorem zeta_hasProd {s : ℕ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => (1-zetaTerm s p)⁻¹) (∑' n, zetaTerm s n) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := zetaTerm s
      map_zero' := by simp [zetaTerm, zero_pow (show s ≠ 0 by omega)]
      map_one' := by simp [zetaTerm]
      map_mul' := by intro a b; simp [zetaTerm, mul_pow, mul_comm] }
  have hf : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_eq_abs, show ∀ n : ℕ, |f n| = zetaTerm s n from
      fun n => abs_of_nonneg (by change 0 ≤ zetaTerm s n; unfold zetaTerm; positivity), zetaTerm]
      using (Real.summable_one_div_nat_pow.mpr hs)
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd hf

theorem zeta_factor_pos (s : ℕ) (hs : 1 < s) (p : Nat.Primes) :
    0 < 1-zetaTerm s p := by
  have hp : (1:ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  apply sub_pos.mpr
  rw [zetaTerm, div_lt_one (by positivity)]
  exact one_lt_pow₀ hp (by omega)

theorem remove_finite_factors {ι : Type*} (S : Finset ι) {f : ι → ℝ} {a : ℝ}
    (h : HasProd f a) (hn : ∀ i ∈ S, f i ≠ 0) :
    HasProd (fun i : {i // i ∉ S} => f i.1) (a * ∏ i ∈ S, (f i)⁻¹) := by
  classical
  let k (i : ι) : ℝ := if i ∈ S then (f i)⁻¹ else 1
  have hk : HasProd k (∏ i ∈ S, (f i)⁻¹) := by
    have H := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ι) (s := S) (f := k)
      (fun i hi => by simp [k, hi])
    simpa only [k, Finset.prod_congr rfl (fun i hi => if_pos hi)] using H
  apply (hasProd_subtype_iff_mulIndicator (s := {i | i ∉ S})).mpr
  apply (h.mul hk).congr_fun
  intro i
  by_cases hi : i ∈ S
  · simp [k, hi, Set.mulIndicator, mul_inv_cancel₀ (hn i hi)]
  · simp [k, hi, Set.mulIndicator]

theorem zeta_tail_hasProd {s : ℕ} (hs : 1 < s) :
    HasProd (fun p : TailPrime => (1-zetaTerm s (p.1 : ℕ))⁻¹)
      ((∑' n, zetaTerm s n) * ∏ p ∈ Nat.primesBelow 128, (1-zetaTerm s p)) := by
  have h := remove_finite_factors smallPrimes (zeta_hasProd hs)
    (fun p _ => inv_ne_zero (zeta_factor_pos s hs p).ne')
  rw [← prod_smallPrimes (fun p => 1-zetaTerm s p)]
  simpa only [inv_inv] using h

noncomputable def zetaTail (s : ℕ) : ℝ :=
  (∑' n, zetaTerm s n) * ∏ p ∈ Nat.primesBelow 128, (1-zetaTerm s p)

theorem zetaTail_pos {s : ℕ} (hs : 1 < s) : 0 < zetaTail s := by
  apply mul_pos
  · have hsum : Summable (zetaTerm s) := Real.summable_one_div_nat_pow.mpr hs
    have h := hsum.le_tsum 1 (fun n _ => by unfold zetaTerm; positivity)
    have h1 : zetaTerm s 1 = 1 := by simp [zetaTerm]
    rw [h1] at h
    linarith
  · exact Finset.prod_pos fun p hp =>
      zeta_factor_pos s hs ⟨p, (Nat.mem_primesBelow.mp hp).2⟩

theorem hasProd_zpow_real {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (h : HasProd f a) (ha : a ≠ 0) (e : ℤ) :
    HasProd (fun i => f i ^ e) (a ^ e) := by
  cases e with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using (h.pow (n+1)).inv₀ (pow_ne_zero _ ha)

theorem zeta_tail_product (w : ℕ → ℤ) (S : Finset ℕ) (hS : ∀ s ∈ S, 1 < s) :
    HasProd (fun p : TailPrime => ∏ s ∈ S, ((1-zetaTerm s (p.1 : ℕ))⁻¹)^w s)
      (∏ s ∈ S, zetaTail s ^ w s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    have h := hS s (Finset.mem_insert_self _ _)
    have ht : HasProd (fun p : TailPrime => (1-zetaTerm s (p.1 : ℕ))⁻¹) (zetaTail s) :=
      zeta_tail_hasProd h
    simp only [Finset.prod_insert hs]
    exact (hasProd_zpow_real ht (zetaTail_pos h).ne' (w s)).mul
      (ih fun t ht => hS t (Finset.mem_insert_of_mem ht))

end A335319

open scoped Polynomial
open Polynomial

namespace A335319

noncomputable def eulerFactor (p : ℕ) : ℝ :=
  1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))

noncomputable def approximationFactor (p : Nat.Primes) : ℝ :=
  ∏ s ∈ Finset.Icc 2 80, ((1-zetaTerm s (p : ℕ))⁻¹)^h1Exponent s

noncomputable def h1Error (p : Nat.Primes) : ℝ :=
  if p ∈ smallPrimes then 0 else 24 * (4/(p:ℝ))^81

theorem h1_range_product (f : ℕ → ℝ) (hf : ∀ i, i < 2 → f i = 1) :
    (∏ i ∈ Finset.range 81, f i) = ∏ i ∈ Finset.Icc 2 80, f i := by
  classical
  symm
  apply Finset.prod_subset
  · intro i hi
    have := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i hi hni
    apply hf
    have hr := Finset.mem_range.mp hi
    by_contra! h
    exact hni (Finset.mem_Icc.mpr ⟨h, by omega⟩)

theorem euler_approx_local (p : Nat.Primes) (hp : 128 ≤ (p:ℕ)) :
    |eulerFactor p / approximationFactor p - 1| ≤ 24 * (4/(p:ℝ))^81 := by
  let x : ℝ := 1/(p:ℝ)
  have hp' : (128:ℝ) ≤ (p:ℕ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1/4 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h := local_tail_error (Finset.range 81) h1Positive h1Negative
    h1_weight_positive h1_weight_negative h1_real_vanish hx0 hx1
  dsimp only at h
  have hD : 0 < (1-x)^2*(1+x) := by
    exact mul_pos (pow_pos (by linarith) _) (by linarith)
  have hP (w : ℕ → ℕ) (hw : w 0 = 0) :
      0 < ∏ s ∈ Finset.range 81, (1-x^s)^w s := by
    apply Finset.prod_pos
    intro i hi
    by_cases hz : i = 0
    · subst i

      simp [hw]
    · exact pow_pos (sub_pos.mpr (pow_lt_one₀ hx0 (by linarith) hz)) _
  have hE : eulerFactor p = ((1-x)^2*(1+x) + x^2) / ((1-x)^2*(1+x)) := by
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hp2 : (p:ℝ)+1 ≠ 0 := by linarith
    unfold eulerFactor
    dsimp [x]
    field_simp
  have hG : approximationFactor p =
      (∏ s ∈ Finset.range 81, (1-x^s)^h1Negative s) /
        ∏ s ∈ Finset.range 81, (1-x^s)^h1Positive s := by
    rw [← Finset.prod_div_distrib, h1_range_product]
    · unfold approximationFactor
      apply Finset.prod_congr rfl
      intro i hi
      have hz := (zeta_factor_pos i (by have := (Finset.mem_Icc.mp hi).1; omega) p).ne'
      have hz' : 1-x^i = 1-zetaTerm i p := by simp [zetaTerm, x]
      rw [hz', ← (h1Exponent i).toNat_sub_toNat_neg, zpow_sub₀ (inv_ne_zero hz)]
      simp only [h1Positive, h1Negative, zpow_natCast, inv_pow, inv_div_inv]
    · intro i hi
      interval_cases i <;> norm_num [h1Positive, h1Negative, h1Exponent, h1Exponents]
  have hAB : eulerFactor p / approximationFactor p =
      (((localPolyDen + X^2) * localPolyProd (Finset.range 81) h1Positive).eval x) /
        ((localPolyDen * localPolyProd (Finset.range 81) h1Negative).eval x) := by
    rw [hE, hG]
    simp only [localPolyDen, localPolyProd, eval_mul, eval_add, eval_sub, eval_pow,
      eval_one, eval_X, eval_prod]
    field_simp [(hP h1Positive (by decide)).ne', (hP h1Negative (by decide)).ne', hD.ne']
  rw [hAB, show (4/(p:ℝ)) = 4*x by dsimp [x]; ring]
  exact h.2

theorem h1_error_sum (S : Finset Nat.Primes) : (∑ p ∈ S, h1Error p) ≤ (1:ℝ)/10^118 := by
  classical
  let e : Nat.Primes ↪ ℕ := ⟨fun p => p, fun _ _ h => Subtype.ext h⟩
  let T := S.filter (fun p => p ∉ smallPrimes)
  have he : ∀ n ∈ T.map e, 128 ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
    exact Nat.le_of_not_gt (fun h => (Finset.mem_filter.mp hp).2 ((mem_smallPrimes p).2 h))
  have hs := prime_tail_sum (T.map e) he
  rw [Finset.sum_map] at hs
  calc
    (∑ p ∈ S, h1Error p) = ∑ p ∈ T, 24 * (4/(e p:ℝ))^81 := by
      rw [show T = S.filter (fun p => p ∉ smallPrimes) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p ∈ smallPrimes <;> simp [h1Error, h] <;> rfl
    _ ≤ _ := hs

noncomputable def h1Factor (p : Nat.Primes) : ℝ :=
  if p ∈ smallPrimes then eulerFactor p else approximationFactor p

theorem h1Factor_hasProd :
    HasProd h1Factor
      ((∏ p ∈ Nat.primesBelow 128, eulerFactor p) *
        ∏ s ∈ Finset.Icc 2 80, zetaTail s ^ h1Exponent s) := by
  classical
  let f (p : Nat.Primes) := if p ∈ smallPrimes then eulerFactor p else 1
  have hf : HasProd f (∏ p ∈ Nat.primesBelow 128, eulerFactor p) := by
    rw [← prod_smallPrimes]
    have h := hasProd_prod_of_ne_finset_one
      (L := SummationFilter.unconditional Nat.Primes) (s := smallPrimes) (f := f)
      (fun p hp => by simp [f, hp])
    simpa only [f, Finset.prod_congr rfl (fun p hp => if_pos hp)] using h
  let T : Set Nat.Primes := {p | p ∉ smallPrimes}
  have ht : HasProd (approximationFactor ∘ (↑) : T → ℝ)
      (∏ s ∈ Finset.Icc 2 80, zetaTail s ^ h1Exponent s) :=
    zeta_tail_product h1Exponent (Finset.Icc 2 80)
      (fun s hs => by have := (Finset.mem_Icc.mp hs).1; omega)
  have hg := (hasProd_subtype_iff_mulIndicator (s := T) (f := approximationFactor)).mp ht
  apply (hf.mul hg).congr_fun
  intro p
  by_cases hp : p ∈ smallPrimes <;>
    simp [f, T, hp, Set.mulIndicator, h1Factor, approximationFactor]

end A335319

namespace A335319

theorem euler_increment_le (p : Nat.Primes) :
    eulerFactor p - 1 ≤ 2/((p:ℝ) - 1) - 2/(p:ℝ) := by
  have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
  have hn : (0:ℝ) < (p:ℕ) := by linarith
  have hd : 0 < (p:ℝ)-1 := by linarith
  have hplus : 0 < (p:ℝ)+1 := by positivity
  unfold eulerFactor
  rw [add_sub_cancel_left]
  have hdiff : 2/((p:ℝ) - 1) - 2/(p:ℝ) = 2/((p:ℝ)*((p:ℝ)-1)) := by
    field_simp
    <;> ring
  rw [hdiff]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg hd.le
    (show 0 ≤ (p:ℝ)^2-2 by nlinarith only [hp, sq_nonneg ((p:ℝ)-2) ])]

theorem euler_sum_bound (S : Finset Nat.Primes) :
    (∑ p ∈ S, (eulerFactor p - 1)) ≤ 2 := by
  classical
  let e : Nat.Primes ↪ ℕ :=
    ⟨fun p => (p:ℕ)-2, fun p q h => Subtype.ext (by
      have hp := p.property.two_le
      have hq := q.property.two_le
      change (p:ℕ)-2 = (q:ℕ)-2 at h
      omega)⟩
  let f (n : ℕ) : ℝ := 2/((n:ℝ)+1) - 2/((n:ℝ)+2)
  have he (p : Nat.Primes) : f (e p) = 2/((p:ℝ)-1) - 2/(p:ℝ) := by
    have hc : ((e p : ℕ):ℝ) = (p:ℝ)-2 := by
      exact Nat.cast_sub p.property.two_le
    simp only [f, hc]
    congr 2 <;> ring
  have hf n : 0 ≤ f n :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hr (n : ℕ) : (∑ k ∈ Finset.range n, f k) + 2/((n:ℝ)+1) = 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      simp only [f]
      convert ih using 1; ring
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (S.map e)
  calc
    (∑ p ∈ S, (eulerFactor p - 1)) ≤ ∑ p ∈ S, f (e p) :=
      Finset.sum_le_sum fun p _ => (euler_increment_le p).trans_eq (he p).symm
    _ = ∑ n ∈ S.map e, f n := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ k ∈ Finset.range n, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => hf i)
    _ ≤ 2 := by linarith [hr n, show 0 ≤ 2/((n:ℝ)+1) by positivity]

theorem eulerFactor_pos (p : Nat.Primes) : 0 < eulerFactor p := by
  have hp : (1:ℝ) < (p:ℕ) := by exact_mod_cast p.property.one_lt
  unfold eulerFactor
  positivity

theorem euler_product_upper {a : ℝ} (h : HasProd (fun p : Nat.Primes => eulerFactor p) a) :
    a ≤ 9 := by
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_nonneg (show 0 ≤ 3-Real.exp 1 by linarith [Real.exp_one_lt_three])
        (show 0 ≤ 3+Real.exp 1 by positivity)]
  have hc : IsClosed {a : ℝ | a ≤ 9} := isClosed_Iic
  apply hc.mem_of_tendsto h
  apply Filter.Eventually.of_forall
  intro S
  calc
    (∏ p ∈ S, eulerFactor p) ≤ ∏ p ∈ S, Real.exp (eulerFactor p-1) := by
      apply Finset.prod_le_prod
      · exact fun p _ => (eulerFactor_pos p).le
      · intro p _
        have := Real.add_one_le_exp (eulerFactor p-1)
        linarith
    _ = Real.exp (∑ p ∈ S, (eulerFactor p-1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (euler_sum_bound S)
    _ ≤ 9 := he

theorem h1_checked :
    |(∏' p : Nat.Primes, eulerFactor p) -
        ((∏ p ∈ Nat.primesBelow 128, eulerFactor p) *
          ∏ s ∈ Finset.Icc 2 80, zetaTail s ^ h1Exponent s)| ≤ (1:ℝ)/10^100 := by
  let a := ∏' p : Nat.Primes, eulerFactor p
  let b := (∏ p ∈ Nat.primesBelow 128, eulerFactor p) *
    ∏ s ∈ Finset.Icc 2 80, zetaTail s ^ h1Exponent s
  change |a-b| ≤ _
  have hf : HasProd (fun p : Nat.Primes => eulerFactor p) a :=
    (show HasProd (fun p : Nat.Primes => eulerFactor p) _ from TotientSeries.product_formula).multipliable.hasProd
  have hg : HasProd h1Factor b := h1Factor_hasProd
  have hb : 0 < b := by
    dsimp only [b]
    apply mul_pos
    · exact Finset.prod_pos fun p hp => eulerFactor_pos ⟨p, (Nat.mem_primesBelow.mp hp).2⟩
    · exact Finset.prod_pos fun s hs =>
        zpow_pos (zetaTail_pos (by have := (Finset.mem_Icc.mp hs).1; omega)) _
  have hd (p : Nat.Primes) : 0 ≤ h1Error p := by unfold h1Error; split <;> positivity
  have hr (p : Nat.Primes) : |eulerFactor p/h1Factor p-1| ≤ h1Error p := by
    by_cases h : p ∈ smallPrimes
    · simp [h1Factor, h1Error, h, (eulerFactor_pos p).ne']
    · simpa only [h1Factor, h1Error, if_neg h] using
        euler_approx_local p (Nat.le_of_not_gt (fun hp => h ((mem_smallPrimes p).2 hp)))
  have h := hasProd_relative_error _ _ _ hf hg hb (by norm_num) (by norm_num)
    hd hr h1_error_sum
  have ha := euler_product_upper hf
  have hB : b ≤ 18 := by
    have hh := (abs_le.mp h).1
    have hsmall : 2 * ((1:ℝ)/10^118) ≤ 1/2 := by norm_num
    have hm := mul_le_mul_of_nonneg_right hsmall hb.le
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans (by norm_num))

end A335319

theorem OMA.solution : OMA.R_oeis_a335319_R1.H1 := by
  simpa only [OMA.R_oeis_a335319_R1.H1, A335319.eulerFactor, A335319.zetaTail,
    A335319.zetaTerm, A335319.h1Exponent, A335319.h1Exponents] using A335319.h1_checked
