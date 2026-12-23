import OMAReductions.R_arxiv_1811_10503_R2_H2_R2
import Mathlib

-- Step arxiv-1811.10503.R2.H2.R2.H1: hypothesis H1 of reduction arxiv-1811.10503.R2.H2.R2
-- Credit: @Valdemar1703
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287792
-- Parent finite reduction by @ethduke. Root statement by @pyaf from Sun, Conjecture 4.1.

/-!
# Dense transversals after quotienting by signs

The determinant construction with a duplicated interval of exponents
is due to @mariebks, LeftToSolve note 2527589 on arxiv-1811.10503.
Here we keep the copies labelled and cancel assignments by swapping all
closed pairs of rows simultaneously. The proof does not need the longer
literal list to cover the full quotient.
-/

namespace PairedPowers

open Finset Matrix
open scoped Classical

variable {K : Type} [Field K] [CharP K 2]

variable {r s m d : ℕ}

theorem det_sum {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I K) :
    A.det = ∑ σ : Equiv.Perm I, ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [h, CharTwo.neg_eq]

theorem det_order {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) (w : I → J → K) :
    (∑ σ : I ≃ J, ∏ i, w i (σ i)) = (Matrix.of fun i j => w (e i) j).det := by
  rw [det_sum]
  apply Fintype.sum_equiv (Equiv.equivCongr e.symm (Equiv.refl J))
  intro σ
  exact (e.prod_comp fun i => w i (σ i)).symm

/-- A power alternant written with the exponents as row indices. -/
def alt (a : Fin r → ℕ) (x : Fin r → K) : K :=
  (Matrix.of fun i j => x j ^ a i).det

theorem alt_sum (a : Fin r → ℕ) (x : Fin r → K) :
    alt a x = ∑ σ : Equiv.Perm (Fin r), ∏ i, x (σ i) ^ a i :=
  det_sum _

omit [CharP K 2] in
theorem alt_consecutive (l : ℕ) (x : Fin r → K) :
    alt (fun i => l + i.val) x = (∏ i, x i ^ l) * (vandermonde x).det := by
  rw [← det_transpose (vandermonde x), ← det_mul_row (fun i => x i ^ l)]
  unfold alt
  congr 1
  ext i j
  simp [pow_add,vandermonde_apply]

omit [CharP K 2] in
theorem alt_nz (l : ℕ) {x : Fin r → K}
    (hi : Function.Injective x) (hn : ∀ i, x i ≠ 0) :
    alt (fun i => l+i.val) x ≠ 0 := by
  rw [alt_consecutive]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i))
    (det_vandermonde_ne_zero_iff.mpr hi)

omit [CharP K 2] in
theorem no_duplicate (a : Fin r → ℕ) (x : Fin r → K) (h : alt a x ≠ 0) :
    Function.Injective x := by
  intro i j he
  by_contra hn
  apply h
  apply det_zero_of_column_eq hn
  intro k
  simp only [of_apply,he]

omit [CharP K 2] in
theorem duplicate_exp (a : Fin r → ℕ) (x : Fin r → K) {i j : Fin r}
    (h : i ≠ j) (he : a i = a j) : alt a x = 0 := by
  apply det_zero_of_row_eq h
  funext k
  simp only [of_apply,he]

/-- Clear a copy of selected rows from the lower left block. -/
theorem clear_rows (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin m) (Fin d) K)
    (C : Matrix (Fin d) (Fin m) K) (D : Matrix (Fin d) (Fin d) K)
    (f : Fin d → Fin m) (hc : ∀ i j, C i j = A (f i) j) :
    (fromBlocks A B C D).det = A.det * (Matrix.of fun i j => B (f i) j + D i j).det := by
  let L : Matrix (Fin d) (Fin m) K := Matrix.of fun i j => if f i = j then 1 else 0
  have ha : L * A = C := by
    ext i j
    rw [hc]
    simp [L,Matrix.mul_apply,ite_mul]
  have hb : L * B + D = Matrix.of fun i j => B (f i) j + D i j := by
    ext i j
    simp [L,Matrix.mul_apply,ite_mul]
  have hh : (fromBlocks 1 0 L 1).det = 1 := by rw [det_fromBlocks_zero₁₂]; simp
  rw [← one_mul (fromBlocks A B C D).det,← hh,← det_mul,fromBlocks_multiply]
  have cc : C + C = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, ha, cc, hb,
    det_fromBlocks_zero₂₁]

/-- Evaluation with m ordinary columns and d extra columns. Each extra
column carries a weight that depends on the row in which it was used. -/
theorem det_extra (x : Fin m → K) (x' : Fin d → K) (y : Fin m → K) (y' : Fin d → K)
    (f : Fin d → Fin m) :
    (fromBlocks
      (Matrix.of fun i j => y j ^ (i : Fin m).val)
      (Matrix.of fun i j => x i * y' j ^ i.val)
      (Matrix.of fun i j => y j ^ (f i).val)
      (Matrix.of fun i j => x' i * y' j ^ (f i).val)).det =
    alt (fun i => i.val) y * ((∏ i, (x (f i) + x' i)) * alt (fun i => (f i).val) y') := by
  rw [clear_rows _ _ _ _ f]
  unfold alt
  rw [← det_mul_column (fun i => x (f i) + x' i)]
  congr 2
  ext i j
  simp [add_mul]
  exact fun _ _ => rfl

/-- Position of the repeated exponent indexed by t in each interval. -/
def lo (h : d < r) (t : Fin d) : Fin r := ⟨r-d-1+t.val, by omega⟩

def hi (h : d ≤ s) (t : Fin d) : Fin s := ⟨t.val, by omega⟩

def second (r d : ℕ) (j : Fin s) : ℕ :=
  if j.val < d then r-d-1+j.val else r-d+j.val

/-- Rows in order of increasing exponent followed by the extra copies. -/
def before (_hs : d ≤ s) (he : r+s = m+d) (i : Fin m) : Fin r ⊕ Fin s :=
  if h : i.val < r then .inl ⟨i.val,h⟩ else .inr ⟨d+(i.val-r), by omega⟩

noncomputable def orderRows (hs : d ≤ s) (he : r+s = m+d) :
    (Fin m ⊕ Fin d) ≃ (Fin r ⊕ Fin s) :=
  Equiv.ofBijective (Sum.elim (before hs he) (fun j => Sum.inr (hi hs j))) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp; omega⟩
    rintro (i | i) (j | j) h
    · simp only [Sum.elim_inl, before] at h
      split_ifs at h <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,Fin.mk.injEq] <;> omega
    · simp only [Sum.elim_inl, Sum.elim_inr, before, hi] at h
      split_ifs at h
      simp only [Sum.inr.injEq,Fin.mk.injEq] at h
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr, before, hi] at h
      split_ifs at h
      simp only [Sum.inr.injEq,Fin.mk.injEq] at h
      omega
    · simpa [hi,Fin.ext_iff] using h)

def repeatAt (hr : d < r) (hs : d ≤ s) (he : r+s = m+d) (t : Fin d) : Fin m :=
  ⟨r-d-1+t.val,by omega⟩

theorem exp_before (hr : d < r) (hs : d ≤ s) (he : r+s = m+d) (i : Fin m) :
    Sum.elim (fun l : Fin r => l.val) (second r d) (before hs he i) = i.val := by
  unfold before
  split_ifs <;> simp only [Sum.elim_inl,Sum.elim_inr,second]
  split_ifs <;> omega

theorem before_repeat (hr : d < r) (hs : d ≤ s) (he : r+s = m+d) (t : Fin d) :
    before hs he (repeatAt hr hs he t) = .inl (lo hr t) := by
  have ht : (repeatAt hr hs he t).val < r := by dsimp [repeatAt]; omega
  unfold before
  rw [dif_pos ht]
  rfl


def factor (x : K) (j : Fin m ⊕ Fin d) : K := Sum.elim (fun _ => 1) (fun _ => x) j

def mult (x : Fin r ⊕ Fin s → K) (σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d)) : K :=
  ∏ i, factor (x i) (σ i)

def degree (r s d : ℕ) : Fin r ⊕ Fin s → ℕ :=
  Sum.elim (fun i => i.val) (second r d)

/-- Sum over all column assignments with the exponents now fixed. -/
theorem column_sum (hr : d < r) (hs : d ≤ s) (he : r+s = m+d)
    (x : Fin r ⊕ Fin s → K) (y : Fin m → K) (y' : Fin d → K) :
    (∑ σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d),
      mult x σ * ∏ i, Sum.elim y y' (σ i) ^ degree r s d i) =
    (alt (fun i => i.val) y * alt (fun i => r-d-1+i.val) y') *
      ∏ t, (x (.inl (lo hr t)) + x (.inr (hi hs t))) := by
  let f := repeatAt hr hs he
  let a := fun i => x (before hs he i)
  let b := fun t => x (.inr (hi hs t))
  let w := fun i j => factor (x i) j * Sum.elim y y' j ^ degree r s d i
  have eq : (Matrix.of fun i j => w (orderRows hs he i) j) =
      fromBlocks
        (Matrix.of fun i j => y j ^ (i : Fin m).val)
        (Matrix.of fun i j => a i * y' j ^ i.val)
        (Matrix.of fun i j => y j ^ (f i).val)
        (Matrix.of fun i j => b i * y' j ^ (f i).val) := by
    ext (i | i) (j | j)
    · change 1 * y j ^ degree r s d (before hs he i) = _
      rw [one_mul,show degree r s d (before hs he i) = i.val from exp_before hr hs he i]
      rfl
    · change a i * y' j ^ degree r s d (before hs he i) = _
      rw [show degree r s d (before hs he i) = i.val from exp_before hr hs he i]
      rfl
    · change 1 * y j ^ second r d (hi hs i) = _
      rw [one_mul, show second r d (hi hs i) = (f i).val by
        simp [second,hi,f,repeatAt,i.isLt]]
      rfl
    · change b i * y' j ^ second r d (hi hs i) = _
      rw [show second r d (hi hs i) = (f i).val by simp [second,hi,f,repeatAt,i.isLt]]
      rfl
  simp only [mult,← prod_mul_distrib]
  rw [det_order (orderRows hs he) w,eq,det_extra]
  rw [mul_comm (∏ i, (a (f i) + b i)),mul_assoc]
  simp only [a,b,f,before_repeat]
  rfl

def term (a : Fin r → ℕ) (x : Fin r → K) (σ : Equiv.Perm (Fin r)) : K :=
  ∏ i, x (σ i) ^ a i

theorem shift_alt (a : Fin r → ℕ) (x : Fin r → K) (f : Fin d → Fin r)
    (hf : Function.Injective f) (S : Finset (Fin d)) :
    (∑ σ : Equiv.Perm (Fin r), term a x σ * ∏ t ∈ S, x (σ (f t))) =
    alt (fun i => if i ∈ S.image f then a i + 1 else a i) x := by
  rw [alt_sum]
  refine sum_congr rfl fun σ _ => ?_
  have eq : (∏ t ∈ S, x (σ (f t))) = ∏ i, if i ∈ S.image f then x (σ i) else 1 := by
    rw [prod_ite_mem,univ_inter,prod_image hf.injOn]
  rw [eq,term,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp [pow_succ]

/-- Any nonempty selection of shifts in the first interval creates
a repeated exponent. Consider the largest shifted index. -/
theorem first_shift (hr : d < r) (S : Finset (Fin d)) (h : S.Nonempty)
    (x : Fin r → K) :
    (∑ σ : Equiv.Perm (Fin r), term (fun i => i.val) x σ * ∏ t ∈ S, x (σ (lo hr t))) = 0 := by
  have hi : Function.Injective (lo hr) := by
    intro i j h
    simpa [lo,Fin.ext_iff] using h
  rw [shift_alt _ _ _ hi]
  obtain ⟨i,hiS,hmax⟩ := exists_max_image S Fin.val h
  let j : Fin r := ⟨r-d+i.val,by omega⟩
  have ne : lo hr i ≠ j := by simp only [lo,j,Ne,Fin.mk.injEq]; omega
  have hn : j ∉ S.image (lo hr) := by
    intro hm
    obtain ⟨u,hu,he⟩ := mem_image.mp hm
    have := hmax u hu
    simp only [lo,j,Fin.mk.injEq] at he
    omega
  apply duplicate_exp _ _ ne
  rw [if_pos (mem_image_of_mem _ hiS), if_neg hn]
  simp only [lo,j]
  omega

theorem second_shift (hr : d < r) (hs : d ≤ s) (x : Fin s → K) :
    (∑ σ : Equiv.Perm (Fin s), term (second r d) x σ * ∏ t, x (σ (hi hs t))) =
    alt (fun i => r-d+i.val) x := by
  have hj : Function.Injective (hi hs) := by
    intro i j h
    simpa [hi,Fin.ext_iff] using h
  rw [shift_alt _ _ _ hj]
  congr 1
  funext i
  have eq : i ∈ univ.image (hi hs) ↔ i.val < d := by
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact j.isLt
    · intro h
      exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
  simp only [eq,second]
  split <;> omega


/-- Expand the product of contributions from the repeated exponents.
Every term but one vanishes. The surviving term shifts the second list
to a consecutive interval. -/
theorem row_sum (hr : d < r) (hs : d ≤ s) (a : Fin r → K) (b : Fin s → K) :
    (∑ π : Equiv.Perm (Fin r), ∑ ρ : Equiv.Perm (Fin s),
      term (fun i => i.val) a π * term (second r d) b ρ *
        ∏ t, (a (π (lo hr t)) + b (ρ (hi hs t)))) =
    alt (fun i => i.val) a * alt (fun i => r-d+i.val) b := by
  let A (S : Finset (Fin d)) (π : Equiv.Perm (Fin r)) :=
    term (fun i => i.val) a π * ∏ t ∈ S, a (π (lo hr t))
  let B (S : Finset (Fin d)) (ρ : Equiv.Perm (Fin s)) :=
    term (second r d) b ρ * ∏ t ∈ univ \ S, b (ρ (hi hs t))
  calc
    _ = ∑ S ∈ (univ : Finset (Fin d)).powerset, (∑ π, A S π) * ∑ ρ, B S ρ := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin d)).powerset)]
      rw [sum_comm]
      refine sum_congr rfl fun ρ _ => ?_
      rw [sum_comm (s := (univ : Finset (Fin d)).powerset)]
      refine sum_congr rfl fun π _ => ?_
      rw [prod_add,mul_sum]
      exact sum_congr rfl fun S _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [sum_eq_single ∅]
      · simp only [A,B,prod_empty,mul_one,sdiff_empty]
        exact congrArg₂ (· * ·) (alt_sum _ a).symm (second_shift hr hs b)
      · intro S _ hn
        rw [show (∑ π, A S π) = 0 from first_shift hr S (nonempty_iff_ne_empty.mpr hn) a,
          zero_mul]
      · simp


def layer (x : Fin r ⊕ Fin s → K) (y : Fin m ⊕ Fin d → K)
    (σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d)) (i : Fin r ⊕ Fin s) : K :=
  x i * y (σ i)

def score (x : Fin r ⊕ Fin s → K) (y : Fin m ⊕ Fin d → K)
    (σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d)) : K :=
  mult x σ * alt (fun i => i.val) (fun i => layer x y σ (.inl i)) *
    alt (second r d) (fun j => layer x y σ (.inr j))

omit [CharP K 2] in
/-- The order of rows can change within each layer. -/
theorem regroup (π : Equiv.Perm (Fin r)) (ρ : Equiv.Perm (Fin s))
    (x : Fin r ⊕ Fin s → K) (y : Fin m ⊕ Fin d → K)
    (σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d)) :
    mult x σ * term (fun i => i.val) (fun i => layer x y σ (.inl i)) π *
      term (second r d) (fun j => layer x y σ (.inr j)) ρ =
    (term (fun i => i.val) (fun i => x (.inl i)) π *
      term (second r d) (fun j => x (.inr j)) ρ) *
      (mult (fun i => x (Equiv.sumCongr π ρ i)) ((Equiv.sumCongr π ρ).trans σ) *
        ∏ i, y (σ (Equiv.sumCongr π ρ i)) ^ degree r s d i) := by
  have hm : mult (fun i => x (Equiv.sumCongr π ρ i)) ((Equiv.sumCongr π ρ).trans σ) =
      mult x σ := (Equiv.sumCongr π ρ).prod_comp fun i => factor (x i) (σ i)
  rw [hm, Fintype.prod_sum_type]
  simp only [term, layer,mul_pow,prod_mul_distrib,Equiv.sumCongr_apply,Sum.map_inl,
    Sum.map_inr,degree,Sum.elim_inl,Sum.elim_inr]
  ac_rfl

theorem evaluated (hr : d < r) (hs : d ≤ s) (he : r+s = m+d)
    (x : Fin r ⊕ Fin s → K) (y : Fin m ⊕ Fin d → K) :
    (∑ σ, score x y σ) =
    (alt (fun i => i.val) (fun i => y (.inl i)) *
      alt (fun i => r-d-1+i.val) (fun i => y (.inr i))) *
    (alt (fun i => i.val) (fun i => x (.inl i)) *
      alt (fun i => r-d+i.val) (fun i => x (.inr i))) := by
  let a := fun i => x (.inl i)
  let b := fun i => x (.inr i)
  let c := fun j => y (.inl j)
  let f := fun j => y (.inr j)
  rw [← row_sum hr hs a b]
  conv_lhs =>
    simp only [score,alt_sum,mul_sum,sum_mul]
    rw [sum_comm]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  let p := Equiv.sumCongr π ρ
  let z := fun i => x (p i)
  let W := term (fun i => i.val) a π * term (second r d) b ρ
  have cy : Sum.elim c f = y := by funext i; cases i <;> rfl
  have cc := column_sum hr hs he z c f
  rw [cy] at cc
  calc
    _ = W * ∑ τ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d),
            mult z τ * ∏ i, y (τ i) ^ degree r s d i := by
      rw [mul_sum]
      apply Fintype.sum_equiv (Equiv.equivCongr p.symm (Equiv.refl _))
      intro σ
      exact regroup π ρ x y σ
    _ = _ := by
      rw [cc]
      exact mul_left_comm _ _ _


/-- Equal sets of values give equal alternants in characteristic two. -/
theorem alt_image (a : Fin r → ℕ) {x z : Fin r → K} (hx : Function.Injective x)
    (he : univ.image z = univ.image x) : alt a z = alt a x := by
  have hh (i : Fin r) : ∃ j, x j = z i := by
    have hm : z i ∈ univ.image z := mem_image_of_mem z (mem_univ i)
    rw [he] at hm
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose p hp using hh
  have sur : Function.Surjective p := by
    intro i
    have hm : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    rw [← he] at hm
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hx ((hp j).trans hj)⟩
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨sur,rfl⟩)
  rw [alt_sum,alt_sum]
  apply Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) e)
  intro π
  exact prod_congr rfl fun i _ => congrArg (· ^ a i) (hp (π i)).symm

section Switch

variable {V : Type} (u : Fin s ↪ Fin r)

/-- A set of doubled rows is closed if the primary and secondary copies
give the same output set. -/
def closed (v : Fin r ⊕ Fin s → V) (S : Finset (Fin s)) : Prop :=
  S.image (fun i => v (.inl (u i))) = S.image (fun i => v (.inr i))

noncomputable def core (v : Fin r ⊕ Fin s → V) : Finset (Fin s) :=
  univ.filter fun i => ∃ S : Finset (Fin s), i ∈ S ∧ closed u v S

theorem sub_core {v : Fin r ⊕ Fin s → V} {S : Finset (Fin s)} (h : closed u v S) :
    S ⊆ core u v :=
  fun i hi => mem_filter.mpr ⟨mem_univ i,S,hi,h⟩

theorem core_closed (v : Fin r ⊕ Fin s → V) : closed u v (core u v) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨S,hiS,hs⟩ := (mem_filter.mp hi).2
    have hm := mem_image_of_mem (fun j => v (.inl (u j))) hiS
    rw [show S.image (fun j => v (.inl (u j))) = _ from hs] at hm
    exact image_mono _ (sub_core u hs) hm
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨S,hiS,hs⟩ := (mem_filter.mp hi).2
    have hm := mem_image_of_mem (fun j => v (.inr j)) hiS
    rw [← show _ = S.image (fun j => v (.inr j)) from hs] at hm
    exact image_mono _ (sub_core u hs) hm

theorem union_closed {v : Fin r ⊕ Fin s → V} {S T : Finset (Fin s)}
    (hs : closed u v S) (ht : closed u v T) : closed u v (S ∪ T) := by
  unfold closed at *
  rw [image_union,image_union,hs,ht]

noncomputable def move (S : Finset (Fin s)) : Fin r ⊕ Fin s → Fin r ⊕ Fin s
  | .inl j => if h : ∃ i ∈ S, u i = j then .inr h.choose else .inl j
  | .inr i => if i ∈ S then .inl (u i) else .inr i

theorem move_first {S : Finset (Fin s)} {i} (h : i ∈ S) :
    move u S (.inl (u i)) = .inr i := by
  let e : ∃ j ∈ S, u j = u i := ⟨i,h,rfl⟩
  rw [move,dif_pos e,u.injective e.choose_spec.2]

theorem move_fixed {S : Finset (Fin s)} {j} (h : j ∉ S.image u) :
    move u S (.inl j) = .inl j := by
  rw [move,dif_neg (mt mem_image.mpr h)]

theorem move_pair (S : Finset (Fin s)) (i) :
    move u S (.inl (u i)) = if i ∈ S then .inr i else .inl (u i) := by
  split_ifs with h
  · exact move_first u h
  · apply move_fixed
    simpa [u.injective.eq_iff] using h

noncomputable def flip (S : Finset (Fin s)) : Equiv.Perm (Fin r ⊕ Fin s) :=
  Function.Involutive.toPerm (move u S) (by
    rintro (j | i)
    · by_cases h : j ∈ S.image u
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        rw [move_first u hi,move,if_pos hi]
      · rw [move_fixed u h,move_fixed u h]
    · by_cases h : i ∈ S
      · rw [move,if_pos h,move_first u h]
      · rw [move,if_neg h,move,if_neg h])

theorem flip_apply (S : Finset (Fin s)) (i) : flip u S i = move u S i := rfl

theorem twice (S : Finset (Fin s)) (i) : flip u S (flip u S i) = i :=
  (flip u S).symm_apply_apply i

theorem same_image {I : Type} [DecidableEq I] {S T : Finset I} (hst : S ⊆ T)
    {w z : I → V} (he : S.image w = S.image z) (ho : ∀ i ∉ S, w i = z i) :
    T.image w = T.image z := by
  have ht : T = S ∪ (T \ S) := (union_sdiff_of_subset hst).symm
  have hk : (T \ S).image w = (T \ S).image z :=
    image_congr fun i hi => ho i (mem_sdiff.mp hi).2
  rw [ht, image_union, image_union, he, hk]

theorem first_image {S T : Finset (Fin s)} {v : Fin r ⊕ Fin s → V}
    (h : closed u v S) (hst : S ⊆ T) :
    T.image (fun i => (v ∘ flip u S) (.inl (u i))) =
      T.image (fun i => v (.inl (u i))) := by
  apply same_image hst
  · refine Eq.trans ?_ (show S.image (fun i => v (.inr i)) = _ from Eq.symm h)
    exact image_congr fun i hi => by rw [Function.comp_apply,flip_apply,move_first u hi]
  · intro i hi
    rw [Function.comp_apply,flip_apply,move_pair,if_neg hi]

theorem second_image {S T : Finset (Fin s)} {v : Fin r ⊕ Fin s → V}
    (h : closed u v S) (hst : S ⊆ T) :
    T.image (fun i => (v ∘ flip u S) (.inr i)) = T.image (fun i => v (.inr i)) := by
  apply same_image hst
  · refine Eq.trans ?_ (show S.image (fun i => v (.inl (u i))) = _ from h)
    exact image_congr fun i hi => by
      rw [Function.comp_apply,flip_apply,move,if_pos (show i ∈ S from hi)]
  · intro i hi
    rw [Function.comp_apply,flip_apply,move,if_neg hi]

theorem all_first {S : Finset (Fin s)} {v : Fin r ⊕ Fin s → V} (h : closed u v S) :
    univ.image (fun i => (v ∘ flip u S) (.inl i)) =
      univ.image (fun i => v (.inl i)) := by
  apply same_image (subset_univ (S.image u))
  · rw [image_image,image_image]
    exact first_image u h (Subset.refl _)
  · intro j hj
    rw [Function.comp_apply,flip_apply,move_fixed u hj]

theorem switch_iff {S T : Finset (Fin s)} {v : Fin r ⊕ Fin s → V}
    (h : closed u v S) (hst : S ⊆ T) :
    closed u (v ∘ flip u S) T ↔ closed u v T := by
  unfold closed
  rw [first_image u h hst,second_image u h hst]

theorem switch_core (v : Fin r ⊕ Fin s → V) :
    core u (v ∘ flip u (core u v)) = core u v := by
  let S := core u v
  let w := v ∘ flip u S
  have hc : closed u v S := core_closed u v
  have hc' : closed u w S := (switch_iff u hc (Subset.refl _)).mpr hc
  have sub : S ⊆ core u w := sub_core u hc'
  have hu : closed u v (core u w) := (switch_iff u hc sub).mp (core_closed u w)
  exact Subset.antisymm (sub_core u hu) sub

theorem flip_const {x : Fin r ⊕ Fin s → V}
    (hx : ∀ i, x (.inl (u i)) = x (.inr i)) (S) (i) :
    x (flip u S i) = x i := by
  rw [flip_apply]
  rcases i with j | j
  · by_cases h : j ∈ S.image u
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [move_first u hi,hx]
    · rw [move_fixed u h]
  · rw [move]
    split <;> simp only [hx]

end Switch

omit [CharP K 2] in
theorem inj_layers {x : Fin r ⊕ Fin s → K} {y : Fin m ⊕ Fin d → K}
    {σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d)} (h : score x y σ ≠ 0) :
    Function.Injective (fun i => layer x y σ (.inl i)) ∧
    Function.Injective (fun j => layer x y σ (.inr j)) := by
  unfold score at h
  exact ⟨no_duplicate _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    no_duplicate _ _ (right_ne_zero_of_mul h)⟩

theorem score_flip (u : Fin s ↪ Fin r) (x : Fin r ⊕ Fin s → K)
    (hx : ∀ i, x (.inl (u i)) = x (.inr i)) (y : Fin m ⊕ Fin d → K)
    (σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d))
    (h : score x y σ ≠ 0) {S} (hc : closed u (layer x y σ) S) :
    score x y ((flip u S).trans σ) = score x y σ := by
  have eq : layer x y ((flip u S).trans σ) = layer x y σ ∘ flip u S := by
    funext i
    simp only [Function.comp_apply,layer,Equiv.trans_apply,flip_const u hx]
  have hm : mult x ((flip u S).trans σ) = mult x σ := by
    unfold mult
    rw [← Equiv.prod_comp (flip u S) (fun i => factor (x i) (σ i))]
    simp only [Equiv.trans_apply, flip_const u hx]
  obtain ⟨ha,hb⟩ := inj_layers h
  unfold score
  rw [eq,hm,alt_image _ ha (all_first u hc),alt_image _ hb (second_image u hc (subset_univ _))]


/-- The nonzero determinant sum has a nonzero summand with no closed
set of paired rows. We switch every such row, preserving the two entire
output sets and the extra-column factors. -/
theorem open_assignment (hr : d < r) (hs : d ≤ s) (he : r+s = m+d)
    (u : Fin s ↪ Fin r) (x : Fin r ⊕ Fin s → K) (y : Fin m ⊕ Fin d → K)
    (hx : ∀ i, x (.inl (u i)) = x (.inr i)) (xn : ∀ i, x i ≠ 0) (yn : ∀ i, y i ≠ 0)
    (xi : Function.Injective (fun i => x (.inl i)))
    (yi : Function.Injective (fun i => y (.inl i)))
    (yj : Function.Injective (fun i => y (.inr i))) :
    ∃ σ, score x y σ ≠ 0 ∧ core u (layer x y σ) = ∅ := by
  have xj : Function.Injective (fun j => x (.inr j)) := by
    intro i j h
    apply u.injective
    apply xi
    simpa only [hx] using h
  have nv : ∑ σ, score x y σ ≠ 0 := by
    rw [evaluated hr hs he]
    have vm {n} {v : Fin n → K} (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) :
        alt (fun i => i.val) v ≠ 0 := by simpa using alt_nz 0 hi hn
    exact mul_ne_zero
      (mul_ne_zero (vm yi fun i => yn _) (alt_nz _ yj fun i => yn _))
      (mul_ne_zero (vm xi fun i => xn _) (alt_nz _ xj fun i => xn _))
  by_contra! h
  apply nv
  let T := univ.filter (fun σ => score x y σ ≠ 0)
  rw [← sum_subset (subset_univ T) (by
    intro σ _ hn
    by_contra hz
    exact hn (mem_filter.mpr ⟨mem_univ _, hz⟩))]
  let S := fun σ => core u (layer x y σ)
  let sw := fun σ => (flip u (S σ)).trans σ
  have eq (σ) (hσ : σ ∈ T) : score x y (sw σ) = score x y σ :=
    score_flip u x hx y σ (mem_filter.mp hσ).2 (core_closed u _)
  have st (σ) : S (sw σ) = S σ := by
    have hh : layer x y (sw σ) = layer x y σ ∘ flip u (S σ) := by
      funext i
      simp only [sw,layer,Function.comp_apply, Equiv.trans_apply,flip_const u hx]
    exact (congrArg (core u) hh).trans (switch_core u _)
  apply sum_involution (fun σ _ => sw σ)
  · intro σ hσ
    rw [eq σ hσ, CharTwo.add_self_eq_zero]
  · intro σ hσ _ e
    obtain ⟨i,hi⟩ := h σ (mem_filter.mp hσ).2
    have hh : flip u (S σ) (.inr i) = .inr i :=
      σ.injective (DFunLike.congr_fun e (.inr i))
    rw [flip_apply,move,if_pos (show i ∈ S σ from hi)] at hh
    contradiction
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,(eq σ hσ).symm ▸ (mem_filter.mp hσ).2⟩
  · intro σ hσ
    ext i
    change σ (flip u (S σ) (flip u (S (sw σ)) i)) = σ i
    rw [st,twice]


section Lift

variable {V W : Type}

/-- If there is no closed set, every nonempty set has a primary value
not hit by the corresponding secondary values. -/
theorem find_free (u : Fin s ↪ Fin r) (v : Fin r ⊕ Fin s → V)
    (hv : Function.Injective (fun i => v (.inl i)))
    (hne : core u v = ∅) (S : Finset (Fin s)) (hs : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, v (.inl (u i)) ≠ v (.inr j) := by
  by_contra! h
  have hc : closed u v S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,hij⟩ := h i hi
      exact mem_image.mpr ⟨j,hj,hij.symm⟩
    · exact card_image_le.trans (card_image_of_injective S (hv.comp u.injective)).ge
  have sub := sub_core u hc
  rw [hne] at sub
  exact hs.ne_empty (subset_empty.mp sub)

/-- Fix collisions between different layers by choosing which member of
each pair of equal projected rows is used first. -/
theorem lift_pairs (u : Fin s ↪ Fin r) (x v : Fin r ⊕ Fin s → V)
    (hx : ∀ i, x (.inl (u i)) = x (.inr i)) (hv : Function.Injective (fun i => v (.inl i)))
    (hne : core u v = ∅) (out : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → W)
    (hcol : ∀ i, Function.Injective (fun j => out j i))
    (p : W → V) (hp : ∀ i j, x j = x i → p (out j i) = v i)
    (S : Finset (Fin s)) :
    ∃ τ : Equiv.Perm (Fin r ⊕ Fin s), (∀ i, x (τ i) = x i) ∧
      ∀ j ∈ S, ∀ k, out (τ (.inr j)) (.inr j) ≠ out (τ (.inl k)) (.inl k) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨Equiv.refl _,fun _ => rfl,by simp [h]⟩
    obtain ⟨i,hi,free⟩ := find_free u v hv hne S h
    obtain ⟨τ,ht,good⟩ := ih (S.erase i) (erase_ssubset hi)
    by_cases ok : ∀ k, out (τ (.inr i)) (.inr i) ≠ out (τ (.inl k)) (.inl k)
    · refine ⟨τ,ht,?_⟩
      intro j hj
      by_cases ji : j = i
      · exact ji.symm ▸ ok
      · exact good j (mem_erase.mpr ⟨ji,hj⟩)
    push Not at ok
    obtain ⟨k,hk⟩ := ok
    let sw := Equiv.swap (Sum.inl (u i)) (Sum.inr i)
    let τ' := sw.trans τ
    have ht' (z) : x (τ' z) = x z := by
      change x (τ (sw z)) = x z
      rw [ht]
      by_cases hz : z = .inl (u i)
      · subst z; simp [sw,hx]
      by_cases hz' : z = .inr i
      · subst z; simp [sw,hx]
      rw [show sw z = z from Equiv.swap_apply_of_ne_of_ne hz hz']
    refine ⟨τ',ht',?_⟩
    intro j hj k' he
    have hev : v (.inr j) = v (.inl k') :=
      (hp _ _ (ht' _)).symm.trans ((congrArg p he).trans (hp _ _ (ht' _)))
    have ne : k' ≠ u i := fun h => free j hj (h ▸ hev.symm)
    have fixed : τ' (.inl k') = τ (.inl k') := by
      change τ (sw (.inl k')) = _
      rw [show sw (.inl k') = .inl k' from
        Equiv.swap_apply_of_ne_of_ne (by simpa) (by simp)]
    rw [fixed] at he
    by_cases hj' : j = i
    · subst j
      have hk' : v (.inr i) = v (.inl k) :=
        (hp _ _ (ht _)).symm.trans ((congrArg p hk).trans (hp _ _ (ht _)))
      have eq : k' = k := hv (hev.symm.trans hk')
      subst k'
      have h := τ.injective ((hcol (.inr i)) (a₁ := τ (sw (.inr i))) (a₂ := τ (.inr i))
        (he.trans hk.symm))
      simp [sw] at h
    · have hfix : τ' (.inr j) = τ (.inr j) := by
        change τ (sw (.inr j)) = _
        rw [show sw (.inr j) = .inr j from
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]
      rw [hfix] at he
      exact good j (mem_erase.mpr ⟨hj',hj⟩) k' he

theorem lift_all (u : Fin s ↪ Fin r) (x v : Fin r ⊕ Fin s → V)
    (hx : ∀ i, x (.inl (u i)) = x (.inr i)) (hv : Function.Injective (fun i => v (.inl i)))
    (hw : Function.Injective (fun j => v (.inr j)))
    (hne : core u v = ∅) (out : (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → W)
    (hcol : ∀ i, Function.Injective (fun j => out j i))
    (p : W → V) (hp : ∀ i j, x j = x i → p (out j i) = v i) :
    ∃ τ : Equiv.Perm (Fin r ⊕ Fin s), Function.Injective (fun i => out (τ i) i) := by
  obtain ⟨τ,ht,hg⟩ := lift_pairs u x v hx hv hne out hcol p hp univ
  refine ⟨τ,?_⟩
  have he {i j} (h : out (τ i) i = out (τ j) j) : v i = v j :=
    (hp _ _ (ht _)).symm.trans ((congrArg p h).trans (hp _ _ (ht _)))
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hv (he h))
  · exact (hg j (mem_univ _) i h.symm).elim
  · exact (hg i (mem_univ _) j h).elim
  · exact congrArg Sum.inr (hw (he h))

end Lift

variable {F : Type} [Field F]

/-- Row and column lists, each in two injective layers under their map to
a field of characteristic two. Only the row side needs an explicit
identification of the repeated elements with their first copies. -/
theorem match_arrays (π : F → K)
    (hm : ∀ a b, π (a*b) = π a * π b) (hr : d < r) (hs : d ≤ s) (he : r+s = m+d)
    (u : Fin s ↪ Fin r) (a : Fin r ⊕ Fin s → F) (b : Fin m ⊕ Fin d → F)
    (ha : Function.Injective a) (hb : ∀ j, b j ≠ 0)
    (hx : ∀ i, π (a (.inl (u i))) = π (a (.inr i)))
    (xn : ∀ i, π (a i) ≠ 0) (yn : ∀ j, π (b j) ≠ 0)
    (xi : Function.Injective (fun i => π (a (.inl i))))
    (yi : Function.Injective (fun i => π (b (.inl i))))
    (yj : Function.Injective (fun i => π (b (.inr i)))) :
    ∃ σ : (Fin r ⊕ Fin s) ≃ (Fin m ⊕ Fin d), Function.Injective (fun i => a i * b (σ i)) := by
  let x := π ∘ a
  let y := π ∘ b
  obtain ⟨σ,hw,hc⟩ := open_assignment hr hs he u x y hx xn yn xi yi yj
  obtain ⟨h0,h1⟩ := inj_layers hw
  obtain ⟨τ,ht⟩ := lift_all u x (layer x y σ) hx h0 h1 hc (fun i j => a i * b (σ j))
    (fun j _ _ h => ha (mul_right_cancel₀ (hb (σ j)) h)) π
    (by intro i j h; change π (a j) = π (a i) at h; rw [hm,h]; rfl)
  refine ⟨τ.symm.trans σ,?_⟩
  intro i j h
  apply τ.symm.injective
  apply ht
  simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using h


omit [Field K] [CharP K 2] in
/-- Index the elements of a finite set by one copy of each projected
value and an injective list of the possible second copies. -/
theorem two_lists (π : F → K) (hp : ∀ a b, π a = π b → a = b ∨ a = -b)
    (A : Finset F) :
    ∃ (a : (Fin (A.image π).card ⊕ Fin (A.card - (A.image π).card)) → F),
      Function.Injective a ∧ (∀ i, a i ∈ A) ∧ (∀ x ∈ A, ∃ i, a i = x) ∧
      Function.Injective (fun i => π (a (.inl i))) ∧
      Function.Injective (fun i => π (a (.inr i))) ∧
      ∀ j, ∃ i, π (a (.inl i)) = π (a (.inr j)) := by
  let R := A.image π
  have rep (c : R) : ∃ a ∈ A, π a = c.val := mem_image.mp c.property
  choose f hf he using rep
  let g (i : Fin R.card) := f (R.equivFin.symm i)
  have gin (i) : g i ∈ A := hf _
  have gval (i) : π (g i) = (R.equivFin.symm i).val := he _
  have gi : Function.Injective (fun i => π (g i)) := by
    intro i j h
    exact R.equivFin.symm.injective (Subtype.ext ((gval i).symm.trans (h.trans (gval j))))
  have gi' : Function.Injective g := fun i j h => gi (congrArg π h)
  let U := univ.image g
  have gu (i) : g i ∈ U := mem_image_of_mem g (mem_univ i)
  have us : U ⊆ A := image_subset_iff.mpr fun i _ => gin i
  have uc : U.card = R.card := by simp [U,card_image_of_injective _ gi']
  have wc : (A \ U).card = A.card - R.card := by rw [card_sdiff_of_subset us,uc]
  let e := (equivFinOfCardEq wc).symm
  let h (j : Fin (A.card - R.card)) := (e j).val
  have hin (j) : h j ∈ A \ U := (e j).property
  have gn (i j) : g i ≠ h j := fun z => (mem_sdiff.mp (hin j)).2 (z ▸ gu i)
  have cover (x) (hx : x ∈ A) : ∃ i, π (g i) = π x := by
    let c : R := ⟨π x, mem_image_of_mem π hx⟩
    exact ⟨R.equivFin c, by rw [gval, Equiv.symm_apply_apply]⟩
  have pair (j) : ∃ i, π (g i) = π (h j) := cover _ (mem_sdiff.mp (hin j)).1
  have hi : Function.Injective h := fun _ _ he => e.injective (Subtype.ext he)
  have hj : Function.Injective (fun j => π (h j)) := by
    intro j k eq
    obtain ⟨i,he⟩ := pair j
    have e1 := (hp _ _ he).resolve_left (gn i j)
    have e2 := (hp _ _ (he.trans eq)).resolve_left (gn i k)
    exact hi (neg_injective (e1.symm.trans e2))
  refine ⟨Sum.elim g h,?_,?_,?_,gi,hj,pair⟩
  · rintro (i | j) (i' | j') eq
    · exact congrArg Sum.inl (gi' eq)
    · exact (gn i j' eq).elim
    · exact (gn i' j eq.symm).elim
    · exact congrArg Sum.inr (hi eq)
  · rintro (i | j)
    · exact gin i
    · exact (mem_sdiff.mp (hin j)).1
  · intro x hx
    by_cases h : x ∈ U
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨.inl i,hi⟩
    · obtain ⟨j,hj⟩ := e.surjective ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
      exact ⟨.inr j,congrArg Subtype.val hj⟩

/-- The matching theorem before specializing the quotient map. -/
theorem match_sets (π : F → K) (hm : ∀ a b, π (a*b) = π a * π b)
    (hn : ∀ a, a ≠ 0 → π a ≠ 0) (hp : ∀ a b, π a = π b → a = b ∨ a = -b)
    (A B : Finset F) (ha : 0 ∉ A) (hb : 0 ∉ B) (hc : A.card = B.card)
    (hs : (A.image π).card ≤ (B.image π).card) (hl : B.card < 2*(B.image π).card) :
    ∃ b : F → F, (∀ a ∈ A, b a ∈ B) ∧ Set.InjOn b A ∧ Set.InjOn (fun a => a * b a) A := by
  obtain ⟨a,ai,am,ac,xi,xj,hx⟩ := two_lists π hp A
  obtain ⟨b,bi,bm,_,yi,yj,_⟩ := two_lists π hp B
  choose t ht using hx
  have ti : Function.Injective t := by
    intro i j h
    apply xj
    dsimp only
    rw [← ht,← ht,h]
  let u := Function.Embedding.mk t ti
  have cc := Fintype.card_le_of_injective t ti
  simp only [Fintype.card_fin] at cc
  have ale : (A.image π).card ≤ A.card := card_image_le
  have ble : (B.image π).card ≤ B.card := card_image_le
  have bn (i) : b i ≠ 0 := fun h => hb (h ▸ bm i)
  have an (i) : a i ≠ 0 := fun h => ha (h ▸ am i)
  obtain ⟨σ,hσ⟩ := match_arrays π hm
    (r := (A.image π).card) (s := A.card - (A.image π).card)
    (m := (B.image π).card) (d := B.card - (B.image π).card)
    (by omega) (by omega) (by omega) u a b ai bn ht
    (fun i => hn _ (an i)) (fun i => hn _ (bn i)) xi yi yj
  choose f hf using ac
  let e (x : F) := if h : x ∈ A then b (σ (f x h)) else 0
  have ev (x) (h : x ∈ A) : e x = b (σ (f x h)) := dif_pos h
  refine ⟨e,fun x h => by rw [ev x h]; apply bm,?_,?_⟩
  · intro x hx y hy he
    rw [ev x hx,ev y hy] at he
    exact (hf x hx).symm.trans ((congrArg a (σ.injective (bi he))).trans (hf y hy))
  · intro x hx y hy he
    have hh : f x hx = f y hy := by
      apply hσ
      simpa only [hf,ev x hx,ev y hy] using he
    exact (hf x hx).symm.trans ((congrArg a hh).trans (hf y hy))


/-- Realize the quotient by signs as roots of unity in characteristic two. -/
theorem sign_map [Finite F] {M : ℕ} (hc : Nat.card Fˣ = 2*M) (ho : M % 2 = 1) :
    ∃ π : F → AlgebraicClosure (ZMod 2),
      (∀ a b, π (a*b) = π a * π b) ∧ (∀ a, a ≠ 0 → π a ≠ 0) ∧
      ∀ a b, π a = π b ↔ a^2 = b^2 := by
  let _ : NeZero (M : ZMod 2) := ⟨by rw [Ne,CharP.cast_eq_zero_iff (ZMod 2) 2]; omega⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod 2)) M
  have wn := hw.ne_zero (by omega)
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  let g : F := u
  have go : orderOf g = 2*M :=
    orderOf_units.trans ((orderOf_eq_card_of_forall_mem_zpowers hu).trans hc)
  have gn : g ≠ 0 := u.ne_zero
  have poweq {L : Type} [Field L] {z : L} (hz : z ≠ 0) {i j : ℕ} :
      z^i = z^j ↔ i ≡ j [MOD orderOf z] := by
    let a := Units.mk0 z hz
    change (a : L)^i = (a : L)^j ↔ i ≡ j [MOD orderOf (a : L)]
    rw [orderOf_units,← pow_eq_pow_iff_modEq]
    exact ⟨fun h => Units.ext (by simpa using h), fun h => by simpa using congrArg Units.val h⟩
  have gen (x : F) : ∃ t : ℕ, x ≠ 0 → g^t = x := by
    by_cases h : x = 0
    · exact ⟨0,fun h' => (h' h).elim⟩
    have hm := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 x h))
    obtain ⟨t,ht⟩ := (Submonoid.mem_powers_iff _ _).mp hm
    exact ⟨t,fun _ => by simpa [g] using congrArg Units.val ht⟩
  choose t ht using gen
  let π := fun x => if x = 0 then 0 else w^t x
  have p0 : π 0 = 0 := if_pos rfl
  have pn (x) (hx : x ≠ 0) : π x ≠ 0 := by
    rw [show π x = w^t x from if_neg hx]
    exact pow_ne_zero _ wn
  refine ⟨π,?_,pn,?_⟩
  · intro x y
    by_cases hx : x = 0
    · rw [hx,zero_mul,p0,zero_mul]
    by_cases hy : y = 0
    · rw [hy,mul_zero,p0,mul_zero]
    have hxy := mul_ne_zero hx hy
    simp only [π,if_neg hx,if_neg hy,if_neg hxy,← pow_add,poweq wn,
      ← hw.eq_orderOf]
    have hh : g ^ t (x*y) = g ^ (t x + t y) := by
      rw [ht _ hxy,pow_add,ht _ hx,ht _ hy]
    exact ((poweq gn).mp hh).of_dvd (show M ∣ orderOf g by rw [go]; exact dvd_mul_left M 2)
  · intro x y
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · simp [hy]
      simp [p0,Ne.symm (pn y hy),Ne.symm (pow_ne_zero 2 hy)]
    by_cases hy : y = 0
    · subst y
      simp [p0,pn x hx,hx]
    have ax : x^2 = g^(2*t x) := by rw [mul_comm,pow_mul,ht x hx]
    have ay : y^2 = g^(2*t y) := by rw [mul_comm,pow_mul,ht y hy]
    simp only [π,if_neg hx,if_neg hy,ax,ay,poweq wn,poweq gn,← hw.eq_orderOf,go]
    exact ⟨Nat.ModEq.mul_left' 2, Nat.ModEq.mul_left_cancel' (show (2:ℕ) ≠ 0 by decide)⟩


omit [Field K] [CharP K 2] in
theorem capacity (π : F → K) (hp : ∀ a b, π a = π b → a = b ∨ a = -b)
    (A : Finset F) : A.card ≤ 2*(A.image π).card := by
  obtain ⟨a,_,_,_,_,hj,hx⟩ := two_lists π hp A
  choose t ht using hx
  have ti : Function.Injective t := by
    intro i j h
    apply hj
    dsimp only
    rw [← ht,← ht,h]
  have cc := Fintype.card_le_of_injective t ti
  simp only [Fintype.card_fin] at cc
  omega

theorem reverse_match {A B : Finset F} (hc : A.card = B.card)
    (h : ∃ f : F → F, (∀ a ∈ B, f a ∈ A) ∧ Set.InjOn f B ∧ Set.InjOn (fun a => a * f a) B) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨b,hb,bi,bp⟩ := h
  have he : B.image b = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hb) ?_
    rw [hc, card_image_of_injOn bi]
  have hm (x : F) (hx : x ∈ A) : ∃ t ∈ B, b t = x := by
    apply mem_image.mp
    rwa [he]
  choose t ht hv using hm
  let f (x) := if h : x ∈ A then t x h else 0
  have ft (x) (hx : x ∈ A) : f x ∈ B := by rw [show f x = _ from dif_pos hx]; apply ht
  have bf (x) (hx : x ∈ A) : b (f x) = x := by simp [f,hx,hv]
  have fi : Set.InjOn f A :=
    fun x hx y hy h => (bf x hx).symm.trans ((congrArg b h).trans (bf y hy))
  refine ⟨f,ft,fi,?_⟩
  intro x hx y hy he
  apply fi hx hy
  apply bp (ft x hx) (ft y hy)
  dsimp only
  rw [bf x hx,bf y hy,mul_comm (f x),mul_comm (f y)]
  exact he

/-- Snevily's matching property for subsets of finite fields whose unit
group has twice odd order, provided at least one set is not sign invariant. -/
theorem signed_sets [Finite F] {M : ℕ} (hm : Nat.card Fˣ = 2*M) (ho : M % 2 = 1)
    (A B : Finset F) (ha : 0 ∉ A) (hb : 0 ∉ B) (hc : A.card = B.card)
    (hs : (∃ x ∈ A, -x ∉ A) ∨ ∃ x ∈ B, -x ∉ B) :
    ∃ f : F → F, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧ Set.InjOn (fun a => a * f a) A := by
  obtain ⟨π,mul,nz,eq⟩ := sign_map hm ho
  have hp (a b) (h : π a = π b) := eq_or_eq_neg_of_sq_eq_sq a b ((eq a b).mp h)
  have strict (S : Finset F) (hn : ∃ x ∈ S, -x ∉ S) : S.card < 2*(S.image π).card := by
    obtain ⟨x,hx,hn⟩ := hn
    have hh := capacity π hp (insert (-x) S)
    have hneg : π (-x) = π x := (eq _ _).mpr (neg_sq _)
    rw [card_insert_of_notMem hn, image_insert,hneg,insert_eq_of_mem (mem_image_of_mem π hx)] at hh
    omega
  rcases le_total (A.image π).card (B.image π).card with h | h
  · apply match_sets π mul nz hp A B ha hb hc h
    rcases hs with s | s
    · have := strict A s; omega
    exact strict B s
  apply reverse_match hc
  apply match_sets π mul nz hp B A hb ha hc.symm h
  rcases hs with s | s
  · exact strict A s
  have := strict B s
  omega


/-- Take one of the original exponents right down to 1 without its
negative. All other exponents may be arranged arbitrarily. -/
theorem signed_exponents (p : ℕ) (hp : Nat.Prime p) (h3 : p%4 = 3)
    (E : Finset ℕ) (h1 : 1 ∈ E) (he : ∀ i ∈ E, 1 ≤ i ∧ i+2 ≤ p)
    (S : Finset (ZMod p)) (hc : S.card = E.card) (hs : 0 ∉ S) :
    ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈ E) ∧ Set.InjOn e S ∧
        Set.InjOn (fun x => x * (e x : ZMod p)) S := by
  let _ : Fact p.Prime := ⟨hp⟩
  let B := E.image (fun i : ℕ => (i : ZMod p))
  have va (i) (hi : i ∈ E) : (i : ZMod p).val = i :=
    ZMod.val_natCast_of_lt (by have := he i hi; omega)
  have hc' : S.card = B.card := by
    unfold B
    rw [card_image_of_injOn, hc]
    intro i hi j hj eq
    exact (va i hi).symm.trans ((congrArg ZMod.val eq).trans (va j hj))
  have b1 : 1 ∈ B := by
    apply mem_image.mpr
    exact ⟨1,h1,Nat.cast_one⟩
  have b0 : 0 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have := va i hi
    rw [eq,ZMod.val_zero] at this
    have := he i hi
    omega
  have bn : -(1 : ZMod p) ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have hh := he i hi
    have hcast : ((i+1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,Nat.cast_one,eq,neg_add_cancel]
    have hv := ZMod.val_natCast_of_lt (show i+1 < p by omega)
    rw [hcast,ZMod.val_zero] at hv
    omega
  have hcard : Nat.card (ZMod p)ˣ = 2*(p/2) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units]
    omega
  obtain ⟨b,hb,bi,bp⟩ := signed_sets hcard (by omega) S B hs b0 hc' (Or.inr ⟨1,b1,bn⟩)
  have right (x) (hx : x ∈ S) : (b x).val ∈ E := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (hb x hx)
    rwa [← eq,va i hi]
  refine ⟨fun x => (b x).val, right,?_,?_⟩
  · intro x hx y hy h
    apply bi hx hy
    exact ZMod.val_injective p h
  · intro x hx y hy h
    apply bp hx hy
    simpa only [ZMod.natCast_zmod_val] using h

/-- The first r even and the first s odd positive exponents. -/
theorem mem_low {r s i : ℕ} : i ∈ (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)) ↔
    1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2*r) ∨ (i % 2 = 1 ∧ i ≤ 2*s)) := by
  simp only [mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
  · rintro ⟨h,hh | hh⟩
    · exact .inl ⟨i/2-1, by omega, by omega⟩
    · exact .inr ⟨i/2, by omega, by omega⟩

theorem card_low (r s : ℕ) : (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)).card = r+s := by
  have hd : Disjoint ((range r).image fun i => 2*i+2)
      ((range s).image fun i => 2*i+1) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x, _, he⟩ := mem_image.mp hi
    obtain ⟨y, _, hf⟩ := mem_image.mp hj
    omega
  rw [card_union_of_disjoint hd, card_image_of_injective, card_image_of_injective,
    card_range, card_range] <;> intro i j h <;> dsimp only at h <;> omega

/-- The dense multiplication-table problem for p ≡ 3 (mod 4). -/
theorem three_mod_four : ∀ n k p : ℕ, 8 ≤ n → k ≤ n → Nat.Prime p →
    n+2 ≤ p → p < 2*k → p%4 = 3 →
    ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
      ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈
        (((Finset.range (k-(n+1)/2)).image fun i => 2*i+2) ∪
          ((Finset.range ((n+1)/2)).image fun i => 2*i+1))) ∧
        Set.InjOn e S ∧ Set.InjOn (fun x => x * (e x : ZMod p)) S := by
  intro n k p hn hk hp hnp hpk h3 S hs hnz
  apply signed_exponents p hp h3 _ _ _ S _ hnz
  · rw [mem_low]; omega
  · intro i hi
    have := mem_low.mp hi
    omega
  · rw [hs,card_low]
    omega

end PairedPowers

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R2.H1 := by
  exact PairedPowers.three_mod_four
