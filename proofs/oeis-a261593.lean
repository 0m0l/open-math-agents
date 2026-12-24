import OMAStatements.S_oeis_a261593
import Mathlib
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic
open Bool renaming or_eq_true → 𝓑,and_eq_true → 𝓵
open Finset renaming card_le_card → 𝒸,card_insert_of_notMem → 𝓁,mem_add → 𝓊,mem_image → 𝓍,range → 𝓙,single_le_sum → 𝓢,mem_singleton → 𝓣,toFinset_bitIndices_sum_two_pow → 𝓥,sum_insert → 𝓬,sum_range_succ → 𝓿,mem_product → 𝔀,mem_insert → 𝔇,mem_range → 𝔊,mem_erase → 𝔍,sum_toFinset_bitIndices_two_pow → 𝔜,sum_singleton → 𝔞,sum_sdiff → 𝔟,sum_le_sum → 𝔡,sum_eq_zero → 𝔢,sum_congr → 𝔣,sum_add_distrib → 𝔤,one_lt_card → 𝔥,mem_union_right → 𝔦,mem_union_left → 𝔧,mem_union → 𝔨,mem_sdiff → 𝔩,max'_mem → 𝔪,le_max' → 𝔫,disjoint_left → 𝔬,card_union_of_disjoint → 𝔭,card_singleton → 𝔮,card_sdiff_of_subset → 𝔯,card_image_of_injective → 𝔰,card_erase_of_mem → 𝔱,card → 𝔲
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝓐,antidiagonal → 𝔁
open Function renaming comp_def → 𝓒
open List renaming nodup_cons → 𝒥,sum_cons → 𝒦,map_cons → 𝒩,map_nil → 𝒬,sum_nil → 𝒰,mem_toFinset → 𝒲,toFinset_card_of_nodup → 𝒴,mem_cons → 𝒻,not_mem_nil → 𝒾,finRange → 𝓀,mem_range → 𝓅,all_eq_true → 𝓆,mem_map → 𝓋,mem_flatMap → 𝓏,range → 𝓓,sum_toFinset → 𝓖,map_map → 𝓯,flatMap_cons → 𝓰,mem_iff_get → 𝓳,length_cons → 𝓴,sum_append → 𝓷,map_append → 𝓸,nodup_finRange → 𝔄,length_append → 𝔉,mem_finRange → 𝔎,length_map → 𝔐,perm_cons_erase → 𝔳,pairwise_iff_get → 𝔴,map_get_finRange → 𝔵,length_nil → 𝔶,inj_on_of_nodup_map → 𝔷,flatMap_map → 𝔸,append_assoc → 𝔹
open Nat renaming exists_eq_two_pow_mul_odd → 𝒜,odd_iff → 𝒢,pos_of_ne_zero → 𝒪,pow_le_pow_right → 𝒯,ne_of_gt → 𝒳,mul_le_mul_left → 𝒵,one_lt_pow → 𝒶,mod_eq_of_lt → 𝒷,strong_induction_on → 𝒹,mul_le_mul_right → 𝒽,modEq_zero_iff_dvd → 𝓂,digits_length_le_iff → 𝓇,mod_two_eq_one_iff_testBit_zero → 𝓈,mod_add_div → 𝓉,dvd_prime_pow → 𝓌,mod_lt → 𝓔,mul_pos → 𝓗,prime_two → 𝓘,digits → 𝓛,div_lt_self → 𝓜,digits_def' → 𝓠,add_mod → 𝓦,dvd_add_iff_left → 𝓧,lt_two_pow_self → 𝓩,le_of_dvd → 𝓫,sub_add_cancel → 𝓭,mem_bitIndices → 𝓮,le_of_lt → 𝓱,zero_le → 𝓶,add_lt_add_of_lt_of_le → 𝓼,eq_of_mul_eq_mul_left → 𝓽,add_mul_mod_self_left → 𝓾,pow_lt_pow_right → 𝔂,bitIndices_nodup → 𝔃,digits_base_mul → 𝔈,add_sub_of_le → 𝔏,zero_mod → 𝔑
open Polynomial renaming mem_support_iff → 𝒞,C_mul_X_pow_eq_monomial → 𝒱,monomial → 𝒿,coeff_monomial → 𝓃,eval_eq_sum_range → 𝓎,coeff_add → 𝓚,leadingCoeff_ne_zero → 𝓨,notMem_support_iff → 𝓪,coeff_mul → 𝓹,eval_pow → 𝓺,eval_add → 𝓻,le_natDegree_of_ne_zero → 𝔒,eval_mul → 𝔓,eval_monomial → 𝔔,eval_X → 𝔖,eval_C → 𝔗,X_mul_divX_add → 𝔘
open Set renaming infinite_of_forall_exists_gt → 𝓲


section
/-! Elementary binary-weight lemmas from the A261593 finiteness argument. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem weight_rec {n : ℕ} (hn : 0<n) : s2 n=n%2+s2 (n/2) := by
  unfold s2
  rw [𝓠               (by decide : 1<2) hn,𝒦            ]

theorem weight_zero_iff (n : ℕ) : s2 n=0 ↔ n=0 := by
  constructor
  · intro h
    induction n using 𝒹                       with
    | h n ih =>
      by_contra hn
      have H := weight_rec (𝒪                  hn)
      have hdiv : n/2<n := 𝓜               (𝒪                  hn) (by decide)
      have hz := ih (n/2) hdiv (by omega)
      omega
  · rintro rfl
    decide

private theorem weight_pow_two (e : ℕ) : s2 (2^e)=1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hp : 0<(2:ℕ)^e := by positivity
    rw [pow_succ']
    unfold s2 at ih ⊢
    rw [𝔈                   (by decide : 1<2) hp,𝒦            ,zero_add,ih]

theorem weight_one_iff (n : ℕ) : s2 n=1 ↔ ∃ e : ℕ, n=2^e := by
  constructor
  · intro h
    induction n using 𝒹                       with
    | h n ih =>
      have hn : 0<n := by
        by_contra! H
        obtain rfl : n=0 := by omega
        contradiction
      have Hr := weight_rec hn
      by_cases he : n%2=0
      · obtain ⟨e,hh⟩ := ih (n/2) (𝓜               hn (by decide)) (by omega)
        refine ⟨e+1,?_⟩
        rw [pow_succ]
        omega
      · have hh := (weight_zero_iff (n/2)).mp (by omega)
        exact ⟨0,by omega⟩
  · rintro ⟨e,rfl⟩
    exact weight_pow_two e

theorem weight_mul_one_iff (a b : ℕ) : s2 (a*b)=1 ↔ s2 a=1 ∧ s2 b=1 := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := (weight_one_iff (a*b)).mp h
    have hl : a∣2^e := he ▸ dvd_mul_right a b
    have hr : b∣2^e := he ▸ dvd_mul_left b a
    obtain ⟨u,_,hu⟩ := (𝓌                 𝓘            ).mp hl
    obtain ⟨v,_,hv⟩ := (𝓌                 𝓘            ).mp hr
    exact ⟨(weight_one_iff a).mpr ⟨u,hu⟩,(weight_one_iff b).mpr ⟨v,hv⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,rfl⟩ := (weight_one_iff a).mp ha
    obtain ⟨v,rfl⟩ := (weight_one_iff b).mp hb
    exact (weight_one_iff _).mpr ⟨u+v,(pow_add _ _ _).symm⟩

private theorem four_dvd_pow_of_four_le {e : ℕ} (h : 4≤2^e) : 4∣2^e := by
  cases e with
  | zero => contradiction
  | succ e =>
    cases e with
    | zero => contradiction
    | succ e =>
      refine ⟨2^e,?_⟩
      rw [pow_succ,pow_succ]
      ring

theorem odd_square_weight_two_iff {n : ℕ} (ho : Odd n) : s2 (n^2)=2 ↔ n=3 := by
  constructor
  · intro h
    have hodd : Odd (n^2) := ho.pow
    have hmod := 𝒢.mp           hodd
    have hp : 0<n^2 := by omega
    have H := weight_rec hp
    obtain ⟨e,he⟩ := (weight_one_iff (n^2/2)).mp (by omega)
    have heq : n^2=2^(e+1)+1 := by rw [pow_succ (2:ℕ) e]; omega
    obtain ⟨m,rfl⟩ := ho
    have hprod : (2*m)*(2*m+2)=2^(e+1) := by nlinarith only [heq]
    have hl : 2*m∣2^(e+1) := hprod ▸ dvd_mul_right (2*m) (2*m+2)
    have hr : 2*m+2∣2^(e+1) := hprod ▸ dvd_mul_left (2*m+2) (2*m)
    obtain ⟨u,_,hu⟩ := (𝓌                 𝓘            ).mp hl
    obtain ⟨v,_,hv⟩ := (𝓌                 𝓘            ).mp hr
    have hm : m≠0 := by
      rintro rfl
      have HH : (2:ℕ)^(e+1)>0 := by positivity
      omega
    by_contra hne
    have h4u := four_dvd_pow_of_four_le (show 4≤2^u by omega)
    have h4v := four_dvd_pow_of_four_le (show 4≤2^v by omega)
    rw [←hu] at h4u
    rw [←hv] at h4v
    omega
  · rintro rfl
    decide

end A261593Weight
end

section
/-! A pair satisfying the two-block weight equation generates infinitely many original inputs. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem separated_weight {x y t : ℕ} (hx : x<2^t) :
    s2 (x+2^t*y)=s2 x+s2 y := by
  by_cases hy : y=0
  · simp [hy,s2]
  have hl := (𝓇                        (by decide : 1<2) x).2 hx
  have H := Nat.digits_append_zeroes_append_digits (b:=2) (n:=x) (m:=y)
    (k:=t-(𝓛          2 x).length) (by decide) (𝒪                  hy)
  rw [show (𝓛          2 x).length+(t-(𝓛          2 x).length)=t by omega] at H
  unfold s2
  rw [←H]
  simp

theorem double_weight (x : ℕ) : s2 (2*x)=s2 x := by
  by_cases hx : x=0
  · simp [hx]
  unfold s2
  rw [𝔈                   (by decide : 1<2) (𝒪                  hx),𝒦            ,zero_add]

theorem separated_square {a b t : ℕ} (ha : a^2<2^t) (hc : 2*a*b<2^t) :
    s2 ((a+2^t*b)^2)=s2 (a^2)+s2 (a*b)+s2 (b^2) := by
  rw [show (a+2^t*b)^2=a^2+2^t*(2*a*b+2^t*b^2) by ring]
  rw [separated_weight ha,separated_weight hc,show 2*a*b=2*(a*b) by ring,double_weight]
  omega

theorem pair_implies_infinite {a b k : ℕ} (ha : Odd a) (hb : 0<b)
    (hin : s2 a+s2 b=k) (hout : s2 (a^2)+s2 (a*b)+s2 (b^2)=k) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite := by
  apply 𝓲                               
  intro N
  let q := N+a+a^2+2*a*b
  let t := q+1
  have ht : t<2^t := 𝓩                  
  have h₁ : a<2^t := by dsimp [t,q] at *; omega
  have h₂ : a^2<2^t := by dsimp [t,q] at *; omega
  have h₃ : 2*a*b<2^t := by dsimp [t,q] at *; omega
  have hn : N<2^t := by dsimp [t,q] at *; omega
  have hmul := 𝒵                   (2^t) (show 1≤b by omega)
  refine ⟨a+2^t*b,⟨?_,(separated_weight h₁).trans hin,(separated_square h₂ h₃).trans hout⟩,by omega⟩
  obtain ⟨m,hm⟩ := ha
  refine ⟨m+2^q*b,?_⟩
  rw [hm,show t=q+1 from rfl,pow_succ]
  ring

theorem weight_twelve_infinite : {n : ℕ | Odd n ∧ s2 n=12 ∧ s2 (n^2)=12}.Infinite :=
  pair_implies_infinite (a:=111) (b:=111) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A261593Weight
end

section
/-! Bounds from the unique outer products in binary-square support patterns. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_shift (y e : ℕ) : s2 (2^e*y)=s2 y := by
  have h := separated_weight (x:=0) (t:=e) (y:=y) (by positivity)
  simpa [show s2 0=0 by decide] using h

theorem weight_mul_of_one {x : ℕ} (hx : s2 x=1) (y : ℕ) : s2 (x*y)=s2 y := by
  obtain ⟨e,rfl⟩ := (weight_one_iff x).mp hx
  exact weight_shift y e

private theorem product_weights {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    1 ≤ s2 (x*y) ∧ (s2 (x*y)=1 ↔ s2 x=1 ∧ s2 y=1) ∧
    (s2 x=1 → s2 (x*y)=s2 y) ∧ (s2 y=1 → s2 (x*y)=s2 x) := by
  refine ⟨?_,weight_mul_one_iff x y,fun h => weight_mul_of_one h y,?_⟩
  · have h := (weight_zero_iff (x*y)).1
    have p : 0<x*y := 𝓗           hx hy
    omega
  · intro h
    simpa [mul_comm] using weight_mul_of_one h x

/-- If the six pair sums of three support slopes are distinct, the six square
coefficient weights cannot equal the input sum when it is at most ten. -/
theorem three_distinct_pair_sums_impossible {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (small : s2 a+s2 b+s2 c≤10)
    (heq : s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2)=s2 a+s2 b+s2 c) :
    False := by
  rw [pow_two,pow_two,pow_two] at heq
  obtain ⟨laa,aa,_,_⟩ := product_weights ha ha
  obtain ⟨lab,ab,abl,abr⟩ := product_weights ha hb
  obtain ⟨lac,ac,acl,acr⟩ := product_weights ha hc
  obtain ⟨lbb,bb,_,_⟩ := product_weights hb hb
  obtain ⟨lbc,bc,bcl,bcr⟩ := product_weights hb hc
  obtain ⟨lcc,cc,_,_⟩ := product_weights hc hc
  by_cases A : s2 a=1 <;> by_cases B : s2 b=1 <;> by_cases C : s2 c=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

/-- With four input blocks, t counts the positive output coefficients other
than the four outer products. Their total weight is at least t+6. -/
theorem four_blocks_surplus {a b c d t : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hbudget : s2 (a^2)+s2 (a*b)+s2 (c*d)+s2 (d^2)+t ≤ s2 a+s2 b+s2 c+s2 d) :
    t+6 ≤ s2 a+s2 b+s2 c+s2 d := by
  rw [pow_two,pow_two] at hbudget
  obtain ⟨laa,aa,_,_⟩ := product_weights ha ha
  obtain ⟨lab,ab,abl,_⟩ := product_weights ha hb
  obtain ⟨lcd,cd,_,cdr⟩ := product_weights hc hd
  obtain ⟨ldd,dd,_,_⟩ := product_weights hd hd
  by_cases A : s2 a=1 <;> by_cases D : s2 d=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

end A261593Weight
end

section
/-! Recognition of a power of two among sums of two positive binary blocks. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem odd_weight_one_iff {x : ℕ} (hx : Odd x) : s2 x=1 ↔ x=1 := by
  constructor
  · intro h
    obtain ⟨e,rfl⟩ := (weight_one_iff x).mp h
    cases e with
    | zero => rfl
    | succ e =>
      rw [pow_succ] at hx
      have H := 𝒢.mp           hx
      omega
  · rintro rfl
    decide

private theorem unequal_shifts {u v a b : ℕ} (huv : u<v) (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)≠1 := by
  obtain ⟨t,ht⟩ : ∃ t, v=u+(t+1) := ⟨v-u-1,by omega⟩
  rw [ht,pow_add,show 2^u*a+(2^u*2^(t+1))*b=2^u*(a+2^(t+1)*b) by ring,weight_shift]
  have ho : Odd (a+2^(t+1)*b) := by
    obtain ⟨j,hj⟩ := ha
    refine ⟨j+2^t*b,?_⟩
    rw [hj,pow_succ]
    ring
  have hap := 𝒢.mp           ha
  have hbp := 𝒢.mp           hb
  have powpos : 0<(2:ℕ)^(t+1) := by positivity
  have pos := 𝓗           powpos (show 0<b by omega)
  intro h
  have H := (odd_weight_one_iff ho).mp h
  omega

theorem simple_sum_odd_parts {u v a b : ℕ} (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)=1 ↔ u=v ∧ s2 (a+b)=1 := by
  by_cases h : u=v
  · subst v
    rw [←mul_add,weight_shift]
    simp
  · have hn : s2 (2^u*a+2^v*b)≠1 := by
      rcases lt_or_gt_of_ne h with hl|hg
      · exact unequal_shifts hl ha hb
      · rw [add_comm]
        exact unequal_shifts hg hb ha
    simp [h,hn]

theorem square_and_cross_simple {a b c u v w : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    s2 ((2^v*b)^2+2*(2^u*a)*(2^w*c))=1 ↔
      2*v=u+w+1 ∧ s2 (b^2+a*c)=1 := by
  have E : (2^v*b)^2+2*(2^u*a)*(2^w*c)=2^(2*v)*b^2+2^(u+w+1)*(a*c) := by
    rw [two_mul v,pow_add (2:ℕ) v v,pow_succ (2:ℕ) (u+w),pow_add (2:ℕ) u w]
    ring
  rw [E]
  exact simple_sum_odd_parts hb.pow (ha.mul hc)

private theorem odd_square_residue {b : ℕ} (hb : Odd b) : ∃ j : ℕ, b^2=8*j+1 := by
  obtain ⟨i,hi⟩ := hb
  by_cases h : i%2=0
  · have E : i=2*(i/2) := by omega
    refine ⟨(i/2)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]
  · have E : i=2*(i/2)+1 := by omega
    refine ⟨(i/2+1)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]

private theorem pow_eight_or_small (e : ℕ) : 8∣2^e ∨ 2^e=1 ∨ 2^e=2 ∨ 2^e=4 := by
  by_cases h : 3≤e
  · left
    obtain ⟨t,ht⟩ : ∃ t,e=3+t := ⟨e-3,by omega⟩
    exact ⟨2^t,by rw [ht,pow_add]; norm_num⟩
  · interval_cases e <;> decide

theorem odd_square_plus_three {b : ℕ} (hb : Odd b) : s2 (b^2+3)=1 ↔ b=1 := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := odd_square_residue hb
    obtain ⟨e,he⟩ := (weight_one_iff _).mp h
    have E := pow_eight_or_small e
    have HH : b^2=1 := by omega
    nlinarith
  · rintro rfl
    decide

theorem odd_square_plus_nine {b : ℕ} (hb : Odd b) : s2 (b^2+9)≠1 := by
  intro h
  obtain ⟨j,hj⟩ := odd_square_residue hb
  obtain ⟨e,he⟩ := (weight_one_iff _).mp h
  have E := pow_eight_or_small e
  omega

end A261593Weight
end

section
/-! Exact first cluster of the occupied positions of an odd binary integer.
`clusterShapes L j` has j+1 ones with every consecutive gap at most L. -/

namespace A261593Cluster

open A261593Weight OMA.S_oeis_a261593

def clusterShapes (L : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | j+1 => (𝓓          L).flatMap fun i => (clusterShapes L j).map fun x => 1+2^(i+1)*x

private theorem prepend_mem {L i j x : ℕ} (hi : i < L) (hx : x ∈ clusterShapes L j) :
    1+2^(i+1)*x ∈ clusterShapes L (j+1) := by
  exact 𝓏.mpr                ⟨i,𝓅.mpr              hi,𝓋.mpr            ⟨x,hx,rfl⟩⟩

private theorem shifted_odd (x i : ℕ) : Odd (1+2^(i+1)*x) := by
  exact ⟨2^i*x,by rw [pow_succ]; ring⟩

private theorem shift_weight (x i : ℕ) : s2 (1+2^(i+1)*x)=1+s2 x := by
  rw [separated_weight (𝒶              (by omega : i+1≠0) (by decide : 1<2))]
  rfl

/-- The first cluster is a listed shape. If a suffix remains, it starts beyond
a gap wide enough that multiplying the prefix by any a < 2^L leaves it separate. -/
theorem first_cluster (L m b : ℕ) (hb : Odd b) (hw : s2 b=m+1) :
    ∃ j x, j ≤ m ∧ x ∈ clusterShapes L j ∧ Odd x ∧ s2 x=j+1 ∧
      (b=x ∨ ∃ h y, Odd y ∧ 2^L*(x+1) ≤ 2^h ∧ b=x+2^h*y) := by
  induction m generalizing b with
  | zero =>
    have E := (odd_weight_one_iff hb).mp (by omega)
    exact ⟨0,1,by omega,by simp [clusterShapes],by decide,by decide,Or.inl E⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := hb
    have nz : n≠0 := by
      intro en
      rw [en] at hn
      simp only [mul_zero,zero_add] at hn
      rw [hn] at hw
      have : s2 1=1 := by decide
      omega
    obtain ⟨i,y,hy,ey⟩ := 𝒜                             nz
    have eb : b=1+2^(i+1)*y := by rw [hn,ey,pow_succ]; ring
    rw [eb,shift_weight] at hw
    by_cases gap : i < L
    · obtain ⟨j,x,hj,hx,ox,wx,E⟩ := ih y hy (by omega)
      refine ⟨j+1,1+2^(i+1)*x,by omega,prepend_mem gap hx,shifted_odd _ _,
        by rw [shift_weight,wx]; omega,?_⟩
      rcases E with rfl | ⟨t,z,oz,sp,ez⟩
      · exact Or.inl eb
      · refine Or.inr ⟨i+1+t,z,oz,?_,?_⟩
        · have pw : 2 ≤ (2:ℕ)^(i+1) := 𝒶              (by omega) (by decide)
          have E : (1+2^(i+1)*x)+1 ≤ 2^(i+1)*(x+1) := by nlinarith only [pw]
          calc
            _ ≤ 2^L*(2^(i+1)*(x+1)) := 𝒵                   _ E
            _ = 2^(i+1)*(2^L*(x+1)) := by ring
            _ ≤ 2^(i+1)*2^t := 𝒵                   _ sp
            _ = _ := (pow_add _ _ _).symm
        · rw [eb,ez,pow_add (2:ℕ) (i+1) t]
          ring
    · refine ⟨0,1,by omega,by simp [clusterShapes],by decide,by decide,Or.inr ⟨i+1,y,hy,?_,eb⟩⟩
      rw [show (1:ℕ)+1=2 by decide,←pow_succ]
      exact 𝒯                    (by decide) (by omega)

end A261593Cluster
end

section
/-! Binary weights of odd factors B for which (2^h+1)B has two set bits. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem two_sq_identity (h : ℕ) :
    ((2:ℕ)^h+1)*(2^h-1)+1=2^(2*h) := by
  have hp : 0<(2:ℕ)^h := by positivity
  have H : (2^h-1)+1=(2:ℕ)^h := by omega
  rw [two_mul,pow_add]
  nlinarith only [congrArg (fun x : ℕ => 2^h*x) H,H]

private theorem reduce_binomial_dvd (h s : ℕ) :
    2^h+1 ∣ 1+2^(s+2*h) ↔ 2^h+1 ∣ 1+2^s := by
  have E : 1+2^(s+2*h)=(1+2^s)+(2^h+1)*(2^s*(2^h-1)) := by
    rw [pow_add,←two_sq_identity h]
    ring
  rw [E]
  exact (𝓧                    (dvd_mul_right _ _)).symm

theorem binomial_dvd_exponent {h r : ℕ} (hh : 0<h) (D : 2^h+1 ∣ 1+2^r) :
    ∃ j : ℕ, r=(2*j+1)*h := by
  induction r using 𝒹                       with
  | h r ih =>
    by_cases hr : 2*h≤r
    · let s := r-2*h
      have he : r=s+2*h := by dsimp [s]; omega
      obtain ⟨j,hj⟩ := ih s (by dsimp [s]; omega) ((reduce_binomial_dvd h s).mp (he ▸ D))
      refine ⟨j+1,?_⟩
      rw [he,hj]
      ring
    have hlo : h≤r := by
      by_contra! bad
      have P := 𝔂                    (by decide : 1<2) bad
      have Q := 𝓫             (by positivity : 0<1+2^r) D
      omega
    let t := r-h
    have hrt : r=h+t := by dsimp [t]; omega
    have ht : t<h := by dsimp [t]; omega
    have hs : 2^h+1 ∣ 2^r+2^t := by
      refine ⟨2^t,?_⟩
      rw [hrt,pow_add]
      ring
    have hd := Nat.dvd_sub hs D
    have hp : 0<(2:ℕ)^t := by positivity
    rw [show 2^r+2^t-(1+2^r)=2^t-1 by omega] at hd
    have htz : t=0 := by
      by_contra hn
      have H := 𝒶              hn (by decide : 1<2)
      have Q := 𝓫             (by omega : 0<2^t-1) hd
      have P := 𝔂                    (by decide : 1<2) ht
      omega
    exact ⟨0,by omega⟩

def alternatingQuotient (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => alternatingQuotient h j+2^((2*j+1)*h)*(2^h-1)

theorem alternating_quotient_mul (h j : ℕ) :
    (2^h+1)*alternatingQuotient h j=1+2^((2*j+1)*h) := by
  induction j with
  | zero => simp [alternatingQuotient,add_comm]
  | succ j ih =>
    rw [alternatingQuotient,mul_add,ih,show (2*(j+1)+1)*h=(2*j+1)*h+2*h by ring,
      pow_add,←two_sq_identity h]
    ring

theorem mersenne_weight (h : ℕ) : s2 (2^h-1)=h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0<(2:ℕ)^h := by positivity
    have hh : 2^h-1<2^h := by omega
    have Q := separated_weight (y:=1) hh
    have he : 2^(h+1)-1=(2^h-1)+2^h := by rw [pow_succ]; omega
    have h1 : s2 1=1 := by decide
    simpa [he,ih,h1] using Q

private theorem alternating_quotient_pos (h j : ℕ) : 0<alternatingQuotient h j := by
  induction j with
  | zero => simp [alternatingQuotient]
  | succ j ih => rw [alternatingQuotient]; omega

theorem alternating_quotient_weight {h : ℕ} (hh : 0<h) (j : ℕ) :
    s2 (alternatingQuotient h j)=1+j*h := by
  induction j with
  | zero => simpa [alternatingQuotient] using (show s2 1=1 by decide)
  | succ j ih =>
    have H := alternating_quotient_mul h j
    have P := 𝒶              (𝒳            hh) (by decide : 1<2)
    have Qpos := alternating_quotient_pos h j
    have hsep : alternatingQuotient h j<2^((2*j+1)*h) := by
      nlinarith only [H,P,Qpos,
        𝒽                    (alternatingQuotient h j) (show 3≤2^h+1 by omega)]
    rw [alternatingQuotient,separated_weight hsep,ih,mersenne_weight]
    ring

theorem odd_binomial_weight_two {h b : ℕ} (hh : 0<h) (hb : Odd b)
    (hw : s2 ((2^h+1)*b)=2) :
    ∃ j : ℕ, b=alternatingQuotient h j ∧ s2 b=1+j*h := by
  obtain ⟨t,ht⟩ : ∃ t, h=t+1 := ⟨h-1,by omega⟩
  have ho : Odd (2^h+1) := ⟨2^t,by rw [ht,pow_succ]; ring⟩
  let n := (2^h+1)*b
  have hn := 𝒢.mp           (ho.mul hb)
  have hpos : 0<n := by dsimp [n]; omega
  have hrec : s2 n=n%2+s2 (n/2) := by
    unfold s2
    rw [𝓠               (by decide : 1<2) hpos,𝒦            ]
  have hw' : s2 n=2 := hw
  change n%2=1 at hn
  obtain ⟨e,he⟩ := (weight_one_iff (n/2)).mp (by omega)
  have H : n=1+2^(e+1) := by rw [pow_succ (2:ℕ) e]; omega
  have D : 2^h+1 ∣ 1+2^(e+1) := ⟨b,H.symm⟩
  obtain ⟨j,hj⟩ := binomial_dvd_exponent hh D
  have Eq : b=alternatingQuotient h j := by
    have E := alternating_quotient_mul h j
    rw [←hj,←H] at E
    exact 𝓽                         (by positivity) E.symm
  exact ⟨j,Eq,Eq ▸ alternating_quotient_weight hh j⟩

end A261593Weight
end

section
/-! Arithmetic-progression support with two nonsimple end coefficients. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_pos_of_pos {n : ℕ} (hn : 0<n) : 0 < s2 n := by
  have H := (weight_zero_iff n).mp
  omega

theorem weight_product_ge_two {a b : ℕ} (ha : 1 < s2 a) (hb : 0<b) : 2 ≤ s2 (a*b) := by
  have pa : 0<a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    contradiction
  have P := weight_pos_of_pos (𝓗           pa hb)
  have H := (weight_mul_one_iff a b).mp
  omega

theorem square_weight_shift (u a : ℕ) : s2 ((2^u*a)^2)=s2 (a^2) := by
  rw [mul_pow,←pow_mul,weight_shift]

theorem product_weight_shift (u v a b : ℕ) :
    s2 ((2^u*a)*(2^v*b))=s2 (a*b) := by
  rw [show (2^u*a)*(2^v*b)=2^(u+v)*(a*b) by rw [pow_add]; ring,weight_shift]

theorem three_ap_nine_heavy_ends {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=9) : False := by
  have u := weight_product_ge_two (b:=a) hA ha
  have v := weight_product_ge_two hA hb
  have w := weight_product_ge_two hC hb
  have z := weight_product_ge_two (b:=c) hC hc
  rw [←pow_two] at u z
  rw [mul_comm c b] at w
  have mid := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have ua : s2 (a^2)=2 := by omega
  have zc : s2 (c^2)=2 := by omega
  have m1 : s2 (b^2+2*a*c)=1 := by omega
  obtain ⟨i,A,hAo,rfl⟩ := 𝒜                             (𝒳            ha)
  obtain ⟨j,B,hBo,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨k,C,hCo,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [square_weight_shift] at ua zc
  have A3 := (odd_square_weight_two_iff hAo).1 ua
  have C3 := (odd_square_weight_two_iff hCo).1 zc
  have M := ((square_and_cross_simple hAo hBo hCo).mp m1).2
  rw [A3,C3] at M
  exact odd_square_plus_nine hBo M

private theorem shift_683_nine (x y : ℕ) : s2 (2^x*683^2+2^y*9)≠2 := by
  by_cases h : x≤y
  · let d := y-x
    have e : y=x+d := by dsimp [d]; omega
    rw [e,pow_add,show 2^x*683^2+(2^x*2^d)*9=2^x*(683^2+2^d*9) by ring,weight_shift]
    by_cases hd : 19≤d
    · have P := 𝒯                    (by decide : 0<2) hd
      rw [separated_weight (show 683^2<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel
  · let d := x-y
    have e : x=y+d := by dsimp [d]; omega
    rw [e,pow_add,show (2^y*2^d)*683^2+2^y*9=2^y*(9+2^d*683^2) by ring,weight_shift]
    by_cases hd : 4≤d
    · have P := 𝒯                    (by decide : 0<2) hd
      rw [separated_weight (show 9<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel

theorem three_ap_ten_both_square_two {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hin : s2 a+s2 b+s2 c=10) (ua : s2 (a^2)=2) (zc : s2 (c^2)=2)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=10) : False := by
  obtain ⟨i,A,hAo,rfl⟩ := 𝒜                             (𝒳            ha)
  obtain ⟨j,B,hBo,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨k,C,hCo,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [square_weight_shift] at ua zc
  obtain rfl : A=3 := (odd_square_weight_two_iff hAo).mp ua
  obtain rfl : C=3 := (odd_square_weight_two_iff hCo).mp zc
  simp only [weight_shift] at hin
  simp only [square_weight_shift,product_weight_shift,show s2 (3^2)=2 by decide,
    mul_comm B 3] at hout
  have u3 : s2 3=2 := by decide
  have bpos : 0<B := by have H := 𝒢.mp           hBo; omega
  have v := weight_product_ge_two (show 1 < s2 3 by decide) bpos
  have mpos := weight_pos_of_pos (show 0<(2^j*B)^2+2*(2^i*3)*(2^k*3) by positivity)
  have vw : s2 ((2^1+1)*B)=2 := by change s2 (3*B)=2; omega
  obtain ⟨l,hle,hlw⟩ := odd_binomial_weight_two (h:=1) (by decide) hBo vw
  have hl : l=5 := by omega
  have BB : B=683 := by rw [hle,hl]; decide
  rw [BB] at hout
  have E : (2^j*683)^2+2*(2^i*3)*(2^k*3)=2^(j+j)*683^2+2^(i+k+1)*9 := by
    rw [pow_add (2:ℕ) j j,pow_succ (2:ℕ) (i+k),pow_add (2:ℕ) i k]
    ring
  rw [E] at hout
  have V : s2 (3*683)=2 := by decide +kernel
  have H := shift_683_nine (j+j) (i+k+1)
  omega

end A261593Weight
end

section
/-! At most two bounded-gap clusters can contribute when an odd multiplier has
at least two bits and the full product has binary weight at most five. -/

namespace A261593Cluster

open A261593Weight OMA.S_oeis_a261593

private theorem separation {a L h x : ℕ} (pa : 0 < a) (ha : a < 2^L)
    (sp : 2^L*(x+1) ≤ 2^h) : x < 2^h ∧ a*x < 2^h := by
  have ap := 𝒽                    x (𝓱            ha)
  have xp := 𝒽                    x (show 1 ≤ a by omega)
  have p : 0 < (2:ℕ)^L := by positivity
  rw [mul_add,mul_one] at sp
  rw [one_mul] at xp
  omega

theorem piece_product {a x y h : ℕ} (hax : a*x < 2^h) :
    s2 (a*(x+2^h*y))=s2 (a*x)+s2 (a*y) := by
  rw [show a*(x+2^h*y)=a*x+2^h*(a*y) by ring,separated_weight hax]

theorem at_most_two_clusters {a L b m : ℕ} (wa : 2 ≤ s2 a) (ha : a < 2^L)
    (hb : Odd b) (hw : s2 b=m+1) (hs : s2 (a*b) ≤ 5) :
    b ∈ clusterShapes L m ∨ ∃ i j x y h, i+j+1=m ∧ x ∈ clusterShapes L i ∧
      y ∈ clusterShapes L j ∧ a*x < 2^h ∧ b=x+2^h*y := by
  have pa : 0 < a := by have := (weight_zero_iff a).mpr; omega
  obtain ⟨i,x,hi,hx,ox,wx,E⟩ := first_cluster L m b hb hw
  rcases E with rfl | ⟨h,y,oy,sp,eb⟩
  · have : i=m := by omega
    exact Or.inl (this ▸ hx)
  have ⟨sx,ax⟩ := separation pa ha sp
  have py : 0 < y := by have := 𝒢.mp           oy; omega
  have wy : 0 < s2 y := by have := (weight_zero_iff y).mp; omega
  rw [eb,separated_weight sx] at hw
  rw [eb,piece_product ax] at hs
  obtain ⟨j,t,hj,ht,ot,wt,F⟩ := first_cluster L (s2 y-1) y oy (by omega)
  rcases F with ey | ⟨g,z,oz,sg,ey⟩
  · subst t
    exact Or.inr ⟨i,j,x,y,h,by omega,hx,ht,ax,eb⟩
  · have ⟨_,at'⟩ := separation pa ha sg
    rw [ey,piece_product at'] at hs
    have px : 0 < x := by have := 𝒢.mp           ox; omega
    have pt : 0 < t := by have := 𝒢.mp           ot; omega
    have pz : 0 < z := by have := 𝒢.mp           oz; omega
    have X := weight_product_ge_two wa px
    have T := weight_product_ge_two wa pt
    have Z := weight_product_ge_two wa pz
    omega

end A261593Cluster
end

section
/-! Binary addition, multiplication and complement estimates on the project digit sum. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem half_weight (n : ℕ) : s2 n=n%2+s2 (n/2) := by
  by_cases hn : n=0
  · subst n; decide
  · unfold s2
    rw [𝓠               (by decide : 1<2) (𝒪                  hn),𝒦            ]

theorem weight_succ_le (n : ℕ) : s2 (n+1) ≤ s2 n+1 := by
  induction n using 𝒹                       with
  | h n ih =>
    by_cases hn : n=0
    · subst n; decide
    have I := ih (n/2) (𝓜               (𝒪                  hn) (by decide))
    have H := half_weight n
    have K := half_weight (n+1)
    by_cases E : n%2=0
    · rw [show (n+1)/2=n/2 by omega] at K
      omega
    · rw [show (n+1)/2=n/2+1 by omega] at K
      omega

theorem weight_add_le (a b : ℕ) : s2 (a+b) ≤ s2 a+s2 b := by
  generalize hs : a+b=s
  induction s using 𝒹                       generalizing a b with
  | h s ih =>
    by_cases hz : s=0
    · obtain rfl : a=0 := by omega
      obtain rfl : b=0 := by omega
      subst s; decide
    have hm : a/2+b/2<s := by omega
    have I := ih (a/2+b/2) hm (a/2) (b/2) rfl
    have H := half_weight a
    have K := half_weight b
    have R := half_weight s
    have C := weight_succ_le (a/2+b/2)
    by_cases E : 2≤a%2+b%2
    · rw [show s/2=a/2+b/2+1 by omega] at R
      omega
    · rw [show s/2=a/2+b/2 by omega] at R
      omega

theorem weight_mul_le (a b : ℕ) : s2 (a*b) ≤ s2 a*s2 b := by
  induction a using 𝒹                       with
  | h a ih =>
    by_cases hz : a=0
    · subst a; simp [show s2 0=0 by decide]
    have I := ih (a/2) (𝓜               (𝒪                  hz) (by decide))
    have H := half_weight a
    by_cases E : a%2=0
    · have he : a*b=2*((a/2)*b) := by
        calc a*b = (2*(a/2))*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      rw [he,double_weight, H,E,zero_add]
      exact I
    · have he : a*b=2*((a/2)*b)+b := by
        calc a*b = (2*(a/2)+1)*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      have Q := weight_add_le (2*((a/2)*b)) b
      rw [double_weight] at Q
      rw [he,H,show a%2=1 by omega,add_mul,one_mul]
      omega

theorem weight_complement {x t : ℕ} (hx : x<2^t) :
    s2 (2^t-1-x)+s2 x=t := by
  induction t generalizing x with
  | zero =>
    obtain rfl : x=0 := by simpa using hx
    decide
  | succ t ih =>
    have hp : 0<(2:ℕ)^t := by positivity
    have H : s2 1=1 := by decide
    rw [pow_succ] at hx ⊢
    by_cases h : x<2^t
    · have E : 2^t*2-1-x=(2^t-1-x)+2^t*1 := by omega
      rw [E,separated_weight (show 2^t-1-x<2^t by omega),H]
      have I := ih h
      omega
    · let y := x-2^t
      have hy : y<2^t := by dsimp [y]; omega
      have E : x=y+2^t*1 := by dsimp [y]; omega
      have F : 2^t*2-1-x=2^t-1-y := by dsimp [y]; omega
      have I := ih hy
      rw [F,E,separated_weight hy,H]
      omega

theorem complement_weight_equation {a u t : ℕ} (hu : 0<u) (he : a+u=2^t) :
    s2 a+s2 (u-1)=t := by
  have H := weight_complement (show u-1<2^t by omega)
  rwa [show 2^t-1-(u-1)=a by omega] at H

theorem weight_pred_of_odd {u : ℕ} (hu : Odd u) : s2 (u-1)+1=s2 u := by
  have hm := 𝒢.mp           hu
  have H := half_weight u
  have K := half_weight (u-1)
  rw [show (u-1)/2=u/2 by omega] at K
  omega

end A261593Weight
end

section
/-! A finite labelled binary carry forest certifies the digit sum of a power sum. -/

namespace A261593Carry

open OMA.S_oeis_a261593 A261593Weight

theorem weight_bit_indices (n : ℕ) : s2 n=n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => decide
  | bit b n ih =>
    cases b
    · simpa [Nat.bit_false,double_weight] using ih
    · rw [Nat.bit_true,Nat.bitIndices_two_mul_add_one,𝓴               ,𝔐              ]
      change s2 (2*n+1)=n.bitIndices.length+1
      have H := half_weight (2*n+1)
      rw [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega,ih] at H
      omega

theorem weight_of_distinct_powers (L : List ℕ) (hL : L.Nodup) :
    s2 ((L.map fun i => 2^i).sum)=L.length := by
  let v : ℕ := (L.map fun i => 2^i).sum
  have E : ∑ i ∈ L.toFinset, 2^i=v := 𝓖                 _ hL
  have Q := 𝓥                                      L.toFinset
  rw [E] at Q
  calc
    s2 v = v.bitIndices.length := weight_bit_indices v
    _ = v.bitIndices.toFinset.card := (𝒴                           𝔃                   ).symm
    _ = L.toFinset.card := congrArg 𝔲           Q
    _ = L.length := 𝒴                           hL

inductive Tree (ι : Type*) where
  | leaf (index : ι)
  | join (left right : Tree ι)
  deriving DecidableEq

namespace Tree

variable {ι : Type*}

def labels : Tree ι → List ι
  | leaf i => [i]
  | join a b => a.labels++b.labels

def exponent (E : ι→ℕ) : Tree ι → ℕ
  | leaf i => E i
  | join a _ => a.exponent E+1

def valid (E : ι→ℕ) : Tree ι → Prop
  | leaf _ => True
  | join a b => a.valid E ∧ b.valid E ∧ a.exponent E=b.exponent E

theorem sum_value (E : ι→ℕ) (t : Tree ι) (ht : t.valid E) :
    (t.labels.map fun i => (2:ℕ)^(E i)).sum=2^(t.exponent E) := by
  induction t with
  | leaf x => simp [labels,exponent]
  | join a b ia ib =>
    obtain ⟨ha,hb,he⟩ := ht
    simp only [labels,𝓸              ,𝓷              ,ia ha,ib hb,exponent,pow_succ]
    rw [←he]
    omega

end Tree

variable {ι : Type*}

private theorem distinct_or_split {α : Type*} (f : α→ℕ) (L : List α)
    (h : ¬(L.map f).Nodup) :
    ∃ a b tail, L.Perm (a::b::tail) ∧ f a=f b := by
  classical
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases H : f x∈xs.map f
    · obtain ⟨y,hy,he⟩ := 𝓋.mp            H
      exact ⟨x,y,xs.erase y,(𝔳                    hy).cons x,he.symm⟩
    · have hd : ¬(xs.map f).Nodup := fun hn => h (𝒥.mpr               ⟨H,hn⟩)
      obtain ⟨a,b,L,hp,he⟩ := ih hd
      refine ⟨a,b,x::L,(hp.cons x).trans ?_,he⟩
      exact (List.Perm.swap a x (b::L)).trans ((List.Perm.swap b x L).cons a)

private theorem normalize (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
    ∃ us : List (Tree ι), (us.flatMap Tree.labels).Perm (ts.flatMap Tree.labels) ∧
      (∀ t∈us, t.valid E) ∧ (us.map (Tree.exponent E)).Nodup := by
  generalize H : ts.length=n
  induction n using 𝒹                       generalizing ts with
  | h n ih =>
    by_cases hn : (ts.map (Tree.exponent E)).Nodup
    · exact ⟨ts,List.Perm.refl _,ht,hn⟩
    obtain ⟨a,b,tail,hp,he⟩ := distinct_or_split _ _ hn
    let vs := (Tree.join a b)::tail
    have hparts : (∀ t∈a::b::tail, t.valid E) := fun t hi => ht t (hp.mem_iff.mpr hi)
    have hva : ∀ t∈vs, t.valid E := by
      intro t ht'
      rcases 𝒻.mp             ht' with rfl|hh
      · exact ⟨hparts _ (by simp),hparts _ (by simp),he⟩
      · exact hparts t (by simp [hh])
    have hshort : vs.length<n := by
      have heq := hp.length_eq
      simp only [vs,𝓴               ] at *
      omega
    obtain ⟨us,hu,hvalid,hdis⟩ := ih vs.length hshort vs hva rfl
    refine ⟨us,hu.trans ?_,hvalid,hdis⟩
    simpa [vs,Tree.labels,𝔹                ] using (hp.flatMap_right Tree.labels).symm

private theorem forest_value (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
    ((ts.flatMap Tree.labels).map fun i => (2:ℕ)^(E i)).sum =
    ((ts.map (Tree.exponent E)).map (fun e => 2^e)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [𝓰                ,𝓸              ,𝓷              ,𝒩            ,𝒦            ]
    rw [t.sum_value E (ht _ (by simp)),ih (fun a ha => ht a (by simp [ha]))]

theorem forest_weight (E : ι→ℕ) {L : List ι} {ts : List (Tree ι)}
    (hp : (ts.flatMap Tree.labels).Perm L) (ht : ∀ t∈ts, t.valid E)
    (hn : (ts.map (Tree.exponent E)).Nodup) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=ts.length := by
  have H := (hp.map (fun i => (2:ℕ)^(E i))).sum_eq
  rw [←H,forest_value E ts ht,weight_of_distinct_powers _ hn,𝔐              ]

theorem weight_iff_carry_forest (E : ι→ℕ) (L : List ι) (k : ℕ) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=k ↔
      ∃ ts : List (Tree ι), (ts.flatMap Tree.labels).Perm L ∧
        (∀ t∈ts, t.valid E) ∧ (ts.map (Tree.exponent E)).Nodup ∧ ts.length=k := by
  constructor
  · intro H
    obtain ⟨ts,hp,ht,hn⟩ := normalize E (L.map Tree.leaf) (by
      intro t hmem
      obtain ⟨i,_,rfl⟩ := 𝓋.mp            hmem
      trivial)
    have hl : (ts.flatMap Tree.labels).Perm L := by simpa [𝔸               ,Tree.labels] using hp
    exact ⟨ts,hl,ht,hn,(forest_weight E hl ht hn).symm.trans H⟩
  · rintro ⟨ts,hp,ht,hn,rfl⟩
    exact forest_weight E hp ht hn

end A261593Carry
end

section
/-! A sound finite certificate for every odd partner of a specified multiplier
at a fixed weight. Binary pieces of the partner square stabilize at the cutoff. -/

namespace A261593Cluster

open A261593Weight A261593Carry OMA.S_oeis_a261593

def splitLimit (a x y : ℕ) : ℕ := (𝓛          2 (max (a*x) (max (x^2) (2*x*y)))).length

private theorem splitLimit_bounds (a x y : ℕ) :
    a*x < 2^(splitLimit a x y) ∧ x^2 < 2^(splitLimit a x y) ∧ 2*x*y < 2^(splitLimit a x y) := by
  let N := max (a*x) (max (x^2) (2*x*y))
  have H : N < 2^(splitLimit a x y) := (𝓇                        (by decide : 1<2) N).mp le_rfl
  dsimp only [N] at H
  omega

def good (a k b : ℕ) : Bool := decide (s2 (a^2)+s2 (a*b)+s2 (b^2)≠k)

def splitGood (a k x y : ℕ) : Bool :=
  decide (k < s2 (a^2)+s2 (a*x)+s2 (a*y)+3) ||
    (𝓓          (splitLimit a x y + 1)).all fun h =>
      decide (2^h ≤ a*x) || good a k (x+2^h*y)

def verifies (a k L m : ℕ) : Bool :=
  (clusterShapes L m).all (good a k) &&
    (𝓓          m).all fun i =>
      (clusterShapes L i).all fun x =>
        (clusterShapes L (m-i-1)).all fun y => splitGood a k x y

private theorem split_good_sound {a k x y h : ℕ} (H : splitGood a k x y=true)
    (ha : a*x < 2^h) (hs : 3 ≤ s2 ((x+2^h*y)^2)) :
    s2 (a^2)+s2 (a*(x+2^h*y))+s2 ((x+2^h*y)^2)≠k := by
  intro eq
  rw [piece_product ha] at eq
  simp only [splitGood,𝓑              ,decide_eq_true_eq,𝓆               ,𝓅             ] at H
  rcases H with bad | table
  · omega
  let t := splitLimit a x y
  by_cases small : h ≤ t
  · rcases table h (by change h < t+1; omega) with bad | ok
    · omega
    · simp only [good,decide_eq_true_eq,piece_product ha] at ok
      exact ok eq
  · obtain ⟨ax,xx,xy⟩ := splitLimit_bounds a x y
    change a*x < 2^t at ax
    change x^2 < 2^t at xx
    change 2*x*y < 2^t at xy
    have hp : (2:ℕ)^t ≤ 2^h := 𝒯                    (by decide) (by omega)
    rcases table t (by change t < t+1; omega) with bad | ok
    · omega
    · simp only [good,decide_eq_true_eq,piece_product ax,separated_square xx xy] at ok
      rw [separated_square (lt_of_lt_of_le xx hp) (lt_of_lt_of_le xy hp)] at eq
      exact ok eq

theorem verifies_sound {a k L m b : ℕ} (H : verifies a k L m=true) (wa : 2 ≤ s2 a)
    (al : a < 2^L) (hb : Odd b) (wb : s2 b=m+1) (pr : s2 (a*b) ≤ 5)
    (sq : 3 ≤ s2 (b^2)) : s2 (a^2)+s2 (a*b)+s2 (b^2)≠k := by
  simp only [verifies,𝓵               ,𝓆               ,𝓅             ] at H
  rcases at_most_two_clusters wa al hb wb pr with one | ⟨i,j,x,y,h,ij,hx,hy,sep,rfl⟩
  · simpa only [good,decide_eq_true_eq] using H.1 b one
  · have J : m-i-1=j := by omega
    exact split_good_sound (H.2 i (by omega) x hx y (J.symm ▸ hy)) sep sq

end A261593Cluster
end

section
namespace A261593Cluster


set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert3_at9 : verifies 3 9 2 6=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert3_at10 : verifies 3 10 2 7=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert7_at9 : verifies 7 9 3 5=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert7_at10 : verifies 7 10 3 6=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert23_at9 : verifies 23 9 5 4=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem cert23_at10 : verifies 23 10 5 5=true := by decide +kernel

end A261593Cluster
end

section
/-! The residues of two positive exponents in an odd trinomial multiple
of a binary binomial. Each reduction and divisibility implication is exact. -/

namespace A261593Residual

private def signedResidue (h j : ℕ) : ℤ :=
  let r := j%(2*h)
  if r<h then 2^r else -(2^(r-h))

private theorem power_signed_residue (h j : ℕ) :
    (2:ℤ)^j ≡ signedResidue h j [ZMOD (2:ℤ)^h+1] := by
  have base : (2:ℤ)^h ≡ -1 [ZMOD (2:ℤ)^h+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by ring⟩
  have periodic : (2:ℤ)^(2*h) ≡ 1 [ZMOD (2:ℤ)^h+1] := by
    rw [two_mul h,pow_add]
    simpa using base.mul base
  let r := j%(2*h)
  let q := j/(2*h)
  have decomp : r+2*h*q=j := 𝓉               _ _
  have reduce : (2:ℤ)^j ≡ (2:ℤ)^r [ZMOD (2:ℤ)^h+1] := by
    calc
      (2:ℤ)^j = (2:ℤ)^r*((2:ℤ)^(2*h))^q := by rw [←decomp,pow_add,pow_mul]
      _ ≡ (2:ℤ)^r*1 [ZMOD (2:ℤ)^h+1] := by simpa only [one_pow] using (periodic.pow q).mul_left ((2:ℤ)^r)
      _ = (2:ℤ)^r := mul_one _
  apply reduce.trans
  change (2:ℤ)^r ≡ (if r<h then 2^r else -(2^(r-h))) [ZMOD (2:ℤ)^h+1]
  split_ifs with hr
  · rfl
  · have eq : (2:ℤ)^r=2^h*2^(r-h) := by rw [←pow_add,𝔏                 (by omega : h≤r)]
    rw [eq]
    simpa only [neg_one_mul] using base.mul_right ((2:ℤ)^(r-h))

private theorem narrow_multiple {M z : ℤ} (hM : 0 < M) (lo : -M<z) (hi : z≤M) (D : M∣z) :
    z=0 ∨ z=M := by
  obtain ⟨q,hq⟩ := D
  have l : 0≤q := by
    by_contra! hn
    have Q := mul_le_mul_of_nonneg_left (show q≤-1 by omega) hM.le
    rw [mul_neg_one] at Q
    omega
  have u : q≤1 := by
    by_contra! hn
    have Q := mul_le_mul_of_nonneg_left (show 2≤q by omega) hM.le
    omega
  rcases (show q=0 ∨ q=1 by omega) with h|h <;> simp [h] at hq <;> omega

private theorem half_bound {h r : ℕ} (hr : r<h) :
    0<(2:ℤ)^r ∧ (2:ℤ)^r≤(2:ℤ)^(h-1) ∧ (2:ℤ)^h=2*(2:ℤ)^(h-1) := by
  refine ⟨by positivity,?_,?_⟩
  · exact_mod_cast 𝒯                    (by decide : 0<2) (show r≤h-1 by omega)
  · rw [←pow_succ' (2:ℤ) (h-1),𝓭                  (by omega : 1≤h)]

private theorem pow_inj {u v : ℕ} (e : (2:ℤ)^u=2^v) : u=v := by
  apply (Nat.pow_right_inj (by decide : 1<2)).mp
  exact_mod_cast e

private theorem powers_one_apart {u v : ℕ} (eq : (2:ℤ)^u+1=2^v) : u=0 ∧ v=1 := by
  cases u with
  | zero =>
    exact ⟨rfl,pow_inj (by norm_num at eq ⊢; omega)⟩
  | succ u =>
    cases v with
    | zero =>
      have p : 0 < (2:ℤ)^(u+1) := by positivity
      rw [pow_zero] at eq
      omega
    | succ v => rw [pow_succ (2:ℤ) u,pow_succ (2:ℤ) v] at eq; omega

private theorem both_plus {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1+2^r+2^s) : r=h-1 ∧ s=h-1 := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1+2^r+2^s) (by positivity) (by omega) (by omega) D
  exact ⟨pow_inj (by omega),pow_inj (by omega)⟩

private theorem mixed {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1+2^r-2^s) : r=0 ∧ s=1 := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1+2^r-2^s) (by positivity) (by omega) (by omega) D
  exact powers_one_apart (by omega)

private theorem both_minus {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1-2^r-2^s) : False := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1-2^r-2^s) (by positivity) (by omega) (by omega) D
  omega

theorem trinomial_residue_classes {h u v : ℕ} (hh : 2≤h)
    (D : (2:ℕ)^h+1 ∣ 1+2^u+2^v) :
    (u%(2*h)=h-1 ∧ v%(2*h)=h-1) ∨
    (u%(2*h)=0 ∧ v%(2*h)=h+1) ∨ (u%(2*h)=h+1 ∧ v%(2*h)=0) := by
  let r := u%(2*h)
  let s := v%(2*h)
  have hr : r<2*h := 𝓔          _ (by omega)
  have hs : s<2*h := 𝓔          _ (by omega)
  have DZ : (2:ℤ)^h+1 ∣ 1+2^u+2^v := by exact_mod_cast D
  have E := ((power_signed_residue h u).add_left 1).add (power_signed_residue h v)
  have B := Int.modEq_zero_iff_dvd.mp (E.symm.trans DZ.modEq_zero_int)
  change (2:ℤ)^h+1 ∣ 1+(if r<h then 2^r else -(2^(r-h)))+
    (if s<h then 2^s else -(2^(s-h))) at B
  change (r=h-1 ∧ s=h-1) ∨ (r=0 ∧ s=h+1) ∨ (r=h+1 ∧ s=0)
  by_cases R : r<h <;> by_cases S : s<h <;> simp only [R,S,if_true,if_false,←sub_eq_add_neg] at B
  · exact Or.inl (both_plus R S B)
  · have H := mixed R (show s-h<h by omega) B
    omega
  · have H := mixed S (show r-h<h by omega) (by convert B using 1 <;> ring)
    omega
  · exact (both_minus (show r-h<h by omega) (show s-h<h by omega) B).elim

end A261593Residual
end

section
/-! Exact finite obstructions for the remaining three-block endpoint-square branch. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_low_bits (a L : ℕ) : s2 (a%2^L) ≤ s2 a := by
  have p : 0<(2:ℕ)^L := by positivity
  have H := separated_weight (𝓔          a p) (y:=a/2^L)
  rw [𝓉              ] at H
  omega

theorem product_inverse_low_bits {a b r L inverse : ℕ} (hr : L≤r) (hu : inverse<2^L)
    (hi : b*inverse ≡ 1 [MOD 2^L]) (he : a*b=1+2^r) :
    s2 inverse ≤ s2 a := by
  have hd : a*b ≡ 1 [MOD 2^L] := by
    change (a*b)%2^L=1%2^L
    rw [he,show r=L+(r-L) by omega,pow_add,𝓾                        ]
  have hm : a ≡ inverse [MOD 2^L] := by
    calc
      a ≡ a*(b*inverse) [MOD 2^L] := by simpa only [mul_one] using hi.symm.mul_left a
      _ ≡ inverse [MOD 2^L] := by simpa only [mul_assoc,one_mul] using hd.mul_right inverse
  change a%2^L=inverse%2^L at hm
  rw [𝒷                hu] at hm
  rw [←hm]
  exact weight_low_bits a L

private def finiteObstruction (b L w : ℕ) : Prop :=
  ∀ e : Fin L, let m := 1+2^(e:ℕ)
    b ∣ m → ¬(s2 (m/b)=w ∧ s2 ((m/b)^2)=3 ∧ s2 (b^2+3*(m/b))=1)

private instance (b L w : ℕ) : Decidable (finiteObstruction b L w) := by
  unfold finiteObstruction
  infer_instance

private theorem from_inverse_obstruction {a b r L inverse w : ℕ} (hb : 0<b)
    (hu : inverse<2^L) (hi : b*inverse ≡ 1 [MOD 2^L]) (hw : w < s2 inverse)
    (fin : finiteObstruction b L w) (he : a*b=1+2^r)
    (hwa : s2 a=w) (hs : s2 (a^2)=3) (hm : s2 (b^2+3*a)=1) : False := by
  by_cases hr : L≤r
  · have H := product_inverse_low_bits hr hu hi he
    omega
  · have D : b∣1+2^r := he ▸ dvd_mul_left b a
    have A : (1+2^r)/b=a := by rw [←he,Nat.mul_div_cancel _ hb]
    exact fin ⟨r,by omega⟩ D (by simpa only [A] using And.intro hwa (And.intro hs hm))

theorem endpoint_inverse_exclusion {a b r : ℕ}
    (hb : b=3 ∨ b=11 ∨ b=43 ∨ b=171 ∨ b=683)
    (he : a*b=1+2^r) (hw : s2 a+s2 b=8)
    (hs : s2 (a^2)=3) (hm : s2 (b^2+3*a)=1) : False := by
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · have H : s2 3=2 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2731) (w:=6) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 11=3 := by decide
    exact from_inverse_obstruction (L:=10) (inverse:=931) (w:=5) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 43=4 := by decide
    exact from_inverse_obstruction (L:=11) (inverse:=1667) (w:=4) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 171=5 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2563) (w:=3) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 683=6 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2051) (w:=2) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm

end A261593Weight
end

section
/-! The eight-bit quotient case of the residual trinomial forces h at most seven. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight

private theorem pow_zero_mod {r s : ℕ} (h : r ≤ s) :
    (2:ℕ)^s ≡ 0 [MOD 2^r] := 𝓂.mpr                      (pow_dvd_pow _ h)

private theorem quotient_low_weight {a b q L : ℕ} (ho : Odd a) (hq : q < 2^L)
    (he : a*b ≡ a*q [MOD 2^L]) : s2 q ≤ s2 b := by
  have H := Nat.ModEq.cancel_left_of_coprime (ho.coprime_two_left.pow_left L) he
  change b%2^L=q%2^L at H
  rw [𝒷                hq] at H
  rw [←H]
  exact weight_low_bits b L

private theorem shifted_mersenne (h d : ℕ) (hd : 0 < d) :
    s2 (1+2^d*(2^h-1))=1+h := by
  rw [separated_weight (𝒶              (𝒳            hd) (by decide : 1 < 2)),mersenne_weight]
  rfl

private theorem bin_weight {h : ℕ} (hh : 0 < h) : s2 (1+2^h)=2 := by
  have H := separated_weight (y:=1) (𝒶              (𝒳            hh) (by decide : 1 < 2))
  simpa only [mul_one,show s2 1=1 by decide] using H

private theorem algebra_one (z : ℕ) (hz : 1 < z) :
    (z+1)*(1+z*(z-1))=1+z^3 ∧ 1+z*(z-1)<z^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+2 := ⟨z-2,by omega⟩
  rw [hw,show w+2-1=w+1 by omega]
  constructor <;> nlinarith

private theorem algebra_two (z : ℕ) (hz : 0 < z) :
    (2*z+1)*(1+z*(2*z-1))=1+z+z*(2*z)^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+1 := ⟨z-1,by omega⟩
  rw [hw,show 2*(w+1)-1=2*w+1 by omega]
  ring

private theorem algebra_three (z : ℕ) (hz : 1 < z) :
    (z+1)*(1+z+z^2*(z-1))=1+2*z+z^4 ∧ 1+z < z^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+2 := ⟨z-2,by omega⟩
  rw [hw,show w+2-1=w+1 by omega]
  constructor <;> nlinarith

private theorem prefix_bound {a b c q r s : ℕ} (ha : 2 ≤ a) (ho : Odd a) (hc : c < 2^r)
    (hrs : r ≤ s) (he : a*b=c+2^s) (hq : a*q=c+2^r) : s2 q ≤ s2 b := by
  have pos : q < 2^r := by
    have H := 𝒽                    q ha
    omega
  have h1 := (pow_zero_mod hrs).add_left c
  have h2 := (pow_zero_mod (s:=r) (by omega : r ≤ r)).add_left c
  apply quotient_low_weight ho pos
  rw [he,hq]
  exact h1.trans h2.symm

theorem trinomial_eight_root_exponent {h u v b : ℕ} (hh : 2 ≤ h) (hu : 0 < u) (huv : u < v)
    (he : (2^h+1)*b=1+2^u+2^v) (hb : s2 b=8) : h ≤ 7 := by
  by_contra! large
  let z := (2:ℕ)^h
  have hz : 1 < z := 𝒶              (by omega) (by decide)
  have de : h=(h-1)+1 := by omega
  have zz : z=2*2^(h-1) := by change 2^h=_; conv_lhs => rw [de,pow_succ']
  have odd : Odd (z+1) := ⟨2^(h-1),by omega⟩
  have A2 : 2 ≤ z+1 := by omega
  change (z+1)*b=1+2^u+2^v at he
  have D : 2^h+1∣1+2^u+2^v := ⟨b,he.symm⟩
  have classes := trinomial_residue_classes hh D
  have uSmall : u < 2*h := by
    by_contra! hu2
    let q := 1+z*(z-1)
    have I := algebra_one z hz
    have eq3 : (2:ℕ)^(3*h)=z^3 := by rw [mul_comm,pow_mul]
    have eq2 : (2:ℕ)^(2*h)=z^2 := by rw [mul_comm,pow_mul]
    have cm : (z+1)*b ≡ 1 [MOD 2^(2*h)] := by
      rw [he]
      simpa using (((pow_zero_mod hu2).add_left 1).add (pow_zero_mod (show 2*h ≤ v by omega)))
    have cq : (z+1)*q ≡ 1 [MOD 2^(2*h)] := by
      rw [show (z+1)*q=1+2^(3*h) from I.1.trans (by rw [eq3])]
      simpa using (pow_zero_mod (show 2*h ≤ 3*h by omega)).add_left 1
    have L := quotient_low_weight odd (show q < 2^(2*h) by rw [eq2]; exact I.2) (cm.trans cq.symm)
    have W : s2 q=1+h := shifted_mersenne h h (by omega)
    omega
  rw [𝒷                uSmall] at classes
  rcases classes with ⟨ua,va⟩|⟨ua,_⟩|⟨ua,va⟩
  · let r := (h-1)+2*h
    let q := 1+2^(h-1)*(z-1)
    have rle : r ≤ v := by
      have H := 𝓉               v (2*h)
      rw [va] at H
      by_cases E : v/(2*h)=0
      · rw [E,mul_zero] at H; omega
      · have Q := 𝒵                   (2*h) (𝒪                  E)
        dsimp [r]; omega
    have eqr : (2:ℕ)^r=2^(h-1)*z^2 := by
      dsimp [r,z]
      rw [pow_add,show 2*h=h*2 by ring,pow_mul]
    have Q : (z+1)*q=1+2^(h-1)+2^r := by
      rw [eqr]
      dsimp [q]
      rw [zz]
      exact algebra_two _ (by positivity)
    have cc : 1+2^(h-1)<2^r := by
      have R := 𝒯                    (by decide : 0 < 2) (show h ≤ r by dsimp [r]; omega)
      change z ≤ 2^r at R
      have p := 𝒶              (show h-1≠0 by omega) (by decide : 1 < 2)
      omega
    rw [ua] at he
    have L := prefix_bound A2 odd cc rle he Q
    have W : s2 q=1+h := shifted_mersenne h (h-1) (by omega)
    omega
  · omega
  · have v2 : v=2*h ∨ 4*h ≤ v := by
      have E := 𝓉               v (2*h)
      rw [va,zero_add] at E
      by_cases p : v/(2*h)≤1
      · interval_cases t : v/(2*h) <;> simp [t] at E <;> omega
      · have Q := 𝒵                   (2*h) (show 2 ≤ v/(2*h) by omega)
        omega
    rw [ua] at he
    have eu : (2:ℕ)^(h+1)=2*z := by rw [pow_succ']
    have e2 : (2:ℕ)^(2*h)=z^2 := by rw [mul_comm,pow_mul]
    rcases v2 with small|high
    · have B : b=1+z := by
        apply 𝓽                         (by positivity : 0 < z+1)
        rw [he,small,eu,e2]; ring
      have K : s2 (1+z)=2 := bin_weight (by omega : 0 < h)
      rw [B] at hb
      omega
    · let q := 1+z+z^2*(z-1)
      have e4 : (2:ℕ)^(4*h)=z^4 := by rw [mul_comm,pow_mul]
      have I := algebra_three z hz
      have Q : (z+1)*q=1+2^(h+1)+2^(4*h) := by rw [eu,e4]; exact I.1
      have cc : 1+2^(h+1)<2^(4*h) := by
        have R := 𝒯                    (by decide : 0 < 2) (show h+2 ≤ 4*h by omega)
        rw [show h+2=(h+1)+1 by omega,pow_succ (2:ℕ) (h+1)] at R
        have P : 1<(2:ℕ)^(h+1) := 𝒶              (by omega) (by decide)
        omega
      have L := prefix_bound A2 odd cc high he Q
      have W : s2 q=2+h := by
        change s2 ((1+z)+z^2*(z-1))=2+h
        rw [←e2,separated_weight (show 1+z < 2^(2*h) by rw [e2]; exact I.2),
          show s2 (1+z)=2 from bin_weight (by omega : 0 < h)]
        exact congrArg (2+·) (mersenne_weight h)
      omega

end A261593Residual
end

section
/-! For all small h the inverse modulo 2^22 excludes u≥22. For u < 22
the inverse modulo 2^25 excludes v≥25, including an odd-divisor check. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight

private def inverse25 : ℕ→ℕ
  | 2 => 13421773
  | 3 => 14913081
  | 4 => 15790321
  | 5 => 1016801
  | 6 => 16519105
  | 7 => 31473537
  | _ => 0

private theorem inverses (h : Fin 8) (hh : 2≤(h:ℕ)) :
    ((2^(h:ℕ)+1)*inverse25 h) % 2^22=1 ∧ ((2^(h:ℕ)+1)*inverse25 h) % 2^25=1 ∧
      8 < s2 (inverse25 h % 2^22) := by
  revert h
  decide +kernel

private theorem low_table (h : Fin 8) (u : Fin 22) (hh : 2≤(h:ℕ)) (hu : 0 < (u:ℕ))
    (nd : ¬(2^(h:ℕ)+1)∣1+2^(u:ℕ)) :
    8 < s2 ((1+2^(u:ℕ))*inverse25 h % 2^25) := by
  revert h u
  decide +kernel

private theorem final_table (h : Fin 8) (u : Fin 22) (v : Fin 25) (hh : 2≤(h:ℕ))
    (hu : 0 < (u:ℕ)) (huv : (u:ℕ)<(v:ℕ))
    (dv : (2^(h:ℕ)+1)∣1+2^(u:ℕ)+2^(v:ℕ)) :
    let b := (1+2^(u:ℕ)+2^(v:ℕ))/(2^(h:ℕ)+1)
    s2 b=8 → s2 (b^2)≠4 := by
  revert u v
  fin_cases h <;> decide +kernel

theorem low_quotient_residue {b a n inv L : ℕ}
    (H : a*b ≡ n [MOD 2^L]) (I : a*inv ≡ 1 [MOD 2^L]) :
    s2 ((n*inv)%2^L) ≤ s2 b := by
  have Q : b ≡ n*inv [MOD 2^L] := by
    calc
      b ≡ b*(a*inv) [MOD 2^L] := by simpa only [mul_one] using I.symm.mul_left b
      _ ≡ n*inv [MOD 2^L] := by simpa only [mul_assoc,mul_comm a b] using H.mul_right inv
  change b%2^L=(n*inv)%2^L at Q
  rw [←Q]
  exact weight_low_bits b L

theorem trinomial_small_exclusion {h u v b : ℕ} (hh : 2 ≤ h) (hl : h ≤ 7) (hu : 0 < u) (huv : u < v)
    (eq : (2^h+1)*b=1+2^u+2^v) (hw : s2 b=8) : s2 (b^2)≠4 := by
  let a := (2:ℕ)^h+1
  have H := inverses ⟨h,by omega⟩ hh
  obtain ⟨hI22,hI25,hW⟩ := H
  have I22 : a*inverse25 h ≡ 1 [MOD 2^22] := hI22
  have I25 : a*inverse25 h ≡ 1 [MOD 2^25] := hI25
  have P : ∀ {r t : ℕ}, r ≤ t → (2:ℕ)^t ≡ 0 [MOD 2^r] :=
    fun hrt => 𝓂.mpr                      (pow_dvd_pow _ hrt)
  have U : u < 22 := by
    by_contra! hn
    have Q : a*b ≡ 1 [MOD 2^22] := by
      change (2^h+1)*b ≡ 1 [MOD 2^22]
      rw [eq]
      simpa using (((P hn).add_left 1).add (P (show 22 ≤ v by omega)))
    have L := low_quotient_residue Q I22
    simp only [one_mul] at L
    change 8 < s2 (inverse25 h % 2^22) at hW
    omega
  have DV : a∣1+2^u+2^v := ⟨b,eq.symm⟩
  have nd : ¬a∣1+2^u := by
    intro d
    have dp := (Nat.dvd_add_iff_right d).mpr DV
    obtain ⟨j,_,hj⟩ := (𝓌                 𝓘            ).mp dp
    have hPow : 1 < (2:ℕ)^h := 𝒶              (by omega) (by decide)
    have oa : Odd a := by
      refine ⟨2^(h-1),?_⟩
      dsimp only [a]
      rw [show (2:ℕ)^h=2^(h-1)*2 by rw [←pow_succ,𝓭                  (by omega : 1 ≤ h)]]
      ring
    have mo := 𝒢.mp           oa
    cases j with
    | zero => change a=1 at hj; dsimp [a] at hj; omega
    | succ j => rw [pow_succ] at hj; omega
  have V : v < 25 := by
    by_contra! hn
    have Q : a*b ≡ 1+2^u [MOD 2^25] := by
      change (2^h+1)*b ≡ 1+2^u [MOD 2^25]
      rw [eq]
      simpa using (P hn).add_left (1+2^u)
    have L := low_quotient_residue Q I25
    have G := low_table ⟨h,by omega⟩ ⟨u,U⟩ hh hu nd
    change 8 < s2 ((1+2^u)*inverse25 h % 2^25) at G
    omega
  have F := final_table ⟨h,by omega⟩ ⟨u,U⟩ ⟨v,V⟩ hh hu huv DV
  change s2 ((1+2^u+2^v)/a)=8 → s2 (((1+2^u+2^v)/a)^2)≠4 at F
  have E : (1+2^u+2^v)/a=b := by rw [←eq,Nat.mul_div_cancel_left _ (show 0 < a by dsimp [a]; positivity)]
  rw [E] at F
  exact F hw

end A261593Residual
end

section
/-! Binary coefficient-weight separation for arbitrary natural polynomials. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

def coefficientWeight (P : ℕ[X]) : ℕ := P.sum fun _ a => s2 a

private theorem packed_blocks (f : ℕ→ℕ) (t n : ℕ) (hf : ∀ i<n, f i<2^t) :
    (∑ i ∈ 𝓙            n, f i*2^(t*i))<2^(t*n) ∧
    s2 (∑ i ∈ 𝓙            n, f i*2^(t*i))=∑ i ∈ 𝓙            n, s2 (f i) := by
  induction n with
  | zero => simp [show s2 0=0 by decide]
  | succ n ih =>
    obtain ⟨hbound,hweight⟩ := ih (fun i hi => hf i (by omega))
    have fn : f n<2^t := hf n (by omega)
    let S := ∑ i ∈ 𝓙            n, f i*2^(t*i)
    let M := (2:ℕ)^(t*n)
    have small : S<M := hbound
    have term : S+f n*M<(f n+1)*M := by rw [add_mul,one_mul]; omega
    have big := 𝒽                    M (show f n+1≤2^t by omega)
    rw [𝓿                    ,𝓿                     (f:=fun i => s2 (f i))]
    constructor
    · change S+f n*M<2^(t*(n+1))
      rw [show t*(n+1)=t+t*n by ring,pow_add]
      exact term.trans_le big
    · rw [mul_comm (f n) _,separated_weight hbound,hweight]

theorem weight_eval (P : ℕ[X]) (t : ℕ) (ht : P.eval 1≤t) :
    s2 (P.eval (2^t))=coefficientWeight P := by
  have H : P.eval 1=∑ i ∈ 𝓙            (P.natDegree+1),P.coeff i := by
    simp [𝓎                           ]
  have hh : ∀ i<P.natDegree+1,P.coeff i<2^t := by
    intro i hi
    have L := 𝓢                    (f:=P.coeff) (fun j _ => 𝓶           (P.coeff j))
      (𝔊.mpr                hi)
    have pt := 𝓩                   (n:=t)
    omega
  have Q := (packed_blocks P.coeff t (P.natDegree+1) hh).2
  rw [𝓎                           ,coefficientWeight,P.sum_over_range (fun _ => (by decide : s2 0=0))]
  simpa only [pow_mul] using Q

theorem weight_pair_of_ray (P : ℕ[X]) (k : ℕ)
    (H : ∀ t : ℕ, s2 (P.eval (2^t))=k ∧ s2 ((P.eval (2^t))^2)=k) :
    coefficientWeight P=k ∧ coefficientWeight (P^2)=k := by
  let t := P.eval 1+(P^2).eval 1
  obtain ⟨ha,hb⟩ := H t
  have hu := weight_eval P t (by dsimp [t]; omega)
  have hv := weight_eval (P^2) t (by dsimp [t]; omega)
  rw [𝓺                  ] at hv
  exact ⟨hu.symm.trans ha,hv.symm.trans hb⟩

end A261593Polynomial
end

section
/-! Cardinality bounds on the support and square support of a polynomial witness. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial
open scoped Pointwise

theorem add_mem_square_support {P : ℕ[X]} {i j : ℕ} (hi : i∈P.support) (hj : j∈P.support) :
    i+j∈(P^2).support := by
  apply 𝒞.mpr                         
  rw [pow_two,𝓹                   ]
  have Q := 𝓢                    (f:=fun ij : ℕ×ℕ => P.coeff ij.1*P.coeff ij.2)
    (fun ij _ => 𝓶           _) (show (i,j)∈𝔁                                   (i+j) from 𝓐.mpr                                       rfl)
  have A := 𝒪                  (𝒞.mp                          hi)
  have B := 𝒪                  (𝒞.mp                          hj)
  exact 𝒳            ((𝓗           A B).trans_le Q)

theorem square_support (P : ℕ[X]) : (P^2).support=P.support+P.support := by
  ext n
  constructor
  · intro hn
    by_contra bad
    apply 𝒞.mp                          hn
    rw [pow_two,𝓹                   ]
    apply 𝔢                 
    rintro ⟨i,j⟩ hij
    by_cases h : i∈P.support
    · have H : j∉P.support := fun hj => bad (𝓊.mpr              ⟨i,h,j,hj,𝓐.mp                                       hij⟩)
      simp [𝓪.mp                             H]
    · simp [𝓪.mp                             h]
  · rintro h
    obtain ⟨i,hi,j,hj,rfl⟩ := 𝓊.mp              h
    exact add_mem_square_support hi hj

theorem subset_weight_bound (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    S.card≤∑ i ∈ S, s2 (P.coeff i) := by
  calc
    S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ _ := 𝔡                 fun i hi =>
      weight_pos_of_pos (𝒪                  (𝒞.mp                          (hs hi)))

theorem coefficient_budget (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    (∑ i ∈ S, s2 (P.coeff i))+(P.support.card-S.card)≤coefficientWeight P := by
  have H := subset_weight_bound P (P.support\S) (fun i hi => (𝔩.mp                hi).1)
  rw [𝔯                           hs] at H
  have E := 𝔟                (f:=fun i => s2 (P.coeff i)) hs
  change _ ≤ ∑ i ∈ P.support, s2 (P.coeff i)
  omega

theorem sumset_card_lower (S : Finset ℕ) (hz : 0∈S) :
    2*S.card-1≤(S+S).card := by
  let m := S.max' ⟨0,hz⟩
  let T := (S.erase 0).image (fun i => m+i)
  have hm : m∈S := 𝔪               _ _
  have dis : Disjoint S T := by
    apply 𝔬.mpr                   
    intro a ha hat
    obtain ⟨i,hi,e⟩ := 𝓍.mp                hat
    have nz := (𝔍.mp                hi).1
    have bound : a ≤ m := 𝔫              _ _ ha
    omega
  have sub : S∪T⊆S+S := by
    intro a ha
    rcases 𝔨.mp                ha with h|h
    · exact 𝓊.mpr              ⟨0,hz,a,h,zero_add a⟩
    · obtain ⟨i,hi,rfl⟩ := 𝓍.mp                h
      exact 𝓊.mpr              ⟨m,hm,i,(𝔍.mp                hi).2,rfl⟩
  have H := 𝒸                   sub
  rw [𝔭                             dis] at H
  have ht : T.card=S.card-1 := by
    rw [show T=(S.erase 0).image (fun i => m+i) from rfl,
      𝔰                              _ (fun a b h => Nat.add_left_cancel h),𝔱                        hz]
  omega

theorem witness_support_range {P : ℕ[X]} (hp : 0<P.natDegree) (h0 : Odd (P.coeff 0))
    (hs : coefficientWeight (P^2)≤10) : 2≤P.support.card ∧ P.support.card≤5 := by
  have zpos := 𝒢.mp           h0
  have hz : 0∈P.support := 𝒞.mpr                          (by omega)
  have P0 : P≠0 := by rintro rfl; simp at hp
  have hd : P.natDegree∈P.support := 𝒞.mpr                          (𝓨.mpr                               P0)
  have lb := sumset_card_lower P.support hz
  rw [←square_support P] at lb
  have ub : (P^2).support.card≤coefficientWeight (P^2) := subset_weight_bound _ _ (fun _ h => h)
  exact ⟨𝔥.mpr                  ⟨0,hz,P.natDegree,hd,(𝒳            hp).symm⟩,by omega⟩

end A261593Polynomial
end

section
/-! Enumerating a small support from its least exponent zero. -/

namespace A261593Polynomial

theorem ordered_support {k : ℕ} (S : Finset ℕ) (hc : S.card=k+1) (hz : 0∈S) :
    ∃ x : Fin (k+1)→ℕ, StrictMono x ∧ x 0=0 ∧
      (∀ i, x i∈S) ∧ ∀ z∈S, ∃ i, x i=z := by
  let e := S.orderIsoOfFin hc
  let x : Fin (k+1)→ℕ := fun i => (e i).val
  have hm : StrictMono x := fun _ _ h => e.strictMono h
  have allx (z) (hz' : z∈S) : ∃ i, x i=z := by
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz'⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨j,hj⟩ := allx 0 hz
  have Z := hm.monotone (Fin.zero_le j)
  exact ⟨x,hm,by omega,fun i => (e i).property,allx⟩

theorem support_3_ordered (S : Finset ℕ) (hc : S.card=3) (hz : 0∈S) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ S=([0,u,v] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=2) S hc hz
  refine ⟨x 1,x 2,by have H := hx (show (0 : Fin 3)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 3)<2 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2

theorem support_4_ordered (S : Finset ℕ) (hc : S.card=4) (hz : 0∈S) :
    ∃ u v w : ℕ, 0 < u ∧ u < v ∧ v < w ∧ S=([0,u,v,w] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=3) S hc hz
  refine ⟨x 1,x 2,x 3,by have H := hx (show (0 : Fin 4)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 4)<2 by decide),hx (show (2 : Fin 4)<3 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2
    · exact hm 3

theorem support_5_ordered (S : Finset ℕ) (hc : S.card=5) (hz : 0∈S) :
    ∃ u v w d : ℕ, 0 < u ∧ u < v ∧ v < w ∧ w < d ∧ S=([0,u,v,w,d] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=4) S hc hz
  refine ⟨x 1,x 2,x 3,x 4,by have H := hx (show (0 : Fin 5)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 5)<2 by decide),hx (show (2 : Fin 5)<3 by decide),hx (show (3 : Fin 5)<4 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2
    · exact hm 3
    · exact hm 4

end A261593Polynomial
end

section
/-! Complete exclusion of the remaining binomial/trinomial branch. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight A261593Carry A261593Polynomial

theorem odd_weight_three_form {n : ℕ} (ho : Odd n) (hw : s2 n=3) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ n=1+2^u+2^v := by
  let S := n.bitIndices.toFinset
  have card : S.card=3 := (𝒴                           𝔃                   ).trans ((weight_bit_indices n).symm.trans hw)
  have hz : 0∈S := 𝒲.mpr                 (𝓮.mpr                 
    (𝓈.mp                                   (𝒢.mp           ho)))
  obtain ⟨u,v,hu,hv,he⟩ := support_3_ordered S card hz
  refine ⟨u,v,hu,hv,?_⟩
  calc
    n = ∑ i ∈ S, 2^i := (𝔜                                      n).symm
    _ = _ := by
      rw [he,𝓖                 _ (show ([0,u,v] : List ℕ).Nodup by simp [𝒥              ]; omega)]
      simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,pow_zero,add_zero]
      omega

theorem binomial_eight_residual {h b : ℕ} (hh : 2≤h) (hb : Odd b) (wb : s2 b=8)
    (wv : s2 ((2^h+1)*b)=3) : s2 (b^2)≠4 := by
  have ho : Odd (2^h+1) := by
    refine ⟨2^(h-1),?_⟩
    rw [show (2:ℕ)^h=2^(h-1)*2 by rw [←pow_succ,𝓭                  (by omega : 1≤h)]]
    ring
  obtain ⟨u,v,hu,huv,he⟩ := odd_weight_three_form (ho.mul hb) wv
  exact trinomial_small_exclusion hh (trinomial_eight_root_exponent hh hu huv he wb) hu huv he wb

theorem binomial_square_weight {h : ℕ} (hh : 2≤h) : s2 ((2^h+1)^2)=3 := by
  have U := weight_of_distinct_powers [0,h+1,h+h] (by simp [𝒥              ]; omega)
  simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,pow_zero,𝓴               ,𝔶              ] at U
  rw [show ((2:ℕ)^h+1)^2=1+(2^(h+1)+2^(h+h)) by rw [pow_succ (2:ℕ) h,pow_add]; ring]
  exact U

end A261593Residual
end

section
/-! A finite set of labelled forest shapes suffices for all choices of exponents. -/

namespace A261593Carry

open OMA.S_oeis_a261593

variable {ι : Type*}

def Tree.depth : Tree ι → ℕ
  | .leaf _ => 0
  | .join a b => max a.depth b.depth+1

theorem Tree.depth_lt_labels (t : Tree ι) : t.depth<t.labels.length := by
  induction t with
  | leaf x => simp [depth,labels]
  | join a b ha hb =>
    simp only [depth,labels,𝔉                 ]
    omega

def treeChoices [DecidableEq ι] (S : Finset ι) : ℕ→Finset (Tree ι)
  | 0 => S.image Tree.leaf
  | n+1 => let p := treeChoices S n
           p ∪ (p.product p).image (fun ab => Tree.join ab.1 ab.2)

theorem mem_treeChoices [DecidableEq ι] (S : Finset ι) (n : ℕ) (t : Tree ι)
    (hn : t.depth≤n) (hl : ∀ i∈t.labels, i∈S) : t∈treeChoices S n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf i => exact 𝓍.mpr                ⟨i,hl i (by simp [Tree.labels]),rfl⟩
    | join a b => simp [Tree.depth] at hn
  | succ n ih =>
    cases t with
    | leaf i =>
      exact 𝔧                     _ (ih _ (by simp [Tree.depth]) hl)
    | join a b =>
      simp only [Tree.depth] at hn
      have ha := ih a (by omega) (fun i hi => hl i (by simp [Tree.labels,hi]))
      have hb := ih b (by omega) (fun i hi => hl i (by simp [Tree.labels,hi]))
      exact 𝔦                      _ (𝓍.mpr                ⟨(a,b),𝔀.mpr                  ⟨ha,hb⟩,rfl⟩)

def listChoices {α : Type*} [DecidableEq α] (S : Finset α) : ℕ→Finset (List α)
  | 0 => {[]}
  | k+1 => (S.product (listChoices S k)).image (fun al => al.1::al.2)

theorem mem_listChoices {α : Type*} [DecidableEq α] (S : Finset α) (L : List α)
    (h : ∀ a∈L, a∈S) : L∈listChoices S L.length := by
  induction L with
  | nil => simp [listChoices]
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih (fun x hx => h x (by simp [hx]))
    exact 𝓍.mpr                ⟨(a,L),𝔀.mpr                  ⟨ha,hL⟩,rfl⟩

def forestChoices [DecidableEq ι] (L : List ι) (k : ℕ) : Finset (List (Tree ι)) :=
  listChoices (treeChoices L.toFinset L.length) k

private theorem labels_length_le {ts : List (Tree ι)} {t : Tree ι} (ht : t∈ts) :
    t.labels.length≤(ts.flatMap Tree.labels).length := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    simp only [𝓰                ,𝔉                 ]
    rcases 𝒻.mp             ht with E|H
    · rw [E]; omega
    · exact Nat.le_add_left_of_le (ih H)

theorem mem_forestChoices [DecidableEq ι] (L : List ι) (ts : List (Tree ι))
    (h : (ts.flatMap Tree.labels).Perm L) : ts∈forestChoices L ts.length := by
  apply mem_listChoices
  intro t ht
  apply mem_treeChoices
  · have hh := labels_length_le ht
    rw [h.length_eq] at hh
    exact t.depth_lt_labels.le.trans hh
  · intro i hi
    apply 𝒲.mpr                
    exact h.mem_iff.mp (𝓏.mpr                ⟨t,ht,hi⟩)

def certificate (E : ι→ℕ) (L : List ι) (k : ℕ) (ts : List (Tree ι)) : Prop :=
  (ts.flatMap Tree.labels).Perm L ∧ (∀ t∈ts, t.valid E) ∧
    (ts.map (Tree.exponent E)).Nodup ∧ ts.length=k

theorem weight_iff_finite_forest [DecidableEq ι] (E : ι→ℕ) (L : List ι) (k : ℕ) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=k ↔
      ∃ ts∈forestChoices L k, certificate E L k ts := by
  rw [weight_iff_carry_forest E L k]
  constructor
  · rintro ⟨ts,hl,ht,hn,hk⟩
    exact ⟨ts,hk ▸ mem_forestChoices L ts hl,hl,ht,hn,hk⟩
  · rintro ⟨ts,_,hc⟩
    exact ⟨ts,hc⟩

theorem infinite_fixed_forest {α : Type*} [DecidableEq ι] {X : Set α} (hX : X.Infinite)
    (E : α→ι→ℕ) (L : List ι) (k : ℕ)
    (H : ∀ x∈X, s2 ((L.map fun i => (2:ℕ)^(E x i)).sum)=k) :
    ∃ ts∈forestChoices L k, {x∈X | certificate (E x) L k ts}.Infinite := by
  classical
  by_contra! bad
  apply hX
  apply ((forestChoices L k).finite_toSet.biUnion (fun ts hts => bad ts hts)).subset
  intro x hx
  obtain ⟨ts,hts,hs⟩ := (weight_iff_finite_forest (E x) L k).mp (H x hx)
  exact Set.mem_iUnion₂.mpr ⟨ts,hts,hx,hs⟩

end A261593Carry
end

section
/-! An infinite family of equal-weight binary power sums contains two exponent
assignments whose entire nonnegative arithmetic ray has that same weight. -/

namespace A261593Carry

open OMA.S_oeis_a261593

variable {ι : Type*}

def Tree.first : Tree ι → ι
  | .leaf i => i
  | .join a _ => a.first

def ray (E V : ι→ℕ) (t : ℕ) : ι→ℕ := fun i => E i+t*V i

theorem Tree.exponent_ray (s : Tree ι) (E V : ι→ℕ) (t : ℕ) :
    s.exponent (ray E V t)=s.exponent E+t*V s.first := by
  induction s with
  | leaf i => rfl
  | join a b ha _ =>
    simp only [exponent,first,ha]
    omega

theorem Tree.valid_ray (s : Tree ι) (E V : ι→ℕ) (t : ℕ)
    (h0 : s.valid E) (h1 : s.valid (ray E V 1)) : s.valid (ray E V t) := by
  induction s with
  | leaf => trivial
  | join a b ha hb =>
    obtain ⟨ha0,hb0,e0⟩ := h0
    obtain ⟨ha1,hb1,e1⟩ := h1
    refine ⟨ha ha0 ha1,hb hb0 hb1,?_⟩
    rw [Tree.exponent_ray,Tree.exponent_ray,e0] at e1 ⊢
    have he : V a.first=V b.first := by omega
    rw [he]

theorem certificate_ray {ts : List (Tree ι)} {E V : ι→ℕ} {L : List ι} {k : ℕ}
    (h0 : certificate E L k ts) (h1 : certificate (ray E V 1) L k ts)
    (gap : ∀ a∈ts, ∀ b∈ts, b.exponent E-a.exponent E ≤
      b.exponent (ray E V 1)-a.exponent (ray E V 1)) (t : ℕ) :
    certificate (ray E V t) L k ts := by
  obtain ⟨hp,hv,hn,hk⟩ := h0
  refine ⟨hp,fun a ha => a.valid_ray E V t (hv a ha) (h1.2.1 a ha),?_,hk⟩
  have strict (a b : Tree ι) (ha : a∈ts) (hb : b∈ts) (h : a.exponent E<b.exponent E) :
      a.exponent (ray E V t)<b.exponent (ray E V t) := by
    have G := gap a ha b hb
    simp only [Tree.exponent_ray,one_mul] at G
    have H : V a.first≤V b.first := by omega
    rw [Tree.exponent_ray,Tree.exponent_ray]
    exact 𝓼                          h (𝒵                   t H)
  apply (List.Nodup.of_map _ hn).map_on
  intro a ha b hb he
  apply 𝔷                        hn ha hb
  rcases lt_trichotomy (a.exponent E) (b.exponent E) with H|H|H
  · exact ((strict a b ha hb H).ne he).elim
  · exact H
  · exact ((strict b a hb ha H).ne he.symm).elim

theorem infinite_power_sum_ray {α ν : Type*} [Finite ι] [DecidableEq ι] [Finite ν]
    {X : Set α} (hX : X.Infinite) (extra : α→ν→ℕ)
    (E : α→ι→ℕ) (L : List ι) (k : ℕ)
    (H : ∀ x∈X, s2 ((L.map fun i => (2:ℕ)^(E x i)).sum)=k) :
    ∃ x∈X, ∃ y∈X, x≠y ∧ extra x≤extra y ∧ E x≤E y ∧
      ∀ t : ℕ, s2 ((L.map fun i => (2:ℕ)^(E x i+t*(E y i-E x i))).sum)=k := by
  classical
  obtain ⟨ts,_,hInf⟩ := infinite_fixed_forest hX E L k H
  let f := hInf.natEmbedding {x∈X | certificate (E x) L k ts}
  let p : ℕ→α := fun n => (f n).val
  let gaps (z : α) (ij : Fin ts.length × Fin ts.length) :=
    (ts.get ij.2).exponent (E z)-(ts.get ij.1).exponent (E z)
  let obs (n : ℕ) := (extra (p n),E (p n),gaps (p n))
  obtain ⟨r,s,hrs,hobs⟩ := wellQuasiOrdered_le obs
  let x := p r
  let y := p s
  have hx : x∈X ∧ certificate (E x) L k ts := (f r).property
  have hy : y∈X ∧ certificate (E y) L k ts := (f s).property
  have hs : extra x≤extra y ∧ E x≤E y ∧ gaps x≤gaps y := hobs
  refine ⟨x,hx.1,y,hy.1,fun h => hrs.ne (f.injective (Subtype.ext h)),hs.1,hs.2.1,?_⟩
  intro t
  let V : ι→ℕ := fun i => E y i-E x i
  have eq : ray (E x) V 1=E y := by
    funext i
    simpa only [ray,V,one_mul] using (𝔏                 (hs.2.1 i))
  have G : ∀ a∈ts, ∀ b∈ts, b.exponent (E x)-a.exponent (E x) ≤
      b.exponent (ray (E x) V 1)-a.exponent (ray (E x) V 1) := by
    rw [eq]
    intro a ha b hb
    obtain ⟨i,rfl⟩ := 𝓳.mp                ha
    obtain ⟨j,rfl⟩ := 𝓳.mp                hb
    exact hs.2.2 (i,j)
  have R := certificate_ray hx.2 (by rw [eq]; exact hy.2) G t
  exact (weight_iff_carry_forest (ray (E x) V t) L k).mpr ⟨ts,R⟩

end A261593Carry
end

section
/-! An infinite fixed-weight family of odd squares admits an input-bit ray. -/

namespace A261593Carry

open OMA.S_oeis_a261593

def sparseNumber {m : ℕ} (x : Fin m→ℕ) : ℕ :=
  (((𝓀             m).map x).map fun i => 2^i).sum

def squareLabels (m : ℕ) : List (Fin m × Fin m) :=
  (𝓀             m).flatMap (fun i => (𝓀             m).map (fun j => (i,j)))

private theorem cross_sum {ι : Type*} (L M : List ι) (x : ι→ℕ) :
    ((L.flatMap (fun a => M.map (fun b => (a,b)))).map
      (fun p => (2:ℕ)^(x p.1+x p.2))).sum=
    (L.map (fun i => 2^(x i))).sum*(M.map (fun i => 2^(x i))).sum := by
  have row (a : ι) : (M.map (fun b => 2^(x a+x b))).sum=2^(x a)*(M.map (fun b => 2^(x b))).sum := by
    induction M with
    | nil => simp
    | cons b M ih =>
      simp only [𝒩            ,𝒦            ]
      rw [ih,pow_add,mul_add]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [𝓰                ,𝓸              ,𝓷              ,𝒩            ,𝒦            ,add_mul,ih]
    simpa only [𝓯           ,𝓒                ] using
      congrArg (fun z => z+(L.map (fun i => 2^(x i))).sum*(M.map (fun i => 2^(x i))).sum) (row a)

theorem square_expansion {m : ℕ} (x : Fin m→ℕ) :
    ((squareLabels m).map (fun p => (2:ℕ)^(x p.1+x p.2))).sum=(sparseNumber x)^2 := by
  simpa [squareLabels,sparseNumber,pow_two,𝓯           ,𝓒                ] using
    cross_sum (𝓀             m) (𝓀             m) x

theorem sparse_weight {m : ℕ} {x : Fin m→ℕ} (hx : StrictMono x) : s2 (sparseNumber x)=m := by
  rw [sparseNumber,weight_of_distinct_powers _ ((𝔄                   m).map hx.injective)]
  simp

theorem sparse_odd {k : ℕ} {x : Fin (k+1)→ℕ} (hx : StrictMono x) (hz : x 0=0) : Odd (sparseNumber x) := by
  let L := (𝓀             (k+1)).map x
  have nd : L.Nodup := (𝔄                   _).map hx.injective
  have E : ∑ i ∈ L.toFinset, 2^i=sparseNumber x := 𝓖                 _ nd
  have Q := 𝓥                                      L.toFinset
  rw [E] at Q
  apply 𝒢.mpr          
  apply 𝓈.mpr                                  
  apply 𝓮.mp                 
  apply 𝒲.mp                
  rw [Q]
  exact 𝒲.mpr                 (𝓋.mpr            ⟨0,𝔎                 _,hz⟩)

private theorem realize_indices {m : ℕ} (n : ℕ) (hn : Odd n) (hm : n.bitIndices.length=m) :
    ∃ x : Fin m→ℕ, StrictMono x ∧ (∃ i, x i=0) ∧ sparseNumber x=n := by
  subst m
  refine ⟨n.bitIndices.get,?_,?_,?_⟩
  · intro i j hij
    exact 𝔴.mp                     Nat.bitIndices_sorted.pairwise i j hij
  · apply 𝓳.mp               
    exact 𝓮.mpr                  (𝓈.mp                                   (𝒢.mp           hn))
  · rw [sparseNumber,𝔵                    ,Nat.sum_map_two_pow_bitIndices]

theorem original_infinite_square_ray {k : ℕ}
    (H : {n : ℕ | Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1}.Infinite) :
    ∃ x v : Fin (k+1)→ℕ, StrictMono x ∧ x 0=0 ∧ Monotone v ∧ v 0=0 ∧ v≠0 ∧
      ∀ t : ℕ, let n := sparseNumber (ray x v t)
        Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1 := by
  let X : Set (Fin (k+1)→ℕ) := {x | StrictMono x ∧ x 0=0 ∧ s2 ((sparseNumber x)^2)=k+1}
  have XI : X.Infinite := by
    intro XF
    apply H
    apply (XF.image sparseNumber).subset
    rintro n ⟨ho,hw,hs⟩
    obtain ⟨x,hx,⟨i,hi⟩,he⟩ := realize_indices n ho ((weight_bit_indices n).symm.trans hw)
    have hz : x 0=0 := by have hle := hx.monotone (Fin.zero_le i); omega
    exact ⟨x,⟨hx,hz,he ▸ hs⟩,he⟩
  let extra (x : Fin (k+1)→ℕ) : (Fin (k+1) ⊕ (Fin (k+1) × Fin (k+1)))→ℕ :=
    Sum.elim x (fun ij => x ij.2-x ij.1)
  let E (x : Fin (k+1)→ℕ) (p : Fin (k+1) × Fin (k+1)) := x p.1+x p.2
  have HH (x) (hx : x∈X) :
      s2 (((squareLabels (k+1)).map (fun p => (2:ℕ)^(E x p))).sum)=k+1 := by
    rw [show ((squareLabels (k+1)).map (fun p => (2:ℕ)^(E x p))).sum=(sparseNumber x)^2 from square_expansion x]
    exact hx.2.2
  obtain ⟨x,hx,y,hy,hne,hex,_,hr⟩ := infinite_power_sum_ray XI extra E (squareLabels (k+1)) (k+1) HH
  let v : Fin (k+1)→ℕ := fun i => y i-x i
  have hxy (i) : x i≤y i := hex (.inl i)
  have hmono : Monotone v := by
    intro i j hij
    have G : x j-x i≤y j-y i := hex (.inr (i,j))
    have A := hx.1.monotone hij
    have B := hy.1.monotone hij
    have R := hxy i
    have S := hxy j
    dsimp [v]
    omega
  have vz : v 0=0 := by dsimp [v]; rw [hx.2.1,hy.2.1]
  have vne : v≠0 := by
    intro he
    apply hne
    funext i
    have Q := congrFun he i
    change y i-x i=0 at Q
    have R := hxy i
    omega
  refine ⟨x,v,hx.1,hx.2.1,hmono,vz,vne,?_⟩
  intro t
  have hm : StrictMono (ray x v t) := by
    intro i j hij
    exact 𝓼                          (hx.1 hij) (𝒵                   t (hmono hij.le))
  have hz : ray x v t 0=0 := by simp [ray,hx.2.1,vz]
  refine ⟨sparse_odd hm hz,sparse_weight hm,?_⟩
  rw [←square_expansion]
  have P : (fun p => (2:ℕ)^((ray x v t) p.1+(ray x v t) p.2))=
      (fun p : Fin (k+1) × Fin (k+1) => 2^(E x p+t*(E y p-E x p))) := by
    funext ⟨i,j⟩
    congr 1
    have hi := hxy i
    have hj := hxy j
    have Δ : y i+y j-(x i+x j)=(y i-x i)+(y j-x j) := by omega
    dsimp only [ray,v,E]
    rw [Δ,mul_add]
    omega
  rw [P]
  exact hr t

end A261593Carry
end

section
/-! The original infinitude question is equivalent to a nonconstant polynomial
with odd constant and prescribed coefficient weights before and after squaring. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Carry Polynomial

private noncomputable def slopePolynomial {ι : Type*} (L : List ι) (x v : ι→ℕ) : ℕ[X] :=
  (L.map fun i => 𝒿                   (v i) (2^(x i))).sum

private theorem eval_slopePolynomial {ι : Type*} (L : List ι) (x v : ι→ℕ) (t : ℕ) :
    (slopePolynomial L x v).eval (2^t)=(L.map (fun i => 2^(x i+t*v i))).sum := by
  induction L with
  | nil => simp [slopePolynomial]
  | cons a L ih =>
    change (𝒿                   (v a) (2^(x a))+slopePolynomial L x v).eval (2^t)=_
    rw [𝓻                  ,𝔔                       ,ih,𝒩            ,𝒦            ,pow_add,pow_mul]

private theorem slope_coeff_pos {ι : Type*} (L : List ι) (x v : ι→ℕ) (i : ι) (hi : i∈L) :
    0<(slopePolynomial L x v).coeff (v i) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    change 0<(𝒿                   (v a) (2^(x a))+slopePolynomial L x v).coeff (v i)
    rw [𝓚                   ]
    rcases 𝒻.mp             hi with rfl|h
    · rw [𝓃                        ]
      simp
    · have H := ih h
      omega

private theorem odd_eval_double (P : ℕ[X]) (B : ℕ) : Odd (P.eval (2*B)) ↔ Odd (P.coeff 0) := by
  have E := congrArg (fun Q : ℕ[X] => Q.eval (2*B)) (𝔘                         P)
  simp only [𝓻                  ,𝔓                  ,𝔗                ,𝔖                ] at E
  rw [←E,show 2*B*(P.divX.eval (2*B))=2*(B*(P.divX.eval (2*B))) by ring,
    𝒢          ,𝒢          ]
  omega

private theorem eval_ge_base {P : ℕ[X]} (hP : 0<P.natDegree) {B : ℕ} (hB : 0<B) : B≤P.eval B := by
  have p0 : P≠0 := by rintro rfl; simp at hP
  have lc : 0<P.coeff P.natDegree := 𝒪                  (𝓨.mpr                               p0)
  have hp := 𝒯                    hB (show 1≤P.natDegree by omega)
  rw [pow_one] at hp
  have hm := 𝒽                    (B^P.natDegree) (show 1≤P.coeff P.natDegree by omega)
  rw [one_mul] at hm
  have hs := 𝓢                    (f:=fun i => P.coeff i*B^i) (fun j _ => 𝓶           _)
    (𝔊.mpr                (Nat.lt_succ_self P.natDegree))
  rw [𝓎                           ]
  exact hp.trans (hm.trans hs)

theorem original_infinite_iff_polynomial {k : ℕ} :
    {n : ℕ | Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1}.Infinite ↔
      ∃ P : ℕ[X], 0<P.natDegree ∧ Odd (P.coeff 0) ∧
        coefficientWeight P=k+1 ∧ coefficientWeight (P^2)=k+1 := by
  constructor
  · intro H
    obtain ⟨x,v,_,_,_,_,hv,hall⟩ := original_infinite_square_ray H
    let P := slopePolynomial (𝓀             (k+1)) x v
    have E (t : ℕ) : P.eval (2^t)=sparseNumber (ray x v t) := by
      simpa [P,sparseNumber,ray,𝓯           ,𝓒                ] using
        eval_slopePolynomial (𝓀             (k+1)) x v t
    have pos : ∃ i, 0<v i := by
      by_contra! hn
      exact hv (funext fun i => (Nat.eq_zero_of_le_zero (hn i)))
    obtain ⟨i,hi⟩ := pos
    have hc := slope_coeff_pos (𝓀             (k+1)) x v i (𝔎                 i)
    have hd : 0<P.natDegree := hi.trans_le (𝔒                                  (𝒳            hc))
    have ho : Odd (P.eval (2^1)) := (E 1) ▸ (hall 1).1
    refine ⟨P,hd,(odd_eval_double P 1).mp ho,weight_pair_of_ray P (k+1) ?_⟩
    intro t
    rw [E]
    exact (hall t).2
  · rintro ⟨P,hp,ho,hk,hs⟩
    apply 𝓲                               
    intro N
    let u := N+P.eval 1+(P^2).eval 1
    let t := u+1
    have H := 𝓩                   (n:=t)
    have ht : N<2^t := by dsimp only [t,u] at *; omega
    have K := weight_eval P t (by dsimp only [u,t]; omega)
    have J := weight_eval (P^2) t (by dsimp only [u,t]; omega)
    rw [𝓺                  ] at J
    refine ⟨P.eval (2^t),⟨?_,K.trans hk,J.trans hs⟩,ht.trans_le (eval_ge_base hp (by positivity))⟩
    rw [show t=u+1 from rfl,pow_succ']
    exact (odd_eval_double P (2^u)).mpr ho

end A261593Polynomial
end

section
/-! Coefficient weights of a list of monomials with distinct exponents. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 Polynomial

noncomputable def monomialList (L : List (ℕ×ℕ)) : ℕ[X] :=
  (L.map fun p => 𝒿                   p.1 p.2).sum

theorem monomialList_cons (p : ℕ×ℕ) (L : List (ℕ×ℕ)) :
    monomialList (p::L)=𝒿                   p.1 p.2+monomialList L := rfl

theorem coefficientWeight_add_separate (P Q : ℕ[X])
    (sep : ∀ i, P.coeff i=0 ∨ Q.coeff i=0) :
    coefficientWeight (P+Q)=coefficientWeight P+coefficientWeight Q := by
  let n := P.natDegree+Q.natDegree+(P+Q).natDegree+1
  have z : ∀ _i : ℕ, s2 0=0 := fun _ => by decide
  unfold coefficientWeight
  rw [(P+Q).sum_over_range' z n (by dsimp [n]; omega),
    P.sum_over_range' z n (by dsimp [n]; omega),Q.sum_over_range' z n (by dsimp [n]; omega),
    ←𝔤                     ]
  apply 𝔣                rfl
  intro i _
  rw [𝓚                   ]
  rcases sep i with h|h <;> simp [h,show s2 0=0 by decide]

private theorem coeff_off_list {i : ℕ} (L : List (ℕ×ℕ)) (h : i∉L.map Prod.fst) :
    (monomialList L).coeff i=0 := by
  induction L with
  | nil => simp [monomialList]
  | cons a L ih =>
    simp only [𝒩            ,𝒻            ,not_or] at h
    rw [monomialList_cons,𝓚                   ,𝓃                        ,ih h.2]
    simp [h.1,Ne.symm h.1]

theorem coefficientWeight_monomialList (L : List (ℕ×ℕ)) (h : (L.map Prod.fst).Nodup) :
    coefficientWeight (monomialList L)=(L.map (fun p => s2 p.2)).sum := by
  induction L with
  | nil => simp [monomialList,coefficientWeight]
  | cons p L ih =>
    obtain ⟨hn,ht⟩ := 𝒥.mp               h
    rw [monomialList_cons,coefficientWeight_add_separate,ih ht]
    · simp [coefficientWeight,show s2 0=0 by decide]
    · intro i
      by_cases he : i=p.1
      · subst i
        exact Or.inr (coeff_off_list L hn)
      · left
        simp [𝓃                        ,he,Ne.symm he]

end A261593Polynomial
end

section
/-! The arithmetic inside four consecutive support slopes, after fixing
the nonsimple left endpoint and removing all powers of two from the coefficients. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem three_plus_multiple (c : ℕ) : s2 (3+171*c)≠1 := by
  intro h
  obtain ⟨e,he⟩ := (weight_one_iff _).mp h
  have hd : 3∣(2:ℕ)^e := ⟨1+57*c,by rw [←he]; ring⟩
  have H := Nat.prime_three.dvd_of_dvd_pow hd
  norm_num at H

private theorem classify_three_times {b : ℕ} (hb : Odd b) (v : s2 (3*b)=2) :
    (s2 b=5 → b=171) ∧ (s2 b=6 → b=683) := by
  obtain ⟨j,hj,hw⟩ := odd_binomial_weight_two (h:=1) (by decide) hb v
  constructor
  · intro h
    have E : j=4 := by omega
    rw [hj,E]; decide
  · intro h
    have E : j=5 := by omega
    rw [hj,E]; decide

private theorem sum128_table (B : Fin 128) : let a := 128-(B:ℕ)
    ¬(s2 (a^2)=3 ∧ s2 (a*(B:ℕ))=2 ∧ s2 (1+(B:ℕ))=1) := by
  revert B
  decide +kernel

theorem four_block_core {A B C m n p k : ℕ}
    (hA : Odd A) (hB : Odd B) (hC : Odd C) (wa : 1 < s2 A)
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (M : m=1 → s2 (B^2+A*C)=1)
    (N : n=1 → s2 (A+B*C)=1)
    (P : p=1 → s2 (C^2+B)=1)
    (hk : k=9 ∨ k=10) (hin : s2 A+s2 B+s2 C+1=k)
    (hout : s2 (A^2)+s2 (A*B)+m+n+p+s2 C+1=k) : False := by
  have apos : 0 < A := by have H := 𝒢.mp           hA; omega
  have bpos : 0 < B := by have H := 𝒢.mp           hB; omega
  have cpos : 0 < C := by have H := 𝒢.mp           hC; omega
  have wc := weight_pos_of_pos cpos
  have V := weight_product_ge_two wa bpos
  have U := weight_product_ge_two wa apos
  rw [←pow_two] at U
  by_cases ss : s2 (A^2)=2
  · obtain rfl : A=3 := (odd_square_weight_two_iff hA).mp ss
    have w3 : s2 3=2 := by decide
    by_cases sc : s2 C=1
    · obtain rfl : C=1 := (odd_weight_one_iff hC).mp sc
      have Bne : B≠1 := by
        rintro rfl
        have H : s2 1=1 := by decide
        omega
      have Mne : m≠1 := by
        intro sm
        have H := M sm
        rw [mul_one] at H
        exact Bne ((odd_square_plus_three hB).mp H)
      have v2 : s2 (3*B)=2 := by omega
      have b683 := (classify_three_times hB v2).2 (by omega)
      have Q := P (by omega)
      rw [b683] at Q
      exact (by decide +kernel : s2 (1^2+683)≠1) Q
    · have v2 : s2 (3*B)=2 := by omega
      have b171 := (classify_three_times hB v2).1 (by omega)
      have Q := N (by omega)
      rw [b171] at Q
      exact three_plus_multiple C Q
  · have c1 : s2 C=1 := by omega
    obtain rfl : C=1 := (odd_weight_one_iff hC).mp c1
    have Q := N (by omega)
    rw [mul_one] at Q
    obtain ⟨t,ht⟩ := (weight_one_iff _).mp Q
    have H := complement_weight_equation bpos ht
    have K := weight_pred_of_odd hB
    have T : t=7 := by omega
    rw [T] at ht
    have bsmall : B < 128 := by omega
    have Aeq : A=128-B := by omega
    apply sum128_table ⟨B,bsmall⟩
    change s2 ((128-B)^2)=3 ∧ s2 ((128-B)*B)=2 ∧ s2 (1+B)=1
    rw [←Aeq]
    exact ⟨by omega,by omega,by simpa using P (by omega)⟩

end A261593Weight
end

section
/-! Consecutive and one-hole four-term support exclusions at k=9,10. -/

namespace A261593Weight

open OMA.S_oeis_a261593

def fourAPWeight (a b c d : ℕ) : ℕ :=
  s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (a*d+b*c)+s2 (c^2+2*b*d)+s2 (c*d)+s2 (d^2)

private theorem four_reverse (a b c d : ℕ) : fourAPWeight d c b a=fourAPWeight a b c d := by
  unfold fourAPWeight
  rw [mul_comm d c,mul_comm b a,show 2*d*b=2*b*d by ring,
    show d*a+c*b=a*d+b*c by ring,show 2*c*a=2*a*c by ring]
  omega

private theorem four_left_heavy {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : 1 < s2 a) (hD : s2 d=1) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourAPWeight a b c d=k) : False := by
  obtain ⟨i,A,hAo,rfl⟩ := 𝒜                             (𝒳            ha)
  obtain ⟨j,B,hBo,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨l,C,hCo,rfl⟩ := 𝒜                             (𝒳            hc)
  obtain ⟨q,D,hDo,rfl⟩ := 𝒜                             (𝒳            hd)
  rw [weight_shift] at hD
  obtain rfl : D=1 := (odd_weight_one_iff hDo).mp hD
  let m := s2 ((2^j*B)^2+2*(2^i*A)*(2^l*C))
  let n := s2 ((2^i*A)*(2^q*1)+(2^j*B)*(2^l*C))
  let p := s2 ((2^l*C)^2+2*(2^j*B)*(2^q*1))
  have hpA : 0 < A := by have H := 𝒢.mp           hAo; omega
  have hpB : 0 < B := by have H := 𝒢.mp           hBo; omega
  have hpC : 0 < C := by have H := 𝒢.mp           hCo; omega
  have pm : 0 < m := weight_pos_of_pos (by positivity)
  have pn : 0 < n := weight_pos_of_pos (by positivity)
  have pp : 0 < p := weight_pos_of_pos (by positivity)
  have M : m=1 → s2 (B^2+A*C)=1 := fun h => ((square_and_cross_simple hAo hBo hCo).mp h).2
  have P : p=1 → s2 (C^2+B)=1 := by
    intro h
    simpa only [mul_one] using ((square_and_cross_simple hBo hCo hDo).mp h).2
  have N : n=1 → s2 (A+B*C)=1 := by
    intro h
    have E : (2^i*A)*(2^q*1)+(2^j*B)*(2^l*C)=2^(i+q)*A+2^(j+l)*(B*C) := by
      rw [pow_add,pow_add]; ring
    dsimp only [n] at h
    rw [E] at h
    exact ((simple_sum_odd_parts hAo (hBo.mul hCo)).mp h).2
  have hsum : s2 (A^2)+s2 (A*B)+m+n+p+s2 C+1=k := by
    change s2 ((2^i*A)^2)+s2 ((2^i*A)*(2^j*B))+m+n+p+s2 ((2^l*C)*(2^q*1))+s2 ((2^q*1)^2)=k at hout
    rw [square_weight_shift i A,product_weight_shift i j A B,product_weight_shift l q C 1,
      square_weight_shift q 1] at hout
    simpa only [mul_one,one_pow,show s2 1=1 by decide] using hout
  simp only [weight_shift,show s2 1=1 by decide] at hin hA
  exact four_block_core hAo hBo hCo hA pm pn pp M N P hk hin hsum

theorem four_ap_impossible {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourAPWeight a b c d=k) : False := by
  have Apos := weight_pos_of_pos ha
  have Dpos := weight_pos_of_pos hd
  have M := weight_pos_of_pos (show 0 < b^2+2*a*c by positivity)
  have N := weight_pos_of_pos (show 0 < a*d+b*c by positivity)
  have P := weight_pos_of_pos (show 0 < c^2+2*b*d by positivity)
  by_cases A : s2 a=1
  · by_cases D : s2 d=1
    · have U := weight_mul_of_one A a
      have V := weight_mul_of_one A b
      have W := weight_mul_of_one D c
      have Z := weight_mul_of_one D d
      rw [←pow_two] at U Z
      rw [mul_comm d c] at W
      unfold fourAPWeight at hout
      omega
    · exact four_left_heavy hd hc hb ha (by omega) A hk (by omega) ((four_reverse a b c d).trans hout)
  · by_cases D : s2 d=1
    · exact four_left_heavy ha hb hc hd (by omega) D hk hin hout
    · have UA := weight_product_ge_two (show 1 < s2 a by omega) ha
      have VA := weight_product_ge_two (show 1 < s2 a by omega) hb
      have WD := weight_product_ge_two (show 1 < s2 d by omega) hc
      have ZD := weight_product_ge_two (show 1 < s2 d by omega) hd
      rw [←pow_two] at UA ZD
      rw [mul_comm d c] at WD
      unfold fourAPWeight at hout
      omega

def fourHoleWeight (a b c d : ℕ) : ℕ :=
  s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2+2*a*d)+s2 (b*d)+s2 (c*d)+s2 (d^2)

theorem four_hole_impossible {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hk : k ≤ 10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourHoleWeight a b c d=k) : False := by
  unfold fourHoleWeight at hout
  have U := weight_pos_of_pos (show 0 < a^2 by positivity)
  have V := weight_pos_of_pos (show 0 < a*b by positivity)
  have M := weight_pos_of_pos (show 0 < b^2+2*a*c by positivity)
  have N := weight_pos_of_pos (show 0 < b*c by positivity)
  have P := weight_pos_of_pos (show 0 < c^2+2*a*d by positivity)
  have R := weight_pos_of_pos (show 0 < b*d by positivity)
  have S := weight_pos_of_pos (show 0 < c*d by positivity)
  have T := weight_pos_of_pos (show 0 < d^2 by positivity)
  have Bpos := weight_pos_of_pos hb
  have Dpos := weight_pos_of_pos hd
  have B : s2 b=1 := by
    by_contra h
    have ne : 1 < s2 b := by omega
    have Q := weight_product_ge_two ne ha
    rw [mul_comm b a] at Q
    have H := weight_product_ge_two ne hc
    have J := weight_product_ge_two ne hd
    omega
  have D : s2 d=1 := by
    by_contra h
    have ne : 1 < s2 d := by omega
    have Q := weight_product_ge_two ne hb
    rw [mul_comm d b] at Q
    have H := weight_product_ge_two ne hc
    rw [mul_comm d c] at H
    have J := weight_product_ge_two ne hd
    rw [←pow_two] at J
    omega
  have QA := weight_mul_of_one B a
  have QC := weight_mul_of_one B c
  rw [mul_comm b a] at QA
  omega

end A261593Weight
end

section
/-! All three-term arithmetic-progression cases with two nonsimple endpoints. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem odd_weight_two_form {n : ℕ} (ho : Odd n) (hw : s2 n=2) :
    ∃ r : ℕ, n=1+2^r := by
  have hm := 𝒢.mp           ho
  have hn : 0<n := by omega
  have hr : s2 n=n%2+s2 (n/2) := by
    unfold s2
    rw [𝓠               (by decide : 1<2) hn,𝒦            ]
  obtain ⟨r,h⟩ := (weight_one_iff _).mp (show s2 (n/2)=1 by omega)
  exact ⟨r+1,by rw [pow_succ (2:ℕ) r]; omega⟩

theorem three_ap_middle_heavy {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=s2 a+s2 b+s2 c) :
    1 < s2 b := by
  have ma := weight_pos_of_pos (show 0<a^2 by positivity)
  have mc := weight_pos_of_pos (show 0<c^2 by positivity)
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have bb := weight_pos_of_pos hb
  by_contra! h
  have h1 : s2 b=1 := by omega
  have H1 := weight_mul_of_one h1 a
  have H2 := weight_mul_of_one h1 c
  rw [mul_comm b a] at H1
  omega

theorem three_ap_ten_square_three_two {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c) (hin : s2 a+s2 b+s2 c=10)
    (ua : s2 (a^2)=3) (zc : s2 (c^2)=2)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=10) : False := by
  have hB := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
  have ab := weight_product_ge_two hA hb
  have cb := weight_product_ge_two hC hb
  rw [mul_comm c b] at cb
  have mpos := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have wa : s2 (a*b)=2 := by omega
  have wb : s2 (b*c)=2 := by omega
  have wm : s2 (b^2+2*a*c)=1 := by omega
  obtain ⟨u,A,hAo,rfl⟩ := 𝒜                             (𝒳            ha)
  obtain ⟨v,B,hBo,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨w,C,hCo,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [square_weight_shift] at ua zc
  obtain rfl : C=3 := (odd_square_weight_two_iff hCo).mp zc
  simp only [weight_shift,show s2 3=2 by decide] at hin hA hB
  rw [product_weight_shift] at wa wb
  have v3 : s2 ((2^1+1)*B)=2 := by
    change s2 (3*B)=2
    simpa only [mul_comm B 3] using wb
  obtain ⟨j,hj,hwt⟩ := odd_binomial_weight_two (h:=1) (by decide) hBo v3
  have J1 : 1≤j := by omega
  have J5 : j≤5 := by omega
  have Bs : B=3 ∨ B=11 ∨ B=43 ∨ B=171 ∨ B=683 := by
    rw [hj]
    interval_cases j <;> decide +kernel
  obtain ⟨r,hr⟩ := odd_weight_two_form (hAo.mul hBo) wa
  have M := ((square_and_cross_simple hAo hBo hCo).mp wm).2
  rw [mul_comm A 3] at M
  exact endpoint_inverse_exclusion Bs hr (by omega) ua M

theorem three_ap_heavy_ends_impossible {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  rcases hk with rfl|rfl
  · exact three_ap_nine_heavy_ends ha hb hc hA hC hout
  have u := weight_product_ge_two hA ha
  have v := weight_product_ge_two hA hb
  have w := weight_product_ge_two hC hb
  have z := weight_product_ge_two hC hc
  rw [←pow_two] at u z
  rw [mul_comm c b] at w
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  by_cases U : s2 (a^2)=2
  · by_cases Z : s2 (c^2)=2
    · exact three_ap_ten_both_square_two ha hb hc hin U Z hout
    · have Z3 : s2 (c^2)=3 := by omega
      apply three_ap_ten_square_three_two hc hb ha hC hA (by omega) Z3 U
      rw [show 2*c*a=2*a*c by ring,mul_comm c b,mul_comm b a]
      omega
  · exact three_ap_ten_square_three_two ha hb hc hA hC hin (by omega) (by omega) hout

end A261593Weight
end

section
/-! Exclusion of every arithmetic-progression triple at k=9 and 10. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private def centeredLeaf (t b : ℕ) : Prop :=
  let a := 2^t-b^2
  Odd a → Odd b → 2 ≤ s2 b → 6 ≤ s2 a →
    (s2 a+s2 b+1=9 ∨ s2 a+s2 b+1=10) →
    s2 a ≠ s2 (a^2)+s2 (a*b)+1

private instance (t b : ℕ) : Decidable (centeredLeaf t b) := by
  unfold centeredLeaf
  infer_instance

private theorem centered_table (t : Fin 15) : ∀ b : Fin 128, centeredLeaf t b := by
  fin_cases t <;> decide +kernel

private theorem centered_square_simple {A B : ℕ} (hA : Odd A) (hB : Odd B)
    (wa : 6 ≤ s2 A) (wb : 2 ≤ s2 B) (wt : s2 A+s2 B+1=9 ∨ s2 A+s2 B+1=10)
    (hm : s2 (B^2+A)=1) (eq : s2 A=s2 (A^2)+s2 (A*B)+1) : False := by
  obtain ⟨t,ht⟩ := (weight_one_iff _).mp hm
  have H := complement_weight_equation (show 0<B^2 by
    have := 𝒢.mp           hB
    exact pow_pos (by omega) _) ((add_comm A (B^2)).trans ht)
  have K := weight_pred_of_odd (u:=B^2) hB.pow
  have Q := weight_mul_le B B
  rw [←pow_two] at Q
  have T : t≤14 := by
    by_cases E : s2 B=2
    · rw [E] at Q
      omega
    · have E' : s2 B=3 := by omega
      rw [E'] at Q
      omega
  have P := 𝒯                    (by decide : 0<2) T
  have Bsmall : B<128 := by
    by_contra! hn
    have L := Nat.pow_le_pow_left hn 2
    have O := 𝒢.mp           hA
    omega
  have E : 2^t-B^2=A := by omega
  have F := centered_table ⟨t,by omega⟩ ⟨B,Bsmall⟩
  change Odd (2^t-B^2) → _ at F
  rw [E] at F
  exact F hA hB wb wa wt eq

private theorem centered_square_double {A B : ℕ} (hA : Odd A) (hB : Odd B)
    (wa : s2 A=7) (wb : s2 B=2) (us : s2 (A^2)=3) (vw : s2 (A*B)=2) : False := by
  obtain ⟨h,hh⟩ := odd_weight_two_form hB wb
  have ph : 0<h := by
    by_contra! hz
    have z : h=0 := by omega
    rw [z] at hh
    have O := 𝒢.mp           hB
    norm_num at hh
    omega
  have W : s2 ((2^h+1)*A)=2 := by rw [add_comm (2^h) 1,←hh,mul_comm]; exact vw
  obtain ⟨j,hj,hwt⟩ := odd_binomial_weight_two ph hA W
  have prod : j*h=6 := by omega
  have lh : h≤6 := 𝓫             (by decide) ⟨j,by rw [←prod]; ring⟩
  have lj : j≤6 := 𝓫             (by decide) ⟨h,prod.symm⟩
  have chk : ∀ i l : Fin 7, (l:ℕ)*(i:ℕ)=6 → s2 ((alternatingQuotient i l)^2)≠3 := by
    decide +kernel
  exact chk ⟨h,by omega⟩ ⟨j,by omega⟩ prod (hj ▸ us)

private theorem three_ap_one_simple {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : s2 c=1) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  have hB := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
  have u := weight_product_ge_two hA ha
  have v := weight_product_ge_two hA hb
  rw [←pow_two] at u
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  obtain ⟨i,A,hAo,rfl⟩ := 𝒜                             (𝒳            ha)
  obtain ⟨j,B,hBo,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨l,C,hCo,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [weight_shift] at hC
  obtain rfl : C=1 := (odd_weight_one_iff hCo).mp hC
  let M := s2 ((2^j*B)^2+2*(2^i*A)*(2^l*1))
  change 0<M at m
  rw [square_weight_shift] at u
  rw [product_weight_shift] at v
  simp only [weight_shift,show s2 1=1 by decide] at hin hA hB
  have eq : s2 (A^2)+s2 (A*B)+M=s2 A := by
    rw [square_weight_shift i A,product_weight_shift i j A B,product_weight_shift j l B 1,
      square_weight_shift l 1] at hout
    change s2 (A^2)+s2 (A*B)+M+s2 (B*1)+s2 (1^2)=k at hout
    rw [mul_one,one_pow,show s2 1=1 by decide] at hout
    omega
  have wa5 : 5 ≤ s2 A := by omega
  have u3 : 3 ≤ s2 (A^2) := by
    by_contra! H
    have A3 := (odd_square_weight_two_iff hAo).mp (show s2 (A^2)=2 by omega)
    rw [A3] at wa5
    exact (by decide : ¬5 ≤ s2 3) wa5
  have wa6 : 6 ≤ s2 A := by omega
  by_cases ms : M=1
  · have E := ((square_and_cross_simple hAo hBo hCo).mp ms).2
    rw [mul_one] at E
    exact centered_square_simple hAo hBo wa6 hB (by omega) E (by omega)
  · exact centered_square_double hAo hBo (by omega) (by omega) (by omega) (by omega)

theorem three_ap_impossible {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : k=9 ∨ k=10) (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  have hpa := weight_pos_of_pos ha
  have hpc := weight_pos_of_pos hc
  by_cases A : s2 a=1
  · by_cases C : s2 c=1
    · have B := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
      have P := weight_mul_of_one A b
      have R := weight_mul_of_one C b
      rw [mul_comm c b] at R
      have U := weight_pos_of_pos (show 0<a^2 by positivity)
      have M := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
      have W := weight_pos_of_pos (show 0<c^2 by positivity)
      omega
    · apply three_ap_one_simple hc hb ha (by omega) A hk (by omega)
      rw [show 2*c*a=2*a*c by ring,mul_comm c b,mul_comm b a]
      omega
  · by_cases C : s2 c=1
    · exact three_ap_one_simple ha hb hc (by omega) C hk hin hout
    · exact three_ap_heavy_ends_impossible ha hb hc (by omega) (by omega) hk hin hout

end A261593Weight
end

section
namespace A261593Polynomial
open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem polynomial_of_support_list (P : ℕ[X]) (L : List ℕ) (hn : L.Nodup)
    (hs : L.toFinset=P.support) : P=monomialList (L.map fun i => (i,P.coeff i)) := by
  calc
    P = ∑ i ∈ P.support, 𝒿                   i (P.coeff i) := P.as_sum_support
    _ = _ := by rw [←hs,𝓖                 _ hn]; simp [monomialList,𝓯           ,𝓒                ]

noncomputable def four_ap_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*3,d)]

theorem four_ap_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_ap_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_ap_polynomial s a b c d)^2)=fourAPWeight a b c d := by
  have square : (four_ap_polynomial s a b c d)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(a*d+b*c)), (s*4,c^2+2*b*d), (s*5,2*(c*d)), (s*6,d^2)] := by
    simp only [four_ap_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_ap_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def four_hole_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*4,d)]

theorem four_hole_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_hole_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_hole_polynomial s a b c d)^2)=fourHoleWeight a b c d := by
  have square : (four_hole_polynomial s a b c d)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(b*c)), (s*4,c^2+2*a*d), (s*5,2*(b*d)), (s*6,2*(c*d)), (s*8,d^2)] := by
    simp only [four_hole_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_hole_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def four_hole_reflected_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(s*4,a), (s*3,b), (s*2,c), (0,d)]

theorem four_hole_reflected_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_hole_reflected_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_hole_reflected_polynomial s a b c d)^2)=fourHoleWeight a b c d := by
  have square : (four_hole_reflected_polynomial s a b c d)^2=monomialList [(s*8,a^2), (s*7,2*(a*b)), (s*6,b^2+2*a*c), (s*5,2*(b*c)), (s*4,c^2+2*a*d), (s*3,2*(b*d)), (s*2,2*(c*d)), (0,d^2)] := by
    simp only [four_hole_reflected_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_hole_reflected_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def three_ap_polynomial (s a b c : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c)]

theorem three_ap_polynomial_weights (s a b c : ℕ) (hs : 0 < s) :
    coefficientWeight (three_ap_polynomial s a b c)=s2 a+s2 b+s2 c ∧
    coefficientWeight ((three_ap_polynomial s a b c)^2)=s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2) := by
  have square : (three_ap_polynomial s a b c)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(b*c)), (s*4,c^2)] := by
    simp only [three_ap_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [three_ap_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

end A261593Polynomial
end

section
/-! A two-term polynomial gives exactly the odd two-factor residual problem. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem two_support_pair {P : ℕ[X]} {k : ℕ} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=2) (hw : coefficientWeight P=k) (hs : coefficientWeight (P^2)=k) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ s2 a+s2 b=k ∧ s2 (a^2)+s2 (a*b)+s2 (b^2)=k := by
  have zp := 𝒢.mp           h0
  have hz : 0∈P.support := 𝒞.mpr                          (by omega)
  obtain ⟨x,hx,hz',hm,hsurj⟩ := ordered_support (k:=1) P.support hc hz
  let u := x 1
  have hu : 0 < u := by
    have H := hx (show (0 : Fin 2)<1 by decide)
    rw [hz'] at H
    exact H
  have he : ([0,u] : List ℕ).toFinset=P.support := by
    ext z
    constructor
    · intro h
      simp at h
      rcases h with rfl|rfl
      · exact hz
      · exact hm 1
    · intro h
      obtain ⟨i,hi⟩ := hsurj z h
      rw [←hi]
      fin_cases i <;> simp [u,hz']
  let a := P.coeff 0
  let b := P.coeff u
  have bp : 0 < b := 𝒪                  (𝒞.mp                          (hm 1))
  have PE : P=monomialList [(0,a),(u,b)] := by
    simpa only [𝒩            ,𝒬           ,a,b] using polynomial_of_support_list P [0,u]
      (by simp [𝒥              ]; omega) he
  have SQ : (monomialList [(0,a),(u,b)])^2=monomialList [(0,a^2),(u,2*(a*b)),(u+u,b^2)] := by
    simp only [monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  rw [PE] at hw hs
  rw [SQ] at hs
  have W := coefficientWeight_monomialList [(0,a),(u,b)] (by simp [𝒥              ]; omega)
  have Q := coefficientWeight_monomialList [(0,a^2),(u,2*(a*b)),(u+u,b^2)] (by simp [𝒥              ]; omega)
  simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight] at W Q
  have hin : s2 a+s2 b=k := by omega
  have hout : s2 (a^2)+s2 (a*b)+s2 (b^2)=k := by omega
  obtain ⟨j,B,hBo,hB⟩ := 𝒜                             (𝒳            bp)
  rw [hB,weight_shift] at hin
  rw [hB,square_weight_shift,show a*(2^j*B)=2^j*(a*B) by ring,weight_shift] at hout
  exact ⟨a,B,h0,hBo,hin,hout⟩

end A261593Polynomial
end

section
/-! A witness polynomial with k nine or ten cannot have three support exponents. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

private theorem three_raw_nonap {u v a b c : ℕ} (hu : 0 < u) (hv : u < v) (hna : v≠u*2) :
    let P := monomialList [(0,a),(u,b),(v,c)]
    coefficientWeight (P^2)=s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2) := by
  dsimp only
  have E : (monomialList [(0,a),(u,b),(v,c)])^2=monomialList
      [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(u+u,b^2),(u+v,2*(b*c)),(v+v,c^2)] := by
    simp only [monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  rw [E,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
  simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,double_weight]
  omega

theorem three_support_impossible {P : ℕ[X]} {k : ℕ} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=3) (hk : k=9 ∨ k=10) (hw : coefficientWeight P=k)
    (hs : coefficientWeight (P^2)=k) : False := by
  have zp := 𝒢.mp           h0
  have hz : 0∈P.support := 𝒞.mpr                          (by omega)
  obtain ⟨u,v,hu,hv,H⟩ := support_3_ordered P.support hc hz
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  have ha : 0 < a := 𝒪                  (𝒞.mp                          hz)
  have hb : 0 < b := 𝒪                  (𝒞.mp                          (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := 𝒪                  (𝒞.mp                          (show v∈P.support by rw [H]; simp))
  have PE : P=monomialList [(0,a),(u,b),(v,c)] := by
    simpa only [𝒩            ,𝒬           ,a,b,c] using polynomial_of_support_list P
      [0,u,v] (by simp [𝒥              ]; omega) H.symm
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c)] (by simp [𝒥              ]; omega)
  change coefficientWeight (monomialList [(0,a),(u,b),(v,c)])=s2 a+(s2 b+(s2 c+0)) at Win
  have hin : s2 a+s2 b+s2 c=k := by omega
  by_cases He : v=u*2
  · have Q := (three_ap_polynomial_weights u a b c hu).2
    change coefficientWeight ((monomialList [(0,a),(u,b),(u*2,c)])^2)=_ at Q
    rw [←He] at Q
    exact three_ap_impossible ha hb hcp hk hin (Q.symm.trans hs)
  · have Q := three_raw_nonap (a:=a) (b:=b) (c:=c) hu hv He
    exact three_distinct_pair_sums_impossible ha hb hcp (by omega) (Q.symm.trans (hs.trans hin.symm))

end A261593Polynomial
end

section
/-! Four and five strictly increasing slopes with a small sumset. -/

namespace A261593Weight

def supportSums (s : List ℕ) : Finset ℕ := (s.flatMap fun x => s.map (x + ·)).toFinset

private theorem mem_supportSums {s : List ℕ} {x y : ℕ} (hx : x∈s) (hy : y∈s) :
    x+y∈supportSums s := by
  exact 𝒲.mpr                 (𝓏.mpr                ⟨x,hx,𝓋.mpr            ⟨y,hy,rfl⟩⟩)

private theorem excess4_2 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, c, (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 9 ≤ _ at hbound
  omega

private theorem excess4_4 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, c, (a + a), (a + b), (a + c), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + a), (a + b), (a + c), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 9 ≤ _ at hbound
  omega

private theorem excess4_5 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, (a + a), (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, (a + a), (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 9 ≤ _ at hbound
  omega

theorem four_support_shapes {a b c : ℕ}
    (h0 : 0<a) (h1 : a<b) (h2 : b<c)
    (hc : (supportSums [0, a, b, c]).card≤8) :
    (b=2*a ∧ c=3*a) ∨ (b=2*a ∧ c=4*a) ∨ (a=2*(b-a) ∧ b=3*(b-a) ∧ c=4*(b-a)) := by
  by_cases h0_0 : b = (a + a)
  ·
    by_cases h1_0 : c = (a + b)
    ·
      omega
    ·
      by_cases h1_1 : c = (b + b)
      ·
        omega
      ·
        exfalso
        apply excess4_2 hc
        simp [𝒥              ]
        omega
  ·
    by_cases h0_1 : (a + c) = (b + b)
    ·
      by_cases h1_0 : b = (a + a)
      ·
        omega
      ·
        by_cases h1_1 : c = (a + a)
        ·
          omega
        ·
          exfalso
          apply excess4_4 hc
          simp [𝒥              ]
          omega
    ·
      exfalso
      apply excess4_5 hc
      simp [𝒥              ]
      omega

private theorem excess5_2 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, d, (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, d, (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_3 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, (a + a), (a + c), (b + b), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + a), (a + c), (b + b), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_5 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, d, (a + b), (a + c), (a + d), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, d, (a + b), (a + c), (a + d), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_6 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, (a + b), (a + c), (a + d), (b + b), (b + d), (c + c), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, (a + b), (a + c), (a + d), (b + b), (b + d), (c + c), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_7 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, (a + b), (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + b), (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [𝒲                ,𝒻            ,𝒾               ,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := 𝒸                   hs
  rw [𝒴                           hnd] at hbound
  change 11 ≤ _ at hbound
  omega

theorem five_support_shapes {a b c d : ℕ}
    (h0 : 0<a) (h1 : a<b) (h2 : b<c) (h3 : c<d)
    (hc : (supportSums [0, a, b, c, d]).card≤10) :
    (b=2*a ∧ c=3*a ∧ d=4*a) ∨ (b=2*a ∧ c=3*a ∧ d=5*a) ∨
      (a=2*(b-a) ∧ b=3*(b-a) ∧ c=4*(b-a) ∧ d=5*(b-a)) := by
  by_cases h0_0 : c = (a + b)
  ·
    by_cases h1_0 : b = (a + a)
    ·
      by_cases h2_0 : d = (a + c)
      ·
        omega
      ·
        by_cases h2_1 : d = (b + c)
        ·
          omega
        ·
          exfalso
          apply excess5_2 hc
          simp [𝒥              ]
          omega
    ·
      exfalso
      apply excess5_3 hc
      simp [𝒥              ]
      omega
  ·
    by_cases h0_1 : (a + d) = (b + c)
    ·
      by_cases h1_0 : (a + c) = (b + b)
      ·
        by_cases h2_0 : c = (a + b)
        ·
          omega
        ·
          by_cases h2_1 : d = (a + b)
          ·
            omega
          ·
            exfalso
            apply excess5_5 hc
            simp [𝒥              ]
            omega
      ·
        exfalso
        apply excess5_6 hc
        simp [𝒥              ]
        omega
    ·
      exfalso
      apply excess5_7 hc
      simp [𝒥              ]
      omega

end A261593Weight
end

section
/-! Four arbitrary positive coefficients force a square sumset of at most k−2. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial
open scoped Pointwise

theorem list_sumset (L : List ℕ) : supportSums L=L.toFinset+L.toFinset := by
  ext n
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := 𝓏.mp                (𝒲.mp                 h)
    obtain ⟨b,hb,he⟩ := 𝓋.mp            hb
    exact 𝓊.mpr              ⟨a,𝒲.mpr                 ha,b,𝒲.mpr                 hb,he⟩
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := 𝓊.mp              h
    exact 𝒲.mpr                 (𝓏.mpr                ⟨a,𝒲.mp                 ha,
      𝓋.mpr            ⟨b,𝒲.mp                 hb,rfl⟩⟩)

theorem coeff_monomialList (L : List (ℕ×ℕ)) (n : ℕ) : (monomialList L).coeff n=
    (L.map (fun p => if p.1=n then p.2 else 0)).sum := by
  induction L with
  | nil => simp [monomialList]
  | cons a L ih => simp [monomialList_cons,𝓃                        ,ih]

noncomputable def fourMonomials (u v w a b c d : ℕ) := monomialList [(0,a),(u,b),(v,c),(w,d)]

private noncomputable def rawFourSquare (u v w a b c d : ℕ) := monomialList [
  (0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),
  (u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)]

private theorem raw_square (u v w a b c d : ℕ) :
    (fourMonomials u v w a b c d)^2=rawFourSquare u v w a b c d := by
  simp only [fourMonomials,rawFourSquare,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
    ←𝒱                                 ,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
  ring

private theorem four_outer_coeffs {u v w : ℕ} (h0 : 0<u) (h1 : u<v) (h2 : v<w) (a b c d : ℕ) :
    let Q := (fourMonomials u v w a b c d)^2
    Q.coeff 0=a^2 ∧ Q.coeff u=2*(a*b) ∧ Q.coeff (v+w)=2*(c*d) ∧ Q.coeff (w+w)=d^2 := by
  dsimp only
  rw [raw_square]
  simp only [rawFourSquare,coeff_monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ]
  simp (disch := omega) only [if_pos,if_neg,if_true,add_zero,zero_add] <;> simp

theorem four_outer_budget {u v w a b c d k : ℕ} (h0 : 0<u) (h1 : u<v) (h2 : v<w)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=k) :
    (supportSums [0,u,v,w]).card+2≤k := by
  let P := fourMonomials u v w a b c d
  let S := ( [0,u,v,w] : List ℕ).toFinset
  have sp : P.support=S := by
    ext j
    rw [𝒞                         ]
    simp only [P,fourMonomials,coeff_monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ]
    simp [S]
    omega
  have sq : (P^2).support=supportSums [0,u,v,w] := by rw [square_support,sp,list_sumset]
  let T : Finset ℕ := {0,u,v+w,w+w}
  obtain ⟨e0,e1,e2,e3⟩ := four_outer_coeffs h0 h1 h2 a b c d
  change (P^2).coeff 0=a^2 at e0
  change (P^2).coeff u=2*(a*b) at e1
  change (P^2).coeff (v+w)=2*(c*d) at e2
  change (P^2).coeff (w+w)=d^2 at e3
  have sub : T⊆(P^2).support := by
    intro i hi
    apply 𝒞.mpr                         
    simp [T] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [e0]; positivity
    · rw [e1]; positivity
    · rw [e2]; positivity
    · rw [e3]; positivity
  have n0 : (0:ℕ)∉({u,v+w,w+w} : Finset ℕ) := by
    simp only [𝔇                ,𝓣                   ]; omega
  have n1 : u∉({v+w,w+w} : Finset ℕ) := by
    simp only [𝔇                ,𝓣                   ]; omega
  have n2 : v+w∉({w+w} : Finset ℕ) := by
    simp only [𝓣                   ]; omega
  have tcard : T.card=4 := by
    dsimp only [T]
    rw [𝓁                            n0,𝓁                            n1,𝓁                            n2,
      𝔮                    ]
  have budget := coefficient_budget (P^2) T sub
  have Ts : (∑ i ∈ T,s2 ((P^2).coeff i))=s2 (a^2)+s2 (a*b)+s2 (c*d)+s2 (d^2) := by
    dsimp only [T]
    rw [𝓬                 n0,𝓬                 n1,𝓬                 n2,𝔞                   ,
      e0,e1,e2,e3,double_weight,double_weight]
    omega
  rw [Ts,tcard,sq] at budget
  have hCard : 4=S.card := by
    simp [S,𝓁                           ,show 0≠u by omega,show 0≠v by omega,show 0≠w by omega,
      show u≠v by omega,show u≠w by omega,show v≠w by omega]
  have L := sumset_card_lower S (show 0∈S by simp [S])
  rw [←hCard] at L
  change 2*4-1≤(S+S).card at L
  have eqSet : S+S=supportSums [0,u,v,w] := (list_sumset _).symm
  rw [eqSet] at L
  change coefficientWeight (P^2)=k at hout
  have Q := four_blocks_surplus ha hb hc hd
    (t:=(supportSums [0,u,v,w]).card-4) (by omega) (by omega)
  omega

end A261593Polynomial
end

section
/-! Polynomial-level exclusion of every four-element support for k=9 and k=10. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem four_support_impossible {P : ℕ[X]} {k : ℕ} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=4) (hk : k=9 ∨ k=10) (hw : coefficientWeight P=k)
    (hs : coefficientWeight (P^2)=k) : False := by
  have zp := 𝒢.mp           h0
  have hz : 0∈P.support := 𝒞.mpr                          (by omega)
  obtain ⟨u,v,w,hu,hv,hw',H⟩ := support_4_ordered P.support hc hz
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  let d := P.coeff w
  have ha : 0 < a := 𝒪                  (𝒞.mp                          hz)
  have hb : 0 < b := 𝒪                  (𝒞.mp                          (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := 𝒪                  (𝒞.mp                          (show v∈P.support by rw [H]; simp))
  have hd : 0 < d := 𝒪                  (𝒞.mp                          (show w∈P.support by rw [H]; simp))
  have PE : P=fourMonomials u v w a b c d := by
    simpa only [fourMonomials,𝒩            ,𝒬           ,a,b,c,d] using polynomial_of_support_list P
      [0,u,v,w] (by simp [𝒥              ]; omega) H.symm
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c),(w,d)] (by simp [𝒥              ]; omega)
  change coefficientWeight (fourMonomials u v w a b c d)=s2 a+(s2 b+(s2 c+(s2 d+0))) at Win
  have hin : s2 a+s2 b+s2 c+s2 d=k := by omega
  have bd := four_outer_budget hu hv hw' ha hb hcp hd hin hs
  rcases four_support_shapes hu hv hw' (by omega) with ⟨e,f⟩|⟨e,f⟩|⟨e,f,g⟩
  · have eq : four_ap_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_ap_polynomial,fourMonomials,show u*2=v by omega,show u*3=w by omega]
    have Q := (four_ap_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact four_ap_impossible ha hb hcp hd hk hin (Q.symm.trans hs)
  · have eq : four_hole_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_hole_polynomial,fourMonomials,show u*2=v by omega,show u*4=w by omega]
    have Q := (four_hole_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact four_hole_impossible ha hb hcp hd (by omega) hin (Q.symm.trans hs)
  · let s := v-u
    have eq : four_hole_reflected_polynomial s d c b a=fourMonomials u v w a b c d := by
      simp only [four_hole_reflected_polynomial,fourMonomials,
        show s*2=u by dsimp [s]; omega,show s*3=v by dsimp [s]; omega,show s*4=w by dsimp [s]; omega,
        monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
      ac_rfl
    have Q := (four_hole_reflected_polynomial_weights s d c b a (by dsimp [s]; omega)).2
    rw [eq] at Q
    exact four_hole_impossible hd hcp hb ha (by omega) (by omega) (Q.symm.trans hs)

end A261593Polynomial
end

section
/-! Arithmetic certificates for the five-term progression branch. These are
auxiliary lemmas; the full carry/polynomial finiteness proof is separate. -/
namespace A261593Weight

open OMA.S_oeis_a261593

def FiveValuations (a b c d e : ℕ) : Prop :=
  2*b=a+c+1 ∧ a+d=b+c ∧ b+e=c+d ∧ 2*d=e+c+1

theorem three_valuation_equalities {a b c d e : ℕ}
    (h : (2*b=a+c+1 ∧ a+d=b+c ∧ b+e=c+d) ∨
      (2*b=a+c+1 ∧ a+d=b+c ∧ 2*d=e+c+1) ∨
      (2*b=a+c+1 ∧ b+e=c+d ∧ 2*d=e+c+1) ∨
      (a+d=b+c ∧ b+e=c+d ∧ 2*d=e+c+1)) : FiveValuations a b c d e := by
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h4⟩ | ⟨h1,h3,h4⟩ | ⟨h2,h3,h4⟩
  all_goals exact ⟨by omega,by omega,by omega,by omega⟩

theorem five_central_exponents {a b c d e : ℕ} (h : FiveValuations a b c d e) :
    a+e=2*c ∧ b+d=2*c+1 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  constructor <;> omega

theorem five_central_coefficient {a b c d e : ℕ} (h : FiveValuations a b c d e) (u : ℕ) :
    (2^c*u)^2+2*2^a*2^e+2*2^b*2^d=2^(2*c)*(u^2+6) := by
  obtain ⟨hae,hbd⟩ := five_central_exponents h
  have hAE : 2^a*2^e=2^(2*c) := by rw [← pow_add,hae]
  have hBD : 2^b*2^d=2^(2*c+1) := by rw [← pow_add,hbd]
  have hC : (2^c)^2=2^(2*c) := by rw [← pow_mul,Nat.mul_comm c 2]
  calc
    _ = (2^c)^2*u^2+2*(2^a*2^e)+2*(2^b*2^d) := by ring
    _ = 2^(2*c)*u^2+2*2^(2*c)+2*2^(2*c+1) := by rw [hC,hAE,hBD]
    _ = _ := by rw [pow_succ]; ring

theorem five_central_weight {a b c d e : ℕ} (h : FiveValuations a b c d e) (u : ℕ) :
    s2 ((2^c*u)^2+2*2^a*2^e+2*2^b*2^d)=s2 (u^2+6) := by
  rw [five_central_coefficient h,weight_shift]

theorem mersenne_from_weight {u : ℕ} (h : s2 (u+1)=1) :
    ∃ t : ℕ, u=2^t-1 ∧ s2 u=t := by
  obtain ⟨t,ht⟩ := (weight_one_iff (u+1)).1 h
  have he : u=2^t-1 := by omega
  exact ⟨t,he,he ▸ mersenne_weight t⟩

theorem five_middle_odd_part {u : ℕ} (hs : s2 (u+1)=1) (hw : s2 u=5 ∨ s2 u=6) :
    u=31 ∨ u=63 := by
  obtain ⟨t,hu,ht⟩ := mersenne_from_weight hs
  rcases hw with hw | hw
  · left
    have he : t=5 := by omega
    norm_num [he] at hu
    exact hu
  · right
    have he : t=6 := by omega
    norm_num [he] at hu
    exact hu

theorem five_middle_weight_excess {a b c d e u : ℕ} (h : FiveValuations a b c d e)
    (hs : s2 (u+1)=1) (hw : s2 u=5 ∨ s2 u=6) :
    2 < s2 ((2^c*u)^2+2*2^a*2^e+2*2^b*2^d) := by
  rw [five_central_weight h]
  rcases five_middle_odd_part hs hw with rfl | rfl <;> decide

theorem binomial_plus_thirtyone (h : ℕ) : s2 ((1+2^h)+31)=1 ↔ h=5 := by
  have he : (1+2^h)+31=2^5*1+2^h*1 := by norm_num; omega
  rw [he,simple_sum_odd_parts (by decide : Odd 1) (by decide : Odd 1)]
  have hs : s2 (1+1)=1 := by decide
  simp only [hs,and_true]
  omega

theorem exceptional_five_middle : s2 (33^2+31)≠1 := by decide

end A261593Weight
end

section
/-! The five-term progression case with four simple outer input coefficients.
The middle coefficient may have any positive odd part and any binary shift. -/
namespace A261593Weight

open OMA.S_oeis_a261593

def fiveSquareWeight (A B C D E : ℕ) : ℕ :=
  s2 (A^2)+s2 (2*A*B)+s2 (B^2+2*A*C)+s2 (2*A*D+2*B*C)+
  s2 (C^2+2*A*E+2*B*D)+s2 (2*B*E+2*C*D)+s2 (D^2+2*C*E)+
  s2 (2*D*E)+s2 (E^2)

private theorem at_least_three_simple (w x y z t : ℕ)
    (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (small : w+x+y+z+t ≤ 6) :
    (w=1 ∧ x=1 ∧ y=1) ∨ (w=1 ∧ x=1 ∧ z=1) ∨
      (w=1 ∧ y=1 ∧ z=1) ∨ (x=1 ∧ y=1 ∧ z=1) := by omega

private theorem weight_power (a : ℕ) : s2 (2^a)=1 :=
  (weight_one_iff _).2 ⟨a,rfl⟩

private theorem weight_square_power (a : ℕ) : s2 ((2^a)^2)=1 := by
  rw [← pow_mul]
  exact weight_power _

private theorem weight_double_power_product (a b : ℕ) : s2 (2*2^a*2^b)=1 := by
  rw [mul_assoc,double_weight,← pow_add]
  exact weight_power _

theorem five_ap_outer_powers_impossible (a b c d e u k : ℕ) (hu : Odd u)
    (hk : k=9 ∨ k=10) (hin : s2 u+4=k)
    (hout : fiveSquareWeight (2^a) (2^b) (2^c*u) (2^d) (2^e)=k) : False := by
  have up : 0 < u := by have := 𝒢.mp           hu; omega
  let w2 := s2 ((2^b)^2+2*2^a*(2^c*u))
  let w3 := s2 (2*2^a*2^d+2*2^b*(2^c*u))
  let w4 := s2 ((2^c*u)^2+2*2^a*2^e+2*2^b*2^d)
  let w5 := s2 (2*2^b*2^e+2*(2^c*u)*2^d)
  let w6 := s2 ((2^d)^2+2*(2^c*u)*2^e)
  have p2 : 1 ≤ w2 := weight_pos_of_pos (by positivity)
  have p3 : 1 ≤ w3 := weight_pos_of_pos (by positivity)
  have p4 : 1 ≤ w4 := weight_pos_of_pos (by positivity)
  have p5 : 1 ≤ w5 := weight_pos_of_pos (by positivity)
  have p6 : 1 ≤ w6 := weight_pos_of_pos (by positivity)
  unfold fiveSquareWeight at hout
  rw [weight_square_power a,weight_double_power_product a b,
    weight_double_power_product d e,weight_square_power e] at hout
  change 1+1+w2+w3+w4+w5+w6+1+1=k at hout
  have small : w2+w3+w5+w6+w4 ≤ 6 := by omega
  have cap : w4 ≤ 2 := by omega
  have middle : s2 u=5 ∨ s2 u=6 := by omega
  have force2 : w2=1 → 2*b=a+c+1 ∧ s2 (u+1)=1 := by
    intro h
    have hh := (square_and_cross_simple (a:=1) (b:=1) (c:=u)
      (u:=a) (v:=b) (w:=c) (by decide : Odd 1) (by decide : Odd 1) hu).1
      (by simpa only [mul_one] using h)
    simpa only [one_pow,one_mul,add_comm 1 u] using hh
  have force3 : w3=1 → a+d=b+c ∧ s2 (u+1)=1 := by
    intro h
    have he : 2*2^a*2^d+2*2^b*(2^c*u)=2*(2^(a+d)*1+2^(b+c)*u) := by
      rw [pow_add,pow_add]
      ring
    change s2 (2*2^a*2^d+2*2^b*(2^c*u))=1 at h
    rw [he,double_weight] at h
    have hh := (simple_sum_odd_parts (u:=a+d) (v:=b+c) (a:=1) (b:=u)
      (by decide : Odd 1) hu).1 h
    simpa only [add_comm 1 u] using hh
  have force5 : w5=1 → b+e=c+d ∧ s2 (u+1)=1 := by
    intro h
    have he : 2*2^b*2^e+2*(2^c*u)*2^d=2*(2^(b+e)*1+2^(c+d)*u) := by
      rw [pow_add,pow_add]
      ring
    change s2 (2*2^b*2^e+2*(2^c*u)*2^d)=1 at h
    rw [he,double_weight] at h
    have hh := (simple_sum_odd_parts (u:=b+e) (v:=c+d) (a:=1) (b:=u)
      (by decide : Odd 1) hu).1 h
    simpa only [add_comm 1 u] using hh
  have force6 : w6=1 → 2*d=e+c+1 ∧ s2 (u+1)=1 := by
    intro h
    have hh := (square_and_cross_simple (a:=u) (b:=1) (c:=1)
      (u:=c) (v:=d) (w:=e) hu (by decide : Odd 1) (by decide : Odd 1)).1
      (by simpa only [mul_one] using h)
    simpa only [one_pow,mul_one,add_comm 1 u,add_comm c e] using hh
  have val : FiveValuations a b c d e ∧ s2 (u+1)=1 := by
    rcases at_least_three_simple w2 w3 w5 w6 w4 p2 p3 p5 p6 p4 small with h|h|h|h
    · obtain ⟨h2,hs⟩ := force2 h.1
      exact ⟨three_valuation_equalities (Or.inl ⟨h2,(force3 h.2.1).1,(force5 h.2.2).1⟩),hs⟩
    · obtain ⟨h2,hs⟩ := force2 h.1
      exact ⟨three_valuation_equalities (Or.inr (Or.inl ⟨h2,(force3 h.2.1).1,(force6 h.2.2).1⟩)),hs⟩
    · obtain ⟨h2,hs⟩ := force2 h.1
      exact ⟨three_valuation_equalities (Or.inr (Or.inr (Or.inl ⟨h2,(force5 h.2.1).1,(force6 h.2.2).1⟩))),hs⟩
    · obtain ⟨h3,hs⟩ := force3 h.1
      exact ⟨three_valuation_equalities (Or.inr (Or.inr (Or.inr ⟨h3,(force5 h.2.1).1,(force6 h.2.2).1⟩))),hs⟩
  have contradiction := five_middle_weight_excess val.1 val.2 middle
  change 2 < w4 at contradiction
  omega

end A261593Weight
end

section
/-! Exclude the normalized one-exception branch of the five-term progression.
The reflected branch follows by reversing the five input coefficients. -/
namespace A261593Weight

open OMA.S_oeis_a261593

theorem five_ap_one_exception_core (a b c d e u v : ℕ) (hu : Odd u) (hv : Odd v)
    (wu : s2 u=2) (wv : s2 v=5)
    (simple2 : s2 ((2^b*u)^2+2*2^a*(2^c*v))=1)
    (simple5 : s2 (2*(2^b*u)*2^e+2*(2^c*v)*2^d)=1)
    (simple6 : s2 ((2^d)^2+2*(2^c*v)*2^e)=1) : False := by
  have vsucc : s2 (v+1)=1 := by
    have h := (square_and_cross_simple (a:=v) (b:=1) (c:=1)
      (u:=c) (v:=d) (w:=e) hv (by decide : Odd 1) (by decide : Odd 1)).1
      (by simpa only [mul_one] using simple6)
    simpa only [one_pow,mul_one,add_comm 1 v] using h.2
  have v31 : v=31 := by
    obtain ⟨t,he,ht⟩ := mersenne_from_weight vsucc
    have he5 : t=5 := by omega
    norm_num [he5] at he
    exact he
  subst v
  have uplus : s2 (u+31)=1 := by
    have he : 2*(2^b*u)*2^e+2*(2^c*31)*2^d=
        2*(2^(b+e)*u+2^(c+d)*31) := by
      rw [pow_add,pow_add]
      ring
    rw [he,double_weight] at simple5
    exact ((simple_sum_odd_parts (u:=b+e) (v:=c+d) hu (by decide : Odd 31)).1 simple5).2
  have u33 : u=33 := by
    obtain ⟨h,he⟩ := odd_weight_two_form hu wu
    have hh : s2 ((1+2^h)+31)=1 := by rw [← he]; exact uplus
    have h5 := (binomial_plus_thirtyone h).1 hh
    norm_num [h5] at he
    exact he
  subst u
  have h := (square_and_cross_simple (a:=1) (b:=33) (c:=31)
    (u:=a) (v:=b) (w:=c) (by decide : Odd 1) (by decide : Odd 33) (by decide : Odd 31)).1
    (by simpa only [mul_one] using simple2)
  have forbidden : s2 (33^2+31)=1 := by simpa only [one_mul] using h.2
  exact exceptional_five_middle forbidden

theorem five_square_weight_reflection (A B C D E : ℕ) :
    fiveSquareWeight E D C B A=fiveSquareWeight A B C D E := by
  simp only [fiveSquareWeight]
  ac_rfl

end A261593Weight
end

section
/-! Complete coefficient-level exclusion of every five-term arithmetic
progression at binary weight nine or ten. No carry-template assumption is
introduced here; the polynomial-support bridge is a separate theorem. -/
namespace A261593Weight

open OMA.S_oeis_a261593

private theorem simple_square_weight {A : ℕ} (h : s2 A=1) : s2 (A^2)=1 := by
  rw [pow_two]
  exact (weight_mul_one_iff A A).2 ⟨h,h⟩

private theorem simple_outer_product {A : ℕ} (h : s2 A=1) (B : ℕ) :
    s2 (2*A*B)=s2 B := by
  rw [mul_assoc,double_weight]
  exact weight_mul_of_one h B

private theorem all_four_outer_simple {A B C D E k : ℕ} (hc : 0 < C)
    (hk : k=9 ∨ k=10) (hin : s2 A+s2 B+s2 C+s2 D+s2 E=k)
    (hout : fiveSquareWeight A B C D E=k)
    (ha : s2 A=1) (hb : s2 B=1) (hd : s2 D=1) (he : s2 E=1) : False := by
  obtain ⟨a,rfl⟩ := (weight_one_iff A).1 ha
  obtain ⟨b,rfl⟩ := (weight_one_iff B).1 hb
  obtain ⟨d,rfl⟩ := (weight_one_iff D).1 hd
  obtain ⟨e,rfl⟩ := (weight_one_iff E).1 he
  obtain ⟨c,u,hu,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [ha,hb,weight_shift,hd,he] at hin
  exact five_ap_outer_powers_impossible a b c d e u k hu hk (by omega) hout

private theorem one_outer_exception {A B C D E k : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (he : 0 < E)
    (hk : k=9 ∨ k=10) (hin : s2 A+s2 B+s2 C+s2 D+s2 E=k)
    (hout : fiveSquareWeight A B C D E=k)
    (aSimple : s2 A=1) (dSimple : s2 D=1) (eSimple : s2 E=1)
    (bHeavy : s2 B≠1) : False := by
  let w2 := s2 (B^2+2*A*C)
  let w3 := s2 (2*A*D+2*B*C)
  let w4 := s2 (C^2+2*A*E+2*B*D)
  let w5 := s2 (2*B*E+2*C*D)
  let w6 := s2 (D^2+2*C*E)
  have pB := weight_pos_of_pos hb
  have p2 : 1 ≤ w2 := weight_pos_of_pos (by positivity)
  have p3 : 1 ≤ w3 := weight_pos_of_pos (by positivity)
  have p4 : 1 ≤ w4 := weight_pos_of_pos (by positivity)
  have p5 : 1 ≤ w5 := weight_pos_of_pos (by positivity)
  have p6 : 1 ≤ w6 := weight_pos_of_pos (by positivity)
  unfold fiveSquareWeight at hout
  rw [simple_square_weight aSimple,simple_outer_product aSimple,
    simple_outer_product dSimple,eSimple,simple_square_weight eSimple] at hout
  change 1+s2 B+w2+w3+w4+w5+w6+1+1=k at hout
  have wb : s2 B=2 := by omega
  have wc : s2 C=5 := by omega
  have h2 : w2=1 := by omega
  have h5 : w5=1 := by omega
  have h6 : w6=1 := by omega
  obtain ⟨a,rfl⟩ := (weight_one_iff A).1 aSimple
  obtain ⟨d,rfl⟩ := (weight_one_iff D).1 dSimple
  obtain ⟨e,rfl⟩ := (weight_one_iff E).1 eSimple
  obtain ⟨b,u,hu,rfl⟩ := 𝒜                             (𝒳            hb)
  obtain ⟨c,v,hv,rfl⟩ := 𝒜                             (𝒳            hc)
  rw [weight_shift] at wb wc
  exact five_ap_one_exception_core a b c d e u v hu hv wb wc h2 h5 h6

theorem five_ap_impossible {A B C D E k : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (he : 0 < E)
    (hk : k=9 ∨ k=10) (hin : s2 A+s2 B+s2 C+s2 D+s2 E=k)
    (hout : fiveSquareWeight A B C D E=k) : False := by
  have original := hout
  have pA := weight_pos_of_pos ha
  have pB := weight_pos_of_pos hb
  have pD := weight_pos_of_pos hd
  have pE := weight_pos_of_pos he
  have p0 : 1 ≤ s2 (A^2) := weight_pos_of_pos (by positivity)
  have p1 : 1 ≤ s2 (2*A*B) := weight_pos_of_pos (by positivity)
  have p2 : 1 ≤ s2 (B^2+2*A*C) := weight_pos_of_pos (by positivity)
  have p3 : 1 ≤ s2 (2*A*D+2*B*C) := weight_pos_of_pos (by positivity)
  have p4 : 1 ≤ s2 (C^2+2*A*E+2*B*D) := weight_pos_of_pos (by positivity)
  have p5 : 1 ≤ s2 (2*B*E+2*C*D) := weight_pos_of_pos (by positivity)
  have p6 : 1 ≤ s2 (D^2+2*C*E) := weight_pos_of_pos (by positivity)
  have p7 : 1 ≤ s2 (2*D*E) := weight_pos_of_pos (by positivity)
  have p8 : 1 ≤ s2 (E^2) := weight_pos_of_pos (by positivity)
  unfold fiveSquareWeight at hout
  have aSimple : s2 A=1 := by
    by_contra h
    have ah : 1 < s2 A := by omega
    have heavy0 : 2 ≤ s2 (A^2) := by
      simpa only [pow_two] using weight_product_ge_two ah ha
    have heavy1 : 2 ≤ s2 (2*A*B) := by
      rw [mul_assoc,double_weight]
      exact weight_product_ge_two ah hb
    omega
  have eSimple : s2 E=1 := by
    by_contra h
    have eh : 1 < s2 E := by omega
    have heavy8 : 2 ≤ s2 (E^2) := by
      simpa only [pow_two] using weight_product_ge_two eh he
    have heavy7 : 2 ≤ s2 (2*D*E) := by
      rw [mul_assoc,double_weight,mul_comm D E]
      exact weight_product_ge_two eh hd
    omega
  have outerAB := simple_outer_product aSimple B
  have outerDE : s2 (2*D*E)=s2 D := by
    rw [mul_assoc,double_weight,mul_comm D E]
    exact weight_mul_of_one eSimple D
  rw [simple_square_weight aSimple,outerAB,outerDE,simple_square_weight eSimple] at hout
  have either : s2 B=1 ∨ s2 D=1 := by omega
  by_cases bSimple : s2 B=1
  · by_cases dSimple : s2 D=1
    · exact all_four_outer_simple hc hk hin original aSimple bSimple dSimple eSimple
    · apply one_outer_exception he hd hc hb ha hk (by omega)
        ((five_square_weight_reflection A B C D E).trans original) eSimple bSimple aSimple dSimple
  · have dSimple : s2 D=1 := either.resolve_left bSimple
    exact one_outer_exception ha hb hc hd he hk hin original aSimple dSimple eSimple bSimple

end A261593Weight
end

section
/-! All five-element support shapes with at most ten pair sums. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

def fiveHoleWeight (a b c d e : ℕ) : ℕ :=
  s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (a*d+b*c)+s2 (c^2+2*b*d)+
  s2 (a*e+c*d)+s2 (d^2+2*b*e)+s2 (c*e)+s2 (d*e)+s2 (e^2)

theorem five_hole_impossible {a b c d e k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hk : k=9 ∨ k=10) (hin : s2 a+s2 b+s2 c+s2 d+s2 e=k)
    (hout : fiveHoleWeight a b c d e=k) : False := by
  unfold fiveHoleWeight at hout
  have P0 := weight_pos_of_pos (show 0 < a^2 by positivity)
  have P1 := weight_pos_of_pos (show 0 < a*b by positivity)
  have P2 := weight_pos_of_pos (show 0 < b^2+2*a*c by positivity)
  have P3 := weight_pos_of_pos (show 0 < a*d+b*c by positivity)
  have P4 := weight_pos_of_pos (show 0 < c^2+2*b*d by positivity)
  have P5 := weight_pos_of_pos (show 0 < a*e+c*d by positivity)
  have P6 := weight_pos_of_pos (show 0 < d^2+2*b*e by positivity)
  have P7 := weight_pos_of_pos (show 0 < c*e by positivity)
  have P8 := weight_pos_of_pos (show 0 < d*e by positivity)
  have P9 := weight_pos_of_pos (show 0 < e^2 by positivity)
  have ab := (weight_mul_one_iff a b).mp (by omega)
  have ce := (weight_mul_one_iff c e).mp (by omega)
  have de := (weight_mul_one_iff d e).mp (by omega)
  omega

noncomputable def five_ap_polynomial (s a b c d e : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*3,d), (s*4,e)]

theorem five_ap_polynomial_weights (s a b c d e : ℕ) (hs : 0 < s) :
    coefficientWeight (five_ap_polynomial s a b c d e)=s2 a+s2 b+s2 c+s2 d+s2 e ∧
    coefficientWeight ((five_ap_polynomial s a b c d e)^2)=fiveSquareWeight a b c d e := by
  have square : (five_ap_polynomial s a b c d e)^2=monomialList [(0,a^2), (s,2*a*b), (s*2,b^2+2*a*c), (s*3,2*a*d+2*b*c), (s*4,c^2+2*a*e+2*b*d), (s*5,2*b*e+2*c*d), (s*6,d^2+2*c*e), (s*7,2*d*e), (s*8,e^2)] := by
    simp only [five_ap_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [five_ap_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,fiveSquareWeight,double_weight]
    omega

noncomputable def five_hole_polynomial (s a b c d e : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*3,d), (s*5,e)]

theorem five_hole_polynomial_weights (s a b c d e : ℕ) (hs : 0 < s) :
    coefficientWeight (five_hole_polynomial s a b c d e)=s2 a+s2 b+s2 c+s2 d+s2 e ∧
    coefficientWeight ((five_hole_polynomial s a b c d e)^2)=fiveHoleWeight a b c d e := by
  have square : (five_hole_polynomial s a b c d e)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(a*d+b*c)), (s*4,c^2+2*b*d), (s*5,2*(a*e+c*d)), (s*6,d^2+2*b*e), (s*7,2*(c*e)), (s*8,2*(d*e)), (s*10,e^2)] := by
    simp only [five_hole_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [five_hole_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,fiveHoleWeight,double_weight]
    omega

noncomputable def five_hole_reflected_polynomial (s a b c d e : ℕ) : ℕ[X] := monomialList [(s*5,a), (s*4,b), (s*3,c), (s*2,d), (0,e)]

theorem five_hole_reflected_polynomial_weights (s a b c d e : ℕ) (hs : 0 < s) :
    coefficientWeight (five_hole_reflected_polynomial s a b c d e)=s2 a+s2 b+s2 c+s2 d+s2 e ∧
    coefficientWeight ((five_hole_reflected_polynomial s a b c d e)^2)=fiveHoleWeight a b c d e := by
  have square : (five_hole_reflected_polynomial s a b c d e)^2=monomialList [(s*10,a^2), (s*9,2*(a*b)), (s*8,b^2+2*a*c), (s*7,2*(a*d+b*c)), (s*6,c^2+2*b*d), (s*5,2*(a*e+c*d)), (s*4,d^2+2*b*e), (s*3,2*(c*e)), (s*2,2*(d*e)), (0,e^2)] := by
    simp only [five_hole_reflected_polynomial,monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,
      ←𝒱                                 ,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [five_hole_reflected_polynomial,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [𝒥              ]; omega)]
    simp only [𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero,fiveHoleWeight,double_weight]
    omega

end A261593Polynomial
end

section
/-! Polynomial-level exclusion of every five-element support for k=9 and k=10. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem five_support_impossible {P : ℕ[X]} {k : ℕ} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=5) (hk : k=9 ∨ k=10) (hw : coefficientWeight P=k)
    (hs : coefficientWeight (P^2)=k) : False := by
  have zp := 𝒢.mp           h0
  have hz : 0∈P.support := 𝒞.mpr                          (by omega)
  obtain ⟨u,v,w,z,hu,hv,hw',hz',H⟩ := support_5_ordered P.support hc hz
  have bd : (P^2).support.card≤coefficientWeight (P^2) := subset_weight_bound _ _ (fun _ h => h)
  rw [square_support,H,←list_sumset] at bd
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  let d := P.coeff w
  let e := P.coeff z
  have ha : 0 < a := 𝒪                  (𝒞.mp                          hz)
  have hb : 0 < b := 𝒪                  (𝒞.mp                          (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := 𝒪                  (𝒞.mp                          (show v∈P.support by rw [H]; simp))
  have hd : 0 < d := 𝒪                  (𝒞.mp                          (show w∈P.support by rw [H]; simp))
  have he : 0 < e := 𝒪                  (𝒞.mp                          (show z∈P.support by rw [H]; simp))
  let R := monomialList [(0,a),(u,b),(v,c),(w,d),(z,e)]
  have PE : P=R := by
    simpa only [R,𝒩            ,𝒬           ,a,b,c,d,e] using polynomial_of_support_list P
      [0,u,v,w,z] (by simp [𝒥              ]; omega) H.symm
  have win := coefficientWeight_monomialList [(0,a),(u,b),(v,c),(w,d),(z,e)]
    (by simp [𝒥              ]; omega)
  change coefficientWeight R=s2 a+(s2 b+(s2 c+(s2 d+(s2 e+0)))) at win
  have bound : (supportSums [0,u,v,w,z]).card≤10 := by omega
  rw [PE] at hw hs
  have hin : s2 a+s2 b+s2 c+s2 d+s2 e=k := by omega
  rcases five_support_shapes hu hv hw' hz' bound with ⟨f,g,h⟩|⟨f,g,h⟩|⟨f,g,h,j⟩
  · have eq : five_ap_polynomial u a b c d e=R := by
      simp only [five_ap_polynomial,R,show u*2=v by omega,show u*3=w by omega,show u*4=z by omega]
    have Q := (five_ap_polynomial_weights u a b c d e hu).2
    rw [eq] at Q
    exact five_ap_impossible ha hb hcp hd he hk hin (Q.symm.trans hs)
  · have eq : five_hole_polynomial u a b c d e=R := by
      simp only [five_hole_polynomial,R,show u*2=v by omega,show u*3=w by omega,show u*5=z by omega]
    have Q := (five_hole_polynomial_weights u a b c d e hu).2
    rw [eq] at Q
    exact five_hole_impossible ha hb hcp hd he hk hin (Q.symm.trans hs)
  · let s := v-u
    have eq : five_hole_reflected_polynomial s e d c b a=R := by
      simp only [five_hole_reflected_polynomial,R,
        show s*2=u by dsimp [s]; omega,show s*3=v by dsimp [s]; omega,
        show s*4=w by dsimp [s]; omega,show s*5=z by dsimp [s]; omega,
        monomialList,𝒩            ,𝒬           ,𝒦            ,𝒰           ,add_zero]
      ac_rfl
    have Q := (five_hole_reflected_polynomial_weights s e d c b a (by dsimp [s]; omega)).2
    rw [eq] at Q
    exact five_hole_impossible he hd hcp hb ha hk (by omega) (Q.symm.trans hs)

end A261593Polynomial
end

section
/-! Exact two-factor reduction of the original A261593 questions. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem original_infinite_iff_two_factors {k : ℕ} (hk : k=9 ∨ k=10) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite ↔
      ∃ a b : ℕ, Odd a ∧ Odd b ∧ s2 a+s2 b=k ∧ s2 (a^2)+s2 (a*b)+s2 (b^2)=k := by
  constructor
  · intro H
    have E : k-1+1=k := by omega
    have H' : {n : ℕ | Odd n ∧ s2 n=k-1+1 ∧ s2 (n^2)=k-1+1}.Infinite := by rwa [E]
    obtain ⟨P,hd,h0,hw,hs⟩ := original_infinite_iff_polynomial.mp H'
    rw [E] at hw hs
    obtain ⟨lb,ub⟩ := witness_support_range hd h0 (by omega)
    have F3 : P.support.card≠3 := fun hc => three_support_impossible h0 hc hk hw hs
    have F4 : P.support.card≠4 := fun hc => four_support_impossible h0 hc hk hw hs
    have F5 : P.support.card≠5 := fun hc => five_support_impossible h0 hc hk hw hs
    exact two_support_pair h0 (by omega) hw hs
  · rintro ⟨a,b,ha,hb,hin,hout⟩
    have hp := 𝒢.mp           hb
    exact pair_implies_infinite ha (by omega) hin hout

end A261593Polynomial
end

section
/-! Conditional reduction using the published classification of odd squares
with three binary ones, stated explicitly as an argument. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight A261593Polynomial

def FactorWitness (k a b : ℕ) : Prop :=
  Odd a ∧ Odd b ∧ s2 a+s2 b=k ∧ s2 (a^2)+s2 (a*b)+s2 (b^2)=k

def OddSquareThreeClassification : Prop :=
  ∀ n : ℕ, Odd n → s2 (n^2)=3 → n=7 ∨ n=23 ∨ ∃ h : ℕ, 2 ≤ h ∧ n=2^h+1

private theorem swap_pair {a b k : ℕ} (H : FactorWitness k a b) : FactorWitness k b a := by
  obtain ⟨ha,hb,hi,ho⟩ := H
  refine ⟨hb,ha,by omega,?_⟩
  rw [mul_comm b a]
  omega

private theorem factor_sizes {a b k : ℕ} (H : FactorWitness k a b) :
    2 ≤ s2 a ∧ 2 ≤ s2 b ∧ 2 ≤ s2 (a^2) ∧ 2 ≤ s2 (a*b) ∧ 2 ≤ s2 (b^2) := by
  obtain ⟨ha,hb,hi,ho⟩ := H
  have pa : 0 < a := by have := 𝒢.mp           ha; omega
  have pb : 0 < b := by have := 𝒢.mp           hb; omega
  have za := (weight_zero_iff a).mp
  have zb := (weight_zero_iff b).mp
  have ua := (odd_weight_one_iff ha).mp
  have ub := (odd_weight_one_iff hb).mp
  have wa : 2 ≤ s2 a := by
    by_contra! h
    obtain rfl : a=1 := ua (by omega)
    simp only [one_pow,one_mul] at hi ho
    have z := (weight_zero_iff (b^2)).mp
    have p : 0 < b^2 := by positivity
    omega
  have wb : 2 ≤ s2 b := by
    by_contra! h
    obtain rfl : b=1 := ub (by omega)
    simp only [one_pow,mul_one] at hi ho
    have z := (weight_zero_iff (a^2)).mp
    have p : 0 < a^2 := by positivity
    omega
  exact ⟨wa,wb,by simpa only [pow_two] using weight_product_ge_two wa pa,
    weight_product_ge_two wa pb,by simpa only [pow_two] using weight_product_ge_two wb pb⟩

private theorem residual_bin_weight {h : ℕ} (hh : 2 ≤ h) : s2 (2^h+1)=2 := by
  have H := separated_weight (y:=1)
    (𝒶              (by omega : h≠0) (by decide : 1 < 2))
  simpa only [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] using H

private theorem large_root_square {b : ℕ} (C : OddSquareThreeClassification)
    (hb : Odd b) (wb : 5 ≤ s2 b) : 4 ≤ s2 (b^2) := by
  have p : 0 < b := by have := 𝒢.mp           hb; omega
  have bound : 2 ≤ s2 (b^2) := by
    simpa only [pow_two] using weight_product_ge_two (by omega : 1 < s2 b) p
  by_contra! h
  by_cases E : s2 (b^2)=2
  · obtain rfl := (odd_square_weight_two_iff hb).mp E
    have : s2 3=2 := by decide
    omega
  · rcases C b hb (by omega) with rfl | rfl | ⟨j,hj,rfl⟩
    · have : s2 7=3 := by decide
      omega
    · have : s2 23=4 := by decide
      omega
    · have := residual_bin_weight hj
      omega

private theorem small_square_side {k a b : ℕ} (C : OddSquareThreeClassification)
    (hk : k=9 ∨ k=10) (H : FactorWitness k a b)
    (hv : 3 ≤ s2 (a*b)) (hu : s2 (a^2) ≤ 3) : a=3 ∨ a=7 ∨ a=23 := by
  obtain ⟨_,_,u,_,_⟩ := factor_sizes H
  obtain ⟨ha,hb,hi,ho⟩ := H
  by_cases E : s2 (a^2)=2
  · exact Or.inl ((odd_square_weight_two_iff ha).mp E)
  have wa : s2 (a^2)=3 := by omega
  rcases C a ha wa with rfl | rfl | ⟨j,hj,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · have wb := residual_bin_weight hj
    have wbs := large_root_square C hb (by omega)
    exact False.elim ((binomial_eight_residual hj hb (by omega) (by omega)) (by omega))

/-- With the global sparse-square theorem supplied as a hypothesis, the remaining
possibilities are precisely a weight-two product or one of three fixed factors. -/
theorem infinite_iff_residual {k : ℕ} (hk : k=9 ∨ k=10) (C : OddSquareThreeClassification) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite ↔
    ∃ a b : ℕ, FactorWitness k a b ∧ (s2 (a*b)=2 ∨ a=3 ∨ a=7 ∨ a=23) := by
  rw [original_infinite_iff_two_factors hk]
  constructor
  · rintro ⟨a,b,H⟩
    change FactorWitness k a b at H
    obtain ⟨_,_,_,v,_⟩ := factor_sizes H
    by_cases E : s2 (a*b)=2
    · exact ⟨a,b,H,Or.inl E⟩
    have hv : 3 ≤ s2 (a*b) := by omega
    have ho := H.2.2.2
    by_cases U : s2 (a^2) ≤ 3
    · exact ⟨a,b,H,Or.inr (small_square_side C hk H hv U)⟩
    · have S := swap_pair H
      exact ⟨b,a,S,Or.inr (small_square_side C hk S (by simpa [mul_comm] using hv) (by omega))⟩
  · rintro ⟨a,b,H,_⟩
    exact ⟨a,b,H⟩

end A261593Residual
end

section
/-! The three fixed multipliers in the sparse-square case partition are impossible. -/

namespace A261593Residual

open A261593Weight A261593Cluster OMA.S_oeis_a261593

private theorem square_at_least_three {b : ℕ} (hb : Odd b) (wb : 5 ≤ s2 b) :
    3 ≤ s2 (b^2) := by
  have pb : 0 < b := by have := 𝒢.mp           hb; omega
  have lb : 2 ≤ s2 (b^2) := by
    simpa only [pow_two] using weight_product_ge_two (by omega : 1 < s2 b) pb
  by_contra! small
  obtain rfl := (odd_square_weight_two_iff hb).mp (by omega)
  have : s2 3=2 := by decide
  omega

theorem fixed_factors_impossible {a b k : ℕ} (ha : a=3 ∨ a=7 ∨ a=23)
    (hk : k=9 ∨ k=10) : ¬FactorWitness k a b := by
  rintro ⟨_,hb,win,wout⟩
  have A3 : s2 3=2 ∧ s2 (3^2)=2 := by decide
  have A7 : s2 7=3 ∧ s2 (7^2)=3 := by decide
  have A23 : s2 23=4 ∧ s2 (23^2)=3 := by decide
  have wba : 5 ≤ s2 b := by rcases ha with rfl|rfl|rfl <;> omega
  have squ := square_at_least_three hb wba
  have prod : s2 (a*b) ≤ 5 := by rcases ha with rfl|rfl|rfl <;> omega
  rcases ha with rfl | rfl | rfl <;> rcases hk with rfl | rfl
  · exact verifies_sound cert3_at9 (by decide) (by decide) hb (by omega) prod squ wout
  · exact verifies_sound cert3_at10 (by decide) (by decide) hb (by omega) prod squ wout
  · exact verifies_sound cert7_at9 (by decide) (by decide) hb (by omega) prod squ wout
  · exact verifies_sound cert7_at10 (by decide) (by decide) hb (by omega) prod squ wout
  · exact verifies_sound cert23_at9 (by decide) (by decide) hb (by omega) prod squ wout
  · exact verifies_sound cert23_at10 (by decide) (by decide) hb (by omega) prod squ wout

/-- Conditional only on the global weight-three square classification, an
infinite original family is now equivalent to a weight-two product witness. -/
theorem infinite_iff_weight_two_product {k : ℕ} (hk : k=9 ∨ k=10)
    (C : OddSquareThreeClassification) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite ↔
      ∃ a b : ℕ, FactorWitness k a b ∧ s2 (a*b)=2 := by
  rw [infinite_iff_residual hk C]
  constructor
  · rintro ⟨a,b,H,h|f⟩
    · exact ⟨a,b,H,h⟩
    · exact (fixed_factors_impossible f hk H).elim
  · rintro ⟨a,b,H,h⟩
    exact ⟨a,b,H,Or.inl h⟩

end A261593Residual
end

section
/-! A refinement of the checked factor reduction: only square roots with at most
eight binary ones need a classification. The premise is explicit. -/

namespace A261593Restricted

open OMA.S_oeis_a261593 A261593Weight A261593Polynomial A261593Residual

def RestrictedOddSquareThreeClassification : Prop :=
  ∀ n : ℕ, Odd n → s2 n ≤ 8 → s2 (n^2)=3 →
    n=7 ∨ n=23 ∨ ∃ h : ℕ, 2 ≤ h ∧ n=2^h+1

private theorem swap_pair {a b k : ℕ} (H : FactorWitness k a b) : FactorWitness k b a := by
  obtain ⟨ha,hb,hi,ho⟩ := H
  refine ⟨hb,ha,by omega,?_⟩
  rw [mul_comm b a]
  omega

private theorem factor_sizes {a b k : ℕ} (H : FactorWitness k a b) :
    2 ≤ s2 a ∧ 2 ≤ s2 b ∧ 2 ≤ s2 (a^2) ∧ 2 ≤ s2 (a*b) ∧ 2 ≤ s2 (b^2) := by
  obtain ⟨ha,hb,hi,ho⟩ := H
  have pa : 0 < a := by have := 𝒢.mp           ha; omega
  have pb : 0 < b := by have := 𝒢.mp           hb; omega
  have za := (weight_zero_iff a).mp
  have zb := (weight_zero_iff b).mp
  have ua := (odd_weight_one_iff ha).mp
  have ub := (odd_weight_one_iff hb).mp
  have wa : 2 ≤ s2 a := by
    by_contra! h
    obtain rfl : a=1 := ua (by omega)
    simp only [one_pow,one_mul] at hi ho
    have z := (weight_zero_iff (b^2)).mp
    have p : 0 < b^2 := by positivity
    omega
  have wb : 2 ≤ s2 b := by
    by_contra! h
    obtain rfl : b=1 := ub (by omega)
    simp only [one_pow,mul_one] at hi ho
    have z := (weight_zero_iff (a^2)).mp
    have p : 0 < a^2 := by positivity
    omega
  exact ⟨wa,wb,by simpa only [pow_two] using weight_product_ge_two wa pa,
    weight_product_ge_two wa pb,by simpa only [pow_two] using weight_product_ge_two wb pb⟩

private theorem bin_weight {h : ℕ} (hh : 2 ≤ h) : s2 (2^h+1)=2 := by
  have H := separated_weight (y:=1)
    (𝒶              (by omega : h≠0) (by decide : 1 < 2))
  simpa only [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] using H

private theorem large_root_square {b : ℕ} (C : RestrictedOddSquareThreeClassification)
    (hb : Odd b) (upper : s2 b ≤ 8) (wb : 5 ≤ s2 b) : 4 ≤ s2 (b^2) := by
  have p : 0 < b := by have := 𝒢.mp           hb; omega
  have bound : 2 ≤ s2 (b^2) := by
    simpa only [pow_two] using weight_product_ge_two (by omega : 1 < s2 b) p
  by_contra! h
  by_cases E : s2 (b^2)=2
  · obtain rfl := (odd_square_weight_two_iff hb).mp E
    have : s2 3=2 := by decide
    omega
  · rcases C b hb upper (by omega) with rfl | rfl | ⟨j,hj,rfl⟩
    · have : s2 7=3 := by decide
      omega
    · have : s2 23=4 := by decide
      omega
    · have := bin_weight hj
      omega

private theorem small_square_side {k a b : ℕ} (C : RestrictedOddSquareThreeClassification)
    (hk : k=9 ∨ k=10) (H : FactorWitness k a b)
    (hv : 3 ≤ s2 (a*b)) (hu : s2 (a^2) ≤ 3) : a=3 ∨ a=7 ∨ a=23 := by
  obtain ⟨waLow,wbLow,u,_,_⟩ := factor_sizes H
  have waUpper : s2 a ≤ 8 := by have := H.2.2.1; omega
  have wbUpper : s2 b ≤ 8 := by have := H.2.2.1; omega
  obtain ⟨ha,hb,hi,ho⟩ := H
  by_cases E : s2 (a^2)=2
  · exact Or.inl ((odd_square_weight_two_iff ha).mp E)
  have wa : s2 (a^2)=3 := by omega
  rcases C a ha waUpper wa with rfl | rfl | ⟨j,hj,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · have wb := bin_weight hj
    have wbs := large_root_square C hb wbUpper (by omega)
    exact False.elim ((binomial_eight_residual hj hb (by omega) (by omega)) (by omega))

/-- With the restricted sparse-square theorem supplied as a hypothesis, the remaining
possibilities are precisely a weight-two product or one of three fixed factors. -/
theorem infinite_iff_residual_restricted {k : ℕ} (hk : k=9 ∨ k=10) (C : RestrictedOddSquareThreeClassification) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite ↔
    ∃ a b : ℕ, FactorWitness k a b ∧ (s2 (a*b)=2 ∨ a=3 ∨ a=7 ∨ a=23) := by
  rw [original_infinite_iff_two_factors hk]
  constructor
  · rintro ⟨a,b,H⟩
    change FactorWitness k a b at H
    obtain ⟨_,_,_,v,_⟩ := factor_sizes H
    by_cases E : s2 (a*b)=2
    · exact ⟨a,b,H,Or.inl E⟩
    have hv : 3 ≤ s2 (a*b) := by omega
    have ho := H.2.2.2
    by_cases U : s2 (a^2) ≤ 3
    · exact ⟨a,b,H,Or.inr (small_square_side C hk H hv U)⟩
    · have S := swap_pair H
      exact ⟨b,a,S,Or.inr (small_square_side C hk S (by simpa [mul_comm] using hv) (by omega))⟩
  · rintro ⟨a,b,H,_⟩
    exact ⟨a,b,H⟩

/-- Restricted classification is sufficient: no square root with more than
8 input ones is needed for either k=9 or k=10. -/
theorem infinite_iff_weight_two_product_restricted {k : ℕ} (hk : k=9 ∨ k=10)
    (C : RestrictedOddSquareThreeClassification) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite ↔
      ∃ a b : ℕ, FactorWitness k a b ∧ s2 (a*b)=2 := by
  rw [infinite_iff_residual_restricted hk C]
  constructor
  · rintro ⟨a,b,H,h|f⟩
    · exact ⟨a,b,H,h⟩
    · exact (fixed_factors_impossible f hk H).elim
  · rintro ⟨a,b,H,h⟩
    exact ⟨a,b,H,Or.inl h⟩

end A261593Restricted
end

section
/-! Universal seed bound for a product of two odd nonunits with two binary ones. -/

namespace A261593Product

open A261593Weight OMA.S_oeis_a261593

theorem peel_two (u v : ℕ) (hp : 0 < u+v) :
    ∃ t U V : ℕ, u=2^t*U ∧ v=2^t*V ∧ (Odd U ∨ Odd V) := by
  by_cases zu : u=0
  · subst u
    obtain ⟨t,V,ov,ev⟩ := 𝒜                             (by omega : v≠0)
    exact ⟨t,0,V,by simp,ev,Or.inr ov⟩
  by_cases zv : v=0
  · subst v
    obtain ⟨t,U,ou,eu⟩ := 𝒜                             zu
    exact ⟨t,U,0,eu,by simp,Or.inl ou⟩
  obtain ⟨i,U,ou,eu⟩ := 𝒜                             zu
  obtain ⟨j,V,ov,ev⟩ := 𝒜                             zv
  by_cases ij : i ≤ j
  · exact ⟨i,U,2^(j-i)*V,eu,by rw [ev,←mul_assoc,←pow_add,show i+(j-i)=j by omega],Or.inl ou⟩
  · exact ⟨j,2^(i-j)*U,V,by rw [eu,←mul_assoc,←pow_add,show j+(i-j)=i by omega],ev,Or.inr ov⟩

theorem subtract_bits (x j U : ℕ) :
    x+2^j*U=(x+2^j*(U%2))+2^(j+1)*(U/2) := by
  have E := congrArg (fun q : ℕ => 2^j*q) (𝓉               U 2)
  rw [pow_succ]
  nlinarith only [E]

private theorem residue_weight {U s : ℕ} (os : Odd U) (hs : 0 < s) :
    Odd (U%2^s) := by
  have dvd : (2:ℕ)∣2^s := by
    simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ s)
  exact 𝒢.mpr           (by rw [Nat.mod_mod_of_dvd _ dvd]; exact 𝒢.mp           os)

/-- Both factors have the same first positive bit, at s, and s+3 is at most
their total weight. Higher input bits are wholly contained in the suffixes. -/
theorem bounded_seed {a b r : ℕ} (oa : Odd a) (ob : Odd b) (na : 1 < a) (nb : 1 < b)
    (eq : a*b=1+2^r) :
    ∃ s A B : ℕ, 0 < s ∧ s+3 ≤ s2 a+s2 b ∧
      a=(1+2^s)+2^(s+1)*A ∧ b=(1+2^s)+2^(s+1)*B := by
  obtain ⟨u,eu⟩ := oa
  obtain ⟨v,ev⟩ := ob
  obtain ⟨t,U,V,hu,hv,od⟩ := peel_two u v (by omega)
  let s := t+1
  have hs : 0 < s := by dsimp [s]; omega
  have ea : a=1+2^s*U := by rw [eu,hu]; dsimp [s]; rw [pow_succ]; ring
  have eb : b=1+2^s*V := by rw [ev,hv]; dsimp [s]; rw [pow_succ]; ring
  have pu : 0 < U := by
    by_contra! h
    rw [show U=0 by omega,mul_zero,add_zero] at ea
    omega
  have pv : 0 < V := by
    by_contra! h
    rw [show V=0 by omega,mul_zero,add_zero] at eb
    omega
  have pw : 1 < (2:ℕ)^s := 𝒶              (by omega) (by decide)
  have mul : 2^s*(U+V+2^s*(U*V))=2^r := by
    rw [ea,eb] at eq
    nlinarith only [eq]
  have R : s+s < r := by
    by_contra! h
    have H := 𝒯                    (by decide : 0 < 2) h
    rw [pow_add] at H
    have pUV : 1 ≤ U*V := 𝓗           pu pv
    have K := 𝒵                   (2^s*2^s) pUV
    simp only [mul_one] at K
    have pU := 𝓗           (by omega : 0 < (2:ℕ)^s) pu
    nlinarith only [H,K,mul,pU,𝓶           (2^s*V)]
  obtain ⟨d,hd⟩ : ∃ d, r=s+(s+d) := ⟨r-(s+s),by omega⟩
  rw [hd,pow_add (2:ℕ) s (s+d)] at mul
  have cm := mul_left_cancel₀ (by positivity : (2:ℕ)^s≠0) mul
  rw [pow_add (2:ℕ) s d] at cm
  have dv : (2:ℕ)^s∣U+V := by
    have D : 2^s ∣ U+V+2^s*(U*V) := ⟨2^d,cm⟩
    exact (𝓧                    (dvd_mul_right (2^s) (U*V))).mpr D
  have lo := 𝓂.mpr                      dv
  change (U+V)%2^s=0%2^s at lo
  rw [𝓦          ,𝔑           ] at lo
  have lu := 𝓔          U (by positivity : 0 < (2:ℕ)^s)
  have lv := 𝓔          V (by positivity : 0 < (2:ℕ)^s)
  have du : (2:ℕ)∣2^s := by
    simpa only [pow_one] using pow_dvd_pow 2 (show 1 ≤ s by omega)
  have evenUV := dvd_trans du dv
  have modUV := Nat.mod_eq_zero_of_dvd evenUV
  have ou : Odd U := by
    rcases od with h|h
    · exact h
    · exact 𝒢.mpr           (by have := 𝒢.mp           h; omega)
  have ov : Odd V := 𝒢.mpr           (by have := 𝒢.mp           ou; omega)
  have ou' := residue_weight ou hs
  have ov' := residue_weight ov hs
  have posu := 𝒢.mp           ou'
  have posv := 𝒢.mp           ov'
  have sum : U%2^s+V%2^s=2^s := by
    by_cases h : U%2^s+V%2^s < 2^s
    · rw [𝒷                h] at lo; omega
    · rw [Nat.mod_eq_sub_mod (by omega),𝒷                (by omega)] at lo; omega
  have C := complement_weight_equation (by omega : 0 < V%2^s) sum
  have D := weight_pred_of_odd ov'
  have X := weight_low_bits U s
  have Y := weight_low_bits V s
  have wa := separated_weight (y:=U) pw
  have wb := separated_weight (y:=V) pw
  rw [←ea] at wa
  rw [←eb] at wb
  have w1 : s2 1=1 := by decide
  refine ⟨s,U/2,V/2,hs,by omega,?_,?_⟩
  · rw [ea,subtract_bits 1 s U,𝒢.mp           ou,mul_one]
  · rw [eb,subtract_bits 1 s V,𝒢.mp           ov,mul_one]

end A261593Product
end

section
/-! Refinement of two binary prefixes under the equation ab = 1+2^r. -/

namespace A261593Product

open A261593Weight OMA.S_oeis_a261593

def bitLen (n : ℕ) : ℕ := (𝓛          2 n).length

private theorem extension_mod (x q u : ℕ) : x+q*u ≡ x [MOD q] := by
  change (x+q*u)%q=x%q
  simp [𝓦          ]

private theorem pure_mod {r j : ℕ} (h : j ≤ r) : (1+2^r : ℕ) ≡ 1 [MOD 2^j] := by
  simpa only [add_zero] using (𝓂.mpr                      (pow_dvd_pow (2:ℕ) h)).add_left 1

private theorem refinement_mod {a b x y u v q r j : ℕ} (eq : a*b=1+2^r)
    (ea : a=x+q*u) (eb : b=y+q*v) (eq' : q=2^j) (jr : j ≤ r) :
    x*y ≡ 1 [MOD q] := by
  have H := (extension_mod x q u).mul (extension_mod y q v)
  rw [←ea,←eb,eq] at H
  exact H.symm.trans (eq' ▸ pure_mod jr)

/-- The next occupied input position is below the bit length of the current
prefix product. Its possible parity pair and both remaining suffixes are explicit. -/
theorem next_bit {a b x y p U V r : ℕ} (eq : a*b=1+2^r) (px : 1 < x) (py : 1 < y)
    (ea : a=x+2^p*U) (eb : b=y+2^p*V) (more : 0 < U+V) :
    ∃ j e f u v : ℕ, p ≤ j ∧ j < bitLen (x*y) ∧ e ≤ 1 ∧ f ≤ 1 ∧ 0 < e+f ∧
      a=(x+2^j*e)+2^(j+1)*u ∧ b=(y+2^j*f)+2^(j+1)*v ∧
      (x+2^j*e)*(y+2^j*f) % 2^(j+1)=1 := by
  obtain ⟨t,u,v,eu,ev,od⟩ := peel_two U V more
  let j := p+t
  have jp : p ≤ j := by dsimp [j]; omega
  have A : a=x+2^j*u := by rw [ea,eu]; dsimp [j]; rw [pow_add,mul_assoc]
  have B : b=y+2^j*v := by rw [eb,ev]; dsimp [j]; rw [pow_add,mul_assoc]
  have oa : 1 ≤ a := by omega
  have ob : 1 ≤ b := by omega
  have ab1 : a ≤ a*b := by simpa only [mul_one] using 𝒵                   a ob
  have ab2 : b ≤ a*b := by simpa only [one_mul] using 𝒽                    b oa
  have bigger : 2^j < 2^r := by
    rcases od with h|h
    · have H := 𝒢.mp           h
      have Q := 𝒵                   (2^j) (show 1 ≤ u by omega)
      rw [mul_one] at Q
      omega
    · have H := 𝒢.mp           h
      have Q := 𝒵                   (2^j) (show 1 ≤ v by omega)
      rw [mul_one] at Q
      omega
  have jr : j < r := by
    by_contra! h
    have H := 𝒯                    (by decide : 0 < 2) h
    omega
  have MM := refinement_mod eq A B rfl (𝓱            jr)
  have len : x*y < 2^bitLen (x*y) := (𝓇                        (by decide : 1<2) (x*y)).mp le_rfl
  have bound : j < bitLen (x*y) := by
    by_contra! h
    have hp := 𝒯                    (by decide : 0 < 2) h
    have hxy : 1 < x*y := by nlinarith
    change x*y % 2^j=1 % 2^j at MM
    rw [𝒷                (by omega),𝒷                (by omega)] at MM
    omega
  let e := u%2
  let f := v%2
  have A' : a=(x+2^j*e)+2^(j+1)*(u/2) := A.trans (subtract_bits x j u)
  have B' : b=(y+2^j*f)+2^(j+1)*(v/2) := B.trans (subtract_bits y j v)
  refine ⟨j,e,f,u/2,v/2,jp,bound,by dsimp [e]; omega,by dsimp [f]; omega,?_,A',B',?_⟩
  · dsimp [e,f]
    rcases od with h|h <;> have := 𝒢.mp           h <;> omega
  · have H := refinement_mod eq A' B' rfl (show j+1 ≤ r by omega)
    change (x+2^j*e)*(y+2^j*f) % 2^(j+1)=1 % 2^(j+1) at H
    rwa [𝒷                (𝒶              (by omega : j+1≠0) (by decide : 1 < 2))] at H

end A261593Product
end

section
/-! A finite prefix search certified to cover every extension to a two-bit product. -/

namespace A261593Product

open A261593Weight OMA.S_oeis_a261593

def endpoint (k x y : ℕ) : Bool :=
  decide (s2 x+s2 y≠k ∨ s2 (x*y)≠2 ∨ s2 (x^2)+2+s2 (y^2)≠k)

def choices : List (ℕ×ℕ) := [(0,1),(1,0),(1,1)]

def search : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,_,x,y => endpoint k x y
  | d+1,k,p,x,y => endpoint k x y && (decide (k ≤ s2 x+s2 y) ||
      (𝓓          (bitLen (x*y))).all fun j =>
        decide (j < p) || choices.all fun ef =>
          let X := x+2^j*ef.1
          let Y := y+2^j*ef.2
          decide (X*Y % 2^(j+1)≠1) || search d k (j+1) X Y)

private theorem missing_bits {a b x y p U V k : ℕ} (ea : a=x+2^p*U)
    (eb : b=y+2^p*V) (wx : x < 2^p) (wy : y < 2^p) (ki : s2 a+s2 b=k) :
    (a=x ∧ b=y) ∨ (0 < U+V ∧ s2 x+s2 y < k) := by
  by_cases z : U+V=0
  · obtain rfl : U=0 := by omega
    obtain rfl : V=0 := by omega
    exact Or.inl ⟨by simpa using ea,by simpa using eb⟩
  have zu := (weight_zero_iff U).mp
  have zv := (weight_zero_iff V).mp
  rw [ea,eb,separated_weight wx,separated_weight wy] at ki
  exact Or.inr ⟨by omega,by omega⟩

private theorem next_weight {x j e : ℕ} (h : x < 2^j) (e1 : e ≤ 1) :
    s2 (x+2^j*e)=s2 x+e := by
  rw [separated_weight h]
  interval_cases e <;> rfl

private theorem next_size {x j e : ℕ} (h : x < 2^j) (e1 : e ≤ 1) :
    x+2^j*e < 2^(j+1) := by
  have E := 𝒵                   (2^j) e1
  rw [mul_one] at E
  rw [pow_succ]
  omega

theorem search_sound {a b k r : ℕ} (eq : a*b=1+2^r) (wp : s2 (a*b)=2)
    (wi : s2 a+s2 b=k) (wo : s2 (a^2)+2+s2 (b^2)=k)
    {d p x y U V : ℕ} (H : search d k p x y=true)
    (px : 1 < x) (py : 1 < y) (wx : x < 2^p) (wy : y < 2^p)
    (ea : a=x+2^p*U) (eb : b=y+2^p*V)
    (budget : k ≤ s2 x+s2 y+d) : False := by
  induction d generalizing p x y U V with
  | zero =>
    change endpoint k x y=true at H
    simp only [endpoint,decide_eq_true_eq] at H
    rcases missing_bits ea eb wx wy wi with ⟨rfl,rfl⟩ | ⟨_,lt⟩
    · exact H.elim (· wi) (fun h => h.elim (· wp) (· wo))
    · omega
  | succ d ih =>
    simp only [search,𝓵               ,𝓑              ,𝓆               ,𝓅             ,
      decide_eq_true_eq] at H
    obtain ⟨en,fr⟩ := H
    simp only [endpoint,decide_eq_true_eq] at en
    rcases missing_bits ea eb wx wy wi with ⟨rfl,rfl⟩ | ⟨more,lt⟩
    · exact en.elim (· wi) (fun h => h.elim (· wp) (· wo))
    obtain ⟨j,e,f,u,v,jp,lim,le,lf,pos,A,B,rem⟩ := next_bit eq px py ea eb more
    have mem : (e,f) ∈ choices := by
      interval_cases e <;> interval_cases f <;> simp_all [choices]
    have next := ((fr.resolve_left (by omega)) j lim).resolve_left (by omega)
    have H' := next (e,f) mem
    change (x+2^j*e)*(y+2^j*f)%2^(j+1)≠1 ∨ search d k (j+1) (x+2^j*e) (y+2^j*f)=true at H'
    have pow := 𝒯                    (by decide : 0 < 2) jp
    have X := lt_of_lt_of_le wx pow
    have Y := lt_of_lt_of_le wy pow
    apply ih (H'.resolve_left (by omega)) (by omega) (by omega) (next_size X le) (next_size Y lf) A B
    rw [next_weight X le,next_weight Y lf]
    omega

def productCertificate (k : ℕ) : Bool :=
  (𝓓          k).all fun s =>
    decide (s=0 ∨ k < s+3) || search (k-4) k (s+1) (1+2^s) (1+2^s)

theorem product_certificate_sound {a b k : ℕ} (H : productCertificate k=true)
    (oa : Odd a) (ob : Odd b) (na : 1 < a) (nb : 1 < b)
    (wi : s2 a+s2 b=k) (wp : s2 (a*b)=2) : s2 (a^2)+2+s2 (b^2)≠k := by
  intro wo
  obtain ⟨r,eq⟩ := odd_weight_two_form (oa.mul ob) wp
  obtain ⟨s,A,B,sp,sb,ea,eb⟩ := bounded_seed oa ob na nb eq
  simp only [productCertificate,𝓆               ,𝓅             ,𝓑              ,decide_eq_true_eq] at H
  have F := (H s (by omega)).resolve_left (by omega)
  have pow : 1 < (2:ℕ)^s := 𝒶              (by omega) (by decide)
  have bound : 1+2^s < 2^(s+1) := by rw [pow_succ]; omega
  have W : s2 (1+2^s)=2 := by
    simpa only [mul_one,show s2 1=1 by decide] using separated_weight (y:=1) pow
  exact search_sound eq wp wi wo F (by omega) (by omega) bound bound ea eb (by rw [W]; omega)

end A261593Product
end

section
namespace A261593Product


set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem pair9 : productCertificate 9=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem pair10 : productCertificate 10=true := by decide +kernel

end A261593Product
end

section
/-! The exact original two-value finiteness statement follows from the global
odd three-bit-square classification. The latter is an explicit premise. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight A261593Product

private theorem nonunit_factor {a b k : ℕ} (ha : Odd a) (hb : Odd b)
    (hi : s2 a+s2 b=k) (ho : s2 (a^2)+s2 (a*b)+s2 (b^2)=k) : 1 < a ∧ 1 < b := by
  have pa : 0 < a := by have := 𝒢.mp           ha; omega
  have pb : 0 < b := by have := 𝒢.mp           hb; omega
  constructor
  · by_contra! h
    obtain rfl : a=1 := by omega
    simp only [one_pow,one_mul] at ho
    have Q := (weight_zero_iff (b^2)).mp
    have pp : 0 < b^2 := by positivity
    omega
  · by_contra! h
    obtain rfl : b=1 := by omega
    simp only [one_pow,mul_one] at ho
    have Q := (weight_zero_iff (a^2)).mp
    have pp : 0 < a^2 := by positivity
    omega

theorem product_weight_two_impossible {k a b : ℕ} (hk : k=9 ∨ k=10) (H : FactorWitness k a b) :
    s2 (a*b)≠2 := by
  intro wp
  obtain ⟨ha,hb,hi,ho⟩ := H
  obtain ⟨pa,pb⟩ := nonunit_factor ha hb hi ho
  have certificate : productCertificate k=true := by
    rcases hk with rfl|rfl
    · exact pair9
    · exact pair10
  rw [wp] at ho
  exact product_certificate_sound certificate ha hb pa pb hi wp ho

/-- Conditional on the Bennett–Scheerer three-bit-square theorem at base two. -/
theorem original_finite_of_square_three (C : OddSquareThreeClassification) :
    ∀ k : ℕ, k=9 ∨ k=10 → {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Finite := by
  intro k hk
  by_contra H
  obtain ⟨a,b,hw,hp⟩ := (infinite_iff_weight_two_product hk C).mp H
  exact product_weight_two_impossible hk hw hp

end A261593Residual
end

section
namespace A261593Restricted
open OMA.S_oeis_a261593 A261593Residual

/-- Only the classification of sparse-square roots with at most eight input
ones remains a premise. Every other residual case is excluded formally. -/
theorem original_finite_of_restricted (C : RestrictedOddSquareThreeClassification) :
    ∀ k : ℕ, k=9 ∨ k=10 → {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Finite := by
  intro k hk
  by_contra H
  obtain ⟨a,b,hw,hp⟩ := (infinite_iff_weight_two_product_restricted hk C).mp H
  exact product_weight_two_impossible hk hw hp

end A261593Restricted
end

section
/-! A three-bit odd square with a nonbinomial root has its first positive
root bit bounded explicitly by the weight of the root itself. -/

namespace A261593SparseSquare

open A261593Weight OMA.S_oeis_a261593

private theorem odd_shift {t c d : ℕ} (ht : 0 < t) (hc : Odd c) : Odd (c+2^t*d) := by
  obtain ⟨s,hs⟩ := hc
  obtain ⟨i,hi⟩ : ∃ i,t=i+1 := ⟨t-1,by omega⟩
  exact ⟨s+2^i*d,by rw [hi,hs,pow_succ]; ring⟩

/-- At root 1+2^(t+1)c with c an odd nonunit and t>0, the next t-bit
block forced by a three-bit square consists entirely of ones. -/
theorem sparse_seed_bound {t c : ℕ} (ht : 0 < t) (oc : Odd c) (nc : 1 < c)
    (hsq : s2 ((1+2^(t+1)*c)^2)=3) : t+2 ≤ s2 (1+2^(t+1)*c) := by
  let z := (2:ℕ)^t
  have pz : 1 < z := 𝒶              (by omega) (by decide)
  have Q : (1+2^(t+1)*c)^2=1+2^(t+2)*(c+z*c^2) := by
    dsimp only [z]
    rw [show t+2=(t+1)+1 by omega,pow_succ (2:ℕ) (t+1),pow_succ (2:ℕ) t]
    ring
  rw [Q,separated_weight (𝒶              (by omega : t+2≠0) (by decide : 1<2))] at hsq
  have w1 : s2 1=1 := by decide
  obtain ⟨e,H⟩ := odd_weight_two_form (odd_shift (d:=c^2) ht oc) (by change s2 (c+z*c^2)=2; omega)
  change c+z*c^2=1+2^e at H
  have square : 1 ≤ c^2 := by nlinarith
  have le := 𝒵                   z square
  rw [mul_one] at le
  have te : t ≤ e := by
    by_contra! h
    have hp := 𝒯                    (by decide : 0 < 2) (𝓱            h)
    change 2^e ≤ z at hp
    omega
  have D : z∣2^e := pow_dvd_pow 2 te
  have cd : z∣c-1 := by
    have E : c-1+z*c^2=2^e := by omega
    rw [←E] at D
    exact (𝓧                    (dvd_mul_right _ _)).mpr D
  obtain ⟨d,ed⟩ := cd
  have ec : c=1+z*d := by omega
  have pd : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,mul_zero,add_zero] at ec
    omega
  have ez : (2:ℕ)^e=z*2^(e-t) := by
    dsimp only [z]
    rw [←pow_add,show t+(e-t)=e by omega]
  have hc' : z*(d+c^2)=z*2^(e-t) := by rw [←ez,mul_add,←ed]; omega
  have hc := mul_left_cancel₀ (by omega : z≠0) hc'
  have zl : z ≤ c := by
    have P := 𝒵                   z (show 1 ≤ d by omega)
    rw [mul_one] at P
    omega
  have cs : c ≤ c^2 := by nlinarith
  have tt : t ≤ e-t := by
    by_contra! h
    have hp := 𝒯                    (by decide : 0 < 2) (𝓱            h)
    change 2^(e-t) ≤ z at hp
    omega
  have dv : z∣d+c^2 := hc ▸ pow_dvd_pow 2 tt
  have cm : c ≡ 1 [MOD z] := by rw [ec]; simp [Nat.ModEq,𝓦          ]
  have rem := (cm.pow 2).add_left d
  simp only [one_pow] at rem
  have zero := rem.symm.trans (𝓂.mpr                      dv)
  change (d+1)%z=0%z at zero
  rw [𝓦          ,𝒷                pz,𝔑           ] at zero
  have rd := 𝓔          d (by omega : 0 < z)
  have e' : d%z=z-1 := by
    by_contra! hn
    rw [𝒷                (by omega)] at zero
    omega
  have wd := weight_low_bits d t
  change s2 (d%z) ≤ s2 d at wd
  rw [e',show s2 (z-1)=t from mersenne_weight t] at wd
  have wc : s2 c=1+s2 d := by rw [ec,separated_weight pz,w1]
  rw [separated_weight (𝒶              (by omega : t+1≠0) (by decide : 1<2)),w1,wc]
  omega

end A261593SparseSquare
end

section
namespace A261593SparseSquare

open A261593Weight OMA.S_oeis_a261593

def bitLen (n : ℕ) : ℕ := (𝓛          2 n).length

private theorem square_extension (x j b : ℕ) :
    (x+2^(j+1)*b)^2 ≡ x^2 [MOD 2^(j+2)] := by
  have E : (x+2^(j+1)*b)^2=x^2+2^(j+2)*(x*b+2^j*b^2) := by
    rw [show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j]
    ring
  rw [E]
  simp [Nat.ModEq,𝓦          ]

private theorem fresh_bit {x j : ℕ} (ox : Odd x) (hj : 2 ≤ j) (hx : x^2 < 2^j) :
    (x+2^j)^2 % 2^(j+2) = x^2+2^(j+1) := by
  obtain ⟨b,eb⟩ := ox
  have q : (2:ℕ)^(j+2)*2^(j-2)=2^j*2^j := by
    rw [←pow_add,←pow_add,show (j+2)+(j-2)=j+j by omega]
  have E : (x+2^j)^2=x^2+2^(j+1)+2^(j+2)*(b+2^(j-2)) := by
    rw [mul_add,q,show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j,eb]
    ring
  rw [E,𝓾                        ,𝒷               ]
  rw [show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j]
  omega

theorem next_square_bit {n x p u : ℕ} (en : n=x+2^p*u) (pu : 0 < u)
    (pp : 2 ≤ p) (ox : Odd x) (px : 1 < x) (ws : s2 (n^2)=3) :
    ∃ j v, p ≤ j ∧ j < bitLen (x^2) ∧ n=(x+2^j)+2^(j+1)*v ∧
      s2 ((x+2^j)^2 % 2^(j+2)) ≤ 2 := by
  obtain ⟨t,b,ob,eb⟩ := 𝒜                             (𝒳            pu)
  obtain ⟨v,ev⟩ := ob
  let j := p+t
  have pj : p ≤ j := by dsimp [j]; omega
  have hj : 2 ≤ j := by omega
  have N : n=(x+2^j)+2^(j+1)*v := by
    rw [en,eb,ev,pow_succ (2:ℕ) j]
    dsimp only [j]
    rw [pow_add]
    ring
  have xl : 2^j ≤ n := by omega
  have xx := Nat.mul_le_mul xl xl
  have jd : j+2 ≤ j+j := by omega
  have pw := 𝒯                    (by decide : 0 < 2) jd
  have E : 2^(j+2) ≤ n^2 := by rw [pow_add (2:ℕ) j j] at pw; simpa only [pow_two] using le_trans pw xx
  have qpos := Nat.div_pos E (by positivity : 0 < (2:ℕ)^(j+2))
  have wh := separated_weight (𝓔          (n^2) (by positivity : 0 < (2:ℕ)^(j+2))) (y:=n^2/2^(j+2))
  rw [𝓉              ,ws] at wh
  have wz := (weight_zero_iff (n^2/2^(j+2))).mp
  have eql := square_extension (x+2^j) j v
  rw [←N] at eql
  change n^2%2^(j+2)=(x+2^j)^2%2^(j+2) at eql
  have low : s2 ((x+2^j)^2%2^(j+2)) ≤ 2 := by rw [←eql]; omega
  refine ⟨j,v,pj,?_,N,low⟩
  by_contra! high
  have H : x^2 < 2^bitLen (x^2) := (𝓇                        (by decide : 1<2) _).mp le_rfl
  have hx := lt_of_lt_of_le H (𝒯                    (by decide : 0 < 2) high)
  rw [fresh_bit ox hj hx] at low
  have hv : x^2 < 2^(j+1) := lt_of_lt_of_le hx (𝒯                    (by decide) (by omega))
  have nw := separated_weight (y:=1) hv
  rw [mul_one,show s2 1=1 by decide] at nw
  have odd_sq := (odd_weight_one_iff (ox.pow : Odd (x^2))).mp
  have zero_sq := (weight_zero_iff (x^2)).mp
  have huge : 1 < x^2 := by nlinarith
  omega

end A261593SparseSquare
end

section
/-! Complete classification of odd three-bit squares whose roots have at most
eight binary ones. The finite search checks all nonbinomial root possibilities. -/

namespace A261593SparseSquare

open A261593Weight OMA.S_oeis_a261593

def terminal (x : ℕ) : Bool := decide (s2 x ≤ 2 ∨ s2 (x^2)≠3 ∨ x=7 ∨ x=23)

def search : ℕ → ℕ → ℕ → Bool
  | 0,_,x => terminal x
  | d+1,p,x => terminal x && (𝓓          (bitLen (x^2))).all fun j =>
      decide (j < p ∨ 2 < s2 ((x+2^j)^2%2^(j+2))) || search d (j+1) (x+2^j)

private theorem search_sound {n : ℕ} (sq : s2 (n^2)=3) (big : 2 < s2 n) {d p x u : ℕ}
    (H : search d p x=true) (en : n=x+2^p*u) (pp : 2 ≤ p) (ox : Odd x)
    (xp : 1 < x) (hx : x < 2^p) (budget : s2 n ≤ s2 x+d) : n=7 ∨ n=23 := by
  induction d generalizing p x u with
  | zero =>
    change terminal x=true at H
    rw [en,separated_weight hx] at budget
    have z := (weight_zero_iff u).mp (by omega)
    rw [z,mul_zero,add_zero] at en
    rw [en] at sq big ⊢
    simp only [terminal,decide_eq_true_eq] at H
    exact (H.resolve_left (by omega)).resolve_left (by omega)
  | succ d ih =>
    simp only [search,𝓵               ,𝓑              ,𝓆               ,𝓅             ,
      decide_eq_true_eq] at H
    obtain ⟨fin,tab⟩ := H
    by_cases zu : u=0
    · rw [zu,mul_zero,add_zero] at en
      rw [en] at sq big ⊢
      simp only [terminal,decide_eq_true_eq] at fin
      exact (fin.resolve_left (by omega)).resolve_left (by omega)
    obtain ⟨j,v,jp,lim,N,low⟩ := next_square_bit en (by omega) pp ox xp sq
    have check := (tab j lim).resolve_left (by omega)
    have sz := lt_of_lt_of_le hx (𝒯                    (by decide : 0 < 2) jp)
    have wk := separated_weight (y:=1) sz
    rw [mul_one,show s2 1=1 by decide] at wk
    have od : Odd (x+2^j) := by
      obtain ⟨b,eb⟩ := ox
      obtain ⟨t,et⟩ : ∃ t,j=t+1 := ⟨j-1,by omega⟩
      exact ⟨b+2^t,by rw [eb,et,pow_succ]; ring⟩
    exact ih check N (by omega) od (by omega) (by rw [pow_succ]; omega) (by omega)

def table : Bool := (𝓓          8).all fun s => decide (s=0) || search 6 (s+1) (1+2^s)

private theorem table_verified : table=true := by decide +kernel

/-- The sparse-square ingredient needed by the two original finiteness cases. -/
theorem restricted_square_three (n : ℕ) (on : Odd n) (small : s2 n ≤ 8) (sq : s2 (n^2)=3) :
    n=7 ∨ n=23 ∨ ∃ h : ℕ, 2 ≤ h ∧ n=2^h+1 := by
  obtain ⟨u,eu⟩ := on
  have pu : u≠0 := by
    intro z
    rw [z,mul_zero,zero_add] at eu
    rw [eu] at sq
    contradiction
  obtain ⟨t,c,oc,ec⟩ := 𝒜                             pu
  let s := t+1
  have p : 0 < s := by dsimp only [s]; omega
  have en : n=1+2^s*c := by rw [eu,ec]; dsimp only [s]; rw [pow_succ]; ring
  have pw : 1 < (2:ℕ)^s := 𝒶              (by omega) (by decide)
  by_cases unit : c=1
  · rw [unit,mul_one] at en
    have s2' : 2 ≤ s := by
      by_contra! h
      rw [en,show s=1 by omega] at sq
      contradiction
    exact Or.inr (Or.inr ⟨s,s2',en.trans (add_comm _ _)⟩)
  have pc : 1 < c := by have := 𝒢.mp           oc; omega
  have cap : s < 8 := by
    by_cases h : t=0
    · dsimp only [s]; omega
    have G := sparse_seed_bound (by omega : 0 < t) oc pc (by simpa only [en,s] using sq)
    change t+2 ≤ s2 (1+2^s*c) at G
    rw [←en] at G
    dsimp only [s]
    omega
  have wc : 2 ≤ s2 c := by
    have := (weight_zero_iff c).mp
    have := (odd_weight_one_iff oc).mp
    omega
  have w1 : s2 1=1 := by decide
  have big : 2 < s2 n := by rw [en,separated_weight pw,w1]; omega
  have base := table_verified
  simp only [table,𝓆               ,𝓅             ,𝓑              ,decide_eq_true_eq] at base
  have ok := (base s cap).resolve_left (by omega)
  obtain ⟨v,ev⟩ := oc
  have N : n=(1+2^s)+2^(s+1)*v := by rw [en,ev,pow_succ]; ring
  have od : Odd (1+2^s) := by
    exact ⟨2^t,by dsimp only [s]; rw [pow_succ]; omega⟩
  have wb := separated_weight (y:=1) pw
  rw [mul_one,w1] at wb
  have fin := search_sound sq big ok N (by omega) od (by omega)
    (by rw [pow_succ (2:ℕ) s]; omega) (by omega)
  exact fin.elim Or.inl (fun h => Or.inr (Or.inl h))

end A261593SparseSquare
end

section
/-! A self-contained proof of the original k=9 and k=10 finiteness claims.
No external sparse-square classification is assumed in the statement. -/
namespace LocalA261593Final
open OMA.S_oeis_a261593

theorem finite_weight_nine_and_ten :
    ∀ k : ℕ, k=9 ∨ k=10 → {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Finite :=
  A261593Restricted.original_finite_of_restricted
    (fun n hn hw hs => A261593SparseSquare.restricted_square_three n hn hw hs)

theorem finite_weight_nine :
    {n : ℕ | Odd n ∧ s2 n=9 ∧ s2 (n^2)=9}.Finite :=
  finite_weight_nine_and_ten 9 (Or.inl rfl)

theorem finite_weight_ten :
    {n : ℕ | Odd n ∧ s2 n=10 ∧ s2 (n^2)=10}.Finite :=
  finite_weight_nine_and_ten 10 (Or.inr rfl)

end LocalA261593Final
end


/- Aloui, Jamet, Kaneko, Kopecki, Popoli and Stoll proved mathematical
finiteness at weights 9, 10 and 11. Conjecture 1 of their paper
"On the binary digits of n and n²" (arXiv:2203.05451) predicts finiteness
at weights 14 and 15. The following explicit family refutes the weight-15
case. Its separated square blocks have weights 3, 5 and 7. -/
namespace A261593Weight
open OMA.S_oeis_a261593

theorem fifteen_family (h : ℕ) (hh : 59 ≤ h) :
    let n := 524289 + 2^h * 275414254593
    Odd n ∧ s2 n = 15 ∧ s2 (n^2) = 15 := by
  dsimp only
  have bound : (2 : ℕ)^59 ≤ 2^h := 𝒯                    (by decide) hh
  have h0 : 524289 < 2^h := lt_of_lt_of_le (by decide) bound
  have h1 : 524289^2 < 2^h := lt_of_lt_of_le (by decide) bound
  have h2 : 2*524289*275414254593 < 2^h := lt_of_lt_of_le (by decide) bound
  constructor
  · obtain ⟨t, ht⟩ : ∃ t, h=t+1 := ⟨h-1,by omega⟩
    refine ⟨262144+2^t*275414254593,?_⟩
    rw [ht,pow_succ]
    ring
  · exact ⟨(separated_weight h0).trans (by decide +kernel),
      (separated_square h1 h2).trans (by decide +kernel)⟩

theorem weight_fifteen_infinite : {n : ℕ | Odd n ∧ s2 n=15 ∧ s2 (n^2)=15}.Infinite :=
  pair_implies_infinite (a:=524289) (b:=275414254593)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A261593Weight

theorem OMA.solution : type_of% @OMA.S_oeis_a261593.main :=
  LocalA261593Final.finite_weight_nine_and_ten
