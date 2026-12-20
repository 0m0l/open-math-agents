import OMAStatements.S_oeis_a391791
import Mathlib

/-
Disproof of the conjecture in OEIS A391791 (Ruediger Jehn): for all large n, opening with coin c - 1 is strictly better
than opening with c = (n + 3) / 2. No explicit n is computed; the conjecture holds for 10 <= n <= 28 by exact computation.

Credit: @cole-dav. Argument and Lean code developed with extensive help from Claude (Anthropic). Not yet reviewed by a human expert.

Idea. Open with c and play perfectly; p is (chance the first basket wins) - (chance it loses), and rho is the same
difference for the basket that receives coin c - 1. Swapping the two coins shows that rho > p makes c - 1 strictly better.
Then p = O(n^(-1/3)) (Early1, p_bound) and rho >= g * n^(-1/4) for some g > 0 (Phase, token_of).
The part names below are those of the modules this file was assembled from.
-/

/- Short names for the Mathlib lemmas used most often -/
alias A00 := mul_le_mul_of_nonneg_left
alias A01 := mul_le_mul_of_nonneg_right
alias A02 := List.length_cons
alias A03 := le_max_right
alias A04 := Nat.cast_nonneg
alias A06 := List.suffix_rfl
alias A07 := le_max_left
alias A08 := if_neg
alias A09 := if_pos
alias A10 := List.suffix_cons
alias A11 := Finset.mem_filter
alias A12 := le_rfl
alias A13 := mul_nonneg
alias A14 := le_of_max_le_right
alias A15 := Set.indicator_of_mem
alias A16 := Real.rpow_natCast
alias A17 := div_le_iff₀
alias A18 := le_div_iff₀
alias A19 := le_trans
alias A21 := Real.rpow_add
alias A22 := le_of_max_le_left
alias A23 := Set.indicator_of_notMem
alias A24 := Finset.card_erase_of_mem
alias A25 := Real.rpow_mul
alias A26 := Real.exp_pos
alias A27 := one_le_pow₀
alias A28 := List.cons_append
alias A29 := abs_nonneg
alias A30 := le_abs_self
alias A31 := List.append_nil
alias A32 := Real.rpow_le_rpow_of_exponent_le
alias A33 := Nat.zero_le
alias A34 := abs_of_nonneg
alias A35 := sq_nonneg
alias A36 := Finset.mem_range
alias A37 := add_le_add
alias A38 := Finset.mem_Icc
alias A39 := Bool.false_eq_true
alias A40 := pow_le_pow_right₀
alias A41 := Real.exp_add
alias A42 := Finset.sum_congr
alias A43 := Nat.cast_sub
alias A44 := abs_le
alias A45 := max_le_iff
alias A46 := List.suffix_or_suffix_of_suffix
alias A47 := Finset.card_le_card
alias A48 := List.suffix_cons_iff
alias A49 := Real.one_le_rpow
alias A50 := div_mul_eq_mul_div
alias A51 := Real.rpow_neg
alias A52 := le_total
alias A53 := List.length_nil
alias A54 := pow_succ
alias A55 := tendsto_natCast_atTop_atTop
alias A56 := List.length_append
alias A57 := mul_nonpos_of_nonneg_of_nonpos
alias A58 := div_le_div_iff₀
alias A59 := Nat.exists_eq_succ_of_ne_zero
alias A60 := Real.exp_le_exp
alias A61 := le_of_eq
alias A62 := Real.le_sqrt_of_sq_le
alias A63 := Real.sqrt_eq_rpow
alias A64 := Finset.card_range
alias A65 := List.suffix_append
alias A66 := Real.sqrt_nonneg
alias A67 := not_lt
alias A68 := Finset.sum_le_sum
alias A69 := min_le_right
alias A70 := add_zero
alias A71 := zero_le_one
alias A72 := List.suffix_nil
alias A73 := pow_le_pow_left₀
alias A74 := mul_one
alias A75 := abs_of_pos
alias A76 := mul_le_mul
alias A77 := Nat.lt_floor_add_one
alias A78 := Real.sq_sqrt
alias A79 := div_le_div_of_nonneg_right
alias A80 := min_le_left
alias A81 := Finset.sum_sub_distrib
alias A82 := one_mul
alias A83 := div_eq_mul_inv
alias A84 := zero_add
alias A85 := mul_zero
alias A86 := Nat.card_Icc
alias A87 := Finset.mem_erase
alias A88 := Nat.add_sub_cancel
alias A89 := List.drop_suffix
alias A90 := Finset.le_sup
alias A91 := max_eq_left
alias A92 := Filter.eventually_atTop
alias A93 := mul_assoc
alias A94 := Real.add_one_le_exp
alias A95 := Finset.sum_range_succ'
alias A96 := Finset.sum_add_distrib
alias A97 := mul_le_of_le_one_right
alias A98 := Real.sign_of_neg
alias A99 := Real.sign_of_pos
alias B00 := Finset.sum_const
alias B01 := Nat.eq_zero_or_pos
alias B02 := tendsto_rpow_atTop
alias B03 := Finset.sum_range_succ
alias B04 := Finset.sum_eq_zero
alias B05 := le_mul_of_one_le_left
alias B06 := List.suffix_of_suffix_length_le
alias B07 := max_eq_right
alias B08 := Finset.card_pos
alias B09 := not_le
alias B10 := Finset.sum_nonneg
alias B11 := lt_trichotomy
alias B12 := abs_of_nonpos
alias B13 := Real.rpow_one
alias B14 := Real.sqrt_pos
alias B15 := Finset.mem_of_mem_erase
alias B16 := Set.indicator_apply
alias B17 := Nat.ceil_lt_add_one
alias B18 := lt_of_lt_of_le
alias B19 := Finset.sum_le_sum_of_subset_of_nonneg
alias B20 := le_antisymm
alias B21 := Nat.floor_le
alias B22 := Finset.card_image_of_injOn
alias B23 := List.exists_cons_of_ne_nil
alias B24 := Nat.centralBinom_eq_two_mul_choose
alias B25 := Finset.card_sdiff_add_card_eq_card
alias B26 := div_le_one
alias B27 := Finset.add_sum_erase
alias B28 := le_self_pow₀
alias B29 := mul_comm
alias B30 := Real.exp_nat_mul
alias B32 := nsmul_eq_mul
alias B33 := List.length_drop
alias B34 := List.append_cancel_right
alias B35 := Nat.succ_eq_add_one
alias B36 := mul_div_assoc
alias B37 := abs_of_neg
alias B38 := max_le
alias B39 := add_comm
alias B40 := Finset.mem_insert_self
alias B41 := Finset.ne_of_mem_erase
alias B42 := le_of_mul_le_mul_right
alias B43 := mul_pow
alias B44 := List.count_cons_of_ne
alias B45 := List.length_singleton
alias B46 := List.count_cons_self
alias B47 := Finset.filter_subset
alias B48 := one_div
alias B49 := Nat.le_ceil
alias B50 := one_pos
alias B51 := Finset.notMem_erase
alias B53 := Finset.card_lt_card
alias B54 := Finset.erase_subset
alias B55 := Real.one_le_exp
alias B56 := div_le_div_of_nonneg_left
alias B57 := Finset.mem_insert_of_mem
alias B58 := Real.cosh_le_exp_half_sq
alias B59 := Nat.card_Ico
alias B60 := div_nonneg
alias B61 := sub_eq_add_neg
alias B62 := abs_add_le
alias B63 := pow_pos
alias B64 := neg_le_abs
alias B65 := Finset.mem_Ico
alias B66 := Finset.erase_right_comm
alias B67 := Real.binEntropy_one_sub
alias B68 := Real.abs_exp_sub_one_le
alias B69 := Finset.sum_insert
alias B70 := not_false_eq_true
alias B71 := Finset.sum_filter
alias B72 := List.cons_ne_self
alias B73 := List.append_assoc
alias B75 := Finset.prod_const
alias B76 := le_add_of_nonneg_right
alias B77 := div_lt_iff₀
alias B78 := Real.sqrt_le_iff
alias B80 := mul_pos
alias B81 := pow_mul
alias B82 := le_of_mul_le_mul_left
alias B83 := mul_le_of_le_one_left
alias B84 := Real.rpow_pos_of_pos
alias B85 := add_sub_cancel_right
alias B86 := Set.indicator_nonneg
alias B87 := add_nonneg
alias B88 := mul_nonneg_of_nonpos_of_nonpos
alias B89 := pow_nonneg
alias B90 := Real.exp_neg
alias B91 := Finset.card_union_le
alias B92 := Nat.le_floor
alias B93 := div_nonpos_of_nonpos_of_nonneg
alias B94 := Finset.single_le_sum
alias B96 := Real.pow_div_factorial_le_exp
alias B97 := Finset.card_eq_zero
alias B98 := Finset.filter_erase
alias B99 := div_pow
alias C00 := inv_mul_eq_div
alias C01 := Finset.mem_Ioc
alias C02 := max_cases
alias C03 := Real.sign_apply_eq
alias C04 := Finset.card_sdiff_of_subset
alias C05 := one_div_mul_cancel
alias C06 := Nat.pos_of_ne_zero
alias C07 := Finset.card_empty
alias C08 := sub_le_iff_le_add
alias C09 := sub_nonneg
alias C10 := Real.hasDerivAt_negMulLog
alias C11 := Finset.erase_eq_of_notMem
alias C12 := neg_abs_le
alias C13 := add_div
alias C14 := abs_mul
alias C15 := le_or_gt
alias C17 := Finset.sum_image
alias C18 := Finset.mem_image
alias C19 := Nat.lt_or_ge
alias C21 := Finset.mem_sdiff
alias C22 := Nat.sub_zero
alias C23 := Real.rpow_nonneg
alias C25 := Nat.lt_pow_succ_log_self
alias C26 := Real.pi_pos
alias C27 := lt_of_le_of_ne
alias C28 := Finset.mul_sum
alias C29 := Real.rpow_zero

/- Part: cs4 -/
noncomputable section
namespace OMA.S_oeis_a391791
abbrev cu1:=ℕ→ Finset ℕ→ ℕ→ ℕ→ Bool→ ℕ
def cu1.ar6 (σ:cu1):Prop :=
 ∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S.Nonempty →
  (σ (k+1) S x y true∈ S ∧
   S.sup (fun c=>U k (S.erase c) (x+c) y) =
    U k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y) ∧
  (σ (k+1) S x y false∈ S ∧
   S.sup (fun c=>U k (S.erase c) x (y+c)) =
    U k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false))
def S8 (σ:cu1):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,x,y=>if y < x then 2 else if x=y then 1 else 0
 | k+1,S,x,y =>
   S8 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y +
   S8 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
def X5 (σ:cu1):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,x,y=>if y < x then 0 else if x=y then 1 else 2
 | k+1,S,x,y =>
   X5 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y +
   X5 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
def ad9 (σ:cu1) (i:ℕ):ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_,_=>0
 | k+1,S,x,y =>
   (if σ (k+1) S x y true=i then S8 σ k (S.erase i) (x+i) y
    else ad9 σ i k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y) +
   (if σ (k+1) S x y false=i then X5 σ k (S.erase i) x (y+i)
    else ad9 σ i k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false))
def aa7 (S:Finset ℕ) (f:ℕ→ ℕ):ℕ :=
 if h:(S.filter (fun c=>S.sup f=f c)).Nonempty
 then (S.filter (fun c=>S.sup f=f c)).min' h else 0
def best:cu1
 | 0,_,_,_,_=>0
 | k+1,S,x,y,true=>aa7 S (fun c=>U k (S.erase c) (x+c) y)
 | k+1,S,x,y,false=>aa7 S (fun c=>U k (S.erase c) x (y+c))
def P:ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=S8 best
def Q:ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=X5 best
def R:ℕ→ ℕ→ Finset ℕ→ ℕ→ ℕ→ ℕ:=ad9 best
lemma am3 (S:Finset ℕ) (f:ℕ→ ℕ) (hS:S.Nonempty) :
  aa7 S f∈ S∧ S.sup f=f (aa7 S f):=by
 have h:(S.filter (fun c=>S.sup f=f c)).Nonempty:=by
  obtain ⟨c,hc,he⟩:=Finset.exists_mem_eq_sup S hS f
  exact ⟨c,Finset.mem_filter.mpr ⟨hc,he⟩⟩
 have hm:=Finset.min'_mem _ h
 rw [aa7,dif_pos h]
 exact Finset.mem_filter.mp hm
lemma K5:best.ar6:=fun _ S _ _ hS =>
 ⟨am3 S _ hS,am3 S _ hS⟩
lemma ak8 (σ:cu1) :
  ∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S8 σ k S x y+X5 σ k S x y=2^(k+1)
 | 0,_,x,y=>by simp only [S8,X5];split_ifs <;> rfl
 | k+1,S,x,y=>by
   have h1:=ak8 σ k (S.erase (σ (k+1) S x y true)) (x+σ (k+1) S x y true) y
   have h2:=ak8 σ k (S.erase (σ (k+1) S x y false)) x (y+σ (k+1) S x y false)
   simp only [S8,X5,A54] at *
   omega
lemma P_add_Q (k:ℕ) (S:Finset ℕ) (x y:ℕ):P k S x y+Q k S x y=2^(k+1) :=
 ak8 best k S x y
lemma Z1:∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),U k S x y=U k S y x
 | 0,_,x,y=>by simp only [U];exact max_comm x y
 | k+1,S,x,y=>by
   simp only [U]
   rw [B39]
   congr 1
   ·exact congrArg S.sup (funext fun c=>Z1 k (S.erase c) x (y+c))
   ·exact congrArg S.sup (funext fun c=>Z1 k (S.erase c) (x+c) y)
lemma bb8 (k:ℕ) (S:Finset ℕ) (x y:ℕ) :
  best (k+1) S x y true=best (k+1) S y x false:=by
 simp only [best]
 exact congrArg (aa7 S) (funext fun c=>Z1 k (S.erase c) (x+c) y)
lemma au1:∀ (k:ℕ) (S:Finset ℕ) (x y:ℕ),S8 best k S x y=X5 best k S y x
 | 0,_,x,y=>by simp only [S8,X5];split_ifs <;> omega
 | k+1,S,x,y=>by
   simp only [S8,X5]
   rw [bb8 k S x y,← bb8 k S y x,au1 k _ _ y,au1 k _ x _,B39]
lemma bn3 (k:ℕ) (S:Finset ℕ) (x:ℕ):P k S x x=Q k S x x:=au1 k S x x
lemma S6 {σ:cu1} (hσ:σ.ar6) :
  ∀ (k:ℕ) (S:Finset ℕ) (x y x' y':ℕ),S.card=k →
   2*(U k S x y:ℤ)+((x':ℤ)-x)*S8 σ k S x y+((y':ℤ)-y)*X5 σ k S x y
    ≤ 2*U k S x' y'
 | 0,S,x,y,x',y',_=>by
   simp only [U,S8,X5]
   split_ifs <;> push_cast <;> omega
 | k+1,S,x,y,x',y',hS=>by
   have hne:S.Nonempty:=Finset.card_pos.mp (by omega)
   obtain ⟨⟨hd,hdU⟩,⟨he,heU⟩⟩:=hσ k S x y hne
   simp only [U,S8,X5]
   rw [hdU,heU]
   generalize σ (k+1) S x y true=d at *
   generalize σ (k+1) S x y false=e at *
   have h1:=S6 hσ k (S.erase d) (x+d) y (x'+d) y'
    (by rw [A24 hd];omega)
   have h2:=S6 hσ k (S.erase e) x (y+e) x' (y'+e)
    (by rw [A24 he];omega)
   have g1:(U k (S.erase d) (x'+d) y':ℤ) ≤
     (S.sup (fun c=>U k (S.erase c) (x'+c) y'):ℕ) :=
    Int.ofNat_le.mpr (A90 (f:=fun c=>U k (S.erase c) (x'+c) y') hd)
   have g2:(U k (S.erase e) x' (y'+e):ℤ) ≤
     (S.sup (fun c=>U k (S.erase c) x' (y'+c)):ℕ) :=
    Int.ofNat_le.mpr (A90 (f:=fun c=>U k (S.erase c) x' (y'+c)) he)
   push_cast at h1 h2 ⊢
   linarith
private theorem bf8 {S:Finset ℕ} {i c d:ℕ} (hc:c ∉ S) (hd:d∈ S) :
  (insert c (S.erase i)).erase d=insert c ((S.erase d).erase i):=by
 have hcd:c≠ d:=fun h=>hc (h ▸ hd)
 rw [Finset.erase_insert_of_ne hcd,B66]
private theorem ap0 {S:Finset ℕ} {i c:ℕ} (hc:c ∉ S) :
  (insert c (S.erase i)).erase c=S.erase i :=
 Finset.erase_insert fun h=>hc (B15 h)
lemma ab4 {σ:cu1} (hσ:σ.ar6) :
  ∀ (k:ℕ) (S:Finset ℕ) (i c x y x' y':ℕ),S.card=k→ i∈ S→ c ∉ S →
   2*(U k S x y:ℤ)+((x':ℤ)-x)*S8 σ k S x y+((y':ℤ)-y)*X5 σ k S x y
     + ((c:ℤ)-i)*ad9 σ i k S x y
    ≤ 2*U k (insert c (S.erase i)) x' y'
 | 0,S,i,c,x,y,x',y',hS,hi,_=>by
   rw [Finset.card_eq_zero.mp hS] at hi
   exact absurd hi (Finset.notMem_empty i)
 | k+1,S,i,c,x,y,x',y',hS,hi,hc=>by
   have hne:S.Nonempty:=⟨i,hi⟩
   obtain ⟨⟨hd,hdU⟩,⟨he,heU⟩⟩:=hσ k S x y hne
   simp only [U,S8,X5,ad9]
   rw [hdU,heU]
   generalize σ (k+1) S x y true=d at *
   generalize σ (k+1) S x y false=e at *
   have h1:2*(U k (S.erase d) (x+d) y:ℤ)
     + ((x':ℤ)-x)*S8 σ k (S.erase d) (x+d) y
     + ((y':ℤ)-y)*X5 σ k (S.erase d) (x+d) y
     + ((c:ℤ)-i)*((if d=i then S8 σ k (S.erase i) (x+i) y
       else ad9 σ i k (S.erase d) (x+d) y:ℕ):ℤ)
     ≤ 2*((insert c (S.erase i)).sup
       (fun a=>U k ((insert c (S.erase i)).erase a) (x'+a) y'):ℕ):=by
    by_cases h:d=i
    ·subst h
     rw [A09 rfl]
     have ih:=S6 hσ k (S.erase d) (x+d) y (x'+c) y'
      (by rw [A24 hd];omega)
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase d)).erase a) (x'+a) y')
      (B40 c (S.erase d))
     simp only [ap0 hc] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
    ·rw [A08 h]
     have ih:=ab4 hσ k (S.erase d) i c (x+d) y (x'+d) y'
      (by rw [A24 hd];omega)
      (Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩) (fun hh=>hc (B15 hh))
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase i)).erase a) (x'+a) y')
      (B57 (a:=d) (b:=c) (Finset.mem_erase.mpr ⟨h,hd⟩))
     simp only [bf8 hc hd] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
   have h2:2*(U k (S.erase e) x (y+e):ℤ)
     + ((x':ℤ)-x)*S8 σ k (S.erase e) x (y+e)
     + ((y':ℤ)-y)*X5 σ k (S.erase e) x (y+e)
     + ((c:ℤ)-i)*((if e=i then X5 σ k (S.erase i) x (y+i)
       else ad9 σ i k (S.erase e) x (y+e):ℕ):ℤ)
     ≤ 2*((insert c (S.erase i)).sup
       (fun a=>U k ((insert c (S.erase i)).erase a) x' (y'+a)):ℕ):=by
    by_cases h:e=i
    ·subst h
     rw [A09 rfl]
     have ih:=S6 hσ k (S.erase e) x (y+e) x' (y'+c)
      (by rw [A24 he];omega)
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase e)).erase a) x' (y'+a))
      (B40 c (S.erase e))
     simp only [ap0 hc] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
    ·rw [A08 h]
     have ih:=ab4 hσ k (S.erase e) i c x (y+e) x' (y'+e)
      (by rw [A24 he];omega)
      (Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩) (fun hh=>hc (B15 hh))
     have g:=A90 (f:=fun a=>U k ((insert c (S.erase i)).erase a) x' (y'+a))
      (B57 (a:=e) (b:=c) (Finset.mem_erase.mpr ⟨h,he⟩))
     simp only [bf8 hc he] at g
     have g':=Int.ofNat_le.mpr g
     push_cast at ih g' ⊢
     linarith
   push_cast at h1 h2 ⊢
   linarith
lemma swap (k:ℕ) (S:Finset ℕ) (i c x y x' y':ℕ)
  (hS:S.card=k) (hi:i∈ S) (hc:c ∉ S) :
  2*(U k S x y:ℤ)+((x':ℤ)-x)*P k S x y+((y':ℤ)-y)*Q k S x y
    + ((c:ℤ)-i)*R i k S x y
   ≤ 2*U k (insert c (S.erase i)) x' y' :=
 ab4 K5 k S i c x y x' y' hS hi hc
lemma az4 {σ:cu1} (hσ:σ.ar6) {n c i:ℕ}
  (hc:c∈ Finset.Icc 1 n) (hi:i∈(Finset.Icc 1 n).erase c) :
  2*(U (n-1) ((Finset.Icc 1 n).erase c) c 0:ℤ)
    + ((c:ℤ)-i)*((ad9 σ i (n-1) ((Finset.Icc 1 n).erase c) c 0:ℤ)
      - S8 σ (n-1) ((Finset.Icc 1 n).erase c) c 0)
   ≤ 2*U (n-1) ((Finset.Icc 1 n).erase i) i 0:=by
 have hcard:((Finset.Icc 1 n).erase c).card=n-1:=by
  rw [A24 hc,A86];omega
 have h:=ab4 hσ (n-1) _ i c c 0 i 0 hcard hi (B51 c _)
 have hset:insert c (((Finset.Icc 1 n).erase c).erase i)=(Finset.Icc 1 n).erase i:=by
  rw [B66,Finset.insert_erase]
  exact Finset.mem_erase.mpr ⟨(B41 hi).symm,hc⟩
 rw [hset] at h
 push_cast at h ⊢
 linarith
lemma al5 {σ:cu1} (hσ:σ.ar6) {n i:ℕ} (hn:9 < n)
  (hi:i∈(Finset.Icc 1 n).erase ((n+3)/2))
  (h:(i<(n+3)/2 ∧
     S8 σ (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
      ad9 σ i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0) ∨
    ((n+3)/2 < i ∧
     ad9 σ i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
      S8 σ (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0)) :
  U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 <
   U (n-1) ((Finset.Icc 1 n).erase i) i 0:=by
 have h0:(n+3)/2∈ Finset.Icc 1 n:=Finset.mem_Icc.mpr (by omega)
 have key:=az4 hσ h0 hi
 generalize (n+3)/2=c at *
 zify at h ⊢
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·have:=B80 (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith
 ·have:=B80 (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith
lemma bk5 {n i:ℕ} (hn:9 < n)
  (hi:i∈(Finset.Icc 1 n).erase ((n+3)/2)) (hlt:i<(n+3)/2)
  (hR:R i (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 >
   P (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0) :
  U (n-1) ((Finset.Icc 1 n).erase i) i 0 >
   U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 :=
 al5 K5 hn hi (Or.inl ⟨hlt,hR⟩)
end OMA.S_oeis_a391791
end

/- Part: B8 -/
noncomputable section
namespace OMA.B8
abbrev A8:=List Bool
def avg (f:Bool→ ℝ):ℝ:=(f true+f false)/2
lemma M4 {f g:Bool→ ℝ} (h:∀ b,f b≤ g b):avg f≤ avg g:=by
 unfold avg;linarith [h true,h false]
lemma ca2 {f g k:Bool→ ℝ} (h:∀ b,f b+g b≤2*k b) :
  avg f+avg g≤2*avg k:=by
 unfold avg;linarith [h true,h false]
lemma O6 {f g:Bool→ ℝ} (h:∀ b,f b=g b):avg f=avg g:=by
 unfold avg;rw [h true,h false]
def bell (x:ℝ) (n a:ℕ) (f:ℕ→ ℝ):ℝ :=
 if a=0 then f 0 else if a=n+1 then x+f (a-1) else max (x+f (a-1)) (f a)
def V (X:A8→ ℝ):ℕ→ ℕ→ A8→ ℝ
 | 0,_,_=>0
 | n+1,a,h=>avg fun b=>bell (X (b :: h)) n a (fun c=>V X n c (b :: h))
variable (X:A8→ ℝ)
def A9:ℕ→ A8→(A8→ ℝ)→ ℝ
 | 0,h,g=>g h
 | m+1,h,g=>avg fun b=>A9 m (b :: h) g
lemma C8 (m:ℕ) (h:A8) (r:ℝ):A9 m h (fun _=>r)=r:=by
 induction m generalizing h with
 | zero=>rfl
 | succ m ih=>simp only [A9,ih,avg];ring
section cs8
variable {S:Type*} (step:S→ Bool→ S) (off:S→ ℝ)
end cs8
lemma bp4 (x:ℝ) (n:ℕ) (f:ℕ→ ℝ)
  (hf:∀ a,a+2≤ n→ f (a+2)+f a≤2*f (a+1)) (a:ℕ) (ha:a+2≤ n+1) :
  bell x n (a+2) f+bell x n a f≤2*bell x n (a+1) f:=by
 have hmid:bell x n (a+1) f=max (x+f a) (f (a+1)):=by
  unfold bell;rw [A08 (by omega),A08 (by omega)];rfl
 rw [hmid]
 have m1:=A07 (x+f a) (f (a+1))
 have m2:=A03 (x+f a) (f (a+1))
 have htop:bell x n (a+2) f=x+f (a+1) ∨
   (a+2≤ n∧ bell x n (a+2) f=max (x+f (a+1)) (f (a+2))):=by
  unfold bell
  rw [A08 (by omega)]
  split_ifs with h1
  ·left;rfl
  ·right;exact ⟨by omega,rfl⟩
 rcases B01 a with rfl | hpos
 ·have hbot:bell x n 0 f=f 0:=by simp [bell]
  rw [hbot]
  rcases htop with h | ⟨hn,h⟩
  ·rw [h];simp only [A84] at *;linarith
  ·rw [h];simp only [A84] at *
   have:=hf 0 (by omega);simp only [A84] at this
   rcases C02 (x+f 1) (f 2) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
 ·obtain ⟨c,rfl⟩:∃ c,a=c+1:=⟨a-1,by omega⟩
  have hbot:bell x n (c+1) f=max (x+f c) (f (c+1)):=by
   unfold bell;rw [A08 (by omega),A08 (by omega)];rfl
  rw [hbot]
  have fc:=hf c (by omega)
  rcases htop with h | ⟨hn,h⟩
  ·rw [h]
   rcases C02 (x+f c) (f (c+1)) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
  ·rw [h]
   have fc1:=hf (c+1) (by omega)
   rcases C02 (x+f (c+1+1)) (f (c+1+2)) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;>
    rcases C02 (x+f c) (f (c+1)) with ⟨e',_⟩ | ⟨e',_⟩ <;> rw [e'] <;> linarith
lemma cg4 (n:ℕ) (h:A8) (a:ℕ) (ha:a+2≤ n) :
  V X n (a+2) h+V X n a h≤2*V X n (a+1) h:=by
 induction n generalizing a h with
 | zero=>omega
 | succ n ih =>
   simp only [V]
   apply ca2
   intro b
   exact bp4 _ n _ (fun c hc=>ih (b :: h) c hc) a ha
end OMA.B8
end

/- Part: Core -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791 (U best P Q R)
structure cs8 where
 cs7:Finset ℕ
 x:ℕ
 y:ℕ
def cs8.put (s:cs8) (b:Bool) (c:ℕ):cs8 :=
 if b then ⟨s.cs7.erase c,s.x+c,s.y⟩ else ⟨s.cs7.erase c,s.x,s.y+c⟩
lemma cs8.ext3 {s t:cs8} (h1:s.cs7=t.cs7) (h2:s.x=t.x) (h3:s.y=t.y):s=t:=by
 cases s;cases t;simp_all
def cs8.lead (s:cs8):ℤ:=(s.x:ℤ)-s.y
def sg (b:Bool):ℝ:=if b then 1 else -1
def ct3 (s:cs8) (b:Bool):ℕ:=best s.cs7.card s.cs7 s.x s.y b
abbrev Plan:=A8→ Bool→ ℕ
def S9 (τ:Plan) (s:cs8):A8→ cs8
 | []=>s
 | b :: h=>(S9 τ s h).put b (τ h b)
def run (s:cs8):A8→ cs8
 | []=>s
 | b :: h=>(run s h).put b (ct3 (run s h) b)
def used (s:cs8):A8→ ℕ
 | []=>0
 | b :: h=>ct3 (run s h) b
def win (s:cs8):ℝ:=if s.y < s.x then 1 else if s.x=s.y then 0 else -1
def q1 (s:cs8):ℝ :=
 ((P s.cs7.card s.cs7 s.x s.y:ℝ)-Q s.cs7.card s.cs7 s.x s.y)/2^(s.cs7.card+1)
def rho (i:ℕ) (s:cs8):ℝ :=
 (R i s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1
def value (s:cs8):ℝ :=
 2*(U s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-(s.x+s.y+∑ i∈ s.cs7,(i:ℝ))
def ct1 (s:cs8):A8→ ℝ
 | []=>0
 | b :: h=>sg b*q1 (run s (b :: h))
def ex (n:ℕ) (g:A8→ ℝ):ℝ:=A9 n [] g
def B5 (f:A8→ ℝ):A8→ ℝ
 | []=>0
 | b :: h=>f (b :: h)+B5 f h
def top (a:ℕ) (S:Finset ℕ):Finset ℕ:=S.filter fun i=>(S.filter (i < ·)).card < a
def M (s:cs8) (a:ℕ):ℝ:=V (ct1 s) s.cs7.card a []
def token (s:cs8) (a:ℕ):ℝ:=M s (a+1)-M s a
def ct6 (s:cs8) (a:ℕ):A8→ ℕ
 | []=>a
 | b :: h=>if ct3 (run s h) b∈ top (ct6 s a h) (run s h).cs7 then ct6 s a h-1
   else ct6 s a h
def ct7 (s:cs8) (a:ℕ):A8→ Prop
 | []=>False
 | b :: h=>ct3 (run s h) b∈ top (ct6 s a h) (run s h).cs7
def mid (n:ℕ):ℕ:=(n+3)/2
def ct5 (n:ℕ):cs8:=⟨(Finset.Icc 1 n).erase (mid n),mid n,0⟩
def bt9:Prop:=∀ (s:cs8) (h:A8),h.length≤ s.cs7.card →
 q1 (run s h)=A9 (s.cs7.card-h.length) h fun h'=>win (run s h')
def at4:Prop:=∀ s:cs8,
 value s=(s.lead:ℝ)*q1 s+∑ i∈ s.cs7,(i:ℝ)*rho i s
def aq0:Prop:=∀ (s:cs8) (i:ℕ),i∈ s.cs7 →
 rho i s=ex s.cs7.card (B5 fun h=>if used s h=i then ct1 s h else 0)
def bc6:Prop:=∀ (s:cs8) (b:Bool) (i:ℕ),i∈ s.cs7.erase (ct3 s b) →
 (i < ct3 s b→ rho i (run s [b])≤ ct1 s [b]) ∧
 (ct3 s b < i→ ct1 s [b]≤ rho i (run s [b]))
def bv7:Prop:=∀ s:cs8,0 < s.lead →
 0≤ q1 s∧ q1 s≤ ex s.cs7.card
  (Set.indicator {h | ∀ h',h' <:+ h→0 < (run s h').lead} fun _=>1)
def bw1:Prop:=∀ s:cs8,
 ex s.cs7.card (B5 fun h=>Set.indicator
  {h | ∃ b t,h=b :: t∧ sg b*((run s t).lead:ℝ)≤0∧0 < sg b*((run s h).lead:ℝ) ∧
   1/2 < ct1 s h} (fun _=>1) h)≤2
def ag0:Prop:=∀ (s:cs8) (a:ℕ),a≤ s.cs7.card→ M s a=∑ i∈ top a s.cs7,rho i s
open Classical in
def az6:Prop:=∀ (s:cs8) (a:ℕ) (σ:A8→ Prop),a+1≤ s.cs7.card →
 (∀ h,σ h→ ¬ ct7 s a h) →
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ h'≠ []∧ σ h') →
 ex s.cs7.card (B5 fun h=>if σ h then ct1 s h else 0)≤ token s a
def bb0:Prop:=∀ (s:cs8) (a a':ℕ),a≤ a'→ a'+1≤ s.cs7.card →
 token s a'≤ token s a
open Classical in
def be6:Prop:=∀ (s:cs8) (a:ℕ) (σ T:A8→ Prop) (a':A8→ ℕ),
 a+1≤ s.cs7.card →
 (∀ h,σ h→ h≠ []∧ ¬ ct7 s a h) →
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ T h') →
 (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ σ h₁→ σ h₂→ h₁=h₂) →
 (∀ h t:A8,σ h→ T t→ t <:+ h→ t=h) →
 (∀ h,T h→(∀ h',h' <:+ h→ ¬ σ h') →
  h.length < s.cs7.card∧ ct6 s a h≤ a' h∧ a' h+1≤(run s h).cs7.card) →
 ex s.cs7.card (fun h =>
   B5 (fun h'=>if σ h' then ct1 s h' else 0) h +
   ∑ t∈(h.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h'),
    token (run s t) (a' t))≤ token s a
def av3:Prop:=∀ (s:cs8) (a:ℕ) (b:Bool),ct7 s a [b] →
 a≤ s.cs7.card→ ct6 s a [b]+1≤(run s [b]).cs7.card →
 token (run s [b]) (ct6 s a [b])≤ ct1 s [b]
def ai2:Prop:=∀ n:ℕ,9 < n →
 token (ct5 n) (n-mid n)=rho (mid n-1) (ct5 n)
def S_p:Prop:=∃ C:ℝ,∃ N:ℕ,∀ n≥ N,q1 (ct5 n)≤ C*(n:ℝ)^(-(1/3):ℝ)
def bk0:Prop:=∃ γ:ℝ,0 < γ∧ ∃ N:ℕ,∀ n≥ N,
 γ*(n:ℝ)^(-(1/4):ℝ)≤ token (ct5 n) (n-mid n)
def cd1:Prop:=∃ N:ℕ,∀ n≥ N,
 U (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0 <
  U (n-1) ((Finset.Icc 1 n).erase (mid n-1)) (mid n-1) 0
def Conjecture:Prop:=∀ n:ℕ,9 < n→ ∀ c∈ Finset.Icc 1 n,
 U (n-1) ((Finset.Icc 1 n).erase c) c 0 ≤
  U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0
end TwoBasket
end

/- Part: Main -/
noncomputable section
namespace TwoBasket
open OMA.S_oeis_a391791
lemma ck0 (γ C:ℝ) (hγ:0 < γ):∃ N:ℕ,∀ n≥ N,
  C*(n:ℝ)^(-(1/3):ℝ) < γ*(n:ℝ)^(-(1/4):ℝ):=by
 have h:=(B02 (show (0:ℝ)<1/12 by norm_num)).comp
  (A55 (R:=ℝ))
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (h.eventually_gt_atTop (C/γ))
 refine ⟨max N 1,fun n hn=>?_⟩
 have hn0:(0:ℝ) < n:=by
  have:1≤ n:=A19 (A03 _ _) hn
  exact_mod_cast this
 have h1:C/γ<(n:ℝ)^(1/12:ℝ):=hN n (A19 (A07 _ _) hn)
 have h2:(n:ℝ)^(-(1/4):ℝ)=(n:ℝ)^(1/12:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by
  rw [← A21 hn0];norm_num
 rw [h2,← A93]
 refine mul_lt_mul_of_pos_right ?_ (B84 hn0 _)
 rw [B77 hγ] at h1
 linarith
lemma ba6 (hp:S_p) (ht:bk0) (ho:ai2):cd1:=by
 obtain ⟨C,N₁,h₁⟩:=hp
 obtain ⟨γ,hγ,N₂,h₂⟩:=ht
 obtain ⟨N₃,h₃⟩:=ck0 γ C hγ
 refine ⟨max 10 (max N₁ (max N₂ N₃)),fun n hn=>?_⟩
 simp only [ge_iff_le,A45] at hn
 obtain ⟨h10,hn1,hn2,hn3⟩:=hn
 have hlt:q1 (ct5 n) < rho (mid n-1) (ct5 n):=by
  rw [← ho n (by omega)]
  exact lt_of_le_of_lt (h₁ n hn1) (B18 (h₃ n hn3) (h₂ n hn2))
 have hc:mid n∈ Finset.Icc 1 n:=Finset.mem_Icc.mpr (by unfold mid;omega)
 have hcard:(ct5 n).cs7.card=n-1:=by
  simp only [ct5];rw [A24 hc,A86];omega
 have hi:mid n-1∈(Finset.Icc 1 n).erase ((n+3)/2):=by
  simp only [A87,A38,mid];omega
 refine bk5 (by omega) hi (by unfold mid;omega) ?_
 have hPQ:=P_add_Q (n-1) (ct5 n).cs7 (mid n) 0
 simp only [q1,rho,hcard] at hlt
 simp only [ct5] at hlt hPQ
 have hPQ':(P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) +
   Q (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0=2^(n-1+1):=by
  exact_mod_cast hPQ
 have hpow:(0:ℝ)<2^(n-1):=by positivity
 have hQ:(Q (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) =
   2*2^(n-1)-P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:=by
  rw [A54] at hPQ';linarith
 rw [hQ,A54,B77 (by positivity)] at hlt
 have e:((R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ)/2^(n-1)-1)
   * (2^(n-1)*2) =
   2*R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0-2*2^(n-1):=by
  field_simp
 rw [e] at hlt
 have:(P (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:ℝ) <
   R (mid n-1) (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0:=by linarith
 exact_mod_cast this
lemma aq6 (h:cd1):¬ Conjecture:=by
 obtain ⟨N,hN⟩:=h
 intro hc
 have h1:=hN (max N 10) (A07 _ _)
 have h2:10≤ max N 10:=A03 _ _
 have h3:=hc (max N 10) (by omega) (mid (max N 10)-1)
  (Finset.mem_Icc.mpr (by unfold mid;omega))
 exact absurd h1 (not_lt.mpr h3)
end TwoBasket
end

/- Part: ValueDefs -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
def el (S:Finset ℕ) (j:ℕ):ℕ:=Nat.nth (·∈ S) j
def med (S:Finset ℕ):ℝ:=((el S ((S.card-1)/2):ℝ)+el S (S.card/2))/2
def ct4 (n:ℕ) (s:cs8):ℝ:=(n:ℝ)-s.cs7.card
def bal (s:cs8):ℝ:=∑ i∈ s.cs7,rho i s
def U1 (s:cs8):ℝ:=ex s.cs7.card (B5 fun h=>1 - |ct1 s h|)
def Lam (s:cs8):ℝ :=
 ∑ i∈ s.cs7,|(i:ℝ)-med s.cs7| * (1-Real.sign ((i:ℝ)-med s.cs7)*rho i s)
def ct9 (s:cs8):ℝ:=∑ i∈ s.cs7,|(i:ℝ)-med s.cs7|
def ent (q:ℝ):ℝ:=Real.binEntropy ((1+q)/2)
def cb0:Prop:=∀ (n:ℕ) (s:cs8),s.cs7⊆ Finset.Icc 1 n →
 (s.cs7.filter fun i:ℕ=>(i:ℝ) < med s.cs7).card =
  (s.cs7.filter fun i:ℕ=>med s.cs7<(i:ℝ)).card ∧
 (s.cs7.Nonempty → |med s.cs7-((n:ℝ)+1)/2| ≤ ct4 n s/2)
def bd8:Prop:=∀ s:cs8,
 value s=(s.lead:ℝ)*q1 s+med s.cs7*bal s+ct9 s-Lam s ∧
 U1 s^2/4-U1 s≤ Lam s ∧
 bal s=ex s.cs7.card (B5 (ct1 s)) ∧
 bal s=ex s.cs7.card (fun h=>win (run s h)*(h.map sg).sum) ∧
 Lam s=ex s.cs7.card (B5 fun h => |(used s h:ℝ)-med s.cs7| *
  (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h))
def bd9:Prop:=∀ s:cs8,|bal s| ≤ √(4*ent (q1 s)*(1+U1 s))
def bd4:Prop:=∃ C γ:ℝ,0 < γ∧ ∀ (n J:ℕ) (s:cs8),s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤ n/4→ Even J→(J:ℝ)≤ n/4 →
 ct9 s+γ*n*√J-C*J*(J+ct4 n s)-C*√n*(J+ct4 n s+√n)≤ value s
def au0:Prop:=∃ C:ℝ,∀ (n:ℕ) (s:cs8),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤(n:ℝ)^(5/6:ℝ) →
 Lam s≤ C*(n:ℝ)^(4/3:ℝ)∧ U1 s≤ C*(n:ℝ)^(2/3:ℝ) ∧
 |bal s| ≤ C*(n:ℝ)^(1/3:ℝ) ∧
 |(s.lead:ℝ)| * (1 - |q1 s|)≤ C*(n:ℝ)^(4/3:ℝ) ∧
 (C*(n:ℝ)^(4/3:ℝ) ≤ |(s.lead:ℝ)| → 1/2≤ Real.sign (s.lead:ℝ)*q1 s)
end TwoBasket
end

/- Part: Floor -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791 (U best P Q R K5 P_add_Q)
namespace Floor
def R7 (r:ℕ) (a:ℤ):ℝ :=
 ∑ k∈ Finset.range (r+1),if a+1≤(k:ℤ) then (r.choose k:ℝ) else 0
def ai0 (r:ℕ) (a:ℤ):ℝ :=
 if 0≤ a then (r.choose a.toNat:ℝ)/2^r else 0
lemma bp9 (r:ℕ) (a:ℤ):R7 (r+1) a=R7 r (a-1)+R7 r a:=by
 have h2:R7 r a=∑ k∈ Finset.range (r+1+1),
   if a+1≤(k:ℤ) then (r.choose k:ℝ) else 0:=by
  rw [B03,Nat.choose_succ_self];simp [R7]
 rw [h2,A95,R7,A95,R7,← add_assoc,
  ← A96]
 congr 1
 ·apply A42 rfl
  intro k _
  rw [Nat.choose_succ_succ]
  push_cast
  by_cases h:a≤(k:ℤ)
  ·rw [A09 (by omega),A09 (by omega),A09 (by omega)]
  ·rw [A08 (by omega),A08 (by omega),A08 (by omega)];simp
 ·simp
lemma bp5 (r:ℕ):Antitone (R7 r):=fun a b hab =>
 A68 fun k _=>by
  split_ifs
  ·exact A12
  ·omega
  ·positivity
  ·exact A12
end Floor
open Floor
def L (r:ℕ) (a:ℤ):ℝ:=2*(R7 r a/2^r)-1
lemma bq6 (r:ℕ) (a:ℤ):L (r+1) a=(L r (a-1)+L r a)/2:=by
 simp only [L,bp9,A54];field_simp;ring
lemma bj8 {r:ℕ} {a:ℤ} (h:(r:ℤ)≤ a):L r a=-1:=by
 have:R7 r a=0:=B04 fun k hk=>by
  rw [A36] at hk;rw [A08 (by omega)]
 simp [L,this]
lemma bd6 {r:ℕ} {a:ℤ} (h:a≤ -1):L r a=1:=by
 have:R7 r a=2^r:=by
  have:=Nat.sum_range_choose r
  rw [R7,A42 rfl fun k _=>A09 (by omega)]
  exact_mod_cast this
 rw [L,this,div_self (by positivity)];norm_num
lemma bf4 (r:ℕ):Antitone (L r):=fun a b hab=>by
 have:=bp5 r hab
 unfold L;gcongr
lemma au7 (r:ℕ) (a:ℤ):L r a≤1:=by
 rw [← bd6 (r:=r) (A69 a (-1))]
 exact bf4 r (A80 _ _)
lemma by5 (r:ℕ) (a:ℤ):L r (a-1)=L r a+2*ai0 r a:=by
 have h:R7 r (a-1)=R7 r a+if 0≤ a then (r.choose a.toNat:ℝ) else 0:=by
  rw [← sub_eq_iff_eq_add',R7,R7,← A81]
  split_ifs with h0
  ·obtain ⟨j,rfl⟩:=Int.eq_ofNat_of_zero_le h0
   rw [A42 rfl (g:=fun k=>if k=j then (r.choose j:ℝ) else 0)]
   ·rw [Finset.sum_ite_eq']
    split_ifs with hj
    ·simp
    ·rw [A36] at hj
     simp [Nat.choose_eq_zero_of_lt (show r < j by omega)]
   ·intro k _
    rcases B11 k j with h | h | h
    ·rw [A08 (by omega),A08 (by omega),A08 (by omega)];simp
    ·subst h;simp
    ·rw [A09 (by omega),A09 (by omega),A08 (by omega)];simp
  ·exact B04 fun k _=>by rw [A09 (by omega),A09 (by omega),sub_self]
 unfold L ai0
 rw [h];split_ifs <;> ring
lemma as1 (r:ℕ) (a:ℤ):L r (r-1-a)=-L r a:=by
 induction r generalizing a with
 | zero =>
   rcases C15 0 a with h | h
   ·rw [bj8 (a:=a) (by simpa using h),bd6 (by push_cast;omega)];norm_num
   ·rw [bd6 (a:=a) (by omega),bj8 (by push_cast;omega)]
 | succ r ih =>
   rw [bq6,bq6]
   have h1:=ih a
   have h2:=ih (a-1)
   rw [show ((r+1:ℕ):ℤ)-1-a-1=r-1-a by push_cast;ring,
    show ((r+1:ℕ):ℤ)-1-a=r-1-(a-1) by push_cast;ring,h1,h2]
   ring
namespace Floor
def leader (s:cs8) (ct8:Bool) (h:A8):Bool :=
 if 0<(run s h).lead then true else if (run s h).lead<0 then false else h.headD ct8
def D9 (s:cs8) (ct8:Bool):A8→ Prop
 | []=>False
 | b :: t=>b=leader s ct8 t
def aq2 (s:cs8) (ct8:Bool) (a:ℕ) (h:A8):Prop :=
 h≠ []∧ ¬ ct7 s a h∧(D9 s ct8 h∨ ct6 s a h=s.cs7.card-h.length)
def M7 (s:cs8) (ct8:Bool) (a:ℕ):A8→ Prop
 | []=>False
 | b :: t=>M7 s ct8 a t∨ aq2 s ct8 a (b :: t)
def D5 (s:cs8) (ct8:Bool) (a:ℕ):A8→ Prop
 | []=>False
 | b :: t=>¬ M7 s ct8 a t∧ aq2 s ct8 a (b :: t)
open Classical in
def K4 (s:cs8) (ct8:Bool) (a:ℕ):A8→ ℤ
 | []=>a
 | b :: t=>if ct7 s a (b :: t)∧ D9 s ct8 (b :: t) then K4 s ct8 a t-1
   else K4 s ct8 a t
open Classical in
def E5 (s:cs8) (ct8:Bool) (a:ℕ) (h:A8):ℝ :=
 L (s.cs7.card-h.length)
  (if D9 s ct8 h then K4 s ct8 a h-1 else K4 s ct8 a h)
open Classical in
def J6 (s:cs8) (ct8:Bool) (a:ℕ) (f:A8→ ℝ):ℝ :=
 ex s.cs7.card (B5 fun h=>if D5 s ct8 a h then f h else 0)
end Floor
def co6:Prop:=∀ (s:cs8) (ct8:Bool) (a:ℕ),a+1≤ s.cs7.card →
 (∀ h,D5 s ct8 a h→ ¬ ct7 s a h) ∧
 (∀ h:A8,h.length=s.cs7.card→ ∃! h',h' <:+ h∧ h'≠ []∧ D5 s ct8 a h') ∧
 J6 s ct8 a (ct1 s)≤ token s a ∧
 L s.cs7.card a-J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
  J6 s ct8 a (ct1 s) ∧
 (∀ h:A8,h.length≤ s.cs7.card→ D5 s ct8 a h→ ¬ D9 s ct8 h →
  E5 s ct8 a h=-1∧ E5 s ct8 a h≤ ct1 s h)
namespace Floor
def rest (f:A8→ ℝ):ℕ→ A8→ ℝ
 | 0,_=>0
 | m+1,t=>avg fun b=>f (b :: t)+rest f m (b :: t)
lemma ab5 (f:A8→ ℝ) (m:ℕ) (t:A8) :
  A9 m t (B5 f)=B5 f t+rest f m t:=by
 induction m generalizing t with
 | zero=>simp [A9,rest]
 | succ m ih=>simp only [A9,rest,ih,B5,avg];ring
lemma ad4 (f:A8→ ℝ) (n:ℕ):ex n (B5 f)=rest f n []:=by
 rw [ex,ab5];simp [B5]
lemma az7 {f g:A8→ ℝ} (h:∀ t,f t≤ g t) (m:ℕ) (t:A8) :
  rest f m t≤ rest g m t:=by
 induction m generalizing t with
 | zero=>exact A12
 | succ m ih =>
   exact OMA.B8.M4 fun b=>A37 (h _) (ih _)
lemma ck1 (f g:A8→ ℝ) (m:ℕ) (t:A8) :
  rest (fun h=>f h-g h) m t=rest f m t-rest g m t:=by
 induction m generalizing t with
 | zero=>simp [rest]
 | succ m ih=>simp only [rest,ih,avg];ring
lemma G7 {s:cs8} (b:Bool) (hs:0 < s.cs7.card):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1:=⟨s.cs7.card-1,by omega⟩
 have h:=K5 k s.cs7 s.x s.y (Finset.card_pos.mp hs)
 unfold ct3
 rw [hk]
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma ac0 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  (run s h).cs7.card=s.cs7.card-h.length
 | [],_=>rfl
 | b :: t,h=>by
   simp only [A02] at h
   have ih:=ac0 s t (by omega)
   rw [run,S5,A24 (G7 b (by omega)),ih,A02]
   omega
lemma top_zero (S:Finset ℕ):top 0 S=∅:=by simp [top]
lemma cj4 {S:Finset ℕ} {a:ℕ} (h:S.card≤ a):top a S=S:=by
 refine Finset.filter_true_of_mem fun i hi=>B18 (B53 ?_) h
 exact (Finset.filter_ssubset).mpr ⟨i,hi,lt_irrefl i⟩
lemma aw6 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:ct7 s a (b :: t)) :
  0 < ct6 s a t:=by
 rcases B01 (ct6 s a t) with h0 | h0
 ·simp [ct7,h0,top_zero] at h
 ·exact h0
lemma ap2 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:ct7 s a (b :: t)) :
  ct6 s a (b :: t)=ct6 s a t-1:=A09 h
lemma av9 {s:cs8} {a:ℕ} {b:Bool} {t:A8} (h:¬ ct7 s a (b :: t)) :
  ct6 s a (b :: t)=ct6 s a t:=A08 h
lemma as5 {s:cs8} {a:ℕ} (ha:a≤ s.cs7.card):∀ h:A8,
  h.length≤ s.cs7.card→ ct6 s a h≤ s.cs7.card-h.length
 | [],_=>ha
 | b :: t,h=>by
   simp only [A02] at h ⊢
   have ih:=as5 ha t (by omega)
   by_cases hacc:ct7 s a (b :: t)
   ·rw [ap2 hacc];omega
   ·rw [av9 hacc]
    by_contra hlt
    apply hacc
    have hc:=ac0 s t (by omega)
    show _∈ top _ _
    rw [cj4 (by omega)]
    exact G7 b (by omega)
lemma cj8 {s:cs8} {ct8:Bool} {a:ℕ} (ha:a+1≤ s.cs7.card):∀ h:A8,
  h.length≤ s.cs7.card→ ¬ M7 s ct8 a h→ ct6 s a h+1≤ s.cs7.card-h.length
 | [],_,_=>ha
 | b :: t,h,hs=>by
   have hq:=as5 (by omega:a≤ s.cs7.card) (b :: t) h
   simp only [M7,not_or] at hs
   have ih:=cj8 ha t (by simp at h;omega) hs.1
   by_cases hacc:ct7 s a (b :: t)
   ·have:=aw6 hacc
    rw [ap2 hacc];simp only [A02] at h ⊢;omega
   ·have:ct6 s a (b :: t)≠ s.cs7.card-(b :: t).length:=fun he =>
     hs.2 ⟨by simp,hacc,Or.inr he⟩
    omega
lemma by2 {s:cs8} {ct8:Bool} {a:ℕ} {h' h:A8} (hs:h' <:+ h)
  (hh:M7 s ct8 a h'):M7 s ct8 a h:=by
 induction h with
 | nil=>rwa [List.suffix_nil.mp hs] at hh
 | cons b t ih =>
   rcases List.suffix_cons_iff.mp hs with rfl | h1
   ·exact hh
   ·exact Or.inl (ih h1)
lemma bb5 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hh:D5 s ct8 a h) :
  M7 s ct8 a h:=by
 cases h with
 | nil=>exact hh
 | cons b t=>exact Or.inr hh.2
lemma ay6 {s:cs8} {ct8:Bool} {a:ℕ}:∀ h:A8,M7 s ct8 a h →
  ∃ h',h' <:+ h∧ D5 s ct8 a h'
 | [],hh=>hh.elim
 | b :: t,hh=>by
   by_cases ht:M7 s ct8 a t
   ·obtain ⟨h',h1,h2⟩:=ay6 t ht
    exact ⟨h',h1.trans (A10 b t),h2⟩
   ·exact ⟨b :: t,List.suffix_refl _,ht,hh.resolve_left ht⟩
lemma an0 {s:cs8} {ct8:Bool} {a:ℕ} {h₁ h₂:A8} (h:h₁ <:+ h₂)
  (h1:D5 s ct8 a h₁) (h2:D5 s ct8 a h₂):h₁=h₂:=by
 cases h₂ with
 | nil=>exact h2.elim
 | cons b t =>
   rcases List.suffix_cons_iff.mp h with h3 | h3
   ·exact h3
   ·exact absurd (by2 h3 (bb5 h1)) h2.1
end Floor
lemma Q6 {s:cs8} {ct8:Bool} {a:ℕ} {h h₁ h₂:A8} (h1:h₁ <:+ h)
  (h2:h₂ <:+ h) (hs1:D5 s ct8 a h₁) (hs2:D5 s ct8 a h₂):h₁=h₂:=by
 rcases A52 h₁.length h₂.length with hl | hl
 ·exact an0 (B06 h1 h2 hl) hs1 hs2
 ·exact (an0 (B06 h2 h1 hl) hs2 hs1).symm
lemma ak2 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8}
  (hs:D5 s ct8 a h):¬ ct7 s a h:=by
 cases h with
 | nil=>exact hs.elim
 | cons b t=>exact hs.2.2.1
lemma ae0 {s:cs8} (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card)
  {h:A8} (hl:h.length=s.cs7.card) :
  ∃! h',h' <:+ h∧ h'≠ []∧ D5 s ct8 a h':=by
 have hsp:M7 s ct8 a h:=by
  by_contra hn
  have:=cj8 ha h hl.le hn
  omega
 obtain ⟨h',h1,h2⟩:=ay6 h hsp
 refine ⟨h',⟨h1,?_,h2⟩,fun h'' hh=>Q6 hh.1 h1 hh.2.2 h2⟩
 rintro rfl;exact h2
lemma ba4 (H:az6) (s:cs8) (ct8:Bool) {a:ℕ}
  (ha:a+1≤ s.cs7.card):J6 s ct8 a (ct1 s)≤ token s a :=
 H s a (D5 s ct8 a) ha (fun _=>ak2)
  (fun _=>ae0 ct8 ha)
namespace Floor
open Classical in
lemma bn6 {s:cs8} {ct8:Bool} {a:ℕ} (f:A8→ ℝ) (m:ℕ) (t:A8)
  (ht:M7 s ct8 a t) :
  rest (fun h=>if D5 s ct8 a h then f h else 0) m t=0:=by
 induction m generalizing t with
 | zero=>rfl
 | succ m ih =>
   have h1:∀ b,¬ D5 s ct8 a (b :: t):=fun b hb=>hb.1 ht
   simp only [rest,A08 (h1 _),ih (_ :: t) (Or.inl ht),avg];norm_num
open Classical in
lemma by6 {s:cs8} {ct8:Bool} {a:ℕ} (ha:a+1≤ s.cs7.card) (m:ℕ) (t:A8)
  (hm:t.length+m=s.cs7.card) (ht:¬ M7 s ct8 a t) :
  rest (fun h=>if D5 s ct8 a h then E5 s ct8 a h else 0) m t =
   L m (K4 s ct8 a t):=by
 induction m generalizing t with
 | zero=>have:=cj8 ha t (by omega) ht;omega
 | succ m ih =>
   have key:∀ b,(if D5 s ct8 a (b :: t) then E5 s ct8 a (b :: t) else 0) +
     rest (fun h=>if D5 s ct8 a h then E5 s ct8 a h else 0) m (b :: t) =
     L m (if b=leader s ct8 t then K4 s ct8 a t-1 else K4 s ct8 a t):=by
    intro b
    have hlen:s.cs7.card-(b :: t).length=m:=by simp only [A02];omega
    by_cases hb:D5 s ct8 a (b :: t)
    ·have hr:¬ ct7 s a (b :: t):=hb.2.2.1
     have hq:K4 s ct8 a (b :: t)=K4 s ct8 a t:=A08 fun h=>hr h.1
     rw [A09 hb,bn6 _ _ _ (bb5 hb),A70,E5,hlen,hq]
     congr 1
     exact if_congr Iff.rfl rfl rfl
    ·have hn:¬ aq2 s ct8 a (b :: t):=fun h=>hb ⟨ht,h⟩
     rw [A08 hb,A84,ih (b :: t) (by simp only [A02];omega)
      (fun h=>h.elim ht hn),K4]
     congr 1
     by_cases hl:b=leader s ct8 t
     ·have hacc:ct7 s a (b :: t):=by
       by_contra hr;exact hn ⟨by simp,hr,Or.inl hl⟩
      rw [A09 hl,A09 ⟨hacc,hl⟩]
     ·rw [A08 hl,A08 (fun h=>hl h.2)]
   simp only [rest,key,avg,bq6]
   cases leader s ct8 t <;> simp [B39]
end Floor
lemma bk2 (s:cs8) (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card) :
  J6 s ct8 a (E5 s ct8 a)=L s.cs7.card a:=by
 rw [J6,ad4,by6 ha _ _ (by simp) (by simp [M7])];rfl
lemma ba5 (s:cs8) (ct8:Bool) {a:ℕ} (ha:a+1≤ s.cs7.card) :
  L s.cs7.card a-J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   J6 s ct8 a (ct1 s):=by
 rw [← bk2 s ct8 ha]
 simp only [J6,ad4]
 rw [← ck1]
 apply az7
 intro t
 split_ifs
 ·linarith [A07 (E5 s ct8 a t-ct1 s t) 0]
 ·simp
lemma aj8 (s:cs8) (ct8:Bool) (a:ℕ):∀ h:A8,
  (ct6 s a h:ℤ)≤ K4 s ct8 a h
 | []=>A12
 | b :: t=>by
   have ih:=aj8 s ct8 a t
   by_cases hacc:ct7 s a (b :: t)
   ·have:=aw6 hacc
    rw [ap2 hacc,K4]
    split_ifs <;> omega
   ·rw [av9 hacc,K4,A08 (fun h=>hacc h.1)];exact ih
lemma ae8 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hs:D5 s ct8 a h)
  (hl:¬ D9 s ct8 h):E5 s ct8 a h=-1:=by
 cases h with
 | nil=>exact hs.elim
 | cons b t =>
   have hq:=hs.2.2.2.resolve_left hl
   rw [E5,A08 hl,bj8]
   rw [← hq];exact aj8 s ct8 a _
namespace Floor
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 have h:(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
   = 2^(s.cs7.card+1):=by exact_mod_cast P_add_Q s.cs7.card s.cs7 s.x s.y
 have hP:(0:ℝ)≤ P s.cs7.card s.cs7 s.x s.y:=A04 _
 have hQ:(0:ℝ)≤ Q s.cs7.card s.cs7 s.x s.y:=A04 _
 rw [q1,abs_div,A75 (by positivity:(0:ℝ)<2^(s.cs7.card+1)),
  B26 (by positivity),A44]
 constructor <;> linarith
lemma X0 (s:cs8) (h:A8) : |ct1 s h| ≤ 1:=by
 cases h with
 | nil=>simp [ct1]
 | cons b t=>cases b <;> simpa [ct1,sg] using O5 _
end Floor
lemma floor (H:az6):co6:=fun s ct8 _ ha =>
 ⟨fun _=>ak2,fun _=>ae0 ct8 ha,
  ba4 H s ct8 ha,ba5 s ct8 ha,fun h _ hs hl =>
   ⟨ae8 hs hl,(ae8 hs hl).le.trans (neg_le_of_abs_le (X0 s h))⟩⟩
namespace Floor
lemma H7 (s:cs8) (t:A8):∀ u:A8,run s (u ++ t)=run (run s t) u
 | []=>rfl
 | b :: u=>by simp only [A28,run,H7 s t u]
lemma av0 (s:cs8) (ct8:Bool) (t u:A8) :
  leader s ct8 (u ++ t)=leader (run s t) (leader s ct8 t) u:=by
 cases u with
 | nil=>simp only [List.nil_append,leader,run,List.headD_nil];split_ifs <;> rfl
 | cons b u=>rw [leader,leader,H7];rfl
open Classical in
def C7 (s:cs8) (ct8:Bool):A8→ ℕ
 | []=>0
 | b :: t=>C7 s ct8 t+if D9 s ct8 (b :: t) then 1 else 0
open Classical in
def M5 (s:cs8) (ct8:Bool):A8→ ℕ
 | []=>0
 | b :: t=>M5 s ct8 t+if D9 s ct8 (b :: t) then 0 else 1
lemma Y8 (s:cs8) (ct8:Bool):∀ h:A8,
  C7 s ct8 h+M5 s ct8 h=h.length
 | []=>rfl
 | b :: t=>by
   have:=Y8 s ct8 t
   simp only [C7,M5,A02]
   split_ifs <;> omega
end Floor
lemma ay3 {s:cs8} {ct8:Bool} {a:ℕ}:∀ h:A8,¬ M7 s ct8 a h →
  K4 s ct8 a h=a-C7 s ct8 h
 | [],_=>by simp [K4,C7]
 | b :: t,hs=>by
   simp only [M7,not_or] at hs
   have ih:=ay3 t hs.1
   rw [K4,C7,ih]
   by_cases hl:D9 s ct8 (b :: t)
   ·have hacc:ct7 s a (b :: t):=by
     by_contra hr;exact hs.2 ⟨by simp,hr,Or.inl hl⟩
    rw [A09 ⟨hacc,hl⟩,A09 hl];push_cast;ring
   ·rw [A08 (fun h=>hl h.2),A08 hl];push_cast;ring
lemma an9 {s:cs8} {ct8:Bool} {a:ℕ} {h:A8} (hs:D5 s ct8 a h) :
  E5 s ct8 a h=L (s.cs7.card-h.length) (a-C7 s ct8 h):=by
 cases h with
 | nil=>exact hs.elim
 | cons b t =>
   have hr:¬ ct7 s a (b :: t):=hs.2.2.1
   have hq:K4 s ct8 a (b :: t)=K4 s ct8 a t:=A08 fun h=>hr h.1
   rw [E5,hq,ay3 t hs.1,C7]
   split_ifs
   ·congr 1;push_cast;ring
   ·simp
lemma am9 (s:cs8) (ct8:Bool) (a:ℤ) {h:A8} (hl:h.length≤ s.cs7.card) :
  ((s.cs7.card-h.length:ℕ):ℝ)/2-((a-C7 s ct8 h:ℤ):ℝ) =
   ((s.cs7.card:ℝ)/2-a) +
    ((C7 s ct8 h:ℝ)-M5 s ct8 h)/2:=by
 have h1:(C7 s ct8 h:ℝ)+M5 s ct8 h=h.length:=by
  exact_mod_cast Y8 s ct8 h
 rw [A43 hl,← h1];push_cast;ring
namespace Floor
def D7 (r:ℕ):ℝ:=√(2/(Real.pi*r))
lemma ao6 (n:ℕ) :
  2/(Real.pi*(2*n+1))≤((n.centralBinom:ℝ)/4^n)^2 ∧
  ((n.centralBinom:ℝ)/4^n)^2*(2*n)≤2/Real.pi:=by
 have hpi:=C26
 have hW:=Real.Wallis.W_eq_factorial_ratio n
 have h1:=Real.Wallis.W_le n
 have h2:=Real.Wallis.le_W n
 have hc:(n.centralBinom:ℝ)*((n.factorial:ℝ)*n.factorial)=(2*n).factorial:=by
  have:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega,← B24,A93] at this
  exact_mod_cast this
 have hcb:(0:ℝ) < n.centralBinom:=by exact_mod_cast Nat.centralBinom_pos n
 have hf:(0:ℝ) < n.factorial:=by positivity
 set p:=(n.centralBinom:ℝ)/4^n with hp
 have hpp:0 < p:=by positivity
 have hWp:Real.Wallis.W n*(p^2*(2*n+1))=1:=by
  rw [hW,← hc,hp,show (2:ℝ)^(4*n)=4^n*4^n by
   rw [← B43,B81];norm_num]
  field_simp
 have hn:(0:ℝ)≤ n:=A04 n
 have hq:0 < p^2*(2*n+1):=by positivity
 constructor
 ·have:=A01 h1 hq.le
  rw [hWp] at this
  rw [A17 (by positivity)]
  nlinarith
 ·have:=A01 h2 hq.le
  rw [hWp] at this
  rw [A18 hpi]
  have h3:((2:ℝ)*n+1)/(2*n+2)*(Real.pi/2)*(p^2*(2*n+1)) =
    (p^2*Real.pi)*((2*n+1)^2/(2*(2*n+2))):=by field_simp
  rw [h3] at this
  have h4:(n:ℝ)≤(2*n+1)^2/(2*(2*n+2)):=by
   rw [A18 (by positivity)];nlinarith
  have:=A00 h4 (by positivity:0≤ p^2*Real.pi)
  nlinarith
lemma bf6 (r:ℕ):((r.choose (r/2):ℕ):ℝ)/2^r =
  (((r+1)/2).centralBinom:ℝ)/4^((r+1)/2):=by
 rcases Nat.even_or_odd' r with ⟨n,rfl | rfl⟩
 ·rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega,
   B24,B81];norm_num
 ·rw [show (2*n+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega,
   B24,show 2*(n+1)=2*n+1+1 by ring,
   Nat.choose_succ_succ,Nat.choose_symm_half,A54,B81,A54]
  push_cast;norm_num;field_simp;ring
lemma U5 (r:ℕ):0≤ D7 r:=A66 _
lemma bg0 {r:ℕ} (hr:0 < r):((r.choose (r/2):ℕ):ℝ)/2^r≤ D7 r:=by
 have hpi:=C26
 have hr':(0:ℝ) < r:=by exact_mod_cast hr
 rw [bf6]
 apply A62
 have h:=(ao6 ((r+1)/2)).2
 have hm:(r:ℝ)≤2*((r+1)/2:ℕ):=by exact_mod_cast (by omega:r≤2*((r+1)/2))
 rw [← div_div,A18 hr']
 exact (A00 hm (by positivity)).trans h
lemma cb3 {r:ℕ} (hr:0 < r) :
    D7 r*(1-2/r)≤((r.choose (r/2):ℕ):ℝ)/2^r:=by
  have hpi:=C26
  have hr':(0:ℝ) < r:=by exact_mod_cast hr
  rcases C15 (1-2/(r:ℝ)) 0 with h0 | h0
  · exact (A57 (U5 r) h0).trans (by positivity)
  rw [bf6]
  apply le_of_sq_le_sq _ (by positivity)
  refine A19 ?_ (ao6 ((r+1)/2)).1
  have hm:(2:ℝ)*((r+1)/2:ℕ)+1≤ r+2:=by
    exact_mod_cast (by omega:2*((r+1)/2)+1≤ r+2)
  have h1:2/(Real.pi*(r+2))≤2/(Real.pi*(2*((r+1)/2:ℕ)+1)):=by gcongr
  refine A19 ?_ h1
  rw [B43,D7,A78 (by positivity)]
  have h2:(1-2/(r:ℝ))^2≤1-2/r:=by
    have:0<2/(r:ℝ):=by positivity
    nlinarith
  have h3:1-2/(r:ℝ)≤ r/(r+2):=by
    rw [A18 (by positivity)]
    have:(1-2/(r:ℝ))*(r+2)=r-4/r:=by field_simp;ring
    rw [this];have:0<4/(r:ℝ):=by positivity
    linarith
  calc 2/(Real.pi*r)*(1-2/(r:ℝ))^2≤2/(Real.pi*r)*(r/(r+2)):=by
        gcongr;exact h2.trans h3
    _=2/(Real.pi*(r+2)):=by field_simp
lemma ax7 {r:ℕ} (hr:0 < r):∀ j k:ℕ,k+j=r/2 →
  (r.choose (r/2):ℝ)*(1-2*((r:ℝ)/2-k)^2/r)≤ r.choose k
 | 0,k,hk=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   obtain rfl:k=r/2:=by omega
   refine A97 (by positivity) ?_
   have:0≤2*((r:ℝ)/2-(r/2:ℕ))^2/r:=by positivity
   linarith
 | j+1,k,hk=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have ih:=ax7 hr j (k+1) (by omega)
   have hkr:(2:ℝ)*k+2≤ r:=by exact_mod_cast (by omega:2*k+2≤ r)
   have hrec:(r.choose (k+1):ℝ)*(k+1)=r.choose k*(r-k):=by
    have:=Nat.choose_succ_right_eq r k
    rw [← A43 (by omega)];exact_mod_cast this
   have hmax:(r.choose (k+1):ℝ)≤ r.choose (r/2):=by
    exact_mod_cast Nat.choose_le_middle (k+1) r
   set c:=(r.choose (r/2):ℝ)
   set d:=(r.choose (k+1):ℝ)
   set e:=(r.choose k:ℝ)
   have hd:0≤ d:=A04 _
   have hk0:(0:ℝ)≤ k:=A04 _
   have h1:d-e≤ c*((2*(r-2*k-1))/r):=by
    have h2:d-e=d*((r-2*k-1)/(r-k)):=by
     have:(r:ℝ)-k≠0:=by linarith
     field_simp;linarith
    have h3:((r:ℝ)-2*k-1)/(r-k)≤(2*(r-2*k-1))/r:=by
     rw [A58 (by linarith) hr']
     nlinarith
    rw [h2]
    exact A76 hmax h3 (B60 (by linarith) (by linarith)) (hd.trans hmax)
   have h4:c*(1-2*((r:ℝ)/2-k)^2/r) =
     c*(1-2*((r:ℝ)/2-(k+1:ℕ))^2/r)-c*((2*(r-2*k-1))/r):=by
    push_cast;field_simp;ring
   rw [h4];linarith
lemma bh6 {r:ℕ} (hr:0 < r) (a:ℤ):ai0 r a≤ D7 r:=by
 unfold ai0
 split_ifs
 ·refine A19 ?_ (bg0 hr)
  gcongr
  exact_mod_cast Nat.choose_le_middle _ _
 ·exact U5 r
lemma bg7 {r:ℕ} (hr:0 < r) {a:ℤ} (ha:2*a≤ r) :
  D7 r*(1-2*(1+((r:ℝ)/2-a)^2)/r)≤ ai0 r a:=by
 have hr':(1:ℝ)≤ r:=by exact_mod_cast hr
 have hr0:(0:ℝ) < r:=by linarith
 unfold ai0
 split_ifs with h0
 ·obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le h0
  have h1:=ax7 hr (r/2-k) k (by omega)
  have h2:=cb3 hr
  have h3:=bg0 hr
  simp only [Int.toNat_natCast,Int.cast_natCast]
  have h4:((r.choose (r/2):ℕ):ℝ)/2^r*(1-2*((r:ℝ)/2-k)^2/r) ≤
    (r.choose k:ℝ)/2^r:=by
   rw [A50];gcongr
  set u:=2*((r:ℝ)/2-k)^2/r with hu
  have hu0:0≤ u:=by positivity
  have h5:1-2*(1+((r:ℝ)/2-k)^2)/r=(1-2/r)-u:=by rw [hu];ring
  rw [h5]
  nlinarith [A01 h3 hu0]
 ·apply A57 (U5 r)
  have ha':(a:ℝ)≤0:=by exact_mod_cast (by omega:a≤0)
  rw [sub_nonpos,A18 hr0]
  nlinarith [A35 ((r:ℝ)-2)]
lemma bt8 {r:ℕ} {a:ℤ} (h:(r:ℤ)-2*a=1):L r a=0:=by
 have:=as1 r a
 rw [show (r:ℤ)-1-a=a by omega] at this
 linarith
lemma bl5 {r:ℕ} {a:ℤ} (h:(r:ℤ)-2*a=2):L r a=ai0 r (a+1):=by
 have h1:=as1 r a
 have h2:=by5 r (a+1)
 rw [show (r:ℤ)-1-a=a+1 by omega] at h1
 rw [B85] at h2
 linarith
lemma upper_aux {r:ℕ} (hr:0 < r):∀ (j:ℕ) (a:ℤ),
  ((r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j) →
  L r a≤2*D7 r*((r:ℝ)/2-a-1/2)
 | 0,a,h=>by
   rcases h with h | h
   ·rw [bt8 (by simpa using h)]
    have:(r:ℝ)-2*a=1:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=1)
    rw [show (r:ℝ)/2-a-1/2=0 by linarith,A85]
   ·rw [bl5 (by simpa using h)]
    have:(r:ℝ)-2*a=2:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=2)
    rw [show (r:ℝ)/2-a-1/2=1/2 by linarith]
    linarith [bh6 hr (a+1)]
 | j+1,a,h=>by
   have ih:=upper_aux hr j (a+1) (by push_cast at h;omega)
   have h1:=by5 r (a+1)
   rw [B85] at h1
   have h2:=bh6 hr (a+1)
   push_cast at ih
   rw [h1];linarith
lemma lower_aux {r:ℕ} (hr:0 < r):∀ (j:ℕ) (a:ℤ),
  ((r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j) →
  2*D7 r*((r:ℝ)/2-a-1/2)
   - D7 r*(4*(((r:ℝ)/2-a)^3+1)/r)≤ L r a
 | 0,a,h=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have hc:=U5 r
   rcases h with h | h
   ·rw [bt8 (by simpa using h)]
    have:(r:ℝ)-2*a=1:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=1)
    rw [show (r:ℝ)/2-a=1/2 by linarith]
    have:0≤ D7 r*(4*((1/2:ℝ)^3+1)/r):=by positivity
    linarith
   ·rw [bl5 (by simpa using h)]
    have h0:(r:ℝ)-2*a=2:=by exact_mod_cast (by simpa using h:(r:ℤ)-2*a=2)
    have h1:=bg7 hr (a:=a+1) (by omega)
    push_cast at h1
    rw [show (r:ℝ)/2-(a+1)=0 by linarith] at h1
    rw [show (r:ℝ)/2-a=1 by linarith]
    have h2:D7 r*(1-2*(1+(0:ℝ)^2)/r) -
      (2*D7 r*(1-1/2)-D7 r*(4*((1:ℝ)^3+1)/r)) =
      D7 r*(6/r):=by ring
    have:0≤ D7 r*(6/r):=by positivity
    linarith
 | j+1,a,h=>by
   have hr':(0:ℝ) < r:=by exact_mod_cast hr
   have hc:=U5 r
   have ih:=lower_aux hr j (a+1) (by push_cast at h;omega)
   have h1:=by5 r (a+1)
   rw [B85] at h1
   have h2:=bg7 hr (a:=a+1) (by push_cast at h;omega)
   have h3:(0:ℝ)≤(r:ℝ)/2-(a+1):=by
    have:(0:ℝ)≤(r:ℝ)-2*(a+1):=by
     exact_mod_cast (by push_cast at h;omega:(0:ℤ)≤(r:ℤ)-2*(a+1))
    linarith
   push_cast at ih h2
   rw [h1]
   obtain ⟨o,ho⟩:∃ o:ℝ,o=(r:ℝ)/2-(a+1):=⟨_,rfl⟩
   rw [← ho] at ih h2 h3
   rw [show (r:ℝ)/2-a=o+1 by linarith]
   have h4:(2*D7 r*(o-1/2)-D7 r*(4*(o^3+1)/r)) +
     2*(D7 r*(1-2*(1+o^2)/r)) -
     (2*D7 r*(o+1-1/2)-D7 r*(4*((o+1)^3+1)/r)) =
     D7 r*((8*o^2+12*o)/r):=by ring
   have:0≤ D7 r*((8*o^2+12*o)/r):=by positivity
   linarith
lemma aj1 {r:ℕ} {a:ℤ} (h:(1:ℝ)/2≤(r:ℝ)/2-a) :
  ∃ j:ℕ,(r:ℤ)-2*a=1+2*j∨(r:ℤ)-2*a=2+2*j:=by
 have:(1:ℤ)≤ r-2*a:=by
  have:(1:ℝ)≤(r:ℝ)-2*a:=by linarith
  exact_mod_cast this
 exact ⟨(((r:ℤ)-2*a-1)/2).toNat,by omega⟩
lemma ad6 (r:ℕ):2*D7 r=2*√(2/Real.pi)/√r:=by
 rw [D7,← div_div,Real.sqrt_div (by positivity)];ring
lemma Y1:√(2/Real.pi)≤1:=by
 rw [Real.sqrt_le_left A71,one_pow,B26 C26];exact Real.two_le_pi
end Floor
lemma at9 {r:ℕ} {a:ℤ} (h:(1:ℝ)/2≤(r:ℝ)/2-a):0≤ L r a:=by
 obtain ⟨j,hj⟩:=aj1 h
 have h1:=as1 r a
 have h2:=bf4 r (show a≤ r-1-a by omega)
 linarith
lemma al0 {r:ℕ} (hr:1≤ r) {a:ℤ} (h:(r:ℝ)/2-a≤1/2) :
  2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2)≤ L r a:=by
 have h1:=as1 r a
 obtain ⟨j,hj⟩:=aj1 (r:=r) (a:=r-1-a) (by push_cast;linarith)
 have h2:=upper_aux hr j _ hj
 rw [h1] at h2
 push_cast at h2
 rw [← ad6]
 linarith
lemma bn4 {r:ℕ} (hr:1≤ r) {a:ℤ} (h:1/2≤(r:ℝ)/2-a) :
  L r a≤2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2):=by
 obtain ⟨j,hj⟩:=aj1 h
 rw [← ad6]
 exact upper_aux hr j _ hj
lemma bt2 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  |L r a| ≤ 2*(|(r:ℝ)/2-a| + 1)/√r:=by
 have hs:0 < √(r:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hr)
 have hc:=Y1
 have hc0:=A66 (2/Real.pi)
 have key : |L r a| ≤ 2*√(2/Real.pi)/√r * |(r:ℝ)/2-a-1/2| := by
  rcases A52 (1/2) ((r:ℝ)/2-a) with h | h
  ·rw [A34 (at9 h),A34 (by linarith)]
   exact bn4 hr h
  ·have h1:=al0 hr h
   have h2:L r a≤0:=by
    have:=as1 r a
    have:=at9 (r:=r) (a:=r-1-a) (by push_cast;linarith)
    linarith
   rw [B12 h2,B12 (by linarith)]
   linarith
 refine key.trans ?_
 have h3 : |(r:ℝ)/2-a-1/2| ≤ |(r:ℝ)/2-a| + 1:=by
  refine (abs_sub _ _).trans ?_
  rw [A75 (by norm_num:(0:ℝ)<1/2)];linarith
 rw [A50]
 gcongr
 linarith
lemma cm1 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  2*√(2/Real.pi)/√r*((r:ℝ)/2-a-1/2)
   - 4*((max ((r:ℝ)/2-a) 0)^3+1)/(r:ℝ)^(3/2:ℝ)≤ L r a:=by
 have hr':(0:ℝ) < r:=by exact_mod_cast hr
 rcases A52 (1/2) ((r:ℝ)/2-a) with h | h
 ·obtain ⟨j,hj⟩:=aj1 h
  have h1:=lower_aux hr j a hj
  rw [ad6] at h1
  refine A19 ?_ h1
  rw [A91 (by linarith)]
  have h0:0≤(r:ℝ)/2-a:=by linarith
  apply sub_le_sub_left
  have h2:(r:ℝ)^(3/2:ℝ)=r*√r:=by
   rw [A63,show (3/2:ℝ)=1+1/2 by norm_num,A21 hr',
    B13]
  have h3:D7 r≤1/√r:=by
   have:=ad6 r
   have h4:√(2/Real.pi)/√r≤1/√r:=by gcongr;exact Y1
   rw [B36] at this
   linarith
  calc D7 r*(4*(((r:ℝ)/2-a)^3+1)/r)
    ≤ 1/√r*(4*(((r:ℝ)/2-a)^3+1)/r):=by gcongr
   _=_:=by rw [h2];field_simp
 ·refine A19 ?_ (al0 hr h)
  have:0≤4*((max ((r:ℝ)/2-a) 0)^3+1)/(r:ℝ)^(3/2:ℝ):=by positivity
  linarith
end TwoBasket
end

/- Part: Core2 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
def ld (ℓ:Bool) (s:cs8):ℝ:=sg ℓ*(s.lead:ℝ)
def ed (ℓ:Bool) (s:cs8):ℝ:=sg ℓ*q1 s
def Early (κ:ℝ) (n:ℕ) (s:cs8):Prop :=
 s.cs7⊆ Finset.Icc 1 n∧ ct4 n s≤ κ*(n:ℝ)^(2/3:ℝ)
def ct2 (s:cs8) (ℓ:Bool) (h:A8):Prop :=
 ∀ t,t <:+ h→ t≠ []→0 < ld ℓ (run s t)
def turn (s:cs8):A8→ Prop
 | []=>False
 | b :: t=>(run s (b :: t)).lead=0∨(run s t).lead*(run s (b :: t)).lead < 0
open Classical in
def B6 (s:cs8) (ℓ:Bool) (M:ℝ):A8→ ℝ
 | []=>0
 | _ :: t=>B6 s ℓ M t+if ct2 s ℓ t∧ ld ℓ (run s t)≤ M then 1 else 0
open Classical in
def D6 (s:cs8) (ℓ:Bool) (M:ℝ):A8→ ℝ
 | []=>0
 | b :: t=>D6 s ℓ M t +
   if b=!ℓ∧ ct2 s ℓ (b :: t)∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M then 1 else 0
def X4:Prop:=∀ κ:ℝ,0 < κ→ ∃ k₁ η C:ℝ,0 < k₁∧0 < η∧ η≤1/2∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s →
  (|(s.lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ) → |q1 s| ≤ 1-η) ∧
  ∀ b:Bool,
   (|q1 (run s [b])| ≤ 1-η → |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ)) ∧
   (ct1 s [b]≤0→ mid n < ct3 s b →
    |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ)) ∧
   (0≤ ct1 s [b]→ ct3 s b < mid n →
    |(ct3 s b:ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ))
def ah9:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s→1≤ M →
  0≤ ld ℓ s→ ld ℓ s≤ M*n →
  (∀ m:ℕ,1≤ m→(m:ℝ)≤(n:ℝ)^(2/3:ℝ) →
   ex m (Set.indicator {h | ct2 s ℓ h ∨
    ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)≤ C*M/√m) ∧
  ed ℓ s≤ C*M*(n:ℝ)^(-(1/3):ℝ)
def bn1:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→0≤ ld ℓ s →
  γ*min 1 (ld ℓ s/(n:ℝ)^(4/3:ℝ))-C*(n:ℝ)^(-(1/3):ℝ)≤ ed ℓ s
def bu3:Prop:=∀ κ:ℝ,0 < κ→ ∃ C γ:ℝ,0 < C∧0 < γ∧ ∃ N:ℕ,
 ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
  (m:ℝ)≤ κ*(n:ℝ)^(2/3:ℝ)→ n≤ M→ M≤ γ*(n:ℝ)^(4/3:ℝ)→0≤ ld ℓ s →
  (ld ℓ s≤2*n→ ex m (B6 s ℓ M)≤ C*(M/n)) ∧
  ex m (B6 s ℓ M)≤ C*(M/n)^2 ∧
  ∀ j:ℕ,ex m (Set.indicator {h | 2*j*C*(M/n)^2 < B6 s ℓ M h} fun _=>1) ≤
   (1/2)^j
def bs9:Prop:=∀ κ:ℝ,1≤ κ→ ∃ C γ A:ℝ,0 < γ∧ ∃ N:ℕ,
 ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
  (n:ℝ)^(2/3:ℝ)≤ m→(m:ℝ)≤ κ*(n:ℝ)^(2/3:ℝ) →
  A*n≤ M→ M≤(n:ℝ)^(6/5:ℝ)→0≤ ld ℓ s→ ld ℓ s≤ n →
  γ*(M/n)≤ ex m (D6 s ℓ M) ∧
  ex m (fun h=>D6 s ℓ M h^2)≤ C*(M/n)^3
def cd9:Prop:=∃ C:ℝ,∀ (n J:ℕ) (s:cs8),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
 ct4 n s≤(n:ℝ)^(5/6:ℝ)→1≤ J →
 ex s.cs7.card (Set.indicator {h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t} fun _=>1) ≤
  C*(n:ℝ)^(4/3:ℝ)/(J:ℝ)^2
open Floor in
def ai8:Prop:=∀ (s:cs8) (ct8:Bool) (a:ℕ) (h:A8),0 ∉ s.cs7→ h≠ [] →
 h.length≤ s.cs7.card→ D9 s ct8 h →
 let late:=A9 (s.cs7.card-h.length) h
  (Set.indicator {h' | ∃ t,t <:+ h'∧ h.length < t.length∧ turn s t} fun _=>1)
 (ct1 s h<1/2 →
  max (E5 s ct8 a h-ct1 s h) 0≤4*max (E5 s ct8 a h) 0*late) ∧
 (1/2≤ ct1 s h→ max (E5 s ct8 a h-ct1 s h) 0 ≤
  Set.indicator {x:ℝ | 1/2 < x} (fun _=>1) (E5 s ct8 a h)*(2*late))
def cb6:Prop:=∃ C:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (a:ℕ),N≤ n →
 s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ)→ a+1≤ s.cs7.card →
 -(C*(1+max (a-(s.cs7.card:ℝ)/2) 0*(n:ℝ)^(-(1/3):ℝ)) *
  (n:ℝ)^(-(1/6):ℝ))≤ token s a
end TwoBasket
end

/- Part: cs9 -/
noncomputable section
namespace TwoBasket.cs9
open OMA.B8 (A8 avg A9 C8 M4 O6)
open scoped BigOperators
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by
 unfold avg;ring
lemma cn4 (f g:Bool→ ℝ):avg (fun b=>f b-g b)=avg f-avg g:=by
 unfold avg;ring
lemma ak5 (c:ℝ) (f:Bool→ ℝ):avg (fun b=>c*f b)=c*avg f:=by
 unfold avg;ring
lemma O7 (c:ℝ):avg (fun _=>c)=c:=by unfold avg;ring
@[simp] lemma bp8 (h:A8) (g:A8→ ℝ):A9 0 h g=g h:=rfl
lemma P8 (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (n+1) h g=avg fun b=>A9 n (b :: h) g:=rfl
lemma O2 (m n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (m+n) h g=A9 m h (fun k=>A9 n k g):=by
 induction m generalizing h with
 | zero=>simp
 | succ m ih=>rw [Nat.succ_add,P8,P8];simp only [ih]
lemma ae4 (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 (n+1) h g=A9 n h (fun k=>avg fun b=>g (b :: k)):=by
 rw [O2];rfl
lemma C5 {n:ℕ} {h:A8} {f g:A8→ ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)≤ g (l ++ h)):A9 n h f≤ A9 n h g:=by
 induction n generalizing h with
 | zero=>simpa using H [] rfl
 | succ n ih =>
  refine M4 fun b=>ih fun l hl=>?_
  simpa using H (l ++ [b]) (by simp [hl])
lemma D4 {n:ℕ} {h:A8} {f g:A8→ ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)=g (l ++ h)):A9 n h f=A9 n h g :=
 B20 (C5 fun l hl=>(H l hl).le) (C5 fun l hl=>(H l hl).ge)
lemma C9 (n:ℕ) (h:A8) (f g:A8→ ℝ) :
  A9 n h (fun k=>f k+g k)=A9 n h f+A9 n h g:=by
 induction n generalizing h with
 | zero=>rfl
 | succ n ih=>simp only [P8,ih,af9]
lemma B7 (n:ℕ) (h:A8) (c:ℝ) (f:A8→ ℝ) :
  A9 n h (fun k=>c*f k)=c*A9 n h f:=by
 induction n generalizing h with
 | zero=>rfl
 | succ n ih=>simp only [P8,ih,ak5]
lemma al4 (n:ℕ) (h:A8) (c:ℝ) (f:A8→ ℝ) :
  A9 n h (fun k=>f k*c)=A9 n h f*c:=by
 simp only [B29 _ c,B7]
lemma bu7 (n:ℕ) (h:A8) (f:A8→ ℝ) :
  A9 n h (fun k=>-f k)=-A9 n h f:=by
 simpa using B7 n h (-1) f
lemma V8 (n:ℕ) (h:A8) (f g:A8→ ℝ) :
  A9 n h (fun k=>f k-g k)=A9 n h f-A9 n h g:=by
 simp only [B61,C9,bu7]
lemma Q8 {ι:Type*} (s:Finset ι) (n:ℕ) (h:A8) (f:ι→ A8→ ℝ) :
  A9 n h (fun k=>∑ i∈ s,f i k)=∑ i∈ s,A9 n h (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [C8]
 | insert a s ha ih=>simp only [B69 ha,C9,ih]
lemma D8 {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)):0≤ A9 n h f:=by
 simpa [C8] using C5 (f:=fun _=>0) H
lemma W7 {n:ℕ} {h:A8} {f:A8→ ℝ} {c:ℝ}
  (H:∀ l:A8,l.length=n→ f (l ++ h)≤ c):A9 n h f≤ c:=by
 simpa [C8] using C5 (g:=fun _=>c) H
lemma af2 {n:ℕ} {h:A8} {f:A8→ ℝ} {c:ℝ}
  (H:∀ l:A8,l.length=n→ c≤ f (l ++ h)):c≤ A9 n h f:=by
 simpa [C8] using C5 (f:=fun _=>c) H
lemma aw5 (m n:ℕ) (h:A8) (F g:A8→ ℝ) :
  A9 (m+n) h (fun k=>F (k.drop n)*g k) =
   A9 m h (fun k=>F k*A9 n k g):=by
 rw [O2]
 congr 1;funext k
 rw [← B7]
 refine D4 fun l hl=>?_
 rw [← hl,List.drop_left]
lemma O1 (m n:ℕ) (h:A8) (F:A8→ ℝ) :
  A9 (m+n) h (fun k=>F (k.drop n))=A9 m h F:=by
 simpa [C8] using aw5 m n h F (fun _=>1)
def pr (n:ℕ) (h:A8) (A:Set A8):ℝ :=
 A9 n h (A.indicator fun _=>1)
lemma F3 (A:Set A8) (k:A8):0≤ A.indicator (fun _=>(1:ℝ)) k :=
 B86 (fun _ _=>A71) k
lemma at1 (A:Set A8) (k:A8):A.indicator (fun _=>(1:ℝ)) k≤1:=by
 classical
 rw [B16];split_ifs <;> norm_num
lemma ak4 (n:ℕ) (h:A8) (A:Set A8):0≤ pr n h A :=
 D8 fun _ _=>F3 _ _
lemma aj9 (n:ℕ) (h:A8) (A:Set A8):pr n h A≤1 :=
 W7 fun _ _=>at1 _ _
lemma ad3 {n:ℕ} {h:A8} {A B:Set A8}
  (H:∀ l:A8,l.length=n→ l ++ h∈ A→ l ++ h∈ B):pr n h A≤ pr n h B:=by
 classical
 refine C5 fun l hl=>?_
 by_cases ha:l ++ h∈ A
 ·simp [ha,H l hl ha]
 ·rw [A23 ha];exact F3 B _
lemma bb3 (n:ℕ) (h:A8) (A B:Set A8) :
  pr n h (A ∪ B)≤ pr n h A+pr n h B:=by
 classical
 rw [pr,pr,pr,← C9]
 refine C5 fun l _=>?_
 by_cases ha:l ++ h∈ A <;> by_cases hb:l ++ h∈ B <;> simp [ha,hb]
lemma cg7 {n:ℕ} {h:A8} {f:A8→ ℝ} (a:ℝ)
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)) :
  a*pr n h {k | a≤ f k}≤ A9 n h f:=by
 classical
 rw [pr,← B7]
 refine C5 fun l hl=>?_
 by_cases ha:a≤ f (l ++ h)
 ·simp [B16,ha]
 ·simpa [B16,ha] using H l hl
lemma ca9 {n:ℕ} {h:A8} {f:A8→ ℝ} {a:ℝ} (ha:0 < a)
  (H:∀ l:A8,l.length=n→0≤ f (l ++ h)) :
  pr n h {k | a≤ f k}≤ A9 n h f/a:=by
 rw [A18 ha,B29];exact cg7 a H
lemma bd3 {n:ℕ} {h:A8} {Z:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ avg (fun b=>Z (b :: (l ++ h)))≤ Z (l ++ h)) :
  A9 n h Z≤ Z h:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [ae4]
  exact (C5 fun l hl=>H l (by omega)).trans (ih fun l hl=>H l (by omega))
lemma cq1 {n:ℕ} {h:A8} {Z:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ Z (l ++ h)≤ avg (fun b=>Z (b :: (l ++ h)))) :
  Z h≤ A9 n h Z:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [ae4]
  exact (ih fun l hl=>H l (by omega)).trans (C5 fun l hl=>H l (by omega))
def live (T:A8→ Prop) (m:ℕ) (k:A8):Prop:=∀ t,t <:+ k→ m≤ t.length→ ¬ T t
open Classical in
def stp (T:A8→ Prop) (m:ℕ):A8→ A8
 | []=>[]
 | b :: k=>if live T m k then b :: k else stp T m k
def tau (T:A8→ Prop) (m:ℕ) (k:A8):ℕ:=(stp T m k).length-m
def X6 (m:ℕ) (c:A8→ ℝ):A8→ ℝ
 | []=>0
 | _ :: k=>if k.length < m then 0 else c k+X6 m c k
def U4 (m:ℕ) (f:A8→ ℝ):A8→ ℝ
 | []=>0
 | b :: k=>if k.length < m then 0 else f (b :: k)+U4 m f k
section Stop
variable {T:A8→ Prop} {m:ℕ}
lemma live.tail {b:Bool} {k:A8} (H:live T m (b :: k)):live T m k :=
 fun t ht=>H t (ht.trans (A10 _ _))
lemma live.mono {t k:A8} (H:live T m k) (ht:t <:+ k):live T m t :=
 fun s hs=>H s (hs.trans ht)
lemma cc9 {b:Bool} {k:A8} :
  live T m (b :: k)↔ live T m k∧(m≤ k.length+1→ ¬ T (b :: k)):=by
 constructor
 ·exact fun H=>⟨H.tail,fun hm=>H _ A06 (by simpa using hm)⟩
 ·rintro ⟨H,H'⟩ t ht hm
  rcases A48.1 ht with rfl | ht
  ·exact H' (by simpa using hm)
  ·exact H t ht hm
lemma bo4 {k:A8} (hk:k.length < m):live T m k :=
 fun _ ht hm=>absurd ht.length_le (by omega)
@[simp] lemma cs5:stp T m []=[]:=rfl
lemma G8 {b:Bool} {k:A8} (H:live T m k):stp T m (b :: k)=b :: k:=by
 simp [stp,H]
lemma K8 {b:Bool} {k:A8} (H:¬ live T m k) :
  stp T m (b :: k)=stp T m k:=by simp [stp,H]
lemma U3 {k:A8} (H:live T m k):stp T m k=k:=by
 cases k with
 | nil=>rfl
 | cons b k=>exact G8 H.tail
lemma af8 {k:A8} (hk:k.length≤ m):stp T m k=k:=by
 cases k with
 | nil=>rfl
 | cons b k=>exact G8 (bo4 (by simpa using hk))
lemma al3 {k:A8} (H:¬ live T m k) (l:A8) :
  stp T m (l ++ k)=stp T m k:=by
 induction l with
 | nil=>rfl
 | cons b l ih =>
  rw [A28,K8 (fun H'=>H (H'.mono (A65 _ _))),ih]
lemma I7 (T:A8→ Prop) (m:ℕ) (k:A8):stp T m k <:+ k:=by
 induction k with
 | nil=>exact A06
 | cons b k ih =>
  by_cases H:live T m k
  ·rw [G8 H]
  ·rw [K8 H];exact ih.trans (A10 _ _)
lemma as3 {k:A8} (H:¬ live T m k):T (stp T m k)∧ m≤(stp T m k).length:=by
 induction k with
 | nil =>
  simp only [live,not_forall,not_not] at H
  obtain ⟨t,ht,hm,hT⟩:=H
  obtain rfl:=A72.1 ht
  exact ⟨hT,hm⟩
 | cons b k ih =>
  by_cases H':live T m k
  ·rw [G8 H']
   rw [cc9] at H;push Not at H
   obtain ⟨h1,h2⟩:=H H'
   exact ⟨h2,by simpa using h1⟩
  ·rw [K8 H'];exact ih H'
lemma S7 {k t:A8} (ht:t <:+ stp T m k) (hne:t≠ stp T m k):live T m t:=by
 induction k with
 | nil=>exact absurd (A72.1 ht) (by simpa using hne)
 | cons b k ih =>
  by_cases H:live T m k
  ·rw [G8 H] at ht hne
   exact H.mono ((A48.1 ht).resolve_left hne)
  ·rw [K8 H] at ht hne;exact ih ht hne
lemma aa1 (T:A8→ Prop) (m:ℕ) (k:A8) :
  (live T m k∧ stp T m k=k)∨(¬ live T m k∧ T (stp T m k)∧ m≤(stp T m k).length):=by
 by_cases H:live T m k
 ·exact Or.inl ⟨H,U3 H⟩
 ·exact Or.inr ⟨H,as3 H⟩
lemma ch3 (m:ℕ) (k:A8):stp (fun _=>False) m k=k :=
 U3 fun _ _ _=>id
lemma ac2 {c:A8→ ℝ} {b:Bool} {k:A8} (hk:m≤ k.length) :
  X6 m c (b :: k)=c k+X6 m c k:=by simp [X6,A67.2 hk]
lemma ag2 {c:A8→ ℝ} {k:A8} (hk:k.length≤ m):X6 m c k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [X6];rw [A09];simpa using hk
lemma ao7 {c:A8→ ℝ} {b:Bool} {k:A8} (hk:m≤ k.length) :
  U4 m c (b :: k)=c (b :: k)+U4 m c k:=by simp [U4,A67.2 hk]
lemma al9 {c:A8→ ℝ} {k:A8} (hk:k.length≤ m):U4 m c k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [U4];rw [A09];simpa using hk
lemma cf8 {c d:A8→ ℝ} (H:∀ k,c k≤ d k) (k:A8):X6 m c k≤ X6 m d k:=by
 induction k with
 | nil=>exact A12
 | cons b k ih=>simp only [X6];split_ifs;exacts [A12,A37 (H k) ih]
lemma bv8 {c:A8→ ℝ} (H:∀ k,0≤ c k) (k:A8):0≤ U4 m c k:=by
 induction k with
 | nil=>exact A12
 | cons b k ih=>simp only [U4];split_ifs;exacts [A12,B87 (H _) ih]
open Classical in
lemma bl4 (c:A8→ ℝ) (k:A8) :
  X6 m (fun t=>if live T m t then c t else 0) k=X6 m c (stp T m k):=by
 induction k with
 | nil=>rfl
 | cons b k ih =>
  by_cases hm:k.length < m
  ·rw [ag2 (by simpa using hm),af8 (by simpa using hm),
    ag2 (by simpa using hm)]
  ·rw [ac2 (A67.1 hm),ih]
   by_cases H:live T m k
   ·rw [G8 H,U3 H,ac2 (A67.1 hm),A09 H]
   ·rw [K8 H,A08 H,A84]
lemma at5 (δ:ℝ) (k:A8):X6 m (fun _=>δ) k=δ*((k.length-m:ℕ):ℝ):=by
 induction k with
 | nil=>simp [X6]
 | cons b k ih =>
  by_cases hm:k.length < m
  ·rw [ag2 (by simpa using hm),Nat.sub_eq_zero_of_le (by simpa using hm)];simp
  ·rw [ac2 (A67.1 hm),ih,A02,Nat.succ_sub (A67.1 hm)]
   push_cast;ring
end Stop
lemma ax8 (T:A8→ Prop) {n:ℕ} {h:A8} {f c:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))+c (l ++ h)≤ f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k)) +
   A9 n h (fun k=>X6 h.length c (stp T h.length k))≤ f h:=by
 rw [← C9]
 have:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>f (stp T h.length k)+X6 h.length c (stp T h.length k)) ?_
 ·simpa [af8,ag2] using this
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,ac2 hm,af9,O7]
   linarith [H l hl hL]
  ·simp only [K8 hL,O7,le_refl]
lemma bq4 (T:A8→ Prop) {n:ℕ} {h:A8} {f c:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)≤ avg (fun b=>f (b :: (l ++ h)))+c (l ++ h)) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)) +
   A9 n h (fun k=>X6 h.length c (stp T h.length k)):=by
 rw [← C9]
 have:=cq1 (n:=n) (h:=h)
  (Z:=fun k=>f (stp T h.length k)+X6 h.length c (stp T h.length k)) ?_
 ·simpa [af8,ag2] using this
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,ac2 hm,af9,O7]
   linarith [H l hl hL]
  ·simp only [K8 hL,O7,le_refl]
lemma br1 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ} (δ:ℝ)
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))≤ f (l ++ h)-δ) :
  A9 n h (fun k=>f (stp T h.length k)) +
   δ*A9 n h (fun k=>(tau T h.length k:ℝ))≤ f h:=by
 have:=ax8 T (c:=fun _=>δ) (f:=f) (n:=n) (h:=h)
  (fun l hl hL=>by linarith [H l hl hL])
 simpa only [at5,B7,tau] using this
lemma ci5 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ} (δ:ℝ)
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)-δ≤ avg (fun b=>f (b :: (l ++ h)))) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)) +
   δ*A9 n h (fun k=>(tau T h.length k:ℝ)):=by
 have:=bq4 T (c:=fun _=>δ) (f:=f) (n:=n) (h:=h)
  (fun l hl hL=>by linarith [H l hl hL])
 simpa only [at5,B7,tau] using this
lemma ak7 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))≤ f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k))≤ f h:=by
 simpa using br1 T (f:=f) (n:=n) (h:=h) 0 (by simpa using H)
lemma bc0 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   f (l ++ h)≤ avg (fun b=>f (b :: (l ++ h)))) :
  f h≤ A9 n h (fun k=>f (stp T h.length k)):=by
 simpa using ci5 T (f:=f) (n:=n) (h:=h) 0 (by simpa using H)
lemma ag8 (T:A8→ Prop) {n:ℕ} {h:A8} {f:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>f (b :: (l ++ h)))=f (l ++ h)) :
  A9 n h (fun k=>f (stp T h.length k))=f h :=
 B20 (ak7 T fun l hl hL=>(H l hl hL).le)
  (bc0 T fun l hl hL=>(H l hl hL).ge)
def cont (N:ℕ) (g:A8→ ℝ) (s:A8):ℝ:=A9 (N-s.length) s g
lemma cf1 {N:ℕ} {g:A8→ ℝ} {k:A8} (hk:k.length < N) :
  avg (fun b=>cont N g (b :: k))=cont N g k:=by
 unfold cont
 obtain ⟨r,hr⟩:∃ r,N-k.length=r+1:=⟨N-k.length-1,by omega⟩
 have:N-(k.length+1)=r:=by omega
 simp only [A02,this,hr,P8]
lemma bo7 (T:A8→ Prop) (n:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 n h g=A9 n h (fun k=>cont (h.length+n) g (stp T h.length k)):=by
 rw [ag8 T (f:=cont (h.length+n) g) fun l hl _ =>
  cf1 (by simp only [A56];omega)]
 simp [cont]
def J4 (m:ℕ) (f:A8→ ℝ):A8→ ℝ
 | []=>f []
 | b :: k=>if k.length < m then f (b :: k) else max (f (b :: k)) (J4 m f k)
section RunMax
variable {m:ℕ} {f:A8→ ℝ}
lemma ao1 {k:A8} (hk:k.length≤ m):J4 m f k=f k:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [J4];rw [A09];simpa using hk
lemma ai6 {b:Bool} {k:A8} (hk:m≤ k.length) :
  J4 m f (b :: k)=max (f (b :: k)) (J4 m f k):=by simp [J4,A67.2 hk]
lemma av8 {k t:A8} (ht:t <:+ k) (hm:m≤ t.length):f t≤ J4 m f k:=by
 induction k with
 | nil=>rw [A72.1 ht];exact A12
 | cons b k ih =>
  rcases A48.1 ht with rfl | ht
  ·simp only [J4];split_ifs;exacts [A12,A07 _ _]
  ·rw [ai6 (hm.trans ht.length_le)];exact (ih ht).trans (A03 _ _)
lemma bb2 (k:A8):f k≤ J4 m f k:=by
 cases k with
 | nil=>exact A12
 | cons b k=>simp only [J4];split_ifs;exacts [A12,A07 _ _]
lemma ae5 (H:∀ k,0≤ f k) (k:A8):0≤ J4 m f k :=
 (H k).trans (bb2 k)
lemma ca0 {T:A8→ Prop} {k:A8} (hk:m≤ k.length) :
  J4 m (fun t=>f (stp T m t)) k=J4 m f (stp T m k):=by
 induction k with
 | nil=>rfl
 | cons b k ih =>
  by_cases hm:m≤ k.length
  ·rw [ai6 hm,ih hm]
   by_cases H:live T m k
   ·rw [G8 H,U3 H,ai6 hm]
   ·rw [K8 H];exact B07 (bb2 _)
  ·rw [ao1 (by simp;omega),af8 (by simp;omega),ao1 (by simp;omega)]
end RunMax
lemma av1 {n:ℕ} {h:A8} {Z:A8→ ℝ} (a:ℝ) (h0:∀ k,0≤ Z k)
  (H:∀ l:A8,l.length < n→ avg (fun b=>Z (b :: (l ++ h)))≤ Z (l ++ h)) :
  a*pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ a≤ Z t}≤ Z h:=by
 classical
 refine A19 ?_ (ak7 (fun t=>a≤ Z t) (f:=Z) fun l hl _=>H l hl)
 rw [pr,← B7]
 refine C5 fun l hl=>?_
 by_cases hk:∃ t,t <:+ l ++ h∧ h.length≤ t.length∧ a≤ Z t
 ·have:¬ live (fun t=>a≤ Z t) h.length (l ++ h):=by
   obtain ⟨t,h1,h2,h3⟩:=hk
   exact fun H=>H t h1 h2 h3
  simpa [B16,hk] using (as3 this).1
 ·simpa [B16,hk] using h0 _
lemma bm7 (q:ℕ) {a b:ℝ} (ha:0≤ a) (hb:0≤ b) :
  (q+1)*a^q*b≤ q*a^(q+1)+b^(q+1):=by
 induction q with
 | zero=>simp
 | succ q ih =>
  have h1:=A00 ih ha
  have h2:0≤(a^(q+1)-b^(q+1))*(a-b):=by
   rcases A52 a b with h | h
   ·exact B88 (sub_nonpos.2 (A73 ha h _))
     (sub_nonpos.2 h)
   ·exact A13 (C09.2 (A73 hb h _)) (C09.2 h)
  push_cast
  ring_nf at h1 h2 ⊢
  linarith
lemma cj2 {q:ℕ} (hq:1≤ q) {n:ℕ} {h:A8} {X:A8→ ℝ} (h0:∀ k,0≤ X k)
  (H:∀ l:A8,l.length < n→ X (l ++ h)≤ avg (fun b=>X (b :: (l ++ h)))) :
  A9 n h (fun k=>J4 h.length X k^(q+1)) ≤
   (((q:ℝ)+1)/q)^(q+1)*A9 n h (fun k=>X k^(q+1)):=by
 have hq0:(0:ℝ) < q:=by exact_mod_cast hq
 set s:=J4 h.length X with hs
 have s0:∀ k,0≤ s k:=ae5 h0
 have hsup:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>q*s k^(q+1)-(q+1)*s k^q*X k) ?_
 ·have hh:s h=X h:=ao1 A12
  rw [hh] at hsup
  have hx:(q:ℝ)*X h^(q+1)-(q+1)*X h^q*X h≤0:=by
   have:=B89 (h0 h) (q+1)
   have e:(q:ℝ)*X h^(q+1)-(q+1)*X h^q*X h=-X h^(q+1):=by ring
   rw [e];linarith
  replace hsup:=hsup.trans hx
  set c:ℝ:=((q:ℝ)+1)/q with hc
  have hc0:0 < c:=by positivity
  have hpt:∀ k,s k^(q+1)-c^(q+1)*X k^(q+1) ≤
    c*(q*s k^(q+1)-(q+1)*s k^q*X k):=by
   intro k
   have hy:=bm7 q (s0 k) (A13 hc0.le (h0 k))
   rw [B43] at hy
   have e:c*(q*s k^(q+1))=(q+1)*s k^(q+1):=by
    rw [hc];field_simp
   rw [mul_sub,e]
   nlinarith
  have h2:=C5 (n:=n) (h:=h)
   (f:=fun k=>s k^(q+1)-c^(q+1)*X k^(q+1))
   (g:=fun k=>c*(q*s k^(q+1)-(q+1)*s k^q*X k)) fun l _=>hpt (l ++ h)
  rw [V8,B7,B7] at h2
  nlinarith
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  set k:=l ++ h
  have hb:∀ b,(q:ℝ)*s (b :: k)^(q+1)-(q+1)*s (b :: k)^q*X (b :: k) ≤
    q*s k^(q+1)-(q+1)*s k^q*X (b :: k):=by
   intro b
   have e:s (b :: k)=max (X (b :: k)) (s k):=ai6 hm
   rw [e]
   rcases A52 (X (b :: k)) (s k) with h1 | h1
   ·rw [B07 h1]
   ·rw [A91 h1]
    have:=bm7 q (s0 k) (h0 (b :: k))
    have e:X (b :: k)^q*X (b :: k)=X (b :: k)^(q+1):=by ring
    nlinarith
  refine (M4 hb).trans ?_
  rw [cn4,O7,ak5]
  have:(0:ℝ)≤(q+1)*s k^q:=A13 (by positivity) (B89 (s0 k) _)
  have:=A00 (H l hl) this
  linarith
lemma al6 (f:Bool→ ℝ) : |avg f| ≤ avg (fun b => |f b|):=by
 unfold avg
 rw [abs_div,abs_two]
 have:=B62 (f true) (f false)
 linarith
lemma bl8 {q:ℕ} (hq:1≤ q) (T:A8→ Prop) {n:ℕ} {h:A8} {M:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>M (b :: (l ++ h)))=M (l ++ h)) :
  A9 n h (fun k=>J4 h.length (fun t => |M t|) (stp T h.length k)^(q+1)) ≤
   (((q:ℝ)+1)/q)^(q+1) *
    A9 n h (fun k => |M (stp T h.length k)| ^ (q+1)):=by
 refine A19 (A61 ?_) (cj2 hq (X:=fun k => |M (stp T h.length k)|)
  (fun _=>A29 _) ?_)
 ·refine D4 fun l _=>?_
  rw [← ca0 (f:=fun t => |M t|) (by simp)]
 ·intro l hl
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL]
   rw [← H l hl hL];exact al6 _
  ·simp only [K8 hL,O7,le_refl]
lemma cn6 (T:A8→ Prop) {n:ℕ} {h:A8} {M:A8→ ℝ}
  (H:∀ l:A8,l.length < n→ live T h.length (l ++ h) →
   avg (fun b=>M (b :: (l ++ h)))=M (l ++ h)) :
  A9 n h (fun k=>J4 h.length (fun t => |M t|) (stp T h.length k)^4) ≤
   256/81*A9 n h (fun k=>M (stp T h.length k)^4):=by
 have:=bl8 (q:=3) (by norm_num) T H
 have e:∀ x:ℝ,|x| ^ 4=x^4:=fun x=>(by decide:Even 4).pow_abs x
 norm_num [e] at this ⊢;exact this
def stw (ε:A8→ Bool) (k:A8) (b:Bool):ℝ:=if b=ε k then 1 else -1
def wlk (ε:A8→ Bool) (m:ℕ):A8→ ℝ
 | []=>0
 | b :: k=>if k.length < m then 0 else wlk ε m k+stw ε k b
def el (m:ℕ) (k:A8):ℝ:=((k.length-m:ℕ):ℝ)
lemma ar5 {m:ℕ} {b:Bool} {k:A8} (hk:m≤ k.length):el m (b :: k)=el m k+1:=by
 unfold el;rw [A02,Nat.succ_sub hk];push_cast;rfl
lemma ce9 (m:ℕ) (k:A8):0≤ el m k:=A04 _
lemma au5 {m:ℕ} {k:A8} (hk:k.length≤ m):el m k=0:=by
 unfold el;rw [Nat.sub_eq_zero_of_le hk];simp
lemma ce7 {h l:A8}:el h.length (l ++ h)=l.length:=by simp [el]
lemma cd5 {T:A8→ Prop} {m:ℕ} {k:A8}:el m (stp T m k)=tau T m k:=rfl
section Walk
variable {ε:A8→ Bool} {m:ℕ}
lemma O4 {b:Bool} {k:A8} (hk:m≤ k.length) :
  wlk ε m (b :: k)=wlk ε m k+stw ε k b:=by simp [wlk,A67.2 hk]
lemma Y3 {k:A8} (hk:k.length≤ m):wlk ε m k=0:=by
 cases k with
 | nil=>rfl
 | cons b k=>simp only [wlk];rw [A09];simpa using hk
lemma am0 (ε:A8→ Bool) (k:A8) (F:ℝ→ ℝ) :
  avg (fun b=>F (stw ε k b))=(F 1+F (-1))/2:=by
 unfold avg stw;cases ε k <;> simp [B39]
lemma bz8 {s:A8} (hs:m≤ s.length) (l:A8) :
  wlk ε m (l ++ s)=wlk ε m s+wlk ε s.length (l ++ s):=by
 induction l with
 | nil=>simp [Y3]
 | cons b l ih =>
  rw [A28,O4 (by simp;omega),O4 (by simp),ih];ring
lemma co5 (k:A8) (b:Bool):stw (fun t=>!ε t) k b=-stw ε k b:=by
 unfold stw;cases b <;> cases hh:ε k <;> simp [hh]
lemma cl8 (k:A8):wlk (fun t=>!ε t) m k=-wlk ε m k:=by
 induction k with
 | nil=>simp [wlk]
 | cons b k ih=>simp only [wlk];split_ifs <;> simp [ih,co5];ring
lemma bz7 (k:A8) : |wlk ε m k| ≤ el m k:=by
 induction k with
 | nil=>simp [wlk,el]
 | cons b k ih =>
  by_cases hm:m≤ k.length
  ·rw [O4 hm,ar5 hm]
   refine (B62 _ _).trans (A37 ih ?_)
   unfold stw;split_ifs <;> simp
  ·rw [Y3 (by simp;omega)];simpa using ce9 _ _
lemma bd5 (ε:A8→ Bool) (h l:A8) :
  avg (fun b=>wlk ε h.length (b :: (l ++ h)))=wlk ε h.length (l ++ h):=by
 simp only [O4 (show h.length≤(l ++ h).length by simp)]
 rw [am0 ε _ (fun x=>wlk ε h.length (l ++ h)+x)];ring
end Walk
variable (ε:A8→ Bool) (T:A8→ Prop) (n:ℕ) (h:A8)
lemma ch4:A9 n h (fun k=>wlk ε h.length (stp T h.length k))=0:=by
 rw [ag8 T (f:=wlk ε h.length) fun l _ _=>bd5 ε h l,Y3 A12]
lemma cn3:A9 n h (fun k=>wlk ε h.length (stp T h.length k)^2) =
  A9 n h (fun k=>(tau T h.length k:ℝ)):=by
 have:=ag8 T (n:=n) (h:=h)
  (f:=fun k=>wlk ε h.length k^2-el h.length k) fun l _ _=>by
   have hm:h.length≤(l ++ h).length:=by simp
   simp only [O4 hm,ar5 hm]
   rw [am0 ε _ (fun x=>(wlk ε h.length (l ++ h)+x)^2-(el h.length (l ++ h)+1))]
   ring
 rw [V8,Y3 A12,au5 A12] at this
 simp only [cd5] at this
 linarith
lemma bk9:A9 n h (fun k=>wlk ε h.length (stp T h.length k)^4) ≤
  30*A9 n h (fun k=>(tau T h.length k:ℝ)^2):=by
 have:=ag8 T (n:=n) (h:=h)
  (f:=fun k=>wlk ε h.length k^4-6*el h.length k*wlk ε h.length k^2 +
   3*el h.length k^2+2*el h.length k) fun l _ _=>by
   have hm:h.length≤(l ++ h).length:=by simp
   simp only [O4 hm,ar5 hm]
   rw [am0 ε _ (fun x=>(wlk ε h.length (l ++ h)+x)^4 -
    6*(el h.length (l ++ h)+1)*(wlk ε h.length (l ++ h)+x)^2 +
    3*(el h.length (l ++ h)+1)^2+2*(el h.length (l ++ h)+1))]
   ring
 rw [Y3 A12,au5 A12] at this
 have h2:=C5 (n:=n) (h:=h)
  (f:=fun k=>1/2*wlk ε h.length (stp T h.length k)^4 -
   15*(tau T h.length k:ℝ)^2)
  (g:=fun k=>wlk ε h.length (stp T h.length k)^4 -
   6*el h.length (stp T h.length k)*wlk ε h.length (stp T h.length k)^2 +
   3*el h.length (stp T h.length k)^2+2*el h.length (stp T h.length k)) fun l _=>by
   simp only [cd5]
   have:(0:ℝ)≤(tau T h.length (l ++ h):ℝ):=A04 _
   nlinarith [A35 (wlk ε h.length (stp T h.length (l ++ h))^2 -
    6*(tau T h.length (l ++ h):ℝ))]
 rw [this,V8,B7,B7] at h2
 norm_num at h2;linarith
lemma bo3 :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^4) ≤
   95*A9 n h (fun k=>(tau T h.length k:ℝ)^2):=by
 have h1:=cn6 T (n:=n) (h:=h) (M:=wlk ε h.length) fun l _ _=>bd5 ε h l
 have h2:=bk9 ε T n h
 have h3:0≤ A9 n h (fun k=>(tau T h.length k:ℝ)^2) :=
  D8 fun _ _=>by positivity
 linarith
lemma bo9 (lam:ℝ):A9 n h (fun k=>Real.exp (lam*wlk ε h.length (stp T h.length k)))
  ≤ Real.exp (lam^2*n/2):=by
 have key:=bd3 (n:=n) (h:=h)
  (Z:=fun k=>Real.exp (lam*wlk ε h.length (stp T h.length k)) *
   Real.exp (lam^2/2*(n-el h.length k))) ?_
 ·rw [af8 A12,Y3 A12,au5 A12] at key
  refine (A61 (D4 fun l hl=>?_)).trans (key.trans (A61 ?_))
  ·rw [ce7,hl];simp
  ·rw [A85,Real.exp_zero,A82];congr 1;ring
 ·intro l hl
  have hm:h.length≤(l ++ h).length:=by simp
  simp only [ar5 hm]
  have e:Real.exp (lam^2/2*(n-el h.length (l ++ h))) =
    Real.exp (lam^2/2)*Real.exp (lam^2/2*(n-(el h.length (l ++ h)+1))):=by
   rw [← A41];congr 1;ring
  set r:=Real.exp (lam^2/2*(n-(el h.length (l ++ h)+1)))
  have hr:0 < r:=A26 _
  rw [e]
  by_cases hL:live T h.length (l ++ h)
  ·simp only [G8 hL,U3 hL,O4 hm]
   rw [am0 ε _ (fun x=>Real.exp (lam*(wlk ε h.length (l ++ h)+x))*r)]
   have hc:=B58 lam
   rw [Real.cosh_eq] at hc
   simp only [mul_add,A41,A74,mul_neg]
   set a:=Real.exp (lam*wlk ε h.length (l ++ h))
   have ha:0 < a:=A26 _
   have:=A00 hc (B80 ha hr).le
   calc _=a*r*((Real.exp lam+Real.exp (-lam))/2):=by ring
    _≤ _:=this
    _=_:=by ring
  ·simp only [K8 hL,O7]
   have:1≤ Real.exp (lam^2/2):=B55 (by positivity)
   gcongr
   nlinarith
lemma bu9 (p:ℕ) (hp:1≤ p) :
  A9 n h (fun k => |wlk ε h.length (stp T h.length k)| ^ p) ≤
   4*p.factorial*√n^p:=by
 rcases B01 n with rfl | hn
 ·simp [af8,Y3,zero_pow (by omega:p≠0)]
 have hs:0 < √(n:ℝ):=B14.2 (by exact_mod_cast hn)
 have hs2:√(n:ℝ)^2=n:=A78 (by positivity)
 set s:=√(n:ℝ)
 have hpt:∀ x:ℝ,|x| ^ p≤(p.factorial*s^p) *
   (Real.exp (1/s*x)+Real.exp (-(1/s)*x)):=by
  intro x
  have h1:=B96 (|x| / s) (by positivity) p
  have h2:Real.exp (|x| / s)≤ Real.exp (1/s*x)+Real.exp (-(1/s)*x):=by
   rcases abs_cases x with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
   ·rw [show x/s=1/s*x by ring];linarith [A26 (-(1/s)*x)]
   ·rw [show -x/s=-(1/s)*x by ring];linarith [A26 (1/s*x)]
  have h3:=h1.trans h2
  rw [A17 (by positivity),B99,A17 (by positivity)] at h3
  linarith
 refine (C5 (g:=fun k=>(p.factorial*s^p) *
  (Real.exp (1/s*wlk ε h.length (stp T h.length k)) +
   Real.exp (-(1/s)*wlk ε h.length (stp T h.length k)))) fun l _=>hpt _).trans ?_
 rw [B7,C9]
 have e1:=bo9 ε T n h (1/s)
 have e2:=bo9 ε T n h (-(1/s))
 have e3:Real.exp ((1/s)^2*n/2)≤2:=by
  rw [← hs2,show (1/s)^2*s^2/2=1/2 by field_simp]
  have h1:=Real.exp_one_lt_d9
  have h2:Real.exp (1/2)^2=Real.exp 1:=by rw [← B30];norm_num
  nlinarith [A26 (1/2)]
 rw [neg_sq] at e2
 have:(0:ℝ)≤ p.factorial*s^p:=by positivity
 nlinarith
lemma bi8 (p:ℕ) (hp:2≤ p) :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^p) ≤
   2^p*(4*p.factorial)*√n^p:=by
 obtain ⟨q,rfl⟩:∃ q,p=q+1:=⟨p-1,by omega⟩
 have h1:=bl8 (q:=q) (by omega) T (n:=n) (h:=h) (M:=wlk ε h.length)
  fun l _ _=>bd5 ε h l
 have h2:=bu9 ε T n h (q+1) (by omega)
 have hq:(1:ℝ)≤ q:=by exact_mod_cast (by omega:1≤ q)
 have h3:(((q:ℝ)+1)/q)^(q+1)≤2^(q+1):=by
  gcongr;rw [A17 (by linarith)];linarith
 have h4:0≤ A9 n h (fun k => |wlk ε h.length (stp T h.length k)| ^ (q+1)) :=
  D8 fun _ _=>by positivity
 calc _≤ _:=h1
  _≤2^(q+1)*(4*(q+1).factorial*√n^(q+1)):=by gcongr
  _=_:=by ring
lemma bo5 (j:ℕ) (hj:1≤ j) :
  A9 n h (fun k =>
    J4 h.length (fun t => |wlk ε h.length t|) (stp T h.length k)^(2*j)) ≤
   4^(j+1)*(2*j).factorial*(n:ℝ)^j:=by
 refine (bi8 ε T n h (2*j) (by omega)).trans (A61 ?_)
 rw [B81 √(n:ℝ),A78 (by positivity),B81 2];ring
lemma ai4 (j:ℕ) (hj:1≤ j) :
  A9 n h (fun k=>J4 h.length (fun t => |wlk ε h.length t|) k^(2*j)) ≤
   4^(j+1)*(2*j).factorial*(n:ℝ)^j:=by
 simpa only [ch3] using bo5 ε (fun _=>False) n h j hj
lemma au8 {x:ℝ} (hx:0≤ x) :
  pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x≤ wlk ε h.length t} ≤
   Real.exp (-x^2/(2*n)):=by
 rcases B01 n with rfl | hn
 ·simpa using aj9 0 h _
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 set lam:=x/n with hlam
 have hl0:0≤ lam:=by positivity
 set Z:A8→ ℝ:=fun k =>
  Real.exp (lam*wlk ε h.length k-lam^2/2*el h.length k) with hZ
 have h1:=av1 (n:=n) (h:=h) (Z:=Z) (Real.exp (x^2/(2*n)))
  (fun _=>(A26 _).le) ?_
 ·have h2:pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x≤ wlk ε h.length t} ≤
    pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ Real.exp (x^2/(2*n))≤ Z t}:=by
   refine ad3 ?_
   rintro l hl ⟨t,ht,hm,hw⟩
   refine ⟨t,ht,hm,A60.2 ?_⟩
   have he:el h.length t≤ n:=by
    have:=ht.length_le
    simp only [A56] at this
    unfold el;exact_mod_cast (by omega:t.length-h.length≤ n)
   have e:x^2/(2*n)=lam*x-lam^2/2*n:=by rw [hlam];field_simp;ring
   rw [e]
   have:=A00 hw hl0
   have:=A00 he (by positivity:0≤ lam^2/2)
   linarith
  have h3:Z h=1:=by simp [hZ,Y3,au5]
  rw [h3] at h1
  rw [show -x^2/(2*n)=-(x^2/(2*n)) by ring,B90]
  refine h2.trans ?_
  rwa [← B48,A18 (A26 _),B29]
 ·intro l _
  have hm:h.length≤(l ++ h).length:=by simp
  simp only [hZ,O4 hm,ar5 hm]
  rw [am0 ε _ (fun y=>Real.exp (lam*(wlk ε h.length (l ++ h)+y) -
   lam^2/2*(el h.length (l ++ h)+1)))]
  have hc:=B58 lam
  rw [Real.cosh_eq] at hc
  set a:=lam*wlk ε h.length (l ++ h)-lam^2/2*el h.length (l ++ h)
  have e1:lam*(wlk ε h.length (l ++ h)+1)-lam^2/2*(el h.length (l ++ h)+1) =
   a+-(lam^2/2)+lam:=by ring
  have e2:lam*(wlk ε h.length (l ++ h)+-1)-lam^2/2*(el h.length (l ++ h)+1) =
   a+-(lam^2/2)+-lam:=by ring
  rw [e1,e2]
  simp only [A41]
  have h5:Real.exp (-(lam^2/2))*Real.exp (lam^2/2)=1:=by
   rw [← A41];simp
  have:=A00 hc
   (B80 (A26 a) (A26 (-(lam^2/2)))).le
  nlinarith [A26 a]
lemma ba3 {x:ℝ} (hx:0≤ x) :
  pr n h {k | ∃ t,t <:+ k∧ h.length≤ t.length∧ x ≤ |wlk ε h.length t|} ≤
   2*Real.exp (-x^2/(2*n)):=by
 have h1:=au8 ε n h hx
 have h2:=au8 (fun t=>!ε t) n h hx
 refine A19 (ad3 ?_) ((bb3 n h _ _).trans
  ((A37 h1 h2).trans (two_mul _).ge))
 rintro l _ ⟨t,ht,hm,hw⟩
 rcases le_abs.1 hw with hw | hw
 ·exact Or.inl ⟨t,ht,hm,hw⟩
 ·exact Or.inr ⟨t,ht,hm,by rwa [cl8]⟩
end TwoBasket.cs9
end

/- Part: Core3 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
def hh (n:ℕ):ℝ:=(n:ℝ)^(-(1/4):ℝ)
def c₂:ℝ:=2*√(2/Real.pi)
def qn (n:ℕ) (s:cs8):ℕ:=(s.cs7.filter (mid n < ·)).card
def tk (n:ℕ) (s:cs8):ℝ:=token s (qn n s)
def bl (n:ℕ) (s:cs8):ℝ:=(s.cs7.card:ℝ)/2-qn n s
def um (n:ℕ) (s:cs8):ℝ:=max (-bl n s) 0
def Std (n:ℕ) (s:cs8):Prop:=s.cs7⊆ Finset.Icc 1 n∧ mid n ∉ s.cs7
def Start (D:ℝ) (n:ℕ) (s:cs8) (ℓ:Bool):Prop :=
 Std n s∧0≤ ld ℓ s∧ ld ℓ s≤ n∧ ld ℓ s≤ mid n+D*(n:ℝ)^(2/3:ℝ)
def hz (K n:ℕ):ℕ:=⌈(K:ℝ)*(n:ℝ)^(2/3:ℝ)⌉₊
def hit (n:ℕ) (s:cs8) (θ:ℝ) (h:A8):Prop :=
 h≠ []∧ used s h < mid n∧ θ≤ ct1 s h
def E3 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8):Prop :=
 hit n s θ h∨ ¬ ct2 s ℓ h
def vE (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (f:A8→ ℝ):ℝ :=
 ex (hz K n) fun h=>f (cs9.stp (E3 n s ℓ θ) 0 h)
def spent (n:ℕ) (s:cs8) (θ:ℝ) (z:A8):Prop:=hit n s θ z
def F9 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ¬ hit n s θ z∧ ct2 s ℓ z
def returns (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ¬ hit n s θ z∧ ¬ ct2 s ℓ z
def wv (ℓ:Bool) (z:A8):ℝ:=(z.map fun b=>if b=ℓ then (1:ℝ) else -1).sum
def I8 (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>I8 n s ℓ t+if b=ℓ∧ used s (b :: t) < mid n then 1 else 0
def ab7 (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>ab7 n s ℓ t+if b=!ℓ∧ mid n < used s (b :: t) then 1 else 0
def net (K n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ):ℝ :=
 vE K n s ℓ θ fun z=>if spent n s θ z then ct1 s z+β
  else if ct2 s ℓ z then tk n (run s z) else 0
def bo8:Prop:=∀ (n:ℕ) (s:cs8),Std n s→ ∀ h:A8,h.length≤ s.cs7.card →
 Std n (run s h)∧ ct6 s (qn n s) h=qn n (run s h) ∧
 (h≠ []→(ct7 s (qn n s) h↔ mid n < used s h)) ∧
 ∀ ℓ:Bool,bl n (run s h)=bl n s+wv ℓ h/2-I8 n s ℓ h+ab7 n s ℓ h
def cn5:Prop:=∀ κ:ℝ,0 < κ→ ∃ D:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ b:Bool),
 N≤ n→ Early κ n s→ Std n s→0≤ ld ℓ s→ ld ℓ (run s [b])≤0 →
  b=!ℓ∧ Start D n (run s [b]) (!ℓ)
def cl6:Prop:=∀ K:ℕ,1≤ K→ ∀ κ:ℝ,0 < κ→ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Std n s →
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s
def bf9:Prop:=∀ (K:ℕ) (κ:ℝ),1≤ K→0 < κ→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Std n s →
  0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(n:ℝ)^(-(1/3):ℝ) ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0)≤ C ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*n
def bu4:Prop:=∀ (K:ℕ) (κ:ℝ),1≤ K→0 < κ→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (μ:ℝ),N≤ n→ Early κ n s→ Std n s →
  0≤ ld ℓ s→ ld ℓ s≤ n→0≤ μ→ μ*C*(n:ℝ)^(1/6:ℝ)≤1 →
  vE K n s ℓ (hh n) (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
   1+C*μ*(n:ℝ)^(1/12:ℝ)
def bu2:Prop:=∀ (K:ℕ) (κ lam:ℝ),1≤ K→0 < κ→0 < lam→ lam≤1 →
 ∃ γ:ℝ,0 < γ∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (μ:ℝ),N≤ n →
  Early κ n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  (∀ h:A8,h.length≤ hz K n→ ¬ spent n s (-lam*hh n) (cs9.stp
   (E3 n s ℓ (-lam*hh n)) 0 h) →
    I8 n s ℓ (cs9.stp (E3 n s ℓ (-lam*hh n)) 0 h)=0) ∧
  (0≤ μ→ μ*(n:ℝ)^(1/6:ℝ)≤ γ →
   vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0)≤1-γ*μ*(n:ℝ)^(1/12:ℝ))
def bj5:Prop:=∃ K₀:ℕ,1≤ K₀∧ ∀ K:ℕ,K₀≤ K→ ∀ κ D:ℝ,2≤ κ→0 < D →
 ∃ κ':ℝ,0 < κ' ∧
 (∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s →
  Start D n s ℓ →
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)≤ net K n s ℓ (hh n) 0) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ net K n s ℓ (hh n) 0) ∧
 ∀ lam:ℝ,0 < lam→ lam≤1→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→ Start D n s ℓ →
  let p:=vE K n s ℓ (-lam*hh n) fun z=>if spent n s (-lam*hh n) z then 1 else 0
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
    net K n s ℓ (-lam*hh n) (lam*hh n)) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
   net K n s ℓ (-lam*hh n) (lam*hh n)
def cc5:Prop:=∀ κ lam:ℝ,0 < κ→0 < lam→ lam≤1→ ∃ C:ℝ,∃ N:ℕ,
 ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s→ Std n s →
  (n:ℝ)^(0.37:ℝ)≤ bl n s→ -lam*hh n-C*(n:ℝ)^(-0.253:ℝ)≤ tk n s
end TwoBasket
end

/- Part: ct0 -/
noncomputable section
namespace TwoBasket.ct0
open OMA.B8 (A8 avg A9 V O6 M4)
open OMA.S_oeis_a391791
lemma O7 (r:ℝ):avg (fun _=>r)=r:=by unfold avg;ring
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by
 unfold avg;ring
lemma D4 {g g':A8→ ℝ}:∀ (m:ℕ) (h:A8),
  (∀ h',h <:+ h'→ h'.length=m+h.length→ g h'=g' h') →
   A9 m h g=A9 m h g'
 | 0,h,H=>H h A06 (by simp)
 | m+1,h,H=>O6 fun b=>D4 m (b :: h) fun h' h1 h2 =>
   H h' ((A10 b h).trans h1) (by rw [h2,A02];omega)
lemma ah5 (g:A8→ ℝ) (h₀:A8):∀ (m:ℕ) (h:A8),
  A9 m (h ++ h₀) g=A9 m h fun h'=>g (h' ++ h₀)
 | 0,_=>rfl
 | m+1,h=>by
   simp only [A9]
   exact O6 fun b=>ah5 g h₀ m (b :: h)
lemma X7 (m:ℕ) (h:A8) (g:A8→ ℝ) :
  A9 m h g=ex m fun h'=>g (h' ++ h):=ah5 g h m []
lemma bk8 (m:ℕ) (g:A8→ ℝ) :
  ex (m+1) g=avg fun b=>ex m fun h=>g (h ++ [b]):=by
 simp only [ex,A9]
 exact O6 fun b=>X7 m [b] g
lemma ak3 {G:A8→ ℝ} {N:ℕ}
  (H:∀ h:A8,h.length < N→ G h=avg fun b=>G (b :: h)):∀ (m:ℕ) (h:A8),
  m+h.length≤ N→ A9 m h G=G h
 | 0,_,_=>rfl
 | m+1,h,hm=>by
   rw [H h (by omega)]
   exact O6 fun b=>ak3 H m (b :: h)
    (by rw [A02];omega)
lemma aq8 (f:A8→ ℝ) (h:A8):∀ h':A8,
  B5 f (h' ++ h)=B5 (fun t=>f (t ++ h)) h'+B5 f h
 | []=>by simp [B5]
 | b :: h'=>by
   simp only [A28,B5,aq8 f h h'];ring
@[simp] lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma U8 (s:cs8) (b:Bool) (c:ℕ) :
  ((s.put b c).lead:ℝ)=s.lead+sg b*c:=by
 cases b <;> simp [cs8.put,cs8.lead,sg] <;> ring
lemma az5 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) (b:Bool) :
  ct3 s b=best k s.cs7 s.x s.y b:=by subst hk;rfl
lemma G7 {s:cs8} (hs:s.cs7.Nonempty) (b:Bool):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 rw [az5 hk]
 have h:=K5 k s.cs7 s.x s.y hs
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma ah6 {s:cs8} {b:Bool} {c:ℕ} (hc:c∈ s.cs7) :
  (s.put b c).cs7.card=s.cs7.card-1:=by
 rw [S5,A24 hc]
def ba8 (s:cs8):Plan:=fun h b=>ct3 (run s h) b
lemma am6 (s:cs8):∀ h:A8,S9 (ba8 s) s h=run s h
 | []=>rfl
 | b :: h=>by simp only [S9,run,ba8,am6 s h]
lemma ao2 (τ:Plan) (s:cs8):∀ h:A8,(S9 τ s h).cs7⊆ s.cs7
 | []=>Finset.Subset.refl _
 | b :: h=>by
   simp only [S9,S5]
   exact (B54 _ _).trans (ao2 τ s h)
lemma E9 (s:cs8) (h:A8):(run s h).cs7⊆ s.cs7:=by
 rw [← am6];exact ao2 _ s h
lemma E4 (s:cs8):∀ h:A8,(run s h).cs7.card=s.cs7.card-h.length
 | []=>rfl
 | b :: h=>by
   have ih:=E4 s h
   simp only [run,A02]
   rcases Finset.eq_empty_or_nonempty (run s h).cs7 with h0 | h0
   ·rw [h0,C07] at ih
    rw [S5,h0,Finset.erase_empty,C07];omega
   ·rw [ah6 (G7 h0 b),ih];omega
lemma ag9 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) :
  (run s h).cs7.Nonempty:=by
 rw [← B08,E4];omega
lemma aa0 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) (b:Bool) :
  ct3 (run s h) b∈(run s h).cs7:=G7 (ag9 hl) b
lemma H7 (s:cs8) (h:A8):∀ h':A8,run s (h' ++ h)=run (run s h) h'
 | []=>rfl
 | b :: h'=>by simp only [A28,run,H7 s h h']
lemma bq9 (s:cs8) (h:A8) {h':A8} (hne:h'≠ []) :
  ct1 s (h' ++ h)=ct1 (run s h) h':=by
 cases h' with
 | nil=>exact absurd rfl hne
 | cons b t=>simp only [A28,ct1,run,H7]
def total (s:cs8):ℝ:=s.x+s.y+∑ i∈ s.cs7,(i:ℝ)
lemma ao5 {s:cs8} {c:ℕ} (hc:c∈ s.cs7) (b:Bool) :
  total (s.put b c)=total s:=by
 have:=B27 s.cs7 (fun i:ℕ=>(i:ℝ)) hc
 cases b <;> simp only [total,cs8.put] <;> push_cast <;> linarith
lemma V5 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  value s=2*(U k s.cs7 s.x s.y:ℝ)/2^k-total s:=by subst hk;rfl
lemma at6 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  q1 s=(P k s.cs7 s.x s.y:ℝ)/2^k-1:=by
 subst hk
 have h:(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
   = 2^(s.cs7.card+1):=by exact_mod_cast P_add_Q s.cs7.card s.cs7 s.x s.y
 rw [q1,eq_sub_of_add_eq' h,A54]
 field_simp
 ring
lemma br0 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) :
  q1 s=1-(Q k s.cs7 s.x s.y:ℝ)/2^k:=by
 have h:(P k s.cs7 s.x s.y:ℝ)+Q k s.cs7 s.x s.y
   = 2^(k+1):=by exact_mod_cast P_add_Q k s.cs7 s.x s.y
 rw [at6 hk,eq_sub_of_add_eq h,A54]
 field_simp
 ring
lemma bt4 {s:cs8} {k:ℕ} (hk:s.cs7.card=k) (i:ℕ) :
  rho i s=(R i k s.cs7 s.x s.y:ℝ)/2^k-1:=by subst hk;rfl
lemma cb1 {s:cs8} (hs:s.cs7.Nonempty) :
  value s=avg fun b=>value (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have h:=K5 k s.cs7 s.x s.y hs
 have h1:=fun b=>V5 (s:=s.put b (ct3 s b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,ao5 (hc true),ao5 (hc false),V5 hk]
 simp only [az5 hk,cs8.put]
 simp only [B35,U]
 rw [h.1.2,h.2.2]
 push_cast
 simp only [A54]
 field_simp
 ring
lemma bq1 {s:cs8} (c:Bool→ ℕ) (hc:∀ b,c b∈ s.cs7) :
  (avg fun b=>value (s.put b (c b)))≤ value s:=by
 have hs:s.cs7.Nonempty:=⟨_,hc true⟩
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have h1:=fun b=>V5 (s:=s.put b (c b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,ao5 (hc true),ao5 (hc false),V5 hk]
 simp only [cs8.put]
 simp only [B35,U]
 have g1:=A90 (f:=fun c=>U k (s.cs7.erase c) (s.x+c) s.y) (hc true)
 have g2:=A90 (f:=fun c=>U k (s.cs7.erase c) s.x (s.y+c)) (hc false)
 have g:=A37 g1 g2
 have g':((U k (s.cs7.erase (c true)) (s.x+c true) s.y
   + U k (s.cs7.erase (c false)) s.x (s.y+c false):ℕ):ℝ)≤ _:=Nat.cast_le.mpr g
 have hp:(0:ℝ)<2^k:=by positivity
 have:=A79 g' hp.le
 push_cast at this ⊢
 simp only [A54]
 rw [C13] at this
 have e:∀ a:ℝ,2*a/(2^k*2)=a/2^k:=fun a=>by field_simp
 have e':∀ a:ℝ,2*a/2^k=2*(a/2^k):=fun a=>by ring
 rw [e,e',e']
 linarith
lemma bk7 {s:cs8} (hs:s.cs7.Nonempty) :
  q1 s=avg fun b=>q1 (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have h1:=fun b=>at6 (s:=s.put b (ct3 s b)) (k:=k) (by rw [ah6 (hc b),hk];rfl)
 simp only [avg]
 rw [h1 true,h1 false,at6 hk]
 simp only [az5 hk,cs8.put]
 simp only [B35,P,S8]
 push_cast
 simp only [A54]
 field_simp
 ring
lemma an5 {s:cs8} (hs:s.cs7.Nonempty) (i:ℕ) :
  rho i s=avg fun b=>if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
   else rho i (s.put b (ct3 s b)):=by
 obtain ⟨k,hk⟩:=A59 (Finset.card_pos.mpr hs).ne'
 have hc:=fun b=>G7 hs b
 have hk':=fun b=>show (s.put b (ct3 s b)).cs7.card=k by rw [ah6 (hc b),hk];rfl
 simp only [avg,bt4 hk,bt4 (hk' _),at6 (hk' true),br0 (hk' false)]
 simp only [az5 hk,cs8.put,sg]
 simp only [B35,R,P,Q,ad9]
 push_cast
 simp only [A54]
 split_ifs with h1 h2 h2 <;> (try simp only [h1,h2]) <;> field_simp <;> ring
lemma bt5 {s:cs8} (hs:s.cs7.card=0):q1 s=win s:=by
 rw [at6 hs]
 simp only [P,S8,win]
 split_ifs <;> norm_num
lemma bl9 {s:cs8} (hs:s.cs7.card=0):value s = |(s.lead:ℝ)| := by
 rw [V5 hs,total,Finset.card_eq_zero.mp hs]
 simp only [U,cs8.lead,Finset.sum_empty]
 push_cast
 rcases A52 (s.x:ℝ) s.y with h | h
 ·rw [B07 h,B12 (by linarith)];ring
 ·rw [A91 h,A34 (by linarith)];ring
lemma ah1 {p:cs8→ Prop} (h0:∀ s:cs8,s.cs7.card=0→ p s)
  (h1:∀ s:cs8,s.cs7.Nonempty→(∀ b,p (s.put b (ct3 s b)))→ p s) (s:cs8) :
  p s:=by
 induction hk:s.cs7.card generalizing s with
 | zero=>exact h0 s hk
 | succ k ih =>
   have hs:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
   exact h1 s hs fun b=>ih _ (by rw [ah6 (G7 hs b),hk];rfl)
lemma al6 {f:Bool→ ℝ} {r:ℝ} (h:∀ b,|f b| ≤ r) : |avg f| ≤ r:=by
 have h1:=abs_le.mp (h true)
 have h2:=abs_le.mp (h false)
 unfold avg
 exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
lemma P9 (b:Bool) (r:ℝ) : |sg b*r| = |r| := by cases b <;> simp [sg]
lemma bh0 (s:cs8) : |win s| ≤ 1:=by
 unfold win;split_ifs <;> norm_num
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 induction s using ah1 with
 | h0 s hs=>rw [bt5 hs];exact bh0 s
 | h1 s hs ih=>rw [bk7 hs];exact al6 ih
lemma at0 (i:ℕ) (s:cs8) : |rho i s| ≤ 1:=by
 induction s using ah1 with
 | h0 s hs=>rw [bt4 hs];simp [R,ad9]
 | h1 s hs ih =>
   rw [an5 hs]
   refine al6 fun b=>?_
   split_ifs
   ·rw [P9];exact O5 _
   ·exact ih b
def cu0 (s:cs8):cs8:=⟨s.cs7,s.y,s.x⟩
@[simp] lemma cr2 (s:cs8):(cu0 s).cs7=s.cs7:=rfl
@[simp] lemma mirror_mirror (s:cs8):cu0 (cu0 s)=s:=rfl
lemma bb4 (s:cs8):(cu0 s).lead=-s.lead:=by
 simp only [cu0,cs8.lead];ring
lemma V6 (b:Bool):sg (!b)=-sg b:=by cases b <;> simp [sg]
lemma bp6 (s:cs8):value (cu0 s)=value s:=by
 rw [V5 (s:=cu0 s) rfl,V5 (s:=s) rfl]
 simp only [cu0,total,Z1 _ _ s.y s.x]
 ring
lemma bl6 (s:cs8):q1 (cu0 s)=-q1 s:=by
 rw [at6 (s:=cu0 s) rfl,br0 (s:=s) rfl]
 simp only [cu0,P,Q,au1 _ _ s.y s.x]
 ring
lemma al8 {s:cs8} (hs:s.lead=0):q1 s=0:=by
 have h:cu0 s=s:=by
  have:s.x=s.y:=by unfold cs8.lead at hs;omega
  refine cs8.ext3 ?_ ?_ ?_ <;> simp [cu0,this]
 have:=bl6 s
 rw [h] at this
 linarith
lemma bu8 (s:cs8) (x' y':ℕ) :
  value s+(((x':ℝ)-y')-s.lead)*q1 s≤ value ⟨s.cs7,x',y'⟩:=by
 have h:=S6 K5 s.cs7.card s.cs7 s.x s.y x' y' rfl
 have h':2*(U s.cs7.card s.cs7 s.x s.y:ℝ)+((x':ℝ)-s.x)*P s.cs7.card s.cs7 s.x s.y
   + ((y':ℝ)-s.y)*Q s.cs7.card s.cs7 s.x s.y≤2*U s.cs7.card s.cs7 x' y':=by
  exact_mod_cast h
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 have h2:=A79 h' hp.le
 have e1:=at6 (s:=s) rfl
 have e2:=br0 (s:=s) rfl
 rw [C13,C13,B36 ((x':ℝ)-s.x),B36 ((y':ℝ)-s.y),
  show (P s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card=q1 s+1 by linarith,
  show (Q s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card=1-q1 s by linarith] at h2
 rw [V5 (s:=s) rfl,V5 (s:=⟨s.cs7,x',y'⟩) rfl]
 simp only [total,cs8.lead]
 push_cast
 linarith
lemma aj2 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) :
  q1 (run s h)=avg fun b=>q1 (run s (b :: h)):=bk7 (ag9 hl)
lemma bu1 {s:cs8} {h:A8} (hl:h.length < s.cs7.card) (i:ℕ) :
  rho i (run s h)=avg fun b =>
   if used s (b :: h)=i then ct1 s (b :: h) else rho i (run s (b :: h)) :=
 an5 (ag9 hl) i
lemma edge:bt9:=fun s h hl=>by
 rw [← ak3 (G:=fun h=>q1 (run s h)) (N:=s.cs7.card)
  (fun _=>aj2) (s.cs7.card-h.length) h (by omega)]
 exact D4 _ _ fun h' _ h2=>bt5 (by rw [E4];omega)
lemma payoff:at4:=by
 intro s
 induction s using ah1 with
 | h0 s hs =>
   rw [bl9 hs,bt5 hs,Finset.card_eq_zero.mp hs,Finset.sum_empty,A70]
   unfold win cs8.lead
   push_cast
   split_ifs with h1 h2
   ·rw [A74,A75];rw [sub_pos];exact_mod_cast h1
   ·simp [h2]
   ·have:(s.x:ℝ)≤ s.y:=by exact_mod_cast not_lt.mp h1
    rw [B12 (by linarith)];ring
 | h1 s hs ih =>
   have key:∀ b,∑ i∈ s.cs7,(i:ℝ)*(if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
     else rho i (s.put b (ct3 s b)))=ct3 s b*(sg b*q1 (s.put b (ct3 s b)))
     + ∑ i∈ s.cs7.erase (ct3 s b),(i:ℝ)*rho i (s.put b (ct3 s b)):=fun b=>by
    rw [← B27 _ _ (G7 hs b),A09 rfl]
    congr 1
    exact A42 rfl fun i hi=>by rw [A08 (B41 hi).symm]
   have e:∑ i∈ s.cs7,(i:ℝ)*rho i s=avg fun b=>∑ i∈ s.cs7,(i:ℝ) *
     (if ct3 s b=i then sg b*q1 (s.put b (ct3 s b))
      else rho i (s.put b (ct3 s b))):=by
    simp only [avg]
    rw [← A96,Finset.sum_div]
    refine A42 rfl fun i _=>?_
    rw [an5 hs i];simp only [avg];ring
   rw [e,cb1 hs,bk7 hs]
   simp only [key,ih,S5,U8,avg]
   ring
lemma bx8 (s:cs8) (i:ℕ):∀ (m:ℕ) (h:A8),m+h.length=s.cs7.card →
  A9 m h (B5 fun h=>if used s h=i then ct1 s h else 0)
   = B5 (fun h=>if used s h=i then ct1 s h else 0) h
    + if i∈(run s h).cs7 then rho i (run s h) else 0
 | 0,h,hm=>by
   have:(run s h).cs7=∅:=by rw [← B97,E4];omega
   simp [A9,this]
 | m+1,h,hm=>by
   have hl:h.length < s.cs7.card:=by omega
   have ih:=fun b=>bx8 s i m (b :: h) (by rw [A02];omega)
   have hb:∀ b,A9 m (b :: h) (B5 fun h=>if used s h=i then ct1 s h else 0)
     = B5 (fun h=>if used s h=i then ct1 s h else 0) h
      + if i∈(run s h).cs7 then (if used s (b :: h)=i then ct1 s (b :: h)
        else rho i (run s (b :: h))) else 0:=fun b=>by
    have hmem:i∈(run s (b :: h)).cs7↔ i≠ used s (b :: h)∧ i∈(run s h).cs7:=by
     simp only [run,S5,used,A87]
    have hu:used s (b :: h)∈(run s h).cs7:=aa0 hl b
    rw [ih b]
    simp only [B5,hmem]
    by_cases h1:used s (b :: h)=i
    ·subst h1;simp [hu];ring
    ·simp [h1,Ne.symm h1]
   simp only [A9,hb]
   rw [af9,O7]
   congr 1
   split_ifs
   ·exact (bu1 hl i).symm
   ·exact O7 0
lemma be8:aq0:=fun s i hi=>by
 have h:=bx8 s i s.cs7.card [] (by simp)
 simp only [run,hi,if_true,B5,A84] at h
 exact h.symm
end TwoBasket.ct0
end

/- Part: Order -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
def next (s:cs8) (b:Bool):cs8:=s.put b (ct3 s b)
lemma G7 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) (b:Bool):ct3 s b∈ s.cs7:=by
 have hne:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
 have h:=K5 k s.cs7 s.x s.y hne
 unfold ct3
 rw [hk]
 cases b
 ·exact h.2.1
 ·exact h.1.1
lemma aj7 (s:cs8) (b:Bool):(next s b).cs7=s.cs7.erase (ct3 s b):=by
 cases b <;> rfl
lemma Y0 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) (b:Bool) :
  (next s b).cs7.card=k:=by
 rw [aj7,A24 (G7 hk b)];omega
lemma bk1 (s:cs8):(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
  = 2*2^s.cs7.card:=by
 have h:=P_add_Q s.cs7.card s.cs7 s.x s.y
 rw [A54] at h
 have h':(P s.cs7.card s.cs7 s.x s.y:ℝ)+Q s.cs7.card s.cs7 s.x s.y
  = 2^s.cs7.card*2:=by exact_mod_cast h
 linarith
lemma bx0 (s:cs8) :
  q1 s=(P s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 unfold q1
 rw [A54]
 field_simp
 linarith
lemma bw7 (s:cs8) :
  -q1 s=(Q s.cs7.card s.cs7 s.x s.y:ℝ)/2^s.cs7.card-1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 unfold q1
 rw [A54]
 field_simp
 linarith
lemma bh3:bc6:=by
 intro s b i hi
 obtain ⟨hic,hiS⟩:=Finset.mem_erase.mp hi
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1 :=
  A59 (Finset.card_pos.mpr ⟨i,hiS⟩).ne'
 have hc:=G7 hk b
 have hcard:=Y0 hk b
 have hrun:run s [b]=next s b:=rfl
 have hset:insert (ct3 s b) ((s.cs7.erase (ct3 s b)).erase i)=s.cs7.erase i:=by
  rw [B66,Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hic,hc⟩)]
 have hne:s.cs7.Nonempty:=⟨i,hiS⟩
 have hopt:=K5 k s.cs7 s.x s.y hne
 have hp:(0:ℝ)<2^k:=by positivity
 obtain ⟨W,hW,hkey⟩:∃ W:ℕ,ct1 s [b]=(W:ℝ)/2^k-1 ∧
   ((i:ℤ)-ct3 s b)*((W:ℤ)-R i k (next s b).cs7 (next s b).x (next s b).y)≤0:=by
  cases b
  ·refine ⟨Q k (next s false).cs7 (next s false).x (next s false).y,?_,?_⟩
   ·have:=bw7 (next s false)
    rw [hcard] at this
    simp only [ct1,hrun,sg,A39,if_false]
    linarith
   ·have h:=swap k (s.cs7.erase (ct3 s false)) i (ct3 s false) s.x (s.y+ct3 s false)
     s.x (s.y+i) (by rw [← aj7];exact hcard) hi (B51 _ _)
    rw [hset] at h
    have g:=A90 (f:=fun c=>U k (s.cs7.erase c) s.x (s.y+c)) hiS
    rw [hopt.2.2] at g
    have hcoin:best (k+1) s.cs7 s.x s.y false=ct3 s false:=by unfold ct3;rw [hk]
    rw [hcoin] at g
    have g':=Int.ofNat_le.mpr g
    simp only [next,cs8.put,A39,if_false]
    push_cast at h g' ⊢
    linarith
  ·refine ⟨P k (next s true).cs7 (next s true).x (next s true).y,?_,?_⟩
   ·have:=bx0 (next s true)
    rw [hcard] at this
    simp only [ct1,hrun,sg,if_true]
    linarith
   ·have h:=swap k (s.cs7.erase (ct3 s true)) i (ct3 s true) (s.x+ct3 s true) s.y
     (s.x+i) s.y (by rw [← aj7];exact hcard) hi (B51 _ _)
    rw [hset] at h
    have g:=A90 (f:=fun c=>U k (s.cs7.erase c) (s.x+c) s.y) hiS
    rw [hopt.1.2] at g
    have hcoin:best (k+1) s.cs7 s.x s.y true=ct3 s true:=by unfold ct3;rw [hk]
    rw [hcoin] at g
    have g':=Int.ofNat_le.mpr g
    simp only [next,cs8.put,if_true]
    push_cast at h g' ⊢
    linarith
 rw [hW,hrun,rho,hcard]
 constructor
 ·intro hlt
  have hneg:(i:ℤ)-ct3 s b<0:=by omega
  have h0:(R i k (next s b).cs7 (next s b).x (next s b).y:ℤ)≤ W:=by
   by_contra hcon
   have:=mul_pos_of_neg_of_neg hneg (sub_neg.mpr (not_le.mp hcon))
   linarith
  have h1:(R i k (next s b).cs7 (next s b).x (next s b).y:ℝ)≤ W:=by exact_mod_cast h0
  gcongr
 ·intro hlt
  have hpos:(0:ℤ)<(i:ℤ)-ct3 s b:=by omega
  have h0:(W:ℤ)≤ R i k (next s b).cs7 (next s b).x (next s b).y:=by
   have:=nonpos_of_mul_nonpos_right hkey hpos
   linarith
  have h1:(W:ℝ)≤ R i k (next s b).cs7 (next s b).x (next s b).y:=by exact_mod_cast h0
  gcongr
lemma am1 (s:cs8) (b:Bool) (h:0≤ sg b*(s.lead:ℝ)) (h0:s.lead≠0) :
  0≤ sg b*q1 s:=by
 have hs:=S6 K5 s.cs7.card s.cs7 s.x s.y s.y s.x rfl
 rw [Z1 s.cs7.card s.cs7 s.y s.x] at hs
 have hs':(s.lead:ℤ)*((Q s.cs7.card s.cs7 s.x s.y:ℤ)
   - P s.cs7.card s.cs7 s.x s.y)≤0:=by
  simp only [P,Q,cs8.lead];linarith
 have hr:(s.lead:ℝ)*((Q s.cs7.card s.cs7 s.x s.y:ℝ)
   - P s.cs7.card s.cs7 s.x s.y)≤0:=by exact_mod_cast hs'
 have hl:(s.lead:ℝ)≠0:=by exact_mod_cast h0
 unfold q1
 rw [← B36]
 apply B60 _ (by positivity)
 cases b
 ·simp only [sg,A39,if_false] at h ⊢
  have:(s.lead:ℝ)<0:=C27 (by linarith) hl
  nlinarith
 ·simp only [sg,if_true] at h ⊢
  have:0<(s.lead:ℝ):=C27 (by linarith) hl.symm
  nlinarith
lemma ab8 (s:cs8) (b:Bool) (h:sg b*(s.lead:ℝ)≤0):sg b*q1 s≤0:=by
 by_cases h0:s.lead=0
 ·have hxy:s.x=s.y:=by unfold cs8.lead at h0;omega
  have:q1 s=0:=by unfold q1;rw [hxy,bn3];simp
  rw [this,A85]
 ·have hsg:sg (!b)=-sg b:=by cases b <;> simp [sg]
  have:=am1 s (!b) (by rw [hsg];linarith) h0
  rw [hsg] at this;linarith
lemma bq2 {s:cs8} {k:ℕ} (hk:s.cs7.card=k+1) :
  q1 s=avg fun b=>q1 (next s b):=by
 have h1:=Y0 hk true
 have h2:=Y0 hk false
 have hc1:best (k+1) s.cs7 s.x s.y true=ct3 s true:=by unfold ct3;rw [hk]
 have hc2:best (k+1) s.cs7 s.x s.y false=ct3 s false:=by unfold ct3;rw [hk]
 unfold avg q1
 beta_reduce
 rw [h1,h2,hk]
 simp only [P,Q,S8,X5,hc1,hc2,next,cs8.put,if_true,A39,if_false]
 push_cast
 rw [A54 (2:ℝ) (k+1)]
 field_simp
 ring
lemma ag5 (s:cs8) (b:Bool):sg b*q1 s≤1:=by
 have h:=bk1 s
 have hp:(0:ℝ)<2^s.cs7.card:=by positivity
 have hP:(0:ℝ)≤ P s.cs7.card s.cs7 s.x s.y:=A04 _
 have hQ:(0:ℝ)≤ Q s.cs7.card s.cs7 s.x s.y:=A04 _
 cases b
 ·simp only [sg,A39,if_false,neg_one_mul]
  rw [bw7,C08,A17 hp];linarith
 ·simp only [sg,if_true,A82]
  rw [bx0,C08,A17 hp];linarith
lemma D8 {g:A8→ ℝ} (hg:∀ h,0≤ g h):∀ (k:ℕ) (h:A8),0≤ A9 k h g
 | 0,h=>hg h
 | k+1,h=>by
   have h1:=D8 hg k (true :: h)
   have h2:=D8 hg k (false :: h)
   simp only [A9,avg];linarith
lemma bf3 (s:cs8):∀ (k:ℕ) (h:A8),(run s h).cs7.card=k →
  (∀ h',h' <:+ h→0<(run s h').lead) →
  q1 (run s h)≤ A9 k h
   (Set.indicator {h | ∀ h',h' <:+ h→0 < (run s h').lead} fun _=>1)
 | 0,h,_,hpos=>by
   have:=ag5 (run s h) true
   simp only [sg,if_true,A82] at this
   simp only [A9]
   rw [A15 (by exact hpos)]
   exact this
 | k+1,h,hk,hpos=>by
   rw [bq2 hk]
   simp only [A9]
   refine OMA.B8.M4 fun b=>?_
   by_cases hb:0<(run s (b :: h)).lead
   ·refine bf3 s k (b :: h) (Y0 hk b) fun h' hh'=>?_
    rcases List.suffix_cons_iff.mp hh' with rfl | hh'
    ·exact hb
    ·exact hpos h' hh'
   ·have h1:q1 (next (run s h) b)≤0:=by
     have hle:((run s (b :: h)).lead:ℝ)≤0:=by exact_mod_cast not_lt.mp hb
     have:=ab8 (run s (b :: h)) true (by simpa [sg] using hle)
     simp only [sg,if_true,A82] at this
     exact this
    exact h1.trans (D8
     (fun h=>B86 (fun _ _=>A71) h) k (b :: h))
lemma ce0:bv7:=by
 intro s hs
 have hs':(0:ℝ) < s.lead:=by exact_mod_cast hs
 constructor
 ·have:=am1 s true (by simpa [sg] using hs'.le) hs.ne'
  simpa [sg] using this
 ·refine bf3 s s.cs7.card [] rfl fun h' hh'=>?_
  rw [List.suffix_nil.mp hh']
  exact hs
def stay (b:Bool):ℕ→ cs8→ ℝ
 | 0,s=>if 0 < sg b*(s.lead:ℝ) then 1 else 0
 | k+1,s=>if 0 < sg b*(s.lead:ℝ) then avg fun b'=>stay b k (next s b') else 0
lemma aa6 (b:Bool):∀ (k:ℕ) (s:cs8),0≤ stay b k s
 | 0,s=>by simp only [stay];split_ifs <;> norm_num
 | k+1,s=>by
   have h1:=aa6 b k (next s true)
   have h2:=aa6 b k (next s false)
   simp only [stay,avg];split_ifs <;> linarith
lemma am5 (b:Bool):∀ (k:ℕ) (s:cs8),s.cs7.card=k→ sg b*q1 s≤ stay b k s
 | 0,s,_=>by
   simp only [stay]
   split_ifs with h
   ·exact ag5 s b
   ·exact ab8 s b (not_lt.mp h)
 | k+1,s,hk=>by
   simp only [stay]
   split_ifs with h
   ·have h1:=am5 b k (next s true) (Y0 hk true)
    have h2:=am5 b k (next s false) (Y0 hk false)
    rw [bq2 hk]
    simp only [avg] at *
    linarith
   ·exact ab8 s b (not_lt.mp h)
lemma bl0 (b:Bool) (k:ℕ) (s:cs8) :
  stay b (k+1) s=avg fun b'=>if 0 < sg b*(s.lead:ℝ) then stay b k (next s b') else 0:=by
 simp only [stay,avg];split_ifs <;> simp
def Takes (s:cs8) (h:A8):Prop :=
 ∃ b t,h=b :: t∧ sg b*((run s t).lead:ℝ)≤0∧0 < sg b*((run s h).lead:ℝ) ∧
  1/2 < ct1 s h
lemma ao8 (s:cs8):∀ (k:ℕ) (h:A8),(run s h).cs7.card=k →
  A9 k h (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h)
   + 2*(stay true k (run s h)+stay false k (run s h))
   ≤ B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h) h+2
 | 0,h,_=>by
   simp only [A9,stay,sg,if_true,A39,if_false]
   split_ifs <;> linarith
 | k+1,h,hk=>by
   have step:∀ b:Bool,
     A9 k (b :: h) (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h)
     + 2*((if 0 < sg true*((run s h).lead:ℝ) then stay true k (next (run s h) b) else 0)
      + (if 0 < sg false*((run s h).lead:ℝ) then stay false k (next (run s h) b) else 0))
     ≤ B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) h) h+2:=by
    intro b
    have ih:=ao8 s k (b :: h) (Y0 hk b)
    have hT:=aa6 true k (next (run s h) b)
    have hF:=aa6 false k (next (run s h) b)
    have hrun:run s (b :: h)=next (run s h) b:=rfl
    rw [hrun] at ih
    simp only [B5] at ih
    by_cases ht:Takes s (b :: h)
    ·rw [A15 (by exact ht)] at ih
     obtain ⟨b',t,heq,hle,-,hhalf⟩:=ht
     obtain ⟨rfl,rfl⟩:=List.cons.inj heq
     have he:=am5 b k (next (run s h) b) (Y0 hk b)
     have ho:ct1 s (b :: h)=sg b*q1 (next (run s h) b):=rfl
     rw [ho] at hhalf
     cases b
     ·rw [A08 (not_lt.mpr hle)]
      split_ifs <;> linarith
     ·rw [A08 (not_lt.mpr hle)]
      split_ifs <;> linarith
    ·rw [A23 (by exact ht)] at ih
     split_ifs <;> linarith
   have h1:=step true
   have h2:=step false
   rw [bl0,bl0]
   simp only [A9,avg] at *
   linarith
lemma cf5:bw1:=by
 intro s
 have h:=ao8 s s.cs7.card [] rfl
 have h1:=aa6 true s.cs7.card (run s [])
 have h2:=aa6 false s.cs7.card (run s [])
 simp only [B5] at h
 have h3:A9 s.cs7.card [] (B5 fun h=>Set.indicator {h | Takes s h}
   (fun _=>(1:ℝ)) h)≤2:=by linarith
 exact h3
end TwoBasket
end

/- Part: Value -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open OMA.S_oeis_a391791
namespace Value
lemma af9 (f g:Bool→ ℝ):avg (fun b=>f b+g b)=avg f+avg g:=by unfold avg;ring
lemma cl9 (c:ℝ) (f:Bool→ ℝ):avg (fun b=>c*f b)=c*avg f:=by unfold avg;ring
lemma C5 {f g:A8→ ℝ}:∀ (m:ℕ) (h:A8),
  (∀ h':A8,h'.length=h.length+m→ f h'≤ g h')→ A9 m h f≤ A9 m h g
 | 0,h,H=>H h (by simp)
 | m+1,h,H=>OMA.B8.M4 fun b =>
   C5 m (b :: h) fun h' hl=>H h' (by simp at hl;omega)
lemma D4 {f g:A8→ ℝ} (m:ℕ) (h:A8)
  (H:∀ h':A8,h'.length=h.length+m→ f h'=g h'):A9 m h f=A9 m h g :=
 B20 (C5 m h fun h' hl=>(H h' hl).le)
  (C5 m h fun h' hl=>(H h' hl).ge)
lemma C9 (f g:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>f h+g h)=A9 m h f+A9 m h g
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,C9 f g m,af9]
lemma O9 (c:ℝ) (f:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>c*f h)=c*A9 m h f
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,O9 c f m,cl9]
lemma Q8 {ι:Type*} (S:Finset ι) (f:ι→ A8→ ℝ) (m:ℕ) (h:A8) :
  A9 m h (fun h=>∑ i∈ S,f i h)=∑ i∈ S,A9 m h (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp [OMA.B8.C8]
 | insert a S ha ih=>simp only [B69 ha,C9,ih]
def rem (f:A8→ ℝ):ℕ→ A8→ ℝ
 | 0,_=>0
 | m+1,h=>avg fun b=>f (b :: h)+rem f m (b :: h)
lemma ab5 (f:A8→ ℝ):∀ (m:ℕ) (h:A8),
  A9 m h (B5 f)=B5 f h+rem f m h
 | 0,h=>by simp [A9,rem]
 | m+1,h=>by
   simp only [A9,ab5 f m,rem,B5,avg];ring
lemma ad4 (f:A8→ ℝ) (m:ℕ):ex m (B5 f)=rem f m []:=by
 simp [ex,ab5,B5]
lemma ae6 {f g:A8→ ℝ}:∀ h:A8,
  (∀ h':A8,h'≠ []→ h'.length≤ h.length→ f h'=g h')→ B5 f h=B5 g h
 | [],_=>rfl
 | b :: h,H=>by
   simp only [B5]
   rw [H (b :: h) (by simp) A12,ae6 h fun h' h0 hl=>H h' h0 (by simp;omega)]
lemma an1 {f g:A8→ ℝ} (H:∀ h,f h≤ g h):∀ h:A8,B5 f h≤ B5 g h
 | []=>A12
 | _ :: h=>A37 (H _) (an1 H h)
lemma T8 (c:ℝ) (f:A8→ ℝ):∀ h:A8,
  B5 (fun h=>c*f h) h=c*B5 f h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,T8 c f h];ring
lemma aq5 (f g:A8→ ℝ):∀ h:A8,
  B5 (fun h=>f h-g h) h=B5 f h-B5 g h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,aq5 f g h];ring
lemma bb1 {ι:Type*} (S:Finset ι) (f:ι→ A8→ ℝ):∀ h:A8,
  B5 (fun h=>∑ i∈ S,f i h) h=∑ i∈ S,B5 (f i) h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,bb1 S f h,A96]
def Z (h:A8):ℝ:=(h.map sg).sum
lemma aq9 (b:Bool) (h:A8):Z (b :: h)=sg b+Z h:=by simp [Z]
lemma bi2:∀ (m:ℕ) (h:A8),A9 m h Z=Z h
 | 0,_=>rfl
 | m+1,h=>by simp only [A9,bi2 m,aq9,avg,sg];simp;ring
lemma ba0:∀ (m:ℕ) (h:A8),A9 m h (fun h=>Z h^2)=Z h^2+m
 | 0,_=>by simp [A9]
 | m+1,h=>by simp only [A9,ba0 m,aq9,avg,sg];push_cast;ring
lemma bw9:∀ (m:ℕ) (h:A8),
  A9 m h (fun h=>Z h^4)=Z h^4+6*m*Z h^2+3*m^2-2*m
 | 0,_=>by simp [A9]
 | m+1,h=>by simp only [A9,bw9 m,aq9,avg,sg];push_cast;ring
lemma bn5 (m : ℕ) {a : ℝ} (ha:0≤ a) (hm:(m:ℝ)≤ a^2) :
    ex m (fun h => |Z h|)≤ a:=by
  rcases ha.eq_or_lt with rfl | ha
  · have : m = 0 := by have:(m:ℝ)≤0:=by simpa using hm
                       exact_mod_cast B20 this (A04 _)
    subst this;simp [ex,A9,Z]
  have h1:ex m (fun h=>2*a * |Z h|)≤ ex m (fun h=>Z h^2+a^2) :=
    C5 m [] fun h _=>by nlinarith [A35 (|Z h| - a),sq_abs (Z h)]
  simp only [ex,O9,C9,ba0,OMA.B8.C8] at h1
  simp only [Z,List.map_nil,List.sum_nil] at h1
  unfold ex
  simp only [Z]
  nlinarith
lemma bo0 (m:ℕ):13/32*√m≤ ex m (fun h => |Z h|):=by
 rcases B01 m with rfl | hm
 ·simp [ex,A9,Z]
 have ha:(0:ℝ) < √m:=Real.sqrt_pos.mpr (by exact_mod_cast hm)
 have hsq:√(m:ℝ)^2=m:=A78 (A04 _)
 set a:=√(m:ℝ)
 have key:∀ z:ℝ,16*a^2*z^2+(-1)*z^4≤32*a^3 * |z| := fun z=>by
  have hz:=A29 z
  have e2:z^2 = |z| ^ 2:=(sq_abs z).symm
  have e4:z^4 = |z| ^ 4:=by rw [← abs_pow,A34 (by positivity)]
  rw [e2,e4]
  generalize |z| = w at *
  have:0≤32*a^3-16*a^2*w+w^3:=by
   nlinarith [A13 (by linarith:0≤ w+4*a) (A35 (w-2*a)),
    B63 ha 3,A13 hz (A35 a),A13 ha.le (A35 (w-2*a))]
  nlinarith [A13 hz this]
 have h1:=C5 (f:=fun h=>16*a^2*Z h^2+(-1)*Z h^4)
  (g:=fun h=>32*a^3 * |Z h|) m [] fun h _=>key (Z h)
 rw [C9,O9,O9,O9,ba0,bw9] at h1
 have hz0:Z []=0:=by simp [Z]
 rw [hz0,← hsq] at h1
 unfold ex
 set E:=A9 m [] fun h => |Z h|
 have h2:a^3*(13*a)≤ a^3*(32*E):=by nlinarith [A35 a]
 have:=B82 h2 (by positivity)
 linarith
lemma bs6 (s:cs8) (b:Bool) (h:A8):run s (b :: h)=next (run s h) b:=rfl
lemma E4 (s:cs8):∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
  (run s h).cs7.card=m
 | m,[],hl=>by simpa [run] using hl.symm
 | m,b :: h,hl=>Y0 (E4 s (m+1) h (by simp at hl;omega)) b
lemma ay5 (s:cs8) (f:ℕ→ ℝ):∀ h:A8,h.length≤ s.cs7.card →
  B5 (fun h=>f (used s h)) h+∑ i∈(run s h).cs7,f i=∑ i∈ s.cs7,f i
 | [],_=>by simp [B5,run]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=E4 s (s.cs7.card-h.length) h (by omega)
   have hm:=G7 (k:=s.cs7.card-h.length-1) (by omega:(run s h).cs7.card=_) b
   have ih:=ay5 s f h (by omega)
   have h2:=B27 _ f hm
   rw [bs6,aj7]
   have hu:used s (b :: h)=ct3 (run s h) b:=rfl
   simp only [B5,hu]
   linarith
lemma U9 (s:cs8):∀ h:A8,h.length≤ s.cs7.card→(run s h).cs7⊆ s.cs7
 | [],_=>subset_rfl
 | b :: h,hl=>by
   rw [bs6,aj7]
   exact (B54 _ _).trans (U9 s h (by simp at hl;omega))
lemma ce8 (s:cs8) {h:A8} (h0:h≠ []) (hl:h.length≤ s.cs7.card) :
  used s h∈ s.cs7:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b h =>
   simp only [A02] at hl
   have hc:=E4 s (s.cs7.card-h.length) h (by omega)
   exact U9 s h (by omega)
    (G7 (k:=s.cs7.card-h.length-1) (by omega:(run s h).cs7.card=_) b)
lemma bx4 (s:cs8) (f:ℕ→ ℝ) :
  ex s.cs7.card (B5 fun h=>f (used s h))=∑ i∈ s.cs7,f i:=by
 rw [ex,← OMA.B8.C8 s.cs7.card [] (∑ i∈ s.cs7,f i)]
 refine D4 _ _ fun h hl=>?_
 have h1:=ay5 s f h (by simp at hl;omega)
 have h2:=E4 s 0 h (by simpa using hl)
 rw [Finset.card_eq_zero.mp h2] at h1
 simpa using h1
lemma bd1 (s:cs8) (f:ℕ→ ℝ) (X:A8→ ℝ) :
  ex s.cs7.card (B5 fun h=>f (used s h)*X h) =
   ∑ i∈ s.cs7,f i*ex s.cs7.card (B5 fun h=>if used s h=i then X h else 0):=by
 simp only [ex,← O9]
 rw [← Q8]
 refine D4 _ _ fun h hl=>?_
 simp only [← T8]
 rw [← bb1]
 refine ae6 h fun h' h0 hl'=>?_
 have:=ce8 s h0 (by simp at hl;omega)
 simp [this]
lemma cd7 (hr:aq0) (s:cs8) (f:ℕ→ ℝ) :
  ∑ i∈ s.cs7,f i*rho i s=ex s.cs7.card (B5 fun h=>f (used s h)*ct1 s h):=by
 rw [bd1]
 exact A42 rfl fun i hi=>by rw [hr s i hi]
lemma O5 (s:cs8) : |q1 s| ≤ 1:=by
 have h1:=ag5 s true
 have h2:=ag5 s false
 simp only [sg] at h1 h2
 rw [A44];constructor <;> norm_num at h1 h2 <;> linarith
lemma X0 (s:cs8):∀ h:A8,|ct1 s h| ≤ 1
 | []=>by simp [ct1]
 | b :: h=>by
   have:=O5 (run s (b :: h))
   cases b <;> simpa [ct1,sg] using this
lemma bz9 (s:cs8) (b:Bool) (h:A8) :
  ct1 s (b :: h)=sg b*q1 (run s (b :: h)):=rfl
lemma ce4 (s:cs8) (m:ℕ) (h:A8) (hl:h.length+(m+1)=s.cs7.card) :
  q1 (run s h)=avg fun b=>q1 (run s (b :: h)):=bq2 (E4 s (m+1) h hl)
lemma abs_mul_sign (y r:ℝ) : |y| * (1-Real.sign y*r) = |y| - y*r:=by
 rcases B11 y 0 with h | rfl | h
 ·rw [A98 h,B37 h];ring
 ·simp
 ·rw [A99 h,A75 h];ring
lemma bs7 (s:cs8):Lam s=ct9 s - ∑ i∈ s.cs7,((i:ℝ)-med s.cs7)*rho i s:=by
 simp only [Lam,ct9,abs_mul_sign,A81]
lemma V5 (hp:at4) (s:cs8) :
  value s=(s.lead:ℝ)*q1 s+med s.cs7*bal s+ct9 s-Lam s:=by
 rw [hp s,bs7,bal]
 simp only [sub_mul,A81,C28]
 ring
lemma bs2 (hr:aq0) (s:cs8) :
  Lam s=ex s.cs7.card (B5 fun h => |(used s h:ℝ)-med s.cs7| *
   (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h)):=by
 simp only [abs_mul_sign]
 rw [bs7,cd7 hr s (fun i=>(i:ℝ)-med s.cs7),ct9,
  ← bx4 s (fun i => |(i:ℝ)-med s.cs7|)]
 have e:(B5 fun h => |(used s h:ℝ)-med s.cs7| - ((used s h:ℝ)-med s.cs7)*ct1 s h)
   = fun h=>B5 (fun h => |(used s h:ℝ)-med s.cs7|) h +
    (-1)*B5 (fun h=>((used s h:ℝ)-med s.cs7)*ct1 s h) h:=by
  funext h;rw [aq5];ring
 rw [e]
 simp only [ex,C9,O9];ring
lemma by8 {K:ℝ} (hK:0≤ K) (N:ℕ) :
  ∑ j∈ Finset.range N,max (K-j) 0≤ K^2/2+K:=by
 have h1:∀ N:ℕ,∑ j∈ Finset.range N,max (K-((j+1:ℕ):ℝ)) 0
   ≤ K^2/2-(max (K-N) 0)^2/2:=by
  intro N
  induction N with
  | zero=>simp [A91 hK]
  | succ N ih =>
    rw [B03]
    have:max (K-((N+1:ℕ):ℝ)) 0 ≤
      (max (K-N) 0)^2/2-(max (K-((N+1:ℕ):ℝ)) 0)^2/2:=by
     push_cast
     rcases A52 (K-(N+1)) 0 with h | h
     ·rw [B07 h];nlinarith [A35 (max (K-N) 0)]
     ·rw [A91 h,A91 (by linarith)];nlinarith
    linarith
 cases N with
 | zero=>simp;positivity
 | succ N =>
   rw [A95]
   have:=h1 N
   have h0:max (K-((0:ℕ):ℝ)) 0=K:=by simp [hK]
   rw [h0]
   nlinarith [A35 (max (K-N) 0)]
lemma bs1 {K:ℝ} (hK:0≤ K) (T:Finset ℕ) (f:ℕ→ ℕ) (hf:Set.InjOn f T)
  (g:ℕ→ ℝ) (hg:∀ i∈ T,(f i:ℝ)≤ g i) :
  ∑ i∈ T,max (K-g i) 0≤ K^2/2+K:=by
 calc ∑ i∈ T,max (K-g i) 0≤ ∑ i∈ T,max (K-f i) 0 :=
    A68 fun i hi=>max_le_max (by linarith [hg i hi]) A12
  _=∑ j∈ T.image f,max (K-j) 0:=(C17 (f:=fun j:ℕ=>max (K-j) 0) hf).symm
  _≤ ∑ j∈ Finset.range ((T.image f).sup id+1),max (K-j) 0 :=
    B19
     (fun j hj=>Finset.mem_range.mpr (Nat.lt_succ_of_le (A90 (f:=id) hj)))
     fun _ _ _=>A03 _ _
  _≤ _:=by8 hK _
lemma cm3 {K m:ℝ} (hK:0≤ K) (hm:0≤ m) (S:Finset ℕ) :
  ∑ i∈ S,max (K - |(i:ℝ)-m|) 0≤ K^2+2*K:=by
 rw [← Finset.sum_filter_add_sum_filter_not S (fun i=>⌈m⌉₊≤ i)]
 have hc:=B49 m
 have hc':=B17 hm
 have h1:=bs1 hK (S.filter fun i=>⌈m⌉₊≤ i) (fun i=>i - ⌈m⌉₊)
  (fun a ha b hb h=>by
   have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2
   simp only at h;omega)
  (fun i => |(i:ℝ)-m|) (fun i hi=>by
   rw [A43 (Finset.mem_filter.mp hi).2]
   exact (by linarith:(i:ℝ) - ⌈m⌉₊≤ i-m).trans (A30 _))
 have h2:=bs1 hK (S.filter fun i=>¬ ⌈m⌉₊≤ i) (fun i=>⌈m⌉₊ - 1-i)
  (fun a ha b hb h=>by
   have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2
   simp only at h;omega)
  (fun i => |(i:ℝ)-m|) (fun i hi=>by
   have:=(Finset.mem_filter.mp hi).2
   have e:((⌈m⌉₊ - 1-i:ℕ):ℝ)=(⌈m⌉₊:ℝ)-1-i:=by
    rw [A43 (by omega),A43 (by omega)];simp
   rw [e]
   exact (by linarith:(⌈m⌉₊:ℝ)-1-i≤ -((i:ℝ)-m)).trans (B64 _))
 linarith
lemma X8 (S:Finset ℕ):0≤ med S:=by unfold med;positivity
lemma az3 (s:cs8):0≤ U1 s:=by
 refine OMA.B8.C8 s.cs7.card [] 0 ▸ C5 _ _ fun h _=>?_
 have h0:(0:ℝ)=B5 (fun _=>(0:ℝ)) h:=by
  simpa using (T8 0 (fun _=>0) h).symm
 rw [h0]
 exact an1 (fun h=>by linarith [X0 s h]) h
lemma ay2 (hr:aq0) (s:cs8):U1 s^2/4-U1 s≤ Lam s:=by
 have hU:=az3 s
 set K:=U1 s/2 with hKdef
 have hK:0≤ K:=by positivity
 have hpt:∀ h:A8,K*(1 - |ct1 s h|)-max (K - |(used s h:ℝ)-med s.cs7|) 0 ≤
   |(used s h:ℝ)-med s.cs7| *
    (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h):=fun h=>by
  set y:=(used s h:ℝ)-med s.cs7
  have hX:=X0 s h
  have hX0:=A29 (ct1 s h)
  have h1 : |y| * (1 - |ct1 s h|) ≤ |y| * (1-Real.sign y*ct1 s h):=by
   rw [abs_mul_sign]
   have:=A30 (y*ct1 s h)
   rw [C14] at this
   linarith
  have h2:=A07 (K - |y|) 0
  have h3:=A03 (K - |y|) 0
  nlinarith [A13 h3 hX0]
 have h1:=C5 s.cs7.card [] (fun h _=>an1 hpt h)
 have e:(B5 fun h=>K*(1 - |ct1 s h|)-max (K - |(used s h:ℝ)-med s.cs7|) 0)
   = fun h=>K*B5 (fun h=>1 - |ct1 s h|) h +
    (-1)*B5 (fun h=>max (K - |(used s h:ℝ)-med s.cs7|) 0) h:=by
  funext h;rw [aq5,T8];ring
 rw [e,C9,O9,O9] at h1
 have h2:=bx4 s fun i=>max (K - |(i:ℝ)-med s.cs7|) 0
 have h3:=cm3 hK (X8 s.cs7) s.cs7
 rw [bs2 hr]
 unfold ex at h2 ⊢
 rw [h2] at h1
 have e2:A9 s.cs7.card [] (B5 fun h=>1 - |ct1 s h|)=U1 s:=rfl
 rw [e2] at h1
 have e3:U1 s=2*K:=by rw [hKdef];ring
 rw [e3] at h1 ⊢
 nlinarith
lemma bc9 (hr:aq0) (s:cs8):bal s=ex s.cs7.card (B5 (ct1 s)):=by
 have:=cd7 hr s fun _=>1
 simpa [bal] using this
lemma cl3 (he:bt9) (s:cs8):∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
  A9 m h (fun h=>win (run s h)*Z h)=Z h*q1 (run s h)+rem (ct1 s) m h
 | 0,h,hl=>by
   have:=he s h (by omega)
   rw [show s.cs7.card-h.length=0 by omega] at this
   simp only [A9] at this ⊢
   rw [this,rem];ring
 | m+1,h,hl=>by
   rw [ce4 s m h hl]
   simp only [A9,rem,ct1,avg,aq9,
    cl3 he s m (_ :: h) (by simp;omega)]
   simp only [sg];simp;ring
lemma cd8 (he:bt9) (hp:at4) (hr:aq0):bd8:=fun s=>by
 refine ⟨V5 hp s,ay2 hr s,bc9 hr s,?_,bs2 hr s⟩
 have h:=cl3 he s s.cs7.card [] (by simp)
 rw [bc9 hr s,ad4]
 have h0:Z []=0:=by simp [Z]
 rw [h0,zero_mul,A84] at h
 exact h.symm
lemma cq3 {x:ℝ} (h0:0≤ x) (h1:x≤1) :
  Real.negMulLog (1+x)+Real.negMulLog (1-x)≤ -x^2:=by
 have hmono:MonotoneOn
   (fun x:ℝ=>-(Real.negMulLog (1+x)+Real.negMulLog (1-x))-x^2) (Set.Icc 0 1):=by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
   (f':=fun x=>Real.log (1+x)-Real.log (1-x)-2*x) (convex_Icc 0 1) ?_ ?_ ?_
  ·have:=Real.continuous_negMulLog
   fun_prop
  ·intro x hx
   rw [interior_Icc] at hx
   have d1:=(C10 (x:=1+x) (by linarith [hx.1])).comp x
    ((hasDerivAt_id x).const_add 1)
   have d2:=(C10 (x:=1-x) (by linarith [hx.2])).comp x
    ((hasDerivAt_id x).const_sub 1)
   have d:=((d1.add d2).neg.sub (hasDerivAt_pow 2 x)).hasDerivWithinAt
    (s:=interior (Set.Icc 0 1))
   refine d.congr_deriv ?_
   simp;ring
  ·intro x hx
   rw [interior_Icc] at hx
   have hs:=Real.hasSum_log_sub_log_of_abs_lt_one (x:=x) (by rw [abs_lt];constructor <;> linarith [hx.1,hx.2])
   have:=sum_le_hasSum {0} (fun k _=>by have:=hx.1;positivity) hs
   simp at this
   linarith
 have:=hmono (Set.mem_Icc.mpr ⟨A12,A71⟩) (Set.mem_Icc.mpr ⟨h0,h1⟩) h0
 simp at this
 linarith
lemma ar1 {p δ:ℝ} (hp:0 < p) (h0:0≤ δ) (h1:δ≤ p) :
  δ^2/(2*p)≤ Real.negMulLog p-(Real.negMulLog (p+δ)+Real.negMulLog (p-δ))/2:=by
 have hx:=cq3 (x:=δ/p) (by positivity) ((B26 hp).mpr h1)
 have e1:p+δ=p*(1+δ/p):=by field_simp
 have e2:p-δ=p*(1-δ/p):=by field_simp
 rw [e1,e2,Real.negMulLog_mul,Real.negMulLog_mul]
 have e3:δ^2/(2*p)=p*(δ/p)^2/2:=by field_simp
 rw [e3]
 nlinarith [A00 hx hp.le]
lemma bg8 {p δ:ℝ} (h0:0≤ δ) (h1:δ≤ p) :
  0≤ Real.negMulLog p-(Real.negMulLog (p+δ)+Real.negMulLog (p-δ))/2:=by
 rcases (h0.trans h1).eq_or_lt with h | hp
 ·have:δ=0:=by linarith
  subst this;subst h;simp
 ·exact A19 (by positivity) (ar1 hp h0 h1)
lemma ci1 {q D a:ℝ} (ha:0 < a) (h1 : |q+D| ≤ 1) (h2 : |q-D| ≤ 1) :
  |D| ≤ 2*a*(ent q-(ent (q+D)+ent (q-D))/2)+(1 - |q|)/(2*a):=by
 wlog hD:0≤ D generalizing D
 ·have:=this (D:=-D) (by simpa [← B61] using h2) (by simpa using h1) (by linarith)
  rw [abs_neg,sub_neg_eq_add,← B61,B39 (ent (q-D))] at this
  exact this
 wlog hq:0≤ q generalizing q
 ·have hs:∀ x,ent (-x)=ent x:=fun x=>by
   unfold ent;rw [← B67];congr 1;ring
  have:=this (q:=-q) (by rw [← abs_neg];convert h2 using 2;ring)
   (by rw [← abs_neg];convert h1 using 2;ring) (by linarith)
  rw [abs_neg,hs,show -q+D=-(q-D) by ring,show -q-D=-(q+D) by ring,hs,hs,
   B39 (ent (q-D))] at this
  exact this
 rw [A34 hD,A34 hq]
 rw [A44] at h1 h2
 have hz:D≤1-q:=by linarith
 have k1:=bg8 (p:=(1+q)/2) (δ:=D/2) (by linarith) (by linarith)
 have hent:ent q-(ent (q+D)+ent (q-D))/2 =
   (Real.negMulLog ((1+q)/2) -
    (Real.negMulLog ((1+q)/2+D/2)+Real.negMulLog ((1+q)/2-D/2))/2) +
   (Real.negMulLog ((1-q)/2) -
    (Real.negMulLog ((1-q)/2+D/2)+Real.negMulLog ((1-q)/2-D/2))/2):=by
  simp only [ent,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show 1-(1+q)/2=(1-q)/2 by ring,
   show (1+(q+D))/2=(1+q)/2+D/2 by ring,
   show (1+(q-D))/2=(1+q)/2-D/2 by ring,
   show 1-((1+q)/2+D/2)=(1-q)/2-D/2 by ring,
   show 1-((1+q)/2-D/2)=(1-q)/2+D/2 by ring]
  ring
 rw [hent]
 rcases (hD.trans hz).eq_or_lt with h | hz0
 ·have hD0:D=0:=by linarith
  have hq1:q=1:=by linarith
  subst hD0 hq1;simp
 have k2:=ar1 (p:=(1-q)/2) (δ:=D/2) (by linarith) (by linarith) (by linarith)
 have k3:D≤2*a*((D/2)^2/(2*((1-q)/2)))+(1-q)/(2*a):=by
  have e:2*a*((D/2)^2/(2*((1-q)/2)))+(1-q)/(2*a)-D =
    (a*D-(1-q))^2/(2*a*(1-q)):=by
   have:=hz0.ne';field_simp;ring
  have:0≤(a*D-(1-q))^2/(2*a*(1-q)):=by positivity
  linarith
 have:=A00 (A37 k1 k2) (by positivity:0≤2*a)
 linarith
lemma ah0 {q:ℝ} (h : |q| ≤ 1):0≤ ent q:=by
 rw [A44] at h;exact Real.binEntropy_nonneg (by linarith) (by linarith)
lemma am8 (s:cs8) {a:ℝ} (ha:0 < a):∀ (m:ℕ) (h:A8),
  h.length+m=s.cs7.card →
  |rem (ct1 s) m h| ≤ 2*a*ent (q1 (run s h)) +
   ((1 - |q1 (run s h)|)+rem (fun h=>1 - |ct1 s h|) m h)/(2*a)
 | 0,h,_=>by
   have h1:=O5 (run s h)
   have h2:=ah0 h1
   have:0≤(1 - |q1 (run s h)|)/(2*a):=B60 (by linarith) (by positivity)
   simp only [rem,abs_zero,A70];positivity
 | m+1,h,hl=>by
   have i1:=am8 s ha m (true :: h) (by simp;omega)
   have i2:=am8 s ha m (false :: h) (by simp;omega)
   have hq:=ce4 s m h hl
   have b1:=O5 (run s (true :: h))
   have b2:=O5 (run s (false :: h))
   simp only [rem,avg,bz9,sg] at hq ⊢
   simp only [if_true,A39,if_false,A82,neg_one_mul,abs_neg]
   set x:=q1 (run s (true :: h))
   set y:=q1 (run s (false :: h))
   set r1:=rem (ct1 s) m (true :: h)
   set r2:=rem (ct1 s) m (false :: h)
   set u1:=rem (fun h=>1 - |ct1 s h|) m (true :: h)
   set u2:=rem (fun h=>1 - |ct1 s h|) m (false :: h)
   have e1:q1 (run s h)+(x-y)/2=x:=by rw [hq];ring
   have e2:q1 (run s h)-(x-y)/2=y:=by rw [hq];ring
   have hd:=ci1 (q:=q1 (run s h)) (D:=(x-y)/2) ha (by rwa [e1]) (by rwa [e2])
   rw [e1,e2] at hd
   have t1 : |(x+r1+(-y+r2))/2| ≤ |(x-y)/2| + (|r1| + |r2|)/2:=by
    rw [show (x+r1+(-y+r2))/2=(x-y)/2+(r1+r2)/2 by ring]
    refine (B62 _ _).trans ?_
    rw [abs_div (r1+r2),A75 (two_pos:(0:ℝ)<2)]
    linarith [B62 r1 r2]
   have e3:(1 - |q1 (run s h)| + (1 - |x| + u1+(1 - |y| + u2))/2)/(2*a) =
     (1 - |q1 (run s h)|)/(2*a)+((1 - |x| + u1)/(2*a)+(1 - |y| + u2)/(2*a))/2:=by
    ring
   rw [e3]
   linarith
lemma bm6 (hr:aq0):bd9:=fun s=>by
 have hU:=az3 s
 have hq:=O5 s
 have hH:=ah0 hq
 have h:∀ a:ℝ,0 < a → |bal s| ≤ 2*a*ent (q1 s)+(1+U1 s)/(2*a):=fun a ha=>by
  have:=am8 s ha s.cs7.card [] (by simp)
  rw [← ad4,← ad4,← bc9 hr] at this
  refine this.trans (A37 A12 (A79 ?_ (by positivity)))
  have:=A29 (q1 (run s []))
  change 1-_+U1 s≤ _
  linarith
 apply A62
 rcases (A29 (bal s)).eq_or_lt with h0 | h0
 ·rw [← h0];nlinarith [A13 hH hU]
 have hU1:0<1+U1 s:=by linarith
 have:=h ((1+U1 s) / |bal s|) (div_pos hU1 h0)
 have e:2*((1+U1 s) / |bal s|)*ent (q1 s)+(1+U1 s)/(2*((1+U1 s) / |bal s|)) =
   (2*(1+U1 s)*ent (q1 s)) / |bal s| + |bal s| / 2:=by field_simp
 rw [e] at this
 have h3 : |bal s| / 2≤(2*(1+U1 s)*ent (q1 s)) / |bal s| := by linarith
 rw [A18 h0] at h3
 nlinarith
section Enum
variable {S:Finset ℕ}
lemma bj7 (S:Finset ℕ):(Set.ofPred (·∈ S)).Finite:=S.finite_toSet
lemma bt0 (S:Finset ℕ):(bj7 S).toFinset.card=S.card:=by
 congr 1;ext i;simp
lemma ar2 {j:ℕ} (hj:j < S.card):el S j∈ S :=
 Nat.nth_mem_of_lt_card (p:=(·∈ S)) (bj7 S) (by rwa [bt0])
lemma ca7 {i j:ℕ} (hij:i < j) (hj:j < S.card):el S i < el S j :=
 Nat.nth_lt_nth_of_lt_card (p:=(·∈ S)) (bj7 S) hij (by rwa [bt0])
lemma as0 {i j:ℕ} (hij:i≤ j) (hj:j < S.card):el S i+(j-i)≤ el S j:=by
 induction j,hij using Nat.le_induction with
 | base=>simp
 | succ j hij ih =>
   have:=ih (by omega)
   have:=ca7 (S:=S) (Nat.lt_succ_self j) hj
   simp only [B35] at this
   omega
lemma am7 {i j:ℕ} (hi:i < S.card) (hj:j < S.card) (h:el S i=el S j):i=j:=by
 rcases B11 i j with h' | h' | h'
 ·exact absurd h (ca7 h' hj).ne
 ·exact h'
 ·exact absurd h (ca7 h' hi).ne'
lemma au4 (S:Finset ℕ):(Finset.range S.card).image (el S)=S:=by
 apply Finset.eq_of_subset_of_card_le
 ·intro i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact ar2 (Finset.mem_range.mp hj)
 ·rw [B22,A64]
  intro i hi j hj h
  exact am7 (by simpa using hi) (by simpa using hj) h
lemma cp1 (S:Finset ℕ) (f:ℕ→ ℝ):∑ i∈ S,f i=∑ j∈ Finset.range S.card,f (el S j):=by
 conv_lhs=>rw [← au4 S]
 refine C17 ?_
 intro i hi j hj h
 exact am7 (by simpa using hi) (by simpa using hj) h
lemma ar0 (S:Finset ℕ):2*med S=((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ):=by
 unfold med;push_cast;ring
lemma ax0 {j:ℕ} (hj:j < S.card) (h:S.card≤2*j):med S < el S j:=by
 have h1:=as0 (S:=S) (i:=(S.card-1)/2) (j:=j) (by omega) hj
 have h2:=as0 (S:=S) (i:=S.card/2) (j:=j) (by omega) hj
 have:el S ((S.card-1)/2)+el S (S.card/2)<2*el S j:=by omega
 have:((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ)<((2*el S j:ℕ):ℝ):=by
  exact_mod_cast this
 rw [← ar0] at this;push_cast at this;linarith
lemma ax5 {j:ℕ} (h:2*j+2≤ S.card):(el S j:ℝ) < med S:=by
 have h1:=as0 (S:=S) (i:=j) (j:=(S.card-1)/2) (by omega) (by omega)
 have h2:=as0 (S:=S) (i:=j) (j:=S.card/2) (by omega) (by omega)
 have:2*el S j < el S ((S.card-1)/2)+el S (S.card/2):=by omega
 have:((2*el S j:ℕ):ℝ)<((el S ((S.card-1)/2)+el S (S.card/2):ℕ):ℝ):=by
  exact_mod_cast this
 rw [← ar0] at this;push_cast at this;linarith
lemma bg3 {j:ℕ} (h:2*j+1=S.card):(el S j:ℝ)=med S:=by
 have:=ar0 S
 rw [show (S.card-1)/2=j by omega,show S.card/2=j by omega] at this
 push_cast at this;linarith
lemma ay9 (S:Finset ℕ) :
  (S.filter fun i:ℕ=>(i:ℝ) < med S).card=(S.filter fun i:ℕ=>med S<(i:ℝ)).card:=by
 have h1:(S.filter fun i:ℕ=>(i:ℝ) < med S)=(Finset.range (S.card/2)).image (el S):=by
  ext i
  simp only [A11,C18,A36]
  constructor
  ·rintro ⟨hi,hlt⟩
   rw [← au4 S] at hi
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
   rw [A36] at hj
   refine ⟨j,?_,rfl⟩
   by_contra hc
   rcases C19 (2*j) S.card with h | h
   ·exact hlt.ne (bg3 (by omega))
   ·exact absurd hlt (ax0 hj h).not_gt
  ·rintro ⟨j,hj,rfl⟩
   exact ⟨ar2 (by omega),ax5 (by omega)⟩
 have h2:(S.filter fun i:ℕ=>med S<(i:ℝ)) =
   (Finset.Ico ((S.card+1)/2) S.card).image (el S):=by
  ext i
  simp only [A11,C18,B65]
  constructor
  ·rintro ⟨hi,hlt⟩
   rw [← au4 S] at hi
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
   rw [A36] at hj
   refine ⟨j,⟨?_,hj⟩,rfl⟩
   by_contra hc
   rcases C19 (2*j+1) S.card with h | h
   ·exact absurd hlt (ax5 (by omega)).not_gt
   ·exact hlt.ne' (bg3 (by omega))
  ·rintro ⟨j,⟨hj,hj'⟩,rfl⟩
   exact ⟨ar2 hj',ax0 hj' (by omega)⟩
 rw [h1,h2,B22,B22,A64,
  B59]
 ·omega
 ·intro i hi j hj h
  simp only [Finset.coe_Ico,Set.mem_Ico] at hi hj
  exact am7 hi.2 hj.2 h
 ·intro i hi j hj h
  simp only [Finset.coe_range,Set.mem_Iio] at hi hj
  exact am7 (by omega) (by omega) h
lemma sign_sum (S:Finset ℕ):∑ i∈ S,Real.sign ((i:ℝ)-med S)=0:=by
 have h:∀ i∈ S,Real.sign ((i:ℝ)-med S) =
   (if med S<(i:ℝ) then 1 else 0)-(if (i:ℝ) < med S then 1 else 0):=fun i _=>by
  rcases B11 (i:ℝ) (med S) with h | h | h
  ·rw [A98 (by linarith),A08 h.not_gt,A09 h];norm_num
  ·rw [h];simp
  ·rw [A99 (by linarith),A08 h.not_gt,A09 h];norm_num
 rw [A42 rfl h,A81,Finset.sum_boole,Finset.sum_boole,
  ay9 S,sub_self]
lemma bu6 (T:Finset ℕ) (m x:ℝ) (h:∑ i∈ T,Real.sign ((i:ℝ)-m)=0) :
  ∑ i∈ T,|(i:ℝ)-m| ≤ ∑ i∈ T,|(i:ℝ)-x| := by
 have h1:∀ i∈ T,|(i:ℝ)-m| + Real.sign ((i:ℝ)-m)*(m-x) ≤ |(i:ℝ)-x| :=
  fun i _=>by
   rcases B11 ((i:ℝ)-m) 0 with h | h | h
   ·rw [A98 h,B37 h];linarith [B64 ((i:ℝ)-x)]
   ·rw [h];simp
   ·rw [A99 h,A75 h];linarith [A30 ((i:ℝ)-x)]
 have h2:=A68 h1
 rw [A96,← Finset.sum_mul,h,zero_mul,A70] at h2
 exact h2
variable {n:ℕ} (hS:S⊆ Finset.Icc 1 n)
include hS
lemma card_le:S.card≤ n:=by simpa using A47 hS
lemma bh1 {j:ℕ} (hj:j < S.card):j+1≤ el S j:=by
 have h1:=as0 (S:=S) (A33 j) hj
 have h2:=Finset.mem_Icc.mp (hS (ar2 (S:=S) (j:=0) (by omega)))
 omega
lemma bg5 {j:ℕ} (hj:j < S.card):el S j+S.card≤ n+j+1:=by
 have h1:=as0 (S:=S) (i:=j) (j:=S.card-1) (by omega) (by omega)
 have h2:=Finset.mem_Icc.mp (hS (ar2 (S:=S) (j:=S.card-1) (by omega)))
 omega
lemma ac8 (h:0 < S.card) :
  (S.card:ℝ)+1≤2*med S∧2*med S+S.card≤2*n+1:=by
 have h1:=bh1 hS (j:=(S.card-1)/2) (by omega)
 have h2:=bh1 hS (j:=S.card/2) (by omega)
 have h3:=bg5 hS (j:=(S.card-1)/2) (by omega)
 have h4:=bg5 hS (j:=S.card/2) (by omega)
 rw [ar0]
 constructor
 ·exact_mod_cast (by omega:S.card+1≤ el S ((S.card-1)/2)+el S (S.card/2))
 ·exact_mod_cast
   (by omega:el S ((S.card-1)/2)+el S (S.card/2)+S.card≤2*n+1)
lemma aw3 {j:ℕ} (hj:j < S.card) :
  2 * |(el S j:ℝ)-med S| ≤ |2*(j:ℝ)+1-S.card| + 2*((n:ℝ)-S.card):=by
 have hm:=ar0 S
 have ht:(S.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 have c1:=A30 (2*(j:ℝ)+1-S.card)
 have c2:=B64 (2*(j:ℝ)+1-S.card)
 have a1:=bh1 hS (j:=(S.card-1)/2) (by omega)
 have a2:=bh1 hS (j:=S.card/2) (by omega)
 have a3:=bg5 hS (j:=(S.card-1)/2) (by omega)
 have a4:=bg5 hS (j:=S.card/2) (by omega)
 have a5:=bh1 hS hj
 have a6:=bg5 hS hj
 have b1:((2*el S j+3*S.card:ℕ):ℝ) ≤
   ((el S ((S.card-1)/2)+el S (S.card/2)+2*n+2*j+1:ℕ):ℝ) :=
  Nat.cast_le.mpr (by omega)
 have b3:((el S ((S.card-1)/2)+el S (S.card/2)+S.card+2*j+1:ℕ):ℝ) ≤
   ((2*el S j+2*n:ℕ):ℝ):=Nat.cast_le.mpr (by omega)
 push_cast at b1 b3 hm
 rcases abs_cases ((el S j:ℝ)-med S) with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
end Enum
lemma am2:cb0:=fun n s hS=>by
 refine ⟨ay9 _,fun hne=>?_⟩
 have:=ac8 hS (Finset.card_pos.mpr hne)
 unfold ct4
 rw [A44];constructor <;> linarith [this.1,this.2]
lemma V9 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n):0≤ ct4 n s:=by
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 unfold ct4;linarith
lemma S5 (s:cs8) (b:Bool) (c:ℕ):(s.put b c).cs7=s.cs7.erase c:=by
 cases b <;> rfl
lemma bi7 (τ:Plan) (s:cs8) (J:ℕ)
  (hv:∀ h b,h.length < J→ τ h b∈(S9 τ s h).cs7) :
  ex J (fun h=>value (S9 τ s h))≤ value s:=by
 have key:∀ (m:ℕ) (h:A8),h.length+m=J →
   A9 m h (fun h=>value (S9 τ s h))≤ value (S9 τ s h):=by
  intro m
  induction m with
  | zero=>intro h _;exact A12
  | succ m ih =>
    intro h hl
    refine A19 ?_ (ct0.bq1 (fun b=>τ h b) fun b=>hv h b (by omega))
    exact OMA.B8.M4 fun b=>ih (b :: h) (by simp;omega)
 exact key J [] (by simp)
lemma bo1 (s:cs8):value ⟨s.cs7,0,0⟩≤ value s:=by
 have h:=ct0.bu8 ⟨s.cs7,0,0⟩ s.x s.y
 rw [ct0.al8 (s:=⟨s.cs7,0,0⟩) (by simp [cs8.lead])] at h
 simpa using h
def R9 (S:Finset ℕ):Plan:=fun h b =>
 if b then el S (S.card-1-h.count true) else el S (h.count false)
lemma aj5 (h:A8):h.count true+h.count false=h.length:=by
 induction h with
 | nil=>rfl
 | cons b h ih=>cases b <;> simp <;> omega
lemma cm9 (h:A8):Z h=h.count true-h.count false:=by
 induction h with
 | nil=>simp [Z]
 | cons b h ih=>rw [aq9,ih];cases b <;> simp [sg] <;> ring
lemma az2 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  (S9 (R9 s.cs7) s h).cs7 =
   (Finset.Ico (h.count false) (s.cs7.card-h.count true)).image (el s.cs7)
 | [],_=>by simp [S9,au4]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=aj5 h
   rw [S9,S5,az2 s h (by omega)]
   ext i
   simp only [A87,C18,B65]
   cases b
   ·simp only [R9,A39,if_false,B46,ne_eq,
     B70,B44]
    constructor
    ·rintro ⟨h1,j,hj,rfl⟩
     have:j≠ h.count false:=fun h'=>h1 (by rw [h'])
     exact ⟨j,by omega,rfl⟩
    ·rintro ⟨j,hj,rfl⟩
     refine ⟨fun h'=>?_,j,by omega,rfl⟩
     have:=am7 (by omega) (by omega) h'
     omega
   ·simp only [R9,if_true,B46,ne_eq,reduceCtorEq,
     B70,B44]
    constructor
    ·rintro ⟨h1,j,hj,rfl⟩
     have:j≠ s.cs7.card-1-h.count true:=fun h'=>h1 (by rw [h'])
     exact ⟨j,by omega,rfl⟩
    ·rintro ⟨j,hj,rfl⟩
     refine ⟨fun h'=>?_,j,by omega,rfl⟩
     have:=am7 (by omega) (by omega) h'
     omega
lemma bz3 (s:cs8) (h:A8) (b:Bool) (hl:h.length < s.cs7.card) :
  R9 s.cs7 h b∈(S9 (R9 s.cs7) s h).cs7:=by
 have hc:=aj5 h
 rw [az2 s h hl.le]
 refine Finset.mem_image.mpr ?_
 cases b
 ·exact ⟨h.count false,Finset.mem_Ico.mpr (by omega),by simp [R9]⟩
 ·exact ⟨s.cs7.card-1-h.count true,Finset.mem_Ico.mpr (by omega),by simp [R9]⟩
lemma bm2 (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  ((S9 (R9 s.cs7) s h).lead:ℝ)=s.lead +
   ∑ j∈ Finset.Ico (s.cs7.card-h.count true) s.cs7.card,(el s.cs7 j:ℝ) -
   ∑ j∈ Finset.range (h.count false),(el s.cs7 j:ℝ)
 | [],_=>by simp [S9]
 | b :: h,hl=>by
   simp only [A02] at hl
   have hc:=aj5 h
   rw [S9,ct0.U8,bm2 s h (by omega)]
   cases b
   ·simp only [R9,A39,if_false,B46,ne_eq,
     B70,B44,B03,sg]
    ring
   ·simp only [R9,if_true,B46,ne_eq,reduceCtorEq,
     B70,B44,sg]
    rw [Finset.sum_eq_sum_Ico_succ_bot (a:=s.cs7.card-(h.count true+1)) (by omega),
     show s.cs7.card-(h.count true+1)+1=s.cs7.card-h.count true by omega,
     show s.cs7.card-(h.count true+1)=s.cs7.card-1-h.count true by omega]
    ring
lemma bz0 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) (h:A8)
    (hl:h.length=s.cs7.card) :
    (s.lead:ℝ)+ct9 s+(med s.cs7*Z h+((-1/2)*Z h^2+(-ct4 n s) * |Z h|)) ≤
      ((S9 (R9 s.cs7) s h).lead:ℝ):=by
  have hc:=aj5 h
  have ht:=V9 hS
  have hdev:∀ j < s.cs7.card,2 * |(el s.cs7 j:ℝ)-med s.cs7| ≤
      |2*(j:ℝ)+1-s.cs7.card| + 2*ct4 n s:=fun j hj=>aw3 hS hj
  rw [bm2 s h hl.le,ct9,cp1]
  set r:=s.cs7.card with hr0
  set k:=h.count false
  have hk:k≤ r:=by omega
  rw [show r-h.count true=k by omega]
  have hZ:Z h=r-2*k:=by
    rw [cm9]
    have:(h.count true:ℝ)+k=r:=by exact_mod_cast hc.trans hl
    linarith
  set m:=med s.cs7
  set t:=ct4 n s
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : ∑ j∈ Finset.range k,(|(el s.cs7 j:ℝ)-m| + ((el s.cs7 j:ℝ)-m)) ≤
      ((k-(r+1)/2:ℕ):ℝ)*(|Z h| + 2*t):=by
    calc _≤ ∑ j∈ Finset.range k,(if r≤2*j then |Z h| + 2*t else 0):=by
          refine A68 fun j hj=>?_
          rw [A36] at hj
          split_ifs with hr
          · have:=hdev j (by omega)
            have hlt:m < el s.cs7 j:=ax0 (by omega) hr
            rw [A75 (by linarith:0<(el s.cs7 j:ℝ)-m)] at this ⊢
            refine (by linarith:_ ≤ |2*(j:ℝ)+1-r| + 2*t).trans ?_
            have c1:(r:ℝ)≤2*j:=by exact_mod_cast hr
            have c2:(j:ℝ)+1≤ k:=by exact_mod_cast hj
            rw [A34 (by linarith),hZ]
            linarith [B64 ((r:ℝ)-2*k)]
          · have:(el s.cs7 j:ℝ)≤ m:=by
              rcases C19 (2*j+1) r with h' | h'
              · exact (ax5 (by omega)).le
              · exact (bg3 (by omega)).le
            rw [B12 (by linarith)];linarith
      _ = _:=by
          rw [← B71,B00,B32]
          congr 2
          rw [← B59];congr 1;ext j;simp;omega
  have h2 : ∑ j∈ Finset.Ico k r,(|(el s.cs7 j:ℝ)-m| - ((el s.cs7 j:ℝ)-m)) ≤
      ((r/2-k:ℕ):ℝ)*(|Z h| + 2*t):=by
    calc _≤ ∑ j∈ Finset.Ico k r,(if 2*j+2≤ r then |Z h| + 2*t else 0):=by
          refine A68 fun j hj=>?_
          rw [B65] at hj
          split_ifs with hr
          · have:=hdev j (by omega)
            have hlt:(el s.cs7 j:ℝ) < m:=ax5 hr
            rw [B37 (by linarith:(el s.cs7 j:ℝ)-m<0)] at this ⊢
            refine (by linarith:_ ≤ |2*(j:ℝ)+1-r| + 2*t).trans ?_
            have c1:2*(j:ℝ)+2≤ r:=by exact_mod_cast hr
            have c2:(k:ℝ)≤ j:=by exact_mod_cast hj.1
            rw [B12 (by linarith),hZ]
            linarith [A30 ((r:ℝ)-2*k)]
          · have:m≤(el s.cs7 j:ℝ):=by
              rcases C19 (2*j) r with h' | h'
              · exact (bg3 (by omega)).ge
              · exact (ax0 hj.2 h').le
            rw [A34 (by linarith)];linarith
      _ = _:=by
          rw [← B71,B00,B32]
          congr 2
          rw [← B59];congr 1;ext j;simp;omega
  have h3:2*(((k-(r+1)/2:ℕ):ℝ)+((r/2-k:ℕ):ℝ)) ≤ |Z h| := by
    rw [hZ]
    rcases Nat.le_total (2*k) r with h' | h'
    · have:((2*((k-(r+1)/2)+(r/2-k))+2*k:ℕ):ℝ)≤(r:ℕ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at this
      linarith [A30 ((r:ℝ)-2*k)]
    · have:((2*((k-(r+1)/2)+(r/2-k))+r:ℕ):ℝ)≤((2*k:ℕ):ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at this
      linarith [B64 ((r:ℝ)-2*k)]
  have h4:=A01 h3 (by positivity:0 ≤ |Z h| + 2*t)
  simp only [A96,A81,B00,A64,
    B59,B32,A43 hk] at h1 h2
  have h5 : |Z h| * |Z h| = Z h^2:=by rw [← sq,sq_abs]
  have h6:m*Z h=m*r-2*(m*k):=by rw [hZ];ring
  rw [h6]
  nlinarith
lemma bh7 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  (s.lead:ℝ)+ct9 s-√n*(ct4 n s+√n)≤ value s:=by
 have ht:=V9 hS
 have hn:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast card_le hS
 have hsq:√(n:ℝ)^2=n:=A78 (A04 _)
 have h1:=bi7 (R9 s.cs7) s s.cs7.card fun h b hl=>bz3 s h b hl
 have h2:ex s.cs7.card (fun h=>(s.lead:ℝ)+ct9 s +
   (med s.cs7*Z h+((-1/2)*Z h^2+(-ct4 n s) * |Z h|))) ≤
   ex s.cs7.card (fun h=>value (S9 (R9 s.cs7) s h)):=by
  refine C5 _ _ fun h hl=>?_
  have hl':h.length=s.cs7.card:=by simpa using hl
  refine (bz0 hS h hl').trans ?_
  rw [ct0.bl9]
  ·exact A30 _
  ·have:=aj5 h
   rw [az2 s h hl'.le,B97,Finset.image_eq_empty,Finset.Ico_eq_empty_iff]
   omega
 have h3:=bn5 s.cs7.card (A66 (n:ℝ)) (by rw [hsq];exact hn)
 unfold ex at h1 h2 h3
 simp only [C9,O9,bi2,ba0,OMA.B8.C8] at h2
 have h0:Z []=0:=by simp [Z]
 rw [h0] at h2
 nlinarith [A00 h3 ht,A66 (n:ℝ)]
lemma lock {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  |(s.lead:ℝ)| + ct9 s-√n*(ct4 n s+√n)≤ value s:=by
 rcases A52 0 (s.lead:ℝ) with h | h
 ·rw [A34 h];exact bh7 hS
 ·have:=bh7 (s:=ct0.cu0 s) (n:=n) hS
  rw [ct0.bp6,ct0.bb4,Int.cast_neg] at this
  rw [B12 h]
  exact this
lemma bb7 (s:cs8):(s.lead:ℝ)*q1 s = |(s.lead:ℝ)| * |q1 s| := by
 rw [← C14,A34]
 by_cases h0:s.lead=0
 ·simp [h0]
 ·rcases A52 0 (s.lead:ℝ) with h | h
  ·have:=am1 s true (by simpa [sg] using h) h0
   exact A13 h (by simpa [sg] using this)
  ·have:=am1 s false (by simpa [sg] using h) h0
   exact B88 h (by simpa [sg] using this)
lemma cb5 {n:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) :
  med s.cs7*bal s≤ n * |bal s| := by
 rcases B01 s.cs7.card with h | h
 ·simp [bal,Finset.card_eq_zero.mp h]
 ·have h1:=(ac8 hS h).2
  have h2:(1:ℝ)≤ s.cs7.card:=by exact_mod_cast h
  have h3:=X8 s.cs7
  calc med s.cs7*bal s≤ med s.cs7 * |bal s| := A00 (A30 _) h3
   _≤ _:=A01 (by linarith) (A29 _)
lemma as8 (s:cs8):0≤ Lam s:=by
 rw [bs7,ct9,← A81]
 refine B10 fun i _=>?_
 have h1:=A30 (((i:ℝ)-med s.cs7)*rho i s)
 rw [C14] at h1
 nlinarith [A29 ((i:ℝ)-med s.cs7),ct0.at0 i s]
lemma cm6 {N w:ℝ} (hN1:1≤ N) (hw1:1≤ w)
  (h:(w^2-1)^2/4-(w^2-1)≤ N^3*(2*w)+2*N^4):w≤4*N:=by
 by_contra hc
 push Not at hc
 have e:(w^2-1)^2/4-(w^2-1)=w^4/4-3/2*w^2+5/4:=by ring
 rw [e] at h
 have hw0:0 < w:=by linarith
 have hNw:N≤ w/4:=by linarith
 have a1:N^3≤(w/4)^3:=A73 (by linarith) hNw 3
 have a2:N^4≤(w/4)^4:=A73 (by linarith) hNw 4
 have a3:16*w^2≤ w^4:=by
  have h16:16≤ w^2:=by nlinarith
  have:=A01 h16 (A35 w)
  linarith [show w^2*w^2=w^4 by ring]
 have a4:N^3*w≤(w/4)^3*w:=A01 a1 hw0.le
 have e3:(w/4)^3*w=w^4/64:=by ring
 have e4:(w/4)^4=w^4/256:=by ring
 rw [e3] at a4
 rw [e4] at a2
 linarith [B63 hw0 4]
lemma cf3 (hp:at4) (hr:aq0):au0:=by
 refine ⟨36,fun n s hn hS ht=>?_⟩
 have hn0:(0:ℝ)≤ n:=A04 _
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have hnp:(0:ℝ) < n:=by linarith
 obtain ⟨N,hN⟩:∃ N,N=(n:ℝ)^(1/3:ℝ):=⟨_,rfl⟩
 have hN1:1≤ N:=hN ▸ A49 hn1 (by norm_num)
 have e4:(n:ℝ)^(4/3:ℝ)=N^4:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have e2:(n:ℝ)^(2/3:ℝ)=N^2:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have e3:(n:ℝ)=N^3:=by
  rw [hN,← A16,← A25 hn0];norm_num
 have ht':√n*ct4 n s≤ N^4:=by
  rw [← e4]
  refine (A00 ht (A66 _)).trans_eq ?_
  rw [A63,← A21 hnp];norm_num
 have hsq:√(n:ℝ)*√n=N^3:=by rw [Real.mul_self_sqrt hn0];exact e3
 rw [e4,e2,← hN]
 have hL:=lock hS
 have hV:=V5 hp s
 rw [bb7] at hV
 have hm:=cb5 hS
 have hLam:=ay2 hr s
 have hLam0:=as8 s
 have hU:=az3 s
 have hB:=bm6 hr s
 have hq:=O5 s
 have hd:=A29 (s.lead:ℝ)
 have hdq:=A13 hd (by linarith:0≤1 - |q1 s|)
 set w:=√(1+U1 s) with hw
 have hw2:w^2=1+U1 s:=A78 (by linarith)
 have hw1:1≤ w:=Real.one_le_sqrt.mpr (by linarith)
 have hB2 : |bal s| ≤ 2*w:=by
  refine hB.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have h1:ent (q1 s)≤1 :=
   Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
  have h2:=ah0 hq
  nlinarith
 have h34:N^3≤ N^4:=A40 hN1 (by norm_num)
 have hmain:Lam s + |(s.lead:ℝ)| * (1 - |q1 s|)≤ N^3*(2*w)+2*N^4:=by
  have h1:(n:ℝ) * |bal s| ≤ N^3*(2*w):=by
   rw [e3];exact A00 hB2 (by positivity)
  have h2:√(n:ℝ)*(ct4 n s+√n)=√n*ct4 n s+√n*√n:=by ring
  rw [h2] at hL
  linarith
 have hwN:w≤4*N:=by
  refine cm6 hN1 hw1 ?_
  have hUe:U1 s=w^2-1:=by linarith
  rw [hUe] at hLam
  linarith
 have hmain':Lam s + |(s.lead:ℝ)| * (1 - |q1 s|)≤10*N^4:=by
  have:=A00 hwN (by positivity:0≤ N^3)
  have e:N^3*(4*N)=4*N^4:=by ring
  linarith
 have hN4:1≤ N^4:=A27 hN1
 have hdb : |(s.lead:ℝ)| * (1 - |q1 s|)≤10*N^4:=by linarith
 refine ⟨by linarith,by nlinarith,by linarith,by linarith,fun hbig=>?_⟩
 have hdpos:0 < |(s.lead:ℝ)| := by linarith
 have hqh:1/2 ≤ |q1 s| := by
  by_contra hc
  push Not at hc
  nlinarith
 have hdq':=bb7 s
 rcases lt_or_gt_of_ne (abs_pos.mp hdpos) with h | h
 ·rw [A98 h]
  rw [B37 h] at hdq'
  have:=mul_left_cancel₀ h.ne (by linarith:(s.lead:ℝ)*q1 s=s.lead*-|q1 s|)
  linarith
 ·rw [A99 h]
  rw [A75 h] at hdq'
  have:=mul_left_cancel₀ h.ne' hdq'
  linarith
def Y9 (r k u:ℕ):ℕ:=if u < k then r/2-1-u else (r+1)/2+(u-k)
def F6 (S:Finset ℕ) (k u:ℕ):ℕ:=el S (Y9 S.card k u)
section Wait
variable {S:Finset ℕ} {k:ℕ} (hk:2*k≤ S.card)
include hk
lemma ag1 {u:ℕ} (hu:u < k+k):Y9 S.card k u < S.card:=by
 unfold Y9;split_ifs <;> omega
lemma br4:Set.InjOn (F6 S k) (Finset.range (k+k)):=by
 intro u hu v hv h
 simp only [Finset.coe_range,Set.mem_Iio] at hu hv
 have:=am7 (ag1 hk hu) (ag1 hk hv) h
 unfold Y9 at this
 split_ifs at this <;> omega
lemma ci0 {n:ℕ} (hS:S⊆ Finset.Icc 1 n) {u:ℕ} (hu:u < k+k) :
  |(F6 S k u:ℝ)-med S| ≤ ((k+k:ℕ):ℝ)+((n:ℝ)-S.card):=by
 have h:=aw3 hS (ag1 hk hu)
 have h2 : |2*(Y9 S.card k u:ℝ)+1-S.card| ≤ 2*((k+k:ℕ):ℝ):=by
  have a1:((2*Y9 S.card k u+1:ℕ):ℝ)≤((S.card+2*(k+k):ℕ):ℝ):=by
   refine Nat.cast_le.mpr ?_
   unfold Y9;split_ifs <;> omega
  have a2:(S.card:ℝ)≤((2*Y9 S.card k u+1+2*(k+k):ℕ):ℝ):=by
   refine Nat.cast_le.mpr ?_
   unfold Y9;split_ifs <;> omega
  push_cast at a1 a2 ⊢
  rw [A44];constructor <;> linarith
 unfold F6
 linarith
lemma ce3 :
  ∑ u∈ Finset.range (k+k),Real.sign ((F6 S k u:ℝ)-med S)=0:=by
 rw [Finset.sum_range_add]
 have h1:∀ u∈ Finset.range k,Real.sign ((F6 S k u:ℝ)-med S)=-1:=fun u hu=>by
  rw [A36] at hu
  have:(F6 S k u:ℝ) < med S:=ax5 (by unfold Y9;rw [A09 hu];omega)
  exact A98 (by linarith)
 have h2:∀ u∈ Finset.range k,Real.sign ((F6 S k (k+u):ℝ)-med S)=1 :=
  fun u hu=>by
   rw [A36] at hu
   have:med S<(F6 S k (k+u):ℝ) :=
    ax0 (ag1 hk (by omega)) (by unfold Y9;rw [A08 (by omega)];omega)
   exact A99 (by linarith)
 rw [A42 rfl h1,A42 rfl h2];simp
end Wait
lemma ax2 (s:cs8) (k:ℕ):∀ h:A8,
  (S9 (fun h _=>F6 s.cs7 k h.length) s h).cs7 =
   s.cs7 \ (Finset.range h.length).image (F6 s.cs7 k)
 | []=>by simp [S9]
 | b :: h=>by
   rw [S9,S5,ax2 s k h]
   ext i
   simp only [A87,C21,A02,Finset.range_add_one,
    Finset.image_insert,Finset.mem_insert]
   tauto
lemma bm0 {s:cs8} (h0:s.lead=0) {k:ℕ} {D:ℝ}
  (hD:∀ u < k+k,|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤ D):∀ h:A8,
  h.length≤ k+k →
  |((S9 (fun h _=>F6 s.cs7 k h.length) s h).lead:ℝ)-med s.cs7*Z h| ≤
   h.length*D
 | [],_=>by simp [S9,h0,Z]
 | b :: h,hl=>by
   simp only [A02] at hl
   have ih:=bm0 h0 hD h (by omega)
   have h1:=hD h.length (by omega)
   rw [S9,ct0.U8,aq9]
   have h2 : |sg b*((F6 s.cs7 k h.length:ℝ)-med s.cs7)| ≤ D:=by
    rwa [ct0.P9]
   have h3:=B62 (((S9 (fun h _=>F6 s.cs7 k h.length) s h).lead:ℝ) -
    med s.cs7*Z h) (sg b*((F6 s.cs7 k h.length:ℝ)-med s.cs7))
   push_cast [A02]
   refine (A61 ?_).trans (h3.trans (by linarith))
   congr 1;ring
lemma ci6 {n k:ℕ} {s:cs8} (hS:s.cs7⊆ Finset.Icc 1 n) (h0:s.lead=0)
  (hk:2*k≤ s.cs7.card) :
  ct9 s+med s.cs7*(13/32*√((k+k:ℕ):ℝ)) -
   2*(((k+k:ℕ):ℝ)*(((k+k:ℕ):ℝ)+ct4 n s)) -
   √n*(((k+k:ℕ):ℝ)+ct4 n s+√n)≤ value s:=by
 set D:=((k+k:ℕ):ℝ)+ct4 n s with hDdef
 have hD:∀ u < k+k,|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤ D :=
  fun u hu=>ci0 hk hS hu
 have hinj:=br4 hk
 have hmem:∀ u < k+k,F6 s.cs7 k u∈ s.cs7:=fun u hu=>ar2 (ag1 hk hu)
 have h1:=bi7 (fun h _=>F6 s.cs7 k h.length) s (k+k)
  fun h _ hl=>by
   rw [ax2,C21]
   refine ⟨hmem _ hl,fun hc=>?_⟩
   obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hc
   rw [A36] at hu
   have:=hinj (by simp;omega) (by simp;omega) he
   omega
 have hsub:(Finset.range (k+k)).image (F6 s.cs7 k)⊆ s.cs7:=fun i hi=>by
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hi
  exact hmem u (Finset.mem_range.mp hu)
 have h2:ex (k+k) (fun h=>(ct9 s-2*(((k+k:ℕ):ℝ)*D)-√n*(D+√n)) +
   med s.cs7 * |Z h|) ≤
   ex (k+k) (fun h=>value (S9 (fun h _=>F6 s.cs7 k h.length) s h)):=by
  refine C5 _ _ fun h hl=>?_
  have hl':h.length=k+k:=by simpa using hl
  set s':=S9 (fun h _=>F6 s.cs7 k h.length) s h with hs'
  have hh:s'.cs7=s.cs7 \ (Finset.range (k+k)).image (F6 s.cs7 k):=by
   rw [hs',ax2,hl']
  have hS':s'.cs7⊆ Finset.Icc 1 n:=by
   rw [hh];exact Finset.sdiff_subset.trans hS
  have hcard:s'.cs7.card+(k+k)=s.cs7.card:=by
   have e:=B25 hsub
   rw [B22 hinj,A64] at e
   rw [hh];exact e
  have hmiss:ct4 n s'=D:=by
   have:(s'.cs7.card:ℝ)+((k+k:ℕ):ℝ)=s.cs7.card:=by exact_mod_cast hcard
   rw [hDdef];unfold ct4;linarith
  have hL:=lock hS'
  rw [hmiss] at hL
  have hlead:=bm0 h0 hD h hl'.le
  rw [hl'] at hlead
  have hsplit:∀ f:ℕ→ ℝ,∑ i∈ s'.cs7,f i+∑ u∈ Finset.range (k+k),
    f (F6 s.cs7 k u)=∑ i∈ s.cs7,f i:=fun f=>by
   rw [← Finset.sum_sdiff hsub,hh,C17 hinj]
  have hsgn:∑ i∈ s'.cs7,Real.sign ((i:ℝ)-med s.cs7)=0:=by
   have e1:=hsplit fun i=>Real.sign ((i:ℝ)-med s.cs7)
   have e2:=ce3 hk
   rw [sign_sum s.cs7] at e1
   linarith
  have hsp:=bu6 s'.cs7 (med s.cs7) (med s'.cs7) hsgn
  have e1:=hsplit fun i => |(i:ℝ)-med s.cs7|
  have e2:∑ u∈ Finset.range (k+k),|(F6 s.cs7 k u:ℝ)-med s.cs7| ≤
    ((k+k:ℕ):ℝ)*D:=by
   have:=Finset.sum_le_card_nsmul (Finset.range (k+k))
    (fun u => |(F6 s.cs7 k u:ℝ)-med s.cs7|) D
    fun u hu=>hD u (Finset.mem_range.mp hu)
   rwa [A64,B32] at this
  have e3:med s.cs7 * |Z h| ≤ |(s'.lead:ℝ)| + ((k+k:ℕ):ℝ)*D:=by
   have a1:med s.cs7 * |Z h| = |med s.cs7*Z h| := by
    rw [C14,A34 (X8 _)]
   have a2:=abs_sub_abs_le_abs_sub (med s.cs7*Z h) (s'.lead:ℝ)
   rw [abs_sub_comm] at a2
   rw [a1];linarith
  unfold ct9 at hL ⊢
  linarith
 have h3:=A00 (bo0 (k+k)) (X8 s.cs7)
 unfold ex at h1 h2 h3
 rw [C9,O9,OMA.B8.C8] at h2
 linarith
end Value
lemma am2:cb0:=Value.am2
lemma cg9:bd8:=Value.cd8 ct0.edge ct0.payoff ct0.be8
lemma cq8:bd9:=Value.bm6 ct0.be8
lemma cq0:bd4:=by
 refine ⟨2,1/8,by norm_num,fun n J s hS ht hJ hJn=>?_⟩
 obtain ⟨k,rfl⟩:=hJ
 have hn0:(0:ℝ)≤ n:=A04 _
 have ht0:=Value.V9 hS
 have hk:2*k≤ s.cs7.card:=by
  have:((2*k:ℕ):ℝ)≤ s.cs7.card:=by
   unfold ct4 at ht;push_cast at hJn ⊢;linarith
  exact_mod_cast this
 have h:=(Value.ci6 (s:=⟨s.cs7,0,0⟩) hS (by simp [cs8.lead]) hk).trans
  (Value.bo1 s)
 have e1:ct9 ⟨s.cs7,0,0⟩=ct9 s:=rfl
 have e2:ct4 n ⟨s.cs7,0,0⟩=ct4 n s:=rfl
 rw [e1,e2] at h
 simp only at h
 have hm:3/8*(n:ℝ)≤ med s.cs7:=by
  rcases B01 s.cs7.card with h' | h'
  ·have:(n:ℝ)≤0:=by unfold ct4 at ht;rw [h'] at ht;push_cast at ht;linarith
   linarith [Value.X8 s.cs7]
  ·have:=(Value.ac8 hS h').1
   unfold ct4 at ht;linarith
 have hJ0:=A66 ((k+k:ℕ):ℝ)
 have h4:=A01 hm hJ0
 have h5:0≤(n:ℝ)*√((k+k:ℕ):ℝ):=by positivity
 have h6:0≤ √(n:ℝ)*(((k+k:ℕ):ℝ)+ct4 n s+√n):=by positivity
 nlinarith
lemma bh8:au0:=Value.cf3 ct0.payoff ct0.be8
end TwoBasket
end

/- Part: ae2 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
namespace ae2
structure by4 (n:ℕ) (b:ℝ):Prop where
 one:1≤ b
 n1:(n:ℝ)=b^6
 sq:√(n:ℝ)=b^3
 p13:(n:ℝ)^(1/3:ℝ)=b^2
 p23:(n:ℝ)^(2/3:ℝ)=b^4
 p43:(n:ℝ)^(4/3:ℝ)=b^8
 p56:(n:ℝ)^(5/6:ℝ)=b^5
 m13:(n:ℝ)^(-(1/3):ℝ)=(b^2)⁻¹
lemma aq4 (B:ℝ):∃ N:ℕ,∀ n≥ N,∃ b:ℝ,B≤ b∧ by4 n b:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/6:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 obtain ⟨N,hN⟩:=A92.1 (h.eventually_ge_atTop (max B 1))
 refine ⟨N,fun n hn=>⟨(n:ℝ)^(1/6:ℝ),(A07 _ _).trans (hN n hn),?_⟩⟩
 have h0:(0:ℝ)≤ n:=A04 n
 have key:∀ k:ℕ,((n:ℝ)^(1/6:ℝ))^k=(n:ℝ)^((k:ℝ)/6):=fun k=>by
  rw [← A16,← A25 h0];congr 1;ring
 refine ⟨(A03 _ _).trans (hN n hn),?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [key];norm_num
 ·rw [key,A63];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key];norm_num
 ·rw [key,A51 h0];norm_num
lemma cm0 (q:ℝ):ent |q| = ent q:=by
 rcases abs_choice q with h | h <;> rw [h]
 unfold ent
 rw [← B67];congr 1;ring
lemma ah0 {q:ℝ} (hq : |q| ≤ 1):0≤ ent q:=by
 have:=A44.1 hq
 exact Real.binEntropy_nonneg (by linarith) (by linarith)
lemma co8 {c:ℝ} (hc:0 < c):∃ η:ℝ,0 < η∧ η≤1/2 ∧
  ∀ q:ℝ,|q| ≤ 1→ c≤ ent q → |q| ≤ 1-η:=by
 have h:=Real.binEntropy_continuous.continuousAt (x:=0)
 obtain ⟨δ,hδ,H⟩:=Metric.continuousAt_iff.1 h c hc
 refine ⟨min δ (1/2),lt_min hδ (by norm_num),A69 _ _,fun q hq hcq=>?_⟩
 by_contra hlt
 have h1:=A80 δ (1/2)
 have:=@H ((1 - |q|)/2) (by
  rw [Real.dist_eq,sub_zero,A34 (by linarith)];linarith)
 rw [Real.binEntropy_zero,Real.dist_eq,sub_zero,← B67] at this
 rw [← cm0] at hcq
 have e:1-(1 - |q|)/2=(1 + |q|)/2:=by ring
 rw [e] at this
 have h2:=(A30 _).trans_lt this
 unfold ent at hcq
 linarith
lemma ap1 (i:ℕ) (s:cs8) (x:ℝ):0≤1-Real.sign x*rho i s:=by
 have:=A44.1 (ct0.at0 i s)
 rcases C03 x with h | h | h <;> rw [h] <;> linarith
lemma as8 (s:cs8):0≤ Lam s :=
 B10 fun _ _=>A13 (A29 _) (ap1 _ _ _)
lemma X8 (S:Finset ℕ):0≤ med S:=by unfold med;positivity
lemma waiting (hD:bd4) (κ:ℝ) (hκ:0 < κ):∃ k:ℝ,0 < k∧ ∃ B:ℝ,
  ∀ (n:ℕ) (b:ℝ) (s:cs8),by4 n b→ B≤ b→ s.cs7⊆ Finset.Icc 1 n →
   ct4 n s≤ κ*b^4→ ct9 s+k*b^8≤ value s:=by
 obtain ⟨C₀,γ,hγ,H⟩:=hD
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 set e:ℝ:=min 1 (γ/(8*C*(1+κ))) with he
 have hd:0<8*C*(1+κ):=by positivity
 have he0:0 < e:=lt_min B50 (by positivity)
 have he1:e≤1:=A80 _ _
 have he2:e*(8*C*(1+κ))≤ γ:=(A18 hd).1 (A69 _ _)
 refine ⟨γ*e/4,by positivity,
  max (2/e) (max (4*(κ+1)) (8*C*(κ+2)/(γ*e))),fun n b s p hb hs ht=>?_⟩
 have hb1:=p.one
 have b0:0 < b:=by linarith
 have h1:2≤ b*e:=(A17 he0).1 ((A07 _ _).trans hb)
 have h2:4*(κ+1)≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have h3:8*C*(κ+2)≤ b*(γ*e) :=
  (A17 (by positivity)).1 (((A03 _ _).trans (A03 _ _)).trans hb)
 have hbb:b≤ b^2:=by nlinarith
 have hb4:0 < b^4:=by positivity
 have hx:4≤ e^2*b^4:=by
  have:4≤(b*e)^2:=by nlinarith
  have h':(b*e)^2≤ e^2*b^4:=by
   have:b^2≤ b^4:=A40 hb1 (by norm_num)
   nlinarith [A35 e]
  linarith
 set k:ℕ:=⌊e^2*b^4/2⌋₊
 have hk1:(k:ℝ)≤ e^2*b^4/2:=B21 (by positivity)
 have hk2:e^2*b^4/2 < k+1:=A77 _
 have hJ1:((2*k:ℕ):ℝ)≤ e^2*b^4:=by push_cast;linarith
 have hJ2:(e*b^2/2)^2≤((2*k:ℕ):ℝ):=by push_cast;nlinarith
 have hJ3:((2*k:ℕ):ℝ)≤ b^4:=hJ1.trans (by nlinarith [pow_le_one₀ he0.le he1 (n:=2)])
 have hsq:e*b^2/2≤ √((2*k:ℕ):ℝ):=A62 hJ2
 have h64:b^4*(4*(κ+1))≤ b^6:=by
  have:b^4*(4*(κ+1))≤ b^4*b^2:=by gcongr;linarith
  calc _≤ _:=this
   _=b^6:=by ring
 have hV:=H n (2*k) s hs (by rw [p.n1];nlinarith) ⟨k,by ring⟩ (by rw [p.n1];nlinarith)
 rw [p.sq,p.n1] at hV
 set J:ℝ:=((2*k:ℕ):ℝ)
 set t:=ct4 n s
 have hJ0:0≤ J:=A04 _
 have ht0:0≤ t:=by
  have:=A47 hs
  rw [A86,A88] at this
  have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
  simp only [t,ct4];linarith
 have g1:γ*b^6*(e*b^2/2)≤ γ*b^6*√J:=by gcongr
 have g2:C₀*J*(J+t)≤ γ*e/8*b^8:=by
  calc C₀*J*(J+t)≤ C*(e^2*b^4)*(b^4+κ*b^4):=by gcongr
   _=e*(8*C*(1+κ))*(e*b^8/8):=by ring
   _≤ γ*(e*b^8/8):=by gcongr
   _=_:=by ring
 have g3:C₀*b^3*(J+t+b^3)≤ γ*e/8*b^8:=by
  have h34:b^3≤ b^4:=A40 hb1 (by norm_num)
  calc C₀*b^3*(J+t+b^3)≤ C*b^3*(b^4+κ*b^4+b^4):=by gcongr
   _=8*C*(κ+2)*(b^7/8):=by ring
   _≤ b*(γ*e)*(b^7/8):=by gcongr
   _=_:=by ring
 have:γ*b^6*(e*b^2/2)=γ*e/2*b^8:=by ring
 linarith
lemma V9 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n):0≤ ct4 n s:=by
 have:=A47 hs
 rw [A86,A88] at this
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
 unfold ct4;linarith
lemma ck5 (hM:cb0) (hA:bd8) (hB:bd9) (hD:bd4) (hE:au0)
  (κ:ℝ) (hκ:0 < κ):∃ k₁ η B:ℝ,0 < k₁∧0 < η∧ η≤1/2 ∧
  ∀ (n:ℕ) (b:ℝ) (s:cs8),by4 n b→ B≤ b→ s.cs7⊆ Finset.Icc 1 n →
   ct4 n s≤ κ*b^4 → |(s.lead:ℝ)| ≤ 2*k₁*b^8 → |q1 s| ≤ 1-η:=by
 obtain ⟨k,hk,B,hW⟩:=waiting hD κ hκ
 obtain ⟨C₀,hE⟩:=hE
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 obtain ⟨η,h0,h1,hη⟩:=co8 (c:=k^2/(16*(C+1))) (by positivity)
 refine ⟨k/8,η,max B (max (4/k) (max (κ+1) 2)),by positivity,h0,h1,
  fun n b s p hb hs ht hl=>hη _ (ct0.O5 s) ?_⟩
 have hb1:=p.one
 have b0:0 < b:=by linarith
 have b1:4≤ b*k:=(A17 hk).1 (((A07 _ _).trans (A03 _ _)).trans hb)
 have b2:κ+1≤ b :=
  (((A07 _ _).trans (A03 _ _)).trans (A03 _ _)).trans hb
 have hbn:(1:ℝ)≤ n:=by rw [p.n1];exact A27 hb1
 have hn:1≤ n:=by exact_mod_cast hbn
 have h45:κ*b^4≤ b^5:=by
  calc κ*b^4≤ b*b^4:=by gcongr;linarith
   _=b^5:=by ring
 have h56:b^5+1≤ b^6:=by
  have b3:2≤ b :=
   (((A03 _ _).trans (A03 _ _)).trans (A03 _ _)).trans hb
  have:1≤ b^5:=A27 hb1
  calc b^5+1≤ b^5*2:=by linarith
   _≤ b^5*b:=by gcongr
   _=b^6:=by ring
 have hne:s.cs7.Nonempty:=by
  rw [← B08]
  have:(0:ℝ) < s.cs7.card:=by
   unfold ct4 at ht;rw [p.n1] at ht;linarith
  exact_mod_cast this
 have hmed:med s.cs7≤ b^6:=by
  have:=(A44.1 ((hM n s hs).2 hne)).2
  rw [p.n1] at this;linarith
 have hV:=hW n b s p ((A07 _ _).trans hb) hs ht
 obtain ⟨a1,a2,-⟩:=hA s
 have hLam:-1≤ Lam s:=by linarith [as8 s]
 have hdq:(s.lead:ℝ)*q1 s≤2*(k/8)*b^8:=by
  calc (s.lead:ℝ)*q1 s ≤ |(s.lead:ℝ)*q1 s| := A30 _
   _ = |(s.lead:ℝ)| * |q1 s| := C14 _ _
   _ ≤ |(s.lead:ℝ)| * 1:=by gcongr;exact ct0.O5 s
   _≤ _:=by linarith
 have hkb:4≤ k*b^8:=by
  calc 4≤ b*k:=b1
   _≤ b^8*k:=by gcongr;exact B28 hb1 (by norm_num)
   _=_:=by ring
 have hmb:k/2*b^8≤ med s.cs7*bal s:=by linarith
 have hbal:k/2*b^2≤ bal s:=by
  by_contra hlt
  push Not at hlt
  have:med s.cs7*bal s < k/2*b^8:=by
   rcases A52 (bal s) 0 with h | h
   ·have:=A57 (X8 s.cs7) h
    linarith
   ·calc med s.cs7*bal s≤ b^6*bal s:=by gcongr
     _ < b^6*(k/2*b^2):=by gcongr
     _=_:=by ring
  linarith
 obtain ⟨-,hU,-⟩:=hE n s hn hs (by rw [p.p56];linarith)
 rw [p.p23] at hU
 have hpos:0 < k/2*b^2:=by positivity
 have hsq:=(Real.le_sqrt' hpos).1 (hbal.trans ((A30 _).trans (hB s)))
 have he:=ah0 (ct0.O5 s)
 have hU':1+U1 s≤(C+1)*b^4:=by
  have:1≤ b^4:=A27 hb1
  have:C₀*b^4≤ C*b^4:=by gcongr
  linarith
 have h5:(k/2*b^2)^2≤4*ent (q1 s)*((C+1)*b^4):=hsq.trans (by gcongr)
 rw [A17 (by positivity)]
 have hb4:0 < b^4:=by positivity
 refine B42 ?_ hb4
 calc k^2*b^4=4*(k/2*b^2)^2:=by ring
  _≤4*(4*ent (q1 s)*((C+1)*b^4)):=by gcongr
  _=_:=by ring
lemma bn9 {n:ℕ} {S:Finset ℕ} (hS:S⊆ Finset.Icc 1 n) {u v:ℝ} (hu:0≤ u)
  (hv:v≤ n):v-u-1-((n:ℝ)-S.card) ≤
   ((S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ):=by
 have h1:Finset.Ico (⌊u⌋₊+1) ⌈v⌉₊ ⊆
   (S.filter fun i:ℕ=>u < i∧(i:ℝ) < v) ∪ (Finset.Icc 1 n \ S):=fun i hi=>by
  rw [B65] at hi
  have i1:u < i:=(Nat.floor_lt hu).1 hi.1
  have i2:(i:ℝ) < v:=Nat.lt_ceil.1 hi.2
  have i3:i≤ n:=by exact_mod_cast (i2.le.trans hv)
  simp only [Finset.mem_union,A11,C21,A38]
  by_cases h:i∈ S
  ·exact Or.inl ⟨h,i1,i2⟩
  ·exact Or.inr ⟨⟨by omega,i3⟩,h⟩
 have h2:=(A47 h1).trans (B91 _ _)
 rw [B59,C04 hS,A86,A88] at h2
 have h3:=A47 hS
 rw [A86,A88] at h3
 have h4:⌈v⌉₊+S.card ≤
   (S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card+n+(⌊u⌋₊+1):=by omega
 have h5:((⌈v⌉₊:ℕ):ℝ)+S.card ≤
   ((S.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ)+n+(⌊u⌋₊+1):=by
  exact_mod_cast h4
 linarith [B49 v,B21 hu]
lemma ay2 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) {u v g η:ℝ} (hu:0≤ u)
    (hv:v≤ n) (hg:0≤ g) (hη:0≤ η)
    (H:∀ i∈ s.cs7,u < i→(i:ℝ) < v→ g ≤ |(i:ℝ)-med s.cs7| ∧
      η≤1-Real.sign ((i:ℝ)-med s.cs7)*rho i s) :
    η*g*(v-u-1-ct4 n s)≤ Lam s:=by
  calc η*g*(v-u-1-ct4 n s)
      ≤ η*g*((s.cs7.filter fun i:ℕ=>u < i∧(i:ℝ) < v).card:ℝ):=by
        gcongr;exact bn9 hs hu hv
    _ = ∑ i∈ s.cs7.filter (fun i:ℕ=>u < i∧(i:ℝ) < v),g*η:=by
        rw [B00,B32];ring
    _ ≤ ∑ i∈ s.cs7.filter (fun i:ℕ=>u < i∧(i:ℝ) < v),
          |(i:ℝ)-med s.cs7| * (1-Real.sign ((i:ℝ)-med s.cs7)*rho i s):=by
        refine A68 fun i hi=>?_
        rw [A11] at hi
        obtain ⟨h1,h2⟩:=H i hi.1 hi.2.1 hi.2.2
        gcongr
    _ ≤ Lam s:=B19 (B47 _ _)
        fun _ _ _=>A13 (A29 _) (ap1 _ _ _)
lemma bn0 {G D η C κ b L t:ℝ} (hη:0 < η) (hκ:0≤ κ) (hC:0≤ C) (hb:1≤ b)
  (hD:D=4*(κ+1)+8*C/η+1) (hL:L≤ C*b^8) (ht:t≤ κ*b^4)
  (h:η*(G/2)*(G/2-1-t)≤ L):G≤ D*b^4:=by
 by_contra hlt
 push Not at hlt
 have hb4:1≤ b^4:=A27 hb
 have hq:0≤8*C/η:=by positivity
 have h1:4*(κ+1)*b^4≤ D*b^4:=by gcongr;linarith
 have hD1:1≤ D:=by rw [hD];linarith
 have hG:0 < G:=by nlinarith
 have h2:G/4≤ G/2-1-t:=by nlinarith
 have h3:η*(G/2)*(G/4)≤ C*b^8 :=
  (A00 h2 (by positivity)).trans (h.trans hL)
 have h4:(D*b^4)*(D*b^4) < G*G :=
  mul_self_lt_mul_self (by positivity) hlt
 have h5:8*C < η*(D*D):=by
  have h6:8*C/η < D:=by rw [hD];linarith
  have h7:8*C < D*η:=(B77 hη).1 h6
  nlinarith
 have h8:8*C*b^8 < η*(D*D)*b^8:=by gcongr
 nlinarith [mul_lt_mul_of_pos_left h4 hη]
lemma ci4 (hE:au0) (κ:ℝ) (hκ:0 < κ):∃ B:ℝ,∀ η:ℝ,0 < η→ η≤1→ ∃ D:ℝ,
  0 < D∧ ∀ (n:ℕ) (b:ℝ) (s:cs8) (f:Bool),by4 n b→ B≤ b →
   s.cs7⊆ Finset.Icc 1 n→ s.cs7.Nonempty→ ct4 n s≤ κ*b^4 →
   (ct1 s [f]≤1-η→(ct3 s f:ℝ)-med (run s [f]).cs7≤ D*b^4) ∧
   (-(1-η)≤ ct1 s [f]→ med (run s [f]).cs7≤ n →
    med (run s [f]).cs7-ct3 s f≤ D*b^4):=by
 obtain ⟨C₀,hE⟩:=hE
 obtain ⟨C,hC,hC1⟩:∃ C:ℝ,C₀≤ C∧1≤ C:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 refine ⟨κ+1,fun η hη hη1=>⟨4*((κ+1)+1)+8*C/η+1,by positivity,
  fun n b s f p hb hs hne ht=>?_⟩⟩
 have hb1:=p.one
 have hmem:=ct0.G7 hne f
 have hhand:(run s [f]).cs7=s.cs7.erase (ct3 s f):=ct0.S5 _ _ _
 have hs':(run s [f]).cs7⊆ Finset.Icc 1 n :=
  (ct0.E9 s [f]).trans hs
 have hcn:(ct3 s f:ℝ)≤ n:=by exact_mod_cast (A38.1 (hs hmem)).2
 have hmiss:ct4 n (run s [f])≤(κ+1)*b^4:=by
  have h1:1≤ s.cs7.card:=B08.2 hne
  have:ct4 n (run s [f])=ct4 n s+1:=by
   unfold ct4;rw [hhand,A24 hmem,A43 h1];push_cast;ring
  have:1≤ b^4:=A27 hb1
  linarith
 have hLam:Lam (run s [f])≤ C*b^8:=by
  have hbn:(1:ℝ)≤ n:=by rw [p.n1];exact A27 hb1
  have h45:(κ+1)*b^4≤ b^5:=by
   calc (κ+1)*b^4≤ b*b^4:=by gcongr
    _=b^5:=by ring
  have:=(hE n _ (by exact_mod_cast hbn) hs' (by rw [p.p56];linarith)).1
  rw [p.p43] at this
  exact this.trans (by gcongr)
 set s':=run s [f]
 set c:=ct3 s f
 constructor
 ·intro hX
  rcases A52 ((c:ℝ)-med s'.cs7) 0 with h0 | h0
  ·exact h0.trans (by positivity)
  refine bn0 (L:=Lam s') (t:=ct4 n s') hη (by positivity) (by positivity) hb1 rfl
   hLam hmiss ?_
  have:=ay2 (η:=η) (g:=((c:ℝ)-med s'.cs7)/2) hs'
   (u:=med s'.cs7+((c:ℝ)-med s'.cs7)/2) (v:=c)
   (by linarith [X8 s'.cs7]) hcn (by linarith) hη.le
   fun i hi h1 h2=>by
    have hpos:0<(i:ℝ)-med s'.cs7:=by linarith
    rw [A75 hpos,A99 hpos]
    have:=(bh3 s f i (hhand ▸ hi)).1 (by exact_mod_cast h2)
    constructor <;> linarith
  convert this using 2;ring
 ·intro hX hmn
  rcases A52 (med s'.cs7-(c:ℝ)) 0 with h0 | h0
  ·exact h0.trans (by positivity)
  refine bn0 (L:=Lam s') (t:=ct4 n s') hη (by positivity) (by positivity) hb1 rfl
   hLam hmiss ?_
  have:=ay2 (η:=η) (g:=(med s'.cs7-(c:ℝ))/2) hs'
   (u:=c) (v:=med s'.cs7-(med s'.cs7-(c:ℝ))/2)
   (by positivity) (by linarith) (by linarith) hη.le
   fun i hi h1 h2=>by
    have hneg:(i:ℝ)-med s'.cs7<0:=by linarith
    rw [B37 hneg,A98 hneg]
    have:=(bh3 s f i (hhand ▸ hi)).2 (by exact_mod_cast h1)
    constructor <;> linarith
  convert this using 2;ring
lemma bp1 (n:ℕ) : |(mid n:ℝ)-((n:ℝ)+1)/2| ≤ 1:=by
 have h1:2*mid n≤ n+3:=by unfold mid;omega
 have h2:n+2≤2*mid n:=by unfold mid;omega
 have h1':2*(mid n:ℝ)≤ n+3:=by exact_mod_cast h1
 have h2':(n:ℝ)+2≤2*mid n:=by exact_mod_cast h2
 rw [A44];constructor <;> linarith
lemma bo2 (s:cs8) (b:Bool) : |ct1 s [b]| = |q1 (run s [b])| :=
 ct0.P9 _ _
end ae2
open ae2 in
lemma middle:X4:=fun κ hκ=>by
 obtain ⟨k₁,η,B₁,hk,h0,h1,H1⟩:=ck5 am2 cg9 cq8 cq0 bh8 κ hκ
 obtain ⟨B₂,H2⟩:=ci4 bh8 κ hκ
 obtain ⟨D,hD0,H2⟩:=H2 η h0 (by linarith)
 obtain ⟨N,hN⟩:=aq4 (max B₁ (max B₂ (κ+2)))
 refine ⟨k₁,η,D+κ+2,hk,h0,h1,N,fun n s hn hs=>?_⟩
 obtain ⟨b,hb,p⟩:=hN n hn
 obtain ⟨hs,ht⟩:=hs
 have hb1:=p.one
 have b1:B₁≤ b:=(A07 _ _).trans hb
 have b2:B₂≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have b3:κ+2≤ b:=((A03 _ _).trans (A03 _ _)).trans hb
 rw [p.p23] at ht ⊢
 rw [p.p43]
 refine ⟨fun hl=>H1 n b s p b1 hs ht hl,fun f=>?_⟩
 have hb4:1≤ b^4:=A27 hb1
 have h46:(κ+2)*b^4≤ n:=by
  rw [p.n1]
  calc (κ+2)*b^4≤ b^2*b^4:=by gcongr;nlinarith
   _=b^6:=by ring
 have hcard:2≤ s.cs7.card:=by
  have:(2:ℝ)≤ s.cs7.card:=by unfold ct4 at ht;linarith
  exact_mod_cast this
 have hne:s.cs7.Nonempty:=B08.1 (by omega)
 obtain ⟨h3,h4⟩:=H2 n b s f p b2 hs hne ht
 have hs':(run s [f]).cs7⊆ Finset.Icc 1 n:=(ct0.E9 s [f]).trans hs
 have hc':=ct0.E4 s [f]
 simp only [B45] at hc'
 have hmiss:ct4 n (run s [f])=ct4 n s+1:=by
  unfold ct4;rw [hc',A43 (by omega)];push_cast;ring
 have hmed:=(am2 n _ hs').2 (B08.1 (by omega))
 rw [hmiss] at hmed
 have hmed':=A44.1 hmed
 have hmid:=A44.1 (bp1 n)
 have hmn:med (run s [f]).cs7≤ n:=by linarith
 have key1:ct1 s [f]≤1-η→(ct3 s f:ℝ)-mid n≤(D+κ+2)*b^4:=fun h=>by
  nlinarith [h3 h]
 have key2:-(1-η)≤ ct1 s [f]→(mid n:ℝ)-ct3 s f≤(D+κ+2)*b^4:=fun h=>by
  nlinarith [h4 h hmn]
 have hR:0≤(D+κ+2)*b^4:=by positivity
 refine ⟨fun h=>?_,fun h hlt=>?_,fun h hlt=>?_⟩
 ·rw [← bo2] at h
  have:=A44.1 h
  rw [A44];constructor <;> linarith [key1 this.2,key2 this.1]
 ·have:(mid n:ℝ) < ct3 s f:=by exact_mod_cast hlt
  rw [A44];constructor <;> linarith [key1 (by linarith)]
 ·have:(ct3 s f:ℝ) < mid n:=by exact_mod_cast hlt
  rw [A44];constructor <;> linarith [key2 (by linarith)]
namespace ae2
lemma W2 (ℓ b:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (b :: t))=ld ℓ (run s t)+sg ℓ*sg b*ct3 (run s t) b:=by
 unfold ld
 rw [run,ct0.U8];ring
lemma ay0 (ℓ b:Bool):sg ℓ*sg b=1∨ sg ℓ*sg b=-1:=by
 cases ℓ <;> cases b <;> simp [sg]
lemma cg1 (ℓ:Bool) (s:cs8) : |ld ℓ s| = |(s.lead:ℝ)| := ct0.P9 _ _
lemma cp2 (ℓ:Bool) (s:cs8) (t:A8) (f:ℝ→ ℝ) :
  avg (fun b=>f (ld ℓ (run s (b :: t)))) =
   (f (ld ℓ (run s t)+ct3 (run s t) ℓ)+f (ld ℓ (run s t)-ct3 (run s t) (!ℓ)))/2:=by
 simp only [W2]
 cases ℓ <;> simp [avg,sg,B61,B39]
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
def ca6 (s:cs8) (ℓ:Bool) (H:ℝ) (t:A8):Prop :=
 t≠ []∧(ld ℓ (run s t)≤0∨ H≤ ld ℓ (run s t))
lemma at2 {s:cs8} {ℓ:Bool} {H:ℝ} (h0:0≤ ld ℓ s) (h1:ld ℓ s < H) {t:A8}
  (ht:cs9.live (ca6 s ℓ H) 0 t):0≤ ld ℓ (run s t)∧ ld ℓ (run s t) < H:=by
 by_cases hne:t=[]
 ·subst hne;exact ⟨h0,h1⟩
 ·have:=ht t A06 (A33 _)
  simp only [ca6,not_and_or,not_or,B09] at this
  rcases this with h | h
  ·exact absurd hne h
  ·exact ⟨h.1.le,h.2⟩
lemma ca4 {x H c c' N E:ℝ} (h0:0≤ x) (h1:x≤ H) (hN:0≤ N) (hc:N/4≤ c)
  (hc':N/4≤ c') (hE:c-c'≤2*E) (hE0:0≤ E) (hH:H*(2*E)≤ N^2/32) :
  ((x+c)*(2*H-(x+c))+(x-c')*(2*H-(x-c')))/2 ≤
   x*(2*H-x)-N^2/32:=by
 have e1:(H-x)*(c-c')≤ H*(2*E) :=
  (A00 hE (by linarith)).trans
   (A01 (by linarith) (by linarith))
 have e2:(N/4)^2≤ c^2:=by gcongr
 have e3:(N/4)^2≤ c'^2:=by gcongr
 nlinarith
lemma bz4 {s:cs8} {ℓ:Bool} {H N E:ℝ} {m:ℕ} (hm:1≤ m) (hN:0 < N)
  (hE0:0≤ E) (hH0:0 < H) (hH:H*(2*E)≤ N^2/32) (h0:0≤ ld ℓ s)
  (h1:ld ℓ s < H)
  (hc:∀ t:A8,t.length < m→0≤ ld ℓ (run s t)→ ld ℓ (run s t) < H→ ∀ b b',
   N/4≤ ct3 (run s t) b∧(ct3 (run s t) b:ℝ)≤ N ∧
    (ct3 (run s t) b:ℝ)-ct3 (run s t) b'≤2*E) :
  ex m (Set.indicator {h | ct2 s ℓ h ∨
    ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} fun _=>1) ≤
   (2*H*ld ℓ s+N*(2*H+N))*(1/H^2+32/(N^2*m)):=by
 classical
 have hm0:(0:ℝ) < m:=by exact_mod_cast hm
 set T:=ca6 s ℓ H
 set f:A8→ ℝ:=fun t=>ld ℓ (run s t)*(2*H-ld ℓ (run s t)) with hf
 set A:ℝ:=N*(2*H+N) with hA
 have hA0:0≤ A:=by positivity
 have hdrift:=cs9.br1 T (n:=m) (h:=[]) (f:=f) (N^2/32) fun l hl hlive=>by
  rw [A31] at hlive ⊢
  obtain ⟨r0,r1⟩:=at2 h0 h1 hlive
  have hcl:=hc l hl r0 r1
  rw [hf]
  simp only
  rw [cp2 ℓ s l fun x=>x*(2*H-x)]
  exact ca4 r0 r1.le hN.le (hcl ℓ ℓ).1 (hcl (!ℓ) ℓ).1 (hcl ℓ (!ℓ)).2.2 hE0 hH
 have hrange:∀ h:A8,h.length=m→ -N≤ ld ℓ (run s (cs9.stp T 0 h)) ∧
   ld ℓ (run s (cs9.stp T 0 h))≤ H+N:=fun h hh=>by
  have hsuf:=cs9.I7 T 0 h
  rcases hs:cs9.stp T 0 h with _ | ⟨b,t⟩
  ·exact ⟨by simp only [run];linarith,by simp only [run];linarith⟩
  ·rw [hs] at hsuf
   have hlive:cs9.live T 0 t:=cs9.S7 (k:=h)
    (by rw [hs];exact A10 _ _) (by rw [hs];exact (B72 _ _).symm)
   obtain ⟨r0,r1⟩:=at2 h0 h1 hlive
   have hlen:=hsuf.length_le
   rw [A02] at hlen
   obtain ⟨c1,c2,-⟩:=hc t (by omega) r0 r1 b b
   rw [W2]
   rcases ay0 ℓ b with e | e <;> rw [e] <;> constructor <;> linarith
 have hfA:∀ h:A8,h.length=m→0≤ f (cs9.stp T 0 h)+A:=fun h hh=>by
  obtain ⟨r0,r1⟩:=hrange h hh
  simp only [hf,hA]
  nlinarith
 have hpt:∀ h:A8,h.length=m→ Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} (fun _=>(1:ℝ)) h ≤
   1/H^2*(f (cs9.stp T 0 h)+A)+1/m*(cs9.tau T 0 h:ℝ):=fun h hh=>by
  have p1:0≤1/H^2*(f (cs9.stp T 0 h)+A):=A13 (by positivity) (hfA h hh)
  have p2:0≤1/(m:ℝ)*(cs9.tau T 0 h:ℝ):=by positivity
  by_cases hmem:h∈ {h | ct2 s ℓ h∨ ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)}
  swap
  ·rw [A23 hmem];linarith
  rw [A15 hmem]
  rcases cs9.aa1 T 0 h with ⟨-,h2⟩ | ⟨h2,h3,-⟩
  ·have:(cs9.tau T 0 h:ℝ)=m:=by simp [cs9.tau,h2,hh]
   rw [this,C05 hm0.ne'];linarith
  ·obtain ⟨hne,h3 | h3⟩:=h3
   ·exfalso
    have dead:∀ t,cs9.stp T 0 h <:+ t→ ¬ ct2 s ℓ t:=fun t ht ha =>
     absurd (ha _ ht hne) (A67.2 h3)
    rcases hmem with ha | ⟨t,ht,ha,hH'⟩
    ·exact dead h (cs9.I7 _ _ _) ha
    ·rcases A46 ht (cs9.I7 T 0 h) with h4 | h4
     ·by_cases e:t=cs9.stp T 0 h
      ·exact dead t (e ▸ A06) ha
      ·exact absurd (at2 h0 h1 (cs9.S7 h4 e)).2 (A67.2 hH')
     ·exact dead t h4 ha
   ·have r1:=(hrange h hh).2
    have:H^2≤ f (cs9.stp T 0 h)+A:=by
     simp only [hf,hA]
     nlinarith [A13 hH0.le hN.le]
    have:1/H^2*H^2≤1/H^2*(f (cs9.stp T 0 h)+A):=by gcongr
    rw [C05 (by positivity)] at this
    linarith
 have hE1:=cs9.C5 (n:=m) (h:=[]) (f:=Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ H≤ ld ℓ (run s t)} fun _=>(1:ℝ))
   (g:=fun h=>1/H^2*(f (cs9.stp T 0 h)+A)+1/m*(cs9.tau T 0 h:ℝ))
   fun l hl=>by rw [A31];exact hpt l hl
 have hE2:=cs9.D8 (n:=m) (h:=[]) (f:=fun h=>f (cs9.stp T 0 h)+A)
   fun l hl=>by rw [A31];exact hfA l hl
 have hE3:=cs9.D8 (n:=m) (h:=[]) (f:=fun h=>(cs9.tau T 0 h:ℝ))
   fun l _=>A04 _
 rw [cs9.C9,cs9.B7,cs9.B7] at hE1
 rw [cs9.C9,OMA.B8.C8] at hE1 hE2
 simp only [A53] at hdrift
 set X:=A9 m [] fun h=>f (cs9.stp T 0 h)
 set Z:=A9 m [] fun h=>(cs9.tau T 0 h:ℝ)
 have hf0:f []≤2*H*ld ℓ s:=by
  simp only [hf,run];nlinarith [A35 (ld ℓ s)]
 have hN2:0 < N^2:=by positivity
 have k1:X+A≤2*H*ld ℓ s+A:=by
  have:0≤ N^2/32*Z:=by positivity
  linarith
 have k2:Z≤(2*H*ld ℓ s+A)*(32/N^2):=by
  rw [mul_div_assoc',A18 hN2];linarith
 calc _≤ _:=hE1
  _≤1/H^2*(2*H*ld ℓ s+A)+1/m*((2*H*ld ℓ s+A)*(32/N^2)):=by
    gcongr
  _=_:=by field_simp
lemma by9 (hm:X4) (κ:ℝ) (hκ:0 < κ):∃ C γ:ℝ,0 < C∧0 < γ∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s→1≤ M →
   0≤ ld ℓ s→ ld ℓ s≤ M*n→ ∀ m:ℕ,1≤ m→(m:ℝ)≤(n:ℝ)^(2/3:ℝ) →
    ex m (Set.indicator {h | ct2 s ℓ h ∨
     ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)≤ C*M/√m:=by
 obtain ⟨k₁,η,C₀,hk,-,-,N₁,H⟩:=hm (κ+1) (by linarith)
 obtain ⟨D,hD,hD1⟩:∃ D:ℝ,C₀≤ D∧1≤ D:=⟨max C₀ 1,A07 _ _,A03 _ _⟩
 set γ:ℝ:=min k₁ (1/(64*D)) with hγ
 have hγ0:0 < γ:=lt_min hk (by positivity)
 have hγk:γ≤ k₁:=A80 _ _
 have hγD:γ*(64*D)≤1:=(A18 (by positivity)).1 (A69 _ _)
 obtain ⟨N₂,hN₂⟩:=aq4 (max (1/k₁) (max (4*D) (κ+2)))
 refine ⟨(4*γ+1)*(1/γ^2+32),γ,by positivity,hγ0,max N₁ N₂,
  fun n s ℓ M hn hs hM h0 h1 m hm1 hm2=>?_⟩
 obtain ⟨b,hb,p⟩:=hN₂ n ((A03 _ _).trans hn)
 obtain ⟨hs,ht⟩:=hs
 have hb1:=p.one
 have b1:1≤ b*k₁:=(A17 hk).1 ((A07 _ _).trans hb)
 have b2:4*D≤ b:=((A07 _ _).trans (A03 _ _)).trans hb
 have b3:κ+2≤ b:=((A03 _ _).trans (A03 _ _)).trans hb
 have hm0:(1:ℝ)≤ m:=by exact_mod_cast hm1
 have hr1:1≤ √(m:ℝ):=Real.one_le_sqrt.2 hm0
 have hr0:0 < √(m:ℝ):=by linarith
 have hrr:√(m:ℝ)*√m=m:=Real.mul_self_sqrt (by linarith)
 have hn0:(0:ℝ) < n:=by rw [p.n1];positivity
 rw [p.p23] at ht hm2
 have hr2:√(m:ℝ)≤ b^2:=B78.2 ⟨by positivity,hm2.trans (by ring_nf;rfl)⟩
 set r:=√(m:ℝ)
 have hH0:0 < γ*n*r:=by positivity
 rcases C15 (γ*n*r) (ld ℓ s) with hbig | hsmall
 ·
  refine (cs9.aj9 m [] _).trans ((A18 hr0).2 ?_)
  have h3:γ*r≤ M:=by
   have:n*(γ*r)≤ n*M:=by linarith
   exact B82 this hn0
  have h4:r≤1/γ*M:=by
   rw [B48,C00,A18 hγ0];linarith
  have h5:1/γ≤(4*γ+1)*(1/γ^2+32):=by
   have e:(4*γ+1)*(1/γ^2+32)=4*(1/γ)+1/γ^2+128*γ+32:=by
    field_simp;ring
   have:0<1/γ:=by positivity
   have:0<1/γ^2:=by positivity
   rw [e];linarith
  have:1/γ*M≤(4*γ+1)*(1/γ^2+32)*M:=by gcongr
  linarith
 have hb4:1≤ b^4:=A27 hb1
 have hHk:γ*n*r≤ k₁*b^8:=by
  rw [p.n1]
  calc γ*b^6*r≤ k₁*b^6*b^2:=by gcongr
   _=_:=by ring
 have hnk:(n:ℝ)≤ k₁*b^8:=by
  rw [p.n1]
  calc b^6=b^6*1:=by ring
   _≤ b^6*(b*k₁):=by gcongr
   _≤ b^6*(b^2*k₁):=by gcongr;exact B28 hb1 (by norm_num)
   _=_:=by ring
 have hcard:(m:ℝ)+1≤ s.cs7.card:=by
  have:(κ+2)*b^4≤ n:=by
   rw [p.n1]
   calc (κ+2)*b^4≤ b^2*b^4:=by gcongr;nlinarith
    _=b^6:=by ring
  unfold ct4 at ht;linarith
 have hcard':m+1≤ s.cs7.card:=by exact_mod_cast hcard
 have hearly:∀ t:A8,t.length≤ m→ Early (κ+1) n (run s t):=fun t htm=>by
  refine ⟨(ct0.E9 s t).trans hs,?_⟩
  rw [aa3 (by omega),p.p23]
  have:(t.length:ℝ)≤ m:=by exact_mod_cast htm
  linarith
 have hcoin:∀ t:A8,t.length < m→0≤ ld ℓ (run s t)→ ld ℓ (run s t) < γ*n*r →
   ∀ f,|(ct3 (run s t) f:ℝ)-mid n| ≤ D*b^4∧(ct3 (run s t) f:ℝ)≤ n :=
  fun t htm r0 r1 f=>by
  have hcn:(ct3 (run s t) f:ℝ)≤ n:=by
   have:=ct0.aa0 (s:=s) (h:=t) (by omega) f
   exact_mod_cast (A38.1 (hs (ct0.E9 s t this))).2
  refine ⟨?_,hcn⟩
  have hN₁:=(A07 _ _).trans hn
  have hlead : |((run (run s t) [f]).lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ):=by
   have hc0:(0:ℝ)≤ ct3 (run s t) f:=A04 _
   have e:run (run s t) [f]=run s (f :: t):=rfl
   rw [← cg1 ℓ,e,W2,p.p43,A44]
   rcases ay0 ℓ f with e | e <;> rw [e] <;> constructor <;> linarith
  have hq:=(H n (run (run s t) [f]) hN₁ (hearly (f :: t) htm)).1 hlead
  have:=((H n (run s t) hN₁ (hearly t htm.le)).2 f).1 hq
  rw [p.p23] at this
  exact this.trans (by gcongr)
 have hDn:D*b^4≤ n/4:=by
  rw [p.n1]
  have:4*D*b^4≤ b^2*b^4:=by gcongr;nlinarith
  nlinarith
 have hmid:=A44.1 (bp1 n)
 have hmid2:(n:ℝ)/2≤ mid n:=by
  have:n+2≤2*mid n:=by unfold mid;omega
  have:(n:ℝ)+2≤2*mid n:=by exact_mod_cast this
  linarith
 have hmain:=bz4 (s:=s) (ℓ:=ℓ) (H:=γ*n*r) (N:=n) (E:=D*b^4) (m:=m)
  hm1 hn0 (by positivity) hH0 (by
   rw [p.n1]
   calc γ*b^6*r*(2*(D*b^4))≤ γ*b^6*b^2*(2*(D*b^4)):=by gcongr
    _=γ*(64*D)*(b^12/32):=by ring
    _≤1*(b^12/32):=by gcongr
    _=_:=by ring) h0 hsmall
  fun t htm r0 r1 f f'=>by
   obtain ⟨c1,c2⟩:=hcoin t htm r0 r1 f
   obtain ⟨c3,-⟩:=hcoin t htm r0 r1 f'
   rw [A44] at c1 c3
   exact ⟨by linarith,c2,by linarith⟩
 refine hmain.trans ?_
 have hA:2*(γ*n*r)*ld ℓ s+n*(2*(γ*n*r)+n) ≤
   (4*γ+1)*(M*r)*(n:ℝ)^2:=by
  have a1:2*(γ*n*r)*ld ℓ s≤2*(γ*n*r)*(M*n):=by gcongr
  have a2:1≤ M*r:=one_le_mul_of_one_le_of_one_le hM hr1
  have a3:r≤ M*r:=B05 hr0.le hM
  have a4:2*γ*(n:ℝ)^2*r≤2*γ*(n:ℝ)^2*(M*r):=by gcongr
  have a5:(n:ℝ)^2*1≤(n:ℝ)^2*(M*r):=by gcongr
  nlinarith
 calc _≤(4*γ+1)*(M*r)*(n:ℝ)^2 *
    (1/(γ*n*r)^2+32/((n:ℝ)^2*m)):=by gcongr
  _=_:=by rw [← hrr];field_simp
lemma bv6 {s:cs8} {m:ℕ} (hm:m≤ s.cs7.card) (h0:0≤ ld true s) :
  ed true s≤ ex m (Set.indicator {h | ct2 s true h} fun _=>1):=by
 have e1:∀ s:cs8,ld true s=s.lead:=fun s=>by simp [ld,sg]
 have e2:ed true s=q1 s:=by simp [ed,sg]
 rw [e2]
 rw [e1] at h0
 have h0':0≤ s.lead:=by exact_mod_cast h0
 rcases h0'.eq_or_lt with h | h
 ·rw [ct0.al8 h.symm]
  exact cs9.ak4 m [] _
 refine (ce0 s h).2.trans ?_
 obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hm
 rw [hk]
 unfold ex
 rw [← cs9.O1 m k [] (Set.indicator {h | ct2 s true h} fun _=>1)]
 refine cs9.C5 fun l _=>?_
 rw [A31]
 by_cases hl:l∈ {h | ∀ h',h' <:+ h→0 < (run s h').lead}
 ·have:l.drop k∈ {h | ct2 s true h}:=fun t ht _=>by
   rw [e1];exact_mod_cast hl t (ht.trans (A89 k l))
  rw [A15 hl,A15 this]
 ·rw [A23 hl]
  exact cs9.F3 _ _
lemma bm3 (ℓ:Bool) (s:cs8):ld ℓ (ct0.cu0 s)=ld (!ℓ) s:=by
 unfold ld;rw [ct0.bb4,ct0.V6];push_cast;ring
lemma cc2 (ℓ:Bool) (s:cs8):ed ℓ (ct0.cu0 s)=ed (!ℓ) s:=by
 unfold ed;rw [ct0.bl6,ct0.V6];ring
end ae2
open ae2 in
lemma bj2 (hm:X4):ah9:=fun κ hκ=>by
 obtain ⟨C,γ,hC,hγ,N₁,H⟩:=by9 hm κ hκ
 obtain ⟨N₂,hN₂⟩:=aq4 (κ+2)
 refine ⟨2*C,γ,hγ,max N₁ N₂,fun n s ℓ M hn hs hM h0 h1=>⟨fun m hm1 hm2=>?_,?_⟩⟩
 ·refine (H n s ℓ M ((A07 _ _).trans hn) hs hM h0 h1 m hm1 hm2).trans ?_
  gcongr
  linarith
 ·
  have key:∀ s:cs8,Early κ n s→0≤ ld true s→ ld true s≤ M*n →
    ed true s≤2*C*M*(n:ℝ)^(-(1/3):ℝ):=fun s hs h0 h1=>by
   obtain ⟨b,hb,p⟩:=hN₂ n ((A03 _ _).trans hn)
   have hb1:=p.one
   have ht:=hs.2
   rw [p.p23] at ht
   have hb4:1≤ b^4:=A27 hb1
   have hb2:2≤ b:=by linarith
   have hb42:2≤ b^4:=hb2.trans (B28 hb1 (by norm_num))
   set m:ℕ:=⌊b^4⌋₊ with hmdef
   have hm1:1≤ m:=B92 (by exact_mod_cast hb4)
   have hm2:(m:ℝ)≤ b^4:=B21 (by positivity)
   have hm3:b^4 < m+1:=A77 _
   have hr:b^2/2≤ √(m:ℝ):=A62 (by nlinarith)
   have hcard:m≤ s.cs7.card:=by
    have:(κ+1)*b^4≤ n:=by
     rw [p.n1]
     calc (κ+1)*b^4≤ b^2*b^4:=by gcongr;nlinarith
      _=b^6:=by ring
    have:(m:ℝ)≤ s.cs7.card:=by unfold ct4 at ht;linarith
    exact_mod_cast this
   refine (bv6 hcard h0).trans ?_
   refine A19 (cs9.ad3 (n:=m) (h:=[]) fun l _ hl=>Or.inl hl)
    ((H n s true M ((A07 _ _).trans hn) hs hM h0 h1 m hm1
     (by rw [p.p23];exact hm2)).trans ?_)
   rw [p.m13]
   calc C*M/√(m:ℝ)≤ C*M/(b^2/2):=by gcongr
    _=_:=by field_simp
  cases ℓ
  ·have:=key (ct0.cu0 s) hs (by rw [bm3];exact h0) (by rw [bm3];exact h1)
   rwa [cc2] at this
  ·exact key s hs h0 h1
open ae2 in
lemma by3 (hs:ah9):S_p:=by
 obtain ⟨C,_,_,N,H⟩:=hs 1 B50
 refine ⟨C,max N 3,fun n hn=>?_⟩
 have hn3:3≤ n:=(A03 _ _).trans hn
 have hmem:mid n∈ Finset.Icc 1 n:=by
  rw [A38];unfold mid;omega
 have hmn:(mid n:ℝ)≤ n:=by exact_mod_cast (A38.1 hmem).2
 have hld:ld true (ct5 n)=mid n:=by simp [ld,sg,ct5,cs8.lead]
 have hE:Early 1 n (ct5 n):=by
  refine ⟨B54 _ _,?_⟩
  have:ct4 n (ct5 n)=1:=by
   unfold ct4 ct5
   simp only
   rw [A24 hmem,A86,A88,
    A43 (by omega)]
   push_cast;ring
  rw [this,A82]
  exact A49 (by exact_mod_cast (by omega:1≤ n)) (by norm_num)
 have:=(H n (ct5 n) true 1 ((A07 _ _).trans hn) hE A12
  (by rw [hld];positivity) (by rw [hld,A82];exact hmn)).2
 simpa [ed,sg] using this
lemma short:ah9:=bj2 middle
lemma p_bound:S_p:=by3 short
end TwoBasket
end

/- Part: Token -/
noncomputable section
namespace TwoBasket.Token
open OMA.B8
open OMA.S_oeis_a391791 (U best P Q R S8 X5 ad9 K5 P_add_Q)
def rk (S:Finset ℕ) (i:ℕ):ℕ:=(S.filter (i < ·)).card
lemma mem_top {a:ℕ} {S:Finset ℕ} {i:ℕ}:i∈ top a S↔ i∈ S∧ rk S i < a:=by
 simp [top,rk]
lemma au2 {S:Finset ℕ} {i j:ℕ} (hj:j∈ S) (hij:i < j):rk S j < rk S i:=by
 apply B53
 refine ⟨fun k hk=>?_,fun h=>?_⟩
 ·simp only [A11] at hk ⊢
  exact ⟨hk.1,hij.trans hk.2⟩
 ·have:=h (Finset.mem_filter.mpr ⟨hj,hij⟩)
  simp at this
lemma bg9 {S:Finset ℕ} {i:ℕ} (hi:i∈ S):rk S i < S.card:=by
 apply B53
 refine ⟨B47 _ _,fun h=>?_⟩
 have:=h hi
 simp at this
lemma ad1 {S:Finset ℕ} {i y:ℕ} (hy:y∈ S) (h:i < y) :
  rk (S.erase y) i+1=rk S i:=by
 unfold rk
 rw [B98]
 exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hy,h⟩)
lemma ac6 {S:Finset ℕ} {i y:ℕ} (h:y≤ i):rk (S.erase y) i=rk S i:=by
 unfold rk
 rw [B98,C11]
 simp [h]
lemma az0 (S:Finset ℕ):∀ a < S.card,∃ i∈ S,rk S i=a:=by
 induction S using Finset.induction_on_max with
 | empty=>simp
 | insert m S hm ih =>
  have hmS:m ∉ S:=fun h=>lt_irrefl _ (hm m h)
  intro a ha
  rw [Finset.card_insert_of_notMem hmS] at ha
  cases a with
  | zero =>
   refine ⟨m,B40 _ _,?_⟩
   unfold rk
   rw [B97,Finset.filter_eq_empty_iff]
   intro x hx
   rcases Finset.mem_insert.mp hx with rfl | hx
   ·simp
   ·exact not_lt.mpr (hm x hx).le
  | succ a =>
   obtain ⟨i,hi,hr⟩:=ih a (by omega)
   refine ⟨i,B57 hi,?_⟩
   rw [← ad1 (B40 m S) (hm i hi),Finset.erase_insert hmS,hr]
lemma cq4 {S:Finset ℕ} {i j:ℕ} (hi:i∈ S) (hj:j∈ S) (h:rk S i=rk S j):i=j:=by
 rcases B11 i j with h1 | h1 | h1
 ·have:=au2 hj h1;omega
 ·exact h1
 ·have:=au2 hi h1;omega
lemma top_zero (S:Finset ℕ):top 0 S=∅:=by
 ext i;simp [mem_top]
lemma bp0 {S:Finset ℕ} {a i:ℕ} (hi:i∈ S) (hr:rk S i=a) :
  top (a+1) S=insert i (top a S):=by
 ext j
 simp only [Finset.mem_insert,mem_top]
 constructor
 ·rintro ⟨h1,h2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
  ·exact Or.inr ⟨h1,h⟩
  ·exact Or.inl (cq4 h1 hi (h.trans hr.symm))
 ·rintro (rfl | ⟨h1,h2⟩)
  ·exact ⟨hi,by omega⟩
  ·exact ⟨h1,by omega⟩
lemma cc6 {S:Finset ℕ} {a y:ℕ} (h:y∈ top a S) :
  (top a S).erase y=top (a-1) (S.erase y):=by
 obtain ⟨hy,hr⟩:=mem_top.mp h
 ext i
 simp only [A87,mem_top]
 rcases B11 i y with h1 | h1 | h1
 ·have:=ad1 hy h1
  constructor
  ·rintro ⟨h2,h3,h4⟩;exact ⟨⟨h2,h3⟩,by omega⟩
  ·rintro ⟨⟨h2,h3⟩,h4⟩;exact ⟨h2,h3,by omega⟩
 ·simp [h1]
 ·rw [ac6 h1.le]
  constructor
  ·rintro ⟨h2,h3,h4⟩
   have:=au2 h3 h1
   exact ⟨⟨h2,h3⟩,by omega⟩
  ·rintro ⟨⟨h2,h3⟩,h4⟩;exact ⟨h2,h3,by omega⟩
lemma ch7 {S:Finset ℕ} {a y:ℕ} (hy:y∈ S) (h:y ∉ top a S) :
  top a S=top a (S.erase y):=by
 have hr:a≤ rk S y:=by
  by_contra hc;exact h (mem_top.mpr ⟨hy,by omega⟩)
 ext i
 simp only [A87,mem_top]
 rcases B11 i y with h1 | h1 | h1
 ·have h2:=ad1 hy h1
  have h3:=au2 hy h1
  constructor <;> rintro ⟨_,h4⟩ <;> omega
 ·subst h1;simp;intro _;omega
 ·rw [ac6 h1.le]
  constructor
  ·rintro ⟨h3,h4⟩;exact ⟨⟨by omega,h3⟩,h4⟩
  ·rintro ⟨⟨_,h3⟩,h4⟩;exact ⟨h3,h4⟩
lemma G7 {s:cs8} (h:s.cs7.Nonempty) (b:Bool):ct3 s b∈ s.cs7:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+1:=⟨s.cs7.card-1,by have:=h.card_pos;omega⟩
 unfold ct3
 rw [hk]
 cases b
 ·exact (K5 k s.cs7 s.x s.y h).2.1
 ·exact (K5 k s.cs7 s.x s.y h).1.1
lemma ap3 (s:cs8) (b:Bool):(run s [b]).cs7=s.cs7.erase (ct3 s b):=by
 cases b <;> simp [run,cs8.put]
lemma af6 {s:cs8} {m:ℕ} (h:s.cs7.card=m+1) (b:Bool) :
  (run s [b]).cs7.card=m:=by
 rw [ap3,A24 (G7 (Finset.card_pos.mp (by omega)) b),h]
 rfl
lemma ac0 {s:cs8} {h:A8} {m:ℕ} (hm:h.length+m=s.cs7.card) :
  (run s h).cs7.card=m:=by
 induction h generalizing m with
 | nil=>simpa [run] using hm.symm
 | cons b h ih =>
  have:=ih (m:=m+1) (by simp only [A02] at hm;omega)
  exact af6 this b
lemma an5 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (i:ℕ) :
  rho i s=avg fun b=>if ct3 s b=i then ct1 s [b] else rho i (run s [b]):=by
 have ht:=af6 hm true
 have hf:=af6 hm false
 have key:∀ (S:Finset ℕ) (x y:ℕ),
   (P m S x y:ℝ)+Q m S x y=2*2^m:=fun S x y=>by
  have:=P_add_Q m S x y
  rw [A54] at this
  have h2:((P m S x y+Q m S x y:ℕ):ℝ)=((2^m*2:ℕ):ℝ):=by rw [this]
  push_cast at h2;linarith
 have hpow:(2:ℝ)^m≠0:=by positivity
 have h1:(if ct3 s true=i then ct1 s [true] else rho i (run s [true])) =
   ((if ct3 s true=i then S8 best m (s.cs7.erase i) (s.x+i) s.y
    else ad9 best i m (s.cs7.erase (ct3 s true)) (s.x+ct3 s true) s.y:ℕ):ℝ)/2^m
    - 1:=by
  split_ifs with h
  ·have k:=key (s.cs7.erase i) (s.x+i) s.y
   simp only [ct1,sg,q1,ht,if_true,A82]
   simp only [run,cs8.put,if_true,h]
   rw [show S8 best m (s.cs7.erase i) (s.x+i) s.y=P m (s.cs7.erase i) (s.x+i) s.y
    from rfl,A54]
   field_simp
   linarith
  ·simp only [rho,ht]
   simp [run,cs8.put,R]
 have h2:(if ct3 s false=i then ct1 s [false] else rho i (run s [false])) =
   ((if ct3 s false=i then X5 best m (s.cs7.erase i) s.x (s.y+i)
    else ad9 best i m (s.cs7.erase (ct3 s false)) s.x (s.y+ct3 s false):ℕ):ℝ)/2^m
    - 1:=by
  split_ifs with h
  ·have k:=key (s.cs7.erase i) s.x (s.y+i)
   simp only [ct1,sg,q1,hf,A39,if_false]
   simp only [run,cs8.put,A39,if_false,h]
   rw [show X5 best m (s.cs7.erase i) s.x (s.y+i)=Q m (s.cs7.erase i) s.x (s.y+i)
    from rfl,A54]
   field_simp
   linarith
  ·simp only [rho,hf]
   simp [run,cs8.put,R]
 simp only [avg]
 rw [h1,h2]
 simp only [rho,hm,R,ad9]
 have e1:best (m+1) s.cs7 s.x s.y true=ct3 s true:=by simp [ct3,hm]
 have e2:best (m+1) s.cs7 s.x s.y false=ct3 s false:=by simp [ct3,hm]
 rw [e1,e2,A54]
 push_cast
 field_simp
 ring
lemma cr9 (s:cs8) (b:Bool) (m a:ℕ) (h:A8) :
  V (ct1 s) m a (h ++ [b])=V (ct1 (run s [b])) m a h:=by
 have hr:∀ h:A8,run s (h ++ [b])=run (run s [b]) h:=by
  intro h
  induction h with
  | nil=>rfl
  | cons c h ih=>simp only [A28,run,ih]
 induction m generalizing a h with
 | zero=>rfl
 | succ m ih =>
  simp only [V]
  apply O6
  intro c
  have e:ct1 s (c :: (h ++ [b]))=ct1 (run s [b]) (c :: h):=by
   simp only [ct1];rw [← A28,hr]
  rw [e]
  congr 1
  funext k
  exact ih k (c :: h)
lemma cg3 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (a:ℕ) :
  M s a=avg fun b=>bell (ct1 s [b]) m a (M (run s [b])):=by
 unfold M
 rw [hm]
 simp only [V]
 apply O6
 intro b
 congr 1
 funext c
 rw [af6 hm b]
 exact cr9 s b m c []
lemma aw7 {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) (a:ℕ) :
  ∑ i∈ top a s.cs7,rho i s=avg fun b =>
   if ct3 s b∈ top a s.cs7
   then ct1 s [b]+∑ i∈ top (a-1) (run s [b]).cs7,rho i (run s [b])
   else ∑ i∈ top a (run s [b]).cs7,rho i (run s [b]):=by
 have h1:∑ i∈ top a s.cs7,rho i s=avg fun b=>∑ i∈ top a s.cs7,
   if ct3 s b=i then ct1 s [b] else rho i (run s [b]):=by
  simp only [avg]
  rw [← A96,Finset.sum_div]
  exact A42 rfl fun i _=>an5 hm i
 rw [h1]
 apply O6
 intro b
 have hc:=G7 (s:=s) (Finset.card_pos.mp (by omega)) b
 rw [ap3]
 split_ifs with h
 ·rw [← B27 _ _ h,A09 rfl,cc6 h]
  congr 1
  refine A42 rfl fun i hi=>A08 ?_
  rintro rfl
  simp [mem_top] at hi
 ·rw [← ch7 hc h]
  refine A42 rfl fun i hi=>A08 ?_
  rintro rfl
  exact h hi
lemma ah3 {s:cs8} (h:s.cs7.Nonempty) (b:Bool) {a:ℕ} (ha:s.cs7.card≤ a) :
  ct3 s b∈ top a s.cs7 :=
 mem_top.mpr ⟨G7 h b,B18 (bg9 (G7 h b)) ha⟩
lemma bj6 (ho:bc6):ag0:=by
 intro s a ha
 induction hm:s.cs7.card generalizing s a with
 | zero =>
  have:s.cs7=∅:=Finset.card_eq_zero.mp hm
  simp [M,this,V,top]
 | succ m ih =>
  rw [cg3 hm,aw7 hm]
  apply O6
  intro b
  have hne:s.cs7.Nonempty:=Finset.card_pos.mp (by omega)
  have hc:=G7 hne b
  have hcb:=af6 hm b
  have IH:∀ c≤ m,M (run s [b]) c=∑ i∈ top c (run s [b]).cs7,rho i (run s [b]) :=
   fun c hc=>ih (run s [b]) c (by omega) hcb
  unfold bell
  by_cases h0:a=0
  ·subst h0
   simp [top_zero,IH 0 (A33 _)]
  rw [A08 h0]
  by_cases h1:a=m+1
  ·rw [A09 h1,A09 (ah3 hne b (by omega)),IH _ (by omega)]
  rw [A08 h1,IH _ (by omega),IH _ (by omega)]
  obtain ⟨c,rfl⟩:∃ c,a=c+1:=⟨a-1,by omega⟩
  obtain ⟨i,hi,hr⟩:=az0 (run s [b]).cs7 c (by omega)
  have hit:i ∉ top c (run s [b]).cs7:=fun h=>by have:=(mem_top.mp h).2;omega
  rw [A88,bp0 hi hr,B69 hit]
  rw [ap3] at hi hr
  have hiS:=B15 hi
  have hne':=B41 hi
  obtain ⟨o1,o2⟩:=ho s b i hi
  split_ifs with h
  ·have hy:=(mem_top.mp h).2
   have:i < ct3 s b:=by
    by_contra hlt
    have h3:ct3 s b < i:=by omega
    rw [ac6 h3.le] at hr
    have:=au2 hiS h3
    omega
   exact A91 (by linarith [o1 this])
  ·have hy:c+1≤ rk s.cs7 (ct3 s b):=by
    by_contra hlt;exact h (mem_top.mpr ⟨hc,by omega⟩)
   have:ct3 s b < i:=by
    by_contra hlt
    have h3:i < ct3 s b:=by omega
    have h4:=ad1 hc h3
    have:=au2 hc h3
    omega
   exact B07 (by linarith [o2 this])
lemma ck2 (hq:ag0) {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) {a:ℕ}
  (ha:a≤ m+1) :
  M s a=avg fun b=>if ct3 s b∈ top a s.cs7 then ct1 s [b]+M (run s [b]) (a-1)
   else M (run s [b]) a:=by
 rw [hq s a (by omega),aw7 hm]
 apply O6
 intro b
 have hcb:=af6 hm b
 split_ifs with h
 ·rw [hq _ _ (by omega)]
 ·have:a≤ m:=by
   by_contra hc
   exact h (ah3 (Finset.card_pos.mp (by omega)) b (by omega))
  rw [hq _ _ (by omega)]
lemma as5 {s:cs8} {a:ℕ} (ha:a≤ s.cs7.card) {h:A8} {m:ℕ}
  (hm:h.length+m=s.cs7.card):ct6 s a h≤ m:=by
 induction h generalizing m with
 | nil =>
  simp only [A53,ct6] at hm ⊢
  omega
 | cons b h ih =>
  have hm':h.length+(m+1)=s.cs7.card:=by
   simp only [A02] at hm;omega
  have h1:=ih hm'
  have h2:=ac0 hm'
  simp only [ct6]
  split_ifs with hc
  ·omega
  ·by_contra hlt
   exact hc (ah3 (Finset.card_pos.mp (by omega)) b (by omega))
lemma av4:bb0:=by
 intro s a a' haa
 induction a',haa using Nat.le_induction with
 | base=>exact fun _=>A12
 | succ c hc ih =>
  intro h
  have h1:=ih (by omega)
  have h2:=cg4 (ct1 s) s.cs7.card [] c (by omega)
  have h3:token s (c+1)≤ token s c:=by
   simp only [token,M];linarith
  exact h3.trans h1
lemma an4 (hq:ag0) {s:cs8} {a i:ℕ} (hi:i∈ s.cs7)
  (hr:rk s.cs7 i=a):token s a=rho i s:=by
 have:=bg9 hi
 have hit:i ∉ top a s.cs7:=fun h=>by have:=(mem_top.mp h).2;omega
 rw [token,hq s _ (by omega),hq s _ (by omega),bp0 hi hr,B69 hit]
 ring
lemma aq7 (hq:ag0):ai2:=by
 intro n hn
 apply an4 hq
 ·simp only [ct5,A87,A38,mid];omega
 ·have:((ct5 n).cs7.filter (mid n-1 < ·))=Finset.Icc (mid n+1) n:=by
   ext j
   rw [A11]
   simp only [ct5,A87,A38,mid];omega
  rw [rk,this,A86];omega
lemma as4 (ho:bc6) (hq:ag0):av3:=by
 intro s a b hacc _ hcard
 have hacc':ct3 s b∈ top a s.cs7:=hacc
 have hqu:ct6 s a [b]=a-1:=by
  change (if ct3 s b∈ top a s.cs7 then a-1 else a)=a-1
  rw [A09 hacc']
 rw [hqu] at hcard ⊢
 obtain ⟨i,hi,hr⟩:=az0 (run s [b]).cs7 (a-1) (by omega)
 rw [an4 hq hi hr]
 rw [ap3] at hi hr
 refine (ho s b i hi).1 ?_
 have hy:=(mem_top.mp hacc').2
 have hne:=B41 hi
 by_contra hlt
 have h3:ct3 s b < i:=by omega
 rw [ac6 h3.le] at hr
 have:=au2 (B15 hi) h3
 omega
lemma bi4 (hq:ag0) {s:cs8} {m:ℕ} (hm:s.cs7.card=m+1) {a:ℕ}
  (ha:a≤ m) (G:Bool→ ℝ)
  (hacc:∀ b,ct3 s b∈ top a s.cs7→ G b≤ token (run s [b]) (a-1))
  (hrej:∀ b,ct3 s b ∉ top a s.cs7 →
   G b≤ ct1 s [b]∨(a+1≤ m∧ G b≤ token (run s [b]) a)) :
  avg G≤ token s a:=by
 have key:avg G+M s a≤ M s (a+1):=by
  rw [ck2 hq hm (by omega),cg3 hm (a+1)]
  have e:∀ f g:Bool→ ℝ,avg f+avg g=avg fun b=>f b+g b:=by
   intro f g;unfold avg;ring
  rw [e]
  apply M4
  intro b
  have h1:ct1 s [b]+M (run s [b]) a≤ bell (ct1 s [b]) m (a+1) (M (run s [b])):=by
   unfold bell
   rw [A08 (by omega),A88]
   split_ifs
   ·exact A12
   ·exact A07 _ _
  have h2:a+1≤ m →
    M (run s [b]) (a+1)≤ bell (ct1 s [b]) m (a+1) (M (run s [b])):=by
   intro h
   unfold bell
   rw [A08 (by omega),A08 (by omega)]
   exact A03 _ _
  split_ifs with h
  ·have h3:=hacc b h
   have:a≠0:=by rintro rfl;simp [top_zero] at h
   rw [token,Nat.sub_add_cancel (by omega)] at h3
   linarith
  ·rcases hrej b h with h3 | ⟨h3,h4⟩
   ·linarith
   ·have:=h2 h3
    rw [token] at h4
    linarith
 rw [token];linarith
lemma bf2 {m:ℕ} {h:A8} {F:A8→ ℝ} {c:ℝ}
  (H:∀ p:A8,p.length=h.length+m→ h <:+ p→ F p≤ c):A9 m h F≤ c:=by
 induction m generalizing h with
 | zero=>exact H h (by simp) A06
 | succ m ih =>
  simp only [A9]
  have:∀ b,A9 m (b :: h) F≤ c:=fun b=>ih fun p hp hs =>
   H p (by simp only [A02] at hp;omega) ((A10 b h).trans hs)
  unfold avg;linarith [this true,this false]
lemma D4 {m:ℕ} {h:A8} {F G:A8→ ℝ}
  (H:∀ p:A8,p.length=h.length+m→ F p=G p):A9 m h F=A9 m h G:=by
 induction m generalizing h with
 | zero=>exact H h (by simp)
 | succ m ih =>
  simp only [A9]
  exact O6 fun b=>ih fun p hp=>H p (by simp only [A02] at hp;omega)
open Classical in
lemma ag4 {σ:A8→ Prop} {X:A8→ ℝ} {p:A8}
  (H:∀ h',h' <:+ p→ h'≠ []→ ¬ σ h'):B5 (fun h=>if σ h then X h else 0) p=0:=by
 induction p with
 | nil=>rfl
 | cons b p ih =>
  simp only [B5]
  rw [A08 (H _ A06 (by simp)),
   ih fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2,A70]
open Classical in
lemma L7 {σ:A8→ Prop} {X:A8→ ℝ} {p h:A8} (hp:h <:+ p) (h0:h≠ [])
  (hσ:σ h) (H:∀ h',h' <:+ p→ σ h'→ h'=h) :
  B5 (fun h=>if σ h then X h else 0) p=X h:=by
 induction p with
 | nil=>exact absurd (List.suffix_nil.mp hp) h0
 | cons b p ih =>
  simp only [B5]
  rcases List.suffix_cons_iff.mp hp with rfl | hs
  ·rw [A09 hσ,ag4,A70]
   intro h' h1 _ h3
   have:=H h' (h1.trans (A10 b p)) h3
   subst this
   have:=h1.length_le
   simp at this
  ·rw [ih hs fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2,A08,A84]
   intro h3
   have:=H _ A06 h3
   subst this
   have:=hs.length_le
   simp at this
open Classical in
lemma bg6 (hq:ag0):be6:=by
 intro s a σ T a' ha hσ hT hσ1 hσT hTa
 set F:A8→ ℝ:=fun h =>
   B5 (fun h'=>if σ h' then ct1 s h' else 0) h +
   ∑ t∈(h.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h'),
    token (run s t) (a' t) with hF
 have spent:∀ p h:A8,p.length=s.cs7.card→ h <:+ p→ σ h→ F p=ct1 s h:=by
  intro p h hp hs h1
  simp only [hF]
  rw [L7 hs (hσ h h1).1 h1 fun h' h2 h3=>hσ1 p h' h hp h2 hs h3 h1,
   B04,A70]
  intro t ht
  exfalso
  simp only [A11,List.mem_toFinset,List.mem_tails] at ht
  obtain ⟨h2,h3,h4⟩:=ht
  rcases A46 h2 hs with h5 | h5
  ·have:=hσT h t h1 h3 h5
   subst this
   exact h4 t A06 h1
  ·exact h4 h h5 h1
 have stopped:∀ p h:A8,p.length=s.cs7.card→ h <:+ p→ T h →
   (∀ h',h' <:+ h→ ¬ σ h')→ F p=token (run s h) (a' h):=by
  intro p h hp hs h1 h2
  simp only [hF]
  rw [ag4,A84]
  ·have:(p.tails.toFinset).filter (fun t=>T t∧ ∀ h',h' <:+ t→ ¬ σ h')={h}:=by
    ext t
    simp only [A11,List.mem_toFinset,List.mem_tails,Finset.mem_singleton]
    constructor
    ·rintro ⟨h3,h4,_⟩
     exact (hT p hp).unique ⟨h3,h4⟩ ⟨hs,h1⟩
    ·rintro rfl;exact ⟨hs,h1,h2⟩
   rw [this,Finset.sum_singleton]
  ·intro h' h3 _ h4
   rcases A46 h3 hs with h5 | h5
   ·exact h2 h' h5 h4
   ·have:=hσT h' h h4 h1 h5
    subst this
    exact h2 h A06 h4
 have hstop:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card→ T h →
   (∀ h',h' <:+ h→ ¬ σ h')→ A9 m h F≤ token (run s h) (ct6 s a h):=by
  intro m h hm h1 h2
  obtain ⟨_,h3,h4⟩:=hTa h h1 h2
  refine bf2 fun p hp hs=>?_
  rw [stopped p h (by omega) hs h1 h2]
  exact av4 _ _ _ h3 h4
 have room:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
   (∀ h',h' <:+ h→ ¬ σ h'∧ ¬ T h')→ ct6 s a h < m:=by
  intro m
  induction m with
  | zero =>
   intro h hm hu
   obtain ⟨t,⟨h1,h2⟩,_⟩:=hT h (by omega)
   exact absurd h2 (hu t h1).2
  | succ m ih =>
   intro h hm hu
   have hle:=as5 (a:=a) (by omega) hm
   by_contra hlt
   have hc:=ac0 hm
   have hacc:ct3 (run s h) true∈ top (ct6 s a h) (run s h).cs7 :=
    ah3 (Finset.card_pos.mp (by omega)) true (by omega)
   have hm':(true :: h).length+m=s.cs7.card:=by
    simp only [A02];omega
   have hqu:ct6 s a (true :: h)=m:=by
    simp only [ct6];rw [A09 hacc];omega
   have hnσ:¬ σ (true :: h):=fun h1=>(hσ _ h1).2 hacc
   have hun:∀ h',h' <:+ true :: h→ ¬ σ h':=by
    intro h' h1
    rcases List.suffix_cons_iff.mp h1 with rfl | h1
    ·exact hnσ
    ·exact (hu h' h1).1
   have hnT:¬ T (true :: h):=by
    intro h1
    obtain ⟨_,h3,h4⟩:=hTa _ h1 hun
    rw [ac0 hm'] at h4
    omega
   have:=ih (true :: h) hm' fun h' h1=>⟨hun h' h1,by
    rcases List.suffix_cons_iff.mp h1 with rfl | h1
    ·exact hnT
    ·exact (hu h' h1).2⟩
   omega
 have main:∀ (m:ℕ) (h:A8),h.length+m=s.cs7.card →
   (∀ h',h' <:+ h→ ¬ σ h'∧ ¬ T h')→ A9 m h F≤ token (run s h) (ct6 s a h):=by
  intro m
  induction m with
  | zero=>intro h hm hu;exact absurd (room 0 h hm hu) (by omega)
  | succ m ih =>
   intro h hm hu
   have hro:=room _ h hm hu
   have hc:=ac0 hm
   have hm':∀ b,(b :: h).length+m=s.cs7.card:=fun b=>by
    simp only [A02];omega
   have hkeep:∀ b,¬ σ (b :: h) →
     A9 m (b :: h) F≤ token (run s (b :: h)) (ct6 s a (b :: h)) ∧
      ct6 s a (b :: h) < m:=by
    intro b h1
    have hun:∀ h',h' <:+ b :: h→ ¬ σ h':=by
     intro h' h2
     rcases List.suffix_cons_iff.mp h2 with rfl | h2
     ·exact h1
     ·exact (hu h' h2).1
    by_cases h2:T (b :: h)
    ·obtain ⟨_,h3,h4⟩:=hTa _ h2 hun
     rw [ac0 (hm' b)] at h4
     exact ⟨hstop m _ (hm' b) h2 hun,by omega⟩
    ·have hu':∀ h',h' <:+ b :: h→ ¬ σ h'∧ ¬ T h':=fun h' h3=>⟨hun h' h3,by
      rcases List.suffix_cons_iff.mp h3 with rfl | h3
      ·exact h2
      ·exact (hu h' h3).2⟩
     exact ⟨ih _ (hm' b) hu',room _ _ (hm' b) hu'⟩
   simp only [A9]
   refine bi4 hq hc (by omega) _ ?_ ?_
   ·intro b hb
    have:=(hkeep b fun h1=>(hσ _ h1).2 hb).1
    have e:ct6 s a (b :: h)=ct6 s a h-1:=by
     simp only [ct6];rw [A09 hb]
    rw [e] at this
    exact this
   ·intro b hb
    by_cases h1:σ (b :: h)
    ·left
     refine bf2 fun p hp hs=>?_
     rw [spent p _ (by rw [hp,hm' b]) hs h1]
     exact A12
    ·right
     have:=hkeep b h1
     have e:ct6 s a (b :: h)=ct6 s a h:=by
      simp only [ct6];rw [A08 hb]
     rw [e] at this
     exact ⟨this.2,this.1⟩
 change A9 s.cs7.card [] F≤ token s a
 have h0:∀ h',h' <:+ ([]:A8)→ ¬ σ h':=by
  intro h' h1 h2
  exact (hσ h' h2).1 (List.suffix_nil.mp h1)
 by_cases hT0:T []
 ·exact hstop _ [] (by simp) hT0 h0
 ·refine main _ [] (by simp) fun h' h1=>⟨h0 h' h1,?_⟩
  rw [List.suffix_nil.mp h1];exact hT0
open Classical in
lemma ae6 {f g:A8→ ℝ} {p:A8}
  (H:∀ h',h' <:+ p→ h'≠ []→ f h'=g h'):B5 f p=B5 g p:=by
 induction p with
 | nil=>rfl
 | cons b p ih =>
  simp only [B5]
  rw [H _ A06 (by simp),
   ih fun h' h1 h2=>H h' (h1.trans (A10 b p)) h2]
open Classical in
lemma bi0 (hw:be6):az6:=by
 intro s a σ ha hσ h1
 set σ':A8→ Prop:=fun h=>h≠ []∧ h.length≤ s.cs7.card∧ σ h with hσ'
 have:=hw s a σ' (fun h=>h.length=s.cs7.card) (fun _=>0) ha
  (fun h h2=>⟨h2.1,hσ h h2.2.2⟩)
  (fun h hl=>⟨h,⟨A06,hl⟩,fun t ht=>ht.1.eq_of_length (by rw [ht.2,hl])⟩)
  (fun h h₁ h₂ hl s1 s2 t1 t2 =>
   (h1 h hl).unique ⟨s1,t1.1,t1.2.2⟩ ⟨s2,t2.1,t2.2.2⟩)
  (fun h t h2 h3 h4=>h4.eq_of_length (B20 h4.length_le (by rw [h3];exact h2.2.1)))
  (fun h hl hu=>by
   obtain ⟨t,⟨h2,h3,h4⟩,_⟩:=h1 h hl
   exact absurd ⟨h3,hl ▸ h2.length_le,h4⟩ (hu t h2))
 refine A19 (A61 ?_) this
 refine D4 fun p hp=>?_
 have hl:p.length=s.cs7.card:=by simpa using hp
 rw [B04,A70]
 ·refine ae6 fun h' h2 h3=>?_
  have:σ' h'↔ σ h':=⟨fun h=>h.2.2,fun h=>⟨h3,hl ▸ h2.length_le,h⟩⟩
  simp only [this]
 ·intro t ht
  exfalso
  simp only [A11] at ht
  obtain ⟨_,h2,h3⟩:=ht
  obtain ⟨t',⟨h4,h5,h6⟩,_⟩:=h1 t h2
  exact h3 t' h4 ⟨h5,h2 ▸ h4.length_le,h6⟩
end TwoBasket.Token
namespace TwoBasket
open Token
lemma aw8:ag0:=bj6 bh3
lemma ap7:bb0:=av4
lemma switch:be6:=bg6 aw8
lemma spend:az6:=bi0 switch
lemma bv9:av3:=as4 bh3 aw8
lemma bq8:ai2:=aq7 aw8
end TwoBasket
end

/- Part: B9 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
namespace B9
lemma cc0 (n:ℕ) (s:cs8):top (qn n s) s.cs7=s.cs7.filter (mid n < ·):=by
 ext i
 rw [Token.mem_top,A11]
 refine and_congr_right fun hi=>⟨fun h=>?_,fun h=>?_⟩
 ·by_contra hc
  have:qn n s≤ Token.rk s.cs7 i:=by
   refine A47 fun j hj=>?_
   rw [A11] at hj ⊢
   exact ⟨hj.1,by omega⟩
  omega
 ·refine B53 (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i,?_,?_⟩)
  ·intro j hj
   rw [A11] at hj ⊢
   exact ⟨hj.1,by omega⟩
  ·rw [A11];exact ⟨hi,h⟩
  ·simp
lemma as2 {n:ℕ} {s:cs8} (hs:Std n s) (h:A8):Std n (run s h) :=
 ⟨(ct0.E9 s h).trans hs.1,fun hm=>hs.2 (ct0.E9 s h hm)⟩
lemma U9 {s:cs8} {b:Bool} {t:A8} (hl:(b :: t).length≤ s.cs7.card) :
  used s (b :: t)∈(run s t).cs7 :=
 ct0.aa0 (by rw [A02] at hl;omega) b
lemma aa9 {n:ℕ} {s:cs8} (hs:Std n s) {h:A8} (h0:h≠ [])
  (hl:h.length≤ s.cs7.card):1≤ used s h∧ used s h≤ n∧ used s h≠ mid n:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b t =>
  have hm:=U9 hl
  have h1:=A38.1 ((as2 hs t).1 hm)
  exact ⟨h1.1,h1.2,fun he=>(as2 hs t).2 (he ▸ hm)⟩
lemma bw8 (n:ℕ) (s:cs8) (b:Bool) (t:A8) (hl:(b :: t).length≤ s.cs7.card) :
  qn n (run s (b :: t)) =
   if mid n < used s (b :: t) then qn n (run s t)-1 else qn n (run s t):=by
 have hm:=U9 hl
 have e:(run s (b :: t)).cs7=(run s t).cs7.erase (used s (b :: t)):=by
  simp only [run,ct0.S5,used]
 unfold qn
 rw [e,B98]
 split_ifs with h
 ·exact A24 (A11.2 ⟨hm,h⟩)
 ·rw [C11 fun hc=>h (A11.1 hc).2]
lemma ak1 (n:ℕ) (s:cs8):∀ h:A8,h.length≤ s.cs7.card →
  ct6 s (qn n s) h=qn n (run s h)
 | [],_=>rfl
 | b :: t,hl=>by
   have ih:=ak1 n s t (by rw [A02] at hl;omega)
   have hm:=U9 hl
   have e:used s (b :: t)∈(run s t).cs7.filter (mid n < ·)↔ mid n < used s (b :: t):=by
    rw [A11];exact ⟨fun h=>h.2,fun h=>⟨hm,h⟩⟩
   rw [bw8 n s b t hl,ct6,ih,cc0]
   by_cases h:mid n < used s (b :: t)
   ·rw [A09 h];exact A09 (e.2 h)
   ·rw [A08 h];exact A08 fun hc=>h (e.1 hc)
lemma an3 (n:ℕ) (s:cs8) {h:A8} (h0:h≠ []) (hl:h.length≤ s.cs7.card) :
  ct7 s (qn n s) h↔ mid n < used s h:=by
 cases h with
 | nil=>exact absurd rfl h0
 | cons b t =>
  have hm:=U9 hl
  rw [ct7,ak1 n s t (by rw [A02] at hl;omega),cc0,
   A11]
  exact ⟨fun h=>h.2,fun h=>⟨hm,h⟩⟩
@[simp] lemma cs6 (ℓ:Bool):wv ℓ []=0:=by simp [wv]
lemma ah7 (ℓ b:Bool) (t:A8):wv ℓ (b :: t)=wv ℓ t+if b=ℓ then 1 else -1:=by
 simp only [wv,List.map_cons,List.sum_cons];ring
lemma cc4 (ℓ:Bool) (z t:A8):wv ℓ (z ++ t)=wv ℓ z+wv ℓ t:=by
 simp [wv]
lemma aj4 (ℓ:Bool) (z:A8):wv ℓ z=cs9.wlk (fun _=>ℓ) 0 z:=by
 induction z with
 | nil=>simp [cs9.wlk]
 | cons b t ih=>rw [ah7,cs9.O4 (A33 _),ih];rfl
lemma ce2 (ℓ:Bool) (z:A8) : |wv ℓ z| ≤ z.length:=by
 rw [aj4];simpa [cs9.el] using cs9.bz7 (ε:=fun _=>ℓ) (m:=0) z
lemma Y4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ I8 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y4 n s ℓ t
   rw [I8];split_ifs <;> linarith
lemma Y7 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ ab7 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y7 n s ℓ t
   rw [ab7];split_ifs <;> linarith
lemma cq2 {n:ℕ} {s:cs8} {i:ℕ} (hi:i∈ s.cs7) (h:mid n < i):1≤ qn n s :=
 B08.2 ⟨i,A11.2 ⟨hi,h⟩⟩
lemma bh4 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool):∀ h:A8,
  h.length≤ s.cs7.card →
  bl n (run s h)=bl n s+wv ℓ h/2-I8 n s ℓ h+ab7 n s ℓ h
 | [],_=>by simp [run,I8,ab7]
 | b :: t,hl=>by
   have hl':t.length+1≤ s.cs7.card:=by simpa using hl
   have ih:=bh4 hs ℓ t (by omega)
   have hb:=(aa9 hs (by simp) hl).2.2
   have hc:(((run s (b :: t)).cs7.card:ℕ):ℝ)=(run s t).cs7.card-1:=by
    rw [ct0.E4,ct0.E4,A02]
    rw [A43 hl',A43 (by omega)];push_cast;ring
   have hq:(qn n (run s (b :: t)):ℝ) =
     qn n (run s t)-if mid n < used s (b :: t) then 1 else 0:=by
    rw [bw8 n s b t hl]
    split_ifs with h
    ·rw [A43 (cq2 (U9 hl) h)];simp
    ·simp
   unfold bl at ih ⊢
   rw [hc,hq,ah7,I8,ab7]
   rcases lt_or_gt_of_ne hb with h | h
   ·rw [A08 (by omega:¬ mid n < used s (b :: t))]
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
   ·rw [A09 h]
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
end B9
open B9 in
lemma std:bo8:=fun n s hs h hl =>
 ⟨as2 hs h,ak1 n s h hl,fun h0=>an3 n s h0 hl,fun ℓ=>bh4 hs ℓ h hl⟩
namespace B9
lemma az1 (ℓ:Bool) (s:cs8):ld (!ℓ) s=-ld ℓ s:=by
 unfold ld;rw [ct0.V6];ring
lemma cg5 (ℓ b:Bool):sg ℓ*sg b=if b=ℓ then 1 else -1:=by
 cases ℓ <;> cases b <;> simp [sg]
lemma W2 (ℓ b:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (b :: t))=ld ℓ (run s t)+(if b=ℓ then 1 else -1)*used s (b :: t):=by
 rw [← cg5]
 simp only [ld,run,used,ct0.U8];ring
def dev (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>dev n s ℓ t+(if b=ℓ then 1 else -1)*((used s (b :: t):ℝ)-mid n)
def wrong (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>wrong n s ℓ t+if (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
   then |(used s (b :: t):ℝ)-mid n| else 0
def right (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>right n s ℓ t+if (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
   then 0 else |(used s (b :: t):ℝ)-mid n|
lemma W8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ wrong n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=W8 n s ℓ t
   have:=A29 ((used s (b :: t):ℝ)-mid n)
   rw [wrong];split_ifs <;> linarith
lemma aw2 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ right n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=aw2 n s ℓ t
   have:=A29 ((used s (b :: t):ℝ)-mid n)
   rw [right];split_ifs <;> linarith
lemma cc8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,dev n s ℓ z=right n s ℓ z-wrong n s ℓ z
 | []=>by simp [dev,right,wrong]
 | b :: t=>by
   have ih:=cc8 n s ℓ t
   rw [dev,right,wrong]
   rcases B11 (used s (b :: t)) (mid n) with h | h | h
   ·have h':(used s (b :: t):ℝ)-mid n<0:=sub_neg.2 (by exact_mod_cast h)
    rw [B37 h']
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
   ·simp [h];linarith
   ·have h':0<(used s (b :: t):ℝ)-mid n:=sub_pos.2 (by exact_mod_cast h)
    rw [A75 h']
    cases b <;> cases ℓ <;> simp [h,A67.2 h.le] <;> linarith
lemma at8 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,
  ld ℓ (run s z)=ld ℓ s+mid n*wv ℓ z+dev n s ℓ z
 | []=>by simp [run,dev]
 | b :: t=>by
   rw [W2,at8 n s ℓ t,ah7,dev];ring
lemma cp9 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8) :
  ld ℓ (run s z)=ld ℓ s+mid n*wv ℓ z+right n s ℓ z-wrong n s ℓ z:=by
 rw [at8,cc8];ring
lemma cc3 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8) :
  ld ℓ s+mid n*wv ℓ z-wrong n s ℓ z≤ ld ℓ (run s z):=by
 rw [cp9];linarith [aw2 n s ℓ z]
lemma af5 {ℓ:Bool} {s:cs8} (h:0≤ ld ℓ s):0≤ ed ℓ s:=by
 by_cases h0:s.lead=0
 ·rw [ed,ct0.al8 h0];simp
 ·exact am1 s ℓ h h0
lemma an2 (ℓ:Bool) (s:cs8) (t:A8) :
  ct1 s (ℓ :: t)=ed ℓ (run s (ℓ :: t)):=rfl
lemma ae7 (ℓ:Bool) (s:cs8) (t:A8) :
  ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=by
 simp only [ct1,ed,ct0.V6];ring
lemma R8 {ℓ:Bool} {s:cs8} {t:A8} (h:0≤ ld ℓ (run s (ℓ :: t))) :
  0≤ ct1 s (ℓ :: t):=af5 h
lemma ag6 {ℓ:Bool} {s:cs8} {t:A8}
  (h:0≤ ld ℓ (run s ((!ℓ) :: t))):ct1 s ((!ℓ) :: t)≤0:=by
 rw [ae7];linarith [af5 h]
@[simp] lemma ac5 (s:cs8) (ℓ:Bool):ct2 s ℓ []:=fun _ ht h0 =>
 absurd (A72.1 ht) h0
lemma al7 {s:cs8} {ℓ:Bool} {t z:A8} (h:ct2 s ℓ z) (ht:t <:+ z) :
  ct2 s ℓ t:=fun u hu h0=>h u (hu.trans ht) h0
lemma M8 {s:cs8} {ℓ b:Bool} {t:A8} :
  ct2 s ℓ (b :: t)↔ ct2 s ℓ t∧0 < ld ℓ (run s (b :: t)):=by
 refine ⟨fun h=>⟨al7 h (A10 b t),h _ A06 (by simp)⟩,
  fun h u hu h0=>?_⟩
 rcases A48.1 hu with rfl | hu
 ·exact h.2
 ·exact h.1 u hu h0
lemma E0 {s:cs8} {ℓ:Bool} {t:A8} (h0:0≤ ld ℓ s) (h:ct2 s ℓ t) :
  0≤ ld ℓ (run s t):=by
 cases t with
 | nil=>exact h0
 | cons b t=>exact (h _ A06 (by simp)).le
lemma an8 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool) {t:A8}
  (hl:t.length < s.cs7.card):ld ℓ (run s t) < ld ℓ (run s (ℓ :: t)):=by
 have h1:=(aa9 hs (h:=ℓ :: t) (by simp) (by simpa using hl)).1
 have h2:(1:ℝ)≤ used s (ℓ :: t):=by exact_mod_cast h1
 rw [W2,A09 rfl];linarith
lemma an7 {n:ℕ} {s:cs8} (hs:Std n s) {ℓ:Bool} (h0:0≤ ld ℓ s) {t:A8}
  (hl:t.length < s.cs7.card) (h:ct2 s ℓ t):ct2 s ℓ (ℓ :: t) :=
 M8.2 ⟨h,(E0 h0 h).trans_lt (an8 hs ℓ hl)⟩
lemma W0 {n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {h:A8} :
  ¬ E3 n s ℓ θ h↔ ¬ hit n s θ h∧ ct2 s ℓ h:=by
 unfold E3;tauto
lemma bv2 (n:ℕ) (s:cs8) (θ:ℝ):¬ hit n s θ []:=fun h=>h.1 rfl
lemma bn2 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ):¬ E3 n s ℓ θ [] :=
 W0.2 ⟨bv2 n s θ,ac5 s ℓ⟩
structure Vis (H n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop where
 len:z.length≤ H
 before:∀ t,t <:+ z→ t≠ z→ ¬ hit n s θ t∧ ct2 s ℓ t
 stop:E3 n s ℓ θ z∨ z.length=H
lemma ai3 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8) :
  Vis h.length n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 h) where
 len:=(cs9.I7 _ _ _).length_le
 before t ht hne:=W0.1
  (cs9.S7 ht hne t A06 (A33 _))
 stop:=by
  rcases cs9.aa1 (E3 n s ℓ θ) 0 h with h1 | h1
  ·exact Or.inr (by rw [h1.2])
  ·exact Or.inl h1.2.1
namespace Vis
variable {H n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {z:A8}
lemma unique {t u k:A8} (ht:Vis H n s ℓ θ t) (hu:Vis H n s ℓ θ u) (h1:t <:+ k)
  (h2:u <:+ k):t=u:=by
 have key:∀ {t u:A8},Vis H n s ℓ θ t→ Vis H n s ℓ θ u→ t <:+ u→ t=u:=by
  intro t u ht hu h
  by_contra hne
  rcases ht.stop with h3 | h3
  ·exact W0.2 (hu.before t h hne) h3
  ·exact hne (h.eq_of_length (B20 h.length_le (h3 ▸ hu.len)))
 rcases A46 h1 h2 with h | h
 ·exact key ht hu h
 ·exact (key hu ht h).symm
lemma aj6 (h:Vis H n s ℓ θ z) (ho:F9 n s ℓ θ z):z.length=H :=
 h.stop.resolve_left (W0.2 ho)
lemma bi6 {b:Bool} {t:A8} (h:Vis H n s ℓ θ (b :: t)):ct2 s ℓ t :=
 (h.before t (A10 b t) (by simp)).2
lemma bx7 {t:A8} (h:Vis H n s ℓ θ z) (hz:¬ spent n s θ z) (ht:t <:+ z) :
  ¬ hit n s θ t:=by
 by_cases he:t=z
 ·rw [he];exact hz
 ·exact (h.before t ht he).1
lemma be4 {t:A8} (h:Vis H n s ℓ θ z) (hz:¬ spent n s θ z) (ht:t <:+ z)
  (h0:t≠ []) (hr:used s t < mid n):ct1 s t < θ :=
 B09.1 fun hc=>h.bx7 hz ht ⟨h0,hr,hc⟩
lemma br8 (hs:Std n s) (h0:0≤ ld ℓ s) (hH:H≤ s.cs7.card)
  (h:Vis H n s ℓ θ z) (ha:¬ ct2 s ℓ z) :
  ∃ t,z=(!ℓ) :: t∧ ct2 s ℓ t∧0≤ ld ℓ (run s t)∧ ld ℓ (run s z)≤0:=by
 cases z with
 | nil=>exact absurd (ac5 s ℓ) ha
 | cons b t =>
  have hat:=h.bi6
  have hl:t.length < s.cs7.card:=by have:=h.len;rw [A02] at this;omega
  have hb:b=!ℓ:=by
   by_contra hb
   have:b=ℓ:=by cases b <;> cases ℓ <;> simp_all
   exact ha (this ▸ an7 hs h0 hl hat)
  exact ⟨t,by rw [hb],hat,E0 h0 hat,
   A67.1 fun hc=>ha (M8.2 ⟨hat,hc⟩)⟩
lemma R8 (hs:Std n s) (h0:0≤ ld ℓ s) (hH:H≤ s.cs7.card)
  (h:Vis H n s ℓ θ z) {t:A8} (ht:ℓ :: t <:+ z):0≤ ct1 s (ℓ :: t):=by
 have hl:t.length < s.cs7.card:=by
  have:=ht.length_le;have:=h.len;rw [A02] at *;omega
 have hat:ct2 s ℓ t:=(h.before t ((A10 ℓ t).trans ht) fun he=>by
  have:=ht.length_le;rw [he,A02] at this;omega).2
 exact B9.R8 (E0 h0 (an7 hs h0 hl hat))
end Vis
section Mean
variable {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
lemma F5 {f g:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→ f z≤ g z) :
  vE K n s ℓ θ f≤ vE K n s ℓ θ g :=
 cs9.C5 fun l hl=>H _ (by
  have h:=ai3 n s ℓ θ (l ++ [])
  rwa [show (l ++ []:A8).length=hz K n by rw [A31,hl]] at h)
lemma af3 {f g:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→ f z=g z) :
  vE K n s ℓ θ f=vE K n s ℓ θ g :=
 B20 (F5 fun z hz=>(H z hz).le) (F5 fun z hz=>(H z hz).ge)
lemma M6 (c:ℝ):vE K n s ℓ θ (fun _=>c)=c :=
 OMA.B8.C8 _ _ _
lemma Q7 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z+g z)=vE K n s ℓ θ f+vE K n s ℓ θ g:=cs9.C9 _ _ _ _
lemma cg0 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z-g z)=vE K n s ℓ θ f-vE K n s ℓ θ g:=cs9.V8 _ _ _ _
lemma K6 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>c*f z)=c*vE K n s ℓ θ f:=cs9.B7 _ _ _ _
lemma bp2 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z*c)=vE K n s ℓ θ f*c:=cs9.al4 _ _ _ _
lemma aj3 {f:A8→ ℝ} (H:∀ z,Vis (hz K n) n s ℓ θ z→0≤ f z) :
  0≤ vE K n s ℓ θ f:=by
 have:=F5 (f:=fun _=>0) H
 rwa [M6] at this
lemma af0 {f g:A8→ ℝ}
  (H:∀ h:A8,h.length=hz K n→ f (cs9.stp (E3 n s ℓ θ) 0 h)≤ g h) :
  vE K n s ℓ θ f≤ ex (hz K n) g :=
 cs9.C5 fun l hl=>H _ (by simpa using hl)
lemma cr3:vE K n s ℓ θ (wv ℓ)=0:=by
 have:=cs9.ch4 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53] using this
lemma ck9:vE K n s ℓ θ (fun z=>wv ℓ z^2)=vE K n s ℓ θ (fun z=>(z.length:ℝ)):=by
 have:=cs9.cn3 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53,cs9.tau,C22] using this
lemma ca5 :
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤30*vE K n s ℓ θ (fun z=>(z.length:ℝ)^2):=by
 have:=cs9.bk9 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
 simpa only [vE,ex,aj4,A53,cs9.tau,C22] using this
lemma cj1 (f:A8→ ℝ) (r:ℕ):vE K n s ℓ θ f=ex (hz K n+r) fun k =>
  f (cs9.stp (E3 n s ℓ θ) 0 (k.drop r)) :=
 (cs9.O1 (hz K n) r [] fun h=>f (cs9.stp (E3 n s ℓ θ) 0 h)).symm
end Mean
lemma bh5 (B:ℝ):∃ N:ℕ,1≤ N∧ ∀ n≥ N,1≤(n:ℝ)^(2/3:ℝ) ∧
  B*(n:ℝ)^(2/3:ℝ)≤ n:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/3:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 obtain ⟨N,hN⟩:=A92.1 (h.eventually_ge_atTop B)
 refine ⟨max N 1,A03 _ _,fun n hn=>?_⟩
 have h1:(1:ℝ)≤ n:=by exact_mod_cast (A03 _ _).trans hn
 refine ⟨A49 h1 (by norm_num),?_⟩
 have h2:=hN n ((A07 _ _).trans hn)
 have h3:(n:ℝ)=(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ):=by
  rw [← A21 (by linarith)];norm_num
 calc B*(n:ℝ)^(2/3:ℝ)≤(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ) :=
    A01 h2 (by positivity)
  _=n:=h3.symm
lemma ac9 (K n:ℕ):(hz K n:ℝ)≤ K*(n:ℝ)^(2/3:ℝ)+1 :=
 (B17 (by positivity)).le
lemma be9 (K n:ℕ):(K:ℝ)*(n:ℝ)^(2/3:ℝ)≤ hz K n:=B49 _
lemma ar4 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (p:ℕ→ Prop)
  [DecidablePred p] :
  (((Finset.Icc 1 n).filter p).card:ℝ)-ct4 n s≤(s.cs7.filter p).card:=by
 have h1:(Finset.Icc 1 n).filter p⊆ s.cs7.filter p ∪ (Finset.Icc 1 n \ s.cs7):=by
  intro i hi
  rw [A11] at hi
  by_cases hc:i∈ s.cs7 <;> simp [hi.2,hc,A38.1 hi.1]
 have h2:=(A47 h1).trans (B91 _ _)
 have h3:=B25 hs
 rw [A86] at h3
 have h4:(((Finset.Icc 1 n).filter p).card:ℝ) ≤
   (s.cs7.filter p).card+(Finset.Icc 1 n \ s.cs7).card:=by exact_mod_cast h2
 have h5:((Finset.Icc 1 n \ s.cs7).card:ℝ)+s.cs7.card=n:=by
  exact_mod_cast (by omega:(Finset.Icc 1 n \ s.cs7).card+s.cs7.card=n)
 unfold ct4;linarith
lemma room (K:ℕ) (κ:ℝ):∃ N:ℕ,1≤ N∧ ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s →
  hz K n+2≤(s.cs7.filter (· < mid n)).card ∧
  hz K n+2≤(s.cs7.filter (mid n < ·)).card∧ hz K n+2≤ s.cs7.card:=by
 obtain ⟨N,hN1,hN⟩:=bh5 (2*(κ+K+5))
 refine ⟨N,hN1,fun n s hn hs=>?_⟩
 obtain ⟨h1,h2⟩:=hN n hn
 have hzl:=ac9 K n
 have hlo:((Finset.Icc 1 n).filter (· < mid n)).card=mid n-1:=by
  have:(Finset.Icc 1 n).filter (· < mid n)=Finset.Ico 1 (mid n):=by
   ext i;simp only [A11,A38,B65];unfold mid;omega
  rw [this,B59]
 have hhi:((Finset.Icc 1 n).filter (mid n < ·)).card=n-mid n:=by
  have:(Finset.Icc 1 n).filter (mid n < ·)=Finset.Ioc (mid n) n:=by
   ext i;simp only [A11,A38,C01];unfold mid;omega
  rw [this,Nat.card_Ioc]
 have hm:=hs.2
 have a1:=ar4 hs.1 (· < mid n)
 have a2:=ar4 hs.1 (mid n < ·)
 rw [hlo] at a1
 rw [hhi] at a2
 have b1:(n:ℝ)/2≤((mid n-1:ℕ):ℝ)+1:=by
  have:n≤2*((mid n-1)+1):=by unfold mid;omega
  have:(n:ℝ)≤2*(((mid n-1:ℕ):ℝ)+1):=by exact_mod_cast this
  linarith
 have b2:(n:ℝ)/2≤((n-mid n:ℕ):ℝ)+2:=by
  have:n≤2*((n-mid n)+2):=by unfold mid;omega
  have:(n:ℝ)≤2*(((n-mid n:ℕ):ℝ)+2):=by exact_mod_cast this
  linarith
 have c1:hz K n+2≤(s.cs7.filter (· < mid n)).card:=by
  have:(hz K n:ℝ)+2≤(s.cs7.filter (· < mid n)).card:=by nlinarith
  exact_mod_cast this
 have c2:hz K n+2≤(s.cs7.filter (mid n < ·)).card:=by
  have:(hz K n:ℝ)+2≤(s.cs7.filter (mid n < ·)).card:=by nlinarith
  exact_mod_cast this
 exact ⟨c1,c2,c1.trans (Finset.card_filter_le _ _)⟩
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
lemma ap5 {κ κ':ℝ} {n:ℕ} {s:cs8} (hs:Early κ n s) {h:A8}
  (hl:h.length≤ s.cs7.card) (hk:(h.length:ℝ)≤ κ'*(n:ℝ)^(2/3:ℝ)) :
  Early (κ+κ') n (run s h) :=
 ⟨(ct0.E9 s h).trans hs.1,by rw [aa3 hl,add_mul];linarith [hs.2]⟩
lemma T9 {K n:ℕ} {κ:ℝ} {s:cs8} (hn:1≤ n) (hs:Early κ n s) {h:A8}
  (hl:h.length≤ s.cs7.card) (hk:h.length≤ hz K n):Early (κ+(K+1)) n (run s h):=by
 refine ap5 hs hl ?_
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast hn) (by norm_num)
 have h2:(h.length:ℝ)≤ hz K n:=by exact_mod_cast hk
 linarith [ac9 K n]
lemma ax3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card)
  (hr:h.length+1≤(s.cs7.filter (· < mid n)).card) :
  qn n (run s h)+1≤(run s h).cs7.card:=by
 have h1:(s.cs7.filter (· < mid n)).card ≤
   ((run s h).cs7.filter (· < mid n)).card+h.length:=by
  have hsub:s.cs7.filter (· < mid n) ⊆
    (run s h).cs7.filter (· < mid n) ∪ (s.cs7 \ (run s h).cs7):=by
   intro i hi
   rw [A11] at hi
   by_cases hc:i∈(run s h).cs7 <;> simp [hi,hc]
  have h2:=(A47 hsub).trans (B91 _ _)
  have h3:=B25 (ct0.E9 s h)
  rw [ct0.E4] at h3
  omega
 have h4:((run s h).cs7.filter (· < mid n)).card+qn n (run s h)≤(run s h).cs7.card:=by
  unfold qn
  rw [← Finset.card_union_of_disjoint]
  ·exact A47 (Finset.union_subset (B47 _ _)
    (B47 _ _))
  ·refine Finset.disjoint_left.2 fun i h5 h6=>?_
   have:=(A11.1 h5).2
   have:=(A11.1 h6).2
   omega
 omega
lemma bn7 {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
  (hr:hz K n+1≤(s.cs7.filter (· < mid n)).card) (hc:hz K n < s.cs7.card) :
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s:=by
 set H:=hz K n with hH
 have hex:∀ k:A8,k.length=s.cs7.card →
   Vis H n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H))) ∧
   cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H)) <:+ k:=fun k hk=>by
  have h1:(k.drop (s.cs7.card-H)).length=H:=by rw [B33,hk];omega
  exact ⟨by simpa only [h1] using ai3 n s ℓ θ (k.drop (s.cs7.card-H)),
   (cs9.I7 _ _ _).trans (A89 _ _)⟩
 have hq0:qn n s+1≤ s.cs7.card:=ax3 (h:=[]) (A33 _) (by
  simp only [A53];omega)
 have key:=switch s (qn n s) (fun h=>Vis H n s ℓ θ h∧ hit n s θ h) (Vis H n s ℓ θ)
  (fun h=>qn n (run s h)) hq0 ?_ ?_ ?_ ?_ ?_
 ·refine A19 (A61 ?_) key
  have hsplit:s.cs7.card=H+(s.cs7.card-H):=by omega
  rw [cj1 _ (s.cs7.card-H),← hH,← hsplit]
  refine Token.D4 fun k hk=>?_
  have hk':k.length=s.cs7.card:=by simpa using hk
  obtain ⟨hv,hs⟩:=hex k hk'
  set z:=cs9.stp (E3 n s ℓ θ) 0 (k.drop (s.cs7.card-H)) with hz
  by_cases hsp:hit n s θ z
  ·rw [Token.L7 (h:=z) hs hsp.1 ⟨hv,hsp⟩
    (fun h' h1 h2=>h2.1.unique hv h1 hs),B04,A70]
   ·exact A09 hsp
   ·intro t ht
    rw [A11] at ht
    have ht1:t <:+ k:=by simpa using ht.1
    have:t=z:=ht.2.1.unique hv ht1 hs
    exact absurd ⟨hv,hsp⟩ (ht.2.2 z (this ▸ A06))
  ·have hno:∀ h',h' <:+ k→ ¬ (Vis H n s ℓ θ h'∧ hit n s θ h'):=fun h' h1 h2 =>
    hsp (h2.1.unique hv h1 hs ▸ h2.2)
   rw [Token.ag4 fun h' h1 _=>hno h' h1,A84,Finset.sum_eq_single z]
   ·exact A08 hsp
   ·intro t ht hne
    rw [A11] at ht
    exact absurd (ht.2.1.unique hv (by simpa using ht.1) hs) hne
   ·intro hz'
    refine absurd (A11.2 ⟨by simpa using hs,hv,fun h' h1 =>
     hno h' (h1.trans hs)⟩) hz'
 ·rintro h ⟨hv,hh⟩
  refine ⟨hh.1,fun ha=>?_⟩
  have:=(an3 n s hh.1 (hv.len.trans hc.le)).1 ha
  have:=hh.2.1
  omega
 ·intro k hk
  obtain ⟨hv,hs⟩:=hex k hk
  exact ⟨_,⟨hs,hv⟩,fun t ht=>ht.2.unique hv ht.1 hs⟩
 ·exact fun k h₁ h₂ _ h1 h2 h3 h4=>h3.1.unique h4.1 h1 h2
 ·exact fun h t h1 h2 h3=>h2.unique h1.1 h3 A06
 ·intro h hv _
  have hl:=hv.len
  exact ⟨hl.trans_lt hc,(ak1 n s h (hl.trans hc.le)).le,
   ax3 (hl.trans hc.le) (by omega)⟩
end B9
open B9 in
lemma cr8:cl6:=fun K _ κ _=>by
 obtain ⟨N,_,hN⟩:=room K κ
 refine ⟨N,fun n s ℓ θ hn he _=>?_⟩
 obtain ⟨h1,_,h3⟩:=hN n s hn he
 exact bn7 (by omega) (by omega)
open B9 in
lemma start (hmid:X4):cn5:=fun κ hκ=>by
 obtain ⟨k₁,η,C,hk₁,hη,_,N₁,hN₁⟩:=hmid (κ+1) (by linarith)
 obtain ⟨N₂,hN₂1,hN₂⟩:=room 1 κ
 obtain ⟨N₃,_,hN₃⟩:=bh5 (1/(2*k₁))
 refine ⟨max C 0,max N₁ (max N₂ N₃),fun n s ℓ b hn he hs h0 h1=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn1,hn2,hn3⟩:=hn
 have hcard:0 < s.cs7.card:=by have:=(hN₂ n s hn2 he).2.2;omega
 have hp:=(hN₃ n hn3).1
 have hl:([b]:A8).length≤ s.cs7.card:=by simpa using hcard
 have hb:b=!ℓ:=by
  by_contra hb
  have hb':b=ℓ:=by cases b <;> cases ℓ <;> simp_all
  have:=an8 hs ℓ (t:=[]) (by simpa using hcard)
  rw [hb'] at h1
  simp only [run] at this h1
  linarith
 refine ⟨hb,as2 hs [b],?_⟩
 obtain ⟨u1,u2,-⟩:=aa9 hs (h:=[b]) (by simp) hl
 have e1:ld (!ℓ) (run s [b])=ct3 s b-ld ℓ s:=by
  rw [az1,W2,A08 (by rw [hb];cases ℓ <;> simp)]
  simp only [run,used];ring
 have u2':(ct3 s b:ℝ)≤ n:=by exact_mod_cast u2
 have l0:0≤ ld (!ℓ) (run s [b]):=by rw [az1];linarith
 have l1:ld (!ℓ) (run s [b])≤ n:=by rw [e1];linarith
 refine ⟨l0,l1,?_⟩
 have he1:Early (κ+1) n s:=⟨he.1,he.2.trans (by nlinarith)⟩
 have he2:Early (κ+1) n (run s [b]):=ap5 he hl (by simpa using hp)
 have hlead : |((run s [b]).lead:ℝ)| ≤ 2*k₁*(n:ℝ)^(4/3:ℝ):=by
  have e2 : |((run s [b]).lead:ℝ)| = ld (!ℓ) (run s [b]):=by
   rw [← A34 l0,ld,ct0.P9]
  rw [e2]
  refine l1.trans ?_
  have hn0:(0:ℝ)≤ n:=A04 n
  have h3:=(hN₃ n hn3).2
  have h4:(n:ℝ)^(4/3:ℝ)=(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ):=by
   rw [← A21 (by
    have:1≤ n:=hN₂1.trans hn2
    exact_mod_cast this)];norm_num
  have h6:(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)=n*n:=by
   have:1≤ n:=hN₂1.trans hn2
   have hpos:(0:ℝ) < n:=by exact_mod_cast this
   rw [← A21 hpos,← A21 hpos,← pow_two,← A16]
   norm_num
  rw [h4]
  set m:=(n:ℝ)^(2/3:ℝ)
  have hm0:0 < m:=by linarith
  have h7:1/(2*k₁)*n≤ m*m:=by
   refine B42 ?_ hm0
   rw [h6];nlinarith
  rw [A50,A82,A17 (by positivity)] at h7
  linarith
 have hq:=(hN₁ n (run s [b]) hn1 he2).1 hlead
 have hc:=((hN₁ n s hn1 he1).2 b).1 hq
 have h5:C*(n:ℝ)^(2/3:ℝ)≤ max C 0*(n:ℝ)^(2/3:ℝ) :=
  A01 (A07 _ _) (by positivity)
 rw [e1]
 linarith [(A44.1 hc).2]
end TwoBasket
end

/- Part: K3 -/
noncomputable section
namespace TwoBasket.K3
open OMA.B8 (A8 avg A9 V C8 M4)
open TwoBasket.cs9
open TwoBasket.ct0 (U8 V6 P9 H7 X7 E4 ag9
 E9 G7 aa0 O5 aj2)
def rt (n:ℕ):ℝ:=(n:ℝ)^(1/3:ℝ)
lemma br9 (n k:ℕ):rt n^k=(n:ℝ)^((k:ℝ)/3):=by
 rw [rt,← A16,← A25 (A04 n)];congr 1;ring
lemma rt3 (n:ℕ):rt n^3=n:=by rw [br9];norm_num
lemma rt2 (n:ℕ):(n:ℝ)^(2/3:ℝ)=rt n^2:=by rw [br9];norm_num
lemma rt4 (n:ℕ):(n:ℝ)^(4/3:ℝ)=rt n^4:=by rw [br9];norm_num
lemma cb7 (n:ℕ):(n:ℝ)^(-(1/3):ℝ)=(rt n)⁻¹:=by
 rw [rt,A51 (A04 n)]
lemma ar9 {a:ℝ} (ha:0 < a) (K:ℝ):∃ N:ℕ,∀ n≥ N,K≤(n:ℝ)^a :=
 A92.1
  (((B02 ha).comp A55).eventually_ge_atTop K)
lemma az8 (K:ℝ):∃ N:ℕ,∀ n≥ N,K≤ rt n:=ar9 (by norm_num) K
lemma cp8 {c:ℝ} (hc:0 < c):∃ N:ℕ,∀ n≥ N,(n:ℝ)^(6/5:ℝ)≤ c*rt n^4:=by
 obtain ⟨N,hN⟩:=ar9 (a:=2/15) (by norm_num) (1/c)
 refine ⟨max N 1,fun n hn=>?_⟩
 have h1:=hN n (A22 hn)
 have hn0:(0:ℝ) < n:=by exact_mod_cast (A14 hn)
 rw [← rt4,show (4/3:ℝ)=6/5+2/15 by norm_num,A21 hn0]
 rw [A17 hc] at h1
 nlinarith [B84 hn0 (6/5:ℝ)]
lemma cn0 (K:ℝ):∃ N:ℕ,∀ n≥ N,K*(n:ℝ)^(2/3:ℝ)≤(n:ℝ)^(5/6:ℝ):=by
 obtain ⟨N,hN⟩:=ar9 (a:=1/6) (by norm_num) K
 refine ⟨max N 1,fun n hn=>?_⟩
 have h1:=hN n (A22 hn)
 have hn0:(0:ℝ) < n:=by exact_mod_cast (A14 hn)
 rw [show (5/6:ℝ)=1/6+2/3 by norm_num,A21 hn0]
 exact A01 h1 (C23 hn0.le _)
lemma ac3 (ℓ:Bool) (F:Bool→ ℝ):avg F=(F ℓ+F (!ℓ))/2:=by
 cases ℓ <;> simp [avg,B39]
lemma eq_not_of_ne {b ℓ:Bool} (h:b≠ ℓ):b=!ℓ:=by
 revert h;cases b <;> cases ℓ <;> simp
lemma bb9 (ℓ:Bool):sg ℓ*sg ℓ=1:=by cases ℓ <;> simp [sg]
lemma ap6 (ℓ:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s (ℓ :: t))=ld ℓ (run s t)+ct3 (run s t) ℓ:=by
 simp only [ld,run,U8];linear_combination (ct3 (run s t) ℓ:ℝ)*bb9 ℓ
lemma ah8 (ℓ:Bool) (s:cs8) (t:A8) :
  ld ℓ (run s ((!ℓ) :: t))=ld ℓ (run s t)-ct3 (run s t) (!ℓ):=by
 simp only [ld,run,U8,V6]
 linear_combination -(ct3 (run s t) (!ℓ):ℝ)*bb9 ℓ
lemma bc8 (ℓ:Bool) (s:cs8) : |(s.lead:ℝ)| = |ld ℓ s| := (P9 ℓ _).symm
lemma ac5 (s:cs8) (ℓ:Bool):ct2 s ℓ []:=fun _ ht hne =>
 absurd (A72.1 ht) hne
lemma M8 {s:cs8} {ℓ b:Bool} {t:A8} :
  ct2 s ℓ (b :: t)↔ ct2 s ℓ t∧0 < ld ℓ (run s (b :: t)):=by
 constructor
 ·exact fun H=>⟨fun u hu=>H u (hu.trans (A10 b t)),
   H _ A06 (List.cons_ne_nil _ _)⟩
 ·rintro ⟨H,H'⟩ u hu hne
  rcases A48.1 hu with rfl | hu
  ·exact H'
  ·exact H u hu hne
lemma V7 {s:cs8} {ℓ:Bool} {t:A8} (H:ct2 s ℓ t) (h0:0≤ ld ℓ s) :
  0≤ ld ℓ (run s t):=by
 rcases eq_or_ne t [] with rfl | hne
 ·exact h0
 ·exact (H t A06 hne).le
lemma ac4 {s:cs8} {ℓ:Bool} {t:A8}:∀ l:A8,
  ct2 s ℓ (l ++ t)↔ ct2 s ℓ t∧ ct2 (run s t) ℓ l
 | []=>by simp [ac5]
 | b :: l=>by
   rw [A28,M8,M8,ac4 l,← A28,H7]
   tauto
def ends (s:cs8) (ℓ:Bool) (t:A8):Prop:=t≠ []∧ ld ℓ (run s t)≤0
lemma af7 {s:cs8} {ℓ:Bool} {t:A8}:live (ends s ℓ) 0 t↔ ct2 s ℓ t:=by
 simp only [live,ends,ct2,not_and,B09,A33,true_imp_iff]
open Classical in
lemma U6 (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):∀ l:A8,
  B6 s ℓ M (l ++ t) =
   B6 s ℓ M t+if ct2 s ℓ t then B6 (run s t) ℓ M l else 0
 | []=>by simp [B6]
 | b :: l=>by
   simp only [A28,B6,U6 s ℓ M t l,ac4,H7]
   by_cases h:ct2 s ℓ t <;> simp [h,add_assoc]
lemma R6 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,0≤ B6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have:=R6 s ℓ M t
   simp only [B6];split_ifs <;> linarith
lemma V0 {s:cs8} {ℓ:Bool} {M:ℝ} {t h:A8} (ht:t <:+ h) :
  B6 s ℓ M t≤ B6 s ℓ M h:=by
 obtain ⟨l,rfl⟩:=ht
 rw [U6]
 have:=R6 (run s t) ℓ M l
 split_ifs <;> linarith
lemma be1 (s:cs8) (ℓ:Bool) (M:ℝ) (b:Bool) (t:A8) :
  B6 s ℓ M (b :: t)≤ B6 s ℓ M t+1:=by
 simp only [B6];split_ifs <;> linarith
open Classical in
lemma ck7 (s:cs8) (ℓ:Bool) (M δ:ℝ) (k:A8) :
  X6 0 (fun t=>if ld ℓ (run s t)≤ M then δ else 0) (stp (ends s ℓ) 0 k) =
   δ*B6 s ℓ M k:=by
 rw [← bl4]
 induction k with
 | nil=>simp [X6,B6]
 | cons b k ih =>
  rw [ac2 (A33 _),ih]
  simp only [af7,B6]
  by_cases h1:ct2 s ℓ k <;> by_cases h2:ld ℓ (run s k)≤ M <;> simp [h1,h2];ring
def ak9 (n:ℕ) (M:ℝ) (ℓ:Bool) (m:ℕ) (s:cs8):Prop :=
 ∀ t:A8,t.length < m→(∀ b,(ct3 (run s t) b:ℝ)≤ n) ∧
  (0≤ ld ℓ (run s t)→ ld ℓ (run s t)≤ M →
   (∀ b,9/20*(n:ℝ)≤ ct3 (run s t) b∧(ct3 (run s t) b:ℝ)≤11/20*n) ∧
   M * |(ct3 (run s t) ℓ:ℝ)-ct3 (run s t) (!ℓ)| ≤ (n:ℝ)^2/10)
lemma ak9.after {n m m':ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} {t:A8} (H:ak9 n M ℓ m s)
  (hm:m'+t.length≤ m):ak9 n M ℓ m' (run s t):=fun u hu=>by
 rw [← H7];exact H _ (by rw [A56];omega)
def pot (M d:ℝ):ℝ:=if d≤ M then d*(2*M-d) else M^2
lemma ay8 (M d:ℝ):pot M d≤ M^2:=by
 unfold pot;split_ifs <;> nlinarith [A35 (M-d)]
lemma ce6 {n M x i₁ i₂:ℝ} (hn:0≤ n) (hx:0≤ x) (hxM:x≤ M)
  (h1:9/20*n≤ i₁) (h1':i₁≤11/20*n) (h2:9/20*n≤ i₂)
  (hD:M * |i₁-i₂| ≤ n^2/10) :
  (pot M (x+i₁)+pot M (x-i₂))/2≤ pot M x-n^2/10:=by
 have hs1:(9/20*n)^2≤ i₁^2:=by gcongr
 have hs2:(9/20*n)^2≤ i₂^2:=by gcongr
 have e2:pot M (x-i₂)=(x-i₂)*(2*M-(x-i₂)):=A09 (by linarith)
 have e0:pot M x=x*(2*M-x):=A09 hxM
 rw [e2,e0]
 by_cases h:x+i₁≤ M
 ·rw [pot,A09 h]
  have:(M-x)*(i₁-i₂)≤ n^2/10:=by
   calc (M-x)*(i₁-i₂)≤(M-x) * |i₁-i₂| :=
      A00 (A30 _) (by linarith)
    _≤ M * |i₁-i₂| := A01 (by linarith) (A29 _)
    _≤ _:=hD
  nlinarith
 ·rw [pot,A08 h]
  have hz:0≤(M-x)*(2*i₂-(M-x)):=A13 (by linarith) (by linarith)
  nlinarith
lemma bm9 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hM:(n:ℝ)≤ M)
  (h0:0≤ ld ℓ s) :
  (n:ℝ)^2/10*ex m (B6 s ℓ M)≤ pot M (ld ℓ s)+3*M*n:=by
 have hn:(0:ℝ)≤ n:=A04 n
 have key:=ax8 (ends s ℓ) (n:=m) (h:=[]) (f:=fun t=>pot M (ld ℓ (run s t)))
  (c:=fun t=>if ld ℓ (run s t)≤ M then (n:ℝ)^2/10 else 0) (by
   intro l hl hlive
   rw [A31] at *
   have hx:=V7 (af7.1 hlive) h0
   rw [ac3 ℓ,ap6,ah8]
   obtain ⟨-,Hl⟩:=H l hl
   split_ifs with h
   ·obtain ⟨Hc,HD⟩:=Hl hx h
    linarith [ce6 hn hx h (Hc ℓ).1 (Hc ℓ).2 (Hc !ℓ).1 HD]
   ·rw [show pot M (ld ℓ (run s l))=M^2 from A08 h]
    linarith [ay8 M (ld ℓ (run s l)+ct3 (run s l) ℓ),
     ay8 M (ld ℓ (run s l)-ct3 (run s l) (!ℓ))])
 simp only [A53,ck7,B7] at key
 have low:-(3*M*n)≤ A9 m [] fun k=>pot M (ld ℓ (run s (stp (ends s ℓ) 0 k))):=by
  refine af2 fun k hk=>?_
  rw [A31]
  have hlow:-(n:ℝ)≤ ld ℓ (run s (stp (ends s ℓ) 0 k)):=by
   rcases aa1 (ends s ℓ) 0 k with ⟨h1,h2⟩ | ⟨h1,h2,-⟩
   ·rw [h2];linarith [V7 (af7.1 h1) h0]
   ·obtain ⟨b,t,e⟩:=B23 h2.1
    have hlt:=S7 (T:=ends s ℓ) (m:=0) (k:=k) (t:=t)
     (e ▸ A10 b t) (by rw [e];exact (B72 b t).symm)
    have hlen:t.length < m:=by
     have:=(I7 (ends s ℓ) 0 k).length_le
     rw [e,A02] at this;omega
    have hx:=V7 (af7.1 hlt) h0
    have hc:=(H t hlen).1
    rw [e]
    by_cases hb:b=ℓ
    ·subst hb;rw [ap6];linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) b)]
    ·obtain rfl:=eq_not_of_ne hb
     rw [ah8];linarith [hc !ℓ]
  unfold pot
  split_ifs with h <;> nlinarith
 simp only [ex]
 have e:A9 m [] (fun h=>B6 s ℓ M h)=A9 m [] (B6 s ℓ M):=rfl
 simp only [run] at key
 linarith
lemma be7 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h0:0≤ ld ℓ s) (h2:ld ℓ s≤2*n) :
  ex m (B6 s ℓ M)≤70*(M/n):=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have key:=bm9 H hM h0
 have:pot M (ld ℓ s)≤4*M*n:=by unfold pot;split_ifs <;> nlinarith
 rw [← B36,A18 hn']
 refine B82 ?_ hn'
 nlinarith
lemma be2 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h0:0≤ ld ℓ s):ex m (B6 s ℓ M)≤70*(M/n)^2:=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have key:=bm9 H hM h0
 have:=ay8 M (ld ℓ s)
 rw [B99,← B36,A18 (by positivity)]
 nlinarith
lemma ah4 {n:ℕ} {M:ℝ} (hn:0 < n) (hM:(n:ℝ)≤ M):1≤ M/n:=by
 rw [A18 (by exact_mod_cast hn)];linarith
lemma cg8 {n:ℕ} {M:ℝ} {ℓ:Bool} (hn:0 < n) (hM:(n:ℝ)≤ M) (j:ℕ) :
  ∀ (m:ℕ) (s:cs8),ak9 n M ℓ m s→0≤ ld ℓ s →
   ex m (Set.indicator {h | 2*j*140*(M/n)^2 < B6 s ℓ M h} fun _=>1) ≤
    (1/2)^j:=by
 have hρ:=ah4 hn hM
 set a:ℝ:=280*(M/n)^2 with ha
 have ha1:280≤ a:=by nlinarith
 induction j with
 | zero=>intro m s _ _;rw [pow_zero];exact aj9 m [] _
 | succ j ih =>
  intro m s H h0
  set T:A8→ Prop:=fun t=>a-1 < B6 s ℓ M t with hT
  set A:Set A8:={h | 2*((j+1:ℕ):ℝ)*140*(M/n)^2 < B6 s ℓ M h} with hA
  have hAe:∀ h,h∈ A↔(j+1)*a < B6 s ℓ M h:=fun h=>by
   rw [hA,Set.mem_ofPred_eq,ha];push_cast;ring_nf
  have hj:(0:ℝ)≤ j*a:=by positivity
  have step:ex m (A.indicator fun _=>1)≤(1/2)^j*pr m [] {k | T k}:=by
   unfold ex pr
   rw [bo7 T,← B7]
   refine C5 fun k hk=>?_
   rw [A31,A53,A84]
   rcases aa1 T 0 k with ⟨h1,h2⟩ | ⟨h1,h2,-⟩
   ·have hk':¬ T k:=h1 k A06 (A33 _)
    have:k ∉ A:=by rw [hAe];simp only [hT,A67] at hk' ⊢;nlinarith
    rw [h2,cont,hk,Nat.sub_self,bp8,A23 this]
    exact A13 (by positivity) (F3 _ _)
   ·set t:=stp T 0 k with ht
    have hts:t <:+ k:=I7 T 0 k
    have hTk:T k:=B18 h2 (V0 hts)
    rw [A15 (show k∈ {k | T k} from hTk),A74]
    have hle:B6 s ℓ M t≤ a:=by
     rcases eq_or_ne t [] with e | hne
     ·rw [e];simp only [B6];linarith
     ·obtain ⟨b,u,e⟩:=B23 hne
      have:=S7 (T:=T) (m:=0) (k:=k) (t:=u)
       (by rw [← ht,e];exact A10 b u)
       (by rw [← ht,e];exact (B72 b u).symm) u A06 (A33 _)
      simp only [hT,A67] at this
      rw [e];linarith [be1 s ℓ M b u]
    rw [cont,X7]
    by_cases hal:ct2 s ℓ t
    ·refine A19 (C5 fun l _=>?_) (ih (m-t.length) (run s t)
      (H.after (by have:=hts.length_le;omega)) (V7 hal h0))
     rw [A31]
     by_cases hm:l ++ t∈ A
     ·have hm':=(hAe _).1 hm
      rw [U6,A09 hal] at hm'
      rw [A15 hm,A15]
      show 2*(j:ℝ)*140*(M/n)^2 < B6 (run s t) ℓ M l
      have:2*(j:ℝ)*140*(M/n)^2=j*a:=by rw [ha];ring
      rw [this];linarith
     ·rw [A23 hm];exact F3 _ _
    ·refine A19 (W7 (c:=0) fun l _=>?_) (by positivity)
     rw [A31,A23]
     rw [hAe,U6,A08 hal];linarith
  have half:pr m [] {k | T k}≤1/2:=by
   have h1:=cg7 (n:=m) (h:=[]) (f:=B6 s ℓ M) (a-1)
    fun l _=>R6 _ _ _ _
   have h2:pr m [] {k | T k}≤ pr m [] {k | a-1≤ B6 s ℓ M k} :=
    ad3 fun l _ (h:T _)=>le_of_lt h
   have h3:=be2 H hn hM h0
   unfold ex at h3
   nlinarith [ak4 m [] {k | a-1≤ B6 s ℓ M k}]
  calc _≤ _:=step
   _≤(1/2)^j*(1/2):=by gcongr
   _=_:=(A54 _ _).symm
lemma cm4 {n:ℕ} {M:ℝ} {ℓ:Bool} (hn:0 < n) (hM:(n:ℝ)≤ M) :
  ∀ (m:ℕ) (s:cs8),ak9 n M ℓ m s→0≤ ld ℓ s →
   ex m (fun h=>B6 s ℓ M h^2)≤(140*(M/n)^2+1)*ex m (B6 s ℓ M):=by
 intro m
 induction m with
 | zero=>intro s _ _;simp [ex,B6]
 | succ m ih =>
  intro s H h0
  rw [ct0.bk8,ct0.bk8]
  have step:∀ b,ex m (fun h=>B6 s ℓ M (h ++ [b])^2) ≤
    (140*(M/n)^2+1)*ex m (fun h=>B6 s ℓ M (h ++ [b])):=by
   intro b
   set c:ℝ:=B6 s ℓ M [b] with hc
   have hc01:c=0∨ c=1:=by
    rw [hc];simp only [B6];split_ifs <;> simp
   by_cases hal:ct2 s ℓ [b]
   ·simp only [U6,A09 hal,← hc]
    have hN:ak9 n M ℓ m (run s [b]):=H.after (by simp)
    have h1:=ih (run s [b]) hN (V7 hal h0)
    have h2:=be2 hN hn hM (V7 hal h0)
    unfold ex at *
    have e1:A9 m [] (fun h=>(c+B6 (run s [b]) ℓ M h)^2) =
      c^2+2*c*A9 m [] (B6 (run s [b]) ℓ M) +
       A9 m [] (fun h=>B6 (run s [b]) ℓ M h^2):=by
     rw [← B7,← C8 m [] (c^2),← cs9.C9,
      ← cs9.C9]
     exact cs9.D4 fun l _=>by ring
    have e2:A9 m [] (fun h=>c+B6 (run s [b]) ℓ M h) =
      c+A9 m [] (B6 (run s [b]) ℓ M):=by
     rw [cs9.C9,C8]
    rw [e1,e2]
    rcases hc01 with h | h <;> rw [h] <;> nlinarith
   ·simp only [U6,A08 hal,← hc,A70]
    unfold ex
    rw [C8,C8]
    rcases hc01 with h | h <;> rw [h] <;> nlinarith [A35 (M/n)]
  have:=step true
  have:=step false
  simp only [avg];linarith
lemma bc5 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,D6 s ℓ M h≤ B6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have ih:=bc5 s ℓ M t
   simp only [D6,B6]
   split_ifs with h1 h2 h2
   ·linarith
   ·exact absurd ⟨(M8.1 h1.2.1).1,(h1.2.2 t A06).le⟩ h2
   ·linarith
   ·linarith
lemma ab3 (s:cs8) (ℓ:Bool) (M:ℝ):∀ h,0≤ D6 s ℓ M h
 | []=>A12
 | b :: t=>by
   have:=ab3 s ℓ M t
   simp only [D6];split_ifs <;> linarith
lemma av5 {s:cs8} {ℓ:Bool} {M:ℝ} {t:A8}:∀ {h:A8},t <:+ h →
  D6 s ℓ M t≤ D6 s ℓ M h
 | [],ht=>by rw [A72.1 ht]
 | b :: h,ht=>by
   rcases A48.1 ht with rfl | ht
   ·exact A12
   ·refine (av5 ht).trans ?_
    simp only [D6];split_ifs <;> linarith
open Classical in
lemma ar8 {s:cs8} {ℓ:Bool} {M:ℝ} (h0:ld ℓ s < M)
  (h1:0 < ld ℓ (run s [ℓ])):∀ l:A8,
  D6 s ℓ M (l ++ [ℓ])=D6 (run s [ℓ]) ℓ M l
 | []=>by cases ℓ <;> simp [D6]
 | b :: l=>by
   have hal:ct2 s ℓ [ℓ]:=M8.2 ⟨ac5 _ _,h1⟩
   have e:(∀ u,u <:+ l ++ [ℓ]→ ld ℓ (run s u) < M) ↔
     ∀ u,u <:+ l→ ld ℓ (run (run s [ℓ]) u) < M:=by
    constructor
    ·intro H u hu
     rw [← H7];exact H _ ((List.suffix_append_inj_of_length_eq rfl).2 ⟨hu,rfl⟩)
    ·intro H u hu
     rcases List.suffix_concat_iff.1 hu with rfl | ⟨v,rfl,hv⟩
     ·exact h0
     ·rw [H7];exact H v hv
   have e2:ct2 s ℓ (b :: l ++ [ℓ])↔ ct2 (run s [ℓ]) ℓ (b :: l):=by
    rw [ac4];simp [hal]
   rw [A28] at e2
   simp only [A28,D6,ar8 h0 h1 l]
   congr 1
   exact if_congr (by rw [e,e2]) rfl rfl
def leaves (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):Prop:=ends s ℓ t∨ M≤ ld ℓ (run s t)
lemma bc3 {s:cs8} {ℓ:Bool} {M:ℝ} {t:A8} :
  live (leaves s ℓ M) 0 t↔ ct2 s ℓ t∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M:=by
 rw [← af7]
 simp only [live,leaves,not_or,B09,A33,true_imp_iff]
 exact ⟨fun H=>⟨fun u hu=>(H u hu).1,fun u hu=>(H u hu).2⟩,
  fun H u hu=>⟨H.1 u hu,H.2 u hu⟩⟩
lemma au9 {s:cs8} {ℓ:Bool} {M:ℝ}:∀ {t:A8},live (leaves s ℓ M) 0 t →
  B6 s ℓ M t=t.length
 | [],_=>by simp [B6]
 | b :: t,H=>by
   have H':=bc3.1 H.tail
   simp only [B6,au9 H.tail,A02]
   rw [A09 ⟨H'.1,(H'.2 t A06).le⟩];push_cast;ring
open Classical in
lemma bz2 {n m:ℕ} {M:ℝ} {ℓ:Bool} {s:cs8} (H:ak9 n M ℓ m s) (hn:0 < n)
  (hM:(n:ℝ)≤ M) (h1:9/20*(n:ℝ)≤ ld ℓ s) (h2:ld ℓ s≤31/20*n)
  (hA:32*(n:ℝ)≤ M) (hm:110*(M/n)^2≤ m) :
  1/10*(M/n)≤ ex m (D6 s ℓ M):=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have h0:0≤ ld ℓ s:=by linarith
 have hρ:=ah4 hn hM
 have hm0:(0:ℝ) < m:=by nlinarith
 set g:ℝ→ ℝ:=fun d=>d*(M-d)/(2*(n:ℝ)^2) with hg
 have key:=bc0 (leaves s ℓ M) (n:=m) (h:=[])
  (f:=fun t=>D6 s ℓ M t+g (ld ℓ (run s t))+if ct2 s ℓ t then 0 else 1) (by
   intro l hl hlive
   rw [A31] at *
   obtain ⟨hal,hlt⟩:=bc3.1 hlive
   have hx:=V7 hal h0
   have hxM:=hlt l A06
   obtain ⟨-,Hl⟩:=H l hl
   obtain ⟨Hc,HD⟩:=Hl hx hxM.le
   rw [ac3 ℓ]
   have a1:D6 s ℓ M (ℓ :: l)=D6 s ℓ M l:=by
    simp only [D6];rw [A08 (by cases ℓ <;> simp)];ring
   have a2:D6 s ℓ M ((!ℓ) :: l)+(if ct2 s ℓ ((!ℓ) :: l) then (0:ℝ) else 1) =
     D6 s ℓ M l+1:=by
    simp only [D6]
    by_cases h:ct2 s ℓ ((!ℓ) :: l)
    ·rw [A09 h,A09 ⟨trivial,h,hlt⟩];ring
    ·rw [A08 h,A08 (fun h'=>h h'.2.1)];ring
   have a3:(0:ℝ)≤ if ct2 s ℓ (ℓ :: l) then (0:ℝ) else 1:=by split_ifs <;> norm_num
   have a4:g (ld ℓ (run s l)) ≤
     (g (ld ℓ (run s (ℓ :: l)))+g (ld ℓ (run s ((!ℓ) :: l))))/2+1/2:=by
    rw [ap6,ah8]
    set x:=ld ℓ (run s l)
    obtain ⟨c1,c1'⟩:=Hc ℓ
    obtain ⟨c2,c2'⟩:=Hc !ℓ
    set i₁:ℝ:=(ct3 (run s l) ℓ:ℝ)
    set i₂:ℝ:=(ct3 (run s l) (!ℓ):ℝ)
    have s1:i₁^2≤(11/20*n)^2:=by gcongr
    have s2:i₂^2≤(11/20*n)^2:=by gcongr
    have s3:-((n:ℝ)^2/10)≤(i₁-i₂)*(M-2*x):=by
     have : |(i₁-i₂)*(M-2*x)| ≤ M * |i₁-i₂| := by
      rw [C14,B29]
      exact A01 (A44.2 ⟨by linarith,by linarith⟩) (A29 _)
     linarith [C12 ((i₁-i₂)*(M-2*x))]
    simp only [hg]
    have:((x+i₁)*(M-(x+i₁))/(2*(n:ℝ)^2) +
      (x-i₂)*(M-(x-i₂))/(2*(n:ℝ)^2))/2+1/2-x*(M-x)/(2*(n:ℝ)^2)
      = ((i₁-i₂)*(M-2*x)-i₁^2-i₂^2+2*(n:ℝ)^2)/(4*(n:ℝ)^2):=by
     field_simp;ring
    have h5:0≤((i₁-i₂)*(M-2*x)-i₁^2-i₂^2+2*(n:ℝ)^2) /
      (4*(n:ℝ)^2):=B60 (by nlinarith) (by positivity)
    linarith
   rw [A09 hal]
   linarith)
 have up:A9 m [] (fun k=>D6 s ℓ M (stp (leaves s ℓ M) 0 k) +
   g (ld ℓ (run s (stp (leaves s ℓ M) 0 k))) +
    if ct2 s ℓ (stp (leaves s ℓ M) 0 k) then 0 else 1) ≤
   A9 m [] (fun k=>D6 s ℓ M k+(M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k+1)):=by
  refine cs9.C5 fun k hk=>?_
  rw [A31]
  have b1:D6 s ℓ M (stp (leaves s ℓ M) 0 k)≤ D6 s ℓ M k :=
   av5 (I7 _ _ _)
  have b3:(if ct2 s ℓ (stp (leaves s ℓ M) 0 k) then (0:ℝ) else 1)≤1:=by
   split_ifs <;> norm_num
  have b2:g (ld ℓ (run s (stp (leaves s ℓ M) 0 k))) ≤
    M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k:=by
   rcases aa1 (leaves s ℓ M) 0 k with ⟨h3,h4⟩ | ⟨-,h4,-⟩
   ·rw [h4,au9 h3,hk]
    have:M^2/(8*(n:ℝ)^2*m)*m=(M^2/4)/(2*(n:ℝ)^2):=by
     field_simp;ring
    rw [this]
    exact A79 (by nlinarith [A35 (M-2*ld ℓ (run s k))])
     (by positivity)
   ·refine A19 (b:=0) (B93 ?_ (by positivity))
     (A13 (by positivity) (R6 _ _ _ _))
    rcases h4 with ⟨-,h4⟩ | h4
    ·exact mul_nonpos_of_nonpos_of_nonneg h4 (by linarith)
    ·exact A57 (by linarith) (by linarith)
  linarith
 have e1:A9 m [] (fun k=>D6 s ℓ M k +
   (M^2/(8*(n:ℝ)^2*m)*B6 s ℓ M k+1))=A9 m [] (D6 s ℓ M) +
    (M^2/(8*(n:ℝ)^2*m)*A9 m [] (B6 s ℓ M)+1):=by
  rw [cs9.C9,cs9.C9,B7,C8]
 rw [e1] at up
 have low:=be7 H hn hM h0 (by linarith)
 simp only [A53,D6,A09 (ac5 s ℓ),run] at key
 have g0:9/40*(M/n-31/20)≤ g (ld ℓ s):=by
  have:9/40*(M/n-31/20)=(9/20*n)*(M-31/20*n)/(2*(n:ℝ)^2):=by
   field_simp;ring
  rw [this]
  refine A79 ?_ (by positivity)
  exact A76 h1 (by linarith) (by linarith) h0
 have e3:M^2/(8*(n:ℝ)^2*m)*(70*(M/n))≤8/100*(M/n):=by
  have:M^2/(8*(n:ℝ)^2*m)*(70*(M/n)) =
    (70/8*(M/n)^2/m)*(M/n):=by field_simp
  rw [this]
  refine A01 ?_ (by linarith)
  rw [A17 hm0];linarith
 have e4:M^2/(8*(n:ℝ)^2*m)*A9 m [] (B6 s ℓ M) ≤
   M^2/(8*(n:ℝ)^2*m)*(70*(M/n)) :=
  A00 low (by positivity)
 have h32:32≤ M/n:=by rw [A18 hn'];exact hA
 unfold ex
 have key':=key.trans up
 simp only [A84,A70] at key'
 linarith
lemma ai7 {κ κ':ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) {t:A8}
  (ht:(t.length:ℝ)≤ κ'*rt n^2):Early (κ+κ') n (run s t):=by
 refine ⟨(E9 s t).trans H.1,?_⟩
 have h2:=H.2
 simp only [ct4,E4,rt2] at *
 have:(s.cs7.card:ℝ)-t.length≤((s.cs7.card-t.length:ℕ):ℝ):=by
  rw [C08];exact_mod_cast (by omega)
 nlinarith
lemma bg4 {κ κ':ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) (h:κ≤ κ'):Early κ' n s :=
 ⟨H.1,H.2.trans (A01 h (by rw [rt2];positivity))⟩
lemma ad2 {κ:ℝ} {n:ℕ} {s:cs8} (H:Early κ n s) (h1:1≤ rt n)
  (h:κ+1≤ rt n):s.cs7.Nonempty:=by
 rw [← B08]
 have h2:=H.2
 simp only [ct4,rt2] at h2
 have:(0:ℝ) < s.cs7.card:=by nlinarith [rt3 n,A35 (rt n)]
 exact_mod_cast this
lemma ai9 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (hne:s.cs7.Nonempty)
  (b:Bool):(1:ℝ)≤ ct3 s b∧(ct3 s b:ℝ)≤ n:=by
 have:=A38.1 (hs (ct0.G7 hne b))
 exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2⟩
lemma bh2 (n:ℕ):(n:ℝ)/2≤ mid n∧(mid n:ℝ)≤ n/2+3/2:=by
 have h1:n≤2*mid n:=by unfold mid;omega
 have h2:2*mid n≤ n+3:=by unfold mid;omega
 have h1':(n:ℝ)≤2*mid n:=by exact_mod_cast h1
 have h2':2*(mid n:ℝ)≤ n+3:=by exact_mod_cast h2
 constructor <;> linarith
lemma near (h:X4) {κ:ℝ} (hκ:0 < κ):∃ k C:ℝ,0 < k∧1≤ C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8),N≤ n→ Early κ n s → |(s.lead:ℝ)| ≤ k*rt n^4 →
   ∀ b,|(ct3 s b:ℝ)-mid n| ≤ C*rt n^2:=by
 obtain ⟨k,η,C,hk,hη,-,N,H⟩:=h (κ+1) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+1) (max 1 (1/k)))
 refine ⟨k,max C 1,hk,A03 _ _,max N N1,fun n s hn hs hd b=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:1≤ rt n:=(A07 _ _).trans ((A03 _ _).trans hr)
 have r3:1/k≤ rt n:=(A03 _ _).trans ((A03 _ _).trans hr)
 rw [A17 hk] at r3
 have hnN:=A22 hn
 obtain ⟨c1,c2⟩:=ai9 hs.1 (ad2 hs r2 r1) b
 have hs':Early (κ+1) n (run s [b]):=ai7 hs (by simpa using A27 r2 (n:=2))
 have hd' : |((run s [b]).lead:ℝ)| ≤ 2*k*(n:ℝ)^(4/3:ℝ):=by
  simp only [run,U8]
  have : |sg b*(ct3 s b:ℝ)| ≤ n:=by rw [P9,A34 (by linarith)];exact c2
  rw [rt4]
  have h3:(n:ℝ)≤ k*rt n^4:=by
   rw [← rt3];nlinarith [B63 (show 0 < rt n by linarith) 3]
  linarith [B62 (s.lead:ℝ) (sg b*(ct3 s b:ℝ))]
 have q:=(H n _ hnN hs').1 hd'
 have:=((H n s hnN (bg4 hs (by linarith))).2 b).1 q
 rw [rt2] at this
 exact this.trans (A01 (A07 _ _) (A35 _))
lemma nice (h:X4) {κ:ℝ} (hκ:0 < κ):∃ c:ℝ,0 < c∧ ∃ N:ℕ,
  ∀ (n m:ℕ) (s:cs8) (ℓ:Bool) (M:ℝ),N≤ n→ Early κ n s →
   (m:ℝ)≤ κ*rt n^2→0≤ M→ M≤ c*rt n^4→ ak9 n M ℓ m s:=by
 obtain ⟨k,C,hk,hC,N,H⟩:=near h (κ:=κ+κ) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+κ+1) (50*C))
 refine ⟨min k (1/(20*C)),by positivity,max N N1,fun n m s ℓ M hn hs hm hM0 hM t ht=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:50*C≤ rt n:=(A03 _ _).trans hr
 have r0:1≤ rt n:=by linarith
 have ht':(t.length:ℝ)≤ κ*rt n^2:=A19 (by exact_mod_cast ht.le) hm
 have hs':=ai7 hs ht'
 refine ⟨fun b=>(ai9 hs'.1 (ad2 hs' r0 r1) b).2,fun hx hxM=>?_⟩
 have r4:0≤ rt n^4:=by positivity
 have hM1:M≤ k*rt n^4:=hM.trans (A01 (A80 _ _) r4)
 have hM2:M≤1/(20*C)*rt n^4 :=
  hM.trans (A01 (A69 _ _) r4)
 have hc:=H n _ (A22 hn) hs' (by
  rw [bc8 ℓ,A34 hx];linarith)
 obtain ⟨m1,m2⟩:=bh2 n
 have r3:50*C*rt n^2≤ n:=by
  rw [← rt3 n];nlinarith [A35 (rt n)]
 have r5:1≤ C*rt n^2:=by nlinarith
 refine ⟨fun b=>?_,?_⟩
 ·obtain ⟨a1,a2⟩:=A44.1 (hc b)
  constructor <;> linarith
 ·have hab : |(ct3 (run s t) ℓ:ℝ)-ct3 (run s t) (!ℓ)| ≤ 2*(C*rt n^2):=by
   obtain ⟨a1,a2⟩:=A44.1 (hc ℓ)
   obtain ⟨a3,a4⟩:=A44.1 (hc !ℓ)
   exact A44.2 ⟨by linarith,by linarith⟩
  calc _≤(1/(20*C)*rt n^4)*(2*(C*rt n^2)) :=
     A76 hM2 hab (A29 _) (by positivity)
   _=(rt n^3)^2/10:=by field_simp;ring
   _=_:=by rw [rt3]
end TwoBasket.K3
namespace TwoBasket
open TwoBasket.K3
lemma smallA (h:X4):bu3:=by
 intro κ hκ
 obtain ⟨c,hc,N,H⟩:=nice h hκ
 refine ⟨140,c,by norm_num,hc,max N 1,fun n m s ℓ M hn hs hm hM hM' h0=>?_⟩
 have hn0:0 < n:=A14 hn
 rw [rt2] at hm
 rw [rt4] at hM'
 have hN:=H n m s ℓ M (A22 hn) hs hm (A19 (A04 n) hM) hM'
 have hρ:=ah4 hn0 hM
 refine ⟨fun h2=>?_,?_,fun j=>cg8 hn0 hM j m s hN h0⟩
 ·linarith [be7 hN hn0 hM h0 h2]
 ·nlinarith [be2 hN hn0 hM h0]
lemma cp5 (h:X4):bs9:=by
 intro κ hκ
 obtain ⟨c,hc,N,H⟩:=nice h (κ:=κ) (by linarith)
 obtain ⟨N1,h1⟩:=cp8 (c:=min c (1/15)) (by positivity)
 obtain ⟨N2,h2⟩:=az8 2
 refine ⟨70*141,1/20,32,by norm_num,max N (max N1 (max N2 1)),
  fun n m s ℓ M hn hs hm1 hm2 hA hM h0 hd=>?_⟩
 have hnN:=A22 hn
 have hn1:=h1 n (A22 (A14 hn))
 have hr:=h2 n (A22 (A14 (A14 hn)))
 have hn0:0 < n:=A14 (A14 (A14 hn))
 have hn':(0:ℝ) < n:=by exact_mod_cast hn0
 rw [rt2] at hm1 hm2
 have hnM:(n:ℝ)≤ M:=by linarith
 have r4:0≤ rt n^4:=by positivity
 have hM1:M≤ c*rt n^4 :=
  (hM.trans hn1).trans (A01 (A80 _ _) r4)
 have hM2:M≤1/15*rt n^4 :=
  (hM.trans hn1).trans (A01 (A69 _ _) r4)
 have hN:=H n m s ℓ M hnN hs hm2 (by linarith) hM1
 have hρ:=ah4 hn0 hnM
 constructor
 ·obtain ⟨m',rfl⟩:∃ m',m=m'+1 :=
   A59 (by rintro rfl;push_cast at hm1;nlinarith)
  have hc0:=((hN [] (by simp)).2 h0 (by simp only [run];linarith)).1 ℓ
  simp only [run] at hc0
  have e:=ap6 ℓ s []
  simp only [run] at e
  have hN':ak9 n M ℓ m' (run s [ℓ]):=hN.after (by simp)
  have hρ':M/n≤1/15*rt n:=by
   rw [A17 hn']
   calc M≤ _:=hM2
    _=1/15*rt n*rt n^3:=by ring
    _=_:=by rw [rt3]
  push_cast at hm1
  have hsq:(M/n)^2≤(1/15*rt n)^2:=by gcongr
  have key:=bz2 hN' hn0 hnM (by simp only [run];linarith) (by simp only [run];linarith)
   hA (by nlinarith)
  rw [ct0.bk8,ac3 ℓ]
  have e1:ex m' (fun h=>D6 s ℓ M (h ++ [ℓ]))=ex m' (D6 (run s [ℓ]) ℓ M):=by
   congr 1;funext l
   exact ar8 (by linarith) (by simp only [run];linarith) l
  have e2:0≤ ex m' (fun h=>D6 s ℓ M (h ++ [!ℓ])) :=
   cs9.D8 fun l _=>ab3 _ _ _ _
  rw [e1];linarith
 ·have a1:ex m (fun h=>D6 s ℓ M h^2)≤ ex m (fun h=>B6 s ℓ M h^2) :=
   cs9.C5 fun l _ =>
    A73 (ab3 _ _ _ _) (bc5 _ _ _ _) 2
  have a2:=cm4 hn0 hnM m s hN h0
  have a3:=be7 hN hn0 hnM h0 (by linarith)
  calc _≤ _:=a1.trans a2
   _≤(141*(M/n)^2)*(70*(M/n)) :=
     A76 (by nlinarith) a3
      (cs9.D8 fun l _=>R6 _ _ _ _) (by positivity)
   _=_:=by ring
end TwoBasket
namespace TwoBasket.K3
open OMA.B8 (A8 avg A9 V C8 M4)
open TwoBasket.cs9
open TwoBasket.ct0 (U8 V6 P9 H7 aj2)
lemma af5 {ℓ:Bool} {s:cs8} (h:0≤ ld ℓ s):0≤ ed ℓ s:=by
 by_cases h0:s.lead=0
 ·rw [ed,ct0.al8 h0,A85]
 ·exact am1 s ℓ h h0
lemma az1 (ℓ:Bool) (s:cs8):ld (!ℓ) s=-ld ℓ s:=by simp [ld,V6]
lemma cf2 (ℓ:Bool) (s:cs8):ed (!ℓ) s=-ed ℓ s:=by simp [ed,V6]
lemma sides (h:X4) {κ:ℝ} (hκ:0 < κ):∃ C:ℝ,1≤ C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ Early κ n s→0≤ ld ℓ s →
   (n:ℝ)/2-C*rt n^2≤ ct3 s ℓ∧(ct3 s (!ℓ):ℝ)≤ n/2+C*rt n^2:=by
 obtain ⟨k,η,C,hk,hη,-,N,H⟩:=h (κ+1) (by linarith)
 obtain ⟨N1,h1⟩:=az8 (max (κ+1) (max 2 (1/k)))
 refine ⟨max C 1+1,by linarith [A03 C 1],max N N1,fun n s ℓ hn hs hd=>?_⟩
 have hr:=h1 n (A14 hn)
 have r1:κ+1≤ rt n:=(A07 _ _).trans hr
 have r2:2≤ rt n:=(A07 _ _).trans ((A03 _ _).trans hr)
 have r3:1/k≤ rt n:=(A03 _ _).trans ((A03 _ _).trans hr)
 rw [A17 hk] at r3
 have r4:4≤ rt n^2:=by nlinarith
 have hnN:=A22 hn
 have hne:=ad2 hs (by linarith) r1
 have hb:=ai9 hs.1 hne
 obtain ⟨m1,m2⟩:=bh2 n
 have hC:C*rt n^2≤ max C 1*rt n^2 :=
  A01 (A07 _ _) (A35 _)
 have hC0:0≤ max C 1*rt n^2:=by positivity
 have h3:(n:ℝ)≤ k*rt n^4:=by
  rw [← rt3];nlinarith [B63 (show 0 < rt n by linarith) 3]
 have hM:=(H n s hnN (bg4 hs (by linarith))).2
 have up:=ap6 ℓ s []
 have dn:=ah8 ℓ s []
 simp only [run] at up dn
 constructor
 ·by_cases hc:ct3 s ℓ < mid n
  ·have:=(hM ℓ).2.2 (af5 (ℓ:=ℓ) (by simp only [run];linarith [(hb ℓ).1])) hc
   rw [rt2] at this
   linarith [(A44.1 this).1]
  ·have:(mid n:ℝ)≤ ct3 s ℓ:=by exact_mod_cast A67.1 hc
   nlinarith
 ·by_cases hc:mid n < ct3 s (!ℓ)
  ·have : |(ct3 s (!ℓ):ℝ)-mid n| ≤ C*(n:ℝ)^(2/3:ℝ):=by
    by_cases ho:ct1 s [!ℓ]≤0
    ·exact (hM !ℓ).2.1 ho hc
    ·have hneg:ld ℓ (run s [!ℓ])<0:=by
      by_contra hcon
      have h5:=af5 (A67.1 hcon)
      have h6:ct1 s [!ℓ]=-ed ℓ (run s [!ℓ]):=cf2 ℓ _
      linarith
     refine (hM !ℓ).1 ((H n _ hnN (ai7 hs ?_)).1 ?_)
     ·simp only [A02,A53];push_cast;linarith
     ·rw [bc8 ℓ,B37 hneg,rt4]
      simp only [run];linarith [(hb !ℓ).2]
   rw [rt2] at this
   linarith [(A44.1 this).2]
  ·have:(ct3 s (!ℓ):ℝ)≤ mid n:=by exact_mod_cast A67.1 hc
   nlinarith
lemma high:∃ C:ℝ,1≤ C∧ ∀ κ:ℝ,∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n →
  Early κ n s→ C*rt n^4≤ ld ℓ s→1/2≤ ed ℓ s:=by
 obtain ⟨C,H⟩:=bh8
 refine ⟨max C 1,A03 _ _,fun κ=>?_⟩
 obtain ⟨N,hN⟩:=cn0 κ
 refine ⟨max N 1,fun n s ℓ hn hs hd=>?_⟩
 have hn1:1≤ n:=A14 hn
 have hr:0 < rt n:=B84 (by exact_mod_cast hn1) _
 have hpos:0 < ld ℓ s:=B18 (by positivity) hd
 have h5:=(H n s hn1 hs.1 (hs.2.trans (hN n (A22 hn)))).2.2.2.2 (by
  rw [bc8 ℓ,A75 hpos,rt4]
  exact (A01 (A07 _ _) (by positivity)).trans hd)
 cases ℓ
 ·have:(s.lead:ℝ)<0:=by simp only [ld,sg] at hpos;simpa using hpos
  rw [A98 this] at h5;simpa [ed,sg] using h5
 ·have:(0:ℝ) < s.lead:=by simpa [ld,sg] using hpos
  rw [A99 this] at h5;simpa [ed,sg] using h5
lemma ci8 {X y a c:ℝ} (hX:0≤ X) (hy:0≤ y) (hy1:y≤1) (h:4*y≤ X^2)
  (ha:X-y≤ a) (hc:-X-y≤ c):1≤(Real.exp a+Real.exp c)/2:=by
 have h1:Real.exp y≤1+2*y:=by
  have:=B68 (x:=y) (by rwa [A34 hy])
  rw [A34 hy] at this
  linarith [A30 (Real.exp y-1)]
 have h2:2+X^2≤ Real.exp X+Real.exp (-X):=by
  have h3:X/2≤ Real.sinh (X/2):=Real.self_le_sinh_iff.2 (by linarith)
  rw [Real.sinh_eq] at h3
  have e1:Real.exp X=Real.exp (X/2)^2:=by rw [← B30];congr 1;push_cast;ring
  have e2:Real.exp (-X)=Real.exp (-(X/2))^2:=by
   rw [← B30];congr 1;push_cast;ring
  have e3:Real.exp (X/2)*Real.exp (-(X/2))=1:=by rw [← A41];simp
  rw [e1,e2];nlinarith
 have h4:Real.exp (X-y)+Real.exp (-X-y) =
   (Real.exp X+Real.exp (-X))*Real.exp (-y):=by
  rw [add_mul,← A41,← A41];rfl
 have h5:Real.exp y*Real.exp (-y)=1:=by rw [← A41];simp
 have h6:2*Real.exp y*Real.exp (-y)≤(Real.exp X+Real.exp (-X))*Real.exp (-y) :=
  A01 (by linarith) (A26 _).le
 linarith [A60.2 ha,A60.2 hc]
set_option maxHeartbeats 1000000 in
lemma bz1 {n m:ℕ} {s:cs8} {ℓ:Bool} {r C L D μ:ℝ} (hr:1≤ r) (hn:(n:ℝ)=r^3)
  (hL:0≤ L) (hC:0≤ C) (hD:0≤ D) (hμ:0 < μ) (hμ':16*(C+2*L)≤ μ)
  (hr':μ*(C+2*L)≤ r) (hm2:r^2/2≤ m) (hcard:m≤ s.cs7.card)
  (h0:0≤ ld ℓ s) (hhalf:ed ℓ s<1/2)
  (hcoin:∀ t:A8,t.length < m→ ∀ b,(ct3 (run s t) b:ℝ)≤ n)
  (hside:∀ t:A8,t.length < m→0≤ ld ℓ (run s t) →
   (n:ℝ)/2-C*r^2≤ ct3 (run s t) ℓ∧(ct3 (run s t) (!ℓ):ℝ)≤ n/2+C*r^2)
  (hhigh:∀ t:A8,t.length≤ m→ ed ℓ (run s t)<1/2→ ld ℓ (run s t)≤ L*r^4)
  (hend:∀ t:A8,t.length≤ m→ ld ℓ (run s t)≤0→ -(n:ℝ)≤ ld ℓ (run s t) →
   -D≤ ed ℓ (run s t)) :
  1/2*Real.exp (-(μ*(L+1)))*(μ*(ld ℓ s/r^4))-D≤ ed ℓ s:=by
 have hr0:0 < r:=by linarith
 set c0:ℝ:=1/2*Real.exp (-(μ*(L+1))) with hc0
 have hc0p:0 < c0:=by positivity
 set φ:A8→ ℝ:=fun t=>μ*(ld ℓ (run s t)/r^4)-μ*(2*L)*(t.length/r^2) with hφ
 set T:A8→ Prop:=fun t=>ends s ℓ t∨1/2≤ ed ℓ (run s t) with hT
 have hlive:∀ t,live T 0 t→ ct2 s ℓ t∧ ed ℓ (run s t)<1/2:=fun t H =>
  ⟨af7.1 fun u hu h=>fun h'=>H u hu h (Or.inl h'),
   B09.1 fun h'=>H t A06 (A33 _) (Or.inr h')⟩
 have key:=ak7 T (n:=m) (h:=[])
  (f:=fun t=>ed ℓ (run s t)-c0*(Real.exp (φ t)-1)) (by
   intro l hl hl'
   rw [A31] at *
   have hx:=V7 (hlive l hl').1 h0
   obtain ⟨s1,s2⟩:=hside l hl hx
   have e1:ed ℓ (run s l)=(ed ℓ (run s (ℓ :: l))+ed ℓ (run s ((!ℓ) :: l)))/2:=by
    simp only [ed];rw [aj2 (by omega),ac3 ℓ];ring
   have e2:φ (ℓ :: l)=φ l+(μ*(ct3 (run s l) ℓ/r^4)-μ*(2*L)/r^2):=by
    simp only [hφ,ap6,A02];push_cast;ring
   have e3:φ ((!ℓ) :: l) =
     φ l+(-(μ*(ct3 (run s l) (!ℓ)/r^4))-μ*(2*L)/r^2):=by
    simp only [hφ,ah8,A02];push_cast;ring
   have st:=ci8 (X:=μ/(2*r)) (y:=μ*(C+2*L)/r^2)
    (a:=μ*(ct3 (run s l) ℓ/r^4)-μ*(2*L)/r^2)
    (c:=-(μ*(ct3 (run s l) (!ℓ)/r^4))-μ*(2*L)/r^2)
    (by positivity) (by positivity) (by rw [B26 (by positivity)];nlinarith)
    (by
     rw [B99,← B36,A58 (by positivity) (by positivity)]
     have:16*(C+2*L)*(μ*r^2)≤ μ*(μ*r^2) :=
      A01 hμ' (by positivity)
     nlinarith)
    (by
     have:μ*(((n:ℝ)/2-C*r^2)/r^4)≤ μ*(ct3 (run s l) ℓ/r^4):=by
      gcongr
     have e:μ*(((n:ℝ)/2-C*r^2)/r^4) =
       μ/(2*r)-μ*(C+2*L)/r^2+μ*(2*L)/r^2:=by
      rw [hn];field_simp;ring
     linarith)
    (by
     have:μ*(ct3 (run s l) (!ℓ)/r^4)≤ μ*(((n:ℝ)/2+C*r^2)/r^4):=by
      gcongr
     have e:μ*(((n:ℝ)/2+C*r^2)/r^4) =
       μ/(2*r)+μ*(C+2*L)/r^2-μ*(2*L)/r^2:=by
      rw [hn];field_simp;ring
     linarith)
   have st':=A00 st (B80 hc0p (A26 (φ l))).le
   rw [ac3 ℓ,e2,e3,A41,A41,e1]
   linarith)
 have low:-D≤ A9 m [] fun k =>
   ed ℓ (run s (stp T 0 k))-c0*(Real.exp (φ (stp T 0 k))-1):=by
  refine af2 fun k hk=>?_
  rw [A31]
  have small:∀ t,φ t≤0→ c0*(Real.exp (φ t)-1)≤0:=fun t ht =>
   A57 hc0p.le (by linarith [Real.exp_le_one_iff.2 ht])
  have hlen:=(I7 T 0 k).length_le
  rw [hk] at hlen
  have lastStep:∀ b t,stp T 0 k=b :: t→ t.length < m∧ live T 0 t:=fun b t e =>
   ⟨by rw [e,A02] at hlen;omega,
    S7 (T:=T) (m:=0) (k:=k) (e ▸ A10 b t)
     (by rw [e];exact (B72 b t).symm)⟩
  rcases aa1 T 0 k with ⟨h1,h2⟩ | ⟨-,h2,-⟩
  ·rw [h2]
   obtain ⟨hal,hed⟩:=hlive k h1
   have hx:=V7 hal h0
   have hh:=hhigh k hk.le hed
   have:φ k≤0:=by
    have a1:ld ℓ (run s k)/r^4≤ L:=by rw [A17 (by positivity)];exact hh
    have a2:1/2≤(k.length:ℝ)/r^2:=by
     rw [hk,A18 (by positivity)];linarith
    have a3:μ*(ld ℓ (run s k)/r^4)≤ μ*L:=by gcongr
    have a4:μ*(2*L)*(1/2)≤ μ*(2*L)*((k.length:ℝ)/r^2):=by gcongr
    simp only [hφ];linarith
   linarith [small k this,af5 hx]
  ·by_cases hen:ends s ℓ (stp T 0 k)
   ·have hle:=hen.2
    obtain ⟨b,t,e⟩:=B23 hen.1
    obtain ⟨t1,t2⟩:=lastStep b t e
    have hx:=V7 (hlive t t2).1 h0
    have hge:-(n:ℝ)≤ ld ℓ (run s (stp T 0 k)):=by
     rw [e]
     by_cases hb:b=ℓ
     ·subst hb;rw [ap6]
      linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) b),
       (A04 n:(0:ℝ)≤ n)]
     ·obtain rfl:=eq_not_of_ne hb
      rw [ah8];linarith [hcoin t t1 !ℓ]
    have:φ (stp T 0 k)≤0:=by
     have a1:μ*(ld ℓ (run s (stp T 0 k))/r^4)≤0 :=
      A57 hμ.le (B93 hle (by positivity))
     have a2:0≤ μ*(2*L)*(((stp T 0 k).length:ℝ)/r^2):=by positivity
     simp only [hφ];linarith
    linarith [small _ this,hend _ hlen hle hge]
   ·have hed:1/2≤ ed ℓ (run s (stp T 0 k)):=h2.resolve_left hen
    have hne:stp T 0 k≠ []:=by
     intro e;rw [e] at hed;exact absurd hed (B09.2 hhalf)
    obtain ⟨b,t,e⟩:=B23 hne
    obtain ⟨t1,t2⟩:=lastStep b t e
    have hh:=hhigh t t1.le (hlive t t2).2
    have hle:ld ℓ (run s (stp T 0 k))≤(L+1)*r^4:=by
     have hn4:(n:ℝ)≤ r^4:=by rw [hn];nlinarith [B63 hr0 3]
     rw [e]
     by_cases hb:b=ℓ
     ·subst hb;rw [ap6];linarith [hcoin t t1 b]
     ·obtain rfl:=eq_not_of_ne hb
      rw [ah8]
      linarith [(A04 _:(0:ℝ)≤ ct3 (run s t) (!ℓ)),B63 hr0 4]
    have:φ (stp T 0 k)≤ μ*(L+1):=by
     have a1:ld ℓ (run s (stp T 0 k))/r^4≤ L+1:=by
      rw [A17 (by positivity)];exact hle
     have a2:0≤ μ*(2*L)*(((stp T 0 k).length:ℝ)/r^2):=by positivity
     have a3:μ*(ld ℓ (run s (stp T 0 k))/r^4)≤ μ*(L+1):=by gcongr
     simp only [hφ];linarith
    have h7:c0*Real.exp (φ (stp T 0 k))≤1/2:=by
     calc _≤ c0*Real.exp (μ*(L+1)):=by gcongr
      _=1/2*(Real.exp (-(μ*(L+1)))*Real.exp (μ*(L+1))):=by rw [hc0];ring
      _=1/2:=by rw [← A41];simp
    linarith
 have e0:φ []=μ*(ld ℓ s/r^4):=by simp [hφ,run]
 have key':=low.trans key
 simp only [e0,run] at key'
 have:=A00 (A94 (μ*(ld ℓ s/r^4))) hc0p.le
 linarith
end TwoBasket.K3
namespace TwoBasket
open TwoBasket.K3
open OMA.B8 (A8)
lemma bj9 (h:X4) (hsh:ah9):bn1:=by
 intro κ hκ
 obtain ⟨C,hC,N1,H1⟩:=sides h (κ:=κ+1) (by linarith)
 obtain ⟨Cs,_,_,N2,H2⟩:=hsh (κ+1) (by linarith)
 obtain ⟨L,hL,hH⟩:=high
 obtain ⟨N3,H3⟩:=hH (κ+1)
 set μ:ℝ:=16*(C+2*L) with hμ
 have hμp:0 < μ:=by positivity
 obtain ⟨N4,H4⟩:=az8 (max (κ+2) (μ*(C+2*L)))
 set c0:ℝ:=1/2*Real.exp (-(μ*(L+1))) with hc0
 have hc0p:0 < c0:=by positivity
 refine ⟨max Cs 0,min (1/2) (c0*μ),by positivity,max (max N1 N2) (max N3 N4),
  fun n s ℓ hn hs h0=>?_⟩
 have n1:N1≤ n:=A22 (A22 hn)
 have n2:N2≤ n:=A14 (A22 hn)
 have n3:N3≤ n:=A22 (A14 hn)
 have hr:=H4 n (A14 (A14 hn))
 have r1:κ+2≤ rt n:=(A07 _ _).trans hr
 have r2:μ*(C+2*L)≤ rt n:=(A03 _ _).trans hr
 have r0:2≤ rt n:=by linarith
 rw [rt4,cb7]
 have hz:0≤ ld ℓ s/rt n^4:=by positivity
 have hD:0≤ max Cs 0*(rt n)⁻¹:=by positivity
 have hmin0:0≤ min 1 (ld ℓ s/rt n^4):=le_min A71 hz
 by_cases hhalf:1/2≤ ed ℓ s
 ·have:min (1/2) (c0*μ)*min 1 (ld ℓ s/rt n^4)≤1/2*1 :=
   A76 (A80 _ _) (A80 _ _) hmin0 (by norm_num)
  linarith
 have hfl:(⌊rt n^2⌋₊:ℝ)≤ rt n^2:=B21 (A35 _)
 have hfl':=A77 (rt n^2)
 have hE:∀ t:A8,t.length≤ ⌊rt n^2⌋₊→ Early (κ+1) n (run s t):=fun t ht =>
  ai7 hs (by rw [A82];exact A19 (by exact_mod_cast ht) hfl)
 have hcard:⌊rt n^2⌋₊≤ s.cs7.card:=by
  have h2:=hs.2
  simp only [ct4,rt2] at h2
  have:(⌊rt n^2⌋₊:ℝ)≤ s.cs7.card:=by nlinarith [rt3 n,A35 (rt n)]
  exact_mod_cast this
 have key:=bz1 (n:=n) (m:=⌊rt n^2⌋₊) (s:=s) (ℓ:=ℓ) (r:=rt n) (C:=C) (L:=L)
  (D:=max Cs 0*(rt n)⁻¹) (μ:=μ) (by linarith) (rt3 n).symm (by linarith) (by linarith) hD
  hμp A12 r2 (by nlinarith) hcard h0 (B09.1 hhalf)
  (fun t ht b=>(ai9 (hE t ht.le).1
   (ad2 (hE t ht.le) (by linarith) (by linarith)) b).2)
  (fun t ht hx=>H1 n _ ℓ n1 (hE t ht.le) hx)
  (fun t ht hed=>by
   by_contra hcon
   exact absurd (H3 n _ ℓ n3 (hE t ht) (B09.1 hcon).le) (B09.2 hed))
  (fun t ht hle hge=>by
   have:=(H2 n (run s t) (!ℓ) 1 n2 (hE t ht) A12 (by rw [az1];linarith)
    (by rw [az1];linarith)).2
   rw [cf2,cb7,A74] at this
   have h8:Cs*(rt n)⁻¹≤ max Cs 0*(rt n)⁻¹ :=
    A01 (A07 _ _) (by positivity)
   linarith)
 have:min (1/2) (c0*μ)*min 1 (ld ℓ s/rt n^4)≤ c0*μ*(ld ℓ s/rt n^4) :=
  A76 (A69 _ _) (A69 _ _) hmin0 (by positivity)
 rw [← hc0] at key
 linarith
end TwoBasket
end

/- Part: Prob2 -/
noncomputable section
namespace TwoBasket.cs9
open OMA.B8 (A8 avg A9 C8 M4 O6)
open scoped BigOperators
section cr5
variable (ε:A8→ Bool)
variable {ε}
end cr5
section Count
variable {f:A8→ ℝ} {μ B:ℝ}
lemma bw0 {m:ℕ} {s:A8} (hs:m≤ s.length) (l:A8) :
  U4 m f (l ++ s)=U4 m f s+U4 s.length f (l ++ s):=by
 induction l with
 | nil=>simp [al9]
 | cons b l ih =>
  rw [A28,ao7 (by simp;omega),ao7 (by simp),ih];ring
lemma bm5 (b:Bool) (h l:A8) :
  U4 h.length f (l ++ b :: h)=f (b :: h)+U4 (b :: h).length f (l ++ b :: h):=by
 rw [bw0 (m:=h.length) (s:=b :: h) (by simp),ao7 A12,al9 A12,
  A70]
def as9 (f:A8→ ℝ) (μ:ℝ) (n:ℕ) (h:A8):Prop :=
 ∀ l:A8,l.length≤ n→ A9 (n-l.length) (l ++ h) (U4 (l ++ h).length f)≤ μ
lemma as9.step {n:ℕ} {h:A8} (H:as9 f μ (n+1) h) (b:Bool) :
  as9 f μ n (b :: h):=by
 intro l hl
 have:=H (l ++ [b]) (by simpa using hl)
 simpa [Nat.add_sub_add_right] using this
lemma as9.self {n:ℕ} {h:A8} (H:as9 f μ n h) :
  A9 n h (U4 h.length f)≤ μ:=by simpa using H [] (by simp)
lemma ba1 (n:ℕ) (h:A8) :
  A9 (n+1) h (U4 h.length f) =
   avg fun b=>f (b :: h)+A9 n (b :: h) (U4 (b :: h).length f):=by
 rw [P8]
 refine O6 fun b=>?_
 rw [← C8 n (b :: h) (f (b :: h)),← C9]
 refine D4 fun l _=>?_
 exact bm5 b h l
lemma bv5 (h0:∀ k,0≤ f k) (hf:∀ k,f k≤ B) {lam:ℝ} (hl:0≤ lam)
  (hB:lam*B≤1) (hμ:4*lam*μ≤1) {n:ℕ} {h:A8} (H:as9 f μ n h) :
  A9 n h (fun k=>Real.exp (lam*U4 h.length f k)) ≤
   1+4*lam*A9 n h (U4 h.length f):=by
 induction n generalizing h with
 | zero=>simp [al9]
 | succ n ih =>
  rw [ba1,P8,← ak5,← O7 1,← af9]
  refine M4 fun b=>?_
  have e:A9 n (b :: h) (fun k=>Real.exp (lam*U4 h.length f k)) =
    A9 n (b :: h) (fun k=>Real.exp (lam*f (b :: h)) *
     Real.exp (lam*U4 (b :: h).length f k)):=by
   refine D4 fun l _=>?_
   rw [bm5,mul_add,A41]
  rw [e,B7]
  set x:=lam*f (b :: h) with hx
  have hx0:0≤ x:=A13 hl (h0 _)
  have hx1:x≤1:=(A00 (hf _) hl).trans hB
  have he:Real.exp x≤1+2*x:=by
   have:=B68 (x:=x) (by rwa [A34 hx0])
   rw [A34 hx0] at this
   linarith [A30 (Real.exp x-1)]
  have h1:=ih (H.step b)
  have h2:=(H.step b).self
  have h3:0≤ A9 n (b :: h) (U4 (b :: h).length f) :=
   D8 fun _ _=>bv8 h0 _
  set p:=A9 n (b :: h) (U4 (b :: h).length f)
  have h4:4*lam*p≤1:=(A00 h2 (by positivity)).trans hμ
  have h5:0≤4*lam*p:=by positivity
  calc _≤(1+2*x)*(1+4*lam*p) :=
    A76 he h1 (D8 fun _ _=>(A26 _).le) (by positivity)
   _=1+2*x+4*lam*p+2*x*(4*lam*p):=by ring
   _≤1+2*x+4*lam*p+2*x*1:=by gcongr
   _=1+4*lam*(f (b :: h)+p):=by rw [hx];ring
end Count
section Visits
variable (T:ℕ→ A8→ Prop) (n:ℕ) (h:A8) (ξ:ℕ→ A8→ ℝ)
variable {T n h ξ}
end Visits
end TwoBasket.cs9
end

/- Part: F7 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
namespace F7
def al (s:cs8) (ℓ:Bool) (j:ℕ):ℝ:=cs9.pr j [] {h | ct2 s ℓ h}
lemma bl3 (s:cs8) (ℓ:Bool) (j:ℕ):0≤ al s ℓ j:=cs9.ak4 _ _ _
lemma bx9 (s:cs8) (ℓ:Bool):Antitone (al s ℓ):=antitone_nat_of_succ_le fun j=>by
 unfold al cs9.pr
 rw [cs9.ae4]
 refine cs9.C5 fun l _=>?_
 rw [A31]
 by_cases h:ct2 s ℓ l
 ·rw [A15 (by exact h)]
  have:=OMA.B8.M4 (g:=fun _=>(1:ℝ)) fun b =>
   cs9.at1 {h | ct2 s ℓ h} (b :: l)
  rwa [cs9.O7] at this
 ·have:∀ b,b :: l ∉ {h | ct2 s ℓ h}:=fun b hb=>h (B9.M8.1 hb).1
  simp only [A23 (this _),cs9.O7]
  exact cs9.F3 _ _
lemma bx5 (c:A8→ ℝ):∀ N:ℕ,
  ex N (cs9.X6 0 c)=∑ j∈ Finset.range N,A9 j [] c
 | 0=>by simp [ex,cs9.X6]
 | N+1=>by
   rw [B03,← bx5 c N,ex,cs9.ae4,ex,← cs9.C9]
   refine cs9.D4 fun l _=>?_
   simp only [cs9.ac2 (A33 _),cs9.O7];ring
lemma bn8 (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (h:A8) :
  ((cs9.stp (E3 n s ℓ θ) 0 h).length:ℝ) ≤
   cs9.X6 0 (Set.indicator {h | ct2 s ℓ h} fun _=>1) h:=by
 have h1:=cs9.bl4 (T:=E3 n s ℓ θ) (m:=0) (fun _=>1) h
 rw [cs9.at5,A82,C22] at h1
 rw [← h1]
 refine cs9.cf8 (fun k=>?_) h
 split_ifs with hk
 ·have:ct2 s ℓ k:=(B9.W0.1 (hk k A06 (A33 _))).2
  rw [A15 (by exact this)]
 ·exact cs9.F3 _ _
lemma bq7 (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) :
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ ∑ j∈ Finset.range (hz K n),al s ℓ j :=
 (B9.af0 fun h _=>bn8 n s ℓ θ h).trans (bx5 _ _).le
lemma ci2 {a:ℕ→ ℝ} {C:ℝ} {m:ℕ} (h0:a 0≤1) (hC:0≤ C)
  (h:∀ j,1≤ j→ j≤ m→ a j≤ C/√j) :
  ∀ k≤ m,∑ j∈ Finset.range (k+1),a j≤1+2*C*√k:=by
 intro k hk
 induction k with
 | zero=>simpa using h0
 | succ k ih =>
  rw [B03]
  have h1:=ih (by omega)
  have h2:=h (k+1) (by omega) hk
  have hx:=A66 (k:ℝ)
  have hy:0 < √((k+1:ℕ):ℝ):=B14.2 (by positivity)
  have hx2:=A78 (show (0:ℝ)≤ k by positivity)
  have hy2:=A78 (show (0:ℝ)≤((k+1:ℕ):ℝ) by positivity)
  set x:=√(k:ℝ)
  set y:=√((k+1:ℕ):ℝ)
  push_cast at hy2
  have h3:1/y≤2*(y-x):=by
   rw [A17 hy];nlinarith [A35 (y-x)]
  have h4:C/y≤ C*(2*(y-x)):=by
   rw [div_eq_mul_one_div];exact A00 h3 hC
  linarith
lemma ci9 {a:ℕ→ ℝ} (ha:Antitone a) (h0:∀ j,0≤ a j) (m N:ℕ) :
  ∑ j∈ Finset.range N,a j≤ ∑ j∈ Finset.range (m+1),a j+N*a m:=by
 induction N with
 | zero=>simpa using B10 fun j _=>h0 j
 | succ N ih =>
  by_cases hN:N+1≤ m+1
  ·have:=B19 (Finset.range_mono hN)
    (f:=a) fun j _ _=>h0 j
   have:=A13 (A04 (α:=ℝ) (N+1)) (h0 m)
   linarith
  ·rw [B03];push_cast
   linarith [ha (show m≤ N by omega)]
structure P3 (n:ℕ) (b:ℝ):Prop where
 n1:(n:ℝ)=b^3
 p13:(n:ℝ)^(1/3:ℝ)=b
 p23:(n:ℝ)^(2/3:ℝ)=b^2
 p43:(n:ℝ)^(4/3:ℝ)=b^4
 m13:(n:ℝ)^(-(1/3):ℝ)=b⁻¹
lemma p3 (n:ℕ):P3 n ((n:ℝ)^(1/3:ℝ)) where
 n1:=(K3.rt3 n).symm
 p13:=rfl
 p23:=K3.rt2 n
 p43:=K3.rt4 n
 m13:=K3.cb7 n
def High (s:cs8) (ℓ:Bool) (H:ℝ):Set A8 :=
 {h | ∃ u,u <:+ h∧ ct2 s ℓ u∧ H≤ ld ℓ (run s u)}
lemma tails (hS:ah9) (K:ℕ) (hK:1≤ K) (κ k:ℝ) (hκ:0 < κ) (hk:0 < k) :
  ∃ D:ℝ,0 < D∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (b:ℝ),N≤ n→ Early κ n s →
   0≤ ld ℓ s→ ld ℓ s≤ n→ P3 n b →
   1≤ b∧ al s ℓ (hz K n)≤ D*b⁻¹ ∧
   (∀ θ,vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ D*b) ∧
   cs9.pr (hz K n) [] (High s ℓ (k*b^4))≤ D*b⁻¹:=by
 obtain ⟨C₀,γ,hγ,N₁,H⟩:=hS κ hκ
 set C:=max C₀ 1 with hC
 have hC1:1≤ C:=A03 _ _
 set e:=min 1 (k/γ) with he
 have he0:0 < e:=by positivity
 have he1:e≤1:=A80 _ _
 have heγ:γ*e≤ k:=by
  have:=A00 (A69 1 (k/γ)) hγ.le
  rwa [mul_div_cancel₀ _ hγ.ne'] at this
 obtain ⟨N₂,hN₂⟩:=K3.az8 (2/e)
 refine ⟨1+2*C+(K+1)*(2*C/e)+2*C/e,by positivity,max N₁ N₂,
  fun n s ℓ b hn hs h0 h1 hb=>?_⟩
 have hb2:2/e≤ b:=by
  have:=hN₂ n (A14 hn);rwa [K3.rt,hb.p13] at this
 have heb:2≤ e*b:=by rw [A17 he0] at hb2;linarith
 have hb1:1≤ b:=by nlinarith
 have hb0:0 < b:=by linarith
 set m:=⌊(e*b)^2⌋₊ with hm
 have hm1:(m:ℝ)≤(e*b)^2:=B21 (by positivity)
 have hm2:(e*b)^2 < m+1:=A77 _
 have hm3:(e*b/2)^2≤ m:=by nlinarith
 have hm4:1≤ m:=B92 (by push_cast;nlinarith)
 have hebb:(e*b)^2≤ b^2:=by
  apply A73 (by positivity);nlinarith
 have hsq1:√(m:ℝ)≤ e*b:=B78.2 ⟨by positivity,hm1⟩
 have hsq2:e*b/2≤ √(m:ℝ):=A62 hm3
 obtain ⟨H,-⟩:=H n s ℓ 1 (A22 hn) hs A12 h0 (by linarith)
 rw [hb.p23] at H
 have hA:∀ j:ℕ,1≤ j→(j:ℝ)≤ b^2→ cs9.pr j [] {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√j≤ ld ℓ (run s t)}≤ C/√j:=fun j hj hj' =>
  (H j hj hj').trans (by rw [A74];gcongr;exact A07 _ _)
 have hal:∀ j,1≤ j→ j≤ m→ al s ℓ j≤ C/√j:=fun j hj hj' =>
  (cs9.ad3 fun l _ hl=>Or.inl hl).trans
   (hA j hj ((Nat.cast_le.2 hj').trans (hm1.trans hebb)))
 have hCm:C/√m≤2*C/e*b⁻¹:=by
  calc C/√m≤ C/(e*b/2):=by gcongr
   _=_:=by field_simp
 have halm:=(hal m hm4 A12).trans hCm
 have hzl:=B9.ac9 K n
 have hzg:=B9.be9 K n
 rw [hb.p23] at hzl hzg
 have hK':(1:ℝ)≤ K:=by exact_mod_cast hK
 have hmz:m≤ hz K n:=by
  have:(m:ℝ)≤ hz K n:=by nlinarith
  exact_mod_cast this
 have hbi:0 < b⁻¹:=by positivity
 have hq:0<2*C/e:=by positivity
 refine ⟨hb1,?_,fun θ=>?_,?_⟩
 ·refine ((bx9 s ℓ hmz).trans halm).trans ?_
  gcongr;nlinarith
 ·refine (bq7 K n s ℓ θ).trans ((ci9 (bx9 s ℓ) (bl3 s ℓ) m _).trans ?_)
  have e1:=ci2 (cs9.aj9 _ _ _) (by linarith) hal m A12
  have e2:(hz K n:ℝ)*al s ℓ m≤((K+1)*b^2)*(2*C/e*b⁻¹):=by
   apply A76 _ halm (bl3 _ _ _) (by positivity);nlinarith
  have e3:((K+1)*b^2)*(2*C/e*b⁻¹)=(K+1)*(2*C/e)*b:=by
   field_simp
  have e4:2*C*√m≤2*C*b:=by gcongr;nlinarith
  nlinarith
 ·have h2:=cs9.O1 m (hz K n-m) [] (Set.indicator {h | ct2 s ℓ h ∨
   ∃ t,t <:+ h∧ ct2 s ℓ t∧ γ*n*√m≤ ld ℓ (run s t)} fun _=>1)
  rw [Nat.add_sub_cancel' hmz] at h2
  have h3:cs9.pr (hz K n) [] (High s ℓ (k*b^4))≤ C/√m:=by
   refine A19 ?_ (hA m hm4 (hm1.trans hebb))
   refine A19 ?_ h2.le
   refine cs9.C5 fun l _=>?_
   by_cases hl:l ++ []∈ High s ℓ (k*b^4)
   ·rw [A15 hl,A15]
    obtain ⟨u,hu,ha,hH⟩:=hl
    rcases A46 hu (A89 (hz K n-m) (l ++ [])) with h | h
    ·refine Or.inr ⟨u,h,ha,A19 ?_ hH⟩
     calc γ*n*√m≤ γ*n*(e*b):=by gcongr
      _=γ*e*b^4:=by rw [hb.n1];ring
      _≤ _:=by gcongr
    ·exact Or.inl (B9.al7 ha h)
   ·rw [A23 hl];exact cs9.F3 _ _
  refine (h3.trans hCm).trans (A01 ?_ hbi.le)
  have:0≤(K+1)*(2*C/e):=by positivity
  linarith
lemma aw3 {n:ℕ} {s:cs8} {ℓ:Bool} {κ H E:ℝ} {L:ℕ} (h0:0≤ ld ℓ s)
  (hc:∀ s':cs8,Early κ n s'→ ∀ b,|((run s' [b]).lead:ℝ)| ≤ H →
   Early κ n (run s' [b]) → |(ct3 s' b:ℝ)-mid n| ≤ E)
  (hE:∀ t:A8,t.length≤ L→ Early κ n (run s t)) :
  ∀ t:A8,t.length≤ L→ ct2 s ℓ t→(∀ u,u <:+ t→ ct2 s ℓ u→ ld ℓ (run s u) < H) →
   |B9.dev n s ℓ t| ≤ E*t.length
 | [],_,_,_=>by simp [B9.dev]
 | b :: t,hl,ha,hH=>by
   have hl':t.length≤ L:=by rw [A02] at hl;omega
   have ih:=aw3 h0 hc hE t hl' (B9.M8.1 ha).1
    fun u hu=>hH u (hu.trans (A10 b t))
   have h1:=hc (run s t) (hE t hl') b (by
    change |((run s (b :: t)).lead:ℝ)| ≤ H
    rw [← ae2.cg1 ℓ,A34 (B9.E0 h0 ha)]
    exact (hH _ A06 ha).le) (hE _ hl)
   rw [B9.dev,A02]
   refine (B62 _ _).trans ?_
   rw [C14,show |(if b=ℓ then (1:ℝ) else -1)| = 1 by split_ifs <;> simp,A82]
   have : |(used s (b :: t):ℝ)-mid n| ≤ E:=h1
   push_cast;linarith
lemma br3 (n:ℕ):(n:ℝ)/2≤ mid n:=by
 have h:n≤2*mid n:=by unfold mid;omega
 have:(n:ℝ)≤2*mid n:=by exact_mod_cast h
 linarith
end F7
lemma bv0 (hM:X4) (hS:ah9):bf9:=by
 intro K κ hK hκ
 obtain ⟨k₁,η,E₀,hk,hη,hη',N₁,H⟩:=hM (κ+(K+1)) (by positivity)
 obtain ⟨D,hD,N₂,HT⟩:=F7.tails hS K hK κ (2*k₁) hκ (by linarith)
 obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
 set E:=max E₀ 0 with hE
 have hE0:0≤ E:=A03 _ _
 set F:=30*((K+1)*D) with hF
 have hF0:0 < F:=by positivity
 refine ⟨3+2*E*D+F+2*D,by positivity,max N₁ (max N₂ N₃),
  fun n s ℓ θ hn hs hst h0 h1=>?_⟩
 have hn1:=A22 hn
 have hn2:=A22 (A14 hn)
 have hn3:=A14 (A14 hn)
 have hb:=F7.p3 n
 set b:=(n:ℝ)^(1/3:ℝ)
 obtain ⟨hb1,ht1,ht2,ht3⟩:=HT n s ℓ b hn2 hs h0 h1 hb
 have hb0:0 < b:=by linarith
 have hcard:=(HR n s hn3 hs).2.2
 have hzl:=B9.ac9 K n
 rw [hb.p23] at hzl
 have hlen:=ht2 θ
 have hED:0≤ E*D:=by positivity
 have hfour:vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ F*b^3:=by
  refine B9.ca5.trans ?_
  have:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2)≤ hz K n*(D*b):=by
   refine A19 (B9.F5 (g:=fun z=>hz K n*(z.length:ℝ)) fun z hv=>?_) ?_
   ·have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
    rw [sq];gcongr
   ·rw [B9.K6];gcongr
  have h2:(hz K n:ℝ)*(D*b)≤((K+1)*b^2)*(D*b):=by gcongr;nlinarith
  rw [hF];nlinarith
 rw [hb.m13,hb.n1]
 refine ⟨hlen.trans (by gcongr;nlinarith),?_,?_,?_,hfour.trans (by gcongr;nlinarith)⟩
 ·have:vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0) ≤
    F7.al s ℓ (hz K n):=by
   refine B9.af0 fun h hh=>?_
   split_ifs with ho
   ·have hv:=B9.ai3 n s ℓ θ h
    have:cs9.stp (E3 n s ℓ θ) 0 h=h :=
     (cs9.I7 _ _ _).eq_of_length (hv.aj6 ho)
    rw [A15]
    rw [← this];exact ho.2
   ·exact cs9.F3 _ _
  refine (this.trans ht1).trans ?_
  gcongr;nlinarith
 ·
  have key:vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0) ≤
    vE K n s ℓ θ (fun z=>3+2*E*b⁻¹*z.length+(b^3)⁻¹*wv ℓ z^4) +
     b*cs9.pr (hz K n) [] (F7.High s ℓ (2*k₁*b^4)):=by
   rw [vE,vE,ex,ex,cs9.pr,← cs9.B7,← cs9.C9]
   refine cs9.C5 fun h hh=>?_
   rw [A31]
   have hv:=B9.ai3 n s ℓ θ h
   have hsuf:=cs9.I7 (E3 n s ℓ θ) 0 h
   set z:=cs9.stp (E3 n s ℓ θ) 0 h
   have hp1:0≤2*E*b⁻¹*z.length:=by positivity
   have hp2:0≤(b^3)⁻¹*wv ℓ z^4 :=
    A13 (by positivity) ((by decide:Even 4).pow_nonneg _)
   by_cases hbad:h∈ F7.High s ℓ (2*k₁*b^4)
   ·rw [A15 hbad]
    have : |wv ℓ z| ≤ (b^3)⁻¹*wv ℓ z^4+b:=by
     have e4:wv ℓ z^4 = |wv ℓ z| ^ 4:=((by decide:Even 4).pow_abs _).symm
     rw [e4]
     have hx:=A29 (wv ℓ z)
     set x := |wv ℓ z|
     rcases A52 x b with h | h
     ·have:0≤(b^3)⁻¹*x^4:=by positivity
      linarith
     ·have h3:b^3≤ x^3:=by gcongr
      have:x≤(b^3)⁻¹*x^4:=by
       rw [C00,A18 (by positivity)]
       calc x*b^3≤ x*x^3:=by gcongr
        _=_:=by ring
      linarith
    refine B38 ?_ (by positivity)
    linarith [C12 (wv ℓ z),B64 (wv ℓ z)]
   ·rw [A23 hbad,A85,A70]
    refine B38 ?_ (by positivity)
    rcases hz':z with _ | ⟨c,t⟩
    ·simp [wv]
    rw [hz'] at hv hsuf hp2
    have hat:=hv.bi6
    have htl:t.length+1≤ hz K n:=by
     have:=hsuf.length_le;rw [A02,hh] at this;exact this
    have hts:t <:+ h:=(A10 c t).trans hsuf
    have hd:=F7.aw3 (n:=n) (κ:=κ+(K+1)) (H:=2*k₁*b^4)
     (E:=E*b^2) (L:=hz K n) h0 (fun s' hs' c hc hs''=>by
      obtain ⟨-,h3⟩:=H n s' hn1 hs'
      obtain ⟨h4,-⟩:=H n (run s' [c]) hn1 hs''
      rw [hb.p43] at h4
      refine ((h3 c).1 (h4 hc)).trans ?_
      rw [hb.p23];gcongr;exact A07 _ _)
     (fun t ht=>B9.T9 (hN₃.trans hn3) hs (by omega) ht) t (by omega) hat
     fun u hu ha=>B09.1 fun hc=>hbad ⟨u,hu.trans hts,ha,hc⟩
    have hl:=B9.at8 n s ℓ t
    have hp:=B9.E0 h0 hat
    have hd':=(A44.1 hd).2
    have hmid:=F7.br3 n
    have hw:-wv ℓ t≤2+2*E*b⁻¹*t.length:=by
     by_contra hcon
     rw [B09] at hcon
     have hx:0≤2+2*E*b⁻¹*t.length:=by positivity
     have h5:(n:ℝ)/2*(2+2*E*b⁻¹*t.length) < mid n*-wv ℓ t:=by
      have hn0:(0:ℝ) < n:=by rw [hb.n1];positivity
      calc _<(n:ℝ)/2*-wv ℓ t:=by gcongr
       _≤ _:=by gcongr;linarith
     have h6:(n:ℝ)/2*(2+2*E*b⁻¹*t.length)=n+E*b^2*t.length:=by
      rw [hb.n1];field_simp
     linarith
    have h7:-wv ℓ (c :: t)≤ -wv ℓ t+1:=by
     rw [B9.ah7];split_ifs <;> linarith
    have h8:2*E*b⁻¹*t.length≤2*E*b⁻¹*(c :: t).length:=by
     gcongr;simp
    linarith
  refine key.trans ?_
  rw [B9.Q7,B9.Q7,B9.M6,B9.K6,
   B9.K6]
  have e1:2*E*b⁻¹*vE K n s ℓ θ (fun z=>(z.length:ℝ))≤2*E*D:=by
   calc _≤2*E*b⁻¹*(D*b):=by gcongr
    _=_:=by field_simp
  have e2:(b^3)⁻¹*vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ F:=by
   calc _≤(b^3)⁻¹*(F*b^3):=by gcongr
    _=_:=by field_simp
  have e3:b*cs9.pr (hz K n) [] (F7.High s ℓ (2*k₁*b^4))≤ D:=by
   calc _≤ b*(D*b⁻¹):=by gcongr
    _=_:=by field_simp
  linarith
 ·have:vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ vE K n s ℓ θ (fun z=>wv ℓ z^2) :=
   B9.F5 fun z _=>by
    rcases A52 0 (wv ℓ z) with h | h
    ·rw [B07 (by linarith)];simpa using A35 (wv ℓ z)
    ·rw [A91 (by linarith),neg_sq]
  rw [B9.ck9] at this
  refine (this.trans hlen).trans ?_
  gcongr;nlinarith
lemma br2:bf9:=bv0 middle short
namespace F7
structure P12 (n:ℕ) (c:ℝ):Prop where
 n1:(n:ℝ)=c^12
 cq9:(n:ℝ)^(1/12:ℝ)=c
 p16:(n:ℝ)^(1/6:ℝ)=c^2
 p23:(n:ℝ)^(2/3:ℝ)=c^8
 p43:(n:ℝ)^(4/3:ℝ)=c^16
 m13:(n:ℝ)^(-(1/3):ℝ)=(c^4)⁻¹
 hh:hh n=(c^3)⁻¹
 p65:1≤ n→ c^14≤(n:ℝ)^(6/5:ℝ)
lemma p12 (n:ℕ):P12 n ((n:ℝ)^(1/12:ℝ)):=by
 have hn:(0:ℝ)≤ n:=A04 n
 have e:∀ k:ℕ,((n:ℝ)^(1/12:ℝ))^k=(n:ℝ)^((k:ℝ)/12):=fun k=>by
  rw [← A16,← A25 hn];congr 1;ring
 refine ⟨?_,rfl,?_,?_,?_,?_,?_,fun h1=>?_⟩
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e];norm_num
 ·rw [e,A51 hn];norm_num
 ·rw [e,TwoBasket.hh,A51 hn];norm_num
 ·rw [e];exact A32 (by exact_mod_cast h1) (by norm_num)
def bd0 (s:cs8) (ℓ:Bool) (M:ℝ) (k:A8):ℝ :=
 if ct2 s ℓ k.tail∧ ld ℓ (run s k.tail)≤ M then 1 else 0
lemma be5 (s:cs8) (ℓ:Bool) (M:ℝ) (t:A8):∀ l:A8,
  cs9.U4 t.length (bd0 s ℓ M) (l ++ t) =
   if ct2 s ℓ t then B6 (run s t) ℓ M l else 0
 | []=>by simp [cs9.al9,B6]
 | b :: l=>by
   rw [A28,cs9.ao7 (by simp),be5 s ℓ M t l,bd0,List.tail_cons,
    K3.ac4,ct0.H7]
   by_cases h:ct2 s ℓ t
   ·simp only [h,true_and,if_true,B6];ring
   ·simp [h]
lemma cn8 {s:cs8} {ℓ:Bool} {M B μ:ℝ} {N:ℕ} (hB:0≤ B) (h0:0≤ μ) (h1:μ≤1)
  (h4:4*μ*B≤1)
  (H:∀ t:A8,t.length≤ N→ ct2 s ℓ t→ ex (N-t.length) (B6 (run s t) ℓ M)≤ B) :
  ex N (fun h=>Real.exp (μ*B6 s ℓ M h))≤1+4*μ*ex N (B6 s ℓ M):=by
 have hF:cs9.as9 (bd0 s ℓ M) B N []:=fun l hl=>by
  rw [A31,ct0.X7]
  simp only [be5]
  by_cases ha:ct2 s ℓ l
  ·simpa only [ha,if_true] using H l hl ha
  ·simpa only [ha,if_false,ex,OMA.B8.C8] using hB
 have e:∀ h,cs9.U4 0 (bd0 s ℓ M) h=B6 s ℓ M h:=fun h=>by
  simpa [B9.ac5,run] using be5 s ℓ M [] h
 have:=cs9.bv5 (B:=1) (fun k=>by unfold bd0;split_ifs <;> norm_num)
  (fun k=>by unfold bd0;split_ifs <;> norm_num) h0 (by linarith) h4 hF
 have e':cs9.U4 0 (bd0 s ℓ M)=B6 s ℓ M:=funext e
 simpa only [A53,e',ex] using this
lemma by1 {n:ℕ} {s:cs8} {ℓ:Bool} {M:ℝ}:∀ z:A8,
  (∀ t,ℓ :: t <:+ z→ used s (ℓ :: t) < mid n→ ct2 s ℓ t∧ ld ℓ (run s t)≤ M) →
   I8 n s ℓ z≤ B6 s ℓ M z
 | [],_=>A12
 | b :: t,H=>by
   have ih:=by1 t fun u hu=>H u (hu.trans (A10 b t))
   rw [I8,B6]
   refine A37 ih ?_
   by_cases h:b=ℓ∧ used s (b :: t) < mid n
   ·obtain ⟨rfl,h⟩:=h
    rw [A09 ⟨rfl,h⟩,A09 (H t A06 h)]
   ·rw [A08 h];split_ifs <;> norm_num
lemma ay1 {n:ℕ} {s:cs8} {ℓ:Bool}:∀ z:A8,
  (∀ t,ℓ :: t <:+ z→ ¬ used s (ℓ :: t) < mid n)→ I8 n s ℓ z=0
 | [],_=>rfl
 | b :: t,H=>by
   rw [I8,ay1 t fun u hu=>H u (hu.trans (A10 b t)),A08,A70]
   rintro ⟨rfl,h⟩;exact H t A06 h
lemma bf0 (ℓ:Bool) (s:cs8) (t:A8):ld ℓ (run s t)≤ ld ℓ (run s (ℓ :: t)):=by
 rw [B9.W2,A09 rfl]
 have:(0:ℝ)≤ used s (ℓ :: t):=A04 _
 linarith
end F7
lemma cf4 (hL : bn1) (hA : bu3):bu4:=by
  intro K κ hK hκ
  obtain ⟨C₀,γ,hγ,N₁,H1⟩:=hL (κ+(K+1)) (by positivity)
  obtain ⟨A,γA,hA0,hγA,N₂,H2⟩:=hA (κ+(K+1)) (by positivity)
  obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
  set C:=max C₀ 0 with hC
  have hC0:0≤ C:=A03 _ _
  set G:=(1+C)/γ+1 with hG
  have hG1 : 1 ≤ G := by rw [hG];have:0≤(1+C)/γ:=by positivity
                         linarith
  have hG0:0 < G:=by linarith
  obtain ⟨N₄,hN₄⟩:=K3.ar9 (a:=1/12) (by norm_num) (G+G/γA+1)
  refine ⟨4*A*G^2+4*A*G+1,by positivity,max (max N₁ N₂) (max N₃ N₄),
    fun n s ℓ μ hn hs hst h0 h1 hμ hμ1=>?_⟩
  have hn1:=A22 (A22 hn)
  have hn2:=A14 (A22 hn)
  have hn3:=A22 (A14 hn)
  have hc:=hN₄ n (A14 (A14 hn))
  have hp:=F7.p12 n
  rw [hp.p16] at hμ1
  rw [hp.cq9]
  set c:=(n:ℝ)^(1/12:ℝ)
  have hGA:0 < G/γA:=by positivity
  have hc1:1≤ c:=by linarith
  have hc0:0 < c:=by linarith
  have hcard:=(HR n s hn3 hs).2.2
  have hn0:(0:ℝ) < n:=by rw [hp.n1];positivity
  have hMn:G*c^13/n=G*c:=by rw [hp.n1];field_simp
  have hM1:(n:ℝ)≤ G*c^13:=by
    rw [hp.n1]
    calc c^12=1*c^12*1:=by ring
      _≤ G*c^12*c:=by gcongr
      _=_:=by ring
  have hM2:G*c^13≤ γA*(n:ℝ)^(4/3:ℝ):=by
    rw [hp.p43]
    have:G≤ γA*c:=by
      have:G/γA≤ c:=by linarith
      rw [A17 hγA] at this;linarith
    calc G*c^13≤ γA*c*c^13*1:=by rw [A74];gcongr
      _≤ γA*c*c^13*c^2:=by gcongr;exact A27 hc1
      _=_:=by ring
  have hzl:=B9.ac9 K n
  have h23:1≤(n:ℝ)^(2/3:ℝ):=by rw [hp.p23];exact A27 hc1
  have hzm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by nlinarith
  have hE:∀ t:A8,t.length≤ hz K n→ Early (κ+(K+1)) n (run s t):=fun t ht =>
    B9.T9 (hN₃.trans hn3) hs (by omega) ht
  have hfut:∀ t:A8,t.length≤ hz K n→ ct2 s ℓ t →
      ex (hz K n-t.length) (B6 (run s t) ℓ (G*c^13))≤ A*(G*c)^2:=fun t ht ha=>by
    have hm:((hz K n-t.length:ℕ):ℝ)≤ hz K n:=by exact_mod_cast Nat.sub_le _ _
    have:=(H2 n (hz K n-t.length) (run s t) ℓ (G*c^13) hn2 (hE t ht) (hm.trans hzm) hM1 hM2
      (B9.E0 h0 ha)).2.1
    rwa [hMn] at this
  have hstart:ex (hz K n) (B6 s ℓ (G*c^13))≤ A*(G*c):=by
    have:=(H2 n (hz K n) s ℓ (G*c^13) hn2 (hE [] (A33 _)) hzm hM1 hM2 h0).1
      (by linarith)
    rwa [hMn] at this
  have hc2:1≤ c^2:=A27 hc1
  have hAG:0 < A*G:=by positivity
  have hAG2:0 < A*G^2:=by positivity
  have hμc:0≤ μ*c^2:=by positivity
  have hsup:4*μ*(A*(G*c)^2)≤1:=by
    have:0≤ μ*c^2*(4*A*G+1):=by positivity
    nlinarith
  have hμ2:μ≤1:=by
    have:0≤ μ*c^2*(4*A*G^2+4*A*G):=by positivity
    nlinarith
  have key:=F7.cn8 (by positivity) hμ hμ2 hsup hfut
  have hpt:vE K n s ℓ (hh n)
      (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
      ex (hz K n) (fun h=>Real.exp (μ*B6 s ℓ (G*c^13) h)):=by
    refine B9.af0 fun h hh'=>?_
    have hv:=B9.ai3 n s ℓ (hh n) h
    have hsuf:=cs9.I7 (E3 n s ℓ (hh n)) 0 h
    rw [hh'] at hv
    set z:=cs9.stp (E3 n s ℓ (hh n)) 0 h
    split_ifs with hsp
    · exact B55 (A13 hμ (K3.R6 _ _ _ _))
    refine A60.2 (A00 ?_ hμ)
    refine A19 (F7.by1 z fun t ht hu=>?_) (K3.V0 hsuf)
    have hlen:(ℓ :: t).length≤ hz K n:=ht.length_le.trans hv.len
    have hat:ct2 s ℓ t:=(hv.before t ((A10 ℓ t).trans ht) fun he=>by
      have:=ht.length_le;rw [he,A02] at this;omega).2
    refine ⟨hat,(F7.bf0 ℓ s t).trans ?_⟩
    have hof:=hv.be4 hsp ht (by simp) hu
    have hle:0≤ ld ℓ (run s (ℓ :: t)) :=
      (B9.E0 h0 hat).trans (F7.bf0 ℓ s t)
    have hed:=H1 n (run s (ℓ :: t)) ℓ hn1 (hE _ hlen) hle
    rw [B9.an2,hp.hh] at hof
    rw [hp.p43,hp.m13] at hed
    set d:=ld ℓ (run s (ℓ :: t))
    by_contra hcon
    rw [B09] at hcon
    have hi3:0<(c^3)⁻¹:=by positivity
    have e1:G*(c^3)⁻¹≤ d/c^16:=by
      rw [A18 (by positivity)]
      calc G*(c^3)⁻¹*c^16=G*c^13:=by field_simp
        _≤ d:=hcon.le
    have e2:G*(c^3)⁻¹≤1:=by
      rw [← A83,B26 (by positivity)]
      calc G≤ c:=by linarith
        _=c*1:=(A74 c).symm
        _≤ c*c^2:=by gcongr
        _=_:=by ring
    have e3:=A00 (le_min e2 e1) hγ.le
    have e4:γ*(G*(c^3)⁻¹)=(1+C+γ)*(c^3)⁻¹:=by rw [hG];field_simp
    have e5:C₀*(c^4)⁻¹≤ C*(c^3)⁻¹:=by
      have:(c^4)⁻¹≤(c^3)⁻¹:=by gcongr;norm_num
      exact A76 (A07 _ _) this (by positivity) hC0
    have e6:0 < γ*(c^3)⁻¹:=by positivity
    have e7:(1+C+γ)*(c^3)⁻¹=(c^3)⁻¹+C*(c^3)⁻¹+γ*(c^3)⁻¹:=by ring
    linarith only [e3,e4,e5,e6,e7,hed,hof]
  refine (hpt.trans key).trans ?_
  have g1:4*μ*ex (hz K n) (B6 s ℓ (G*c^13))≤4*μ*(A*(G*c)):=by gcongr
  have g2:0≤(4*A*G^2+1)*(μ*c):=by positivity
  have g3:(4*A*G^2+4*A*G+1)*μ*c =
      4*μ*(A*(G*c))+(4*A*G^2+1)*(μ*c):=by ring
  linarith only [g1,g2,g3]
lemma cq5:bu4:=cf4 (bj9 middle short) (smallA middle)
namespace F7
lemma ca1 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x)≤1-x+x^2:=by
  rw [B90,inv_le_iff_one_le_mul₀ (A26 x)]
  have h1:=A94 x
  have h2:0≤1-x+x^2:=by nlinarith [A35 (x-1)]
  calc (1 : ℝ) ≤ 1 + x ^ 3 := by have:0≤ x^3:=by positivity
                                 linarith
    _=(1-x+x^2)*(x+1):=by ring
    _≤ _:=by gcongr
lemma ae9 {n:ℕ} {s:cs8} {ℓ:Bool} {M:ℝ} {z:A8}:∀ h:A8,
  (∀ t,(!ℓ) :: t <:+ h→ ct2 s ℓ ((!ℓ) :: t)→ ld ℓ (run s t) < M →
   (!ℓ) :: t <:+ z∧ mid n < used s ((!ℓ) :: t))→ z <:+ h →
   D6 s ℓ M h≤ ab7 n s ℓ z
 | [],_,hz=>by rw [A72.1 hz];exact A12
 | b :: t,H,hz=>by
   have H':∀ u,(!ℓ) :: u <:+ t→ ct2 s ℓ ((!ℓ) :: u)→ ld ℓ (run s u) < M →
     (!ℓ) :: u <:+ z∧ mid n < used s ((!ℓ) :: u) :=
    fun u hu=>H u (hu.trans (A10 b t))
   rw [D6]
   rcases A48.1 hz with rfl | hz'
   ·have ih:=ae9 (z:=t) t (fun u hu h1 h2=>⟨hu,(H' u hu h1 h2).2⟩)
     A06
    rw [ab7]
    refine A37 ih ?_
    by_cases h:b=!ℓ∧ ct2 s ℓ (b :: t)∧ ∀ u,u <:+ t→ ld ℓ (run s u) < M
    ·obtain ⟨rfl,h1,h2⟩:=h
     rw [A09 ⟨rfl,h1,h2⟩,
      A09 ⟨rfl,(H t A06 h1 (h2 t A06)).2⟩]
    ·rw [A08 h];split_ifs <;> norm_num
   ·have ih:=ae9 t H' hz'
    rw [A08,A70]
    ·exact ih
    ·rintro ⟨rfl,h1,h2⟩
     have h3:=(H t A06 h1 (h2 t A06)).1.length_le
     have h4:=hz'.length_le
     rw [A02] at h3;omega
end F7
lemma cf6 (hS:ah9) (hB:bs9):bu2:=by
 intro K κ lam hK hκ hlam hlam1
 have hκ1:(1:ℝ)≤ κ+(K+1):=by
  have:(0:ℝ)≤ K:=A04 K
  linarith
 obtain ⟨C₀,γ₀,-,N₁,H1⟩:=hS (κ+(K+1)) (by positivity)
 obtain ⟨B₀,γB,A,hγB,N₂,H2⟩:=hB (κ+(K+1)) hκ1
 obtain ⟨N₃,hN₃,HR⟩:=B9.room K κ
 set C:=max C₀ 1 with hC
 have hC1:1≤ C:=A03 _ _
 set B:=max B₀ 1 with hBdef
 have hB1:1≤ B:=A03 _ _
 set g:=lam/C with hg
 have hg0:0 < g:=by positivity
 have hg1:g≤1:=by rw [hg,B26 (by positivity)];linarith
 obtain ⟨N₄,hN₄⟩:=K3.ar9 (a:=1/12) (by norm_num) (1/g + |A| / g+1)
 set γ:=min (γB*g/2) (γB/(2*B*g^2)) with hγ
 refine ⟨γ,by positivity,max (max N₁ N₂) (max N₃ N₄),fun n s ℓ μ hn hs hst h0 h1=>?_⟩
 have hn1:=A22 (A22 hn)
 have hn2:=A14 (A22 hn)
 have hn3:=A22 (A14 hn)
 have hc:=hN₄ n (A14 (A14 hn))
 have hcard:=(HR n s hn3 hs).2.2
 have hp:=F7.p12 n
 rw [hp.p16,hp.cq9]
 set c:=(n:ℝ)^(1/12:ℝ)
 have hga:0<1/g:=by positivity
 have hgA:0 ≤ |A| / g:=by positivity
 have hc1:1≤ c:=by linarith
 have hc0:0 < c:=by linarith
 have hθ:0 < hh n:=by rw [hp.hh];positivity
 constructor
 ·intro h hl hsp
  have hv:=B9.ai3 n s ℓ (-lam*hh n) h
  refine F7.ay1 _ fun t ht hu=>?_
  have h2:=hv.be4 hsp ht (by simp) hu
  have h3:=hv.R8 hst h0 (by omega) ht
  nlinarith
 intro hμ hμ1
 have hn0:(0:ℝ) < n:=by rw [hp.n1];positivity
 have hMn:g*c^13/n=g*c:=by rw [hp.n1];field_simp
 have hgc:1≤ g*c:=by
  have:1/g≤ c:=by linarith
  rw [A17 hg0] at this;linarith
 have hAc:A≤ g*c:=by
  have : |A| / g≤ c:=by linarith
  rw [A17 hg0] at this;linarith [A30 A]
 have hM1:A*n≤ g*c^13:=by
  rw [hp.n1]
  calc A*c^12≤ g*c*c^12:=by gcongr
   _=_:=by ring
 have hM2:g*c^13≤(n:ℝ)^(6/5:ℝ):=by
  refine A19 ?_ (hp.p65 (hN₃.trans hn3))
  calc g*c^13≤ c*c^13:=by gcongr;linarith
   _=_:=by ring
 have hzl:=B9.ac9 K n
 have hzg:=B9.be9 K n
 have h23:1≤(n:ℝ)^(2/3:ℝ):=by rw [hp.p23];exact A27 hc1
 have hK':(1:ℝ)≤ K:=by exact_mod_cast hK
 have hzm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by nlinarith
 have hzm':(n:ℝ)^(2/3:ℝ)≤ hz K n:=by nlinarith
 have hE:∀ t:A8,t.length≤ hz K n→ Early (κ+(K+1)) n (run s t):=fun t ht =>
  B9.T9 (hN₃.trans hn3) hs (by omega) ht
 obtain ⟨m1,m2⟩:=H2 n (hz K n) s ℓ (g*c^13) hn2 (hE [] (A33 _)) hzm' hzm hM1 hM2 h0 h1
 rw [hMn] at m1 m2
 have hpt:vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0) ≤
   ex (hz K n) (fun h=>1-μ*D6 s ℓ (g*c^13) h +
    μ^2*D6 s ℓ (g*c^13) h^2):=by
  refine B9.af0 fun h hh'=>?_
  have hv:=B9.ai3 n s ℓ (-lam*hh n) h
  have hsuf:=cs9.I7 (E3 n s ℓ (-lam*hh n)) 0 h
  rw [hh'] at hv
  set z:=cs9.stp (E3 n s ℓ (-lam*hh n)) 0 h
  have hN:=K3.ab3 s ℓ (g*c^13) h
  have hx:=F7.ca1 (A13 hμ hN)
  rw [B43] at hx
  refine A19 ?_ hx
  split_ifs with hr
  swap
  ·exact (A26 _).le
  refine A60.2 ?_
  rw [neg_mul,neg_le_neg_iff]
  refine A00 (F7.ae9 h (fun t ht ha hlt=>?_) hsuf) hμ
  have hlen:((!ℓ) :: t).length≤ hz K n:=by rw [← hh'];exact ht.length_le
  have htz:(!ℓ) :: t <:+ z:=by
   rcases A46 ht hsuf with h | h
   ·exact h
   ·exact absurd (B9.al7 ha h) hr.2
  refine ⟨htz,?_⟩
  obtain ⟨-,-,hne⟩:=B9.aa9 hst (h:=(!ℓ) :: t) (by simp) (by omega)
  by_contra hcon
  have hu:used s ((!ℓ) :: t) < mid n:=C27 (A67.1 hcon) hne
  have h2:=hv.be4 hr.1 htz (by simp) hu
  have hla:ld ℓ (run s ((!ℓ) :: t))≤ g*c*n:=by
   rw [B9.W2,A08 (by cases ℓ <;> simp)]
   have:(0:ℝ)≤ used s ((!ℓ) :: t):=A04 _
   have:g*c^13=g*c*n:=by rw [hp.n1];ring
   linarith
  have h3:=(H1 n _ ℓ (g*c) hn1 (hE _ hlen) hgc (B9.E0 h0 ha) hla).2
  rw [B9.ae7,hp.hh] at h2
  rw [hp.m13] at h3
  have h4:C₀*(g*c)*(c^4)⁻¹≤ C*(g*c)*(c^4)⁻¹:=by
   gcongr;exact A07 _ _
  have h5:C*(g*c)*(c^4)⁻¹=lam*(c^3)⁻¹:=by rw [hg];field_simp
  linarith
 refine hpt.trans ?_
 rw [ex,cs9.C9,cs9.V8,OMA.B8.C8,
  cs9.B7,cs9.B7]
 have f1:μ*(γB*(g*c))≤ μ*A9 (hz K n) [] (D6 s ℓ (g*c^13)) :=
  A00 m1 hμ
 have f2:μ^2*A9 (hz K n) [] (fun h=>D6 s ℓ (g*c^13) h^2) ≤
   μ^2*(B*(g*c)^3):=by
  refine A00 (m2.trans ?_) (by positivity)
  gcongr;exact A07 _ _
 have f3:μ*c^2*(2*B*g^2)≤ γB:=by
  rw [← A18 (by positivity)];exact hμ1.trans (A69 _ _)
 have f4:μ^2*(B*(g*c)^3)≤ μ*(γB*(g*c))/2:=by
  have:=A00 f3 (show 0≤ μ*(g*c)/2 by positivity)
  calc _=μ*(g*c)/2*(μ*c^2*(2*B*g^2)):=by ring
   _≤ _:=this
   _=_:=by ring
 have f5:γ*μ*c≤ μ*(γB*(g*c))/2:=by
  calc γ*μ*c≤ γB*g/2*μ*c:=by gcongr;exact A80 _ _
   _=_:=by ring
 linarith
lemma cr1:bu2:=cf6 short (cp5 middle)
end TwoBasket
end

/- Part: C4 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Floor
open cs9 (pr wlk stw)
namespace C4
lemma R5 {f g:A8→ ℝ}:∀ {h:A8},(∀ t,t <:+ h→ t≠ []→ f t≤ g t) →
  B5 f h≤ B5 g h
 | [],_=>A12
 | _ :: h,H=>A37 (H _ A06 (by simp))
   (R5 fun t ht=>H t (ht.trans (A10 _ _)))
lemma ae1 (f g:A8→ ℝ):∀ h:A8,
  B5 (fun t=>f t+g t) h=B5 f h+B5 g h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,ae1 f g h];ring
lemma T8 (c:ℝ) (f:A8→ ℝ):∀ h:A8,
  B5 (fun t=>c*f t) h=c*B5 f h
 | []=>by simp [B5]
 | b :: h=>by simp only [B5,T8 c f h];ring
lemma W5 {f:A8→ ℝ} (H:∀ t,0≤ f t):∀ h:A8,0≤ B5 f h
 | []=>A12
 | _ :: h=>B87 (H _) (W5 H h)
lemma ar7 {f:A8→ ℝ} (H:∀ t,0≤ f t) {t:A8}:∀ {h:A8},t <:+ h →
  B5 f t≤ B5 f h
 | [],ht=>by rw [A72.1 ht]
 | b :: h,ht=>by
   rcases A48.1 ht with rfl | ht
   ·exact A12
   ·exact (ar7 H ht).trans (le_add_of_nonneg_left (H _))
lemma bj4 (s:cs8) (f:ℕ→ ℝ):∀ h:A8,h.length≤ s.cs7.card →
  B5 (fun t=>f (used s t)) h+∑ i∈(run s h).cs7,f i=∑ i∈ s.cs7,f i
 | [],_=>by simp [B5,run]
 | b :: h,hl=>by
   have hl':h.length < s.cs7.card:=by simpa using hl
   have ih:=bj4 s f h hl'.le
   have:=B27 _ f (ct0.aa0 hl' b)
   have e:(run s (b :: h)).cs7=(run s h).cs7.erase (ct3 (run s h) b):=S5 _ _ _
   rw [e]
   change f (ct3 (run s h) b)+B5 _ h+_=_
   linarith
lemma bz6 (A:Finset ℕ) (m:ℝ) :
  (A.card:ℝ)^2/8-A.card/4≤ ∑ i∈ A,|(i:ℝ)-m| := by
 set k:ℝ:=A.card/4 with hk
 have hk0:0≤ k:=by positivity
 set B:=A.filter fun i:ℕ => |(i:ℝ)-m| < k
 have hB:(B.card:ℝ)≤2*k+1:=by
  rcases B.eq_empty_or_nonempty with h | h
  ·rw [h];simp;linarith
  ·have h1:=(A11.1 (B.max'_mem h)).2
   have h2:=(A11.1 (B.min'_mem h)).2
   have h3:B⊆ Finset.Icc (B.min' h) (B.max' h):=fun i hi =>
    A38.2 ⟨B.min'_le i hi,B.le_max' i hi⟩
   have h4:=A47 h3
   rw [A86] at h4
   have h5:(B.card:ℝ)+B.min' h≤ B.max' h+1:=by
    have:=B.min'_le _ (B.max'_mem h)
    exact_mod_cast (by omega:B.card+B.min' h≤ B.max' h+1)
   rw [abs_lt] at h1 h2
   linarith
 have h1:∑ i∈ A,(k-if |(i:ℝ)-m| < k then k else 0)≤ ∑ i∈ A,|(i:ℝ)-m| := by
  refine A68 fun i _=>?_
  split_ifs with h
  ·simp
  ·linarith [A67.1 h]
 rw [A81,← B71,B00,B00] at h1
 simp only [B32] at h1
 refine A19 ?_ h1
 have h2:(A.card:ℝ)=4*k:=by rw [hk];ring
 rw [h2]
 nlinarith [A01 hB hk0]
lemma bv3 (s:cs8) (m:ℝ) {h:A8} (hl:h.length≤ s.cs7.card) :
  (h.length:ℝ)^2/8-h.length/4≤ B5 (fun t => |(used s t:ℝ)-m|) h:=by
 have h1:=bj4 s (fun i => |(i:ℝ)-m|) h hl
 have hs:=ct0.E9 s h
 have h2:=Finset.sum_sdiff (f:=fun i:ℕ => |(i:ℝ)-m|) hs
 have h3:=bz6 (s.cs7 \ (run s h).cs7) m
 have h4:(s.cs7 \ (run s h).cs7).card=h.length:=by
  rw [C04 hs,ct0.E4];omega
 rw [h4] at h3
 linarith
lemma ap4 (s:cs8) (b:Bool) (t:A8) :
  ((run s (b :: t)).lead:ℝ)=(run s t).lead+sg b*used s (b :: t) :=
 ct0.U8 _ _ _
lemma ci7 (b:Bool):sg b=1∧ sg (!b)=-1∨ sg b=-1∧ sg (!b)=1:=by
 cases b <;> simp [sg]
lemma ax9 (ε:A8→ Bool) (t:A8) (b:Bool) :
  (b=ε t∧ stw ε t b=1)∨(b=!ε t∧ stw ε t b=-1):=by
 unfold stw;cases b <;> cases ε t <;> simp
lemma ax6 (s:cs8) (ct8:Bool) (t:A8) :
  sg (leader s ct8 t)*((run s t).lead:ℝ) = |((run s t).lead:ℝ)| := by
 unfold leader
 split_ifs with h1 h2
 ·have:(0:ℝ)<(run s t).lead:=by exact_mod_cast h1
  rw [A75 this];simp [sg]
 ·have:((run s t).lead:ℝ)<0:=by exact_mod_cast h2
  rw [B37 this];simp [sg]
 ·have:(run s t).lead=0:=by omega
  simp [this]
lemma step (s:cs8) (ct8 b:Bool) (t:A8) :
  |((run s t).lead:ℝ)| + stw (leader s ct8) t b*used s (b :: t) ≤
   |((run s (b :: t)).lead:ℝ)| := by
 have h:=ax6 s ct8 t
 rw [ap4,← h]
 set c:=(used s (b :: t):ℝ)
 set d:=((run s t).lead:ℝ)
 rcases ax9 (leader s ct8) t b with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h2] <;>
  rcases ci7 (leader s ct8 t) with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
  (rw [h3];rw [h1];first | rw [h3] | rw [h4]) <;>
  first
  | linarith [A30 (d+1*c),C12 (d+1*c)]
  | linarith [A30 (d+-1*c),C12 (d+-1*c)]
def wrong (s:cs8) (ct8:Bool) (m:ℝ):A8→ ℝ
 | []=>0
 | b :: t=>if stw (leader s ct8) t b*((used s (b :: t):ℝ)-m) < 0 then
   |(used s (b :: t):ℝ)-m| else 0
lemma W8 (s:cs8) (ct8:Bool) (m:ℝ) (h:A8):0≤ wrong s ct8 m h:=by
 cases h with
 | nil=>exact A12
 | cons b t=>simp only [wrong];split_ifs <;> positivity
lemma bs8 (s:cs8) (ct8:Bool) (m:ℝ):∀ h:A8,
  m*wlk (leader s ct8) 0 h+B5 (fun t => |(used s t:ℝ)-m|) h
   - 2*B5 (wrong s ct8 m) h ≤ |((run s h).lead:ℝ)|
 | []=>by simp [wlk,B5]
 | b :: t=>by
   have ih:=bs8 s ct8 m t
   have h1:=step s ct8 b t
   rw [cs9.O4 (A33 _)]
   simp only [B5,wrong]
   set y:=(used s (b :: t):ℝ)-m with hy
   have hc:(used s (b :: t):ℝ)=m+y:=by rw [hy];ring
   rw [hc] at h1
   rcases ax9 (leader s ct8) t b with ⟨_,h2⟩ | ⟨_,h2⟩ <;> rw [h2] at h1 ⊢ <;>
    split_ifs with h3
   ·rw [B37 (by linarith)];linarith
   ·rw [A34 (by linarith)];linarith
   ·rw [A75 (by linarith)];linarith
   ·rw [B12 (by linarith)];linarith
lemma U9 {s:cs8} {b:Bool} {t:A8} (hl:(b :: t).length≤ s.cs7.card) :
  used s (b :: t)∈ s.cs7 :=
 ct0.E9 s t (ct0.aa0 (by simpa using hl) b)
lemma ch6 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) {h:A8}
  (hl:h.length≤ s.cs7.card) (ht:turn s h) : |((run s h).lead:ℝ)| ≤ n:=by
 cases h with
 | nil=>exact ht.elim
 | cons b t =>
   have hc:(used s (b :: t):ℝ)≤ n:=by
    exact_mod_cast (A38.1 (hs (U9 hl))).2
   have hc0:(0:ℝ)≤ used s (b :: t):=A04 _
   rcases ht with h0 | h0
   ·rw [h0];simp
   ·have h1:((run s t).lead:ℝ)*(run s (b :: t)).lead<0:=by exact_mod_cast h0
    rw [ap4] at h1 ⊢
    set d:=((run s t).lead:ℝ)
    rw [A44]
    rcases mul_neg_iff.1 h1 with ⟨h2,h3⟩ | ⟨h2,h3⟩ <;> cases b <;>
     simp only [sg,if_true,if_false,A39] at h3 ⊢ <;>
     constructor <;> linarith
lemma cl0 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n) (ct8:Bool) {m:ℝ}
  (hm0:0≤ m) (hmn:m≤ n) {h:A8} (hl:h.length≤ s.cs7.card) :
  wrong s ct8 m h≤2*(|(used s h:ℝ)-m| * (1-Real.sign ((used s h:ℝ)-m)*ct1 s h))
   + n*Set.indicator {h | Takes s h} (fun _=>1) h:=by
 classical
 cases h with
 | nil=>simp [wrong,ct1,B16];split_ifs <;> positivity
 | cons b t =>
   have hc:(used s (b :: t):ℝ)≤ n:=by
    exact_mod_cast (A38.1 (hs (U9 hl))).2
   have hc0:(0:ℝ)≤ used s (b :: t):=A04 _
   have hX:=A44.1 (Floor.X0 s (b :: t))
   have hlead:=ap4 s b t
   have hld:=ax6 s ct8 t
   have habs:=A29 ((run s t).lead:ℝ)
   have hind:0≤ Set.indicator {h | Takes s h} (fun _=>(1:ℝ)) (b :: t) :=
    cs9.F3 _ _
   simp only [wrong]
   set c:=(used s (b :: t):ℝ)
   set X:=ct1 s (b :: t) with hXd
   have hy : |c-m| ≤ n:=A44.2 ⟨by linarith,by linarith⟩
   have hsq:sg b*sg b=1:=by cases b <;> simp [sg]
   rcases ax9 (leader s ct8) t b with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h2] <;> split_ifs with h3
   ·
    have hX0:0≤ X:=by
     have:sg (!b)*((run s (b :: t)).lead:ℝ)≤0:=by
      rw [ct0.V6,hlead];rw [← h1] at hld;nlinarith
     have:=ab8 _ _ this
     rw [ct0.V6] at this
     change 0≤ sg b*q1 _;linarith
    rw [A98 (by linarith)]
    have:=A29 (c-m)
    nlinarith [A13 this hX0,A13 (A04 (α:=ℝ) n) hind]
   ·have:0≤1-Real.sign (c-m)*X:=by
     rcases C03 (c-m) with h | h | h <;> rw [h] <;> linarith
    positivity
   ·have hb:sg b=- sg (leader s ct8 t):=by rw [h1,ct0.V6]
    have hbt:sg b*((run s t).lead:ℝ)≤0:=by rw [hb];linarith
    rw [A99 (by linarith)]
    have hy0:=A29 (c-m)
    by_cases hT:Takes s (b :: t)
    ·rw [A15 (show b :: t∈ {h | Takes s h} from hT)]
     nlinarith [A13 hy0 (by linarith:0≤1-X)]
    ·have hX1:X≤1/2:=by
      by_contra hX2
      by_cases h4:sg b*((run s (b :: t)).lead:ℝ)≤0
      ·have:X≤0:=ab8 _ _ h4
       linarith
      ·exact hT ⟨b,t,rfl,hbt,B09.1 h4,B09.1 hX2⟩
     nlinarith [A13 (A04 (α:=ℝ) n) hind,
      A13 hy0 (by linarith:0≤1/2-X)]
   ·have:0≤1-Real.sign (c-m)*X:=by
     rcases C03 (c-m) with h | h | h <;> rw [h] <;> linarith
    positivity
lemma W3 {r:ℕ} {f g:A8→ ℝ} (H:∀ h:A8,h.length=r→ f h≤ g h) :
  ex r f≤ ex r g :=
 cs9.C5 fun l hl=>H _ (by simpa using hl)
lemma ac8 {n:ℕ} {s:cs8} (hs:s.cs7⊆ Finset.Icc 1 n)
  (hne:s.cs7.Nonempty):0≤ med s.cs7∧ med s.cs7≤ n:=by
 have h:=A44.1 ((am2 n s hs).2 hne)
 have h1:(1:ℝ)≤ s.cs7.card:=by exact_mod_cast B08.2 hne
 unfold ct4 at h
 constructor <;> linarith [h.1,h.2]
lemma cb4 {n:ℕ} {s:cs8}
  (hs:s.cs7⊆ Finset.Icc 1 n) (hne:s.cs7.Nonempty) (ct8:Bool) :
  ex s.cs7.card (B5 (wrong s ct8 (med s.cs7)))≤2*Lam s+2*n:=by
 obtain ⟨h0,h1⟩:=ac8 hs hne
 have h2:ex s.cs7.card (B5 fun h=>Set.indicator {h | Takes s h} (fun _=>1) h)≤2 :=
  cf5 s
 have h3:=(cg9 s).2.2.2.2
 have h4:ex s.cs7.card (B5 (wrong s ct8 (med s.cs7)))≤ ex s.cs7.card fun h =>
   2*B5 (fun h => |(used s h:ℝ)-med s.cs7| *
    (1-Real.sign ((used s h:ℝ)-med s.cs7)*ct1 s h)) h +
   n*B5 (fun h=>Set.indicator {h | Takes s h} (fun _=>1) h) h:=by
  refine W3 fun h hl=>?_
  rw [← T8,← T8,← ae1]
  exact R5 fun t ht _=>cl0 hs ct8 h0 h1 (ht.length_le.trans hl.le)
 unfold ex at h2 h3 h4 ⊢
 rw [cs9.C9,cs9.B7,cs9.B7,← h3] at h4
 nlinarith [A00 h2 (A04 (α:=ℝ) n)]
lemma cd2 (ε:A8→ Bool) (r J:ℕ) {a:ℝ} (ha:0≤ a) :
  pr r [] {k | ∃ t,t <:+ k∧ J≤ t.length∧ wlk ε 0 t≤ -(a*t.length)} ≤
   Real.exp (-(a^2*J/2)):=by
 set Z:A8→ ℝ:=fun k=>Real.exp (-a*wlk ε 0 k-a^2/2*k.length) with hZ
 have h1:=cs9.av1 (n:=r) (h:=[]) (Z:=Z) (Real.exp (a^2*J/2))
  (fun _=>(A26 _).le) ?_
 ·have h3:Z []=1:=by simp [hZ,wlk]
  rw [h3] at h1
  rw [B90,← B48,A18 (A26 _),B29]
  refine A19 (A00 (cs9.ad3 ?_) (A26 _).le) h1
  rintro l _ ⟨t,ht,hJ,hw⟩
  refine ⟨t,ht,by simp,A60.2 ?_⟩
  have hJ':(J:ℝ)≤ t.length:=by exact_mod_cast hJ
  nlinarith [A00 hw ha,A00 hJ' (A35 a)]
 ·intro l _
  simp only [hZ,cs9.O4 (A33 _),A02]
  rw [cs9.am0 ε _ (fun y=>Real.exp (-a*(wlk ε 0 (l ++ [])+y) -
   a^2/2*((l ++ []:A8).length+1:ℕ)))]
  have hc:=B58 a
  rw [Real.cosh_eq] at hc
  set w:=wlk ε 0 (l ++ [])
  set u:=(l ++ []:A8).length
  have e1:-a*(w+1)-a^2/2*((u+1:ℕ):ℝ) =
   (-a*w-a^2/2*u)+-(a^2/2)+-a:=by push_cast;ring
  have e2:-a*(w+-1)-a^2/2*((u+1:ℕ):ℝ) =
   (-a*w-a^2/2*u)+-(a^2/2)+a:=by push_cast;ring
  rw [e1,e2]
  set v:=-a*w-a^2/2*u
  simp only [A41]
  have h5:Real.exp (-(a^2/2))*Real.exp (a^2/2)=1:=by
   rw [← A41];simp
  have:=A00 hc (B80 (A26 v) (A26 (-(a^2/2)))).le
  nlinarith [A26 v]
end C4
lemma late:cd9:=by
 obtain ⟨C₁,hC₁⟩:=bh8
 refine ⟨2048+64*max C₁ 0+64,fun n J s hn hs hmiss hJ=>?_⟩
 set C₂:=max C₁ 0 with hC₂
 have hC₂0:0≤ C₂:=A03 _ _
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hJ':(1:ℝ)≤ J:=by exact_mod_cast hJ
 have hJ0:(0:ℝ) < J:=by linarith
 set z:ℝ:=(n:ℝ)^(2/3:ℝ) with hz
 have hz43:(n:ℝ)^(4/3:ℝ)=z^2:=by
  rw [hz,← A16,← A25 hn0.le];norm_num
 have hz2:z^3=(n:ℝ)^2:=by
  rw [hz,← A16,← A25 hn0.le,← A16];norm_num
 have hz1:1≤ z:=A49 hn' (by norm_num)
 have hnz:(n:ℝ)≤ z^2:=by
  rw [← hz43];simpa using A32 hn' (by norm_num:(1:ℝ)≤4/3)
 rw [hz43]
 change pr s.cs7.card [] _≤ _
 set D:Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
 rcases lt_or_ge (J:ℝ) (16*z) with hsmall | hbig
 ·refine (cs9.aj9 _ _ _).trans ?_
  rw [A18 (by positivity)]
  nlinarith
 rcases s.cs7.eq_empty_or_nonempty with he | hne
 ·have:pr s.cs7.card [] D≤ pr s.cs7.card [] ∅:=by
   refine cs9.ad3 fun l hl=>?_
   rintro ⟨t,ht,h1,-⟩
   have:=ht.length_le
   rw [he,C07] at hl;simp only [A31] at this;omega
  refine this.trans ?_
  simp only [pr,Set.indicator_empty,OMA.B8.C8]
  positivity
 obtain ⟨hm0,hmn⟩:=C4.ac8 hs hne
 set m:=med s.cs7
 set ε:=leader s true
 set a:ℝ:=J/(32*n) with ha
 have ha0:0≤ a:=by positivity
 have hsub:pr s.cs7.card [] D≤ pr s.cs7.card []
   ({k | ∃ t,t <:+ k∧ J≤ t.length∧ wlk ε 0 t≤ -(a*t.length)} ∪
    {k | (J:ℝ)^2/32≤ B5 (C4.wrong s true m) k}):=by
  refine cs9.ad3 fun l hl=>?_
  rintro ⟨t,ht,h1,h2⟩
  by_cases hw:wlk ε 0 t≤ -(a*t.length)
  ·exact Or.inl ⟨t,ht,h1,hw⟩
  right
  have htl:t.length≤ s.cs7.card:=by
   have:=ht.length_le;simp only [A31] at this;omega
  have h3:=C4.ch6 hs htl h2
  have h4:=C4.bs8 s true m t
  have h5:=C4.bv3 s m htl
  have h6:=C4.ar7 (C4.W8 s true m) ht
  have hu:(J:ℝ)≤ t.length:=by exact_mod_cast h1
  change (J:ℝ)^2/32≤ _
  refine A19 ?_ h6
  set u:=(t.length:ℝ)
  have h7:-(J*u/32)≤ m*wlk ε 0 t:=by
   have e:(J:ℝ)*u/32=n*(a*u):=by rw [ha];field_simp
   rw [e]
   have:m*(a*u)≤ n*(a*u):=by gcongr
   nlinarith [A00 (B09.1 hw).le hm0]
  have hu16:16*z≤ u:=hbig.trans hu
  nlinarith
 refine hsub.trans ((cs9.bb3 _ _ _ _).trans ?_)
 have hp1:=C4.cd2 ε s.cs7.card J ha0
 have hp2:=cs9.ca9 (n:=s.cs7.card) (h:=[]) (f:=B5 (C4.wrong s true m))
  (a:=(J:ℝ)^2/32) (by positivity)
  fun _ _=>C4.W5 (C4.W8 s true m) _
 have hp3:=C4.cb4 hs hne true
 have hp4:Lam s≤ C₂*z^2:=by
  refine (hC₁ n s hn hs hmiss).1.trans ?_
  rw [hz43];gcongr;exact A07 _ _
 have hq2:pr s.cs7.card [] {k | (J:ℝ)^2/32≤ B5 (C4.wrong s true m) k} ≤
   (64*C₂+64)*z^2/J^2:=by
  refine hp2.trans ?_
  rw [A58 (by positivity) (by positivity)]
  have:A9 s.cs7.card [] (B5 (C4.wrong s true m))≤(2*C₂+2)*z^2:=by
   refine hp3.trans ?_;nlinarith
  nlinarith [A01 this (A35 (J:ℝ))]
 have hq1:Real.exp (-(a^2*J/2))≤2048*z^2/J^2:=by
  have e:a^2*J/2=J^3/(2048*z^3):=by
   rw [hz2,ha];field_simp;norm_num
  rw [e,B90,inv_le_comm₀ (A26 _) (by positivity)]
  refine A19 ?_ ((B76 A71).trans (A94 _))
  rw [inv_div,A58 (by positivity) (by positivity)]
  have:z≤ J:=by linarith
  have h0:0≤(J:ℝ)^2*z^2:=by positivity
  nlinarith [A00 this h0]
 calc _≤2048*z^2/J^2+(64*C₂+64)*z^2/J^2:=A37 (hp1.trans hq1) hq2
  _=_:=by ring
namespace C4
def an6 (s:cs8):A8→ Prop
 | []=>False
 | b :: t=>0≤ ld b (run s t)
lemma Y6 {s:cs8} {ct8:Bool} {h:A8} (H:D9 s ct8 h) :
  an6 s h:=by
 cases h with
 | nil=>exact H
 | cons b t =>
   change b=_ at H
   change 0≤ sg b*_
   rw [H,ax6];exact A29 _
def later (s:cs8) (u h:A8):ℝ :=
 Set.indicator {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t} (fun _=>1) h
def ad0 (s:cs8) (h:A8):ℝ :=
 A9 (s.cs7.card-h.length) h (later s h)
lemma ac1 (s:cs8) (u h:A8):0≤ later s u h:=cs9.F3 _ _
lemma ab9 (s:cs8) (u h:A8):later s u h≤1:=cs9.at1 _ _
lemma ao3 (s:cs8) (h:A8):0≤ ad0 s h :=
 cs9.D8 fun _ _=>ac1 _ _ _
lemma bc1 {s:cs8} {b:Bool} {h:A8} (h0:0 < ld b (run s h)):∀ l:A8,
  ld b (run s (l ++ h))≤0→ ∃ t,t <:+ l ++ h∧ h.length < t.length∧ turn s t
 | [],hl=>absurd h0 (A67.2 hl)
 | c :: l,hl=>by
   rcases C15 (ld b (run s (l ++ h))) 0 with h1 | h1
   ·obtain ⟨t,h2,h3⟩:=bc1 h0 l h1
    exact ⟨t,h2.trans (A10 _ _),h3⟩
   ·refine ⟨c :: (l ++ h),A06,by simp,?_⟩
    rcases eq_or_lt_of_le hl with h2 | h2
    ·left
     have:sg b≠0:=by cases b <;> simp [sg]
     have:=(mul_eq_zero.1 h2).resolve_left this
     exact_mod_cast this
    ·right
     have h3:=mul_neg_of_pos_of_neg h1 h2
     have e:ld b (run s (l ++ h))*ld b (run s (c :: l ++ h)) =
       ((run s (l ++ h)).lead:ℝ)*(run s (c :: l ++ h)).lead:=by
      unfold ld;cases b <;> simp [sg]
     rw [e] at h3
     exact_mod_cast h3
lemma ar3 {s:cs8} (h0:0 ∉ s.cs7) {h:A8} (hl:h.length≤ s.cs7.card)
  (hL:an6 s h):0≤ ct1 s h∧1-ct1 s h≤2*ad0 s h:=by
 cases h with
 | nil=>exact hL.elim
 | cons b t =>
   have hc:(0:ℝ) < used s (b :: t):=by
    have:used s (b :: t)≠0:=fun h=>h0 (h ▸ U9 hl)
    exact_mod_cast C06 this
   have hsq:sg b*sg b=1:=by cases b <;> simp [sg]
   have hpos:0 < ld b (run s (b :: t)):=by
    unfold ld;rw [ap4]
    have:0≤ sg b*((run s t).lead:ℝ):=hL
    nlinarith
   have hoff:ct1 s (b :: t)=sg b*q1 (run s (b :: t)):=rfl
   constructor
   ·have:=ab8 (run s (b :: t)) (!b) (by
     rw [ct0.V6];have:0 < sg b*((run s (b :: t)).lead:ℝ):=hpos;linarith)
    rw [ct0.V6] at this
    rw [hoff];linarith
   ·rw [hoff,ct0.edge s (b :: t) hl,← cs9.B7]
    unfold ad0
    rw [← cs9.B7]
    have:=OMA.B8.C8 (s.cs7.card-(b :: t).length) (b :: t) (1:ℝ)
    rw [← this,← cs9.V8]
    refine cs9.C5 fun l _=>?_
    rcases C15 (ld b (run s (l ++ b :: t))) 0 with h1 | h1
    ·have h2:later s (b :: t) (l ++ b :: t)=1:=by
      unfold later
      rw [A15];exact bc1 hpos l h1
     have h3:=A44.1 (ct0.bh0 (run s (l ++ b :: t)))
     rw [h2]
     cases b <;> simp only [sg,if_true,if_false,A39] <;> linarith [h3.1,h3.2]
    ·have h2:sg b*win (run s (l ++ b :: t))=1:=by
      generalize run s (l ++ b :: t)=r at h1
      unfold ld cs8.lead at h1
      unfold win
      cases b <;> simp only [sg,if_true,if_false,A39] at h1 ⊢
      ·have:r.x < r.y:=by
        have:(r.x:ℝ) < r.y:=by push_cast at h1;linarith
        exact_mod_cast this
       rw [A08 (by omega),A08 (by omega)];norm_num
      ·have:r.y < r.x:=by
        have:(r.y:ℝ) < r.x:=by push_cast at h1;linarith
        exact_mod_cast this
       rw [A09 this];norm_num
     rw [h2]
     linarith [ac1 s (b :: t) (l ++ b :: t)]
lemma bw4 {s:cs8} (h0:0 ∉ s.cs7) {h:A8} (hl:h.length≤ s.cs7.card)
  (hL:an6 s h) {x:ℝ} (hx:x≤1) :
  max (x-ct1 s h) 0≤4*max x 0*ad0 s h:=by
 obtain ⟨h1,h2⟩:=ar3 h0 hl hL
 have h3:=ao3 s h
 have h4:0≤ max x 0:=A03 _ _
 refine B38 ?_ (by positivity)
 rcases A52 x (1/2) with h5 | h5
 ·rcases A52 x 0 with h6 | h6
  ·have:0≤4*max x 0*ad0 s h:=by positivity
   linarith
  ·rw [A91 h6]
   nlinarith [A13 h6 h1,A00 h2 h6]
 ·rw [A91 (by linarith)]
  nlinarith
end C4
lemma cg2:ai8:=by
 classical
 intro s ct8 a h h0 _ hl hL
 have hT:=C4.Y6 hL
 obtain ⟨h1,h2⟩:=C4.ar3 h0 hl hT
 have h3:=C4.ao3 s h
 change (_→ _≤ _*C4.ad0 s h)∧(_→ _≤ _*(2*C4.ad0 s h))
 have hx:E5 s ct8 a h≤1:=au7 _ _
 refine ⟨fun _=>C4.bw4 h0 hl hT hx,fun h4=>?_⟩
 by_cases h5:1/2 < E5 s ct8 a h
 ·rw [A15 (show E5 s ct8 a h∈ {x:ℝ | 1/2 < x} from h5),A82]
  exact B38 (by linarith) (by positivity)
 ·rw [B07 (by linarith)]
  exact A13 (B86 (fun _ _=>A71) _) (by positivity)
namespace C4
lemma ao0 (f:A8→ ℝ):∀ h:A8,
  B5 f h=∑ k∈ Finset.range h.length,f (h.drop k)
 | []=>rfl
 | b :: h=>by
   rw [A02,A95,B5,ao0 f h]
   simp [B39]
lemma cj0 (s:cs8) (g:A8→ ℝ) :
  ex s.cs7.card (B5 fun u=>g u*ad0 s u) =
   ex s.cs7.card (fun h=>B5 (fun u=>g u*later s u h) h):=by
 set r:=s.cs7.card with hr
 have h1:ex r (B5 fun u=>g u*ad0 s u) =
   A9 r [] (fun h=>∑ k∈ Finset.range r,g (h.drop k)*ad0 s (h.drop k)) :=
  cs9.D4 fun l hl=>by rw [ao0];simp [hl]
 have h2:ex r (fun h=>B5 (fun u=>g u*later s u h) h) =
   A9 r [] (fun h=>∑ k∈ Finset.range r,g (h.drop k)*later s (h.drop k) h) :=
  cs9.D4 fun l hl=>by rw [ao0];simp [hl]
 rw [h1,h2,cs9.Q8,cs9.Q8]
 refine A42 rfl fun k hk=>?_
 have hk':k < r:=A36.1 hk
 obtain ⟨m,hm⟩:∃ m,r=m+k:=⟨r-k,by omega⟩
 rw [hm,cs9.O1 m k [] (fun u=>g u*ad0 s u),cs9.O2]
 refine cs9.D4 fun l hl=>?_
 have e:s.cs7.card-(l ++ []:A8).length=k:=by simp [hl];omega
 rw [ad0,e,← cs9.B7]
 refine cs9.D4 fun l' hl'=>?_
 rw [← hl',List.drop_left]
open Classical in
lemma L7 {S:A8→ Prop} (f:A8→ ℝ):∀ {h:A8},
  (∀ h₁ h₂,h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂) →
  B5 (fun u=>if S u then f u else 0) h=0 ∨
   ∃ u,u <:+ h∧ u≠ []∧ S u∧ B5 (fun u=>if S u then f u else 0) h=f u
 | [],_=>Or.inl rfl
 | b :: h,H=>by
   have hs:h <:+ b :: h:=A10 _ _
   have H':=fun h₁ h₂ a b=>H h₁ h₂ (List.IsSuffix.trans a hs) (List.IsSuffix.trans b hs)
   rcases L7 f H' with h0 | ⟨u,h1,h2,h3,h4⟩
   ·by_cases hb:S (b :: h)
    ·exact Or.inr ⟨_,A06,by simp,hb,by simp [B5,hb,h0]⟩
    ·exact Or.inl (by simp [B5,hb,h0])
   ·have hb:¬ S (b :: h):=fun hb=>by
     have:=congrArg List.length (H _ _ (h1.trans hs) A06 h3 hb)
     have:=h1.length_le
     simp at *;omega
    exact Or.inr ⟨u,h1.trans hs,h2,h3,by simp [B5,hb,h4]⟩
lemma ci3 {r:ℕ} (hr:1≤ r) (a:ℤ) :
  max (L r a) 0≤2*(max ((r:ℝ)/2-a) 0+1)/√r:=by
 have h0:0≤2*(max ((r:ℝ)/2-a) 0+1)/√r :=
  B60 (by linarith [A03 ((r:ℝ)/2-a) 0]) (A66 _)
 refine B38 ?_ h0
 rcases A52 0 ((r:ℝ)/2-a) with h | h
 ·have:=(A30 _).trans (bt2 hr a)
  rwa [A34 h,← A91 h] at this
 ·have h1:=as1 r a
  have h2:=at9 (r:=r) (a:=r-1-a) (by push_cast;linarith)
  linarith
open Classical in
def X9 (s:cs8) (S:A8→ Prop) (β:A8→ ℝ):ℝ :=
 ex s.cs7.card fun h=>B5 (fun u=>if S u then (max (β u) 0+1)*later s u h else 0) h
def balance (s:cs8) (A:A8→ ℤ) (u:A8):ℝ :=
 ((s.cs7.card-u.length:ℕ):ℝ)/2-A u
end C4
open Classical in
lemma av6 : ∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (S:A8→ Prop) (A:A8→ ℤ),
    4096≤ n→ s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
    (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂) →
    (∀ u:A8,u≠ []→ u.length≤ s.cs7.card→ S u →
      C4.an6 s u∨ L (s.cs7.card-u.length) (A u)≤ ct1 s u) →
    ex s.cs7.card (B5 fun u =>
      if S u then max (L (s.cs7.card-u.length) (A u)-ct1 s u) 0 else 0) ≤
    C/√n*C4.X9 s S (C4.balance s A)+C*(n:ℝ)^(-(2/3):ℝ):=by
  obtain ⟨C₀,hC₀⟩:=late
  refine ⟨16+16*max C₀ 0,by positivity,fun n s S A hn hs hmiss huniq hlead=>?_⟩
  have hn':(4096:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  have hsn:0 < √(n:ℝ):=B14.2 hn0
  set r:=s.cs7.card with hr
  have h0:0 ∉ s.cs7:=fun h=>by have:=(A38.1 (hs h)).1;omega
  have hmr:(n:ℝ)^(5/6:ℝ)≤ n/4:=by
    have h1 : (4:ℝ)≤(n:ℝ)^(1/6:ℝ):=by
      calc (4:ℝ)=(4096:ℝ)^(1/6:ℝ):=by
            rw [show (4096:ℝ)=4^(6:ℝ) by norm_num,← A25 (by norm_num)]
            norm_num
        _≤ _:=Real.rpow_le_rpow (by norm_num) hn' (by norm_num)
    have h2:(n:ℝ)^(5/6:ℝ)*(n:ℝ)^(1/6:ℝ)=n:=by
      rw [← A21 hn0];norm_num
    have h3:0≤(n:ℝ)^(5/6:ℝ):=by positivity
    nlinarith
  have hrn:3*(n:ℝ)/4≤ r:=by unfold ct4 at hmiss;linarith
  set o:=C4.balance s A with ho
  set e:A8→ ℝ:=fun u=>if ((r-u.length:ℕ):ℝ) < n/4 then 4 else 0 with he
  set g:A8→ ℝ:=fun u=>if S u then 16/√n*(max (o u) 0+1)+e u else 0 with hg
  have step1:ex r (B5 fun u =>
      if S u then max (L (r-u.length) (A u)-ct1 s u) 0 else 0) ≤
      ex r (B5 fun u=>g u*C4.ad0 s u):=by
    refine C4.W3 fun h hl=>C4.R5 fun u hu hune=>?_
    have hul:u.length≤ r:=hu.length_le.trans hl.le
    by_cases hS:S u
    swap
    · simp [hg,hS]
    simp only [hg,A09 hS]
    have hp:=C4.ao3 s u
    have hog:0≤ max (o u) 0:=A03 _ _
    have hgg:0≤16/√n*(max (o u) 0+1)+e u:=by
      simp only [he];split_ifs <;> positivity
    rcases hlead u hune hul hS with hT | hT
    swap
    · rw [B07 (by linarith)];exact A13 hgg hp
    refine (C4.bw4 h0 hul hT (au7 _ _)).trans (A01 ?_ hp)
    simp only [he]
    split_ifs with hshort
    · have:max (L (r-u.length) (A u)) 0≤1:=B38 (au7 _ _) A71
      have:0≤16/√(n:ℝ)*(max (o u) 0+1):=by positivity
      linarith
    · have hlong:=A67.1 hshort
      have h1:1≤ r-u.length:=by
        have:(0:ℝ)<((r-u.length:ℕ):ℝ):=by linarith
        exact_mod_cast this
      have h2:=C4.ci3 h1 (A u)
      have h3:√(n:ℝ)/2≤ √((r-u.length:ℕ):ℝ):=by
        apply A62
        rw [B99,A78 hn0.le];linarith
      have h4:2*(max (o u) 0+1)/√((r-u.length:ℕ):ℝ) ≤
          2*(max (o u) 0+1)/(√(n:ℝ)/2):=by gcongr
      have h5:2*(max (o u) 0+1)/(√(n:ℝ)/2)=4/√n*(max (o u) 0+1):=by
        field_simp;norm_num
      have h6:max (L (r-u.length) (A u)) 0≤4/√n*(max (o u) 0+1):=by
        rw [← h5];exact h2.trans h4
      have h7:16/√(n:ℝ)*(max (o u) 0+1)=4*(4/√n*(max (o u) 0+1)):=by ring
      linarith
  refine step1.trans ?_
  rw [C4.cj0]
  set J:=⌈(n:ℝ)/2⌉₊ with hJ
  set D:Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
  have step2:ex r (fun h=>B5 (fun u=>g u*C4.later s u h) h) ≤
      ex r (fun h=>16/√n*B5 (fun u=>if S u then
        (max (o u) 0+1)*C4.later s u h else 0) h+4*D.indicator (fun _=>1) h):=by
    refine C4.W3 fun h hl=>?_
    have h1:B5 (fun u=>g u*C4.later s u h) h =
        16/√n*B5 (fun u=>if S u then (max (o u) 0+1)*C4.later s u h else 0) h +
        B5 (fun u=>if S u then e u*C4.later s u h else 0) h:=by
      rw [← C4.T8,← C4.ae1]
      congr 1;funext u
      simp only [hg];split_ifs <;> ring
    rw [h1]
    refine A37 A12 ?_
    have hD:=cs9.F3 D h
    rcases C4.L7 (fun u=>e u*C4.later s u h)
        (fun h₁ h₂ a b=>huniq h h₁ h₂ hl a b) with h2 | ⟨u,hu,-,-,h2⟩
    · rw [h2];positivity
    · rw [h2]
      simp only [he]
      split_ifs with h3
      swap
      · simpa using hD
      refine A00 ?_ (by norm_num)
      by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t}
      · obtain ⟨t,ht,h5,h6⟩:=h4
        have hul:=hu.length_le.trans hl.le
        have h7:J≤ t.length:=by
          rw [hJ,Nat.ceil_le]
          rw [A43 hul] at h3
          have:(u.length:ℝ) < t.length:=by exact_mod_cast h5
          linarith
        rw [A15 (show h∈ D from ⟨t,ht,h7,h6⟩)]
        exact C4.ab9 _ _ _
      · rw [C4.later,A23 h4];exact hD
  refine step2.trans ?_
  have hJ2:(n:ℝ)/2≤ J:=B49 _
  have hJ0:(0:ℝ) < J:=by linarith
  have hJ1:1≤ J:=by exact_mod_cast C06 (by rintro h;simp [h] at hJ0)
  have hD : pr r [] D≤4*max C₀ 0*(n:ℝ)^(-(2/3):ℝ):=by
    refine (hC₀ n J s (by omega) hs hmiss hJ1).trans ?_
    have e1:(n:ℝ)^(4/3:ℝ)=(n:ℝ)^(-(2/3):ℝ)*n^2:=by
      rw [← A16,← A21 hn0];norm_num
    rw [A17 (by positivity),e1]
    have hx:0≤(n:ℝ)^(-(2/3):ℝ):=by positivity
    have h1:(n:ℝ)^2≤4*J^2:=by nlinarith
    calc C₀*((n:ℝ)^(-(2/3):ℝ)*n^2)
        ≤ max C₀ 0*((n:ℝ)^(-(2/3):ℝ)*(4*J^2)):=by
          gcongr;exact A07 _ _
      _=_:=by ring
  have hch:0≤ C4.X9 s S o:=cs9.D8 fun _ _ =>
    C4.W5 (fun u=>by
      split_ifs
      · exact A13 (by linarith [A03 (o u) 0]) (C4.ac1 _ _ _)
      · exact A12) _
  unfold ex
  rw [cs9.C9,cs9.B7,cs9.B7]
  change 16/√n*C4.X9 s S o+4*pr r [] D≤ _
  have hC:0≤ max C₀ 0:=A03 _ _
  have hx:0≤(n:ℝ)^(-(2/3):ℝ):=by positivity
  have h1:16/√(n:ℝ)≤(16+16*max C₀ 0)/√n:=by gcongr;linarith
  nlinarith [A01 h1 hch]
namespace C4
def ad7 (ε:A8→ Bool) (T:ℕ) (h:A8):ℝ :=
 cs9.J4 0 (fun t => |wlk ε 0 t|) (h.drop (h.length-T))
lemma aj0 (ε:A8→ Bool) (T:ℕ) (h:A8):0≤ ad7 ε T h :=
 cs9.ae5 (fun _=>A29 _) _
lemma by0 {ε:A8→ Bool} {T:ℕ} {u h:A8} (hu:u <:+ h) (hT:u.length≤ T) :
  |wlk ε 0 u| ≤ ad7 ε T h:=by
 refine cs9.av8 (f:=fun t => |wlk ε 0 t|)
  (B06 hu (A89 _ _) ?_) (A33 _)
 have:=hu.length_le
 rw [B33];omega
def ab0 (j:ℕ):ℝ:=4^(j+1)*(2*j).factorial
lemma aa8 (j:ℕ):0≤ ab0 j:=by unfold ab0;positivity
lemma bb6 (ε:A8→ Bool) (T r:ℕ) {j:ℕ} (hj:1≤ j) :
  ex r (fun h=>ad7 ε T h^(2*j))≤ ab0 j*(T:ℝ)^j:=by
 rcases A52 T r with hT | hT
 ·obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hT
  have h1:ex (T+k) (fun h=>ad7 ε T h^(2*j))=A9 (T+k) [] (fun h =>
    (fun u=>cs9.J4 0 (fun t => |wlk ε 0 t|) u^(2*j)) (h.drop k)) :=
   cs9.D4 fun l hl=>by
    simp only [ad7]
    rw [show (l ++ []:A8).length-T=k by simp [hl]]
  rw [h1,cs9.O1 T k [] (fun u=>cs9.J4 0 (fun t => |wlk ε 0 t|) u^(2*j))]
  exact cs9.ai4 ε T [] j hj
 ·have h1:ex r (fun h=>ad7 ε T h^(2*j))=A9 r [] (fun h =>
    cs9.J4 0 (fun t => |wlk ε 0 t|) h^(2*j)) :=
   cs9.D4 fun l hl=>by
    simp only [ad7]
    rw [show (l ++ []:A8).length-T=0 by simp [hl];omega,List.drop_zero]
  rw [h1]
  refine (cs9.ai4 ε r [] j hj).trans ?_
  have:=aa8 j
  change ab0 j*_≤ _
  gcongr
lemma ai5 (p:ℕ) {x K:ℝ} (hx:0≤ x) (hK:0 < K) :
  x≤ x^(p+1)/K^p+K:=by
 rcases A52 x K with h | h
 ·have:0≤ x^(p+1)/K^p:=by positivity
  linarith
 ·have h1:K^p≤ x^p:=A73 hK.le h p
  have:x≤ x^(p+1)/K^p:=by
   rw [A18 (by positivity),A54,B29];gcongr
  linarith
lemma cf9 (ε:A8→ Bool) (T r:ℕ) (hT:1≤ T) :
  ex r (ad7 ε T)≤(ab0 2+1)*√T:=by
 have hT0:(0:ℝ) < T:=by exact_mod_cast hT
 set q:=√(T:ℝ) with hq
 have hq0:0 < q:=B14.2 hT0
 have hq2:(T:ℝ)=q^2:=(A78 hT0.le).symm
 have h1:ex r (ad7 ε T)≤ ex r fun h=>1/q^3*ad7 ε T h^(2*2)+q :=
  W3 fun h _=>(ai5 3 (aj0 ε T h) hq0).trans (A61 (by ring))
 have h2:=bb6 ε T r (j:=2) (by norm_num)
 unfold ex at h1 h2 ⊢
 rw [cs9.C9,cs9.B7,OMA.B8.C8] at h1
 have h3:=A00 h2 (by positivity:0≤1/q^3)
 have e:1/q^3*(ab0 2*(T:ℝ)^2)=ab0 2*q:=by rw [hq2];field_simp
 rw [e] at h3
 linarith
lemma geom_le (N:ℕ):∑ i∈ Finset.range N,(1/2:ℝ)^i≤2:=by
 rw [geom_sum_eq (by norm_num)]
 have:(0:ℝ)<(1/2)^N:=by positivity
 rw [div_le_iff_of_neg (by norm_num)];linarith
lemma block {j:ℕ} (hj:2≤ j) (ε:A8→ Bool) (r T₀:ℕ) (hT:1≤ T₀) {φ:ℝ} (hφ:0 < φ)
  (D:ℕ→ Set A8) (hD:∀ i,pr r [] (D i)≤ φ^(2*j)/4^i) (F:A8→ ℝ)
  (hF:∀ h:A8,h.length=r→ F h≤0∨ ∃ i≤ r,∃ u,u <:+ h ∧
   u.length≤2^(i+1)*T₀∧ h∈ D i∧ F h ≤ |wlk ε 0 u|) :
  ex r F≤2*(ab0 j*2^j+1)*(√T₀*φ^(2*j-1)):=by
 have hT0:(0:ℝ) < T₀:=by exact_mod_cast hT
 set q:=√(T₀:ℝ) with hq
 have hq0:0 < q:=B14.2 hT0
 have hq2:(T₀:ℝ)=q^2:=(A78 hT0.le).symm
 obtain ⟨p,hp⟩:∃ p,2*j=p+1:=⟨2*j-1,by omega⟩
 have hp':2*j-1=p:=by omega
 rw [hp']
 set κ:=q/φ with hκ
 have hκ0:0 < κ:=by positivity
 set G:ℕ→ A8→ ℝ:=fun i h=>1/(2^i*κ)^p*ad7 ε (2^(i+1)*T₀) h^(2*j) +
  (2^i*κ)*(D i).indicator (fun _=>1) h with hG
 have hG0:∀ i h,0≤ G i h:=fun i h=>by
  have:=cs9.F3 (D i) h
  have:=aj0 ε (2^(i+1)*T₀) h
  simp only [hG];positivity
 have h1:ex r F≤ ex r fun h=>∑ i∈ Finset.range (r+1),G i h:=by
  refine W3 fun h hl=>?_
  rcases hF h hl with h0 | ⟨i,hi,u,hu,hul,hDi,hFu⟩
  ·exact h0.trans (B10 fun i _=>hG0 i h)
  ·refine A19 ?_ (B94 (fun i _=>hG0 i h)
    (A36.2 (Nat.lt_succ_of_le hi)))
   refine (hFu.trans (by0 hu hul)).trans ?_
   have:=ai5 p (aj0 ε (2^(i+1)*T₀) h)
    (by positivity:0<2^i*κ)
   simp only [hG]
   rw [A15 hDi,hp]
   refine this.trans (A61 (by ring))
 have h2:∀ i,A9 r [] (G i) ≤
   (ab0 j*2^j+1)*(q*φ^p)*(1/2:ℝ)^i:=by
  intro i
  simp only [hG]
  rw [cs9.C9,cs9.B7,cs9.B7]
  have h3:=A00 (bb6 ε (2^(i+1)*T₀) r (j:=j) (by omega))
   (by positivity:0≤1/(2^i*κ)^p)
  have h4:=A00 (hD i) (by positivity:0≤2^i*κ)
  have e4:2^i*κ*(φ^(2*j)/4^i)=q*φ^p*(1/2:ℝ)^i:=by
   rw [hp,hκ,show (4:ℝ)=2*2 by norm_num,B43,A54 φ p,B48,inv_pow]
   field_simp
  have e3:1/(2^i*κ)^p*(ab0 j*((2^(i+1)*T₀:ℕ):ℝ)^j) =
    ab0 j*2^j*(q*φ^p)*(((2:ℝ)^i)^j/(2^i)^p):=by
   have:(q^2)^j=q^p*q:=by rw [← B81,hp,A54]
   push_cast
   rw [hq2,B43 _ (q^2) j,this,hκ,A54 (2:ℝ) i,B43 _ (2:ℝ) j,B43,B99]
   field_simp
  have h5:((2:ℝ)^i)^j/(2^i)^p≤(1/2:ℝ)^i:=by
   have h6:(1:ℝ)≤2^i:=A27 (by norm_num)
   rw [B48,inv_pow,A17 (by positivity),C00,
    A18 (by positivity),← A54]
   exact A40 h6 (by omega)
  have h7:0≤ ab0 j*2^j*(q*φ^p):=by
   have:=aa8 j;positivity
  have h8:=A00 h5 h7
  rw [e3] at h3
  rw [e4] at h4
  change _*A9 r [] (fun h=>ad7 ε (2^(i+1)*T₀) h^(2*j))+_*pr r [] (D i)≤ _
  have h3':1/(2^i*κ)^p*A9 r [] (fun h=>ad7 ε (2^(i+1)*T₀) h^(2*j))
   ≤ _:=h3
  linarith
 refine h1.trans ?_
 unfold ex
 rw [cs9.Q8]
 refine (A68 fun i _=>h2 i).trans ?_
 rw [← C28]
 have h9:0≤(ab0 j*2^j+1)*(q*φ^p):=by
  have:=aa8 j;positivity
 have:=A00 (geom_le (r+1)) h9
 linarith
end C4
lemma bl1 {j : ℕ} (hj : 2 ≤ j) : ∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8)
    (ε:A8→ Bool) (T₀:ℕ) (F:A8→ ℝ),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
    ct4 n s≤(n:ℝ)^(5/6:ℝ)→1≤ T₀ →
    (∀ h:A8,h.length=s.cs7.card→ F h≤0∨ ∃ u,u <:+ h∧ T₀≤ u.length ∧
      (∃ t,t <:+ h∧ u.length < t.length∧ turn s t)∧ F h ≤ |wlk ε 0 u|) →
    ex s.cs7.card F ≤
      C*(√T₀*((n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2)^(1-1/(2*j):ℝ)):=by
  obtain ⟨C₀,hC₀⟩:=late
  set C₁:=max C₀ 1 with hC₁
  have hC1:1≤ C₁:=A03 _ _
  refine ⟨2*(C4.ab0 j*2^j+1)*C₁,by
    have:=C4.aa8 j;positivity,fun n s ε T₀ F hn hs hmiss hT hF=>?_⟩
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hT0:(0:ℝ) < T₀:=by exact_mod_cast hT
  set x:=(n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2 with hx
  have hx0:0 < x:=by positivity
  set θ:=C₁*x with hθ
  have hθ0:0 < θ:=by positivity
  have hj0 : (0 : ℝ) < 2 * j := by have:(2:ℝ)≤ j:=by exact_mod_cast hj
                                   linarith
  set φ:=θ^(1/(2*j):ℝ) with hφ
  have hφ1:φ^(2*j)=θ:=by
    rw [hφ,← A16,← A25 hθ0.le]
    push_cast
    rw [C05 hj0.ne',B13]
  have hφ2:φ^(2*j-1)≤ C₁*x^(1-1/(2*j):ℝ):=by
    have e:φ^(2*j-1)=θ^(1-1/(2*j):ℝ):=by
      rw [hφ,← A16,← A25 hθ0.le,A43 (by omega)]
      congr 1;push_cast;field_simp
    rw [e,hθ,Real.mul_rpow (by linarith) hx0.le]
    refine A01 ?_ (by positivity)
    have:(1-1/(2*j):ℝ)≤1:=by
      have:0<1/(2*(j:ℝ)):=by positivity
      linarith
    simpa using A32 hC1 this
  have key:=C4.block hj ε s.cs7.card T₀ hT (φ:=φ) (by positivity)
    (fun i=>{h | ∃ t,t <:+ h∧2^i*T₀≤ t.length∧ turn s t}) (fun i=>?_) F
    (fun h hl=>?_)
  · refine key.trans ?_
    have h1:0≤2*(C4.ab0 j*2^j+1):=by have:=C4.aa8 j;positivity
    have h2:=A00
      (A00 hφ2 (A66 (T₀:ℝ))) h1
    refine h2.trans (A61 (by ring))
  · have h1:1≤2^i*T₀:=Nat.mul_pos (by positivity) hT
    refine (hC₀ n (2^i*T₀) s hn hs hmiss h1).trans ?_
    rw [hφ1,hθ,hx]
    push_cast
    have e:C₁*((n:ℝ)^(4/3:ℝ)/(T₀:ℝ)^2)/4^i =
        C₁*(n:ℝ)^(4/3:ℝ)/(2^i*(T₀:ℝ))^2:=by
      rw [show (4:ℝ)=2^2 by norm_num,← B81,B43,← B81,B29 2 i]
      field_simp
    rw [e]
    gcongr
    exact A07 _ _
  · rcases hF h hl with h0 | ⟨u,hu,hTu,⟨t,ht,hut,htt⟩,hFu⟩
    · exact Or.inl h0
    · right
      have hne:u.length/T₀≠0:=(Nat.div_pos hTu hT).ne'
      have h1:=Nat.pow_log_le_self 2 hne
      have h2:=C25 (b:=2) (by norm_num) (u.length/T₀)
      set i:=Nat.log 2 (u.length/T₀)
      have h3:2^i*T₀≤ u.length:=(Nat.le_div_iff_mul_le hT).1 h1
      have h4:u.length<2^(i+1)*T₀:=(Nat.div_lt_iff_lt_mul hT).1 h2
      refine ⟨i,?_,u,hu,h4.le,⟨t,ht,by omega,htt⟩,hFu⟩
      have h5:i<2^i:=Nat.lt_two_pow_self
      have h6:2^i≤2^i*T₀:=Nat.le_mul_of_pos_right _ hT
      have:=hu.length_le
      omega
lemma bo6:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8)
  (ε:A8→ Bool) (F:A8→ ℝ),1≤ n→ s.cs7⊆ Finset.Icc 1 n →
  ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  (∀ h:A8,h.length=s.cs7.card→ F h≤0∨ ∃ u,u <:+ h ∧
   (∃ t,t <:+ h∧ u.length < t.length∧ turn s t)∧ F h ≤ |wlk ε 0 u|) →
  ex s.cs7.card F≤ C*(n:ℝ)^(1/3:ℝ):=by
 obtain ⟨C,hC0,hC⟩:=bl1 (j:=2) A12
 have hc:=C4.aa8 2
 refine ⟨2*(C4.ab0 2+1+C),by positivity,fun n s ε F hn hs hmiss hF=>?_⟩
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 set T:=⌈(n:ℝ)^(2/3:ℝ)⌉₊ with hT
 have hz1:1≤(n:ℝ)^(2/3:ℝ):=A49 hn1 (by norm_num)
 have hT1:(n:ℝ)^(2/3:ℝ)≤ T:=B49 _
 have hT2:(T:ℝ)≤4*(n:ℝ)^(2/3:ℝ):=by
  have:=B17 (by linarith:0≤(n:ℝ)^(2/3:ℝ));linarith
 have hT3:1≤ T:=by exact_mod_cast hz1.trans hT1
 have hT0:(0:ℝ) < T:=by linarith
 have hsq:√(T:ℝ)≤2*(n:ℝ)^(1/3:ℝ):=by
  apply B78.2 ⟨by positivity,?_⟩
  rw [B43,← A16 ((n:ℝ)^(1/3:ℝ)),← A25 hn0.le]
  norm_num;exact hT2
 have h1:ex s.cs7.card F ≤
   ex s.cs7.card (fun h=>C4.ad7 ε T h+(F h-C4.ad7 ε T h)) :=
  C4.W3 fun h _=>by linarith
 have h2:=C4.cf9 ε T s.cs7.card hT3
 have h3:=hC n s ε T (fun h=>F h-C4.ad7 ε T h) hn hs hmiss hT3 fun h hl=>by
  have hm:=C4.aj0 ε T h
  rcases hF h hl with h0 | ⟨u,hu,ht,hFu⟩
  ·left;linarith
  ·rcases A52 u.length T with h4 | h4
   ·left;linarith [C4.by0 (ε:=ε) hu h4]
   ·right;exact ⟨u,hu,h4,ht,by linarith⟩
 have h4:((n:ℝ)^(4/3:ℝ)/(T:ℝ)^2)^(1-1/(2*(2:ℕ)):ℝ)≤1:=by
  refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
  rw [B26 (by positivity)]
  have e:(n:ℝ)^(4/3:ℝ)=((n:ℝ)^(2/3:ℝ))^2:=by
   rw [← A16,← A25 hn0.le];norm_num
  rw [e];gcongr
 unfold ex at h1 h2 h3 ⊢
 rw [cs9.C9] at h1
 have h5:=A00
  (A00 h4 (A66 (T:ℝ))) hC0
 have h6:(C4.ab0 2+1+C)*√(T:ℝ) ≤
  (C4.ab0 2+1+C)*(2*(n:ℝ)^(1/3:ℝ)):=by gcongr
 linarith
namespace C4
lemma bf5 (s:cs8) (ct8:Bool):∀ h:A8,
  wlk (leader s ct8) 0 h=(C7 s ct8 h:ℝ)-M5 s ct8 h
 | []=>by simp [wlk,C7,M5]
 | b :: t=>by
   rw [cs9.O4 (A33 _),bf5 s ct8 t,C7,M5]
   unfold stw
   by_cases h:b=leader s ct8 t
   ·rw [A09 h,A09 (show D9 s ct8 (b :: t) from h),
     A09 (show D9 s ct8 (b :: t) from h)];push_cast;ring
   ·rw [A08 h,A08 (show ¬ D9 s ct8 (b :: t) from h),
     A08 (show ¬ D9 s ct8 (b :: t) from h)];push_cast;ring
lemma aw1 (s:cs8) (ct8:Bool) (a:ℕ) {u:A8} (hu:u.length≤ s.cs7.card) :
  balance s (fun u=>a-C7 s ct8 u) u =
   (s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2:=by
 have:=am9 s ct8 a hu
 rw [bf5];unfold balance;push_cast at this ⊢;linarith
end C4
lemma ch9:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (ct8:Bool) (a:ℕ),4096≤ n →
  s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   C/√n*C4.X9 s (D5 s ct8 a)
    (fun u=>(s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2) +
   C*(n:ℝ)^(-(2/3):ℝ):=by
 classical
 obtain ⟨C,hC0,hC⟩:=av6
 refine ⟨C,hC0,fun n s ct8 a hn hs hmiss=>?_⟩
 have key:=hC n s (D5 s ct8 a) (fun u=>a-C7 s ct8 u) hn hs hmiss
  (fun h h₁ h₂ _=>Q6) (fun u _ _ hS=>?_)
 ·have e1:J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) =
    ex s.cs7.card (B5 fun u=>if D5 s ct8 a u then
     max (L (s.cs7.card-u.length) (a-C7 s ct8 u)-ct1 s u) 0 else 0):=by
   unfold J6
   congr 1;congr 1;funext u
   split_ifs with hS
   ·simp only [an9 hS]
   ·rfl
  have e2:C4.X9 s (D5 s ct8 a)
    (C4.balance s fun u=>a-C7 s ct8 u) =
    C4.X9 s (D5 s ct8 a)
    (fun u=>(s.cs7.card:ℝ)/2-a+wlk (leader s ct8) 0 u/2):=by
   unfold C4.X9
   refine B20 (C4.W3 fun h hl=>C4.R5 fun u hu _=>?_)
    (C4.W3 fun h hl=>C4.R5 fun u hu _=>?_) <;>
   rw [C4.aw1 s ct8 a (hu.length_le.trans hl.le)]
  rw [e1,← e2];exact key
 ·by_cases hl:D9 s ct8 u
  ·exact Or.inl (C4.Y6 hl)
  ·right
   rw [← an9 hS,ae8 hS hl]
   exact (A44.1 (Floor.X0 s u)).1
lemma bw3:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (ct8:Bool) (a:ℕ),4096≤ n →
  s.cs7⊆ Finset.Icc 1 n→ ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  J6 s ct8 a (fun h=>max (E5 s ct8 a h-ct1 s h) 0) ≤
   C*(max ((s.cs7.card:ℝ)/2-a) 0+(n:ℝ)^(1/3:ℝ))/√n:=by
 classical
 obtain ⟨C,hC0,hC⟩:=ch9
 obtain ⟨C',hC0',hC'⟩:=bo6
 refine ⟨C*(2+C'),by positivity,fun n s ct8 a hn hs hmiss=>?_⟩
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast (by omega:1≤ n)
 have hn0:(0:ℝ) < n:=by linarith
 have hsn:0 < √(n:ℝ):=B14.2 hn0
 refine (hC n s ct8 a hn hs hmiss).trans ?_
 set o:=(s.cs7.card:ℝ)/2-a with ho
 set ε:=leader s ct8
 set F:A8→ ℝ:=fun h =>
  B5 (fun u=>if D5 s ct8 a u then |wlk ε 0 u| * C4.later s u h else 0) h with hF
 have hone:∀ h:A8,∀ h₁ h₂,h₁ <:+ h→ h₂ <:+ h→ D5 s ct8 a h₁ →
  D5 s ct8 a h₂→ h₁=h₂:=fun h h₁ h₂=>Q6
 have hFle:ex s.cs7.card F≤ C'*(n:ℝ)^(1/3:ℝ):=by
  refine hC' n s ε F (by omega) hs hmiss fun h hl=>?_
  rcases C4.L7 (fun u => |wlk ε 0 u| * C4.later s u h) (hone h) with
   h0 | ⟨u,hu,-,-,h2⟩
  ·exact Or.inl h0.le
  ·by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s t}
   ·right
    refine ⟨u,hu,h4,h2.le.trans ?_⟩
    exact A97 (A29 _) (C4.ab9 _ _ _)
   ·left
    refine h2.le.trans ?_
    rw [C4.later,A23 h4,A85]
 have hch:C4.X9 s (D5 s ct8 a) (fun u=>o+wlk ε 0 u/2) ≤
   (max o 0+1)+C'*(n:ℝ)^(1/3:ℝ):=by
  have h1:C4.X9 s (D5 s ct8 a) (fun u=>o+wlk ε 0 u/2) ≤
    ex s.cs7.card (fun h=>(max o 0+1)+F h):=by
   refine C4.W3 fun h hl=>?_
   have h2:B5 (fun u=>if D5 s ct8 a u then
     (max (o+wlk ε 0 u/2) 0+1)*C4.later s u h else 0) h ≤
     B5 (fun u=>if D5 s ct8 a u then max o 0+1 else 0) h+F h:=by
    rw [hF,← C4.ae1]
    refine C4.R5 fun u _ _=>?_
    split_ifs
    ·have h3:=C4.ac1 s u h
     have h4:=C4.ab9 s u h
     have h5:max (o+wlk ε 0 u/2) 0≤ max o 0 + |wlk ε 0 u| := by
      have:=A30 (wlk ε 0 u)
      have:=A29 (wlk ε 0 u)
      have:=A07 o 0
      have:=A03 o 0
      exact B38 (by linarith) (by linarith)
     have h6:=A01 h5 h3
     have h7:=A97 (by positivity:0≤ max o 0+1) h4
     linarith
    ·simp
   refine h2.trans (A37 ?_ A12)
   rcases C4.L7 (fun _=>max o 0+1) (hone h) with h0 | ⟨u,-,-,-,h2⟩
   ·rw [h0];positivity
   ·rw [h2]
  refine h1.trans ?_
  unfold ex at hFle ⊢
  rw [cs9.C9,OMA.B8.C8]
  linarith
 have hz:1≤(n:ℝ)^(1/3:ℝ):=A49 hn1 (by norm_num)
 have hlast:(n:ℝ)^(-(2/3):ℝ)≤1/√n:=by
  rw [A63,B48,← A51 hn0.le]
  exact A32 hn1 (by norm_num)
 have h1:=A00 hch (by positivity:0≤ C/√(n:ℝ))
 have h2:=A00 hlast hC0
 have hM:0≤ max o 0:=A03 _ _
 have h3:C/√n*((max o 0+1)+C'*(n:ℝ)^(1/3:ℝ))+C*(1/√n) ≤
   C*(2+C')*(max o 0+(n:ℝ)^(1/3:ℝ))/√n:=by
  have e:C/√n*((max o 0+1)+C'*(n:ℝ)^(1/3:ℝ))+C*(1/√n) =
    C*(max o 0+2+C'*(n:ℝ)^(1/3:ℝ))/√n:=by ring
  rw [e,A93 C]
  gcongr
  nlinarith [A13 hC0' hM]
 linarith
lemma bs0 : cb6:=by
  obtain ⟨C,hC0,hC⟩:=bw3
  refine ⟨4+2*C,4096,fun n s a hn hs hmiss ha=>?_⟩
  have hn':(4096:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  have hsn:0 < √(n:ℝ):=B14.2 hn0
  set r:=s.cs7.card with hr
  have hrn:(n:ℝ)/4≤ r:=by
    have h1 : (n:ℝ)^(5/6:ℝ)≤3*n/4:=by
      have h1 : (4:ℝ)≤(n:ℝ)^(1/6:ℝ):=by
        calc (4:ℝ)=(4096:ℝ)^(1/6:ℝ):=by
              rw [show (4096:ℝ)=4^(6:ℝ) by norm_num,← A25 (by norm_num)]
              norm_num
          _≤ _:=Real.rpow_le_rpow (by norm_num) hn' (by norm_num)
      have h2:(n:ℝ)^(5/6:ℝ)*(n:ℝ)^(1/6:ℝ)=n:=by
        rw [← A21 hn0];norm_num
      have h3:0≤(n:ℝ)^(5/6:ℝ):=by positivity
      nlinarith
    unfold ct4 at hmiss;linarith
  have hr2:2≤ r:=by exact_mod_cast (by linarith:(2:ℝ)≤ r)
  set a₁:=max a (r/2) with ha₁
  have ha1:a₁+1≤ r:=by omega
  have htok:=ap7 s a a₁ (A07 _ _) ha1
  set D:=max ((a:ℝ)-r/2) 0 with hD
  have hD0:0≤ D:=A03 _ _
  have ho1:(r:ℝ)/2-a₁≤1/2:=by
    have:r≤2*a₁+1:=by omega
    have:(r:ℝ)≤2*a₁+1:=by exact_mod_cast this
    linarith
  have ho2:-D≤(r:ℝ)/2-a₁:=by
    have h1:(a₁:ℝ)≤ max (a:ℝ) (r/2):=by
      rw [ha₁,Nat.cast_max]
      exact max_le_max A12 (by simpa using Nat.cast_div_le (α:=ℝ) (m:=r) (n:=2))
    rcases C02 (a:ℝ) (r/2) with ⟨h2,_⟩ | ⟨h2,_⟩ <;> rw [h2] at h1
    · have:=A07 ((a:ℝ)-r/2) 0;linarith
    · linarith
  obtain ⟨-,-,hf1,hf2,-⟩:=floor spend s true a₁ ha1
  have hL:=al0 (r:=r) (by omega) (a:=a₁) (by push_cast;exact ho1)
  have hloss:=hC n s true a₁ hn hs hmiss
  have hz:1≤(n:ℝ)^(1/3:ℝ):=A49 (by linarith) (by norm_num)
  have hloss':J6 s true a₁ (fun h=>max (E5 s true a₁ h-ct1 s h) 0) ≤
      2*C*(n:ℝ)^(1/3:ℝ)/√n:=by
    refine hloss.trans ?_
    have:max ((r:ℝ)/2-a₁) 0≤1/2:=B38 ho1 (by norm_num)
    rw [show 2*C*(n:ℝ)^(1/3:ℝ)=C*(2*(n:ℝ)^(1/3:ℝ)) by ring]
    gcongr
    linarith
  have hL':-(4*(D+1)/√n)≤ L r a₁:=by
    refine A19 ?_ hL
    have h1:√(n:ℝ)/2≤ √(r:ℝ):=by
      apply A62
      rw [B99,A78 hn0.le];linarith
    have hr0:0 < √(r:ℝ):=by linarith
    have h2:2*√(2/Real.pi)/√r≤4/√n:=by
      rw [A58 hr0 hsn]
      nlinarith [Y1,A66 (2/Real.pi)]
    have h3:0≤2*√(2/Real.pi)/√(r:ℝ):=by positivity
    have h4:0≤ D+1:=by linarith
    have h5:=A01 h2 h4
    have h6:2*√(2/Real.pi)/√r*-(D+1) ≤
        2*√(2/Real.pi)/√r*((r:ℝ)/2-(a₁:ℤ)-1/2) :=
      A00 (by push_cast;linarith) h3
    have e:4*(D+1)/√(n:ℝ)=4/√n*(D+1):=by ring
    rw [e];linarith
  have e1:(n:ℝ)^(1/3:ℝ)/√n=(n:ℝ)^(-(1/6):ℝ):=by
    rw [A63,← Real.rpow_sub hn0];norm_num
  have e2:1/√(n:ℝ)=(n:ℝ)^(-(1/3):ℝ)*(n:ℝ)^(-(1/6):ℝ):=by
    rw [A63,B48,← A51 hn0.le,← A21 hn0];norm_num
  have e3:4*(D+1)/√(n:ℝ)=4*(D+1)*(1/√n):=by ring
  have e4:2*C*(n:ℝ)^(1/3:ℝ)/√n=2*C*((n:ℝ)^(1/3:ℝ)/√n):=by ring
  rw [e3,e2] at hL'
  rw [e4,e1] at hloss'
  set x:=(n:ℝ)^(-(1/3):ℝ) with hx
  set y:=(n:ℝ)^(-(1/6):ℝ) with hy
  have hx0:0≤ x:=by positivity
  have hy0:0≤ y:=by positivity
  have hx1:x≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h7:x*y≤ y:=B83 hy0 hx1
  have h8:0≤ C*(D*x)*y:=by positivity
  nlinarith
namespace C4
def as7 (s:cs8) (T:A8→ Prop) (ℓ:A8→ Bool) (a:A8→ ℕ) (u:A8):Prop :=
 ∃ v t,u=v ++ t∧ T t∧ D5 (run s t) (ℓ t) (a t) v
lemma bc2 (s:cs8) (ct8:Bool) (t:A8):∀ v:A8,
  wlk (leader (run s t) (leader s ct8 t)) 0 v=wlk (leader s ct8) t.length (v ++ t)
 | []=>by rw [List.nil_append,cs9.Y3 A12];rfl
 | b :: v=>by
   rw [A28,cs9.O4 (A33 _),cs9.O4 (by simp),
    bc2 s ct8 t v]
   unfold stw
   rw [av0]
open Classical in
lemma cf0 {r:ℕ} {h:A8} (hl:h.length=r) (T:A8→ Prop) (g:A8→ ℝ) :
  ∑ t∈ h.tails.toFinset.filter T,g t =
   ∑ k∈ Finset.range (r+1),if T (h.drop k) then g (h.drop k) else 0:=by
 rw [B71]
 symm
 refine Finset.sum_bij (fun k _=>h.drop k) ?_ ?_ ?_ (fun _ _=>rfl)
 ·intro k _;simpa using A89 k h
 ·intro k hk k' hk' he
  have:=congrArg List.length he
  simp only [B33] at this
  have:=A36.1 hk
  have:=A36.1 hk'
  omega
 ·intro t ht
  have ht:t <:+ h:=by simpa using ht
  have:=ht.length_le
  exact ⟨h.length-t.length,A36.2 (by omega),
   (List.suffix_iff_eq_drop.1 ht).symm⟩
end C4
open Classical in
lemma bs3:∃ C:ℝ,0≤ C∧ ∀ (n:ℕ) (s:cs8) (T:A8→ Prop) (ℓ:A8→ Bool)
  (a:A8→ ℕ) (β:A8→ ℝ),4096≤ n→ s.cs7⊆ Finset.Icc 1 n →
  ct4 n s≤(n:ℝ)^(5/6:ℝ) →
  (∀ h h₁ h₂:A8,h.length=s.cs7.card→ h₁ <:+ h→ h₂ <:+ h→ T h₁→ T h₂→ h₁=h₂) →
  (∀ v t:A8,(v ++ t).length≤ s.cs7.card→ T t→ D5 (run s t) (ℓ t) (a t) v →
   ((run s t).cs7.card:ℝ)/2-a t+wlk (leader (run s t) (ℓ t)) 0 v/2≤ β (v ++ t)) →
  ex s.cs7.card (fun h=>∑ t∈ h.tails.toFinset.filter T,
   J6 (run s t) (ℓ t) (a t)
    (fun v=>max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0)) ≤
  C/√n*C4.X9 s (C4.as7 s T ℓ a) β+C*(n:ℝ)^(-(2/3):ℝ):=by
 obtain ⟨C,hC0,hC⟩:=av6
 refine ⟨C,hC0,fun n s T ℓ a β hn hs hmiss hT hβ=>?_⟩
 set r:=s.cs7.card with hr
 set S:=C4.as7 s T ℓ a with hS
 have hstart:∀ {v t v' t' h:A8},h.length=r→ v ++ t <:+ h→ v' ++ t' <:+ h →
   T t→ T t'→ t=t':=fun {v t v' t' h} hl h1 h2 h3 h4 =>
  hT h t t' hl ((A65 _ _).trans h1) ((A65 _ _).trans h2) h3 h4
 set A:A8→ ℤ:=fun u =>
  if H:∃ p:A8 × A8,u=p.1 ++ p.2∧ T p.2 ∧
    D5 (run s p.2) (ℓ p.2) (a p.2) p.1 then
   (a H.choose.2:ℤ)-C7 (run s H.choose.2) (ℓ H.choose.2) H.choose.1 else 0 with hA
 have hAeq:∀ v t:A8,(v ++ t).length≤ r→ T t→ D5 (run s t) (ℓ t) (a t) v →
   A (v ++ t)=(a t:ℤ)-C7 (run s t) (ℓ t) v:=by
  intro v t hl ht hv
  have H:∃ p:A8 × A8,v ++ t=p.1 ++ p.2∧ T p.2 ∧
    D5 (run s p.2) (ℓ p.2) (a p.2) p.1:=⟨(v,t),rfl,ht,hv⟩
  simp only [hA]
  rw [dif_pos H]
  obtain ⟨h1,h2,-⟩:=H.choose_spec
  have e2:H.choose.2=t:=hstart (v:=H.choose.1) (v':=v) (h:=List.replicate (r-(v ++ t).length) true ++ (v ++ t))
   (by rw [A56,List.length_replicate];omega)
   (by rw [← h1];exact A65 _ _) (A65 _ _) h2 ht
  have e1:H.choose.1=v:=by rw [e2] at h1;exact (B34 h1).symm
  rw [e1,e2]
 have hcard:∀ t:A8,(run s t).cs7.card=r-t.length:=ct0.E4 s
 have key:=hC n s S A hn hs hmiss ?_ ?_
 rotate_left
 ·rintro h _ _ hl h1 h2 ⟨v₁,t₁,rfl,h3,h4⟩ ⟨v₂,t₂,rfl,h5,h6⟩
  obtain rfl:=hstart hl h1 h2 h3 h5
  obtain ⟨w₁,hw₁⟩:=h1
  obtain ⟨w₂,hw₂⟩:=h2
  have e:w₁ ++ v₁=w₂ ++ v₂:=B34
   (by rw [B73,B73,hw₁,hw₂]:w₁ ++ v₁ ++ t₁=w₂ ++ v₂ ++ t₁)
  rw [Q6 (A65 w₁ v₁) (e ▸ A65 w₂ v₂) h4 h6]
 ·rintro _-hl ⟨v,t,rfl,ht,hv⟩
  have hvne:v≠ []:=by rintro rfl;exact hv
  by_cases hf:D9 (run s t) (ℓ t) v
  ·left
   have:=C4.Y6 hf
   cases v with
   | nil=>exact absurd rfl hvne
   | cons b v=>simpa only [C4.an6,A28,ct0.H7] using this
  ·right
   have e:r-(v ++ t).length=(run s t).cs7.card-v.length:=by
    rw [hcard,A56];omega
   rw [hAeq v t hl ht hv,e,← an9 hv,ae8 hv hf]
   exact (A44.1 (Floor.X0 s _)).1
 have hch:C4.X9 s S (C4.balance s A)≤ C4.X9 s S β:=by
  refine C4.W3 fun h hl=>C4.R5 fun u hu _=>?_
  by_cases hSu:S u
  ·rw [A09 hSu,A09 hSu]
   refine A01 ?_ (C4.ac1 _ _ _)
   obtain ⟨v,t,rfl,ht,hv⟩:=hSu
   have hul:(v ++ t).length≤ r:=hu.length_le.trans hl.le
   have hvl:v.length≤(run s t).cs7.card:=by
    rw [hcard];rw [A56] at hul;omega
   have h1:=hβ v t hul ht hv
   rw [← C4.aw1 _ _ _ hvl] at h1
   have h2:C4.balance s A (v ++ t) =
     C4.balance (run s t) (fun u=>a t-C7 (run s t) (ℓ t) u) v:=by
    unfold C4.balance
    rw [hAeq v t hul ht hv,hcard,A56,← hr,
     show r-(v.length+t.length)=r-t.length-v.length by omega]
   rw [h2]
   gcongr
  ·rw [A08 hSu,A08 hSu]
 refine A19 ?_ (key.trans (A37 (A00 hch (by positivity)) A12))
 set φ:A8→ A8→ ℝ:=fun t v=>if D5 (run s t) (ℓ t) (a t) v then
  max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0 else 0 with hφ
 set f:A8→ ℝ:=fun u =>
  if S u then max (L (r-u.length) (A u)-ct1 s u) 0 else 0 with hf
 have hf0:∀ u,0≤ f u:=fun u=>by
  simp only [hf];split_ifs;exacts [A03 _ _,A12]
 have e1:ex r (fun h=>∑ t∈ h.tails.toFinset.filter T,
   J6 (run s t) (ℓ t) (a t)
    (fun v=>max (E5 (run s t) (ℓ t) (a t) v-ct1 (run s t) v) 0)) =
   A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then ex (run s (h.drop k)).cs7.card (B5 (φ (h.drop k))) else 0) :=
  cs9.D4 fun l hl=>C4.cf0 (by simpa using hl) T _
 have e2:A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then ex (run s (h.drop k)).cs7.card (B5 (φ (h.drop k))) else 0) =
   A9 r [] (fun h=>∑ k∈ Finset.range (r+1),
    if T (h.drop k) then B5 (φ (h.drop k)) (h.take k) else 0):=by
  rw [cs9.Q8,cs9.Q8]
  refine A42 rfl fun k hk=>?_
  obtain ⟨m,hm⟩:∃ m,r=m+k:=⟨r-k,by have:=A36.1 hk;omega⟩
  rw [hm,cs9.O1 m k []
   (fun t=>if T t then ex (run s t).cs7.card (B5 (φ t)) else 0),cs9.O2]
  refine cs9.D4 fun l hl=>?_
  set t:=l ++ ([]:A8) with ht
  have htl:t.length=m:=by simp [ht,hl]
  have hk':(run s t).cs7.card=k:=by rw [hcard,htl];omega
  rw [hk',ct0.X7]
  unfold ex
  by_cases hTt:T t
  ·rw [A09 hTt]
   refine cs9.D4 fun l' hl'=>?_
   have h3:(l' ++ ([]:A8)).length=k:=by simp [hl']
   rw [List.drop_left' h3,List.take_left' h3,A09 hTt]
  ·rw [A08 hTt]
   symm
   refine (cs9.D4 (g:=fun _=>0) fun l' hl'=>?_).trans
    (OMA.B8.C8 k [] (0:ℝ))
   have h3:(l' ++ ([]:A8)).length=k:=by simp [hl']
   rw [List.drop_left' h3,A08 hTt]
 rw [e1,e2]
 refine C4.W3 fun h hl=>?_
 by_cases hex:∃ k∈ Finset.range (r+1),T (h.drop k)
 ·obtain ⟨k,hk,hTk⟩:=hex
  rw [Finset.sum_eq_single_of_mem k hk,A09 hTk]
  ·set t:=h.drop k
   set v:=h.take k
   have hvt:v ++ t=h:=List.take_append_drop k h
   rw [← hvt,ct0.aq8]
   refine A19 (C4.R5 fun w hw hwne=>?_)
    (B76 (C4.W5 hf0 _))
   by_cases hsp:D5 (run s t) (ℓ t) (a t) w
   ·have hwl:(w ++ t).length≤ r:=by
     rw [← hl,← hvt,A56,A56]
     have:=hw.length_le;omega
    have hSw:S (w ++ t):=⟨w,t,rfl,hTk,hsp⟩
    simp only [hφ,hf]
    rw [A09 hsp,A09 hSw,hAeq w t hwl hTk hsp,an9 hsp,hcard,
     ct0.bq9 s t hwne,A56,
     show r-(w.length+t.length)=r-t.length-w.length by omega]
   ·simp only [hφ,A08 hsp];exact hf0 _
  ·intro k' hk' hne
   refine A08 fun hT'=>hne ?_
   have:=congrArg List.length
    (hT h _ _ hl (A89 k' h) (A89 k h) hT' hTk)
   simp only [B33] at this
   have:=A36.1 hk
   have:=A36.1 hk'
   omega
 ·push Not at hex
  rw [B04 fun k hk=>A08 (hex k hk)]
  exact C4.W5 hf0 _
end TwoBasket
end

/- Part: High -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Floor Classical
namespace High
lemma ai1 (f:A8→ ℝ):∀ p:A8,
  B5 f p=∑ j∈ Finset.range p.length,f (p.drop j)
 | []=>by simp [B5]
 | b :: p=>by
   rw [A02,A95,B5,ai1 f p]
   simp [B39]
lemma R5 {f g:A8→ ℝ}:∀ {h:A8},(∀ t,t <:+ h→ t≠ []→ f t≤ g t) →
  B5 f h≤ B5 g h
 | [],_=>A12
 | _ :: _,H=>A37 (H _ A06 (by simp))
   (R5 fun t ht=>H t (ht.trans (A10 _ _)))
lemma be3 (N:ℕ) (c:A8→ ℝ) (φ:A8→ A8→ ℝ) :
  ex N (B5 fun g=>c g*A9 (N-g.length) g (φ g)) =
   ex N fun p=>B5 (fun g=>c g*φ g p) p:=by
 have e1:ex N (B5 fun g=>c g*A9 (N-g.length) g (φ g)) =
   A9 N [] fun p=>∑ j∈ Finset.range N,
    c (p.drop j)*A9 (N-(p.drop j).length) (p.drop j) (φ (p.drop j)) :=
  cs9.D4 fun l hl=>by
   rw [ai1];simp [hl]
 have e2:(ex N fun p=>B5 (fun g=>c g*φ g p) p) =
   A9 N [] fun p=>∑ j∈ Finset.range N,c (p.drop j)*φ (p.drop j) p :=
  cs9.D4 fun l hl=>by
   rw [ai1];simp [hl]
 rw [e1,e2,cs9.Q8,cs9.Q8]
 refine A42 rfl fun j hj=>?_
 have hj':j < N:=A36.1 hj
 obtain ⟨m,rfl⟩:∃ m,N=m+j:=⟨N-j,by omega⟩
 rw [cs9.O1 m j [] (fun k=>c k*A9 (m+j-k.length) k (φ k)),
  cs9.O2]
 refine cs9.D4 fun l hl=>?_
 rw [← cs9.B7]
 simp only [A31,hl,Nat.add_sub_cancel_left]
 refine cs9.D4 fun u hu=>?_
 simp [← hu]
lemma bd1 (T M:ℕ) (Ψ:A8→ ℝ) :
  A9 T [] (fun k=>ex M fun p=>Ψ (p ++ k))=ex (T+M) Ψ:=by
 unfold ex
 rw [cs9.O2]
 refine cs9.D4 fun k _=>?_
 have:=ct0.ah5 Ψ (k ++ []) M []
 simpa using this.symm
lemma aw4 (hP:ai8) {s:cs8} {ℓ:Bool} {a:ℕ} (h0:0 ∉ s.cs7)
  (ha:a+1≤ s.cs7.card) {Ψ:A8→ ℝ} (hΨ0:∀ p,0≤ Ψ p)
  (hΨ:∀ p g:A8,p.length=s.cs7.card→ g <:+ p→ g≠ []→ D5 s ℓ a g →
   (∃ t,t <:+ p∧ g.length < t.length∧ turn s t)→4*max (E5 s ℓ a g) 0≤ Ψ p) :
  J6 s ℓ a (fun h=>max (E5 s ℓ a h-ct1 s h) 0)≤ ex s.cs7.card Ψ:=by
 set c:A8→ ℝ:=fun g=>if D5 s ℓ a g then 4*max (E5 s ℓ a g) 0 else 0 with hc
 set φ:A8→ A8→ ℝ:=fun g =>
  Set.indicator {h' | ∃ t,t <:+ h'∧ g.length < t.length∧ turn s t} fun _=>1 with hφ
 have hF:=(floor spend s ℓ a ha).2.2.2.2
 have step1:J6 s ℓ a (fun h=>max (E5 s ℓ a h-ct1 s h) 0) ≤
   ex s.cs7.card (B5 fun g=>c g*A9 (s.cs7.card-g.length) g (φ g)):=by
  refine cs9.C5 fun l hl=>R5 fun g hg hne=>?_
  have hgl:g.length≤ s.cs7.card:=by simpa [hl] using hg.length_le
  have hlate:0≤ A9 (s.cs7.card-g.length) g (φ g) :=
   cs9.D8 fun _ _=>cs9.F3 _ _
  by_cases hs:D5 s ℓ a g
  ·simp only [hc,A09 hs]
   have hm:0≤ max (E5 s ℓ a g) 0:=A03 _ _
   by_cases hL:D9 s ℓ g
   ·obtain ⟨p1,p2⟩:=hP s ℓ a g h0 hne hgl hL
    rcases lt_or_ge (ct1 s g) (1/2) with h1 | h1
    ·exact p1 h1
    ·refine (p2 h1).trans ?_
     change _*(2*A9 (s.cs7.card-g.length) g (φ g))≤ _
     by_cases h5:1/2 < E5 s ℓ a g
     ·rw [A15 (show E5 s ℓ a g∈ {x:ℝ | 1/2 < x} from h5),A82]
      have:=A07 (E5 s ℓ a g) 0
      nlinarith
     ·rw [A23 (show E5 s ℓ a g ∉ {x:ℝ | 1/2 < x} from h5),
       zero_mul]
      positivity
   ·have:=(hF g hgl hs hL).2
    rw [B07 (by linarith)]
    positivity
  ·simp [hc,A08 hs]
 refine step1.trans ?_
 rw [be3]
 refine cs9.C5 fun p hp=>?_
 rw [A31]
 have e:(fun g=>c g*φ g p) =
   fun g=>if D5 s ℓ a g then 4*max (E5 s ℓ a g) 0*φ g p else 0:=by
  funext g;simp only [hc];split_ifs <;> simp
 rw [e]
 by_cases hx:∃ g,g <:+ p∧ D5 s ℓ a g
 ·obtain ⟨g,hg,hs⟩:=hx
  have hne:g≠ []:=by rintro rfl;exact hs
  rw [Token.L7 hg hne hs fun h' h1 h2=>Q6 h1 hg h2 hs]
  by_cases hD:∃ t,t <:+ p∧ g.length < t.length∧ turn s t
  ·have:φ g p=1:=A15 (s:={h' | ∃ t,t <:+ h'∧ g.length < t.length ∧
    turn s t}) hD _
   rw [this,A74];exact hΨ p g hp hg hne hs hD
  ·have:φ g p=0:=A23 (s:={h' | ∃ t,t <:+ h'∧ g.length < t.length ∧
    turn s t}) hD _
   rw [this,A85];exact hΨ0 p
 ·rw [Token.ag4 fun h' h1 _ h2=>hx ⟨h',h1,h2⟩];exact hΨ0 p
lemma ba2 (s:cs8) (ℓ:Bool) (k:A8):∀ {h:A8},h≠ [] →
  (D9 s ℓ (h ++ k)↔ D9 (run s k) (leader s ℓ k) h)
 | [],hne=>absurd rfl hne
 | b :: h,_=>by
   change b=leader s ℓ (h ++ k)↔ b=leader (run s k) (leader s ℓ k) h
   rw [av0]
lemma ak0 (s:cs8) (ℓ:Bool) (k:A8):∀ h:A8,
  C7 s ℓ (h ++ k)=C7 s ℓ k+C7 (run s k) (leader s ℓ k) h
 | []=>by simp [C7]
 | b :: h=>by
   have:=ba2 s ℓ k (h:=b :: h) (by simp)
   simp only [A28] at this
   simp only [A28,C7,ak0 s ℓ k h,this]
   ring
lemma bu5 (s:cs8) (ℓ:Bool):∀ h:A8,
  cs9.wlk (leader s ℓ) 0 h=(C7 s ℓ h:ℝ)-M5 s ℓ h
 | []=>by simp [cs9.wlk,C7,M5]
 | b :: h=>by
   rw [cs9.O4 (A33 _),bu5 s ℓ h]
   have e:D9 s ℓ (b :: h)↔ b=leader s ℓ h:=Iff.rfl
   simp only [C7,M5,cs9.stw,e]
   split_ifs <;> push_cast <;> ring
lemma bv1 (s:cs8) (k:A8):∀ {t:A8},t≠ [] →
  (turn (run s k) t↔ turn s (t ++ k))
 | [],hne=>absurd rfl hne
 | b :: t,_=>by
   simp only [A28,turn]
   rw [← A28,ct0.H7,ct0.H7]
lemma an2 {s:cs8} {ℓ:Bool}:∀ {h:A8},D9 s ℓ h→0≤ ct1 s h
 | [],H=>H.elim
 | b :: t,H=>by
   have hb:0≤ sg b*((run s t).lead:ℝ):=by
    have H':b=leader s ℓ t:=H
    rw [H'];unfold leader
    split_ifs with h1 h2
    ·have:(0:ℝ)<(run s t).lead:=by exact_mod_cast h1
     simp only [sg,if_true];linarith
    ·have:((run s t).lead:ℝ)<0:=by exact_mod_cast h2
     simp only [sg,A39,if_false];linarith
    ·have:(run s t).lead=0:=by omega
     simp [this]
   have h2:0≤ sg b*((run s (b :: t)).lead:ℝ):=by
    change 0≤ sg b*(((run s t).put b (ct3 (run s t) b)).lead:ℝ)
    rw [ct0.U8]
    have:sg b*sg b=1:=by cases b <;> simp [sg]
    have hc:(0:ℝ)≤ ct3 (run s t) b:=A04 _
    nlinarith
   have:=ab8 (run s (b :: t)) (!b) (by rw [ct0.V6];linarith)
   rw [ct0.V6] at this
   change 0≤ sg b*q1 _
   linarith
def Hit (s:cs8) (a:ℕ) (θ:ℝ) (h:A8):Prop :=
 h≠ []∧ ¬ ct7 s a h∧ θ≤ ct1 s h
def Done (s:cs8) (a:ℕ) (θ:ℝ) (h:A8):Prop:=∃ u,u <:+ h∧ Hit s a θ u
lemma bj1 (s:cs8) (a:ℕ):∀ h:A8,ct6 s a h≤ a
 | []=>A12
 | b :: h=>by
   have:=bj1 s a h
   simp only [ct6];split_ifs <;> omega
lemma au3 {s:cs8} {a T:ℕ} (hT:a+1+T≤ s.cs7.card) (θ:ℝ) :
  ∀ (m:ℕ) (t:A8),t.length+m=T→ ¬ Done s a θ t →
   A9 m t (fun k=>if Done s a θ k then θ else token (run s k) (ct6 s a k)) ≤
    token (run s t) (ct6 s a t)
 | 0,t,_,ht=>by simp [A08 ht]
 | m+1,t,hm,ht=>by
   have hq:=bj1 s a t
   have hc:=ct0.E4 s t
   obtain ⟨M,hM⟩:∃ M,(run s t).cs7.card=M+1:=⟨(run s t).cs7.card-1,by omega⟩
   rw [cs9.P8]
   have hsuf:∀ b,Done s a θ (b :: t)→ Hit s a θ (b :: t):=by
    rintro b ⟨u,hu,h1⟩
    rcases A48.1 hu with rfl | hu
    ·exact h1
    ·exact absurd ⟨u,hu,h1⟩ ht
   refine Token.bi4 aw8 hM (by omega) _ (fun b hb=>?_) fun b hb=>?_
   ·have hnd:¬ Done s a θ (b :: t):=fun h=>(hsuf b h).2.1 hb
    have ih:=au3 hT θ m (b :: t) (by simp;omega) hnd
    have e:ct6 s a (b :: t)=ct6 s a t-1:=A09 hb
    rw [e] at ih;exact ih
   ·by_cases hd:Done s a θ (b :: t)
    ·left
     refine (cs9.W7 (c:=θ) fun l _=>?_).trans (hsuf b hd).2.2
     obtain ⟨u,hu,h1⟩:=hd
     rw [A09 ⟨u,hu.trans (A65 _ _),h1⟩]
    ·right
     have ih:=au3 hT θ m (b :: t) (by simp;omega) hd
     have e:ct6 s a (b :: t)=ct6 s a t:=A08 hb
     rw [e] at ih
     exact ⟨by omega,ih⟩
lemma bi5 {s:cs8} {ℓ:Bool} {a:ℕ} {θ:ℝ} (hθ:θ≤0):∀ h:A8,
  ¬ Done s a θ h→ ct6 s a h+C7 s ℓ h≤ a
 | [],_=>by simp [ct6,C7]
 | b :: h,hd=>by
   have ih:=bi5 (ℓ:=ℓ) hθ h fun ⟨u,hu,h1⟩ =>
    hd ⟨u,hu.trans (A10 _ _),h1⟩
   by_cases hacc:ct7 s a (b :: h)
   ·have h1:=ap2 hacc
    have h2:=aw6 hacc
    simp only [C7];split_ifs <;> omega
   ·have h1:=av9 hacc
    have:¬ D9 s ℓ (b :: h):=fun hl =>
     hd ⟨_,A06,by simp,hacc,hθ.trans (an2 hl)⟩
    simp only [C7,A08 this];omega
lemma bc7 {s:cs8} {a:ℕ} (ha:a+1≤ s.cs7.card):-1≤ token s a:=by
 obtain ⟨i,hi,hr⟩:=Token.az0 s.cs7 a (by omega)
 rw [Token.an4 aw8 hi hr]
 exact (A44.1 (ct0.at0 i s)).1
lemma ck8 (hP:ai8) {s:cs8} {a T:ℕ} {θ:ℝ} (hθ:θ≤0) (h0:0 ∉ s.cs7)
  (hT:a+1+T≤ s.cs7.card) {Ψ:A8→ ℝ} (hΨ0:∀ p,0≤ Ψ p)
  (hΨ:∀ q g:A8,q.length=s.cs7.card→ g <:+ q→ T < g.length →
   (∃ t,t <:+ q∧ g.length < t.length∧ turn s t) →
   4*max (L (s.cs7.card-g.length) ((a:ℤ)-C7 s true g)) 0≤ Ψ q) :
  θ-ex s.cs7.card Ψ-cs9.pr T [] {k | ((s.cs7.card:ℝ)/2-a) +
   cs9.wlk (leader s true) 0 k/2<1/2}≤ token s a:=by
 set bad:Set A8:={k | ((s.cs7.card:ℝ)/2-a) +
   cs9.wlk (leader s true) 0 k/2<1/2} with hbad
 obtain ⟨M,hM⟩:∃ M,s.cs7.card=T+M:=⟨s.cs7.card-T,by omega⟩
 have hnd:¬ Done s a θ []:=by
  rintro ⟨u,hu,h1,-⟩;exact h1 (A72.1 hu)
 refine A19 ?_ (au3 hT θ T [] (by simp) hnd)
 have e:θ-ex s.cs7.card Ψ-cs9.pr T [] bad=A9 T [] fun k =>
   θ-(ex M fun p=>Ψ (p ++ k))-bad.indicator (fun _=>1) k:=by
  rw [cs9.V8,cs9.V8,OMA.B8.C8,bd1,hM];rfl
 rw [e]
 refine cs9.C5 fun k hk=>?_
 rw [A31]
 have hE:0≤ ex M fun p=>Ψ (p ++ k):=cs9.D8 fun _ _=>hΨ0 _
 have hI:=cs9.F3 bad k
 by_cases hd:Done s a θ k
 ·rw [A09 hd];linarith
 rw [A08 hd]
 have hq:=bi5 (ℓ:=true) hθ k hd
 have hc:=ct0.E4 s k
 set s':=run s k with hs'
 have hcM:s'.cs7.card=M:=by omega
 obtain ⟨a',ha'⟩:∃ a',a'+C7 s true k=a:=⟨a-C7 s true k,by omega⟩
 have ha1:a'+1≤ s'.cs7.card:=by omega
 refine A19 ?_ (ap7 s' (ct6 s a k) a' (by omega) ha1)
 by_cases hb:k∈ bad
 ·rw [A15 hb]
  linarith [bc7 ha1]
 rw [A23 hb]
 obtain ⟨-,-,f1,f2,-⟩:=floor spend s' (leader s true k) a' ha1
 have hL:0≤ L s'.cs7.card a':=by
  apply at9
  have h1:=am9 s true a (h:=k) (by omega)
  rw [← bu5] at h1
  have h2:s'.cs7.card=s.cs7.card-k.length:=hc
  have h3:((a:ℤ)-C7 s true k:ℤ)=(a':ℤ):=by omega
  rw [h3] at h1
  rw [h2,h1]
  simpa [hbad] using hb
 have hl:=aw4 hP (s:=s') (ℓ:=leader s true k) (a:=a') (Ψ:=fun p=>Ψ (p ++ k))
  (fun h=>h0 (ct0.E9 s k h)) ha1 (fun _=>hΨ0 _) ?_
 ·rw [hcM] at hl f2 hL
  linarith
 ·rintro p g hp hg hne hs ⟨t,ht,hgt,htt⟩
  rw [an9 hs]
  have hg0:0 < g.length:=List.length_pos_iff.2 hne
  have ht0:t≠ []:=by rintro rfl;simp at hgt
  have:=hΨ (p ++ k) (g ++ k) (by simp;omega)
   (by obtain ⟨u,rfl⟩:=hg;exact ⟨u,by simp⟩) (by simp;omega)
   ⟨t ++ k,by obtain ⟨u,rfl⟩:=ht;exact ⟨u,by simp⟩,by simpa using hgt,
    (bv1 s k ht0).1 htt⟩
  have e1:s.cs7.card-(g ++ k).length=s'.cs7.card-g.length:=by simp;omega
  have e2:((a:ℤ)-C7 s true (g ++ k):ℤ) =
    (a':ℤ)-C7 s' (leader s true k) g:=by
   rw [ak0,← hs'];push_cast;omega
  rw [e1,e2] at this
  exact this
def After (s:cs8) (J:ℕ):Set A8:={h | ∃ t,t <:+ h∧ J≤ t.length∧ turn s t}
def YY (s:cs8) (m:ℕ) (q:A8):ℝ :=
 cs9.J4 0 (fun t => |cs9.wlk (leader s true) 0 t|) (q.drop (s.cs7.card-m))
lemma ay7 (s:cs8) (m:ℕ) (q:A8):0≤ YY s m q :=
 cs9.ae5 (fun _=>A29 _) _
lemma cr7 {s:cs8} {m:ℕ} {q g:A8} (hq:q.length=s.cs7.card) (hg:g <:+ q)
  (hm:g.length≤ m) : |cs9.wlk (leader s true) 0 g| ≤ YY s m q:=by
 refine cs9.av8 (f:=fun t => |cs9.wlk (leader s true) 0 t|)
  (B06 hg (A89 _ _) ?_) (A33 _)
 have:=hg.length_le
 rw [B33];omega
lemma cm8 (s:cs8) (m:ℕ) :
  ex s.cs7.card (fun q=>YY s m q^12)≤4^7*(Nat.factorial 12)*(m:ℝ)^6:=by
 obtain ⟨k,hk⟩:∃ k,s.cs7.card=k+(s.cs7.card-m):=⟨min s.cs7.card m,by omega⟩
 have hkm:(k:ℝ)≤ m:=by exact_mod_cast (by omega:k≤ m)
 have h1:=cs9.O1 k (s.cs7.card-m) [] fun p =>
  cs9.J4 0 (fun t => |cs9.wlk (leader s true) 0 t|) p^12
 rw [← hk] at h1
 have h2:=cs9.ai4 (ε:=leader s true) (n:=k) (h:=[]) 6 (by norm_num)
 simp only [A53] at h2
 calc _=_:=h1
  _≤ _:=h2
  _≤ _:=by norm_num;gcongr
lemma trade {Y A:ℝ} (hY:0≤ Y) (hA:0 < A) {d:ℝ} (hd:d=0∨ d=1) :
  d*Y≤ Y^12/A^11+A*d:=by
 rcases hd with rfl | rfl
 ·simp;positivity
 rcases A52 Y A with h | h
 ·have:0≤ Y^12/A^11:=by positivity
  linarith
 ·have:Y≤ Y^12/A^11:=by
   rw [A18 (by positivity)]
   calc Y*A^11≤ Y*Y^11:=by gcongr
    _=_:=by ring
  linarith
def Psi (s:cs8) (B:ℝ) (T:ℕ) (q:A8):ℝ :=
 ∑ i∈ Finset.range s.cs7.card,8/√((s.cs7.card:ℝ)/2) *
  ((After s (2^i*T)).indicator (fun _=>1) q*(B+1+YY s (2^(i+1)*T) q)) +
 4*(After s (s.cs7.card/2)).indicator (fun _=>1) q
lemma ag7 {s:cs8} {B:ℝ} (hB:0≤ B) (T:ℕ) (q:A8) (i:ℕ) :
  0≤8/√((s.cs7.card:ℝ)/2) *
  ((After s (2^i*T)).indicator (fun _=>1) q*(B+1+YY s (2^(i+1)*T) q)):=by
 have:=ay7 s (2^(i+1)*T) q
 have:=cs9.F3 (After s (2^i*T)) q
 positivity
lemma cb8 {s:cs8} {B:ℝ} (hB:0≤ B) (T:ℕ) (q:A8):0≤ Psi s B T q :=
 B87 (B10 fun i _=>ag7 hB T q i)
  (A13 (by norm_num) (cs9.F3 _ _))
lemma cp3 {s:cs8} {a T:ℕ} (hT:1≤ T) (hB:0≤(s.cs7.card:ℝ)/2-a)
  {q g:A8} (hq:q.length=s.cs7.card) (hg:g <:+ q) (hTg:T < g.length)
  (ht:∃ t,t <:+ q∧ g.length < t.length∧ turn s t) :
  4*max (L (s.cs7.card-g.length) ((a:ℤ)-C7 s true g)) 0 ≤
   Psi s ((s.cs7.card:ℝ)/2-a) T q:=by
 obtain ⟨t,htq,hgt,htt⟩:=ht
 have hgl:g.length≤ s.cs7.card:=hq ▸ hg.length_le
 have htl:t.length≤ s.cs7.card:=hq ▸ htq.length_le
 have hsum:=B10 fun i (_:i∈ Finset.range s.cs7.card) =>
  ag7 (s:=s) hB T q i
 have hD':=cs9.F3 (After s (s.cs7.card/2)) q
 set x:ℤ:=(a:ℤ)-C7 s true g with hx
 unfold Psi
 rcases lt_or_ge (s.cs7.card/2) g.length with h1 | h1
 ·rw [A15 (show q∈ After s (s.cs7.card/2) from ⟨t,htq,by omega,htt⟩)]
  have:max (L (s.cs7.card-g.length) x) 0≤1:=B38 (au7 _ _) A71
  linarith
 ·set B:ℝ:=(s.cs7.card:ℝ)/2-a with hBdef
  set i:=Nat.log 2 (g.length/T) with hi
  have hdiv:g.length/T≠0:=(Nat.div_pos hTg.le hT).ne'
  have i1:2^i*T≤ g.length :=
   (Nat.mul_le_mul_right T (Nat.pow_log_le_self 2 hdiv)).trans (Nat.div_mul_le_self _ _)
  have i2:g.length≤2^(i+1)*T:=by
   have:g.length/T<2^(i+1):=C25 (by norm_num) _
   exact ((Nat.div_lt_iff_lt_mul hT).1 this).le
  have i3:i < s.cs7.card:=by
   have:i<2^i:=Nat.lt_two_pow_self
   have:2^i≤2^i*T:=Nat.le_mul_of_pos_right _ hT
   omega
  refine A19 ?_ (B76 (by positivity))
  refine A19 ?_ (B94 (fun i _=>ag7 (s:=s) hB T q i)
   (A36.2 i3))
  rw [A15 (show q∈ After s (2^i*T) from ⟨t,htq,by omega,htt⟩),A82]
  set Y:=YY s (2^(i+1)*T) q
  have hY : |cs9.wlk (leader s true) 0 g| ≤ Y:=cr7 hq hg i2
  set N:=s.cs7.card-g.length with hN
  have hN1:1≤ N:=by omega
  have hNr:(s.cs7.card:ℝ)/2≤ N:=by
   have:s.cs7.card≤2*N:=by omega
   have:(s.cs7.card:ℝ)≤2*N:=by exact_mod_cast this
   linarith
  have hr0:(0:ℝ) < s.cs7.card/2:=by
   have:(0:ℝ) < s.cs7.card:=by exact_mod_cast (by omega:0 < s.cs7.card)
   linarith
  have b1:=am9 s true a (h:=g) hgl
  rw [← bu5] at b1
  have b2 : |(N:ℝ)/2-(x:ℝ)| ≤ B+Y:=by
   rw [hN,hx,b1]
   have:=A44.1 hY
   rw [A44];push_cast;constructor <;> linarith
  have b3:=bt2 hN1 x
  have hY0:0≤ Y:=ay7 _ _ _
  have b4 : |L N x| ≤ 2*(B+1+Y)/√((s.cs7.card:ℝ)/2):=by
   refine b3.trans ?_
   have:√((s.cs7.card:ℝ)/2)≤ √(N:ℝ):=Real.sqrt_le_sqrt hNr
   have h0:=B14.2 hr0
   gcongr 2*?_ / ?_
   linarith
  have b5:max (L N x) 0 ≤ |L N x| := B38 (A30 _) (A29 _)
  calc _≤4*(2*(B+1+Y)/√((s.cs7.card:ℝ)/2)):=by linarith
   _=_:=by ring
lemma ck3 {s:cs8} {B:ℝ} (T:ℕ) (A:ℕ→ ℝ) (hA:∀ i,0 < A i) :
  ex s.cs7.card (Psi s B T) ≤
   ∑ i∈ Finset.range s.cs7.card,8/√((s.cs7.card:ℝ)/2) *
    ((B+1+A i)*cs9.pr s.cs7.card [] (After s (2^i*T)) +
     4^7*(Nat.factorial 12)*((2^(i+1)*T:ℕ):ℝ)^6/A i^11) +
   4*cs9.pr s.cs7.card [] (After s (s.cs7.card/2)):=by
 unfold ex Psi
 rw [cs9.C9,cs9.B7,cs9.Q8]
 refine A37 (A68 fun i _=>?_) A12
 rw [cs9.B7]
 refine A00 ?_ (by positivity)
 set D:=After s (2^i*T)
 set m:=2^(i+1)*T
 have h1:A9 s.cs7.card [] (fun q=>D.indicator (fun _=>(1:ℝ)) q*(B+1+YY s m q)) ≤
   A9 s.cs7.card [] fun q=>(B+1+A i)*D.indicator (fun _=>(1:ℝ)) q +
    YY s m q^12*(1/A i^11):=by
  refine cs9.C5 fun l _=>?_
  have:=trade (ay7 s m (l ++ [])) (hA i)
   (d:=D.indicator (fun _=>(1:ℝ)) (l ++ [])) (by
    by_cases h:l ++ []∈ D
    ·right;exact A15 h _
    ·left;exact A23 h _)
  rw [mul_one_div];linarith
 refine h1.trans ?_
 rw [cs9.C9,cs9.B7,cs9.al4]
 refine A37 A12 ?_
 rw [mul_one_div]
 have h2:=cm8 s m
 have:=hA i
 gcongr
 exact h2
lemma aw9 (c:ℝ) {p q:ℝ} (h:p < q) :
    ∃ N:ℕ,∀ n:ℕ,N≤ n→ c*(n:ℝ)^p≤(n:ℝ)^q:=by
  have h1:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(q-p)) Filter.atTop Filter.atTop :=
    (B02 (by linarith)).comp A55
  obtain ⟨N,hN⟩:=A92.1 (h1.eventually_ge_atTop c)
  refine ⟨N+1,fun n hn=>?_⟩
  have hn0:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  calc c*(n:ℝ)^p≤(n:ℝ)^(q-p)*(n:ℝ)^p:=by
        gcongr;exact hN n (by omega)
    _=_:=by rw [← A21 hn0];congr 1;ring
lemma ax4 {x T:ℝ} (hx:1≤ x) (hT0:0 < T)
    (hT:T≤2*x^(2/3+0.065:ℝ)) :
    Real.exp (-(x^(0.37:ℝ))^2/(2*T)) ≤
      (Nat.factorial 31)*4^31*x^(-0.253:ℝ):=by
  have hx0:0 < x:=by linarith
  set y:ℝ:=x^(0.74-(2/3+0.065):ℝ)/4 with hy
  have hy0:0 < y:=by positivity
  have h1:y≤(x^(0.37:ℝ))^2/(2*T):=by
    rw [A18 (by positivity)]
    have e:(x^(0.37:ℝ))^2 =
        x^(0.74-(2/3+0.065):ℝ)*x^(2/3+0.065:ℝ):=by
      rw [← A16,← A25 hx0.le,← A21 hx0];norm_num
    rw [e]
    calc y*(2*T)≤ y*(2*(2*x^(2/3+0.065:ℝ))):=by gcongr
      _=_:=by rw [hy];ring
  have h2:y^31/(Nat.factorial 31)≤ Real.exp y:=B96 y hy0.le 31
  have hF:(0:ℝ) < Nat.factorial 31:=by exact_mod_cast Nat.factorial_pos 31
  generalize (Nat.factorial 31:ℝ)=F at h2 hF ⊢
  calc Real.exp (-(x^(0.37:ℝ))^2/(2*T))≤ Real.exp (-y):=by
        apply A60.2;rw [neg_div];linarith
    _=(Real.exp y)⁻¹:=B90 y
    _≤(y^31/F)⁻¹:=by gcongr
    _ = F * 4^31*x^(-(31*(0.74-(2/3+0.065))):ℝ):=by
        have e:(x^(0.74-(2/3+0.065):ℝ))^31 =
            x^(31*(0.74-(2/3+0.065)):ℝ):=by
          rw [← A16,← A25 hx0.le];congr 1;push_cast;ring
        rw [A51 hx0.le,← e,hy]
        field_simp
    _ ≤ _:=by
        gcongr
        norm_num
lemma block {x T B P C K:ℝ} (i:ℕ) (hx:1≤ x) (hC:0≤ C) (hK:0≤ K)
  (hT1:x^(2/3+0.065:ℝ)≤ T) (hT2:T≤2*x^(2/3+0.065:ℝ))
  (hB:B≤ x^(0.37:ℝ)+1)
  (hP0:0≤ P) (hP:P≤ C*x^(4/3:ℝ)/(2^i*T)^2) :
  (B+1+2^i*x^(0.3767:ℝ))*P +
   K*(2^(i+1)*T)^6/(2^i*x^(0.3767:ℝ))^11 ≤
  (4*C+4096*K)*x^(0.2467:ℝ)*(1/2)^i:=by
 have hx0:0 < x:=by linarith
 set t:=x^(2/3+0.065:ℝ) with ht
 set u:=x^(0.3767:ℝ) with hu
 set z:ℝ:=2^i with hz
 have hz1:1≤ z:=A27 (by norm_num)
 have hz0:0 < z:=by linarith
 have ht0:0 < t:=by positivity
 have hu1:1≤ u:=A49 hx (by norm_num)
 have hu0:0 < u:=by linarith
 have hBu:x^(0.37:ℝ)≤ u:=A32 hx (by norm_num)
 have e0:((1:ℝ)/2)^i=1/z:=by rw [hz,B99,one_pow]
 have e1:x^(4/3:ℝ)*u=x^(0.2467:ℝ)*t^2:=by
  rw [ht,hu,← A16,← A25 hx0.le,← A21 hx0,
   ← A21 hx0];norm_num
 have e2:t^6≤ x^(0.2467:ℝ)*u^11:=by
  rw [ht,hu,← A16,← A16,← A25 hx0.le,
   ← A25 hx0.le,← A21 hx0]
  exact A32 hx (by norm_num)
 set v:=x^(0.2467:ℝ) with hv
 have hv0:0 < v:=by positivity
 rw [e0]
 have p1:(B+1+z*u)*P≤4*C*v*(1/z):=by
  have hzu:u≤ z*u:=B05 hu0.le hz1
  calc (B+1+z*u)*P≤(4*(z*u))*P:=by gcongr;linarith
   _≤(4*(z*u))*(C*x^(4/3:ℝ)/(z*t)^2):=by
     have:C*x^(4/3:ℝ)/(z*T)^2≤ C*x^(4/3:ℝ)/(z*t)^2:=by
      gcongr
     gcongr;exact hP.trans this
   _=4*C*(x^(4/3:ℝ)*u)/(z*t^2):=by field_simp
   _=_:=by rw [e1];field_simp
 have p2:K*(2^(i+1)*T)^6/(z*u)^11≤4096*K*v*(1/z):=by
  have hT0:0≤ T:=ht0.le.trans hT1
  have e3:(2:ℝ)^(i+1)=z*2:=by rw [A54]
  rw [e3]
  calc K*(z*2*T)^6/(z*u)^11≤ K*(z*2*(2*t))^6/(z*u)^11:=by gcongr
   _=4096*K*t^6*z^6/(z*u)^11:=by ring
   _≤4096*K*(v*u^11)*z^6/(z*u)^11:=by gcongr
   _=4096*K*v*(1/z^5):=by field_simp
   _≤ _:=by
     gcongr
     exact B28 hz1 (by norm_num)
 linarith
lemma geom_le (r:ℕ):∑ i∈ Finset.range r,((1:ℝ)/2)^i≤2:=by
 rw [geom_sum_eq (by norm_num)]
 have:(0:ℝ)<(1/2)^r:=by positivity
 rw [div_le_iff_of_neg (by norm_num)];linarith
end High
set_option maxHeartbeats 1000000 in
lemma cl7 (hlate:cd9) (hP:ai8):cc5:=by
  intro κ lam hκ hlam _
  obtain ⟨C₁,hC₁⟩:=hlate
  set C:=max C₁ 0 with hCdef
  have hC0:0≤ C:=A03 _ _
  obtain ⟨K,hK⟩:∃ K:ℝ,K=4^7*(Nat.factorial 12):=⟨_,rfl⟩
  obtain ⟨F,hF⟩:∃ F:ℝ,F=(Nat.factorial 31)*4^31:=⟨_,rfl⟩
  have hK0:0≤ K:=by rw [hK];positivity
  have hF0:0≤ F:=by rw [hF];positivity
  obtain ⟨N₁,hN₁⟩:=High.aw9 (2*κ) (by norm_num:(2/3:ℝ)<1)
  obtain ⟨N₂,hN₂⟩:=High.aw9 κ (by norm_num:(2/3:ℝ)<5/6)
  obtain ⟨N₃,hN₃⟩:=High.aw9 8 (by norm_num:(2/3+0.065:ℝ)<1)
  refine ⟨32*(4*C+4096*K)+256*C+2*F,N₁+N₂+N₃+8,
    fun n s hn hE hS hb=>?_⟩
  have g1:=hN₁ n (by omega)
  have g2:=hN₂ n (by omega)
  have g3:=hN₃ n (by omega)
  rw [B13] at g1 g3
  have hx8:(8:ℝ)≤ n:=by exact_mod_cast (by omega:8≤ n)
  set x:ℝ:=(n:ℝ) with hxdef
  have hx:1≤ x:=by linarith
  have hx0:0 < x:=by linarith
  obtain ⟨hsub,hmiss⟩:=hE
  have hr:x/2≤ s.cs7.card:=by unfold ct4 at hmiss;linarith
  have hmiss':ct4 n s≤ x^(5/6:ℝ):=hmiss.trans g2
  set t:=x^(2/3+0.065:ℝ) with ht
  have ht1:1≤ t:=A49 hx (by norm_num)
  set T:=⌈t⌉₊ with hTdef
  have hT1:t≤ T:=B49 _
  have hT2:(T:ℝ)≤2*t:=by
    have:=B17 (by linarith:0≤ t);linarith
  have hTn:1≤ T:=by
    have:(1:ℝ)≤ T:=ht1.trans hT1
    exact_mod_cast this
  set w:=x^(0.37:ℝ) with hw
  have hw1:1≤ w:=A49 hx (by norm_num)
  unfold bl at hb
  have hq0:(0:ℝ)≤ qn n s:=A04 _
  set a:=⌊(s.cs7.card:ℝ)/2-w⌋₊ with ha
  have ha1:(a:ℝ)≤ s.cs7.card/2-w:=B21 (by linarith)
  have ha2:(s.cs7.card:ℝ)/2-w < a+1:=A77 _
  have ha3:qn n s≤ a:=B92 (by linarith)
  have haT:a+1+T≤ s.cs7.card:=by
    have:(a:ℝ)+1+T≤ s.cs7.card:=by linarith
    exact_mod_cast this
  set B:=(s.cs7.card:ℝ)/2-a with hB
  have hB0:w≤ B:=by linarith
  have hB1:B≤ w+1:=by linarith
  have h0:0 ∉ s.cs7:=fun h=>by simpa using hsub h
  have hh0:0≤ hh n:=C23 hx0.le _
  have key:=High.ck8 hP (s:=s) (a:=a) (T:=T) (θ:=-lam*hh n) (by nlinarith) h0 haT
    (High.cb8 (by linarith:0≤ B) T) fun q g hq hg hTg h =>
      High.cp3 hTn (by linarith) hq hg hTg h
  have anti:token s a≤ tk n s:=ap7 s (qn n s) a ha3 (by omega)
  have hpr:∀ J:ℕ,1≤ J →
      cs9.pr s.cs7.card [] (High.After s J)≤ C*x^(4/3:ℝ)/(J:ℝ)^2:=fun J hJ=>by
    refine (hC₁ n J s (by omega) hsub hmiss' hJ).trans ?_
    gcongr
    exact A07 _ _
  have hbad:cs9.pr T [] {k | B+cs9.wlk (leader s true) 0 k/2 < 1/2} ≤
      2*F*x^(-0.253:ℝ):=by
    refine (cs9.ad3 (B:={k | ∃ t,t <:+ k∧([]:A8).length≤ t.length ∧
      w ≤ |cs9.wlk (leader s true) ([]:A8).length t|}) fun l _ hl=>?_).trans
      ((cs9.ba3 _ _ _ (by linarith)).trans ?_)
    · refine ⟨_,A06,by simp,?_⟩
      have hl':B+cs9.wlk (leader s true) 0 (l ++ [])/2<1/2:=hl
      refine A19 ?_ (B64 _)
      simp only [A53];linarith
    · have:=High.ax4 hx (by linarith:(0:ℝ) < T) hT2
      rw [← hF,← hw] at this
      linarith
  have hloss:ex s.cs7.card (High.Psi s B T) ≤
      (32*(4*C+4096*K)+256*C)*x^(-0.253:ℝ):=by
    refine (High.ck3 T (fun i=>2^i*x^(0.3767:ℝ)) fun i=>by positivity).trans ?_
    rw [add_mul]
    refine A37 ?_ ?_
    · have hs1:x^(1/2:ℝ)/2≤ √((s.cs7.card:ℝ)/2):=by
        apply A62
        rw [B99,← A16,← A25 hx0.le]
        norm_num;linarith
      have hs2:8/√((s.cs7.card:ℝ)/2)≤16*x^(-(1/2):ℝ):=by
        have:0 < x^(1/2:ℝ):=by positivity
        calc _≤8/(x^(1/2:ℝ)/2):=by gcongr
          _=_:=by rw [A51 hx0.le];field_simp;norm_num
      calc _≤ ∑ i∈ Finset.range s.cs7.card,16*x^(-(1/2):ℝ) *
            ((4*C+4096*K)*x^(0.2467:ℝ)*(1/2)^i):=by
            refine A68 fun i _=>?_
            have hp:=hpr (2^i*T) (Nat.mul_pos (by positivity) hTn)
            push_cast at hp
            have hb:=High.block (K:=K) i hx hC0 hK0 hT1 hT2 hB1 (cs9.ak4 _ _ _) hp
            rw [← hK];push_cast
            refine A76 hs2 hb ?_ (by positivity)
            have:=cs9.ak4 s.cs7.card [] (High.After s (2^i*T))
            have:0≤ B:=by linarith
            positivity
        _ = 16*(4*C+4096*K)*(x^(-(1/2):ℝ)*x^(0.2467:ℝ)) *
            ∑ i∈ Finset.range s.cs7.card,((1:ℝ)/2)^i:=by
            rw [C28];refine A42 rfl fun i _=>by ring
        _ ≤ 16*(4*C+4096*K)*x^(-0.253:ℝ)*2:=by
            have:x^(-(1/2):ℝ)*x^(0.2467:ℝ)≤ x^(-0.253:ℝ):=by
              rw [← A21 hx0]
              exact A32 hx (by norm_num)
            have:=High.geom_le s.cs7.card
            gcongr
        _=_:=by ring
    · have hJ : x/8≤((s.cs7.card/2:ℕ):ℝ):=by
        have:(s.cs7.card:ℝ)≤2*((s.cs7.card/2:ℕ):ℝ)+1:=by
          exact_mod_cast (by omega:s.cs7.card≤2*(s.cs7.card/2)+1)
        linarith
      have hJ1:1≤ s.cs7.card/2:=by
        have:(1:ℝ)≤((s.cs7.card/2:ℕ):ℝ):=by linarith
        exact_mod_cast this
      calc _≤4*(C*x^(4/3:ℝ)/(x/8)^2):=by
            have:=hpr _ hJ1
            have h2:C*x^(4/3:ℝ)/((s.cs7.card/2:ℕ):ℝ)^2 ≤
              C*x^(4/3:ℝ)/(x/8)^2:=by gcongr
            linarith
        _ = 256*C*x^(-(2/3):ℝ):=by
            have:x^(4/3:ℝ)=x^(-(2/3):ℝ)*x^2:=by
              rw [← A16,← A21 hx0];norm_num
            rw [this];field_simp;ring
        _ ≤ _:=by
            gcongr
            norm_num
  nlinarith [key,anti,hbad,hloss]
lemma high:cc5:=cl7 late cg2
end TwoBasket
end

/- Part: Phase -/
noncomputable section
namespace TwoBasket.Phase
open OMA.B8 (A8 avg A9 V)
open Classical
inductive St
 | run | sp1 | sp2 | ad8 | au6 | left
structure Pos where
 s:cs8
 ℓ:Bool
 S:ℝ
 S1:ℝ
 Z:ℝ
 A:ℝ
 st:St
def thr (n V1:ℕ) (lam:ℝ) (i:ℕ):ℝ:=if i < V1 then hh n else -lam*hh n
def next (n V1:ℕ) (lam:ℝ) (i:ℕ) (x:Pos) (z:A8):Pos where
 s:=run x.s z
 ℓ:=!x.ℓ
 S:=x.S+max (-wv x.ℓ z) 0/2
 S1:=if i < V1 then x.S1+max (-wv x.ℓ z) 0/2 else x.S1
 Z:=if spent n x.s (thr n V1 lam i) z then x.Z else x.Z+I8 n x.s x.ℓ z
 A:=x.A+ab7 n x.s x.ℓ z
 st:=if spent n x.s (thr n V1 lam i) z then (if i < V1 then .sp1 else .sp2)
  else if ct2 x.s x.ℓ z then (if i < V1 then .ad8 else .au6) else .run
def lv (K n:ℕ):ℝ:=(4*K+4)*(n:ℝ)^(2/3:ℝ)
def step (K n V1:ℕ) (lam:ℝ) (i:ℕ) (x:Pos) (f:Pos→ ℝ):ℝ :=
 if x.st=.run then
  if ct4 n x.s≤ lv K n then
   vE K n x.s x.ℓ (thr n V1 lam i) fun z=>f (next n V1 lam i x z)
  else f { x with st:=.left }
 else f x
def chain (K n V1:ℕ) (lam:ℝ):ℕ→ ℕ→ Pos→(Pos→ ℝ)→ ℝ
 | 0,_,x,f=>f x
 | j+1,i,x,f=>step K n V1 lam i x fun y=>chain K n V1 lam j (i+1) y f
def Ends (K n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 ∃ h:A8,h.length=hz K n∧ z=cs9.stp (E3 n s ℓ θ) 0 h
section vE
variable {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ}
lemma F5 {f g:A8→ ℝ} (H:∀ z,Ends K n s ℓ θ z→ f z≤ g z) :
  vE K n s ℓ θ f≤ vE K n s ℓ θ g :=
 cs9.C5 fun l hl=>H _ ⟨l ++ [],by simpa using hl,rfl⟩
lemma af3 {f g:A8→ ℝ} (H:∀ z,Ends K n s ℓ θ z→ f z=g z) :
  vE K n s ℓ θ f=vE K n s ℓ θ g :=
 B20 (F5 fun z hz=>(H z hz).le) (F5 fun z hz=>(H z hz).ge)
lemma Q7 (f g:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>f z+g z)=vE K n s ℓ θ f+vE K n s ℓ θ g :=
 cs9.C9 _ _ _ _
lemma ah2 (c:ℝ) (f:A8→ ℝ) :
  vE K n s ℓ θ (fun z=>c*f z)=c*vE K n s ℓ θ f :=
 cs9.B7 _ _ _ _
lemma M6 (c:ℝ):vE K n s ℓ θ (fun _=>c)=c:=OMA.B8.C8 _ _ _
end vE
section Chain
variable {K n V1:ℕ} {lam:ℝ}
lemma bt7 (i:ℕ) (x:Pos) (f g:Pos→ ℝ) :
  step K n V1 lam i x (fun y=>f y+g y) =
   step K n V1 lam i x f+step K n V1 lam i x g:=by
 unfold step;split_ifs <;> first | rfl | exact Q7 _ _
lemma bu0 (i:ℕ) (x:Pos) (c:ℝ) (f:Pos→ ℝ) :
  step K n V1 lam i x (fun y=>c*f y)=c*step K n V1 lam i x f:=by
 unfold step;split_ifs <;> first | rfl | exact ah2 _ _
lemma L6 (f g:Pos→ ℝ):∀ (j i:ℕ) (x:Pos),
  chain K n V1 lam j i x (fun y=>f y+g y) =
   chain K n V1 lam j i x f+chain K n V1 lam j i x g
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,L6 f g j,bt7]
lemma L9 (c:ℝ) (f:Pos→ ℝ):∀ (j i:ℕ) (x:Pos),
  chain K n V1 lam j i x (fun y=>c*f y)=c*chain K n V1 lam j i x f
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,L9 c f j,bu0]
lemma bi3 (i:ℕ) (x:Pos) (c:ℝ):step K n V1 lam i x (fun _=>c)=c:=by
 unfold step;split_ifs <;> first | rfl | exact M6 _
lemma ae3 (c:ℝ):∀ (j i:ℕ) (x:Pos),chain K n V1 lam j i x (fun _=>c)=c
 | 0,_,_=>rfl
 | j+1,i,x=>by simp only [chain,ae3 c j,bi3]
def Closed (K n V1:ℕ) (lam:ℝ) (I:ℕ→ Pos→ Prop):Prop:=∀ i x,I i x →
 (x.st=.run→ ct4 n x.s≤ lv K n→ ∀ z,Ends K n x.s x.ℓ (thr n V1 lam i) z →
  I (i+1) (next n V1 lam i x z)) ∧
 (x.st=.run→ ¬ ct4 n x.s≤ lv K n→ I (i+1) { x with st:=.left })∧(x.st≠ .run→ I (i+1) x)
variable {I:ℕ→ Pos→ Prop} (hI:Closed K n V1 lam I)
include hI
lemma ap9 {i:ℕ} {x:Pos} (hx:I i x) {f g:Pos→ ℝ} (H:∀ y,I (i+1) y→ f y≤ g y) :
  step K n V1 lam i x f≤ step K n V1 lam i x g:=by
 obtain ⟨h1,h2,h3⟩:=hI i x hx
 unfold step
 split_ifs with a b
 ·exact F5 fun z hz=>H _ (h1 a b z hz)
 ·exact H _ (h2 a b)
 ·exact H _ (h3 a)
lemma chain_mono {f g:Pos→ ℝ}:∀ (j i:ℕ) (x:Pos),I i x →
  (∀ y,I (i+j) y→ f y≤ g y)→ chain K n V1 lam j i x f≤ chain K n V1 lam j i x g
 | 0,_,x,hx,H=>H x hx
 | j+1,i,x,hx,H=>ap9 hI hx fun y hy =>
   chain_mono j (i+1) y hy fun w hw=>H w (by rwa [show i+(j+1)=i+1+j by ring])
lemma aq3 {f:ℕ→ Pos→ ℝ}
  (H:∀ i x,I i x→ step K n V1 lam i x (f (i+1))≤ f i x) :
  ∀ (j i:ℕ) (x:Pos),I i x→ chain K n V1 lam j i x (f (i+j))≤ f i x
 | 0,_,_,_=>A12
 | j+1,i,x,hx=>by
   refine (ap9 hI hx fun y hy=>?_).trans (H i x hx)
   have:=aq3 H j (i+1) y hy
   rwa [show i+1+j=i+(j+1) by ring] at this
end Chain
lemma ac9 {K n:ℕ} (hn:1≤ n):(hz K n:ℝ)≤(K+1)*(n:ℝ)^(2/3:ℝ):=by
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast hn) (by norm_num)
 have:=(B17 (show 0≤(K:ℝ)*(n:ℝ)^(2/3:ℝ) by positivity)).le
 unfold hz;linarith
lemma aa3 {n:ℕ} {s:cs8} {h:A8} (hl:h.length≤ s.cs7.card) :
  ct4 n (run s h)=ct4 n s+h.length:=by
 unfold ct4;rw [ct0.E4,A43 hl];ring
lemma Y4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ I8 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y4 n s ℓ t
   simp only [I8];split_ifs <;> linarith
lemma Y7 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,0≤ ab7 n s ℓ z
 | []=>A12
 | b :: t=>by
   have:=Y7 n s ℓ t
   simp only [ab7];split_ifs <;> linarith
lemma Std.V9 {n:ℕ} {s:cs8} (h:Std n s):0≤ ct4 n s:=by
 have:=A47 h.1
 rw [A86,A88] at this
 have:(s.cs7.card:ℝ)≤ n:=by exact_mod_cast this
 unfold ct4;linarith
structure Inv (K n V1:ℕ) (D:ℝ) (i:ℕ) (x:Pos):Prop where
 std:Std n x.s
 bj0:ct4 n x.s≤(5*K+5)*(n:ℝ)^(2/3:ℝ)
 aa2:0≤ x.S1
 bh9:x.S1≤ x.S
 aa5:0≤ x.Z
 A_nonneg:0≤ x.A
 start:x.st=.run→ Start D n x.s x.ℓ
 bal:x.st≠ .sp1→ x.st≠ .sp2→1/2-x.S-x.Z+x.A≤ bl n x.s
 out:x.st=.ad8→ x.S=x.S1
 ph:x.st=.run→ i≤ V1→ x.S=x.S1
 lft:x.st=.left→ lv K n≤ ct4 n x.s
def bk3 (κ D:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ b:Bool),Early κ n s→ Std n s →
 0≤ ld ℓ s→ ld ℓ (run s [b])≤0→ b=!ℓ∧ Start D n (run s [b]) (!ℓ)
lemma Ends.length_le {K n:ℕ} {s:cs8} {ℓ:Bool} {θ:ℝ} {z:A8}
  (h:Ends K n s ℓ θ z):z.length≤ hz K n:=by
 obtain ⟨k,hk,rfl⟩:=h
 rw [← hk];exact (cs9.I7 _ _ _).length_le
lemma ag3 {K n:ℕ} (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {s:cs8} (hs:ct4 n s≤ lv K n):hz K n≤ s.cs7.card:=by
 have h1:=ac9 (K:=K) hn
 have h0:(0:ℝ)≤(n:ℝ)^(2/3:ℝ):=by positivity
 have:(hz K n:ℝ)≤ s.cs7.card:=by
  unfold ct4 lv at hs;nlinarith
 exact_mod_cast this
lemma bt3 {K n:ℕ} {s:cs8} {m:ℝ} (hs:Std n s) (hm:m≤5*K+7)
  (h:ct4 n s≤ m*(n:ℝ)^(2/3:ℝ)):Early (5*K+7) n s :=
 ⟨hs.1,h.trans (A01 hm (by positivity))⟩
lemma bi9 {K n:ℕ} {D:ℝ} (hstd:bo8) (hn:1≤ n)
  (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hst:bk3 (5*K+7) D n)
  {s:cs8} {ℓ:Bool} {θ:ℝ} (hs:Std n s) (hl:0≤ ld ℓ s) (hm:ct4 n s≤ lv K n)
  {z:A8} (hz:Ends K n s ℓ θ z) (hal:¬ ct2 s ℓ z):Start D n (run s z) (!ℓ):=by
 have hlen:=hz.length_le
 have hc:=ag3 hn hbig hm
 obtain ⟨h,hh,hzh⟩:=hz
 cases z with
 | nil =>
  exact absurd (fun t ht hne=>absurd (A72.1 ht) hne) hal
 | cons b t =>
  simp only [A02] at hlen
  have hlive:cs9.live (E3 n s ℓ θ) 0 t:=by
   refine cs9.S7 (k:=h) ?_ ?_ <;> rw [← hzh]
   ·exact A10 _ _
   ·exact fun e=>by simpa using congrArg List.length e
  have halt:ct2 s ℓ t:=by
   by_contra hc
   exact hlive t A06 (A33 _) (Or.inr hc)
  have hld:0≤ ld ℓ (run s t):=by
   rcases eq_or_ne t [] with rfl | hne
   ·exact hl
   ·exact (halt t A06 hne).le
  have hend:ld ℓ (run s (b :: t))≤0:=by
   by_contra hc
   refine hal fun u hu hne=>?_
   rcases A48.1 hu with rfl | hu
   ·exact B09.1 hc
   ·exact halt u hu hne
  have hts:=(hstd n s hs t (by omega)).1
  refine (hst (run s t) ℓ b (bt3 hts (m:=5*K+5) (by linarith) ?_) hts hld hend).2
  rw [aa3 (by omega)]
  have h1:=ac9 (K:=K) hn
  have h2:(t.length:ℝ)≤ TwoBasket.hz K n:=by exact_mod_cast (by omega:t.length≤ _)
  unfold lv at hm;linarith
lemma cj3 {n:ℕ} (hstd:bo8) {s:cs8} (hs:Std n s) {z:A8}
  (hz:z.length≤ s.cs7.card) (ℓ:Bool) :
  bl n s-max (-wv ℓ z) 0/2-I8 n s ℓ z+ab7 n s ℓ z≤ bl n (run s z):=by
 rw [(hstd n s hs z hz).2.2.2 ℓ]
 have:=A07 (-wv ℓ z) 0
 linarith
lemma ca3 {K n V1:ℕ} {lam D:ℝ} (hstd:bo8) (hn:1≤ n)
  (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hst:bk3 (5*K+7) D n) :
  Closed K n V1 lam (Inv K n V1 D):=by
 intro i x hx
 refine ⟨fun hr hm z hz=>?_,fun hr hm=>?_,fun hr=>?_⟩
 ·have hc:=ag3 hn hbig hm
  have hlen:z.length≤ x.s.cs7.card:=hz.length_le.trans hc
  have hw:0≤ max (-wv x.ℓ z) 0:=A03 _ _
  have hb:=hx.bal (by simp [hr]) (by simp [hr])
  have hb':=cj3 hstd hx.std hlen x.ℓ
  have hstart:=hx.start hr
  constructor
  ·exact (hstd n x.s hx.std z hlen).1
  ·have h1:=ac9 (K:=K) hn
   have h2:(z.length:ℝ)≤ TwoBasket.hz K n:=by exact_mod_cast hz.length_le
   simp only [next];rw [aa3 hlen];unfold lv at hm;linarith
  ·have:=hx.aa2
   simp only [next];split_ifs <;> linarith
  ·have:=hx.bh9
   simp only [next];split_ifs <;> linarith
  ·have:=hx.aa5;have:=Y4 n x.s x.ℓ z
   simp only [next];split_ifs <;> linarith
  ·have:=hx.A_nonneg;have:=Y7 n x.s x.ℓ z
   simp only [next];linarith
  ·intro h
   refine bi9 hstd hn hbig hst hx.std hstart.2.1 hm hz fun hal=>?_
   simp only [next,hal,if_true] at h
   split_ifs at h
  ·intro h1 h2
   have hsp:¬ spent n x.s (thr n V1 lam i) z:=by
    intro hsp
    simp only [next,hsp,if_true] at h1 h2
    split_ifs at h1 h2 <;> simp_all
   simp only [next,hsp,if_false];linarith
  ·intro h
   simp only [next] at h ⊢
   split_ifs at h ⊢ with h1 h2 h3 h4
   rw [hx.ph hr (by omega)]
  ·intro _ hi
   simp only [next]
   rw [A09 (by omega),hx.ph hr (by omega)]
  ·intro h
   simp only [next] at h
   split_ifs at h
 ·exact ⟨hx.std,hx.bj0,hx.aa2,hx.bh9,hx.aa5,hx.A_nonneg,
   fun h=>by simp at h,fun _ _=>hx.bal (by simp [hr]) (by simp [hr]),
   fun h=>by simp at h,fun h=>by simp at h,fun _=>(B09.1 hm).le⟩
 ·exact ⟨hx.std,hx.bj0,hx.aa2,hx.bh9,hx.aa5,hx.A_nonneg,
   fun h=>absurd h hr,hx.bal,hx.out,fun h=>absurd h hr,hx.lft⟩
section Bounds
variable {K n V1:ℕ} {lam D:ℝ} {I:ℕ→ Pos→ Prop} (hI:Closed K n V1 lam I)
include hI in
lemma ac7 {g:Pos→ ℝ} {q:ℕ→ ℝ} (hq:∀ i,0≤ q i)
  (H:∀ i x,I i x→ step K n V1 lam i x g≤ q i*g x):∀ (j i:ℕ) (x:Pos),I i x →
   chain K n V1 lam j i x g≤(∏ k∈ Finset.range j,q (i+k))*g x
 | 0,_,_,_=>by simp [chain]
 | j+1,i,x,hx=>by
   have h1:chain K n V1 lam (j+1) i x g ≤
     step K n V1 lam i x fun y=>(∏ k∈ Finset.range j,q (i+1+k))*g y :=
    ap9 hI hx fun y hy=>ac7 hq H j (i+1) y hy
   rw [bu0] at h1
   refine h1.trans ((A00 (H i x hx)
    (Finset.prod_nonneg fun _ _=>hq _)).trans_eq ?_)
   rw [Finset.prod_range_succ',← A93]
   simp only [show ∀ k,i+1+k=i+(k+1) from fun k=>by ring,Nat.add_zero]
include hI in
lemma ao9 {g:Pos→ ℝ} {c:ℕ→ ℝ}
  (H:∀ i x,I i x→ step K n V1 lam i x g≤ g x+c i):∀ (j i:ℕ) (x:Pos),I i x →
   chain K n V1 lam j i x g≤ g x+∑ k∈ Finset.range j,c (i+k)
 | 0,_,_,_=>by simp [chain]
 | j+1,i,x,hx=>by
   have h1:chain K n V1 lam (j+1) i x g ≤
     step K n V1 lam i x fun y=>g y+∑ k∈ Finset.range j,c (i+1+k) :=
    ap9 hI hx fun y hy=>ao9 H j (i+1) y hy
   rw [bt7,bi3] at h1
   have h2:=H i x hx
   rw [A95]
   simp only [show ∀ k,i+1+k=i+(k+1) from fun k=>by ring] at h1
   simp only [Nat.add_zero]
   linarith
lemma ad5 {i:ℕ} {x:Pos} {f:Pos→ ℝ} {c:ℝ}
  (h1:x.st=.run→ ct4 n x.s≤ lv K n →
   vE K n x.s x.ℓ (thr n V1 lam i) (fun z=>f (next n V1 lam i x z))≤ c)
  (h2:x.st=.run→ f { x with st:=.left }≤ c) (h3:x.st≠ .run→ f x≤ c) :
  step K n V1 lam i x f≤ c:=by
 unfold step;split_ifs with a b
 exacts [h1 a b,h2 a,h3 a]
end Bounds
def ab6 (K:ℕ) (C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool) (θ:ℝ),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(n:ℝ)^(-(1/3):ℝ) ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0)≤ C ∧
  vE K n s ℓ θ (fun z=>max (-wv ℓ z) 0^2)≤ C*(n:ℝ)^(1/3:ℝ) ∧
  vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*n
def ZAt (K:ℕ) (C μ:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  vE K n s ℓ (hh n) (fun z=>if spent n s (hh n) z then 1 else Real.exp (μ*I8 n s ℓ z)) ≤
   1+C*μ*(n:ℝ)^(1/12:ℝ)
def NAt (K:ℕ) (lam γ μ:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Std n s→0≤ ld ℓ s→ ld ℓ s≤ n →
  (∀ z,Ends K n s ℓ (-lam*hh n) z→ ¬ spent n s (-lam*hh n) z→ I8 n s ℓ z=0) ∧
  vE K n s ℓ (-lam*hh n) (fun z=>if returns n s ℓ (-lam*hh n) z
    then Real.exp (-μ*ab7 n s ℓ z) else 0)≤1-γ*μ*(n:ℝ)^(1/12:ℝ)
section Moments
variable {K n V1:ℕ} {lam D C:ℝ}
lemma Inv.early {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):Early (5*K+7) n x.s :=
 bt3 hx.std (by linarith) hx.bj0
lemma bg2 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) {s:cs8} {ℓ:Bool} (θ:ℝ)
  (he:Early (5*K+7) n s) (hs:Std n s) (h0:0≤ ld ℓ s) (h1:ld ℓ s≤ n)
  {S:ℝ} (hS:0≤ S) :
  vE K n s ℓ θ (fun z=>(S+max (-wv ℓ z) 0/2+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(S+(n:ℝ)^(1/3:ℝ))^4:=by
 obtain ⟨-,-,m1,m2,m4⟩:=hM s ℓ θ he hs h0 h1
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have e1:(n:ℝ)^(-(1/3):ℝ)=((n:ℝ)^(1/3:ℝ))⁻¹:=A51 hn0.le _
 have e2:(n:ℝ)=((n:ℝ)^(1/3:ℝ))^3:=by
  rw [← A16,← A25 hn0.le];norm_num
 have hb:0<(n:ℝ)^(1/3:ℝ):=by positivity
 rw [e1]
 generalize (n:ℝ)^(1/3:ℝ)=β at *
 set y:=S+β with hy
 have hyb:β≤ y:=by linarith
 have hy0:0 < y:=by linarith
 have key:∀ z,(S+max (-wv ℓ z) 0/2+β)^4 ≤
   y^4+(2*y^3*max (-wv ℓ z) 0+((3/2*y^2+y*β/4)*max (-wv ℓ z) 0^2 +
    (y/β/4+1/16)*wv ℓ z^4)):=by
  intro z
  have hm0:0≤ max (-wv ℓ z) 0:=A03 _ _
  have hm4:max (-wv ℓ z) 0^4≤ wv ℓ z^4:=by
   rcases C02 (-wv ℓ z) 0 with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h]
   ·exact A61 (by ring)
   ·have:0≤ wv ℓ z^4:=by positivity
    simpa using this
  generalize max (-wv ℓ z) 0=m at *
  have h3:m^3≤ β*m^2/2+m^4/β/2:=by
   have:β*m^2/2+m^4/β/2-m^3=m^2*(β-m)^2/(2*β):=by
    field_simp;ring
   have h:0≤ m^2*(β-m)^2/(2*β):=by positivity
   linarith
  have h4:(y/β/4+1/16)*m^4≤(y/β/4+1/16)*wv ℓ z^4 :=
   A00 hm4 (by positivity)
  have h5:y/2*m^3≤ y/2*(β*m^2/2+m^4/β/2) :=
   A00 h3 (by positivity)
  have e:(S+m/2+β)^4=y^4+2*y^3*m+3/2*y^2*m^2+y/2*m^3
    + m^4/16:=by rw [hy];ring
  have e':y/2*(β*m^2/2+m^4/β/2) =
    y*β/4*m^2+y/β/4*m^4:=by field_simp;ring
  rw [e];linarith
 refine (F5 fun z _=>key z).trans ?_
 rw [Q7,M6,Q7,ah2,Q7,ah2,ah2]
 have a1:=A00 m1 (show 0≤2*y^3 by positivity)
 have a2:=A00 m2 (show 0≤3/2*y^2+y*β/4 by positivity)
 have a4:=A00 m4 (show 0≤ y/β/4+1/16 by positivity)
 rw [e2] at a4
 have b1:y^2*β≤ y^3:=by nlinarith [A35 y]
 have b2:y*β^2≤ y^3:=by
  have:β^2≤ y^2:=by gcongr
  nlinarith
 have b3:β^3≤ y^3:=by gcongr
 have c4:(y/β/4+1/16)*(C*β^3)=C*(y*β^2/4+β^3/16):=by
  field_simp
 have tot:2*y^3*C+((3/2*y^2+y*β/4)*(C*β) +
   (y/β/4+1/16)*(C*β^3))≤5*C*y^3:=by
  rw [c4]
  have:=A00 b1 hC.le
  have:=A00 b2 hC.le
  have:=A00 b3 hC.le
  have:0 < C*y^3:=by positivity
  nlinarith
 have fin:5*C*y^3≤5*C*β⁻¹*y^4:=by
  have:y^3≤ β⁻¹*y^4:=by
   rw [C00,A18 hb];nlinarith [B63 hy0 3]
  nlinarith
 linarith
lemma cp6 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>(y.S+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(x.S+(n:ℝ)^(1/3:ℝ))^4:=by
 have hself:(x.S+(n:ℝ)^(1/3:ℝ))^4 ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))*(x.S+(n:ℝ)^(1/3:ℝ))^4 :=
  B05 (by positivity) (by
   have:0≤5*C*(n:ℝ)^(-(1/3):ℝ):=by positivity
   linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 exact bg2 hn hC hM _ hx.early hs h0 h1 (hx.aa2.trans hx.bh9)
lemma cn2 (hn:1≤ n) (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>(y.S1+(n:ℝ)^(1/3:ℝ))^4) ≤
   (if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1) *
    (x.S1+(n:ℝ)^(1/3:ℝ))^4:=by
 have hself:(x.S1+(n:ℝ)^(1/3:ℝ))^4 ≤
   (if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1) *
    (x.S1+(n:ℝ)^(1/3:ℝ))^4 :=
  B05 (by positivity) (by
   have:0≤5*C*(n:ℝ)^(-(1/3):ℝ):=by positivity
   split_ifs <;> linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 by_cases hi:i < V1
 ·simp only [next,hi,if_true]
  exact bg2 hn hC hM _ hx.early hs h0 h1 hx.aa2
 ·simp only [next,hi,if_false,M6,A82,le_refl]
lemma cc1 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>ct4 n y.s)≤ ct4 n x.s+C*(n:ℝ)^(1/3:ℝ):=by
 have h:0≤ C*(n:ℝ)^(1/3:ℝ):=by positivity
 refine ad5 (fun hr hm=>?_) (fun _=>by simpa using h) (fun _=>by simpa using h)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 simp only [next]
 rw [af3 (g:=fun z=>ct4 n x.s+(z.length:ℝ)) fun z hz =>
  aa3 (hz.length_le.trans (ag3 hn hbig hm)),Q7,M6]
 linarith [(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).1]
lemma cl1 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  (hC:0 < C) (hM:ab6 K C n) (μ:ℝ) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>Real.exp (μ*ct4 n y.s)) ≤
   (1+C*(n:ℝ)^(-(1/3):ℝ)*Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))) *
    Real.exp (μ*ct4 n x.s):=by
 have hself:Real.exp (μ*ct4 n x.s)≤(1+C*(n:ℝ)^(-(1/3):ℝ) *
   Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ))))*Real.exp (μ*ct4 n x.s) :=
  B05 (by positivity) (by
   have:0≤ C*(n:ℝ)^(-(1/3):ℝ) *
    Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ))):=by positivity
   linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 set M:ℝ:=(K+1)*(n:ℝ)^(2/3:ℝ) with hMd
 have hM0:0 < M:=by positivity
 have key:∀ z,Ends K n x.s x.ℓ (thr n V1 lam i) z→ Real.exp (μ*ct4 n (run x.s z)) ≤
   Real.exp (μ*ct4 n x.s)*(1+Real.exp (μ*M)/M*z.length):=by
  intro z hz
  rw [aa3 (hz.length_le.trans (ag3 hn hbig hm)),mul_add,A41]
  refine A00 ?_ (A26 _).le
  have hl:(z.length:ℝ)≤ M :=
   (Nat.cast_le.2 hz.length_le).trans (ac9 hn)
  have ht0:0≤(z.length:ℝ)/M:=by positivity
  have ht1:(z.length:ℝ)/M≤1:=(B26 hM0).2 hl
  have:=convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (μ*M))
   (C09.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul,A85,A84,Real.exp_zero,A74] at this
  have e:(z.length:ℝ)/M*(μ*M)=μ*z.length:=by field_simp
  rw [e] at this
  have e':Real.exp (μ*M)/M*z.length=z.length/M*Real.exp (μ*M):=by ring
  rw [e'];linarith
 refine (F5 key).trans ?_
 rw [ah2,Q7,M6,ah2,B29]
 refine A01 ?_ (A26 _).le
 have hL:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).1
 have h2:Real.exp (μ*M)/M*vE K n x.s x.ℓ (thr n V1 lam i) (fun z=>(z.length:ℝ)) ≤
   Real.exp (μ*M)/M*(C*(n:ℝ)^(1/3:ℝ)) :=
  A00 hL (by positivity)
 have h3:(n:ℝ)^(1/3:ℝ)/M≤(n:ℝ)^(-(1/3):ℝ):=by
  rw [A17 hM0,hMd]
  have e:(n:ℝ)^(-(1/3):ℝ)*((K+1)*(n:ℝ)^(2/3:ℝ)) =
    (K+1)*(n:ℝ)^(1/3:ℝ):=by
   rw [mul_left_comm,← A21 hn0];norm_num
  rw [e]
  have:0≤(K:ℝ)*(n:ℝ)^(1/3:ℝ):=by positivity
  linarith
 have h4:=A00 h3 (show 0≤ C*Real.exp (μ*M) by positivity)
 have e5:Real.exp (μ*M)/M*(C*(n:ℝ)^(1/3:ℝ)) =
   C*Real.exp (μ*M)*((n:ℝ)^(1/3:ℝ)/M):=by ring
 rw [e5] at h2;linarith
lemma cp4 {μ:ℝ} (hC:0 < C) (hμ:0≤ μ) (hZ:ZAt K C μ n) {γ μ':ℝ}
  (hN:NAt K lam γ μ' n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>Real.exp (μ*y.Z)) ≤
   (if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)*Real.exp (μ*x.Z):=by
 have hself:Real.exp (μ*x.Z) ≤
   (if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)*Real.exp (μ*x.Z) :=
  B05 (by positivity) (by
   have:0≤ C*μ*(n:ℝ)^(1/12:ℝ):=by positivity
   split_ifs <;> linarith)
 refine ad5 (fun hr hm=>?_) (fun _=>hself) (fun _=>hself)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  rw [af3 (g:=fun z=>Real.exp (μ*x.Z) *
   if spent n x.s (hh n) z then 1 else Real.exp (μ*I8 n x.s x.ℓ z)) fun z _=>?_,ah2,
   A09 hi,ht,B29]
  ·exact A01 (hZ x.s x.ℓ hx.early hs h0 h1) (A26 _).le
  ·simp only [next,ht];split_ifs
   ·simp
   ·rw [← A41];ring_nf
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  rw [af3 (g:=fun _=>Real.exp (μ*x.Z)) fun z hz=>?_,M6,A08 hi,A82]
  simp only [next];split_ifs with h
  ·rfl
  ·rw [ht] at h hz
   rw [(hN x.s x.ℓ hx.early hs h0 h1).1 z hz h,A70]
lemma cq6 {γ μ:ℝ} (hμ:0≤ μ) (hN:NAt K lam γ μ n) (i:ℕ) (x:Pos)
  (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0) ≤
   (if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ)))) *
    (if x.st=.run then Real.exp (-μ*x.A) else 0):=by
 have hself:(0:ℝ)≤(if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ)))) *
    (if x.st=.run then Real.exp (-μ*x.A) else 0):=by
  split_ifs <;> positivity
 refine ad5 (fun hr hm=>?_) (fun _=>by simpa using hself) (fun h=>by simp [h])
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 rw [A09 hr]
 have hst:∀ z,(next n V1 lam i x z).st=.run↔ returns n x.s x.ℓ (thr n V1 lam i) z:=by
  intro z
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   by_cases hi:i < V1 <;> simp [next,returns,spent,a,b,hi]
 simp only [hst]
 by_cases hi:i < V1
 ·rw [A09 hi,A82]
  refine (F5 (g:=fun _=>Real.exp (-μ*x.A)) fun z _=>?_).trans_eq (M6 _)
  split_ifs
  ·refine A60.2 ?_
   have:=A13 hμ (Y7 n x.s x.ℓ z)
   simp only [next];linarith
  ·positivity
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  rw [A08 hi,ht,af3 (g:=fun z=>Real.exp (-μ*x.A) *
   if returns n x.s x.ℓ (-lam*hh n) z then Real.exp (-μ*ab7 n x.s x.ℓ z) else 0)
   fun z _=>?_,ah2,B29]
  ·refine A01 ((hN x.s x.ℓ hx.early hs h0 h1).2.trans ?_)
    (A26 _).le
   linarith [A94 (-(γ*μ*(n:ℝ)^(1/12:ℝ)))]
  ·split_ifs
   ·rw [← A41];simp only [next];ring_nf
   ·simp
lemma cg6 (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.ad8 then 1 else 0) ≤
   (if x.st=.ad8 then 1 else 0) +
    (if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0):=by
 have h:(0:ℝ)≤ if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0:=by
  split_ifs <;> positivity
 refine ad5 (fun hr hm=>?_) (fun hr=>by simpa [hr] using h) (fun _=>by linarith)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have h2:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).2.1
 rw [A08 (by simp [hr]),A84]
 by_cases hi:i < V1
 ·rw [A09 hi]
  refine (F5 fun z _=>?_).trans h2
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp [next,F9,spent,a,b,hi]
 ·rw [A08 hi]
  refine (F5 (g:=fun _=>0) fun z _=>?_).trans_eq (M6 _)
  by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp [next,spent,a,b,hi]
lemma cj9 (hC:0 < C) (hM:ab6 K C n) (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0) ≤
   (if x.st=.ad8∨ x.st=.au6 then 1 else 0)+C*(n:ℝ)^(-(1/3):ℝ):=by
 have h:(0:ℝ)≤ C*(n:ℝ)^(-(1/3):ℝ):=by positivity
 refine ad5 (fun hr hm=>?_) (fun hr=>by simpa [hr] using h) (fun _=>by linarith)
 obtain ⟨hs,h0,h1,-⟩:=hx.start hr
 have h2:=(hM x.s x.ℓ (thr n V1 lam i) hx.early hs h0 h1).2.1
 rw [A08 (by simp [hr]),A84]
 refine (F5 fun z _=>?_).trans h2
 by_cases a:hit n x.s (thr n V1 lam i) z <;> by_cases b:ct2 x.s x.ℓ z <;>
  by_cases hi:i < V1 <;> simp [next,F9,spent,a,b,hi]
end Moments
def bad (κ':ℝ) (n:ℕ) (x:Pos):ℝ :=
 if 2*(n:ℝ)^(2/3:ℝ) < ct4 n x.s∨ κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z
  then 1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) else 0
def af4 (n:ℕ) (lam e:ℝ) (x:Pos):ℝ :=
 match x.st with
 | .run=>tk n x.s
 | .ad8=>tk n x.s
 | .left=>tk n x.s
 | .sp1=>hh n
 | .sp2=>-(lam*hh n+e)
 | .au6=>0
def valA (n V1:ℕ) (lam e g:ℝ) (i:ℕ) (x:Pos):ℝ :=
 match x.st with
 | .run=>tk n x.s+g*(min i V1:ℕ)
 | .left=>tk n x.s
 | .sp2=>g*V1-(lam*hh n+e)
 | .sp1=>0
 | .ad8=>0
 | .au6=>0
def bp3 (K:ℕ) (D κ' C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Start D n s ℓ →
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)≤ net K n s ℓ (hh n) 0) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ net K n s ℓ (hh n) 0
def bt1 (K:ℕ) (D κ' lam C:ℝ) (n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool),
 Early (5*K+7) n s→ Start D n s ℓ →
  let p:=vE K n s ℓ (-lam*hh n) fun z=>if spent n s (-lam*hh n) z then 1 else 0
  (Early 2 n s→ um n s≤ κ'*(n:ℝ)^(1/3:ℝ) →
   c₂/(16*√n)-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
    net K n s ℓ (-lam*hh n) (lam*hh n)) ∧
  -(C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))-C*(n:ℝ)^(-(5/12):ℝ)*p ≤
   net K n s ℓ (-lam*hh n) (lam*hh n)
def bs5 (K n:ℕ):Prop:=∀ (s:cs8) (ℓ:Bool) (θ:ℝ),
 Early (5*K+7) n s→ Std n s →
  vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z))≤ tk n s
section Value
variable {K n V1:ℕ} {lam D C κ':ℝ}
lemma Y5:0 < c₂:=by unfold c₂;positivity
lemma Inv.aa4 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):0≤ x.S :=
 hx.aa2.trans hx.bh9
lemma as6 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x):0≤ bad κ' n x:=by
 have:=hx.aa4;have:=hx.aa5
 unfold bad;split_ifs <;> positivity
lemma bi1 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (h1:x.st≠ .sp1) (h2:x.st≠ .sp2) :
  um n x.s≤ x.S+x.Z:=by
 have:=hx.bal h1 h2
 have:=hx.A_nonneg;have:=hx.aa4;have:=hx.aa5
 exact B38 (by linarith) (by linarith)
lemma ck4 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hm:ct4 n x.s≤ lv K n) {θ:ℝ} {z:A8}
  (hz:Ends K n x.s x.ℓ θ z):bad κ' n x≤ bad κ' n (next n V1 lam i x z):=by
 have h0:=hx.aa4;have h0':=hx.aa5
 have h1:x.S+x.Z≤(next n V1 lam i x z).S+(next n V1 lam i x z).Z:=by
  have:=Y4 n x.s x.ℓ z
  have:0≤ max (-wv x.ℓ z) 0:=A03 _ _
  simp only [next];split_ifs <;> linarith
 have h2:ct4 n x.s≤ ct4 n (next n V1 lam i x z).s:=by
  simp only [next]
  rw [aa3 (hz.length_le.trans (ag3 hn hbig hm))]
  linarith [(A04 z.length:(0:ℝ)≤ _)]
 have h3:0≤(n:ℝ)^(-(1/3):ℝ):=by positivity
 have h4:=A01 h1 h3
 have h5:=A13 (B87 h0 h0') h3
 unfold bad
 split_ifs with a b b
 ·linarith
 ·exact absurd (a.imp (fun h=>h.trans_le h2) fun h=>h.trans_le h1) b
 ·linarith
 ·exact A12
lemma bx6 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.run)
  (h:¬(2*(n:ℝ)^(2/3:ℝ) < ct4 n x.s∨ κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z)) :
  Early 2 n x.s∧ um n x.s≤ κ'*(n:ℝ)^(1/3:ℝ):=by
 push Not at h
 exact ⟨⟨hx.std.1,h.1⟩,(bi1 hx (by simp [hr]) (by simp [hr])).trans h.2⟩
lemma bx3 {i:ℕ} {x:Pos} (hC:0 < C) (hx:Inv K n V1 D i x) (hr:x.st=.run) :
  C/√n*(1+um n x.s*(n:ℝ)^(-(1/3):ℝ)) ≤
   C/√n*(1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)):=by
 have:=bi1 hx (by simp [hr]) (by simp [hr])
 gcongr
lemma cn7 (hC:0 < C) (h:bp3 K D κ' C n) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hr:x.st=.run) :
  c₂/(16*√n)-(C+c₂/16)/√n*bad κ' n x≤ net K n x.s x.ℓ (hh n) 0:=by
 obtain ⟨h1,h2⟩:=h x.s x.ℓ hx.early (hx.start hr)
 unfold bad
 split_ifs with b
 ·have h3:=bx3 hC hx hr
  have h4:0≤(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) :=
   A13 (B87 hx.aa4 hx.aa5) (by positivity)
  have h5:0≤ c₂/(16*√n):=by have:=Y5;positivity
  have e:(C+c₂/16)/√n=C/√n+c₂/(16*√n):=by
   rw [C13,div_div]
  rw [e]
  have:=A13 h5 h4
  linarith
 ·obtain ⟨a1,a2⟩:=bx6 hx hr b
  simpa using h1 a1 a2
lemma co0 (hC:0 < C) (h:bt1 K D κ' lam C n) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) (hr:x.st=.run) :
  -((C+c₂/16)/√n*bad κ' n x)-C*(n:ℝ)^(-(5/12):ℝ) *
   vE K n x.s x.ℓ (-lam*hh n) (fun z=>if spent n x.s (-lam*hh n) z then 1 else 0) ≤
   net K n x.s x.ℓ (-lam*hh n) (lam*hh n):=by
 obtain ⟨h1,h2⟩:=h x.s x.ℓ hx.early (hx.start hr)
 have h5:0≤ c₂/(16*√n):=by have:=Y5;positivity
 unfold bad
 split_ifs with b
 ·have h3:=bx3 hC hx hr
  have h4:0≤(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ) :=
   A13 (B87 hx.aa4 hx.aa5) (by positivity)
  have e:(C+c₂/16)/√n=C/√n+c₂/(16*√n):=by
   rw [C13,div_div]
  rw [e]
  have:=A13 h5 h4
  linarith
 ·obtain ⟨a1,a2⟩:=bx6 hx hr b
  have:=h1 a1 a2
  simp only [A85,neg_zero];linarith
lemma az7 (hS:bs5 K n) {s:cs8} {ℓ:Bool} (θ β:ℝ) (he:Early (5*K+7) n s)
  (hs:Std n s) :
  vE K n s ℓ θ (fun z=>if spent n s θ z then -β else if ct2 s ℓ z then 0
   else tk n (run s z))≤ tk n s-net K n s ℓ θ β:=by
 have h1:=hS s ℓ θ he hs
 have h2:vE K n s ℓ θ (fun z=>if spent n s θ z then ct1 s z else tk n (run s z)) =
   vE K n s ℓ θ (fun z=>if spent n s θ z then -β else if ct2 s ℓ z then 0
   else tk n (run s z))+net K n s ℓ θ β:=by
  unfold net;rw [← Q7]
  refine af3 fun z _=>?_
  split_ifs <;> ring
 linarith
lemma br6 {v:ℕ→ Pos→ ℝ} {c:ℝ} (hc:0≤ c) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) (hv:v (i+1) x≤ v i x) :
  v (i+1) x-c*(i+1:ℕ)*bad κ' n x≤ v i x-c*i*bad κ' n x:=by
 have:=A13 hc (as6 (κ':=κ') hx)
 push_cast;linarith
lemma bp7 (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
  {v:ℕ→ Pos→ ℝ} {c:ℝ} (hc:0≤ c) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hfr:x.st≠ .run→ v (i+1) x≤ v i x)
  (hleft:x.st=.run→ v (i+1) { x with st:=.left }≤ v i x)
  (hrun:x.st=.run→ vE K n x.s x.ℓ (thr n V1 lam i)
   (fun z=>v (i+1) (next n V1 lam i x z))≤ v i x+c*bad κ' n x) :
  step K n V1 lam i x (fun y=>v (i+1) y-c*(i+1:ℕ)*bad κ' n y) ≤
   v i x-c*i*bad κ' n x:=by
 refine ad5 (fun hr hm=>?_) (fun hr=>?_) (fun hr=>br6 hc hx (hfr hr))
 ·refine (F5 (g:=fun z=>v (i+1) (next n V1 lam i x z) +
   -(c*(i+1:ℕ)*bad κ' n x)) fun z hz=>?_).trans ?_
  ·have:=A00 (ck4 (κ':=κ') (lam:=lam) hn hbig hx hm hz)
    (show 0≤ c*(i+1:ℕ) by positivity)
   linarith
  ·rw [Q7,M6]
   have:=hrun hr
   push_cast;linarith
 ·have h1:=hleft hr
  have h2:=A13 hc (as6 (κ':=κ') hx)
  have e:bad κ' n { x with st:=.left }=bad κ' n x:=rfl
  rw [e];push_cast;linarith
variable (hn:1≤ n) (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n)
 (hS:bs5 K n) (hC:0 < C) (h1:bp3 K D κ' C n) (h2:bt1 K D κ' lam C n)
include hS hC h2 in
lemma bg1 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.run) {G:ℝ} :
  vE K n x.s x.ℓ (-lam*hh n) (fun z=>G+if spent n x.s (-lam*hh n) z
   then -(lam*hh n+C*(n:ℝ)^(-(5/12):ℝ)) else if ct2 x.s x.ℓ z then 0
   else tk n (run x.s z))≤ tk n x.s+G+(C+c₂/16)/√n*bad κ' n x:=by
 have a1:=az7 hS (ℓ:=x.ℓ) (-lam*hh n) (lam*hh n) hx.early hx.std
 have a2:=co0 hC h2 hx hr
 have e:∀ z,(if spent n x.s (-lam*hh n) z
   then -(lam*hh n+C*(n:ℝ)^(-(5/12):ℝ)) else if ct2 x.s x.ℓ z then 0
   else tk n (run x.s z))=(if spent n x.s (-lam*hh n) z then -(lam*hh n)
    else if ct2 x.s x.ℓ z then 0 else tk n (run x.s z)) +
    -(C*(n:ℝ)^(-(5/12):ℝ))*(if spent n x.s (-lam*hh n) z then 1 else 0):=by
  intro z;split_ifs <;> ring
 simp only [e]
 rw [Q7,M6,Q7,ah2]
 linarith
include hn hbig hS hC h2 in
lemma cm5 (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y -
    (C+c₂/16)/√n*(i+1:ℕ)*bad κ' n y) ≤
   af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) x-(C+c₂/16)/√n*i*bad κ' n x:=by
 have hc:0≤(C+c₂/16)/√n:=by have:=Y5;positivity
 refine bp7 (v:=fun _ y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y) hn hbig hc hx
  (fun _=>A12) (fun hr=>by simp [af4,hr]) fun hr=>?_
 have ev:af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) x=tk n x.s:=by simp [af4,hr]
 rw [ev]
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  have h3:=A13 hc (as6 (κ':=κ') hx)
  rw [ht]
  refine (F5 fun z _=>?_).trans ((hS x.s x.ℓ (hh n) hx.early hx.std).trans (by linarith))
  by_cases a:spent n x.s (hh n) z
  ·simpa [af4,next,ht,a,hi] using a.2.2
  ·by_cases b:ct2 x.s x.ℓ z <;> simp [af4,next,ht,a,b,hi]
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  have h3:=bg1 hS hC h2 hx hr (G:=0)
  rw [ht]
  refine (F5 fun z _=>?_).trans (h3.trans (by linarith))
  by_cases a:spent n x.s (-lam*hh n) z <;> by_cases b:ct2 x.s x.ℓ z <;>
   simp only [af4,next,ht,a,b,hi,if_true,if_false,A84,le_refl]
include hn hbig hS hC h1 h2 in
lemma co9 (i:ℕ) (x:Pos) (hx:Inv K n V1 D i x) :
  step K n V1 lam i x (fun y=>valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ))
    (c₂/(16*√n)) (i+1) y-(C+c₂/16)/√n*(i+1:ℕ)*bad κ' n y) ≤
   valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) (c₂/(16*√n)) i x -
    (C+c₂/16)/√n*i*bad κ' n x:=by
 have hc:0≤(C+c₂/16)/√n:=by have:=Y5;positivity
 have hg:0≤ c₂/(16*√n):=by have:=Y5;positivity
 generalize hgd:c₂/(16*√n)=g at hg
 refine bp7 (v:=valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) g) hn hbig hc hx
  (fun hr=>?_) (fun hr=>?_) fun hr=>?_
 ·unfold valA;split <;> first | exact A12 | exact absurd ‹_› hr
 ·have:0≤ g*(min i V1:ℕ):=by positivity
  simp only [valA,hr];linarith
 have ev:valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) g i x =
   tk n x.s+g*(min i V1:ℕ):=by simp [valA,hr]
 rw [ev]
 by_cases hi:i < V1
 ·have ht:thr n V1 lam i=hh n:=A09 hi
  have a1:=az7 hS (ℓ:=x.ℓ) (hh n) 0 hx.early hx.std
  have a2:=cn7 hC h1 hx hr
  rw [hgd] at a2
  have hm1:min (i+1) V1=i+1:=by omega
  have hm2:min i V1=i:=by omega
  have hg':0≤ g*((i:ℝ)+1):=by positivity
  rw [ht,hm2]
  refine (F5 (g:=fun z=>g*((i:ℝ)+1)+if spent n x.s (hh n) z then -0
   else if ct2 x.s x.ℓ z then 0 else tk n (run x.s z)) fun z _=>?_).trans ?_
  ·by_cases a:spent n x.s (hh n) z
   ·simpa [valA,next,ht,a,hi] using hg'
   ·by_cases b:ct2 x.s x.ℓ z
    ·simpa [valA,next,ht,a,b,hi] using hg'
    ·simp [valA,next,ht,a,b,hi,B39]
  ·rw [Q7,M6]
   exact (A37 A12 a1).trans (by linarith)
 ·have ht:thr n V1 lam i=-lam*hh n:=A08 hi
  have hm1:min (i+1) V1=V1:=by omega
  have hm2:min i V1=V1:=by omega
  have hg':0≤ g*(V1:ℝ):=by positivity
  rw [ht,hm2]
  refine (F5 fun z _=>?_).trans (bg1 hS hC h2 hx hr (G:=g*(V1:ℝ)))
  by_cases a:spent n x.s (-lam*hh n) z
  ·simp only [valA,next,ht,a,hi,if_true,if_false];linarith
  ·by_cases b:ct2 x.s x.ℓ z
   ·simpa only [valA,next,ht,a,b,hi,if_true,if_false,A70] using hg'
   ·simp only [valA,next,ht,a,b,hi,if_false,hm1];linarith
end Value
def tl (μ m₀ m:ℝ) (x:Pos):ℝ :=
 16/m^3*x.S^4+4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*x.Z)
lemma ch8 {Z μ m₀:ℝ} (hμ:0 < μ) (h:m₀/2≤ Z) :
  2*Z≤4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*Z):=by
 have h1:μ*Z/2≤ Real.exp (μ*Z/2):=by linarith [A94 (μ*Z/2)]
 have h2:Real.exp (μ*Z/2)≤ Real.exp (-(μ*m₀/4))*Real.exp (μ*Z):=by
  rw [← A41]
  refine A60.2 ?_
  have:=A00 h hμ.le
  linarith
 have h3:=A00 (h1.trans h2) (show 0≤4/μ by positivity)
 have e:4/μ*(μ*Z/2)=2*Z:=by field_simp;ring
 rw [e] at h3;linarith
lemma cl5 {x:Pos} {μ m₀ m:ℝ} (hS:0≤ x.S) (hμ:0 < μ) (hm:0 < m)
  (h0:m₀≤ m) (h:m < x.S+x.Z):x.S+x.Z≤ tl μ m₀ m x:=by
 unfold tl
 rcases A52 x.Z x.S with hz | hz
 ·have h1:m≤2*x.S:=by linarith
  have h2:m^3≤(2*x.S)^3:=by gcongr
  have h3:2*x.S≤16/m^3*x.S^4:=by
   rw [A50,A18 (by positivity)]
   have:=A00 h2 (show 0≤2*x.S by positivity)
   linarith [show 2*x.S*(2*x.S)^3=16*x.S^4 by ring]
  have:0≤4/μ*Real.exp (-(μ*m₀/4))*Real.exp (μ*x.Z):=by positivity
  linarith
 ·have h1:=ch8 (Z:=x.Z) (m₀:=m₀) hμ (by linarith)
  have:0≤16/m^3*x.S^4:=by positivity
  linarith
lemma ap8 {μ m₀ m:ℝ} (hμ:0 < μ) (hm:0 < m) (x:Pos):0≤ tl μ m₀ m x:=by
 unfold tl;positivity
def az9 (K:ℕ) (fl:ℝ) (n:ℕ):Prop:=∀ s:cs8,Std n s →
 ct4 n s≤(5*K+5)*(n:ℝ)^(2/3:ℝ) →
  -(fl*(1+um n s*(n:ℝ)^(-(1/3):ℝ)))≤ tk n s
def bt6 (K:ℕ) (lam eh:ℝ) (n:ℕ):Prop:=∀ s:cs8,Early (5*K+7) n s→ Std n s →
 (n:ℝ)^(0.37:ℝ)≤ bl n s→ -(lam*hh n)-eh≤ tk n s
section Final
variable {K n V1:ℕ} {lam D κ' fl eh:ℝ}
lemma av2 (hn:1≤ n):(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/3):ℝ)=1:=by
 rw [← A21 (by exact_mod_cast hn)];norm_num
lemma cr0 (hn:1≤ n) (hκ:0 < κ') {μ:ℝ} (hμ:0 < μ) {i:ℕ} {x:Pos}
  (hx:Inv K n V1 D i x) :
  bad κ' n x≤(1+κ')*(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s +
   (1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) (κ'*(n:ℝ)^(1/3:ℝ)) x:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have hri:0<(n:ℝ)^(-(1/3):ℝ):=by positivity
 have e1:=av2 hn
 have e2:(n:ℝ)^(-(2/3):ℝ)*(n:ℝ)^(2/3:ℝ)=1:=by
  rw [← A21 hn0];norm_num
 have hm:=Std.V9 hx.std
 have hu:0<(n:ℝ)^(-(2/3):ℝ):=by positivity
 have hT:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ (B80 hκ hr) x
 have t1:0≤(1+κ')*(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s:=by positivity
 have t2:0≤(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) (κ'*(n:ℝ)^(1/3:ℝ)) x:=by positivity
 unfold bad
 split_ifs with h
 ·by_cases hy:κ'*(n:ℝ)^(1/3:ℝ) < x.S+x.Z
  ·have h3:=cl5 hx.aa4 hμ (B80 hκ hr) A12 hy
   have h4:1≤1/κ'*(n:ℝ)^(-(1/3):ℝ)*(x.S+x.Z):=by
    have:=A00 hy.le
     (show 0≤1/κ'*(n:ℝ)^(-(1/3):ℝ) by positivity)
    have e:1/κ'*(n:ℝ)^(-(1/3):ℝ)*(κ'*(n:ℝ)^(1/3:ℝ)) =
     (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by field_simp
    rwa [e,e1] at this
   have h5:=A00 h3
    (show 0≤(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) by positivity)
   linarith
  ·have h3:=h.resolve_right hy
   have h4:(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)≤ κ':=by
    have:=A01 (A67.1 hy) hri.le
    rwa [A93,e1,A74] at this
   have h5:1≤(n:ℝ)^(-(2/3):ℝ)*ct4 n x.s:=by
    have:=A00 h3.le hu.le
    linarith
   have h6:=A00 h5 (show 0≤1+κ' by positivity)
   linarith
 ·linarith
lemma bk4 (hF:az9 K fl n) (hfl:0≤ fl) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (h1:x.st≠ .sp1) (h2:x.st≠ .sp2) :
  -(fl*(1+(x.S+x.Z)*(n:ℝ)^(-(1/3):ℝ)))≤ tk n x.s:=by
 refine A19 (neg_le_neg ?_) (hF x.s hx.std hx.bj0)
 have:=bi1 hx h1 h2
 gcongr
lemma br7 {x:Pos} {μ m₀ b w ri:ℝ} (hS:0≤ x.S) (hμ:0 < μ) (hb:0 < b)
  (h0:m₀≤ b) (hri:0≤ ri) (hbr:1≤ b*ri) (hw0:0≤ w)
  (hw:x.S+x.Z≤ b→1≤ w) :
  1+(x.S+x.Z)*ri≤(1+b*ri)*w+2*ri*tl μ m₀ b x:=by
 have hT:=ap8 (m₀:=m₀) hμ hb x
 have t2:0≤2*ri*tl μ m₀ b x:=by positivity
 rcases C15 (x.S+x.Z) b with h | h
 ·have h1:=A01 h hri
  have h2:=A00 (hw h) (show 0≤1+b*ri by linarith)
  linarith
 ·have h1:=A01 h.le hri
  have h2:=A00 (cl5 hS hμ hb h0 h) hri
  have h3:0≤(1+b*ri)*w:=A13 (by linarith) hw0
  linarith
def er (K n:ℕ) (κ' fl μ μA μT:ℝ) (x:Pos):ℝ :=
 fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ)) *
   Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ))) *
   (if x.st=.run then Real.exp (-μA*x.A) else 0) +
  (fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))*Real.exp (-(μT*lv K n)) *
   Real.exp (μT*ct4 n x.s) +
  fl*(2*(n:ℝ)^(-(1/3):ℝ)) *
   tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x)
variable {μ μA μT:ℝ} (hn:1≤ n) (hfl:0≤ fl) (hμ:0 < μ) (hμA:0≤ μA) (hμT:0≤ μT)
 (hb:κ'*(n:ℝ)^(1/3:ℝ)≤(n:ℝ)^(0.37:ℝ)) (hF:az9 K fl n)
 (hH:bt6 K lam eh n)
include hn hfl hμ in
lemma av7 (x:Pos):0≤ er K n κ' fl μ μA μT x:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ
  (show 0<(n:ℝ)^(0.37:ℝ) by positivity) x
 unfold er;split_ifs <;> positivity
lemma bri (hn:1≤ n):1≤(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ):=by
 rw [← A21 (by exact_mod_cast hn)]
 exact A49 (by exact_mod_cast hn) (by norm_num)
include hn hfl hμ hμT hb hF in
lemma bw5 {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x) (hr:x.st=.left) :
  -er K n κ' fl μ μA μT x≤ tk n x.s:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have h1:=bk4 hF hfl hx (by simp [hr]) (by simp [hr])
 have h2:=br7 (w:=Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s))
  hx.aa4 hμ (show 0<(n:ℝ)^(0.37:ℝ) by positivity) hb
  (show 0≤(n:ℝ)^(-(1/3):ℝ) by positivity) (bri hn) (by positivity) (fun _=>by
   rw [← A41]
   refine B55 ?_
   have:=A00 (hx.lft hr) hμT
   linarith)
 have h3:=A00 h2 hfl
 unfold er
 simp only [hr,reduceCtorEq,if_false,A85,A84]
 linarith
include hn hfl hμ hμA hb hF hH in
lemma cd0 (heh:0≤ eh) (hlam:0≤ lam) {i:ℕ} {x:Pos} (hx:Inv K n V1 D i x)
  (hr:x.st=.run):-(lam*hh n)-eh-er K n κ' fl μ μA μT x≤ tk n x.s:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 by_cases hbl:(n:ℝ)^(0.37:ℝ)≤ bl n x.s
 ·linarith [hH x.s hx.early hx.std hbl]
 ·have h1:=bk4 hF hfl hx (by simp [hr]) (by simp [hr])
  have h2:=br7 (w:=Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*Real.exp (-μA*x.A))
   hx.aa4 hμ (show 0<(n:ℝ)^(0.37:ℝ) by positivity) hb
   (show 0≤(n:ℝ)^(-(1/3):ℝ) by positivity) (bri hn) (by positivity) (fun hy=>by
    rw [← A41]
    refine B55 ?_
    have h3:=hx.bal (by simp [hr]) (by simp [hr])
    have:=A00
     (show x.A≤2*(n:ℝ)^(0.37:ℝ) by linarith [B09.1 hbl]) hμA
    linarith)
  have h3:=A00 h2 hfl
  have h4:0≤ fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ)) *
   Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by positivity
  unfold er
  simp only [hr,if_true]
  linarith
include hn hfl hμ hμA hμT hb hF hH in
lemma co3 (heh:0≤ eh) (hlam:0≤ lam) {e:ℝ} (he:0≤ e) (hκ:0 < κ') {i:ℕ}
  {x:Pos} (hx:Inv K n V1 D i x) :
  hh n*(if x.st=.sp1 then 1 else 0)≤ af4 n lam e x+((lam*hh n+eh+e) +
   (er K n κ' fl μ μA μT x+(fl*(2+κ')*(if x.st=.ad8 then 1 else 0) +
    (fl*(n:ℝ)^(-(4/3):ℝ)*x.S1^4+fl*(n:ℝ)^(-(1/3):ℝ) *
     tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x)))):=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 have hT:=ap8 (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ
  (show 0<(n:ℝ)^(0.37:ℝ) by positivity) x
 have t1:0≤ fl*(n:ℝ)^(-(4/3):ℝ)*x.S1^4:=by positivity
 have t2:0≤ fl*(n:ℝ)^(-(1/3):ℝ) *
  tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by positivity
 rcases hst:x.st with _ | _ | _ | _ | _ | _ <;>
  simp only [af4,hst,reduceCtorEq,if_true,if_false,A85,A74,A84]
 ·linarith [cd0 (μT:=μT) hn hfl hμ hμA hb hF hH heh hlam hx hst]
 ·linarith
 ·linarith
 ·have h1:=bk4 hF hfl hx (by simp [hst]) (by simp [hst])
  have hri:0≤(n:ℝ)^(-(1/3):ℝ):=by positivity
  have e1:=av2 hn
  have e4:(n:ℝ)^(-(4/3):ℝ)=((n:ℝ)^(-(1/3):ℝ))^4:=by
   rw [← A16,← A25 hn0.le];norm_num
  rw [hx.out hst] at h1
  have a1:x.S1*(n:ℝ)^(-(1/3):ℝ)≤1+(n:ℝ)^(-(4/3):ℝ)*x.S1^4:=by
   rw [e4,← B43,B29]
   have:0≤(n:ℝ)^(-(1/3):ℝ)*x.S1:=A13 hri hx.aa2
   generalize (n:ℝ)^(-(1/3):ℝ)*x.S1=u at *
   nlinarith [A35 (u^2-1/2),A35 (u-1/2)]
  have a2:x.Z*(n:ℝ)^(-(1/3):ℝ)≤ κ'+(n:ℝ)^(-(1/3):ℝ) *
    tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by
   rcases A52 x.Z (κ'*(n:ℝ)^(1/3:ℝ)) with h | h
   ·have h3:=A01 h hri
    rw [A93,e1,A74] at h3
    have:0≤(n:ℝ)^(-(1/3):ℝ) *
     tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by positivity
    linarith
   ·have h3:x.Z≤ tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)) x:=by
     have h0:0≤ κ'*(n:ℝ)^(1/3:ℝ):=by positivity
     have:=ch8 (Z:=x.Z) (m₀:=κ'*(n:ℝ)^(1/3:ℝ)) hμ (by linarith)
     have:0≤16/((n:ℝ)^(0.37:ℝ))^3*x.S^4:=by positivity
     have:=hx.aa5
     unfold tl;linarith
    have:=A01 h3 hri
    linarith
  have a3:=A00 (A37 a1 a2) hfl
  linarith
 ·linarith
 ·linarith [bw5 (μA:=μA) hn hfl hμ hμT hb hF hx hst]
include hn hfl hμ hμA hμT hb hF hH in
lemma cn1 (heh:0≤ eh) (hlam:0≤ lam) {e g:ℝ} (he:0≤ e) (hg:0≤ g) {i:ℕ}
  (hi:V1≤ i) {x:Pos} (hx:Inv K n V1 D i x) :
  g*V1≤ valA n V1 lam e g i x+((lam*hh n+eh+e) +
   (er K n κ' fl μ μA μT x+(g*V1*(if x.st=.sp1 then 1 else 0) +
    (g*V1*(if x.st=.ad8∨ x.st=.au6 then 1 else 0) +
     g*V1*Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s))))):=by
 have hE:=av7 (K:=K) (κ':=κ') (μA:=μA) (μT:=μT) hn hfl hμ x
 have hh0:0≤ lam*hh n:=A13 hlam (by unfold hh;positivity)
 have hgV:0≤ g*V1:=by positivity
 have t1:0≤ g*V1*Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by positivity
 rcases hst:x.st with _ | _ | _ | _ | _ | _ <;>
  simp only [valA,hst,reduceCtorEq,if_true,if_false,A85,A74,A84,or_true,
   or_false]
 ·rw [min_eq_right hi]
  linarith [cd0 (μT:=μT) hn hfl hμ hμA hb hF hH heh hlam hx hst]
 ·linarith
 ·linarith
 ·linarith
 ·linarith
 ·have h1:1≤ Real.exp (-(μT*lv K n))*Real.exp (μT*ct4 n x.s):=by
   rw [← A41]
   refine B55 ?_
   have:=A00 (hx.lft hst) hμT
   linarith
  have:=A00 h1 hgV
  linarith [bw5 (μA:=μA) hn hfl hμ hμT hb hF hx hst]
end Final
section Means
variable {K n V1 V2:ℕ} {lam D κ' fl eh C μ μA μT:ℝ}
lemma cb9 {y:ℝ} (hy:0≤ y) (V:ℕ) (h:V*y≤1):(1+y)^V-1≤2*(V*y):=by
 have h0:0≤ V*y:=by positivity
 have h1:(1+y)^V≤ Real.exp (V*y):=by
  rw [B30]
  exact A73 (by linarith) (by linarith [A94 y]) V
 have h2:=B68 (x:=V*y) (by rwa [A34 h0])
 rw [A34 h0] at h2
 linarith [A30 (Real.exp (V*y)-1)]
lemma at3 (a b:ℝ) :
  ∏ k∈ Finset.range (V1+V2),(if 0+k < V1 then a else b)=a^V1*b^V2:=by
 rw [Finset.prod_range_add]
 congr 1
 ·rw [Finset.prod_congr rfl (g:=fun _=>a) fun k hk=>?_,B75,
   A64]
  rw [A09];simpa using hk
 ·rw [Finset.prod_congr rfl (g:=fun _=>b) fun k hk=>?_,B75,
   A64]
  rw [A08];omega
lemma ch5 (a:ℝ) :
  ∑ k∈ Finset.range (V1+V2),(if 0+k < V1 then a else 0)=V1*a:=by
 rw [Finset.sum_range_add]
 have h1:∑ k∈ Finset.range V1,(if 0+k < V1 then a else 0)=V1*a:=by
  rw [A42 rfl (g:=fun _=>a) fun k hk=>?_]
  ·simp
  ·rw [A09];simpa using hk
 have h2:∑ k∈ Finset.range V2,(if 0+(V1+k) < V1 then a else 0)=0 :=
  B04 fun k _=>by rw [A08];omega
 rw [h1,h2,A70]
lemma bx2 {f:Pos→ ℝ} {V:ℕ} {x₀:Pos} (hn:1≤ n) (hC:0 < C)
  (hI:Closed K n V1 lam (Inv K n V1 D)) (h₀:Inv K n V1 D 0 x₀)
  (hf:∀ i x,Inv K n V1 D i x→0≤ f x) (hV:V*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1)
  (h:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>(f y+(n:ℝ)^(1/3:ℝ))^4) ≤
   (1+5*C*(n:ℝ)^(-(1/3):ℝ))^V*((n:ℝ)^(1/3:ℝ))^4) :
  chain K n V1 lam (V1+V2) 0 x₀ (fun y=>f y^4)≤10*C*V*n:=by
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have h1:=chain_mono hI (f:=fun y=>f y^4+((n:ℝ)^(1/3:ℝ))^4)
  (g:=fun y=>(f y+(n:ℝ)^(1/3:ℝ))^4) (V1+V2) 0 x₀ h₀ fun y hy=>by
   have h0:=hf _ y hy
   have:(f y+(n:ℝ)^(1/3:ℝ))^4=f y^4+((n:ℝ)^(1/3:ℝ))^4 +
    (4*f y^3*(n:ℝ)^(1/3:ℝ)+6*f y^2*((n:ℝ)^(1/3:ℝ))^2 +
     4*f y*((n:ℝ)^(1/3:ℝ))^3):=by ring
   have h2:0≤4*f y^3*(n:ℝ)^(1/3:ℝ)+6*f y^2 *
    ((n:ℝ)^(1/3:ℝ))^2+4*f y*((n:ℝ)^(1/3:ℝ))^3:=by positivity
   linarith
 rw [L6,ae3] at h1
 have h2:=A01
  (cb9 (y:=5*C*(n:ℝ)^(-(1/3):ℝ)) (by positivity) V hV)
  (show 0≤((n:ℝ)^(1/3:ℝ))^4 by positivity)
 have e:(n:ℝ)^(-(1/3):ℝ)*((n:ℝ)^(1/3:ℝ))^4=n:=by
  rw [← A16,← A25 hn0.le,← A21 hn0];norm_num
 have e2:2*(V*(5*C*(n:ℝ)^(-(1/3):ℝ)))*((n:ℝ)^(1/3:ℝ))^4 =
   10*C*V*n:=by
  calc _=10*C*V*((n:ℝ)^(-(1/3):ℝ)*((n:ℝ)^(1/3:ℝ))^4):=by ring
   _=_:=by rw [e]
 rw [e2] at h2
 linarith
lemma bx1 {x₀:Pos} {j:ℕ} {m₀ m s z:ℝ} (hm:0 < m)
  (hS:chain K n V1 lam j 0 x₀ (fun y=>y.S^4)≤ s)
  (hZ:4/μ*Real.exp (-(μ*m₀/4)) *
   chain K n V1 lam j 0 x₀ (fun y=>Real.exp (μ*y.Z))≤ z) :
  chain K n V1 lam j 0 x₀ (fun y=>tl μ m₀ m y)≤16/m^3*s+z:=by
 unfold tl
 rw [L6,L9,L9]
 exact A37 (A00 hS (by positivity)) hZ
lemma cb2 {x₀:Pos} {a l s s1 z t o1 o c e g tk₀:ℝ} (hn:1≤ n) (hfl:0≤ fl)
  (hμ:0 < μ) (hμA:0≤ μA) (hμT:0≤ μT) (hlam:0≤ lam) (heh:0≤ eh) (he:0≤ e)
  (hg:0≤ g) (hc:0≤ c) (hκ:0 < κ')
  (hb:κ'*(n:ℝ)^(1/3:ℝ)≤(n:ℝ)^(0.37:ℝ)) (hF:az9 K fl n)
  (hH:bt6 K lam eh n)
  (hI:Closed K n V1 lam (Inv K n V1 D)) (h₀:Inv K n V1 D 0 x₀)
  (hB:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>af4 n lam e y -
   c*(0+(V1+V2):ℕ)*bad κ' n y)≤ tk₀)
  (hA:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>valA n V1 lam e g (0+(V1+V2)) y -
   c*(0+(V1+V2):ℕ)*bad κ' n y)≤ tk₀)
  (ma:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>if y.st=.run then Real.exp (-μA*y.A) else 0)≤ a)
  (ml:Real.exp (-(μT*lv K n))*chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>Real.exp (μT*ct4 n y.s))≤ l)
  (ms:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>y.S^4)≤ s)
  (ms1:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>y.S1^4)≤ s1)
  (mz:4/μ*Real.exp (-(μ*(κ'*(n:ℝ)^(1/3:ℝ))/4)) *
   chain K n V1 lam (V1+V2) 0 x₀ (fun y=>Real.exp (μ*y.Z))≤ z)
  (mt:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>ct4 n y.s)≤ t)
  (mo1:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>if y.st=.ad8 then 1 else 0)≤ o1)
  (mo:chain K n V1 lam (V1+V2) 0 x₀
   (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0)≤ o) :
  let BD:=(1+κ')*(n:ℝ)^(-(2/3):ℝ)*t+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
   (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+z)
  let q:=fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))
  let tb:=16/((n:ℝ)^(0.37:ℝ))^3*s+z
  let Err:=c*(V1+V2:ℕ)*BD+((lam*hh n+eh+e) +
   (q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb)))
  ∃ p1:ℝ,hh n*p1≤ tk₀+Err+(fl*(2+κ')*o1 +
    (fl*(n:ℝ)^(-(4/3):ℝ)*s1+fl*(n:ℝ)^(-(1/3):ℝ)*tb)) ∧
   g*V1≤ tk₀+Err+(g*V1*p1+(g*V1*o+g*V1*l)):=by
 intro BD q tb Err
 have hn0:(0:ℝ) < n:=by exact_mod_cast hn
 have hr:0<(n:ℝ)^(1/3:ℝ):=by positivity
 have hb0:0<(n:ℝ)^(0.37:ℝ):=by positivity
 have hq:0≤ q:=by positivity
 have hgV:0≤ g*V1:=by positivity
 have mtb:=bx1 hb0 ms mz
 have mtk:=bx1 (B80 hκ hr) ms mz
 have mbad:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>bad κ' n y)≤ BD:=by
  refine (chain_mono hI _ 0 x₀ h₀ fun y hy=>cr0 hn hκ hμ hy).trans ?_
  rw [L6,L9,L9]
  exact A37 (A00 mt (by positivity))
   (A00 mtk (by positivity))
 have mer:chain K n V1 lam (V1+V2) 0 x₀ (fun y=>er K n κ' fl μ μA μT y) ≤
   q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb):=by
  unfold er
  rw [L6,L6,L9,L9,L9]
  have h1:=A00 ma hq
  have h2:=A00 ml hq
  have h3:=A00 mtb
   (show 0≤ fl*(2*(n:ℝ)^(-(1/3):ℝ)) by positivity)
  rw [← A93] at h1 h2
  exact A37 h1 (A37 h2 h3)
 have hcV:0≤ c*(V1+V2:ℕ):=by positivity
 have mcb:=A00 mbad hcV
 simp only [B61,Nat.zero_add] at hA hB
 have eneg:∀ y,-(c*(V1+V2:ℕ)*bad κ' n y)=-(c*(V1+V2:ℕ))*bad κ' n y :=
  fun y=>by ring
 simp only [eneg] at hA hB
 rw [L6,L9] at hA hB
 have mer':chain K n V1 lam (V1+V2) 0 x₀ (er K n κ' fl μ μA μT) ≤
   q*a+(q*l+fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb):=mer
 have mcb':c*(V1+V2:ℕ)*chain K n V1 lam (V1+V2) 0 x₀ (bad κ' n) ≤
   c*(V1+V2:ℕ)*BD:=mcb
 have mtb':chain K n V1 lam (V1+V2) 0 x₀
   (tl μ (κ'*(n:ℝ)^(1/3:ℝ)) ((n:ℝ)^(0.37:ℝ)))≤ tb:=mtb
 refine ⟨chain K n V1 lam (V1+V2) 0 x₀ (fun y=>if y.st=.sp1 then 1 else 0),?_,?_⟩
 ·have h1:=chain_mono hI (V1+V2) 0 x₀ h₀ fun y hy =>
   co3 (μ:=μ) (μA:=μA) (μT:=μT) hn hfl hμ hμA hμT hb hF hH heh hlam he hκ hy
  rw [L9,L6,L6,ae3,L6,L6,L9,L6,
   L9,L9] at h1
  have h2:=A00 mo1 (show 0≤ fl*(2+κ') by positivity)
  have h3:=A00 ms1 (show 0≤ fl*(n:ℝ)^(-(4/3):ℝ) by positivity)
  have h4:=A00 mtb' (show 0≤ fl*(n:ℝ)^(-(1/3):ℝ) by positivity)
  simp only [Err]
  linarith
 ·have h1:=chain_mono hI (V1+V2) 0 x₀ h₀ fun y hy =>
   cn1 (μ:=μ) (μA:=μA) (μT:=μT) hn hfl hμ hμA hμT hb hF hH heh hlam he hg
    (show V1≤0+(V1+V2) by omega) hy
  rw [ae3,L6,L6,ae3,L6,L6,L9,L6,
   L9,L9] at h1
  have h2:=A00 mo hgV
  have h3:=A00 ml hgV
  rw [← A93] at h3
  simp only [Nat.zero_add] at h1
  simp only [Err]
  linarith
end Means
section Opening
variable {K n V1 V2:ℕ} {lam D C:ℝ}
def x₀ (n:ℕ):Pos:=⟨ct5 n,true,0,0,0,0,.run⟩
lemma cn9 (hn:3≤ n):mid n∈ Finset.Icc 1 n:=A38.2 (by unfold mid;omega)
lemma aw0 (hn:3≤ n):(ct5 n).cs7.card=n-1:=by
 simp only [ct5];rw [A24 (cn9 hn),A86];omega
lemma am4 (hn:3≤ n):ct4 n (ct5 n)=1:=by
 unfold ct4;rw [aw0 hn,A43 (by omega)];simp
lemma bj3:qn n (ct5 n)=n-mid n:=by
 unfold qn
 have:(ct5 n).cs7.filter (mid n < ·)=Finset.Ioc (mid n) n:=by
  ext i;simp only [ct5,A11,A87,A38,C01]
  unfold mid;omega
 rw [this,Nat.card_Ioc]
lemma P7 (hn:3≤ n) (hD:0 < D):Inv K n V1 D 0 (x₀ n):=by
 have hstd:Std n (ct5 n):=⟨B54 _ _,B51 _ _⟩
 have hld:ld true (ct5 n)=mid n:=by simp [ld,sg,cs8.lead,ct5]
 have hmn:(mid n:ℝ)≤ n:=by exact_mod_cast (by unfold mid;omega:mid n≤ n)
 have h1:(1:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
  A49 (by exact_mod_cast (by omega:1≤ n)) (by norm_num)
 refine ⟨hstd,?_,A12,A12,A12,A12,fun _=>⟨hstd,?_,?_,?_⟩,fun _ _=>?_,
  fun _=>rfl,fun _ _=>rfl,fun h=>by simp [x₀] at h⟩
 ·show ct4 n (ct5 n)≤ _
  rw [am4 hn]
  have:(0:ℝ)≤ K:=A04 K
  nlinarith
 ·show 0≤ ld true (ct5 n)
  rw [hld];positivity
 ·show ld true (ct5 n)≤ _
  rw [hld];exact hmn
 ·show ld true (ct5 n)≤ _
  rw [hld];have:0≤ D*(n:ℝ)^(2/3:ℝ):=by positivity
  linarith
 ·show 1/2-(0:ℝ)-0+0≤ bl n (ct5 n)
  unfold bl
  rw [bj3,aw0 hn,A43 (by omega),
   A43 (by unfold mid;omega)]
  have:(n:ℝ)+2≤2*mid n:=by exact_mod_cast (by unfold mid;omega:n+2≤2*mid n)
  push_cast;linarith
variable (hn:3≤ n) (hD:0 < D) (hI:Closed K n V1 lam (Inv K n V1 D)) (hC:0 < C)
include hn hD hI hC in
lemma cp7 (hM:ab6 K C n)
  (hV:(V1+V2:ℕ)*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>y.S^4)≤10*C*(V1+V2:ℕ)*n:=by
 have h:=ac7 hI (g:=fun y=>(y.S+(n:ℝ)^(1/3:ℝ))^4)
  (q:=fun _=>1+5*C*(n:ℝ)^(-(1/3):ℝ)) (fun _=>by positivity)
  (fun i x hx=>cp6 (by omega) hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B75,A64] at h
 refine bx2 (by omega) hC hI (P7 hn hD) (fun i x hx=>hx.aa4) hV ?_
 simpa [x₀] using h
include hn hD hI hC in
lemma cp0 (hM:ab6 K C n)
  (hV:(V1:ℝ)*(5*C*(n:ℝ)^(-(1/3):ℝ))≤1) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>y.S1^4)≤10*C*V1*n:=by
 have h:=ac7 hI (g:=fun y=>(y.S1+(n:ℝ)^(1/3:ℝ))^4)
  (q:=fun i=>if i < V1 then 1+5*C*(n:ℝ)^(-(1/3):ℝ) else 1)
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cn2 (by omega) hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A74] at h
 refine bx2 (by omega) hC hI (P7 hn hD) (fun i x hx=>hx.aa2) hV ?_
 simpa [x₀] using h
include hn hD hI hC in
lemma cc7 (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>ct4 n y.s) ≤
   1+(V1+V2:ℕ)*(C*(n:ℝ)^(1/3:ℝ)):=by
 have h:=ao9 hI (g:=fun y=>ct4 n y.s) (c:=fun _=>C*(n:ℝ)^(1/3:ℝ))
  (fun i x hx=>cc1 (by omega) hbig hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B00,A64,B32] at h
 rwa [show ct4 n (x₀ n).s=1 from am4 hn] at h
include hn hD hI hC in
lemma cf7 (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>if y.st=.ad8 then 1 else 0) ≤
   V1*(C*(n:ℝ)^(-(1/3):ℝ)):=by
 have h:=ao9 hI (g:=fun y=>if y.st=.ad8 then 1 else 0)
  (c:=fun i=>if i < V1 then C*(n:ℝ)^(-(1/3):ℝ) else 0)
  (fun i x hx=>cg6 hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [ch5] at h
 simpa [x₀] using h
include hn hD hI hC in
lemma cj6 (hM:ab6 K C n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0) ≤
   (V1+V2:ℕ)*(C*(n:ℝ)^(-(1/3):ℝ)):=by
 have h:=ao9 hI (g:=fun y=>if y.st=.ad8∨ y.st=.au6 then 1 else 0)
  (c:=fun _=>C*(n:ℝ)^(-(1/3):ℝ))
  (fun i x hx=>cj9 hC hM i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B00,A64,B32] at h
 simpa [x₀] using h
lemma bf7 {y:ℝ} (hy:0≤ y) (V:ℕ):(1+y)^V≤ Real.exp (V*y):=by
 rw [B30]
 exact A73 (by linarith) (by linarith [A94 y]) V
include hn hD hI hC in
lemma ck6 (hbig:(5*K+7)*(n:ℝ)^(2/3:ℝ)≤ n) (hM:ab6 K C n) (μ:ℝ) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*ct4 n y.s)) ≤
   Real.exp ((V1+V2:ℕ)*(C*(n:ℝ)^(-(1/3):ℝ) *
    Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))))*Real.exp μ:=by
 have h:=ac7 hI (g:=fun y=>Real.exp (μ*ct4 n y.s))
  (q:=fun _=>1+C*(n:ℝ)^(-(1/3):ℝ) *
   Real.exp (μ*((K+1)*(n:ℝ)^(2/3:ℝ)))) (fun _=>by positivity)
  (fun i x hx=>cl1 (by omega) hbig hC hM μ i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [B75,A64,show ct4 n (x₀ n).s=1 from am4 hn,
  A74] at h
 exact h.trans (A01 (bf7 (by positivity) _) (A26 _).le)
include hn hD hI hC in
lemma bi2 {μ γ μ':ℝ} (hμ:0≤ μ) (hZ:ZAt K C μ n) (hN:NAt K lam γ μ' n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*y.Z)) ≤
   Real.exp (V1*(C*μ*(n:ℝ)^(1/12:ℝ))):=by
 have h:=ac7 hI (g:=fun y=>Real.exp (μ*y.Z))
  (q:=fun i=>if i < V1 then 1+C*μ*(n:ℝ)^(1/12:ℝ) else 1)
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cp4 hC hμ hZ hN i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A74] at h
 refine (h.trans_eq ?_).trans (bf7 (by positivity) _)
 simp [x₀]
include hn hD hI in
lemma cq7 {μ γ:ℝ} (hμ:0≤ μ) (hN:NAt K lam γ μ n) :
  chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0) ≤
   Real.exp (V2*-(γ*μ*(n:ℝ)^(1/12:ℝ))):=by
 have h:=ac7 hI (g:=fun y=>if y.st=.run then Real.exp (-μ*y.A) else 0)
  (q:=fun i=>if i < V1 then 1 else Real.exp (-(γ*μ*(n:ℝ)^(1/12:ℝ))))
  (fun _=>by split_ifs <;> positivity)
  (fun i x hx=>cq6 hμ hN i x hx) (V1+V2) 0 (x₀ n) (P7 hn hD)
 rw [at3,one_pow,A82,← B30] at h
 simpa [x₀] using h
end Opening
open Filter in
lemma Q5 {p q:ℝ} (h:p < q) (C:ℝ) {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^p≤ ε*(n:ℝ)^q:=by
 have h1:Tendsto (fun n:ℕ=>C*(n:ℝ)^(-(q-p))) atTop (nhds (C*0)) :=
  ((tendsto_rpow_neg_atTop (by linarith:0 < q-p)).comp
   A55).const_mul C
 rw [A85] at h1
 filter_upwards [h1.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn h0
 have hn0:(0:ℝ) < n:=by exact_mod_cast h0
 have e:(n:ℝ)^p=(n:ℝ)^(-(q-p))*(n:ℝ)^q:=by
  rw [← A21 hn0];ring_nf
 rw [e,← A93]
 exact A01 hn.le (by positivity)
open Filter in
lemma cd6 (C p:ℝ) {c s ε:ℝ} (hc:0 < c) (hs:0 < s) (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^p*Real.exp (-(c*(n:ℝ)^s))≤ ε:=by
 have h1:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/s) c hc).comp
  ((B02 hs).comp A55)).const_mul C
 rw [A85] at h1
 filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn
 simp only [Function.comp] at hn
 rw [← A25 (A04 n),mul_div_cancel₀ _ hs.ne',← A93,neg_mul] at hn
 exact hn.le
lemma rp {x:ℝ} (hx:0 < x) {a b c:ℝ} (h:a+b=c):x^a*x^b=x^c:=by
 rw [← A21 hx,h]
open Filter in
lemma ce1 {Cf cs C Cb κ' Cl Ch Ce ε:ℝ} (hCf:0≤ Cf) (hcs:0≤ cs) (hC:0≤ C)
    (hCb:0≤ Cb) (hκ:0 < κ') (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,∀ V:ℝ,0≤ V→ V≤ cs*(n:ℝ)^(43/150:ℝ) →
      let s:=10*C*V*n
      let tb:=16/((n:ℝ)^(0.37:ℝ))^3*s+1
      let fl:=Cf*(n:ℝ)^(-(1/6):ℝ)
      let q:=fl*(1+(n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))
      Cb/√n*V*((1+κ')*(n:ℝ)^(-(2/3):ℝ)*(1+V*(C*(n:ℝ)^(1/3:ℝ))) +
        (1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
          (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1)) +
        (Ch*(n:ℝ)^(-0.253:ℝ)+Ce*(n:ℝ)^(-(5/12):ℝ) +
        (q*(n:ℝ)^(-1:ℝ)+(q*(Cl*(n:ℝ)^(-(14/75):ℝ)) +
          fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb)))≤ ε*hh n ∧
      fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb≤ ε*hh n:=by
  set A:=Cb*cs*((1+κ')*(1+cs*C)+(1/κ'+1)*(160*C*cs/κ'^3+1)) with hA
  have hε8:0 < ε/8:=by positivity
  filter_upwards [eventually_ge_atTop 1,
    Q5 (p:=-(13/50)) (q:=-(1/4)) (by norm_num) A hε8,
    Q5 (p:=-0.253) (q:=-(1/4)) (by norm_num) Ch hε8,
    Q5 (p:=-(5/12)) (q:=-(1/4)) (by norm_num) Ce hε8,
    Q5 (p:=-(113/100)) (q:=-(1/4)) (by norm_num) (2*Cf) hε8,
    Q5 (p:=-(19/60)) (q:=-(1/4)) (by norm_num) (2*Cf * |Cl|) hε8,
    Q5 (p:=-(97/300)) (q:=-(1/4)) (by norm_num) (320*Cf*C*cs) hε8,
    Q5 (p:=-(1/2)) (q:=-(1/4)) (by norm_num) (2*Cf) hε8] with
    n hn w1 w2 w3 w4 w5 w6 w7
  intro V hV0 hV s tb fl q
  have hn1:(1:ℝ)≤ n:=by exact_mod_cast hn
  have hx:(0:ℝ) < n:=by linarith
  change _≤ ε/8*hh n at w1 w2 w3 w4 w5 w6 w7
  have r3:((n:ℝ)^(1/3:ℝ))^3=n:=by
    rw [← A16,← A25 hx.le];norm_num
  have b3:((n:ℝ)^(0.37:ℝ))^3=(n:ℝ)^(111/100:ℝ):=by
    rw [← A16,← A25 hx.le];norm_num
  have sq:(√(n:ℝ))⁻¹=(n:ℝ)^(-(1/2):ℝ):=by
    rw [A63,A51 hx.le]
  have hfl:0≤ fl:=by positivity
  have c1:(n:ℝ)^(-(2/3):ℝ)*(1+V*(C*(n:ℝ)^(1/3:ℝ))) ≤
      (1+cs*C)*(n:ℝ)^(-(7/150):ℝ):=by
    have h1:(n:ℝ)^(-(2/3):ℝ)≤(n:ℝ)^(-(7/150):ℝ) :=
      A32 hn1 (by norm_num)
    have h2:(n:ℝ)^(-(2/3):ℝ)*(V*(C*(n:ℝ)^(1/3:ℝ))) ≤
        (n:ℝ)^(-(2/3):ℝ)*(cs*(n:ℝ)^(43/150:ℝ)*(C*(n:ℝ)^(1/3:ℝ))):=by
      gcongr
    have e:(n:ℝ)^(-(2/3):ℝ)*(cs*(n:ℝ)^(43/150:ℝ) *
        (C*(n:ℝ)^(1/3:ℝ)))=cs*C*(n:ℝ)^(-(7/150):ℝ):=by
      rw [← rp hx (show (-(2/3)+43/150:ℝ)+1/3=-(7/150) by norm_num),
        ← rp hx (show (-(2/3):ℝ)+43/150=-(2/3)+43/150 by norm_num)]
      ring
    rw [e] at h2;linarith
  have c2:(n:ℝ)^(-(1/3):ℝ)*(16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1) ≤
      (160*C*cs/κ'^3+1)*(n:ℝ)^(-(7/150):ℝ):=by
    have h1:(n:ℝ)^(-(1/3):ℝ)≤(n:ℝ)^(-(7/150):ℝ) :=
      A32 hn1 (by norm_num)
    have e1:16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s=160*C/κ'^3*V:=by
      rw [B43,r3];simp only [s];field_simp;ring
    have h2:(n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*V) ≤
        (n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*(cs*(n:ℝ)^(43/150:ℝ))):=by
      gcongr
    have e:(n:ℝ)^(-(1/3):ℝ)*(160*C/κ'^3*(cs*(n:ℝ)^(43/150:ℝ))) =
        160*C*cs/κ'^3*(n:ℝ)^(-(7/150):ℝ):=by
      rw [← rp hx (show (-(1/3):ℝ)+43/150=-(7/150) by norm_num)];ring
    rw [e] at h2;rw [e1];linarith
  have c3:Cb/√n*V≤ Cb*cs*(n:ℝ)^(-(16/75):ℝ):=by
    rw [A83,sq]
    calc Cb*(n:ℝ)^(-(1/2):ℝ)*V
        ≤ Cb*(n:ℝ)^(-(1/2):ℝ)*(cs*(n:ℝ)^(43/150:ℝ)):=by gcongr
      _ = _:=by
        rw [← rp hx (show (-(1/2):ℝ)+43/150=-(16/75) by norm_num)];ring
  have T1:Cb/√n*V*((1+κ')*(n:ℝ)^(-(2/3):ℝ) *
      (1+V*(C*(n:ℝ)^(1/3:ℝ)))+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
      (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1))≤ A*(n:ℝ)^(-(13/50):ℝ):=by
    have h1:=A00 c1 (show 0≤1+κ' by positivity)
    have h2:=A00 c2 (show 0≤1/κ'+1 by positivity)
    have h3:(1+κ')*(n:ℝ)^(-(2/3):ℝ) *
      (1+V*(C*(n:ℝ)^(1/3:ℝ)))+(1/κ'+1)*(n:ℝ)^(-(1/3):ℝ) *
      (16/(κ'*(n:ℝ)^(1/3:ℝ))^3*s+1) ≤
      ((1+κ')*(1+cs*C)+(1/κ'+1)*(160*C*cs/κ'^3+1)) *
        (n:ℝ)^(-(7/150):ℝ):=by linarith
    refine (A76 c3 h3 (by positivity) (by positivity)).trans_eq ?_
    rw [← rp hx (show (-(16/75):ℝ)+-(7/150)=-(13/50) by norm_num),hA];ring
  have hq:q≤2*Cf*(n:ℝ)^(-(13/100):ℝ):=by
    have h1:=bri hn
    have h2:q≤ fl*(2*((n:ℝ)^(0.37:ℝ)*(n:ℝ)^(-(1/3):ℝ))) :=
      A00 (by linarith) hfl
    refine h2.trans_eq ?_
    rw [← rp hx (show (-(1/6):ℝ)+(0.37+-(1/3))=-(13/100) by norm_num),
      ← rp hx (show (0.37:ℝ)+-(1/3)=0.37+-(1/3) from rfl)]
    ring
  have T4:q*(n:ℝ)^(-1:ℝ)≤2*Cf*(n:ℝ)^(-(113/100):ℝ):=by
    rw [← rp hx (show (-(13/100):ℝ)+-1=-(113/100) by norm_num),← A93]
    exact A01 hq (by positivity)
  have T5 : q*(Cl*(n:ℝ)^(-(14/75):ℝ))≤2*Cf * |Cl| * (n:ℝ)^(-(19/60):ℝ):=by
    have hq0:0≤ q:=by positivity
    calc q*(Cl*(n:ℝ)^(-(14/75):ℝ))≤ q*(|Cl| * (n:ℝ)^(-(14/75):ℝ)):=by
          gcongr;exact A30 _
      _ ≤ 2*Cf*(n:ℝ)^(-(13/100):ℝ)*(|Cl| * (n:ℝ)^(-(14/75):ℝ)) :=
          A01 hq (by positivity)
      _ = _:=by
          rw [← rp hx (show (-(13/100):ℝ)+-(14/75)=-(19/60) by norm_num)];ring
  have T6 : fl*(2*(n:ℝ)^(-(1/3):ℝ))*tb ≤
      320*Cf*C*cs*(n:ℝ)^(-(97/300):ℝ)+2*Cf*(n:ℝ)^(-(1/2):ℝ):=by
    have e0:fl*(2*(n:ℝ)^(-(1/3):ℝ))=2*Cf*(n:ℝ)^(-(1/2):ℝ):=by
      rw [← rp hx (show (-(1/6):ℝ)+-(1/3)=-(1/2) by norm_num)];simp only [fl];ring
    have h1 : 16/((n:ℝ)^(0.37:ℝ))^3*s≤160*C*cs*(n:ℝ)^(53/300:ℝ):=by
      rw [b3,A83,← A51 hx.le]
      calc 16*(n:ℝ)^(-(111/100):ℝ)*(10*C*V*n)
          ≤ 16*(n:ℝ)^(-(111/100):ℝ) *
            (10*C*(cs*(n:ℝ)^(43/150:ℝ))*n):=by gcongr
        _ = 160*C*cs*((n:ℝ)^(-(111/100):ℝ)*(n:ℝ)^(43/150:ℝ) *
            (n:ℝ)^(1:ℝ)):=by rw [B13];ring
        _ = _:=by
          rw [← A21 hx,← A21 hx];norm_num
    rw [e0]
    have h2:=A00 (A37 h1 (le_refl (1:ℝ)))
      (show 0≤2*Cf*(n:ℝ)^(-(1/2):ℝ) by positivity)
    refine h2.trans_eq ?_
    rw [← rp hx (show (-(1/2):ℝ)+53/300=-(97/300) by norm_num)];ring
  have hX:0≤ ε*hh n:=A13 hε.le (by unfold hh;positivity)
  constructor <;> linarith
end TwoBasket.Phase
namespace TwoBasket
set_option maxHeartbeats 2000000 in
open Phase Filter Classical in
lemma token_of (hnet:bj5):bk0:=by
 obtain ⟨K,hK,hnet⟩:=hnet
 replace hnet:=hnet K A12
 have hK0:(0:ℝ)≤ K:=A04 K
 have hκ0:(0:ℝ)<5*K+7:=by linarith
 obtain ⟨D₀,N1,hst⟩:=start middle (5*K+7) hκ0
 have hD:0 < max D₀ 1:=lt_max_of_lt_right B50
 obtain ⟨κ',hκ',⟨C1,hC1,N2,hn1⟩,hnet2⟩:=hnet (5*K+7) (max D₀ 1) (by linarith) hD
 obtain ⟨Cm,hCm,N3,hmom⟩:=br2 K (5*K+7) hK hκ0
 obtain ⟨Cz,hCz,N4,hz⟩:=cq5 K (5*K+7) hK hκ0
 obtain ⟨Cf0,N5,hfl⟩:=bs0
 obtain ⟨Cf,hCf,hCf0⟩:∃ Cf:ℝ,0 < Cf∧ Cf0≤ Cf :=
  ⟨max Cf0 1,lt_max_of_lt_right B50,A07 _ _⟩
 have hden:0<8*(Cf*((2+κ')*Cm+10*Cm)):=by positivity
 obtain ⟨k,hk0,hk1,hk2⟩:∃ k:ℝ,0 < k∧ k≤ κ'/(8*Cz) ∧
   k≤1/(8*(Cf*((2+κ')*Cm+10*Cm))) :=
  ⟨min (κ'/(8*Cz)) (1/(8*(Cf*((2+κ')*Cm+10*Cm)))),
   lt_min (by positivity) (by positivity),A80 _ _,A69 _ _⟩
 have hc2:=Y5
 obtain ⟨lam,hl0,hl1,hl2⟩:∃ lam:ℝ,0 < lam∧ lam≤1/40∧ lam≤ c₂*k/400 :=
  ⟨min (1/40) (c₂*k/400),lt_min (by norm_num) (by positivity),A80 _ _,
   A69 _ _⟩
 have hl1':lam≤1:=by linarith
 obtain ⟨C2,hC2,N6,hn2⟩:=hnet2 lam hl0 hl1'
 obtain ⟨γ,hγ,N7,hN⟩:=cr1 K (5*K+7) lam hK hκ0 hl0 hl1'
 obtain ⟨Ch0,N8,hhigh⟩:=high (5*K+7) lam hκ0 hl0 hl1'
 obtain ⟨Ch,hCh,hCh0⟩:∃ Ch:ℝ,0≤ Ch∧ Ch0≤ Ch:=⟨max Ch0 0,A03 _ _,A07 _ _⟩
 obtain ⟨N9,hstep⟩:=cr8 K hK (5*K+7) hκ0
 obtain ⟨C,hC,hC1',hC2'⟩:∃ C:ℝ,0 < C∧ C1≤ C∧ C2≤ C :=
  ⟨max C1 C2,lt_max_of_lt_left hC1,A07 _ _,A03 _ _⟩
 obtain ⟨cs,hcs⟩:∃ cs:ℝ,cs=k+4/γ+1:=⟨_,rfl⟩
 have hcs0:0 < cs:=by rw [hcs];positivity
 obtain ⟨Cl,hCl⟩:∃ Cl:ℝ,Cl=Real.exp (Cm*cs)*Real.exp 1:=⟨_,rfl⟩
 refine ⟨min (1/4) (c₂*k/200),lt_min (by norm_num) (by positivity),?_⟩
 rw [← eventually_atTop (p:=fun n:ℕ=>min (1/4) (c₂*k/200) *
  (n:ℝ)^(-(1/4):ℝ)≤ token (ct5 n) (n-mid n))]
 filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop N1,eventually_ge_atTop N2,
  eventually_ge_atTop N3,eventually_ge_atTop N4,eventually_ge_atTop N5,eventually_ge_atTop N6,
  eventually_ge_atTop N7,eventually_ge_atTop N8,eventually_ge_atTop N9,
  Q5 (p:=2/3) (q:=1) (by norm_num) (5*K+7) B50,
  Q5 (p:=1/3) (q:=0.37) (by norm_num) κ' B50,
  Q5 (p:=-(7/150)) (q:=0) (by norm_num) (5*Cm*cs) B50,
  cd6 (4*Cz) (1/6) (c:=κ'/(8*Cz)) (s:=1/6) (by positivity) (by norm_num) B50,
  cd6 1 1 (c:=2*γ) (s:=61/300) (by positivity) (by norm_num) B50,
  Q5 (p:=-(7/150)) (q:=0) (by norm_num) (Cm*cs) (show (0:ℝ)<1/16 by norm_num),
  Q5 (p:=-(14/75)) (q:=0) (by norm_num) Cl (show (0:ℝ)<1/16 by norm_num),
  Q5 (p:=0) (q:=1/4) (by norm_num) 2 hk0,
  Q5 (p:=2/3) (q:=5/6) (by norm_num) (5*K+5) B50,
  Q5 (p:=2/3) (q:=1) (by norm_num) (5*K+5) (show (0:ℝ)<1/2 by norm_num),
  ce1 (Cl:=Cl) (Ch:=Ch) (Ce:=C) hCf.le hcs0.le hCm.le
   (show 0≤ C+c₂/16 by positivity) hκ' hl0] with
  n hn3 m1 m2 m3 m4 m5 m6 m7 m8 m9 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
 have hn1':1≤ n:=by omega
 have hnR:(1:ℝ)≤ n:=by exact_mod_cast hn1'
 have hx:(0:ℝ) < n:=by linarith
 rw [A82] at a3 a10
 rw [A82,B13] at a2
 rw [C29,A74] at a4 a7 a8 a9
 rw [B13] at a11
 rw [A82,B13] at a6
 obtain ⟨V1,hV1⟩:∃ V1:ℕ,V1=⌊k*(n:ℝ)^(1/4:ℝ)⌋₊:=⟨_,rfl⟩
 obtain ⟨V2,hV2⟩:∃ V2:ℕ,V2=⌈4/γ*(n:ℝ)^(43/150:ℝ)⌉₊:=⟨_,rfl⟩
 have hV1u:(V1:ℝ)≤ k*(n:ℝ)^(1/4:ℝ):=by
  rw [hV1];exact B21 (by positivity)
 have hV1l:k/2*(n:ℝ)^(1/4:ℝ)≤ V1:=by
  have:=A77 (k*(n:ℝ)^(1/4:ℝ))
  rw [hV1];linarith
 have hV2l:4/γ*(n:ℝ)^(43/150:ℝ)≤ V2:=by rw [hV2];exact B49 _
 have hV:((V1+V2:ℕ):ℝ)≤ cs*(n:ℝ)^(43/150:ℝ):=by
  have h1:(V2:ℝ)<4/γ*(n:ℝ)^(43/150:ℝ)+1:=by
   rw [hV2];exact B17 (by positivity)
  have h2:(1:ℝ)≤(n:ℝ)^(43/150:ℝ):=A49 hnR (by norm_num)
  have h3:(n:ℝ)^(1/4:ℝ)≤(n:ℝ)^(43/150:ℝ) :=
   A32 hnR (by norm_num)
  have h4:=A00 h3 hk0.le
  rw [hcs];push_cast;linarith
 have hV0:(0:ℝ)≤(V1+V2:ℕ):=A04 _
 have hVri:((V1+V2:ℕ):ℝ)*(n:ℝ)^(-(1/3):ℝ)≤ cs*(n:ℝ)^(-(7/150):ℝ):=by
  rw [← rp hx (show (43/150:ℝ)+-(1/3)=-(7/150) by norm_num),← A93]
  exact A01 hV (by positivity)
 have hMom:ab6 K Cm n:=fun s ℓ θ he hs h0 h1=>hmom n s ℓ θ m3 he hs h0 h1
 obtain ⟨μ,hμ⟩:∃ μ:ℝ,μ=1/(Cz*(n:ℝ)^(1/6:ℝ)):=⟨_,rfl⟩
 have hμ0:0 < μ:=by rw [hμ];positivity
 have hZat:ZAt K Cz μ n:=fun s ℓ he hs h0 h1 =>
  hz n s ℓ μ m4 he hs h0 h1 hμ0.le (by rw [hμ];exact A61 (by field_simp))
 obtain ⟨μA,hμA⟩:∃ μA:ℝ,μA=γ*(n:ℝ)^(-(1/6):ℝ):=⟨_,rfl⟩
 have hμA0:0 < μA:=by rw [hμA];positivity
 have hNat:NAt K lam γ μA n:=fun s ℓ he hs h0 h1=>by
  obtain ⟨b1,b2⟩:=hN n s ℓ μA m7 he hs h0 h1
  refine ⟨fun z ⟨h,hh,hzh⟩ hsp=>?_,b2 hμA0.le (A61 ?_)⟩
  ·subst hzh;exact b1 h hh.le hsp
  ·rw [hμA,A93,rp hx (show -(1/6)+(1/6:ℝ)=0 by norm_num),C29,
    A74]
 have hSt:bk3 (5*K+7) (max D₀ 1) n:=fun s ℓ b he hs h0 h1=>by
  obtain ⟨b1,b2,b3,b4,b5⟩:=hst n s ℓ b m1 he hs h0 h1
  refine ⟨b1,b2,b3,b4,b5.trans ?_⟩
  have:=A01 (A07 D₀ 1)
   (show 0≤(n:ℝ)^(2/3:ℝ) by positivity)
  linarith
 have hStep:bs5 K n:=fun s ℓ θ he hs=>hstep n s ℓ θ m9 he hs
 have hum:∀ s,0≤ um n s:=fun s=>A03 _ _
 have hcost:∀ (C':ℝ) (s:cs8),C'≤ C →
   C'/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)) ≤
    C/√n*(1+um n s*(n:ℝ)^(-(1/3):ℝ)):=fun C' s h=>by
  have:=hum s
  gcongr
 have hN1:bp3 K (max D₀ 1) κ' C n:=fun s ℓ he hs =>
  ⟨(hn1 n s ℓ m2 he hs).1,(neg_le_neg (hcost C1 s hC1')).trans (hn1 n s ℓ m2 he hs).2⟩
 have hN2:bt1 K (max D₀ 1) κ' lam C n:=fun s ℓ he hs=>by
  intro p
  have hp:0≤ p:=by
   have:=F5 (K:=K) (n:=n) (s:=s) (ℓ:=ℓ) (θ:=-lam*hh n) (f:=fun _=>0)
    (g:=fun z=>if spent n s (-lam*hh n) z then 1 else 0)
    (fun z _=>by split_ifs <;> norm_num)
   rwa [M6] at this
  have h1:C2*(n:ℝ)^(-(5/12):ℝ)*p≤ C*(n:ℝ)^(-(5/12):ℝ)*p:=by gcongr
  obtain ⟨b1,b2⟩:=hn2 n s ℓ m6 he hs
  refine ⟨fun h h'=>A19 (by linarith) (b1 h h'),A19 ?_ b2⟩
  have:=hcost C2 s hC2'
  linarith
 have hFl:az9 K (Cf*(n:ℝ)^(-(1/6):ℝ)) n:=fun s hs hm=>by
  have hcard:qn n s+1≤ s.cs7.card:=by
   have h1:qn n s≤ n-mid n:=by
    rw [← Nat.card_Ioc]
    refine A47 fun i hi=>?_
    rw [A11] at hi
    exact C01.2 ⟨hi.2,(A38.1 (hs.1 hi.1)).2⟩
   have h2:2*(qn n s+1)≤ n:=by unfold mid at h1;omega
   have h3:(2:ℝ)*((qn n s+1:ℕ):ℝ)≤ n:=by exact_mod_cast h2
   unfold ct4 at hm
   have:((qn n s+1:ℕ):ℝ)≤ s.cs7.card:=by linarith
   exact_mod_cast this
  have h:=hfl n s (qn n s) m5 hs.1 (hm.trans a10) hcard
  refine A19 (neg_le_neg ?_) h
  have e:max ((qn n s:ℝ)-(s.cs7.card:ℝ)/2) 0=um n s:=by
   unfold um bl;congr 1;ring
  rw [e,mul_right_comm]
  have:=hum s
  gcongr
 have hHi:bt6 K lam (Ch*(n:ℝ)^(-0.253:ℝ)) n:=fun s he hs hb=>by
  have h:=hhigh n s m8 he hs hb
  have:Ch0*(n:ℝ)^(-0.253:ℝ)≤ Ch*(n:ℝ)^(-0.253:ℝ):=by gcongr
  linarith
 have hI:Closed K n V1 lam (Inv K n V1 (max D₀ 1)):=ca3 std hn1' a2 hSt
 have h₀:Inv K n V1 (max D₀ 1) 0 (x₀ n):=P7 hn3 hD
 have htk:tk n (ct5 n)=token (ct5 n) (n-mid n):=by unfold tk;rw [bj3]
 rw [← htk]
 have hB:=aq3 hI (f:=fun i y=>af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) y -
  (C+c₂/16)/√n*(i:ℕ)*bad κ' n y)
  (fun i x hx=>cm5 hn1' a2 hStep hC hN2 i x hx) (V1+V2) 0 (x₀ n) h₀
 have hA:=aq3 hI (f:=fun i y=>valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ))
  (c₂/(16*√n)) i y-(C+c₂/16)/√n*(i:ℕ)*bad κ' n y)
  (fun i x hx=>co9 hn1' a2 hStep hC hN1 hN2 i x hx) (V1+V2) 0 (x₀ n) h₀
 have eB:af4 n lam (C*(n:ℝ)^(-(5/12):ℝ)) (x₀ n) -
   (C+c₂/16)/√n*((0:ℕ):ℝ)*bad κ' n (x₀ n)=tk n (ct5 n):=by
  simp [af4,x₀]
 have eA:valA n V1 lam (C*(n:ℝ)^(-(5/12):ℝ)) (c₂/(16*√n)) 0 (x₀ n) -
   (C+c₂/16)/√n*((0:ℕ):ℝ)*bad κ' n (x₀ n)=tk n (ct5 n):=by
  simp [valA,x₀]
 replace hB:=hB.trans_eq eB
 replace hA:=hA.trans_eq eA
 have ms:=cp7 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom (by
  have:=A00 hVri (show 0≤5*Cm by positivity)
  linarith)
 have hV1le:(V1:ℝ)≤(V1+V2:ℕ):=by push_cast;linarith [(A04 V2:(0:ℝ)≤ V2)]
 have ms1:=cp0 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom (by
  have h1:=A00 hVri (show 0≤5*Cm by positivity)
  have h2:=A01 hV1le
   (show 0≤5*Cm*(n:ℝ)^(-(1/3):ℝ) by positivity)
  linarith)
 have mt:=cc7 (V1:=V1) (V2:=V2) hn3 hD hI hCm a2 hMom
 have mo1:=cf7 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom
 have mo:=cj6 (V1:=V1) (V2:=V2) hn3 hD hI hCm hMom
 obtain ⟨μT,hμT⟩:∃ μT:ℝ,μT=7/150*Real.log n/((K+1)*(n:ℝ)^(2/3:ℝ)) :=
  ⟨_,rfl⟩
 have hlog:0≤ Real.log n:=Real.log_nonneg hnR
 have hμT0:0≤ μT:=by rw [hμT];positivity
 have hM0:0<(K+1)*(n:ℝ)^(2/3:ℝ):=by positivity
 have eT:μT*((K+1)*(n:ℝ)^(2/3:ℝ))=Real.log n*(7/150):=by
  rw [hμT];field_simp
 have hμT1:μT≤1:=by
  rw [hμT,B26 hM0]
  have h1:=Real.log_le_rpow_div hx.le (show (0:ℝ)<2/3 by norm_num)
  have h2:0≤(K:ℝ)*(n:ℝ)^(2/3:ℝ):=by positivity
  have h3:0≤(n:ℝ)^(2/3:ℝ):=by positivity
  linarith
 have ml:Real.exp (-(μT*lv K n))*chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>Real.exp (μT*ct4 n y.s))≤ Cl*(n:ℝ)^(-(14/75):ℝ):=by
  have h1:=ck6 (V1:=V1) (V2:=V2) hn3 hD hI hCm a2 hMom μT
  have e1:Real.exp (-(μT*lv K n))=(n:ℝ)^(-(14/75):ℝ):=by
   rw [Real.rpow_def_of_pos hx];congr 1
   have:μT*lv K n=4*(μT*((K+1)*(n:ℝ)^(2/3:ℝ))):=by unfold lv;ring
   rw [this,eT];ring
  rw [eT,← Real.rpow_def_of_pos hx] at h1
  have h2:((V1+V2:ℕ):ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ)*(n:ℝ)^(7/150:ℝ)) ≤
    Cm*cs:=by
   have h3:=A01 hVri
    (show 0≤ Cm*(n:ℝ)^(7/150:ℝ) by positivity)
   have e:cs*(n:ℝ)^(-(7/150):ℝ)*(Cm*(n:ℝ)^(7/150:ℝ)) =
     Cm*cs*((n:ℝ)^(-(7/150):ℝ)*(n:ℝ)^(7/150:ℝ)):=by ring
   rw [e,rp hx (show -(7/150)+(7/150:ℝ)=0 by norm_num),C29,A74] at h3
   linarith
  have h4:=h1.trans (A76 (A60.2 h2) (A60.2 hμT1)
   (A26 _).le (A26 _).le)
  rw [← hCl] at h4
  rw [e1,B29]
  exact A01 h4 (by positivity)
 have mz:4/μ*Real.exp (-(μ*(κ'*(n:ℝ)^(1/3:ℝ))/4)) *
   chain K n V1 lam (V1+V2) 0 (x₀ n) (fun y=>Real.exp (μ*y.Z))≤1:=by
  have h1:=bi2 (V1:=V1) (V2:=V2) hn3 hD hI hCz hμ0.le hZat hNat
  refine A19 (A00 h1 (by positivity)) ?_
  rw [A93,← A41]
  have e1:4/μ=4*Cz*(n:ℝ)^(1/6:ℝ):=by rw [hμ];field_simp
  have e2:μ*(κ'*(n:ℝ)^(1/3:ℝ))=κ'/Cz*(n:ℝ)^(1/6:ℝ):=by
   rw [hμ,← rp hx (show (1/6:ℝ)+1/6=1/3 by norm_num)];field_simp
  have e3:Cz*μ*(n:ℝ)^(1/12:ℝ)=(n:ℝ)^(-(1/12):ℝ):=by
   have:Cz*μ=(n:ℝ)^(-(1/6):ℝ):=by
    rw [hμ,A51 hx.le];field_simp
   rw [this,rp hx (show (-(1/6):ℝ)+1/12=-(1/12) by norm_num)]
  have h2:(V1:ℝ)*(n:ℝ)^(-(1/12):ℝ)≤ κ'/(8*Cz)*(n:ℝ)^(1/6:ℝ):=by
   calc (V1:ℝ)*(n:ℝ)^(-(1/12):ℝ)
     ≤ k*(n:ℝ)^(1/4:ℝ)*(n:ℝ)^(-(1/12):ℝ):=by gcongr
    _=k*(n:ℝ)^(1/6:ℝ):=by
     rw [A93,rp hx (show (1/4:ℝ)+-(1/12)=1/6 by norm_num)]
    _≤ _:=by gcongr
  rw [e1,e2,e3]
  refine A19 (A00 (A60.2 ?_) (by positivity)) a5
  have e4:κ'/Cz*(n:ℝ)^(1/6:ℝ)/4=2*(κ'/(8*Cz)*(n:ℝ)^(1/6:ℝ)):=by
   field_simp;ring
  rw [e4];linarith
 have ma:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)))*chain K n V1 lam (V1+V2) 0 (x₀ n)
   (fun y=>if y.st=.run then Real.exp (-μA*y.A) else 0)≤(n:ℝ)^(-1:ℝ):=by
  have h1:=cq7 (V1:=V1) (V2:=V2) hn3 hD hI hμA0.le hNat
  refine A19 (A00 h1 (A26 _).le) ?_
  rw [← A41]
  have e1:μA*(2*(n:ℝ)^(0.37:ℝ))=2*γ*(n:ℝ)^(61/300:ℝ):=by
   rw [hμA,← rp hx (show (-(1/6):ℝ)+0.37=61/300 by norm_num)];ring
  have h2:4*γ*(n:ℝ)^(61/300:ℝ)≤ V2*(γ*μA*(n:ℝ)^(1/12:ℝ)):=by
   have h3:=A01 hV2l
    (show 0≤ γ*μA*(n:ℝ)^(1/12:ℝ) by positivity)
   refine A19 (A61 ?_) h3
   rw [hμA,← rp hx (show (43/150+-(1/6):ℝ)+1/12=61/300 by norm_num),
    ← rp hx (show (43/150:ℝ)+-(1/6)=43/150+-(1/6) from rfl)]
   field_simp
  have h4:Real.exp (μA*(2*(n:ℝ)^(0.37:ℝ)) +
    V2*-(γ*μA*(n:ℝ)^(1/12:ℝ))) ≤
    Real.exp (-(2*γ*(n:ℝ)^(61/300:ℝ))) :=
   A60.2 (by rw [e1];linarith)
  refine h4.trans ?_
  rw [Real.rpow_neg_one,← B48,A18 hx];linarith
 have hg:0≤ c₂/(16*√n):=by positivity
 obtain ⟨p1,r1,r2⟩:=cb2 hn1'
  (show 0≤ Cf*(n:ℝ)^(-(1/6):ℝ) by positivity) hμ0 hμA0.le hμT0 hl0.le
  (show 0≤ Ch*(n:ℝ)^(-0.253:ℝ) by positivity)
  (show 0≤ C*(n:ℝ)^(-(5/12):ℝ) by positivity) hg
  (show 0≤(C+c₂/16)/√n by positivity) hκ' a3 hFl hHi hI h₀ hB hA ma ml ms ms1 mz mt mo1 mo
 obtain ⟨q1,q2⟩:=a12 _ hV0 hV
 have hX:0 < hh n:=by unfold hh;positivity
 change min (1/4) (c₂*k/200)*hh n≤ _
 have u1:Cf*(n:ℝ)^(-(1/6):ℝ)*(2+κ')*(V1*(Cm*(n:ℝ)^(-(1/3):ℝ))) ≤
   Cf*((2+κ')*Cm)*k*hh n:=by
  calc _≤ Cf*(n:ℝ)^(-(1/6):ℝ)*(2+κ') *
     (k*(n:ℝ)^(1/4:ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ))):=by gcongr
   _=_:=by
    unfold hh
    rw [← rp hx (show (-(1/6)+1/4:ℝ)+-(1/3)=-(1/4) by norm_num),
     ← rp hx (show (-(1/6):ℝ)+1/4=-(1/6)+1/4 from rfl)]
    ring
 have u2:Cf*(n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ)*(10*Cm*V1*n) ≤
   Cf*(10*Cm)*k*hh n:=by
  calc _≤ Cf*(n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ) *
     (10*Cm*(k*(n:ℝ)^(1/4:ℝ))*n):=by gcongr
   _=Cf*(10*Cm)*k*((n:ℝ)^(-(1/6):ℝ)*(n:ℝ)^(-(4/3):ℝ) *
     (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1:ℝ)):=by rw [B13];ring
   _=_:=by
    rw [← A21 hx,← A21 hx,← A21 hx];unfold hh;norm_num
 have u3:Cf*((2+κ')*Cm)*k*hh n+Cf*(10*Cm)*k*hh n≤1/8*hh n:=by
  have h1:=(A18 hden).1 hk2
  have h2:=A01 h1 hX.le
  linarith
 have hG:c₂*k/32*hh n≤ c₂/(16*√n)*V1:=by
  have e:c₂/(16*√n)=c₂/16*(n:ℝ)^(-(1/2):ℝ):=by
   rw [A51 hx.le,← A63];field_simp
  rw [e]
  refine A19 (A61 ?_) (A00 hV1l (by positivity))
  unfold hh
  rw [← rp hx (show (-(1/2):ℝ)+1/4=-(1/4) by norm_num)];ring
 have hlX:lam*hh n≤1/40*hh n:=by gcongr
 have hlX':lam*hh n≤ c₂*k/400*hh n:=by gcongr
 rcases A52 (1/2) p1 with hp | hp
 ·have h1:=A00 hp hX.le
  have h2:min (1/4) (c₂*k/200)*hh n≤1/4*hh n:=by gcongr;exact A80 _ _
  linarith
 ·have hG0:0≤ c₂/(16*√n)*V1:=by positivity
  have h1:=A00 hp hG0
  have h2:min (1/4) (c₂*k/200)*hh n≤ c₂*k/200*hh n:=by
   gcongr;exact A69 _ _
  have h3:((V1+V2:ℕ):ℝ)*(Cm*(n:ℝ)^(-(1/3):ℝ))≤1/16:=by
   have:=A00 hVri hCm.le
   linarith
  have h4:=A00 h3 hG0
  have h5:=A00 a8 hG0
  have h6:0≤ c₂*k*hh n:=by positivity
  linarith
end TwoBasket
end

/- Part: bd7 -/
noncomputable section
namespace TwoBasket
open OMA.B8 (A8 avg A9 V)
open Classical
open Floor
namespace bd7
open B9
def X (n:ℕ):ℝ:=(n:ℝ)^(1/60:ℝ)
lemma X_pow (n k:ℕ):X n^k=(n:ℝ)^((k:ℝ)/60):=by
 rw [X,← A16,← A25 (A04 n)];congr 1;ring
lemma br5 (n:ℕ):0≤ X n:=C23 (A04 n) _
lemma Xn (n:ℕ):(n:ℝ)=X n^60:=by rw [X_pow];norm_num
lemma X23 (n:ℕ):(n:ℝ)^(2/3:ℝ)=X n^40:=by rw [X_pow];norm_num
lemma X13 (n:ℕ):(n:ℝ)^(1/3:ℝ)=X n^20:=by rw [X_pow];norm_num
lemma X43 (n:ℕ):(n:ℝ)^(4/3:ℝ)=X n^80:=by rw [X_pow];norm_num
lemma X56 (n:ℕ):(n:ℝ)^(5/6:ℝ)=X n^50:=by rw [X_pow];norm_num
lemma Xs (n:ℕ):√(n:ℝ)=X n^30:=by rw [X_pow,A63];norm_num
lemma bk6 (n:ℕ):(n:ℝ)^(-(1/3):ℝ)=(X n^20)⁻¹:=by
 rw [A51 (A04 n),X13]
lemma cs3 (n:ℕ):(n:ℝ)^(-(2/3):ℝ)=(X n^40)⁻¹:=by
 rw [A51 (A04 n),X23]
lemma cs0 (n:ℕ):(n:ℝ)^(-(1/6):ℝ)=(X n^10)⁻¹:=by
 rw [A51 (A04 n),X_pow];norm_num
lemma cr6 (n:ℕ):(n:ℝ)^(-(5/12):ℝ)=(X n^25)⁻¹:=by
 rw [A51 (A04 n),X_pow];norm_num
lemma Xhh (n:ℕ):hh n=(X n^15)⁻¹:=by
 rw [hh,A51 (A04 n),X_pow];norm_num
lemma evX (B:ℝ):∃ N:ℕ,∀ n≥ N,B≤ X n:=by
 have h:Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1/60:ℝ)) Filter.atTop Filter.atTop :=
  (B02 (by norm_num)).comp A55
 exact A92.1 (h.eventually_ge_atTop B)
lemma U7 {c x:ℝ} {i j:ℕ} (hc:c≤ x) (h1:1≤ x) (hij:i+1≤ j) :
  c*x^i≤ x^j:=by
 calc c*x^i≤ x*x^i:=by gcongr
  _=x^(i+1):=by ring
  _≤ x^j:=A40 h1 hij
lemma at7 (κ:ℝ) (hκ:0 < κ) (c:ℝ) (hc:0≤ c):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n j:ℕ) (s:cs8) (ℓ:Bool),N≤ n→1≤ j→ j≤20→ Early κ n s→0≤ ld ℓ s →
   ed ℓ s≤ c/X n^j→ ld ℓ s*X n^j≤ C*X n^80:=by
 obtain ⟨C₀,γ,hγ,N₀,h₀⟩:=bj9 middle short κ hκ
 obtain ⟨N₁,h₁⟩:=evX (max 1 ((c + |C₀|)/γ+1))
 refine ⟨(c + |C₀|)/γ+1,by positivity,max N₀ N₁,fun n j s ℓ hn hj hj' he h0 hq=>?_⟩
 have hx:=h₁ n ((A03 _ _).trans hn)
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:(c + |C₀|)/γ+1≤ X n:=(A03 _ _).trans hx
 have key:=h₀ n s ℓ ((A07 _ _).trans hn) he h0
 rw [X43,bk6] at key
 set x:=X n
 have hxj:0 < x^j:=by positivity
 have h1:C₀*(x^20)⁻¹ ≤ |C₀| / x^j:=by
  rw [A83]
  refine A76 (A30 _) ?_ (by positivity) (A29 _)
  exact inv_anti₀ hxj (A40 hx1 hj')
 have h2:γ*min 1 (ld ℓ s/x^80)≤(c + |C₀|)/x^j:=by rw [C13];linarith
 have h3:(c + |C₀|)/x^j < γ:=by
  rw [B77 hxj]
  have:x≤ x^j:=B28 hx1 (by omega)
  have h4:(c + |C₀|)/γ < x^j:=by linarith
  rw [B77 hγ] at h4;linarith
 have h4:min 1 (ld ℓ s/x^80)=ld ℓ s/x^80:=by
  rcases min_cases 1 (ld ℓ s/x^80) with ⟨h,_⟩ | ⟨h,_⟩
  ·rw [h] at h2;linarith
  ·exact h
 rw [h4,A18 hxj] at h2
 have h5:γ*(ld ℓ s*x^j)≤(c + |C₀|)*x^80:=by
  have:γ*(ld ℓ s/x^80)*x^j*x^80=γ*(ld ℓ s*x^j):=by field_simp
  rw [← this];gcongr
 have h6:ld ℓ s*x^j≤(c + |C₀|)/γ*x^80:=by
  rw [A50,A18 hγ];linarith
 have:0≤ x^80:=by positivity
 nlinarith
lemma near (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (b:Bool),
  N≤ n→ Early κ n s →
  (|((run s [b]).lead:ℝ)| ≤ n → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40) ∧
  (ct1 s [b]≤0→ mid n < ct3 s b → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40) ∧
  (0≤ ct1 s [b]→ ct3 s b < mid n → |(ct3 s b:ℝ)-mid n| ≤ C*X n^40):=by
 obtain ⟨k₁,η,C,hk,-,-,N₀,h₀⟩:=middle (κ+1) (by linarith)
 obtain ⟨N₁,h₁⟩:=evX (max 1 (1/(2*k₁)))
 obtain ⟨N₂,hN₂,h₂⟩:=room 1 κ
 refine ⟨max C 1,by positivity,max N₀ (max N₁ N₂),fun n s b hn he=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₁ n hn1
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:1/(2*k₁)≤ X n:=(A03 _ _).trans hx
 have hcard:=(h₂ n s hn2 he).2.2
 have he1:Early (κ+1) n s:=⟨he.1,he.2.trans (by gcongr;linarith)⟩
 have hb1:([b]:A8).length≤ s.cs7.card:=by rw [B45];omega
 have he2:Early (κ+1) n (run s [b]):=ap5 he hb1 (by
  rw [X23];simpa using A27 hx1)
 have hC:C*(n:ℝ)^(2/3:ℝ)≤ max C 1*X n^40:=by
  rw [X23];gcongr;exact A07 _ _
 obtain ⟨a1,a2,a3⟩:=(h₀ n s hn0 he1).2 b
 refine ⟨fun h=>(a1 ((h₀ n _ hn0 he2).1 (h.trans ?_))).trans hC,fun h h'=>(a2 h h').trans hC,
  fun h h'=>(a3 h h').trans hC⟩
 rw [X43,Xn n]
 have h3:=U7 (i:=60) (j:=80) hx2 hx1 (by norm_num)
 rw [A50,A17 (by positivity)] at h3
 linarith
def wf (n:ℕ) (s:cs8) (ℓ:Bool) (b:Bool) (t:A8):Prop :=
 (b=ℓ∧ used s (b :: t) < mid n)∨(b=!ℓ∧ mid n < used s (b :: t))
def cw (n:ℕ) (s:cs8) (ℓ:Bool):A8→ ℝ
 | []=>0
 | b :: t=>cw n s ℓ t+if wf n s ℓ b t then 1 else 0
lemma co4 (n:ℕ) (s:cs8) (ℓ b:Bool) (t:A8) :
  cw n s ℓ (b :: t)=cw n s ℓ t+if wf n s ℓ b t then 1 else 0:=rfl
lemma ax1 (n:ℕ) (s:cs8) (ℓ b:Bool) (t:A8):I8 n s ℓ (b :: t) =
  I8 n s ℓ t+if b=ℓ∧ used s (b :: t) < mid n then 1 else 0:=rfl
lemma ao4 (n:ℕ) (s:cs8) (ℓ:Bool):∀ z,cw n s ℓ z≤ z.length
 | []=>by simp [cw]
 | b :: t=>by
   have:=ao4 n s ℓ t
   unfold cw;push_cast [A02];split_ifs <;> linarith
lemma bc4 {n:ℕ} {s:cs8} {ℓ:Bool} {E:ℝ}:∀ {z:A8},
  (∀ b t,b :: t <:+ z→ wf n s ℓ b t → |(used s (b :: t):ℝ)-mid n| ≤ E) →
  wrong n s ℓ z≤ E*cw n s ℓ z
 | [],_=>by simp [wrong,cw]
 | b :: t,H=>by
   have ih:=bc4 (z:=t) fun b' t' h=>H b' t' (h.trans (A10 _ _))
   have h1:=H b t A06
   unfold wrong cw
   by_cases h:wf n s ℓ b t
   ·rw [A09 h,A09 (show _∨ _ from h)];linarith [h1 h]
   ·rw [A08 h,A08 (show ¬ (_∨ _) from h)];linarith
structure O8 (κ:ℝ) (n:ℕ) (s:cs8) (ℓ:Bool):Prop where
 he:Early κ n s
 hs:Std n s
 h0:0≤ ld ℓ s
 h1:ld ℓ s≤ n
lemma ba7 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   Vis (hz K n) n s ℓ θ z→ wrong n s ℓ z≤ C*X n^40*cw n s ℓ z:=by
 obtain ⟨C,hC,N₀,h₀⟩:=near (κ+(K+1)) (by positivity)
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 refine ⟨C,hC,max N₀ N₁,fun n s ℓ θ z hn hg hv=>bc4 fun b t ht hw=>?_⟩
 have hn0:N₀≤ n:=(A07 _ _).trans hn
 have hn1:N₁≤ n:=(A03 _ _).trans hn
 have hcard:=(h₁ n s hn1 hg.he).2.2
 have hl1:t.length+1≤ hz K n:=by simpa using ht.length_le.trans hv.len
 have hbl:(b :: t).length≤ s.cs7.card:=by rw [A02];omega
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=t) (by omega) (by omega)
 obtain ⟨a1,a2,a3⟩:=h₀ n (run s t) b hn0 he
 have hat:ct2 s ℓ t:=(hv.before t ((A10 b t).trans ht) fun e=>by
  have:=ht.length_le;rw [← e,A02] at this;omega).2
 rcases hw with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
 ·exact a3 (hv.R8 hg.hs hg.h0 (by omega) ht) hu
 ·by_cases ha:ct2 s ℓ ((!ℓ) :: t)
  ·exact a2 (show ct1 s ((!ℓ) :: t)≤0 from
    B9.ag6 (E0 hg.h0 ha)) hu
  ·refine a1 ?_
   have h2:ld ℓ (run s ((!ℓ) :: t))≤0:=A67.1 fun hc=>ha (M8.2 ⟨hat,hc⟩)
   have h3:=E0 hg.h0 hat
   have h4:=W2 ℓ (!ℓ) s t
   have h5:(used s ((!ℓ) :: t):ℝ)≤ n:=by
    exact_mod_cast (aa9 hg.hs (h:=(!ℓ) :: t) (by simp) hbl).2.1
   rw [A08 (by cases ℓ <;> simp)] at h4
   change |((run s ((!ℓ) :: t)).lead:ℝ)| ≤ n
   rw [← ct0.P9 ℓ]
   change |ld ℓ (run s ((!ℓ) :: t))| ≤ n
   rw [B12 h2];linarith
lemma bf1 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (t:A8),N≤ n→ O8 κ n s ℓ →
   t.length+1≤ hz K n→ ct2 s ℓ t→ ct1 s (ℓ :: t)≤ hh n →
   ld ℓ (run s t)≤ X n^66:=by
 obtain ⟨C,hC,N₀,h₀⟩:=at7 (κ+(K+1)) (by positivity) 1 A71
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨N₂,h₂⟩:=evX (max 1 C)
 refine ⟨max N₀ (max N₁ N₂),fun n s ℓ t hn hg hl ha ho=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hcard:=(h₁ n s hn1 hg.he).2.2
 have hx:=h₂ n hn2
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:C≤ X n:=(A03 _ _).trans hx
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=ℓ :: t)
  (by rw [A02];omega) (by rw [A02];omega)
 have ha':=an7 hg.hs hg.h0 (by omega) ha
 have h3:=an8 hg.hs ℓ (t:=t) (by omega)
 have h4:=h₀ n 15 (run s (ℓ :: t)) ℓ hn0 (by norm_num) (by norm_num) he
  (E0 hg.h0 ha') (by rw [B48,← Xhh];exact ho)
 have h5:=U7 (i:=80) (j:=81) hx2 hx1 (by norm_num)
 have h6:ld ℓ (run s (ℓ :: t))≤ X n^66:=by
  refine B42 ?_ (by positivity:0 < X n^15)
  calc _≤ X n^81:=h4.trans h5
   _=_:=by ring
 linarith
lemma bs4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (t:A8),N≤ n→ O8 κ n s ℓ→ θ≤ hh n →
   t.length≤ hz K n→(∀ u,u <:+ t→ ¬ hit n s θ u∧ ct2 s ℓ u) →
   I8 n s ℓ t≤ B6 s ℓ (X n^66) t:=by
 obtain ⟨N,h⟩:=bf1 K κ hκ
 refine ⟨N,fun n s ℓ θ t hn hg hθ=>?_⟩
 induction t with
 | nil=>intro _ _;simp [I8,B6]
 | cons b t ih =>
  intro hl hu
  have hl':t.length+1≤ hz K n:=by simpa using hl
  have i1:=ih (by omega) fun u h=>hu u (h.trans (A10 _ _))
  unfold I8 B6
  refine A37 i1 ?_
  have ha:=(hu t (A10 _ _)).2
  split_ifs with h1 h2 h2
  ·exact A12
  ·obtain ⟨rfl,h3⟩:=h1
   refine absurd ⟨ha,h n s b t hn hg hl' ha (le_of_lt ?_)⟩ h2
   refine B18 ?_ hθ
   exact B09.1 fun hc=>(hu _ A06).1 ⟨by simp,h3,hc⟩
  ·exact A71
  ·exact A12
lemma cl2 (n:ℕ) (s:cs8):-bl n s≤ um n s:=A07 _ _
lemma aq1 (n:ℕ) (s:cs8):0≤ um n s:=A03 _ _
lemma bv4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (t:A8),N≤ n→ O8 κ n s ℓ→ um n s≤ X n^20 →
   t.length+1≤ hz K n→ ct2 s ℓ ((!ℓ) :: t)→ mid n < used s ((!ℓ) :: t) →
   |wv ℓ t| ≤ X n^24→ I8 n s ℓ t≤ X n^15→ ld ℓ (run s t)≤ X n^75:=by
 obtain ⟨C₀,N₀,h₀⟩:=bs0
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨C,hC,N₂,h₂⟩:=at7 (κ+(K+1)) (by positivity) (5 * |C₀|) (by positivity)
 obtain ⟨N₃,h₃⟩:=evX (max 1 (max (C+1) (κ+(K+1))))
 refine ⟨max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ t hn hg hum hl ha hu hw hz'=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx:=h₃ n hn3
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3⟩:=hx
 obtain ⟨r1,-,r3⟩:=h₁ n s hn1 hg.he
 have hbl:((!ℓ) :: t).length≤ s.cs7.card:=by rw [A02];omega
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he (h:=(!ℓ) :: t) hbl
  (by rw [A02];omega)
 have hstd:=as2 hg.hs ((!ℓ) :: t)
 have hcard:(run s t).cs7.card=s.cs7.card-t.length:=ct0.E4 s t
 have h1l:([!ℓ]:A8).length≤(run s t).cs7.card:=by
  rw [B45,hcard];rw [A02] at hbl;omega
 have hq1:qn n (run s ((!ℓ) :: t))+1≤(run s ((!ℓ) :: t)).cs7.card :=
  ax3 hbl (by rw [A02];omega)
 have hquo:ct6 (run s t) (qn n (run s t)) [!ℓ]=qn n (run s ((!ℓ) :: t)) :=
  ak1 n (run s t) [!ℓ] h1l
 have hacc:=bv9 (run s t) (qn n (run s t)) (!ℓ)
  ((an3 n (run s t) (by simp) h1l).2 hu) (Finset.card_filter_le _ _)
  (by rw [hquo];exact hq1)
 rw [hquo] at hacc
 have hfl:=h₀ n (run s ((!ℓ) :: t)) (qn n (run s ((!ℓ) :: t))) hn0 hstd.1 (he.2.trans (by
  rw [X23,X56];exact U7 hx3 hx1 (by norm_num))) hq1
 have hum':max ((qn n (run s ((!ℓ) :: t)):ℝ)-((run s ((!ℓ) :: t)).cs7.card:ℝ)/2) 0 ≤
   4*X n^24:=by
  have hb:=bh4 hg.hs ℓ ((!ℓ) :: t) hbl
  have e1:I8 n s ℓ ((!ℓ) :: t)=I8 n s ℓ t:=by
   rw [ax1,A08 (by cases ℓ <;> simp),A70]
  have e2:wv ℓ ((!ℓ) :: t)=wv ℓ t-1:=by
   rw [ah7,A08 (by cases ℓ <;> simp)];ring
  have e3:=Y7 n s ℓ ((!ℓ) :: t)
  have e4:=cl2 n s
  have e5:=(A44.1 hw).1
  have e6:X n^20≤ X n^24:=A40 hx1 (by norm_num)
  have e7:X n^15≤ X n^24:=A40 hx1 (by norm_num)
  have e8:1≤ X n^24:=A27 hx1
  rw [e1,e2] at hb
  refine B38 ?_ (by positivity)
  have:bl n (run s ((!ℓ) :: t)) =
   ((run s ((!ℓ) :: t)).cs7.card:ℝ)/2-qn n (run s ((!ℓ) :: t)):=rfl
  linarith
 have hoff:ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=ae7 ℓ s t
 have hacc':token (run s ((!ℓ) :: t)) (qn n (run s ((!ℓ) :: t)))≤ ct1 s ((!ℓ) :: t):=hacc
 have hed:ed ℓ (run s ((!ℓ) :: t))≤5 * |C₀| / X n^6:=by
  rw [bk6,cs0] at hfl
  set D:=max ((qn n (run s ((!ℓ) :: t)):ℝ)-((run s ((!ℓ) :: t)).cs7.card:ℝ)/2) 0
  have hD:0≤ D:=A03 _ _
  have b1:1+D*(X n^20)⁻¹≤5*X n^4:=by
   have:D*(X n^20)⁻¹≤4*X n^24*(X n^20)⁻¹:=by gcongr
   have e:4*X n^24*(X n^20)⁻¹=4*X n^4:=by field_simp
   have:1≤ X n^4:=A27 hx1
   linarith
  have b2:C₀*(1+D*(X n^20)⁻¹)*(X n^10)⁻¹ ≤
    |C₀| * (5*X n^4)*(X n^10)⁻¹:=by
   gcongr;exact A30 _
  have b3 : |C₀| * (5*X n^4)*(X n^10)⁻¹=5 * |C₀| / X n^6:=by field_simp
  linarith
 have h5:=h₂ n 6 (run s ((!ℓ) :: t)) ℓ hn2 (by norm_num) (by norm_num) he
  (E0 hg.h0 ha) hed
 have h6:ld ℓ (run s ((!ℓ) :: t))≤ C*X n^74:=by
  refine B42 ?_ (by positivity:0 < X n^6)
  exact h5.trans (A61 (by ring))
 have h7:=W2 ℓ (!ℓ) s t
 rw [A08 (by cases ℓ <;> simp)] at h7
 have h8:(used s ((!ℓ) :: t):ℝ)≤ X n^60:=by
  rw [← Xn];exact_mod_cast (aa9 hg.hs (h:=(!ℓ) :: t) (by simp) hbl).2.1
 have h9:X n^60≤ X n^74:=A40 hx1 (by norm_num)
 have h10:=U7 (i:=74) (j:=75) hx2 hx1 (by norm_num)
 linarith
lemma cj7 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   um n s≤ X n^20→ θ≤ hh n→ Vis (hz K n) n s ℓ θ z →
   cw n s ℓ z≤1+B6 s ℓ (X n^75) z +
    ((z.length:ℝ)^2+cs9.J4 0 (fun t => |wv ℓ t|) z^4)/X n^48 +
    hz K n*(if X n^15 < B6 s ℓ (X n^66) z then 1 else 0):=by
 obtain ⟨N₀,h₀⟩:=bf1 K κ hκ
 obtain ⟨N₁,h₁⟩:=bs4 K κ hκ
 obtain ⟨N₂,h₂⟩:=bv4 K κ hκ
 obtain ⟨N₃,h₃⟩:=evX 1
 refine ⟨max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ θ z hn hg hum hθ hv=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx1:=h₃ n hn3
 have hlow:=K3.R6 s ℓ (X n^75) z
 have hlen:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
 set R:=cs9.J4 0 (fun t => |wv ℓ t|) z with hR
 have hR0:0≤ R:=cs9.ae5 (fun _=>A29 _) _
 have hq:0≤((z.length:ℝ)^2+R^4)/X n^48:=by positivity
 have hcl:=ao4 n s ℓ z
 by_cases hA:X n^15 < B6 s ℓ (X n^66) z
 ·rw [A09 hA];linarith
 rw [A08 hA,A85,A70]
 by_cases hB:X n^24 < R
 ·have h1:X n^48≤ R^2:=by
   calc X n^48=(X n^24)^2:=by ring
    _≤ _:=by gcongr
  have h2:(z.length:ℝ)≤((z.length:ℝ)^2+R^4)/X n^48:=by
   rw [A18 (by positivity)]
   have:(z.length:ℝ)*X n^48≤ z.length*R^2:=by gcongr
   nlinarith [A35 ((z.length:ℝ)-R^2),A35 (z.length:ℝ),A35 (R^2)]
  linarith
 have key:∀ t:A8,t <:+ z→ t≠ z→ cw n s ℓ t≤ B6 s ℓ (X n^75) t:=by
  intro t
  induction t with
  | nil=>intro _ _;simp [cw,B6]
  | cons b t ih =>
   intro ht hne
   have ht':=(A10 b t).trans ht
   have hne':t≠ z:=fun e=>by
    have:=ht.length_le;rw [← e,A02] at this;omega
   have i1:=ih ht' hne'
   have hbef:=hv.before _ ht hne
   have hl:t.length+1≤ hz K n:=by simpa using ht.length_le.trans hv.len
   have hat:ct2 s ℓ t:=(hv.before t ht' hne').2
   unfold cw B6
   refine A37 i1 ?_
   by_cases hw:wf n s ℓ b t
   swap
   ·rw [A08 hw];split_ifs <;> norm_num
   have hlw:ld ℓ (run s t)≤ X n^75:=by
    rcases hw with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
    ·refine (h₀ n s b t hn0 hg hl hat ((le_of_lt ?_).trans hθ)).trans
      (A40 hx1 (by norm_num))
     exact B09.1 fun hc=>hbef.1 ⟨by simp,hu,hc⟩
    ·refine h₂ n s ℓ t hn2 hg hum hl hbef.2 hu ?_ ?_
     ·exact (cs9.av8 (f:=fun t => |wv ℓ t|) ht' (A33 _)).trans (A67.1 hB)
     ·refine (h₁ n s ℓ θ t hn1 hg hθ (by omega) fun u hu=>hv.before u (hu.trans ht') ?_).trans
       ((K3.V0 ht').trans (A67.1 hA))
      intro e
      rw [e] at hu
      exact hne' (ht'.eq_of_length (B20 ht'.length_le hu.length_le))
   rw [A09 hw,A09 ⟨hat,hlw⟩]
 cases z with
 | nil=>simp only [cw];linarith
 | cons b t =>
  have h1:=key t (A10 _ _) (by simp)
  have h2:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^75) (A10 b t)
  have h3:cw n s ℓ (b :: t)≤ cw n s ℓ t+1:=by
   rw [co4];split_ifs <;> linarith
  linarith
lemma ca8 (K n:ℕ) (hx:1≤ X n):(hz K n:ℝ)≤(K+1)*X n^40:=by
 have:=ac9 K n
 rw [X23] at this
 nlinarith [A27 hx (n:=40)]
lemma ax4:∃ N:ℕ,∀ n≥ N,(1/2:ℝ)^⌊X n^2⌋₊≤(X n^60)⁻¹:=by
 have h:=tendsto_pow_const_mul_const_pow_of_abs_lt_one 30 (r:=(1/2:ℝ))
  (by rw [A75] <;> norm_num)
 obtain ⟨m₀,hm⟩:=A92.1
  (h.eventually (gt_mem_nhds (by positivity:(0:ℝ)<1/2^30)))
 obtain ⟨N,hN⟩:=evX (max 1 (m₀+1))
 refine ⟨N,fun n hn=>?_⟩
 have hx:=hN n hn
 have hx1:1≤ X n:=(A07 _ _).trans hx
 have hx2:(m₀:ℝ)+1≤ X n:=(A03 _ _).trans hx
 set m:=⌊X n^2⌋₊
 have h1:X n^2 < m+1:=A77 _
 have h2:X n≤ X n^2:=B28 hx1 (by norm_num)
 have h3:m₀≤ m:=B92 (by linarith)
 have h4:1≤ m:=B92 (by push_cast;linarith)
 have h4':(1:ℝ)≤ m:=by exact_mod_cast h4
 have h5:=hm m h3
 have h6:X n^60≤2^30*(m:ℝ)^30:=by
  calc X n^60=(X n^2)^30:=by ring
   _≤(2*(m:ℝ))^30:=by gcongr;linarith
   _=_:=by ring
 rw [← B48,A18 (by positivity)]
 have h7:0≤(1/2:ℝ)^m:=by positivity
 have h8:=A00 h6 h7
 rw [lt_div_iff₀ (by positivity)] at h5
 linarith
lemma bq3 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool),N≤ n→ O8 κ n s ℓ →
   ex (hz K n) (B6 s ℓ (X n^75))≤ C*X n^15 ∧
   ex (hz K n) (fun h=>if X n^15 < B6 s ℓ (X n^66) h then (1:ℝ) else 0) ≤
    (X n^60)⁻¹:=by
 obtain ⟨C,γ,hC,hγ,N₀,h₀⟩:=smallA middle (κ+(K+1)) (by positivity)
 obtain ⟨N₁,h₁⟩:=ax4
 obtain ⟨N₂,h₂⟩:=evX (max 1 (max (1/γ) (2*C)))
 refine ⟨C,hC,max N₀ (max N₁ N₂),fun n s ℓ hn hg=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₂ n hn2
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3⟩:=hx
 have hx0:0 < X n:=by linarith
 have he:Early (κ+(K+1)) n s:=⟨hg.he.1,hg.he.2.trans (by gcongr;linarith)⟩
 have hm:(hz K n:ℝ)≤(κ+(K+1))*(n:ℝ)^(2/3:ℝ):=by
  rw [X23];exact (ca8 K n hx1).trans (A01 (by linarith) (by positivity))
 have hM:∀ i≤79,X n^i≤ γ*(n:ℝ)^(4/3:ℝ):=fun i hi=>by
  rw [X43]
  have:=U7 (i:=i) (j:=80) hx2 hx1 (by omega)
  rw [A50,A17 hγ] at this;linarith
 have hlo:∀ i,60≤ i→(n:ℝ)≤ X n^i:=fun i hi=>by
  rw [Xn n];exact A40 hx1 hi
 constructor
 ·have:=(h₀ n (hz K n) s ℓ (X n^75) hn0 he hm (hlo _ (by norm_num)) (hM _ (by norm_num))
   hg.h0).1 (by linarith [hg.h1,(A04 n:(0:ℝ)≤ n)])
  refine this.trans (A61 ?_)
  rw [Xn n];field_simp
 ·have:=(h₀ n (hz K n) s ℓ (X n^66) hn0 he hm (hlo _ (by norm_num)) (hM _ (by norm_num))
   hg.h0).2.2 ⌊X n^2⌋₊
  refine A19 ?_ (this.trans (h₁ n hn1))
  refine cs9.C5 fun l _=>?_
  simp only [Set.indicator,Set.mem_ofPred_eq]
  by_cases h:X n^15 < B6 s ℓ (X n^66) (l ++ [])
  ·rw [A09 h,A09]
   refine lt_of_le_of_lt ?_ h
   have e:(X n^66/n)^2=X n^12:=by rw [Xn n];field_simp
   have h3:(⌊X n^2⌋₊:ℝ)≤ X n^2:=B21 (by positivity)
   rw [e]
   calc 2*(⌊X n^2⌋₊:ℝ)*C*X n^12≤2*X n^2*C*X n^12:=by gcongr
    _=2*C*X n^14:=by ring
    _≤ X n^15:=U7 hx3 hx1 (by norm_num)
  ·rw [A08 h];split_ifs <;> norm_num
lemma mom (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (fun z=>(z.length:ℝ))≤ C*X n^20 ∧
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ C*(X n^20)⁻¹ ∧
   vE K n s ℓ θ (fun z=>wv ℓ z^4)≤ C*X n^60:=by
 obtain ⟨C,hC,N,h⟩:=br2 K κ hK hκ
 refine ⟨C,hC,N,fun n s ℓ θ hn hg=>?_⟩
 obtain ⟨a,b,-,-,c⟩:=h n s ℓ θ hn hg.he hg.hs hg.h0 hg.h1
 rw [X13] at a;rw [bk6] at b;rw [Xn n] at c
 exact ⟨a,b,c⟩
lemma cd4 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^60:=by
 obtain ⟨C,hC,N₀,h₀⟩:=ba7 K κ hκ
 obtain ⟨C',hC',N₁,h₁⟩:=mom K hK κ hκ
 refine ⟨C*C',by positivity,max N₀ N₁,fun n s ℓ θ hn hg=>?_⟩
 have hx:=br5 n
 have a:=(h₁ n s ℓ θ ((A03 _ _).trans hn) hg).1
 have b:vE K n s ℓ θ (wrong n s ℓ) ≤
   vE K n s ℓ θ (fun z=>C*X n^40*(z.length:ℝ)):=F5 fun z hz =>
  (h₀ n s ℓ θ z ((A07 _ _).trans hn) hg hz).trans
   (A00 (ao4 _ _ _ _) (by positivity))
 rw [K6] at b
 refine b.trans ((A00 a (by positivity)).trans (A61 (by ring)))
lemma by7 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ→ um n s≤ X n^20 →
   θ≤ hh n→ vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^55:=by
 obtain ⟨C,hC,N₀,h₀⟩:=ba7 K κ hκ
 obtain ⟨C',hC',N₁,h₁⟩:=mom K hK κ hκ
 obtain ⟨N₂,h₂⟩:=cj7 K κ hκ
 obtain ⟨C₃,hC3,N₃,h₃⟩:=bq3 K κ hκ
 obtain ⟨N₄,h₄⟩:=evX 1
 refine ⟨C*(1+C₃+96*((K+1)*C')+(K+1)),by positivity,
  max N₀ (max N₁ (max N₂ (max N₃ N₄))),fun n s ℓ θ hn hg hum hθ=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3,hn4⟩:=hn
 have hx1:=h₄ n hn4
 have hx0:0 < X n:=by linarith
 have hH:=ca8 K n hx1
 obtain ⟨a1,a2⟩:=h₃ n s ℓ hn3 hg
 have a3:=(h₁ n s ℓ θ hn1 hg).1
 have b1:vE K n s ℓ θ (fun z=>B6 s ℓ (X n^75) z)≤ C₃*X n^15 :=
  (af0 fun h _=>K3.V0 (cs9.I7 _ _ _)).trans a1
 have b2:vE K n s ℓ θ (fun z=>if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0) ≤
   (X n^60)⁻¹:=by
  refine A19 (af0 fun h _=>?_) a2
  have:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^66)
   (cs9.I7 (E3 n s ℓ θ) 0 h)
  split_ifs with h1 h2 h2
  ·exact A12
  ·exact absurd (h1.trans_le this) h2
  ·exact A71
  ·exact A12
 have b3:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2)≤(K+1)*C'*X n^60:=by
  have:vE K n s ℓ θ (fun z=>(z.length:ℝ)^2) ≤
    vE K n s ℓ θ (fun z=>(hz K n:ℝ)*(z.length:ℝ)):=F5 fun z hv=>by
   have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
   rw [pow_two];gcongr
  rw [K6] at this
  refine this.trans ((A76 hH a3 (aj3 fun _ _=>by positivity)
   (by positivity)).trans (A61 (by ring)))
 have b4:vE K n s ℓ θ (fun z=>cs9.J4 0 (fun t => |wv ℓ t|) z^4) ≤
   95*((K+1)*C'*X n^60):=by
  have:=cs9.bo3 (fun _=>ℓ) (E3 n s ℓ θ) (hz K n) []
  have e:(fun t => |cs9.wlk (fun _=>ℓ) 0 t|)=fun t => |wv ℓ t| := by
   funext t;rw [aj4]
  simp only [A53,cs9.tau,C22,e] at this
  exact this.trans (A00 b3 (by norm_num))
 have b5:vE K n s ℓ θ (cw n s ℓ) ≤
   1+C₃*X n^15+96*((K+1)*C')*X n^12+(K+1):=by
  have h5:=F5 (K:=K) (θ:=θ) fun z hz=>h₂ n s ℓ θ z hn2 hg hum hθ hz
  refine h5.trans ?_
  simp only [A83]
  rw [Q7,Q7,Q7,M6,K6,bp2,Q7]
  have c1:(hz K n:ℝ)*(X n^60)⁻¹≤ K+1:=by
   rw [← A83,A17 (by positivity)]
   refine hH.trans ?_
   gcongr;norm_num
  have c2:=A00 b2 (A04 (α:=ℝ) (hz K n))
  have c3:=A01 (A37 b3 b4) (by positivity:0≤(X n^48)⁻¹)
  have e:((K+1)*C'*X n^60+95*((K+1)*C'*X n^60))*(X n^48)⁻¹ =
    96*((K+1)*C')*X n^12:=by field_simp;ring
  rw [e] at c3
  linarith
 have b6:vE K n s ℓ θ (wrong n s ℓ)≤ C*X n^40*vE K n s ℓ θ (cw n s ℓ):=by
  rw [← K6];exact F5 fun z hz=>h₀ n s ℓ θ z hn0 hg hz
 have b7:1+C₃*X n^15+96*((K+1)*C')*X n^12+(K+1) ≤
   (1+C₃+96*((K+1)*C')+(K+1))*X n^15:=by
  have d1:1≤ X n^15:=A27 hx1
  have d2:X n^12≤ X n^15:=A40 hx1 (by norm_num)
  have d3:96*((K+1)*C')*X n^12≤96*((K+1)*C')*X n^15:=by gcongr
  have d4:((K:ℝ)+1)*1≤(K+1)*X n^15:=by gcongr
  linarith
 refine b6.trans ((A00 (b5.trans b7) (by positivity)).trans
  (A61 (by ring)))
def ob (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℝ :=
 -um n s+wv ℓ z/2-I8 n s ℓ z
def aq (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℕ :=
 qn n (run s z)+⌊bl n (run s z)-ob n s ℓ z⌋₊
def W9 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):ℝ :=
 J6 (run s z) ℓ (aq n s ℓ z) fun v =>
  max (E5 (run s z) ℓ (aq n s ℓ z) v-ct1 (run s z) v) 0
lemma ak6 (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8):0≤ W9 n s ℓ z:=by
 unfold W9 J6
 refine cs9.D8 fun _ _=>C4.W5 (fun u=>?_) _
 split_ifs
 exacts [A03 _ _,A12]
lemma bq5 {n:ℕ} {s:cs8} (hs:Std n s) (ℓ:Bool) {z:A8}
  (hl:z.length≤ s.cs7.card) :
  ob n s ℓ z≤((run s z).cs7.card:ℝ)/2-aq n s ℓ z ∧
  ((run s z).cs7.card:ℝ)/2-aq n s ℓ z≤ ob n s ℓ z+1:=by
 have hb:=bh4 hs ℓ z hl
 have h1:=Y7 n s ℓ z
 have h2:=cl2 n s
 have h0:0≤ bl n (run s z)-ob n s ℓ z:=by unfold ob;linarith
 have h3:=B21 h0
 have h4:=A77 (bl n (run s z)-ob n s ℓ z)
 have h5:bl n (run s z)=((run s z).cs7.card:ℝ)/2-qn n (run s z):=rfl
 unfold aq
 push_cast
 constructor <;> linarith
lemma bi1 {n:ℕ} {s:cs8} (hs:Std n s) (hn:0≤ ct4 n s) :
  um n s≤ ct4 n s+1:=by
 refine B38 ?_ (by linarith)
 have h1:qn n s≤ n-mid n:=by
  have:s.cs7.filter (mid n < ·)⊆ Finset.Ioc (mid n) n:=fun i hi=>by
   rw [A11] at hi
   exact C01.2 ⟨hi.2,(A38.1 (hs.1 hi.1)).2⟩
  simpa [qn] using A47 this
 have h2:2*(n-mid n)≤ n:=by unfold mid;omega
 have h3:(2:ℝ)*qn n s≤ n:=by exact_mod_cast (by omega:2*qn n s≤ n)
 unfold bl;unfold ct4 at *;linarith
lemma cr4 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8),N≤ n→ O8 κ n s ℓ→ z.length≤ hz K n →
   L (run s z).cs7.card (aq n s ℓ z)-W9 n s ℓ z≤ tk n (run s z):=by
 obtain ⟨N₀,hN0,h₀⟩:=room K κ
 obtain ⟨N₁,h₁⟩:=evX (max 2 (12*(κ+K+2)))
 refine ⟨max N₀ N₁,fun n s ℓ z hn hg hl=>?_⟩
 simp only [A45] at hn
 have hx:=h₁ n hn.2
 simp only [A45] at hx
 obtain ⟨hx2,hx3⟩:=hx
 have hx1:1≤ X n:=by linarith
 have hc:=(h₀ n s hn.1 hg.he).2.2
 have hzl:z.length≤ s.cs7.card:=by omega
 obtain ⟨a1,-⟩:=bq5 hg.hs ℓ hzl
 have hm0:=ae2.V9 hg.hs.1
 have hm:=hg.he.2
 rw [X23] at hm
 have hu:=bi1 hg.hs hm0
 have hw:=(A44.1 (ce2 ℓ z)).1
 have hH:=ca8 K n hx1
 have hzr:I8 n s ℓ z≤ z.length:=by
  clear*-
  induction z with
  | nil=>simp [I8]
  | cons b t ih=>rw [ax1];push_cast [A02];split_ifs <;> linarith
 have hl':(z.length:ℝ)≤ hz K n:=by exact_mod_cast hl
 have hcr:((run s z).cs7.card:ℝ)=s.cs7.card-z.length:=by
  rw [ct0.E4,A43 hzl]
 have hcs:(s.cs7.card:ℝ)=n-ct4 n s:=by unfold ct4;ring
 have hbig:12*(κ+K+2)*X n^40≤ n:=by
  rw [Xn n];exact U7 hx3 hx1 (by norm_num)
 have h40:1≤ X n^40:=A27 hx1
 have haq:aq n s ℓ z+1≤(run s z).cs7.card:=by
  have:(aq n s ℓ z:ℝ)+1≤(run s z).cs7.card:=by
   unfold ob at a1
   nlinarith
  exact_mod_cast this
 obtain ⟨-,-,f1,f2,-⟩:=floor spend (run s z) ℓ (aq n s ℓ z) haq
 have:=ap7 (run s z) (qn n (run s z)) (aq n s ℓ z) (Nat.le_add_right _ _) haq
 unfold W9 tk
 linarith
lemma bm4 {s:cs8} {ℓ ct8:Bool} {t:A8} (h:0 < ld ℓ (run s t)) :
  leader s ct8 t=ℓ:=by
 unfold leader ld at *
 cases ℓ <;> simp only [sg,A39,if_true,if_false] at h
 ·have:(run s t).lead<0:=by
   have:((run s t).lead:ℝ)<0:=by linarith
   exact_mod_cast this
  rw [A08 (by omega),A09 this]
 ·have:0<(run s t).lead:=by
   have:(0:ℝ)<((run s t).lead:ℝ):=by linarith
   exact_mod_cast this
  rw [A09 this]
lemma bl7 {s:cs8} {ℓ:Bool} (h0:0 < ld ℓ s):∀ t:A8,ct2 s ℓ t →
  cs9.wlk (leader s ℓ) 0 t=wv ℓ t
 | [],_=>by simp [cs9.wlk]
 | b :: t,h=>by
   have hat:=(M8.1 h).1
   have hp:0 < ld ℓ (run s t):=by
    cases t with
    | nil=>exact h0
    | cons c u=>exact hat _ A06 (by simp)
   rw [cs9.O4 (A33 _),bl7 h0 t hat,ah7,cs9.stw,bm4 hp]
lemma ba9 {w x:ℝ} (hx:0 < x) : |w| ≤ w^4/x^3+x:=by
 have:=C4.ai5 3 (A29 w) hx
 rwa [show |w| ^ (3+1)=w^4 by rw [show 3+1=4 by norm_num,Even.pow_abs (by decide)]]
  at this
lemma ce5 : ∃ A:ℝ,0 < A∧ ∀ (K:ℕ) (κ:ℝ),2≤ K→0 < κ→ ∃ N:ℕ,
    ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (k:A8),N≤ n→ O8 κ n s ℓ→ k.length=hz 1 n →
      ct2 s ℓ k →
      ex (hz K n-hz 1 n) (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) ≤
        A/(K*X n^30)*(2 + |wv ℓ k| + X n^20)+A*(X n^40)⁻¹:=by
  obtain ⟨C₁,hC1,h₁⟩:=bs3
  obtain ⟨C₂,hC2,h₂⟩:=bl1 (j:=2) A12
  obtain ⟨C₀,h₀⟩:=late
  refine ⟨C₁*(9 * |C₀| + 3*C₂)+C₁+1,by positivity,fun K κ hK hκ=>?_⟩
  obtain ⟨N₀,hN0,hr⟩:=room K κ
  obtain ⟨N₁,hN1⟩:=evX (max 2 (κ+(K+1)))
  refine ⟨max 4096 (max N₀ N₁),fun n s ℓ k hn hg hkl hka=>?_⟩
  simp only [A45] at hn
  obtain ⟨hn4,hn0,hn1⟩:=hn
  have hx:=hN1 n hn1
  simp only [A45] at hx
  obtain ⟨hx2,hx3⟩:=hx
  have hx1:1≤ X n:=by linarith
  have hx0:0 < X n:=by linarith
  have hK2:(2:ℝ)≤ K:=by exact_mod_cast hK
  have hcard:=(hr n s hn0 hg.he).2.2
  have h40:64≤ X n^40:=by
    calc (64:ℝ)=2^6:=by norm_num
      _≤ X n^6:=by gcongr
      _≤ _:=A40 hx1 (by norm_num)
  have e1:=ac9 1 n
  have eK:=be9 K n
  rw [X23] at e1 eK
  push_cast at e1
  have hle:hz 1 n≤ hz K n:=by
    have:(hz 1 n:ℝ)≤ hz K n:=by nlinarith
    exact_mod_cast this
  set m:=hz K n-hz 1 n with hm
  have hmr:(m:ℝ)=hz K n-hz 1 n:=by rw [hm,A43 hle]
  have hm3:(K:ℝ)/3*X n^40≤ m:=by rw [hmr];nlinarith
  have hm0:(0:ℝ) < m:=B18 (by positivity) hm3
  have hm1:1≤ m:=by exact_mod_cast C06 (by rintro h;simp [h] at hm0)
  set s₀:=run s k with hs0
  have hkc:k.length≤ s.cs7.card:=by omega
  have he:=T9 (K:=K) (hN0.trans hn0) hg.he (h:=k) hkc (by omega)
  have hmiss:ct4 n s₀≤(n:ℝ)^(5/6:ℝ):=he.2.trans (by
    rw [X23,X56];exact U7 hx3 hx1 (by norm_num))
  have hkne:k≠ []:=by
    rintro rfl
    have:=be9 1 n
    rw [X23] at this
    simp only [A53] at hkl
    rw [← hkl] at this;push_cast at this;linarith
  have hp0:0 < ld ℓ s₀:=hka k A06 hkne
  have hc0:s₀.cs7.card=s.cs7.card-k.length:=ct0.E4 s k
  obtain ⟨r,hrr⟩:∃ r,s₀.cs7.card=m+r:=⟨s₀.cs7.card-m,by omega⟩
  set T:A8→ Prop:=fun t=>t.length=m∧ ct2 s₀ ℓ t with hT
  set a:A8→ ℕ:=fun t=>aq n s ℓ (t ++ k) with ha
  set ε:=leader s₀ ℓ with hε
  set β:A8→ ℝ:=fun u=>1 + |wv ℓ k| + |cs9.wlk ε 0 u| with hβ
  have hTu:∀ h h₁ h₂:A8,h₁ <:+ h→ h₂ <:+ h→ T h₁→ T h₂→ h₁=h₂ :=
    fun h h₁ h₂ a b c d=>by
      rcases A46 a b with e | e
      · exact e.eq_of_length (by rw [c.1,d.1])
      · exact (e.eq_of_length (by rw [c.1,d.1])).symm
  have key:=h₁ n s₀ T (fun _=>ℓ) a β hn4 he.1 hmiss
    (fun h h₁ h₂ _=>hTu h h₁ h₂) (fun v t hl ht _=>by
      have hpt:0 < ld ℓ (run s₀ t):=ht.2 t A06 (by
        rintro rfl;have:=ht.1;simp at this;omega)
      have hlt:leader s₀ ℓ t=ℓ:=bm4 hpt
      have w1:=C4.bc2 s₀ ℓ t v
      rw [hlt] at w1
      have w2:=cs9.bz8 (ε:=ε) (m:=0) (A33 t.length) v
      have w3:=bl7 hp0 t ht.2
      have hl2:(t ++ k).length≤ s.cs7.card:=by
        rw [A56,ht.1];omega
      have b1:=(bq5 hg.hs ℓ hl2).2
      have b2:=aq1 n s
      have b3:=Y4 n s ℓ (t ++ k)
      have b4:=cc4 ℓ t k
      have b5:run s₀ t=run s (t ++ k):=(ct0.H7 s k t).symm
      have b6:=A30 (wv ℓ k)
      have b7:=A30 (cs9.wlk ε 0 (v ++ t))
      have b8:=A29 (wv ℓ k)
      have b9:=A29 (cs9.wlk ε 0 (v ++ t))
      rw [w1,b5]
      simp only [ha,hβ]
      unfold ob at b1
      rw [← hε] at w3
      linarith)
  have step1:ex m (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) ≤
      ex s₀.cs7.card (fun h=>∑ t∈ @Finset.filter A8 T (fun a=>propDecidable (T a))
          h.tails.toFinset,J6 (run s₀ t) ℓ (a t)
          (fun v=>max (E5 (run s₀ t) ℓ (a t) v-ct1 (run s₀ t) v) 0)):=by
    have e2:ex m (fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0) =
        ex (m+r) (fun h=>(fun y=>if ct2 s ℓ (y ++ k) then W9 n s ℓ (y ++ k) else 0)
          (h.drop r)):=(cs9.O1 m r [] _).symm
    rw [e2,hrr]
    refine C4.W3 fun h hl=>?_
    have hsame:∀ t,J6 (run s₀ t) ℓ (a t)
          (fun v=>max (E5 (run s₀ t) ℓ (a t) v-ct1 (run s₀ t) v) 0) =
        W9 n s ℓ (t ++ k):=fun t=>by
      unfold W9;rw [ct0.H7 s k t]
    simp only [hsame]
    split_ifs with hal
    · refine B94 (f:=fun t=>W9 n s ℓ (t ++ k))
        (fun t _=>ak6 _ _ _ _) ?_
      refine (@A11 _ _ (fun a=>propDecidable (T a)) _ _).2
        ⟨by simpa using A89 r h,?_,((K3.ac4 _).1 hal).2⟩
      rw [B33];omega
    · exact B10 fun t _=>ak6 _ _ _ _
  set S:=C4.as7 s₀ T (fun _=>ℓ) a with hS
  have hSu:∀ h h₁ h₂:A8,h₁ <:+ h→ h₂ <:+ h→ S h₁→ S h₂→ h₁=h₂:=by
    rintro h _ _ h1 h2 ⟨v₁,t₁,rfl,h3,h4⟩ ⟨v₂,t₂,rfl,h5,h6⟩
    obtain rfl:=hTu h t₁ t₂ ((A65 _ _).trans h1)
      ((A65 _ _).trans h2) h3 h5
    rcases A46 h1 h2 with ⟨w,e⟩ | ⟨w,e⟩
    · have e':w ++ v₁=v₂:=B34 (by rw [B73];exact e)
      rw [Q6 (h:=v₂) ⟨w,e'⟩ A06 h4 h6]
    · have e':w ++ v₂=v₁:=B34 (by rw [B73];exact e)
      rw [Q6 (h:=v₁) A06 ⟨w,e'⟩ h4 h6]
  have hSm:∀ u,S u→ m≤ u.length:=by
    rintro _ ⟨v,t,rfl,h3,-⟩
    rw [A56,h3.1];omega
  set D:Set A8:={h | ∃ t,t <:+ h∧ m≤ t.length∧ turn s₀ t} with hD
  set F:A8→ ℝ:=fun h =>
    B5 (fun u=>if S u then |cs9.wlk ε 0 u| * C4.later s₀ u h else 0) h with hF
  have hlate:∀ u h,S u→ C4.later s₀ u h≤ D.indicator (fun _=>1) h:=fun u h hu=>by
    by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s₀ t}
    · obtain ⟨t,ht,h5,h6⟩:=h4
      rw [A15 (show h∈ D from ⟨t,ht,(hSm u hu).trans h5.le,h6⟩)]
      exact C4.ab9 _ _ _
    · rw [C4.later,A23 h4];exact cs9.F3 _ _
  have hch:C4.X9 s₀ S β≤(2 + |wv ℓ k|)*cs9.pr s₀.cs7.card [] D +
      ex s₀.cs7.card F:=by
    unfold cs9.pr ex
    rw [← cs9.B7,← cs9.C9]
    refine C4.W3 fun h hl=>?_
    have h2:B5 (fun u=>if S u then (max (β u) 0+1)*C4.later s₀ u h else 0) h =
        B5 (fun u=>if S u then (2 + |wv ℓ k|)*C4.later s₀ u h else 0) h+F h:=by
      rw [hF,← C4.ae1]
      congr 1;funext u
      split_ifs
      · rw [A91 (by simp only [hβ];positivity)];simp only [hβ];ring
      · ring
    rw [h2]
    refine A37 ?_ A12
    rcases C4.L7 (fun u=>(2 + |wv ℓ k|)*C4.later s₀ u h) (hSu h) with
      h3 | ⟨u,-,-,hu,h3⟩
    · rw [h3];exact A13 (by positivity) (cs9.F3 _ _)
    · rw [h3];exact A00 (hlate u h hu) (by positivity)
  set y:=X n^40/m with hy
  have hy0:0 < y:=by positivity
  have hyK:y≤3/K:=by
    rw [hy,A58 hm0 (by linarith)]
    linarith
  have hy1:y≤3/2:=hyK.trans (by gcongr)
  have hDp:cs9.pr s₀.cs7.card [] D≤9 * |C₀| / K:=by
    refine (h₀ n m s₀ (by omega) he.1 hmiss hm1).trans ?_
    rw [X43]
    have:C₀*X n^80/(m:ℝ)^2=C₀*(y*y):=by rw [hy];field_simp
    rw [this]
    calc C₀*(y*y) ≤ |C₀| * (3/K*(3/2)):=by
          gcongr;exact A30 _
      _ ≤ 9 * |C₀| / K:=by
          rw [show |C₀| * (3/K*(3/2))=(9/2) * |C₀| / K by ring]
          gcongr;norm_num
  have hFm:ex s₀.cs7.card F≤3*C₂*X n^20/K:=by
    refine (h₂ n s₀ ε m F (by omega) he.1 hmiss hm1 fun h hl=>?_).trans ?_
    · rcases C4.L7 (fun u => |cs9.wlk ε 0 u| * C4.later s₀ u h) (hSu h) with
        h3 | ⟨u,hu,-,huS,h3⟩
      · exact Or.inl h3.le
      · by_cases h4:h∈ {h' | ∃ t,t <:+ h'∧ u.length < t.length∧ turn s₀ t}
        · exact Or.inr ⟨u,hu,hSm u huS,h4,h3.le.trans
            (A97 (A29 _) (C4.ab9 _ _ _))⟩
        · left
          refine h3.le.trans ?_
          rw [C4.later,A23 h4,A85]
    · have e3:√(m:ℝ)*((n:ℝ)^(4/3:ℝ)/(m:ℝ)^2)^(1-1/(2*(2:ℕ)):ℝ) =
          y*X n^20:=by
        have g1:(n:ℝ)^(4/3:ℝ)/(m:ℝ)^2=y^(2:ℝ):=by
          rw [X43,hy,Real.rpow_two];ring
        rw [g1,← A25 hy0.le,
          show (2:ℝ)*(1-1/(2*(2:ℕ)))=1+1/2 by norm_num,
          A21 hy0,B13,← A63,mul_left_comm,
          ← Real.sqrt_mul hm0.le]
        congr 1
        rw [show (m:ℝ)*y=(X n^20)^2 by rw [hy];field_simp]
        exact Real.sqrt_sq (by positivity)
      rw [e3]
      calc C₂*(y*X n^20)≤ C₂*(3/K*X n^20):=by gcongr
        _=_:=by ring
  refine step1.trans (key.trans ?_)
  rw [Xs,cs3]
  have hw0:=A29 (wv ℓ k)
  have hK0:(0:ℝ) < K:=by linarith
  have f1:C4.X9 s₀ S β ≤
      (9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20):=by
    have f2:=A00 hDp (by positivity:0≤2 + |wv ℓ k|)
    have f3:(2 + |wv ℓ k|)*(9 * |C₀| / K)+3*C₂*X n^20/K ≤
        (9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20):=by
      rw [show (2 + |wv ℓ k|)*(9 * |C₀| / K)+3*C₂*X n^20/K =
        ((2 + |wv ℓ k|)*(9 * |C₀|)+3*C₂*X n^20)/K by ring,A50]
      gcongr
      have:0 ≤ |C₀| * X n^20:=by positivity
      have:0≤ C₂*(2 + |wv ℓ k|):=by positivity
      nlinarith
    linarith
  have f4:=A00 f1 (by positivity:0≤ C₁/X n^30)
  have f5:C₁/X n^30*((9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20)) ≤
      (C₁*(9 * |C₀| + 3*C₂)+C₁+1)/(K*X n^30)*(2 + |wv ℓ k| + X n^20):=by
    rw [show C₁/X n^30*((9 * |C₀| + 3*C₂)/K*(2 + |wv ℓ k| + X n^20)) =
      (C₁*(9 * |C₀| + 3*C₂))/(K*X n^30)*(2 + |wv ℓ k| + X n^20) by
        field_simp]
    gcongr
    linarith
  have f6:C₁*(X n^40)⁻¹≤(C₁*(9 * |C₀| + 3*C₂)+C₁+1)*(X n^40)⁻¹:=by
    gcongr
    have:0≤ C₁*(9 * |C₀| + 3*C₂):=by positivity
    linarith
  linarith
lemma bm8 {K n:ℕ} (hle:hz 1 n≤ hz K n) {s:cs8} {ℓ:Bool} {θ:ℝ}
  {f g:A8→ ℝ} (hf:∀ z,0≤ f z)
  (H:∀ k:A8,k.length=hz 1 n→ ct2 s ℓ k →
   ex (hz K n-hz 1 n) (fun y=>if ct2 s ℓ (y ++ k) then f (y ++ k) else 0)≤ g k) :
  vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then f z else 0) ≤
   vE 1 n s ℓ θ (fun z=>if F9 n s ℓ θ z then g z else 0):=by
 set m:=hz K n-hz 1 n with hm
 unfold vE ex
 rw [show hz K n=hz 1 n+m by omega,cs9.O2]
 refine cs9.C5 fun l hl=>?_
 set k:=l ++ ([]:A8) with hk
 have hkl:k.length=hz 1 n:=by simp [hk,hl]
 by_cases hlive:cs9.live (E3 n s ℓ θ) 0 k
 ·rw [cs9.U3 hlive]
  have hv:=W0.1 (hlive k A06 (A33 _))
  beta_reduce
  rw [A09 (show F9 n s ℓ θ k from hv)]
  refine A19 ?_ (H k hkl hv.2)
  rw [ct0.X7]
  refine cs9.C5 fun y _=>?_
  set y':=y ++ ([]:A8)
  split_ifs with h1 h2 h2
  ·have:cs9.stp (E3 n s ℓ θ) 0 (y' ++ k)=y' ++ k:=by
    rcases cs9.aa1 (E3 n s ℓ θ) 0 (y' ++ k) with h | h
    ·exact h.2
    ·exact absurd h.2.1 (W0.2 h1)
   rw [this]
  ·have:cs9.stp (E3 n s ℓ θ) 0 (y' ++ k)=y' ++ k:=by
    rcases cs9.aa1 (E3 n s ℓ θ) 0 (y' ++ k) with h | h
    ·exact h.2
    ·exact absurd h.2.1 (W0.2 h1)
   rw [this] at h1
   exact absurd h1.2 h2
  ·exact hf _
  ·exact A12
 ·have hs:=(cs9.as3 hlive).1
  have hn0:¬ F9 n s ℓ θ (cs9.stp (E3 n s ℓ θ) 0 k):=fun h=>W0.2 h hs
  beta_reduce
  rw [A08 hn0]
  refine cs9.W7 fun y _=>?_
  rw [cs9.al3 hlive,A08 hn0]
lemma co7 {K n:ℕ} (hK:1≤ K):hz 1 n≤ hz K n:=by
 unfold hz
 refine Nat.ceil_le_ceil ?_
 have:(1:ℝ)≤ K:=by exact_mod_cast hK
 push_cast
 gcongr
lemma aw4 (κ:ℝ) (hκ:0 < κ):∃ A:ℝ,0 < A∧ ∀ K:ℕ,2≤ K→ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ →
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then 1 else 0)≤ A*(X n^20)⁻¹ ∧
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then W9 n s ℓ z else 0) ≤
    A/(K*X n^30)+A*(X n^40)⁻¹:=by
 obtain ⟨A₁,hA1,h₁⟩:=ce5
 obtain ⟨C,hC,N₀,h₀⟩:=mom 1 A12 κ hκ
 refine ⟨C+5*C*A₁+A₁*C,by positivity,fun K hK=>?_⟩
 obtain ⟨N₁,h₁⟩:=h₁ K κ hK hκ
 obtain ⟨N₂,h₂⟩:=evX 1
 refine ⟨max N₀ (max N₁ N₂),fun n s ℓ θ hn hg=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx1:=h₂ n hn2
 have hx0:0 < X n:=by linarith
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 have hle:=co7 (n:=n) (by omega:1≤ K)
 obtain ⟨-,p1,p4⟩:=h₀ n s ℓ θ hn0 hg
 have hi20:(X n^20)⁻¹≤1:=inv_le_one_of_one_le₀ (A27 hx1)
 constructor
 ·refine (bm8 (f:=fun _=>1) (g:=fun _=>1) hle (fun _=>A71)
   fun k _ _=>cs9.W7 fun y _=>by
    split_ifs <;> norm_num).trans (p1.trans ?_)
  gcongr
  have:0≤5*C*A₁+A₁*C:=by positivity
  linarith
 set a:=A₁/(K*X n^30) with ha
 have ha0:0≤ a:=by positivity
 set b:=A₁*(X n^40)⁻¹ with hb
 have hb0:0≤ b:=by positivity
 refine (bm8 (f:=W9 n s ℓ) (g:=fun k=>a*(2 + |wv ℓ k| + X n^20)+b) hle
  (ak6 n s ℓ) fun k hk hka =>
   h₁ n s ℓ k hn1 hg hk hka).trans ?_
 have q1:vE 1 n s ℓ θ (fun z=>if F9 n s ℓ θ z then
   a*(2 + |wv ℓ z| + X n^20)+b else 0) ≤
   vE 1 n s ℓ θ (fun z=>a*(X n^60)⁻¹*wv ℓ z^4 +
    (a*(2+2*X n^20)+b)*(if F9 n s ℓ θ z then 1 else 0)):=by
  refine F5 fun z _=>?_
  have h4:0≤ a*(X n^60)⁻¹*wv ℓ z^4:=by positivity
  split_ifs
  ·have:=A00 (ba9 (w:=wv ℓ z) (by positivity :
    0 < X n^20)) ha0
   rw [show (X n^20)^3=X n^60 by ring] at this
   calc a*(2 + |wv ℓ z| + X n^20)+b=a * |wv ℓ z| + (a*(2+X n^20)+b):=by ring
    _≤ a*(wv ℓ z^4/X n^60+X n^20)+(a*(2+X n^20)+b):=by linarith
    _=_:=by rw [A83];ring
  ·rw [A85,A70];exact h4
 rw [Q7,K6,K6] at q1
 have q2:=A00 p4 (by positivity:0≤ a*(X n^60)⁻¹)
 have q3:=A00 p1 (by positivity:0≤ a*(2+2*X n^20)+b)
 have e2:a*(X n^60)⁻¹*(C*X n^60)=a*C:=by field_simp
 have e3:(a*(2+2*X n^20)+b)*(C*(X n^20)⁻¹) =
   2*a*C*(X n^20)⁻¹+2*a*C+b*C*(X n^20)⁻¹:=by field_simp
 rw [e2] at q2;rw [e3] at q3
 have q4:2*a*C*(X n^20)⁻¹≤2*a*C:=A97 (by positivity) hi20
 have q5:b*C*(X n^20)⁻¹≤ b*C:=A97 (by positivity) hi20
 have q6:a*C*5≤(C+5*C*A₁+A₁*C)/(K*X n^30):=by
  rw [ha,A50,A50]
  gcongr
  have:0≤ A₁*C:=by positivity
  nlinarith
 have q7:b*C≤(C+5*C*A₁+A₁*C)*(X n^40)⁻¹:=by
  rw [hb,mul_right_comm]
  gcongr
  have:0≤ C+5*C*A₁:=by positivity
  linarith
 linarith
lemma Y5:0 < c₂:=by unfold c₂;positivity
lemma bw6:c₂≤2:=by unfold c₂;linarith [Y1]
def G (n:ℕ):ℝ:=c₂/(2*X n^30)
lemma be0 (n:ℕ):0≤ G n :=
 B60 Y5.le (A13 zero_le_two (B89 (br5 n) _))
lemma G_le {n:ℕ} (hx:0 < X n):G n≤1/X n^30:=by
 unfold G
 rw [A58 (by positivity) (by positivity)]
 nlinarith [bw6,B63 hx 30]
set_option maxHeartbeats 1600000 in
lemma cd3 (K:ℕ) (κ:ℝ) (hκ:0 < κ):∃ B:ℝ,0 < B∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (z:A8),N≤ n→ O8 κ n s ℓ→ z.length≤ hz K n →
   -(4/X n^30*(um n s+I8 n s ℓ z)+B/X n^30+B/X n^110*wv ℓ z^4 +
    W9 n s ℓ z)≤ tk n (run s z)-G n*wv ℓ z:=by
 obtain ⟨N₀,h₀⟩:=cr4 K κ hκ
 obtain ⟨N₁,hN1,h₁⟩:=room K κ
 obtain ⟨N₂,h₂⟩:=evX (max 1 (4*(κ+(K+1))))
 refine ⟨2+2*(κ+(K+1))+320,by positivity,max N₀ (max N₁ N₂),
  fun n s ℓ z hn hg hl=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2⟩:=hn
 have hx:=h₂ n hn2
 simp only [A45] at hx
 obtain ⟨hx1,hx2⟩:=hx
 have hx0:0 < X n:=by linarith
 have hzl:z.length≤ s.cs7.card:=by have:=(h₁ n s hn1 hg.he).2.2;omega
 have hT:=h₀ n s ℓ z hn0 hg hl
 have he:=T9 (K:=K) (hN1.trans hn1) hg.he hzl hl
 have hmiss:=he.2
 have hmiss0:=ae2.V9 he.1
 rw [X23] at hmiss
 obtain ⟨b1,b2⟩:=bq5 hg.hs ℓ hzl
 set t:=κ+((K:ℝ)+1) with ht
 have ht0:0 < t:=by positivity
 set r:=(run s z).cs7.card with hr
 set a:=aq n s ℓ z
 set w:=wv ℓ z
 have hn':=Xn n
 have hrn:(r:ℝ)=X n^60-ct4 n (run s z):=by unfold ct4;rw [← hr,← hn'];ring
 have hrn1:(r:ℝ)≤ X n^60:=by linarith
 have hgap:4*t*X n^40≤ X n^60:=U7 hx2 hx1 (by norm_num)
 have hrn2:X n^60/4≤ r:=by nlinarith [B63 hx0 60]
 have hr0:(0:ℝ) < r:=B18 (by positivity) hrn2
 have hr1:1≤ r:=by exact_mod_cast hr0
 have hL:=cm1 hr1 (a:ℤ)
 push_cast at hL
 set σ:=√(r:ℝ) with hσ
 have hσ0:0 < σ:=B14.2 hr0
 have hσ2:σ^2=r:=A78 hr0.le
 have hσ1:X n^30/2≤ σ:=by
  apply A62
  calc (X n^30/2)^2=X n^60/4:=by ring
   _≤(r:ℝ):=hrn2
 have hσ3:σ≤ X n^30:=by
  apply B78.2 ⟨by positivity,?_⟩
  rw [← B81];exact hrn1
 have hr32:X n^90/8≤(r:ℝ)^(3/2:ℝ):=by
  have:(r:ℝ)^(3/2:ℝ)=σ^3:=by
   rw [hσ,A63,← A16,← A25 hr0.le];norm_num
  rw [this]
  calc X n^90/8=(X n^30/2)^3:=by ring
   _≤ _:=by gcongr
 have hc:2*√(2/Real.pi)=c₂:=rfl
 rw [hc] at hL
 have hc0:=Y5
 have hc2:=bw6
 set bal:=(r:ℝ)/2-a
 have hzr:=Y4 n s ℓ z
 have hum:=aq1 n s
 have hinv:1/σ≤2/X n^30:=by
  rw [A58 hσ0 (by positivity)];linarith
 have hdiff:1/σ-1/X n^30≤2*t/X n^50:=by
  have e1:(X n^30-σ)*X n^30≤ t*X n^40:=by
   have:(X n^30-σ)*(X n^30+σ)=X n^60-r:=by rw [← hσ2];ring
   nlinarith [A13 (C09.2 hσ3) hσ0.le]
  have e2:1/σ-1/X n^30=(X n^30-σ)*X n^30*(1/σ)/X n^60:=by
   field_simp
  rw [e2]
  calc (X n^30-σ)*X n^30*(1/σ)/X n^60
    ≤ t*X n^40*(2/X n^30)/X n^60:=by gcongr
   _=_:=by field_simp
 have hdiff0:0≤1/σ-1/X n^30:=C09.2 (one_div_le_one_div_of_le hσ0 hσ3)
 have hw1:=ba9 (w:=w) (by positivity:0 < X n^20)
 have hw0:=A29 w
 have m1:G n*w-2*t/X n^50 * |w| - 4/X n^30*(um n s+I8 n s ℓ z) -
   2/X n^30≤ c₂/σ*(bal-1/2):=by
  have e1:c₂/σ*(w/2-(um n s+I8 n s ℓ z+1/2))≤ c₂/σ*(bal-1/2):=by
   refine A00 ?_ (by positivity)
   unfold ob at b1;linarith
  have e2:c₂/σ*(w/2)=G n*w+c₂/2*((1/σ-1/X n^30)*w):=by
   unfold G;field_simp;ring
  have e3:-(2*t/X n^50 * |w|)≤ c₂/2*((1/σ-1/X n^30)*w):=by
   have g1:(1/σ-1/X n^30) * |w| ≤ 2*t/X n^50 * |w| := by gcongr
   have g2:-((1/σ-1/X n^30) * |w|)≤(1/σ-1/X n^30)*w:=by
    have:=A00 (C12 w) hdiff0;linarith
   have g3:0≤(1/σ-1/X n^30) * |w| := by positivity
   nlinarith
  have e4:c₂/σ*(um n s+I8 n s ℓ z+1/2) ≤
    4/X n^30*(um n s+I8 n s ℓ z+1/2):=by
   refine A01 ?_ (by positivity)
   calc c₂/σ=c₂*(1/σ):=by ring
    _≤2*(2/X n^30):=by gcongr
    _=_:=by ring
  have e5:4/X n^30*(um n s+I8 n s ℓ z+1/2) =
   4/X n^30*(um n s+I8 n s ℓ z)+2/X n^30:=by ring
  have e6:c₂/σ*(w/2-(um n s+I8 n s ℓ z+1/2)) =
   c₂/σ*(w/2)-c₂/σ*(um n s+I8 n s ℓ z+1/2):=by ring
  linarith
 have m2:4*(max bal 0^3+1)/(r:ℝ)^(3/2:ℝ) ≤
   32*(w^4/X n^110)+320/X n^30:=by
  have g0:0≤ max bal 0:=A03 _ _
  have g1:max bal 0 ≤ |w| / 2+1:=by
   refine B38 ?_ (by positivity)
   unfold ob at b2
   have:=A30 w
   linarith
  have g2:(|w| / 2+1)^3 ≤ |w| ^ 3+8:=by
   nlinarith [A35 (|w| - 2),A13 hw0 (A35 (|w| - 2)),B89 hw0 2,
    B89 hw0 3]
  have g3 : |w| ^ 3≤ w^4/X n^20+X n^60:=by
   have hp:(0:ℝ) < X n^20:=by positivity
   rcases A52 |w| (X n^20) with h | h
   ·have : |w| ^ 3≤(X n^20)^3:=by gcongr
    have:0≤ w^4/X n^20:=by positivity
    have:(X n^20)^3=X n^60:=by ring
    linarith
   ·have : |w| ^ 3≤ w^4/X n^20:=by
     rw [A18 hp]
     have e:w^4 = |w| ^ 3 * |w| := by
      rw [← A54,Even.pow_abs (by decide)]
     rw [e];gcongr
    have:0≤ X n^60:=by positivity
    linarith
  have g4:1≤ X n^60:=A27 hx1
  have g5:max bal 0^3+1≤ w^4/X n^20+10*X n^60:=by
   have:max bal 0^3≤(|w| / 2+1)^3:=by gcongr
   linarith
  calc 4*(max bal 0^3+1)/(r:ℝ)^(3/2:ℝ)
    ≤ 4*(w^4/X n^20+10*X n^60)/(X n^90/8):=by gcongr
   _=_:=by field_simp;ring
 have m3:2*t/X n^50 * |w| ≤ 2*t*(w^4/X n^110)+2*t/X n^30:=by
  have:=A00 hw1 (by positivity:0≤2*t/X n^50)
  refine this.trans (A61 ?_)
  field_simp
 have hq:0≤ w^4/X n^110:=by positivity
 have e7:(2+2*t+320)/X n^110*w^4=(2+2*t+320)*(w^4/X n^110):=by
  ring
 have e8:(2+2*t+320)/X n^30 =
  2/X n^30+2*t/X n^30+320/X n^30:=by ring
 rw [e7,e8]
 linarith
lemma cj5 (K:ℕ) (hK:1≤ K) (κ:ℝ) (hκ:0 < κ):∃ C:ℝ,0 < C∧ ∃ N:ℕ,
  ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ O8 κ n s ℓ→ θ≤ hh n →
   vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then I8 n s ℓ z else 0) ≤
    C*(X n^5)⁻¹:=by
 obtain ⟨C,hC,N₀,h₀⟩:=mom K hK κ hκ
 obtain ⟨C₁,hC1,N₁,h₁⟩:=bq3 K κ hκ
 obtain ⟨N₂,h₂⟩:=bs4 K κ hκ
 obtain ⟨N₃,h₃⟩:=evX 1
 refine ⟨C+(K+1),by positivity,max N₀ (max N₁ (max N₂ N₃)),fun n s ℓ θ hn hg hθ=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx1:=h₃ n hn3
 have hx0:0 < X n:=by linarith
 have a1:=(h₀ n s ℓ θ hn0 hg).2.1
 have a2:=(h₁ n s ℓ hn1 hg).2
 have b2:vE K n s ℓ θ (fun z=>if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0) ≤
   (X n^60)⁻¹:=by
  refine A19 (af0 fun h _=>?_) a2
  have:=K3.V0 (s:=s) (ℓ:=ℓ) (M:=X n^66)
   (cs9.I7 (E3 n s ℓ θ) 0 h)
  split_ifs with h1 h2 h2
  ·exact A12
  ·exact absurd (h1.trans_le this) h2
  ·exact A71
  ·exact A12
 have b1:vE K n s ℓ θ (fun z=>if F9 n s ℓ θ z then I8 n s ℓ z else 0) ≤
   vE K n s ℓ θ (fun z=>X n^15*(if F9 n s ℓ θ z then 1 else 0) +
    hz K n*(if X n^15 < B6 s ℓ (X n^66) z then (1:ℝ) else 0)):=by
  refine F5 fun z hv=>?_
  have hH:(0:ℝ)≤ hz K n:=A04 _
  by_cases ho:F9 n s ℓ θ z
  ·rw [A09 ho,A09 ho,A74]
   have h15:0≤ X n^15:=by positivity
   split_ifs with h
   ·have hzr:I8 n s ℓ z≤ z.length:=by
     clear*-
     induction z with
     | nil=>simp [I8]
     | cons b t ih=>rw [ax1];push_cast [A02];split_ifs <;> linarith
    have:(z.length:ℝ)≤ hz K n:=by exact_mod_cast hv.len
    linarith
   ·have:=h₂ n s ℓ θ z hn2 hg hθ hv.len fun u hu =>
     ⟨hv.bx7 ho.1 hu,al7 ho.2 hu⟩
    linarith [A67.1 h]
  ·rw [A08 ho,A08 ho]
   split_ifs <;> linarith
 rw [Q7,K6,K6] at b1
 have c1:=A00 a1 (by positivity:0≤ X n^15)
 have c2:=A76 (ca8 K n hx1) b2 (aj3 fun _ _=>by split_ifs <;> norm_num)
  (by positivity)
 have e1:X n^15*(C*(X n^20)⁻¹)=C*(X n^5)⁻¹:=by field_simp
 have e2:(K+1)*X n^40*(X n^60)⁻¹≤((K:ℝ)+1)*(X n^5)⁻¹:=by
  have:((K:ℝ)+1)*X n^40*(X n^60)⁻¹=(K+1)*(X n^20)⁻¹:=by field_simp
  rw [this];gcongr
  norm_num
 rw [e1] at c1
 rw [add_mul]
 linarith
structure Ph (lam:ℝ) (n:ℕ) (θ β:ℝ):Prop where
 le:θ≤ hh n
 ge:-hh n≤ θ
 sum:0≤ θ+β
 bonus:0≤ β
 gain:lam*hh n≤ max θ 0+β
def spt (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ) (z:A8):Prop :=
 spent n s θ z∧ ct2 s ℓ z∧ ∃ t,z=(!ℓ) :: t
def ff (ℓ:Bool) (z:A8):Prop:=z=[!ℓ]∨ z=[!ℓ,!ℓ]
def val (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ) (z:A8):ℝ :=
 if spent n s θ z then ct1 s z+β else if ct2 s ℓ z then tk n (run s z) else 0
lemma cl4 {n:ℕ} (hx:0 < X n) {w Q:ℝ} (hQ:0≤ Q) (h:mid n*w≤ Q) :
  G n*w≤2*Q/X n^90:=by
 have hm:=F7.br3 n
 rw [Xn n] at hm
 have h60:0 < X n^60:=by positivity
 rcases A52 w 0 with hw | hw
 ·have:G n*w≤0:=A57 (be0 n) hw
  have:0≤2*Q/X n^90:=by positivity
  linarith
 ·have h1:X n^60/2*w≤ Q:=(A01 hm hw).trans h
  have h2:w≤2*Q/X n^60:=by rw [A18 h60];linarith
  calc G n*w≤1/X n^30*(2*Q/X n^60):=A76 (G_le hx) h2 hw (by positivity)
   _=_:=by field_simp
set_option maxRecDepth 10000 in
lemma bz5 (K:ℕ) (κ:ℝ) (hκ:0 < κ) (lam:ℝ) (hlam:0 < lam):∃ B:ℝ,0 < B ∧
  ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ) (z:A8),N≤ n→ O8 κ n s ℓ →
   Ph lam n θ β→ Vis (hz K n) n s ℓ θ z→ ¬ F9 n s ℓ θ z →
   (if ff ℓ z then G n else 0)-B/X n^90*wrong n s ℓ z-B/X n^120*wv ℓ z^4 -
    B/X n^25*(if spt n s ℓ θ z then 1 else 0)≤ val n s ℓ θ β z-G n*wv ℓ z:=by
 obtain ⟨C,γ,hγ,N₀,h₀⟩:=bj9 middle short (κ+(K+1)) (by positivity)
 obtain ⟨C',hC',N₁,h₁⟩:=at7 (κ+(K+1)) (by positivity) 1 A71
 obtain ⟨N₂,hN2,h₂⟩:=room K κ
 set c₀:=2 * |C| / γ with hc0
 have hc00:0≤ c₀:=by positivity
 obtain ⟨N₃,h₃⟩:=evX (max 1 (max (2*c₀/lam) (max (4/γ) (2 * |C| / γ))))
 refine ⟨2+8/γ^3+2*C',by positivity,max N₀ (max N₁ (max N₂ N₃)),
  fun n s ℓ θ β z hn hg hp hv ho=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3⟩:=hn
 have hx:=h₃ n hn3
 simp only [A45] at hx
 obtain ⟨hx1,hx2,hx3,hx4⟩:=hx
 have hx0:0 < X n:=by linarith
 have hcard:=(h₂ n s hn2 hg.he).2.2
 have hzl:z.length≤ s.cs7.card:=by have:=hv.len;omega
 have he:=T9 (K:=K) (hN2.trans hn2) hg.he hzl hv.len
 have hW:=W8 n s ℓ z
 have hG0:=be0 n
 have hG1:=G_le hx0
 have hld:=cc3 n s ℓ z
 set W:=wrong n s ℓ z
 set w:=wv ℓ z with hw
 have hg8:0≤8/γ^3:=B60 (by norm_num) (B89 hγ.le 3)
 obtain ⟨B,hB⟩:∃ B,B=2+8/γ^3+2*C':=⟨_,rfl⟩
 rw [← hB]
 have hB2:2≤ B:=by linarith
 have hB3:8/γ^3≤ B:=by linarith
 have hB4:2*C'≤ B:=by linarith
 have k1:2*W/X n^90≤ B/X n^90*W:=by
  rw [show 2*W/X n^90=2/X n^90*W by ring];gcongr
 have k2:0≤ B/X n^120*w^4:=by positivity
 have k3:0≤ B/X n^25*(if spt n s ℓ θ z then (1:ℝ) else 0):=by
  split_ifs <;> positivity
 have k0:0≤ B/X n^90*W:=by positivity
 have hval:0≤ val n s ℓ θ β z:=by
  unfold val
  split_ifs with h1 h2
  ·have:=h1.2.2;linarith [hp.sum]
  ·exact absurd ⟨h1,h2⟩ ho
  ·exact A12
 by_cases hff:ff ℓ z
 ·rw [A09 hff]
  have hw1:w≤ -1:=by
   have hne:(!ℓ)≠ ℓ:=by cases ℓ <;> simp
   rcases hff with h | h <;> rw [hw,h] <;> simp [ah7,hne]
  nlinarith
 rw [A08 hff]
 have hend:ld ℓ (run s z)≤0→ G n*w≤2*W/X n^90:=fun h =>
  cl4 hx0 hW (by linarith [hg.h0])
 by_cases ha:ct2 s ℓ z
 swap
 ·obtain ⟨t,-,-,-,h⟩:=hv.br8 hg.hs hg.h0 (by omega) ha
  have:=hend h
  linarith
 have hsp:spent n s θ z:=by
  by_contra h;exact ho ⟨h,ha⟩
 have hld0:=E0 hg.h0 ha
 have hGw:G n*w≤2*(ld ℓ (run s z)+W)/X n^90 :=
  cl4 hx0 (by positivity) (by linarith [hg.h0])
 have hGw':2*(ld ℓ (run s z)+W)/X n^90 =
   2*ld ℓ (run s z)/X n^90+2*W/X n^90:=by ring
 have hv1:val n s ℓ θ β z=ct1 s z+β:=by unfold val;rw [A09 hsp]
 obtain ⟨hne,-,hoff⟩:=id hsp
 cases z with
 | nil=>exact absurd rfl hne
 | cons b t =>
  by_cases hb:b=ℓ
  ·subst hb
   have ho1:0≤ ct1 s (b :: t):=B9.R8 hld0
   have ho2:lam*hh n≤ ct1 s (b :: t)+β:=hp.gain.trans (by
    linarith [B38 hoff ho1])
   have ho3:ct1 s (b :: t)=ed b (run s (b :: t)):=rfl
   have hed:=h₀ n (run s (b :: t)) b hn0 he hld0
   rw [X43,bk6,← ho3] at hed
   set d:=ld b (run s (b :: t))
   rw [hv1]
   rcases A52 d (c₀*X n^60) with c1 | c1
   ·have:2*d/X n^90≤ lam*hh n:=by
     rw [Xhh,← A83,A58 (by positivity) (by positivity)]
     have g1:=U7 (i:=75) (j:=90) hx2 hx1 (by norm_num)
     rw [A50,A17 hlam] at g1
     calc 2*d*X n^15≤2*(c₀*X n^60)*X n^15:=by gcongr
      _=2*c₀*X n^75:=by ring
      _≤ _:=by linarith
    linarith
   have hC20:C*(X n^20)⁻¹ ≤ |C| / X n^20:=by
    rw [A83];gcongr;exact A30 _
   rcases A52 d (X n^80) with c2 | c2
   ·have g0:d/X n^80≤1:=(B26 (by positivity)).2 c2
    rw [min_eq_right g0] at hed
    have g1 : |C| / X n^20≤ γ/2*(d/X n^80):=by
     have : |C| / X n^20=γ/2*(c₀*X n^60/X n^80):=by
      rw [hc0];field_simp
     rw [this];gcongr
    have g2:2*d/X n^90≤ γ/2*(d/X n^80):=by
     have g3:=U7 (i:=80) (j:=90) hx3 hx1 (by norm_num)
     rw [A50,A17 hγ] at g3
     rw [show γ/2*(d/X n^80)=γ*d/(2*X n^80) by field_simp,
      A58 (by positivity) (by positivity)]
     nlinarith [A00 g3 hld0]
    linarith [hp.bonus]
   ·have g0:1≤ d/X n^80:=(one_le_div (by positivity)).2 c2
    rw [min_eq_left g0] at hed
    have g1 : |C| / X n^20≤ γ/2:=by
     rw [A17 (by positivity)]
     have g3:=U7 (i:=0) (j:=20) hx4 hx1 (by norm_num)
     rw [pow_zero,A74,A17 hγ] at g3
     linarith
    rcases A52 w (X n^30*(γ/2)) with c3 | c3
    ·have:G n*w≤ γ/2:=by
      calc G n*w≤ G n*(X n^30*(γ/2)):=by gcongr
       _≤1/X n^30*(X n^30*(γ/2)):=by gcongr
       _=γ/2:=by field_simp
     linarith [hp.bonus]
    ·have hw0:0≤ w:=A19 (by positivity) c3
     have g4:(X n^30*(γ/2))^3*w≤ w^4:=by
      calc (X n^30*(γ/2))^3*w≤ w^3*w:=by gcongr
       _=_:=by ring
     have:G n*w≤ B/X n^120*w^4:=by
      calc G n*w≤1/X n^30*w:=by gcongr
       _=8/γ^3/X n^120*((X n^30*(γ/2))^3*w):=by field_simp;ring
       _≤ _:=by gcongr
     linarith [hp.bonus]
  ·
   have hb':b=!ℓ:=K3.eq_not_of_ne hb
   subst hb'
   have hspt:spt n s ℓ θ ((!ℓ) :: t):=⟨hsp,ha,t,rfl⟩
   rw [A09 hspt]
   have ho3:ct1 s ((!ℓ) :: t)=-ed ℓ (run s ((!ℓ) :: t)):=ae7 ℓ s t
   have g1:=h₁ n 15 (run s ((!ℓ) :: t)) ℓ hn1 (by norm_num) (by norm_num) he hld0 (by
    rw [B48,← Xhh];linarith [hp.ge])
   have g2:2*ld ℓ (run s ((!ℓ) :: t))/X n^90≤ B/X n^25*1:=by
    rw [A74,A58 (by positivity) (by positivity)]
    have g3:ld ℓ (run s ((!ℓ) :: t))*X n^25≤ C'*X n^90:=by
     calc _=ld ℓ (run s ((!ℓ) :: t))*X n^15*X n^10:=by ring
      _≤ C'*X n^80*X n^10:=by gcongr
      _=_:=by ring
    have:2*C'*X n^90≤ B*X n^90:=by gcongr
    linarith
   linarith
lemma cm7 (K:ℕ) (hK:1≤ K) (κ D:ℝ) (hκ:0 < κ) (hD:0 < D):∃ N:ℕ,
    ∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ:ℝ),N≤ n→ Early κ n s→ Start D n s ℓ →
      3≤ hz K n∧1/4≤ vE K n s ℓ θ (fun z=>if ff ℓ z then 1 else 0):=by
  obtain ⟨C,hC,N₀,h₀⟩:=near (κ+1) (by positivity)
  obtain ⟨N₁,hN1,h₁⟩:=room K κ
  obtain ⟨N₂,h₂⟩:=evX (max 3 (2*(D+2*C)))
  refine ⟨max N₀ (max N₁ N₂),fun n s ℓ θ hn he ⟨hs,l0,l1,l2⟩=>?_⟩
  simp only [A45] at hn
  obtain ⟨hn0,hn1,hn2⟩:=hn
  have hx:=h₂ n hn2
  simp only [A45] at hx
  obtain ⟨hx3,hx2⟩:=hx
  have hx1:1≤ X n:=by linarith
  have hcard:=(h₁ n s hn1 he).2.2
  have hH:3≤ hz K n:=by
    have g1:=be9 K n
    rw [X23] at g1
    have g2:X n≤ X n^40:=B28 hx1 (by norm_num)
    have g3:(1:ℝ)≤ K:=by exact_mod_cast hK
    have:(3:ℝ)≤ hz K n:=by nlinarith
    exact_mod_cast this
  refine ⟨hH,?_⟩
  have h1l:([!ℓ]:A8).length≤ s.cs7.card:=by rw [B45];omega
  have he0:Early (κ+1) n s:=⟨he.1,he.2.trans (by gcongr;linarith)⟩
  have he1:Early (κ+1) n (run s [!ℓ]):=ap5 he h1l (by
    rw [X23];simpa using A27 hx1)
  have hne:¬ (!ℓ)=ℓ:=by cases ℓ <;> simp
  have hdead:¬ ct2 s ℓ [!ℓ,!ℓ]:=fun ha=>by
    obtain ⟨ha1,p2⟩:=M8.1 ha
    have p1:=(M8.1 ha1).2
    have q1:=W2 ℓ (!ℓ) s []
    have q2:=W2 ℓ (!ℓ) s [!ℓ]
    rw [A08 hne] at q1 q2
    have u1:(0:ℝ)≤ used s [!ℓ]:=A04 _
    have u2:(0:ℝ)≤ used s [!ℓ,!ℓ]:=A04 _
    have e0:run s []=s:=rfl
    rw [e0] at q1
    have r1:=(h₀ n s (!ℓ) hn0 he0).1 (by
      rw [← ct0.P9 ℓ]
      change |ld ℓ (run s [!ℓ])| ≤ n
      rw [A75 p1];linarith)
    have r2:=(h₀ n (run s [!ℓ]) (!ℓ) hn0 he1).1 (by
      rw [← ct0.P9 ℓ]
      change |ld ℓ (run s [!ℓ,!ℓ])| ≤ n
      rw [A75 p2];linarith)
    have r1':=(A44.1 r1).1
    have r2':=(A44.1 r2).1
    have v1:(used s [!ℓ]:ℝ)=ct3 s (!ℓ):=rfl
    have v2:(used s [!ℓ,!ℓ]:ℝ)=ct3 (run s [!ℓ]) (!ℓ):=rfl
    have hm:=F7.br3 n
    have g:=U7 (i:=40) (j:=60) hx2 hx1 (by norm_num)
    rw [← Xn] at g
    rw [X23] at l2
    linarith
  have hstop:¬ cs9.live (E3 n s ℓ θ) 0 [!ℓ,!ℓ]:=fun h =>
    hdead (W0.1 (h _ A06 (A33 _))).2
  have hff:ff ℓ (cs9.stp (E3 n s ℓ θ) 0 [!ℓ,!ℓ]):=by
    have g1:=(cs9.as3 hstop).1
    have g2:=cs9.I7 (E3 n s ℓ θ) 0 [!ℓ,!ℓ]
    rcases A48.1 g2 with g | g
    · exact Or.inr g
    · rcases A48.1 g with g | g
      · exact Or.inl g
      · rw [A72.1 g] at g1;exact absurd g1 (bn2 _ _ _ _)
  obtain ⟨m,hm⟩:∃ m,hz K n=m+1+1:=⟨hz K n-2,by omega⟩
  unfold vE ex
  rw [hm,cs9.P8,K3.ac3 ℓ,cs9.P8 m [!ℓ],K3.ac3 ℓ]
  have hnn:∀ (j:ℕ) (h:A8),0≤ A9 j h (fun h =>
      (fun z=>if ff ℓ z then (1:ℝ) else 0) (cs9.stp (E3 n s ℓ θ) 0 h)):=fun j h =>
    cs9.D8 fun _ _=>by beta_reduce;split_ifs <;> norm_num
  have hone:1≤ A9 m [!ℓ,!ℓ] (fun h =>
      (fun z=>if ff ℓ z then (1:ℝ) else 0) (cs9.stp (E3 n s ℓ θ) 0 h)) :=
    cs9.af2 fun l _=>by
      beta_reduce
      rw [cs9.al3 hstop,A09 hff]
  have g1:=hnn (m+1) [ℓ]
  have g2:=hnn m [ℓ,!ℓ]
  linarith
set_option maxRecDepth 10000 in
lemma core (κ:ℝ) (hκ:0 < κ):∃ A:ℝ,0 < A∧ ∀ (K:ℕ) (D lam:ℝ),2≤ K→0 < D →
  0 < lam→ ∃ B:ℝ,0 < B∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ),N≤ n →
   Early κ n s→ Start D n s ℓ→ Ph lam n θ β →
   c₂/(8*X n^30)-A/(K*X n^30)-A*um n s/X n^50-B/X n^35 -
    B/X n^90*vE K n s ℓ θ (wrong n s ℓ) -
    B/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
    net K n s ℓ θ β:=by
 obtain ⟨A,hA,h₀⟩:=aw4 κ hκ
 refine ⟨4*A,by positivity,fun K D lam hK hD hlam=>?_⟩
 have hK1:1≤ K:=by omega
 obtain ⟨N₀,h₀⟩:=h₀ K hK
 obtain ⟨B₁,hB1,N₁,h₁⟩:=bz5 K κ hκ lam hlam
 obtain ⟨B₂,hB2,N₂,h₂⟩:=cd3 K κ hκ
 obtain ⟨C₃,hC3,N₃,h₃⟩:=mom K hK1 κ hκ
 obtain ⟨C₄,hC4,N₄,h₄⟩:=cj5 K hK1 κ hκ
 obtain ⟨N₅,h₅⟩:=cm7 K hK1 κ D hκ hD
 obtain ⟨N₆,h₆⟩:=evX 1
 refine ⟨B₁+(B₁*C₃+4*C₄+B₂*A+B₂*C₃+A),by positivity,
  max N₀ (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))),fun n s ℓ θ β hn he hst hp=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn0,hn1,hn2,hn3,hn4,hn5,hn6⟩:=hn
 have hx1:=h₆ n hn6
 have hx0:0 < X n:=by linarith
 have hg:O8 κ n s ℓ:=⟨he,hst.1,hst.2.1,hst.2.2.1⟩
 obtain ⟨a1,a2⟩:=h₀ n s ℓ θ hn0 hg
 have a3:=(h₃ n s ℓ θ hn3 hg).2.2
 have a4:=h₄ n s ℓ θ hn4 hg hp.le
 obtain ⟨hH,a5⟩:=h₅ n s ℓ θ hn5 he hst
 have hum:=aq1 n s
 have key:vE K n s ℓ θ (fun z=>G n*(if ff ℓ z then 1 else 0) -
    B₁/X n^90*wrong n s ℓ z-B₁/X n^120*wv ℓ z^4 -
    B₁/X n^25*(if spt n s ℓ θ z then 1 else 0) -
    4/X n^30*um n s*(if F9 n s ℓ θ z then 1 else 0) -
    4/X n^30*(if F9 n s ℓ θ z then I8 n s ℓ z else 0) -
    B₂/X n^30*(if F9 n s ℓ θ z then 1 else 0) -
    B₂/X n^110*wv ℓ z^4 -
    (if F9 n s ℓ θ z then W9 n s ℓ z else 0)) ≤
   vE K n s ℓ θ (fun z=>val n s ℓ θ β z-G n*wv ℓ z):=by
  refine F5 fun z hv=>?_
  have hw4:0≤ wv ℓ z^4:=by positivity
  have e1:0≤ B₂/X n^110*wv ℓ z^4:=by positivity
  by_cases ho:F9 n s ℓ θ z
  ·have hlen:=hv.aj6 ho
   have hff:¬ ff ℓ z:=by
    rintro (h | h) <;> rw [h] at hlen <;> simp at hlen <;> omega
   have hspt:¬ spt n s ℓ θ z:=fun h=>ho.1 h.1
   have hval:val n s ℓ θ β z=tk n (run s z):=by
    unfold val;rw [A08 (show ¬ spent n s θ z from ho.1),A09 ho.2]
   have:=h₂ n s ℓ z hn2 hg hv.len
   have hW:=W8 n s ℓ z
   have e2:0≤ B₁/X n^90*wrong n s ℓ z:=by positivity
   have e3:0≤ B₁/X n^120*wv ℓ z^4:=by positivity
   rw [hval]
   simp only [A09 ho,A08 hff,A08 hspt]
   linarith
  ·have:=h₁ n s ℓ θ β z hn1 hg hp hv ho
   have e4:G n*(if ff ℓ z then (1:ℝ) else 0)=if ff ℓ z then G n else 0:=by
    split_ifs <;> simp
   simp only [A08 ho]
   rw [e4]
   linarith
 have hnet:vE K n s ℓ θ (fun z=>val n s ℓ θ β z-G n*wv ℓ z)=net K n s ℓ θ β:=by
  rw [cg0,K6,cr3,A85,sub_zero]
  rfl
 rw [hnet] at key
 simp only [cg0,K6] at key
 have b1:=A00 a5 (be0 n)
 have b2:=A00 a3 (by positivity:0≤ B₁/X n^120)
 have b3:=A00 a1 (by positivity:0≤4/X n^30*um n s)
 have b4:=A00 a4 (by positivity:0≤4/X n^30)
 have b5:=A00 a1 (by positivity:0≤ B₂/X n^30)
 have b6:=A00 a3 (by positivity:0≤ B₂/X n^110)
 have hdiv:∀ (c:ℝ) (j:ℕ),0≤ c→35≤ j→ c/X n^j≤ c/X n^35:=fun c j hc hj =>
  B56 hc (by positivity) (A40 hx1 hj)
 have c1:G n*(1/4)=c₂/(8*X n^30):=by unfold G;ring
 have c2:B₁/X n^120*(C₃*X n^60)≤ B₁*C₃/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₁*C₃) 60 (by positivity) (by norm_num));field_simp
 have c3:4/X n^30*um n s*(A*(X n^20)⁻¹)=4*A*um n s/X n^50:=by
  field_simp
 have c4:4/X n^30*(C₄*(X n^5)⁻¹)=4*C₄/X n^35:=by field_simp
 have c5:B₂/X n^30*(A*(X n^20)⁻¹)≤ B₂*A/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₂*A) 50 (by positivity) (by norm_num));field_simp
 have c6:B₂/X n^110*(C₃*X n^60)≤ B₂*C₃/X n^35:=by
  refine A19 (A61 ?_) (hdiv (B₂*C₃) 50 (by positivity) (by norm_num));field_simp
 have c7:A*(X n^40)⁻¹≤ A/X n^35:=by
  rw [← A83];exact hdiv A 40 hA.le (by norm_num)
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 have c8:A/(K*X n^30)≤4*A/(K*X n^30):=by gcongr;linarith
 have hW0:0≤ vE K n s ℓ θ (wrong n s ℓ):=aj3 fun z _=>W8 n s ℓ z
 have hS0:0≤ vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) :=
  aj3 fun z _=>by split_ifs <;> norm_num
 set E:=B₁*C₃+4*C₄+B₂*A+B₂*C₃+A with hE
 have hE0:0≤ E:=by positivity
 have hEe:E/X n^35=B₁*C₃/X n^35+4*C₄/X n^35+B₂*A/X n^35 +
   B₂*C₃/X n^35+A/X n^35:=by rw [hE];ring
 have d1:E/X n^35≤(B₁+E)/X n^35:=by gcongr;linarith
 have d2:B₁/X n^90*vE K n s ℓ θ (wrong n s ℓ) ≤
   (B₁+E)/X n^90*vE K n s ℓ θ (wrong n s ℓ):=by gcongr;linarith
 have d3:B₁/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) ≤
   (B₁+E)/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0):=by
  gcongr;linarith
 linarith
lemma pair:∃ K₀:ℕ,2≤ K₀∧ ∃ κ':ℝ,0 < κ'∧ ∀ (K:ℕ) (κ D lam:ℝ),K₀≤ K→0 < κ →
  0 < D→0 < lam→ ∃ C:ℝ,0 < C∧ ∃ N:ℕ,∀ (n:ℕ) (s:cs8) (ℓ:Bool) (θ β:ℝ),
   N≤ n→ Early κ n s→ Start D n s ℓ→ Ph lam n θ β →
   (Early 2 n s→ um n s≤ κ'*X n^20 →
    c₂/(16*X n^30) -
     C/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
     net K n s ℓ θ β) ∧
   -(C/X n^30*(1+um n s*(X n^20)⁻¹)) -
     C/X n^25*vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then 1 else 0) ≤
     net K n s ℓ θ β:=by
 obtain ⟨A,hA,hc⟩:=core 2 (by norm_num)
 have hc2:=Y5
 refine ⟨max 2 ⌈64*A/c₂⌉₊,A07 _ _,min 1 (c₂/(64*A)),by positivity,
  fun K κ D lam hK hκ hD hlam=>?_⟩
 have hK2:2≤ K:=(A07 _ _).trans hK
 have hKA:64*A/c₂≤ K:=Nat.ceil_le.1 ((A03 _ _).trans hK)
 have hK0:(0:ℝ) < K:=by exact_mod_cast (by omega:0 < K)
 obtain ⟨B,hB,N₁,h₁⟩:=hc K D lam hK2 hD hlam
 obtain ⟨A',hA',hc'⟩:=core κ hκ
 obtain ⟨B',hB',N₂,h₂⟩:=hc' K D lam hK2 hD hlam
 obtain ⟨C₃,hC3,N₃,h₃⟩:=by7 K (by omega) 2 (by norm_num)
 obtain ⟨C₄,hC4,N₄,h₄⟩:=cd4 K (by omega) κ hκ
 obtain ⟨N₅,h₅⟩:=evX (max 1 (32*(B+B*C₃)/c₂))
 refine ⟨B+A'+B'+B'*C₄,by positivity,max N₁ (max N₂ (max N₃ (max N₄ N₅))),
  fun n s ℓ θ β hn he hst hp=>?_⟩
 simp only [A45] at hn
 obtain ⟨hn1,hn2,hn3,hn4,hn5⟩:=hn
 have hx:=h₅ n hn5
 simp only [A45] at hx
 obtain ⟨hx1,hx2⟩:=hx
 have hx0:0 < X n:=by linarith
 have hum:=aq1 n s
 set p:=vE K n s ℓ θ (fun z=>if spt n s ℓ θ z then (1:ℝ) else 0) with hpp
 have hp0:0≤ p:=aj3 fun z _=>by split_ifs <;> norm_num
 constructor
 ·intro he2 hu
  have g:=h₁ n s ℓ θ β hn1 he2 hst hp
  have hg:O8 2 n s ℓ:=⟨he2,hst.1,hst.2.1,hst.2.2.1⟩
  have hu1:um n s≤ X n^20:=hu.trans
   (B83 (by positivity) (A80 _ _))
  have hw:=A00 (h₃ n s ℓ θ hn3 hg hu1 hp.le)
   (by positivity:0≤ B/X n^90)
  have e1:B/X n^90*(C₃*X n^55)=B*C₃/X n^35:=by field_simp
  have e2:A/(K*X n^30)≤ c₂/64/X n^30:=by
   rw [A17 hc2] at hKA
   rw [← div_div]
   refine A79 ?_ (by positivity)
   rw [A17 hK0];linarith
  have e3:A*um n s/X n^50≤ c₂/64/X n^30:=by
   have h6:um n s≤ c₂/(64*A)*X n^20:=hu.trans
    (A01 (A69 _ _) (by positivity))
   calc A*um n s/X n^50≤ A*(c₂/(64*A)*X n^20)/X n^50:=by gcongr
    _=_:=by field_simp
  have e4:B/X n^35+B*C₃/X n^35≤ c₂/32/X n^30:=by
   rw [← C13,A58 (by positivity) (by positivity)]
   have g1:=U7 (i:=30) (j:=35) hx2 hx1 (by norm_num)
   rw [A50,A17 hc2] at g1
   linarith
  have e5:c₂/(8*X n^30)=4*(c₂/32/X n^30):=by field_simp;norm_num
  have e6:c₂/(16*X n^30)=2*(c₂/32/X n^30):=by field_simp;norm_num
  have e7:c₂/64/X n^30=1/2*(c₂/32/X n^30):=by field_simp;norm_num
  have e8:B/X n^25*p≤(B+A'+B'+B'*C₄)/X n^25*p:=by
   have:0≤ B'*C₄:=by positivity
   gcongr;linarith
  rw [e1] at hw;rw [e7] at e2 e3;rw [e5] at g;rw [e6]
  linarith
 ·have g:=h₂ n s ℓ θ β hn2 he hst hp
  have hg:O8 κ n s ℓ:=⟨he,hst.1,hst.2.1,hst.2.2.1⟩
  have hw:=A00 (h₄ n s ℓ θ hn4 hg) (by positivity:0≤ B'/X n^90)
  have e1:B'/X n^90*(C₄*X n^60)=B'*C₄/X n^30:=by field_simp
  have hBC:0≤ B'*C₄:=by positivity
  have e2:A'/(K*X n^30)≤ A'/X n^30:=by
   refine B56 hA'.le (by positivity) ?_
   have:(1:ℝ)≤ K:=by exact_mod_cast (by omega:1≤ K)
   nlinarith [B63 hx0 30]
  have e3:A'*um n s/X n^50=A'/X n^30*(um n s*(X n^20)⁻¹):=by field_simp
  have e4:B'/X n^35≤ B'/X n^30 :=
   B56 hB'.le (by positivity) (A40 hx1 (by norm_num))
  have e8:B'/X n^25*p≤(B+A'+B'+B'*C₄)/X n^25*p:=by
   gcongr;linarith
  have hu0:0≤ um n s*(X n^20)⁻¹:=by positivity
  have e5:A'/X n^30*(um n s*(X n^20)⁻¹) ≤
    (B+A'+B'+B'*C₄)/X n^30*(um n s*(X n^20)⁻¹):=by
   gcongr;linarith
  have e6:(B+A'+B'+B'*C₄)/X n^30 =
   B/X n^30+A'/X n^30+B'/X n^30+B'*C₄/X n^30:=by ring
  have e7:0≤ B/X n^30:=by positivity
  have e9:0≤ c₂/(8*X n^30):=by positivity
  rw [e1] at hw
  rw [mul_add,A74]
  linarith
end bd7
open bd7 B9 in
lemma visitNet:bj5:=by
 obtain ⟨K₀,hK0,κ',hκ',H⟩:=pair
 refine ⟨K₀,by omega,fun K hK κ D hκ hD=>⟨κ',hκ',?_,fun lam hlam hlam1=>?_⟩⟩
 ·obtain ⟨C,hC,N,h⟩:=H K κ D 1 hK (by linarith) hD B50
  obtain ⟨N₁,h₁⟩:=evX 1
  refine ⟨C,hC,max N N₁,fun n s ℓ hn he hst=>?_⟩
  have hx0:0 < X n:=by linarith [h₁ n ((A03 _ _).trans hn)]
  have hh0:0 < hh n:=by rw [Xhh];positivity
  have hp:Ph 1 n (hh n) 0:=⟨A12,by linarith,by linarith,A12,by
   rw [A91 hh0.le];linarith⟩
  have hz:vE K n s ℓ (hh n) (fun z=>if spt n s ℓ (hh n) z then (1:ℝ) else 0)=0:=by
   refine (af3 (g:=fun _=>(0:ℝ)) fun z _=>A08 ?_).trans (M6 0)
   rintro ⟨h1,h2,t,rfl⟩
   have:=B9.ag6 (E0 hst.2.1 h2)
   linarith [h1.2.2]
  have key:=h n s ℓ (hh n) 0 ((A07 _ _).trans hn) he hst hp
  rw [hz,A85,sub_zero,sub_zero] at key
  rw [X13,bk6,Xs]
  exact key
 ·obtain ⟨C,hC,N,h⟩:=H K κ D lam hK (by linarith) hD hlam
  obtain ⟨N₁,h₁⟩:=evX 1
  refine ⟨C,hC,max N N₁,fun n s ℓ hn he hst=>?_⟩
  have hx0:0 < X n:=by linarith [h₁ n ((A03 _ _).trans hn)]
  have hh0:0 < hh n:=by rw [Xhh];positivity
  have hl0:0 < lam*hh n:=by positivity
  have hl1:lam*hh n≤ hh n:=B83 hh0.le hlam1
  have hp:Ph lam n (-lam*hh n) (lam*hh n):=⟨by linarith,by linarith,by linarith,
   hl0.le,by rw [B07 (by linarith)];linarith⟩
  intro p
  have hpp:vE K n s ℓ (-lam*hh n) (fun z=>if spt n s ℓ (-lam*hh n) z then (1:ℝ) else 0)
    ≤ p:=F5 fun z _=>by
   by_cases h1:spt n s ℓ (-lam*hh n) z
   ·rw [A09 h1,A09 h1.1]
   ·rw [A08 h1];split_ifs <;> norm_num
  have hm:=A00 hpp (by positivity:0≤ C/X n^25)
  obtain ⟨k1,k2⟩:=h n s ℓ _ _ ((A07 _ _).trans hn) he hst hp
  rw [X13,bk6,Xs,cr6,← A83]
  exact ⟨fun a b=>by linarith [k1 a b],by linarith⟩
end TwoBasket
end

/- Part: Final -/
noncomputable section
namespace TwoBasket
open OMA.S_oeis_a391791 (U)
lemma bw2:bk0:=token_of visitNet
lemma ay4:∃ N:ℕ,∀ n≥ N,
  U (n-1) ((Finset.Icc 1 n).erase (mid n)) (mid n) 0 <
   U (n-1) ((Finset.Icc 1 n).erase (mid n-1)) (mid n-1) 0 :=
 ba6 p_bound bw2 bq8
lemma conjecture_false:¬ ∀ n:ℕ,9 < n→ ∀ c∈ Finset.Icc 1 n,
  U (n-1) ((Finset.Icc 1 n).erase c) c 0 ≤
   U (n-1) ((Finset.Icc 1 n).erase ((n+3)/2)) ((n+3)/2) 0 :=
 aq6 ay4
end TwoBasket
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a391791.main) := by
  intro h
  exact TwoBasket.conjecture_false h
