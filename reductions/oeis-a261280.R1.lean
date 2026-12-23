import OMAStatements.S_oeis_a261280

/-!
# Successive partitions, a finite gap-weight model and a certified numerical comparison

Sudharsan Rajendiran registered Václav Kotěšovec's 2015 conjecture in #76084.
The higher Bell generating series and Stirling recurrences are due to Heinz and
Kruchinin. The gap representation is from Mapika's adjacent-height work (#100390).
The finite partition-chain identification and the degree-36 numerical certificate
are developed in the accompanying manuscript and Lean companions.
https://github.com/Mapika/open-math-agents/tree/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio

The first hypothesis asks for convergence of a normalized explicit finite weighted
sum over gap words. The second asks for an error estimate against a particular
finite Gamma sum. The partition-chain bijections, gap enumeration, Stirling
normalization and decimal enclosure are proved in this file.
-/
namespace BellRecurrence
/-- Stirling numbers of the second kind. -/
private def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

/-- `Tl m n` is Kruchinin's T(n, m+1). -/
private def Tl : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ i ∈ Finset.Icc 1 n, S2 n i * Tl m i

end BellRecurrence

namespace HigherBell
open PowerSeries Finset
noncomputable section

private def step : PowerSeries ℚ := exp ℚ-1
private def tree : ℕ → PowerSeries ℚ
  | 0 => X
  | h+1 => step.subst (tree h)

theorem step_zero : constantCoeff step=0 := by simp [step]

theorem tree_zero (h:ℕ) : constantCoeff (tree h)=0 := by
  induction h with
  | zero => simp [tree]
  | succ h ih => exact constantCoeff_subst_eq_zero ih step step_zero

theorem tree_has (h:ℕ) : HasSubst (tree h) := .of_constantCoeff_zero' (tree_zero h)
theorem step_has : HasSubst step := .of_constantCoeff_zero' step_zero

theorem tree_right (h:ℕ) : tree (h+1)=(tree h).subst step := by
  induction h with
  | zero => simp [tree,subst_X step_has]
  | succ h ih =>
    calc
      tree ((h+1)+1) = step.subst (tree (h+1)) := rfl
      _ = step.subst ((tree h).subst step : PowerSeries ℚ) := by rw [ih]
      _ = (tree (h+1)).subst step := (subst_comp_subst_apply (R:=ℚ) (S:=ℚ) (T:=ℚ) (tree_has h) step_has step).symm

private def jet (f:PowerSeries ℚ) (n:ℕ) : ℚ := n.factorial * coeff n f

theorem jet_deriv (f:PowerSeries ℚ) (n:ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  rw [jet,jet,coeff_derivative,Nat.factorial_succ];push_cast;ring

end
end HigherBell

namespace HigherBell
open BellRecurrence Finset PowerSeries
noncomputable section

private theorem step_deriv : derivative ℚ step = step+1 := by simp [step,derivative_exp]

theorem stirling_jet (n i : ℕ) :
    jet (step^i) n = (i.factorial:ℚ)*(S2 n i : ℚ) := by
  induction n generalizing i with
  | zero => cases i <;> simp [jet,coeff_zero_eq_constantCoeff_apply,step_zero,S2]
  | succ n ih =>
    cases i with
    | zero => simp [jet,coeff_one,S2]
    | succ i =>
      have D : derivative ℚ (step^(i+1)) =
          (i+1) • (step^(i+1)+step^i) := by
        rw [PowerSeries.derivative_pow,step_deriv]
        simp [nsmul_eq_mul,pow_succ];ring
      rw [←jet_deriv,D]
      have A : jet ((i+1) • (step^(i+1)+step^i)) n =
        ((i:ℚ)+1)*(jet (step^(i+1)) n+jet (step^i) n) := by
        unfold jet
        rw [map_nsmul, map_add]
        simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring
      rw [A,ih,ih,S2,Nat.factorial_succ]
      push_cast
      ring

theorem jet_subst_step (g:PowerSeries ℚ) (n:ℕ) (hn:0<n) :
    jet (g.subst step) n = ∑ i ∈ Icc 1 n, (S2 n i : ℚ)*jet g i := by
  have sf : Function.support (fun i:ℕ=>coeff i g • coeff n (step ^ i)) ⊆ (Icc 1 n : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_cases i0 : i=0
    · subst i;simp [coeff_one,hn.ne'] at hi
    refine ⟨by omega,?_⟩
    by_contra! h
    have ord := le_order_pow_of_constantCoeff_eq_zero i step_zero
    have nlt : (n:ℕ∞) < (i:ℕ∞) := by exact_mod_cast h
    have e := coeff_of_lt_order (R:=ℚ) n (lt_of_lt_of_le nlt ord)
    simp [e] at hi
  rw [jet,coeff_subst' step_has,finsum_eq_sum_of_support_subset _ sf,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul,jet]
  have H:=stirling_jet n i
  unfold jet at H
  linear_combination coeff i g * H

theorem Tl_coeff (h n : ℕ) (hn:0<n) :
    (Tl h n : ℚ) = (n.factorial:ℚ)*coeff n (tree (h+1)) := by
  change _ = jet _ n
  induction h generalizing n with
  | zero =>
    simp only [tree,X_subst,step,jet,map_sub,coeff_one,if_neg hn.ne',sub_zero,coeff_exp,Tl]
    simp [Nat.factorial_ne_zero]
  | succ h ih =>
    rw [tree_right (h+1),jet_subst_step _ n hn,Tl,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_mul,ih _ (mem_Icc.mp hi).1]

end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section
private def past {n h : ℕ} (w : Fin n → Fin h) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i<j ∧ w i=w j ∧ ∀ l, i<l → l<j → w i≤w l
private def gapWeight {n h : ℕ} (w : Fin n → Fin h) : ℝ := ∏ j, 2/((past w j).card+2)
private def gapSum (n h : ℕ) : ℝ := ∑ w : Fin n → Fin h, gapWeight w
end
end HigherBell

namespace HigherBell
open Finset
open scoped BigOperators Classical
noncomputable section

-- The word argument here lists the earlier gaps in reverse index order.
private def seen (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::v => if b<a then 0 else seen a v + if a=b then 1 else 0

private def revPay : List ℕ → ℝ
  | [] => 1
  | a::v => (2/((seen a v : ℝ)+2))*revPay v

private def pay (v : List ℕ) : ℝ := revPay v.reverse

theorem seen_zero (u : List ℕ) : seen 0 u = u.count 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => by_cases ha : a=0 <;> simp [seen,ih,ha,Ne.symm]

theorem seen_succ (a : ℕ) (v : List ℕ) : seen (a+1) (v.map Nat.succ) = seen a v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [seen,ih]

theorem seen_cut (a : ℕ) (v u : List ℕ) : seen (a+1) (v.map Nat.succ ++ 0::u) = seen a v := by
  induction v with
  | nil => simp [seen]
  | cons b v ih => simp [seen,ih]

theorem revPay_succ (v : List ℕ) : revPay (v.map Nat.succ)=revPay v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [revPay,seen_succ,ih]

theorem revPay_cut (v u : List ℕ) : revPay (v.map Nat.succ ++ 0::u)=revPay v*(2/((u.count 0:ℝ)+2))*revPay u := by
  induction v with
  | nil => simp [revPay,seen_zero]
  | cons a v ih => simp [revPay,seen_cut,ih]; ring

theorem pay_succ (v : List ℕ) : pay (v.map Nat.succ)=pay v := by
  simp [pay,← List.map_reverse,revPay_succ]

theorem pay_cut (u v : List ℕ) : pay (u++[0]++v.map Nat.succ) = pay u*(2/((u.count 0:ℝ)+2))*pay v := by
  simp [pay,← List.map_reverse,revPay_cut,List.append_assoc];ring

theorem seen_ofFn {h n : ℕ} (w : Fin n → Fin h) (a : ℕ) :
    seen a (List.ofFn (fun j=>(w j).val)).reverse =
    (univ.filter fun i => (w i).val=a ∧ ∀ l, i<l → a≤(w l).val).card := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,seen]
    rw [ih (fun i=>w i.castSucc),Finset.card_filter,Finset.card_filter,Fin.sum_univ_castSucc]
    have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
    simp [Fin.forall_fin_succ',H]
    by_cases ha : (w (Fin.last n)).val<a
    · simp [ha,not_le.mpr ha,Nat.ne_of_lt ha]
    · simp [ha,le_of_not_gt ha,eq_comm]

theorem past_last {h n : ℕ} (w : Fin (n+1) → Fin h) :
    (past w (Fin.last n)).card = seen (w (Fin.last n)).val
      (List.ofFn (fun i : Fin n => (w i.castSucc).val)).reverse := by
  rw [show (List.ofFn (fun i : Fin n => (w i.castSucc).val)) = List.ofFn (fun i=>( (fun x : Fin n => w x.castSucc) i).val) by rfl,
    seen_ofFn (fun i : Fin n => w i.castSucc)]
  simp only [past,Finset.card_filter,Fin.sum_univ_castSucc,Fin.castSucc_lt_last,Fin.forall_fin_succ',
    Fin.castSucc_lt_castSucc_iff,lt_self_iff_false,forall_const,false_implies,implies_true,and_true,
    true_and,false_and,ite_false,add_zero,Fin.val_inj,Fin.le_def]
  apply sum_congr rfl
  intro i _
  by_cases he : w i.castSucc=w (Fin.last n) <;> simp [he]

theorem past_cast {h n : ℕ} (w : Fin (n+1) → Fin h) (j:Fin n) :
    (past w j.castSucc).card=(past (fun i : Fin n=>w i.castSucc) j).card := by
  have H (i:Fin n) : ¬ (Fin.last n < i.castSucc) := not_lt.mpr (Fin.le_last _)
  simp [past,Finset.card_filter, -Finset.sum_boole, Fin.sum_univ_castSucc,Fin.forall_fin_succ',H]

theorem pay_ofFn {h n : ℕ} (w:Fin n→Fin h) :
    pay (List.ofFn fun i => (w i).val)=gapWeight w := by
  induction n with
  | zero => simp [pay,revPay,gapWeight]
  | succ n ih =>
    rw [pay,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,revPay]
    rw [←past_last,gapWeight,Fin.prod_univ_castSucc]
    have E := ih (fun i:Fin n=>w i.castSucc)
    unfold pay gapWeight at E
    rw [E]
    simp_rw [past_cast]
    ring
end
end HigherBell

namespace HigherBell
open Finset
private noncomputable def sc (h n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ∑ w : Fin n → Fin h, f (List.ofFn fun j => (w j).val)

@[simp] theorem sc_empty (h : ℕ) (f : List ℕ → ℝ) : sc h 0 f = f [] := by simp [sc]

theorem sc_add (h n : ℕ) (f g : List ℕ → ℝ) :
    sc h n (fun u => f u + g u) = sc h n f + sc h n g := by simp [sc, sum_add_distrib]

theorem sc_snoc (h n : ℕ) (f : List ℕ → ℝ) :
    sc h (n+1) f = sc h n (fun u => ∑ j : Fin h, f (u++[j.val])) := by
  unfold sc
  rw [←(Fin.snocEquiv (fun _ : Fin (n+1) => Fin h)).sum_comp
    (fun w => f (List.ofFn fun j => (w j).val)), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro j _
  change f (List.ofFn fun i => (Fin.snoc (α:=fun _ : Fin (n+1) => Fin h) w j i).val) = _
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- Classify a word by the position of its last zero; its suffix uses only positive letters. -/
theorem sc_last_zero (h n : ℕ) (f : List ℕ → ℝ) :
    sc (h+1) n f = sc h n (fun v => f (v.map Nat.succ)) +
      ∑ i ∈ range n, sc (h+1) i (fun u => sc h (n-1-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let J (u : List ℕ) := ∑ j : Fin h, f (u++[j.val+1])
    have last : sc (h+1) (n+1) f = sc (h+1) n (fun u => f (u++[0])) + sc (h+1) n J := by
      rw [sc_snoc,←sc_add]
      congr 1; funext u
      rw [Fin.sum_univ_succ]; rfl
    rw [last, ih J, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self,sc_empty,List.map_nil,List.append_nil]
    have first : sc h n (fun v => J (v.map Nat.succ)) = sc h (n+1) (fun v => f (v.map Nat.succ)) := by
      rw [sc_snoc]
      congr 1
      funext v
      simp [J]
    rw [first]
    have body (i : ℕ) (hi : i ∈ range n) :
        sc (h+1) i (fun u => sc h (n-1-i) (fun v => J (u++[0]++v.map Nat.succ))) =
        sc (h+1) i (fun u => sc h (n-i) (fun v => f (u++[0]++v.map Nat.succ))) := by
      have hin := mem_range.mp hi
      have hi' : n-i=(n-1-i)+1 := by omega
      rw [hi']
      congr 1
      funext u
      rw [sc_snoc]
      congr 1
      funext v
      simp [J,List.append_assoc]
    rw [sum_congr rfl body]
    ring
end HigherBell

namespace HigherBell
open PowerSeries Finset
open scoped BigOperators Classical
noncomputable section

private def tier (h k n : ℕ) : ℝ := (coeff (n+1) (tree h ^ (k+1)):ℚ) / ((k+1).factorial:ℝ)

theorem ordered (h n : ℕ) : (coeff (n+1) (tree (h+1)):ℚ) = ∑ k ∈ range (n+1), tier h k n := by
  have sf : Function.support (fun i:ℕ => coeff i step • coeff (n+1) (tree h ^i)) ⊆ (range (n+2) : Finset ℕ) := by
    intro i hi
    rw [Function.mem_support] at hi
    simp only [mem_range,mem_coe]
    by_contra! hi'
    have hi'' : ((n+1:ℕ):ℕ∞)<(i:ℕ∞) := by exact_mod_cast (show n+1 < i from by omega)
    have hh:=coeff_of_lt_order (R:=ℚ) (n+1) (lt_of_lt_of_le hi'' (le_order_pow_of_constantCoeff_eq_zero i (tree_zero h)))
    simp [hh] at hi
  rw [tree,coeff_subst' (tree_has h),finsum_eq_sum_of_support_subset _ sf,sum_range_succ']
  simp [step,coeff_one,coeff_exp,smul_eq_mul,tier,div_eq_inv_mul]

theorem tier_zero (h n : ℕ) : tier h 0 n = (coeff (n+1) (tree h) : ℚ) := by simp [tier]

theorem coeff_step_product (f g : PowerSeries ℚ) (hf : constantCoeff f=0) (hg : constantCoeff g=0) (n:ℕ) :
    coeff (n+1) (f*g) = ∑ i ∈ range n, coeff (i+1) f * coeff ((n-1-i)+1) g := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff_apply,hf,zero_mul,add_zero]
  rw [sum_range_succ]
  simp only [Nat.sub_self,coeff_zero_eq_constantCoeff_apply,hg,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  have : n+1-(i+1)=(n-1-i)+1 := by have := mem_range.mp hi;omega
  rw [this]

theorem tier_succ (h k n:ℕ) :
    tier h (k+1) n = ∑ i ∈ range n, tier h k i / ((k:ℝ)+2) * (coeff ((n-1-i)+1) (tree h):ℚ) := by
  have hc : constantCoeff (tree h^(k+1))=0 := by simp [tree_zero]
  rw [tier,pow_succ,coeff_step_product _ _ hc (tree_zero h),Rat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [tier,Nat.factorial_succ (k+1),Rat.cast_mul]
  push_cast
  field_simp
  ring
end
end HigherBell

namespace HigherBell
open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

private def fee (u:List ℕ) : ℝ := pay u / 2^u.length
theorem fee_succ (v:List ℕ) : fee (v.map Nat.succ)=fee v := by simp [fee,pay_succ]
theorem fee_cut (u v:List ℕ) : fee (u++[0]++v.map Nat.succ)=fee u / ((u.count 0:ℝ)+2) * fee v := by
  unfold fee
  rw [pay_cut]
  simp [pow_add,pow_succ]
  ring

theorem zeros_succ (v : List ℕ) : (v.map Nat.succ).count 0=0 := by
  induction v with | nil => rfl | cons a v ih => simp [ih]

private def part (h k n:ℕ) := sc (h+1) n (fun u=>if u.count 0=k then fee u else 0)

theorem part_zero (h n:ℕ) : part h 0 n=sc h n fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,fee_succ,if_true,List.count_append,List.count_singleton_self,add_zero,Nat.add_one_ne_zero,if_false]
  simp [sc]

theorem part_succ (h k n:ℕ) : part h (k+1) n =
    ∑ i ∈ range n, part h k i / ((k:ℝ)+2) * sc h (n-1-i) fee := by
  rw [part,sc_last_zero]
  simp only [zeros_succ,Nat.zero_ne_add_one,ite_false,sc,Finset.sum_const_zero,zero_add,List.count_append,
    List.count_singleton_self,add_zero,Nat.add_right_cancel_iff,fee_cut]
  apply sum_congr rfl
  intro i _
  simp only [part,sc,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases he : (List.ofFn fun j => ((w j):ℕ)).count 0=k
  · simp [he,Finset.mul_sum]
  · simp [he]

theorem sum_part (h n:ℕ) : sc (h+1) n fee = ∑ k ∈ range (n+1), part h k n := by
  simp only [part,sc]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hc : (List.ofFn fun i => ((w i):ℕ)).count 0 ≤ n := by simpa using List.count_le_length (a:=0) (l:=List.ofFn fun i => ((w i):ℕ))
  simp [Finset.sum_ite_eq,hc]

theorem mass_tree (h n:ℕ) : sc h n fee = (coeff (n+1) (tree h):ℚ) := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => simp [fee,pay,revPay,tree]
    | succ n => simp [sc,tree,coeff_X]
  | succ h ih =>
    have byCount (k n : ℕ) : part h k n=tier h k n := by
      induction k generalizing n with
      | zero => rw [part_zero,ih,tier_zero]
      | succ k kh =>
        rw [part_succ,tier_succ]
        apply sum_congr rfl
        intro i _
        rw [kh,ih]
    rw [sum_part,ordered]
    exact sum_congr rfl (fun k _ => byCount k n)

theorem gap_tree (n h : ℕ) : (coeff (n+1) (tree h) : ℚ) = gapSum n h / 2^n := by
  rw [←mass_tree]
  simp [sc,fee,pay_ofFn,gapSum,Finset.sum_div]
end
end HigherBell

namespace BellChains
noncomputable section
open Finset
private abbrev Parts (α : Type) [Fintype α] [DecidableEq α] := Finpartition (Finset.univ : Finset α)
private abbrev Chain (h : ℕ) (α : Type) [Preorder α] := {f : Fin h → α // Antitone f}

section Parts
variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev rel (P : Parts α) := Setoid.ker P.part

private theorem rel_iff (P : Parts α) (a b : α) : rel P a b ↔ b ∈ P.part a := by
  rw [P.mem_part_iff_part_eq_part (by simp) (by simp)]
  exact eq_comm

private theorem refine_iff (P Q : Parts α) : P ≤ Q ↔ rel P ≤ rel Q := by
  constructor
  · intro h a b hab
    obtain ⟨c,hc,hc'⟩ := h (P.part_mem.2 (Finset.mem_univ a))
    apply (rel_iff Q a b).2
    rw [Q.part_eq_of_mem hc (hc' (P.mem_part (by simp)))]
    exact hc' ((rel_iff P a b).1 hab)
  · intro h b hb
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    refine ⟨Q.part a, by simp, fun x hx => (rel_iff Q a x).1 (h ((rel_iff P a x).2 ?_))⟩
    rwa [P.part_eq_of_mem hb ha]

private def partsSetoid : Parts α ≃o Setoid α := by
  classical
  have inv (r : Setoid α) : rel (Finpartition.ofSetoid r) = r := by
    apply Setoid.ext
    intro a b
    rw [rel_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  exact
    { toFun := rel
      invFun := fun r => Finpartition.ofSetoid r
      left_inv := fun p => le_antisymm
        ((refine_iff _ _).2 (inv (rel p)).le) ((refine_iff _ _).2 (inv (rel p)).ge)
      right_inv := inv
      map_rel_iff' := (refine_iff _ _).symm }

private def partsQuotient (P : Parts α) : Quotient (partsSetoid P) ≃ P.parts := by
  let f (a : α) : P.parts := ⟨P.part a, by simp⟩
  have surj : Function.Surjective f := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    exact ⟨a, Subtype.ext (P.part_eq_of_mem hb ha)⟩
  have e : partsSetoid P = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    change P.part a = P.part b ↔ f a = f b
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (Quotient.congrRight (Setoid.ext_iff.mp e)).trans (Setoid.quotientKerEquivOfSurjective f surj)
end Parts

private def relabel {α β : Type} (e : α ≃ β) : Setoid α ≃o Setoid β where
  toFun r := r.comap e.symm
  invFun r := r.comap e
  left_inv r := by ext a b; simp [Setoid.comap_rel]
  right_inv r := by ext a b; simp [Setoid.comap_rel]
  map_rel_iff' := by
    intro r s
    change (r.comap e.symm ≤ s.comap e.symm) ↔ r ≤ s
    constructor
    · intro h a b hab
      simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using
        @h (e a) (e b) (by simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using hab)
    · exact fun h a b hab => h hab

private def chainCongr {α β : Type} [Preorder α] [Preorder β] (h : ℕ) (e : α ≃o β) :
    Chain h α ≃ Chain h β where
  toFun f := ⟨fun i => e (f.val i), e.monotone.comp_antitone f.property⟩
  invFun f := ⟨fun i => e.symm (f.val i), e.symm.monotone.comp_antitone f.property⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

private theorem anti_congr {α : Type} [Preorder α] {a b : α} (h : ℕ) (e : a = b) :
    HEq (@Antitone (Fin h) {x : α // a ≤ x} _ _) (@Antitone (Fin h) {x : α // b ≤ x} _ _) := by
  subst b; rfl

private def chainSnoc {α : Type} [Preorder α] (h : ℕ) :
    Chain (h+1) α ≃ Σ p : α, Chain h {q : α // p ≤ q} where
  toFun f := ⟨f.val (Fin.last h), ⟨fun i => ⟨f.val i.castSucc, f.property (Fin.le_last _)⟩,
    fun i j hij => f.property (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
  invFun u := ⟨Fin.snoc (fun i => (u.2.val i).val) u.1, by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_refl _
      | cast i => simpa using (u.2.val i).property
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (Fin.not_le.mpr (Fin.castSucc_lt_last j) hij)
      | cast i => simpa using u.2.property (show i ≤ j by simpa using hij)⟩
  left_inv f := by
    apply Subtype.ext; funext i; induction i using Fin.lastCases <;> simp
  right_inv u := by
    rcases u with ⟨p,f⟩
    apply Sigma.ext (by simp)
    apply (Subtype.heq_iff_coe_heq (by simp) (anti_congr h (by simp))).mpr
    apply Function.hfunext (by rfl)
    intro i j hij
    have := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_heq (by simp) (by simp)).mpr
    simp

private def peel (h : ℕ) (α : Type) :
    Chain (h+1) (Setoid α) ≃ Σ r : Setoid α, Chain h (Setoid (Quotient r)) :=
  (chainSnoc h).trans (Equiv.sigmaCongrRight fun r => chainCongr h (Setoid.correspondence r))

end
end BellChains

namespace BellChains
noncomputable section
variable {α : Type}

private def classLabel (r : Setoid α) (q : Option (Quotient r)) : Option α → Option (Quotient r)
  | none => q
  | some x => some (Quotient.mk r x)

private abbrev extend (r : Setoid α) (q : Option (Quotient r)) := Setoid.ker (classLabel r q)

theorem restrict_extend (r : Setoid α) (q : Option (Quotient r)) :
    (extend r q).comap some = r := by
  apply Setoid.ext
  intro x y
  change some (Quotient.mk r x) = some (Quotient.mk r y) ↔ r x y
  rw [Option.some.injEq, Quotient.eq]

theorem extend_inj (r : Setoid α) (p q : Option (Quotient r)) (h : extend r p = extend r q) :
    p = q := by
  have eqs (x : α) : p = some (Quotient.mk r x) ↔ q = some (Quotient.mk r x) :=
    Setoid.ext_iff.mp h none (some x)
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some b =>
      induction b using Quotient.inductionOn with | _ x =>
        exact (eqs x).2 rfl
  | some a =>
    induction a using Quotient.inductionOn with | _ x =>
      exact ((eqs x).1 rfl).symm

private def extendEquiv : (Σ r : Setoid α, Option (Quotient r)) ≃ Setoid (Option α) :=
  Equiv.ofBijective (fun p => extend p.1 p.2) (by
    constructor
    · rintro ⟨r,p⟩ ⟨s,q⟩ h
      have h' := congrArg (fun z : Setoid (Option α) => z.comap some) h
      change (extend r p).comap some = (extend s q).comap some at h'
      rw [restrict_extend, restrict_extend] at h'
      subst s
      exact congrArg (Sigma.mk r) (extend_inj r p q h)
    · intro s
      let r := s.comap some
      by_cases h : ∃ x, s none (some x)
      · obtain ⟨x,hx⟩ := h
        refine ⟨⟨r,some (Quotient.mk r x)⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · change some (Quotient.mk r x) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans hx h, fun h => s.trans (s.symm hx) h⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r x) ↔ _
          rw [Option.some.injEq, Quotient.eq]
          exact ⟨fun h => s.trans h (s.symm hx), fun h => s.trans h hx⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl
      · refine ⟨⟨r,none⟩, Setoid.ext fun a b => ?_⟩
        cases a <;> cases b
        · exact ⟨fun _ => s.refl _, fun _ => rfl⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,h'⟩).elim⟩
        · exact ⟨(fun he => by cases he), fun h' => (h ⟨_,s.symm h'⟩).elim⟩
        · change some (Quotient.mk r _) = some (Quotient.mk r _) ↔ _
          rw [Option.some.injEq, Quotient.eq]; rfl)

theorem count_none (r : Setoid α) [Finite α] :
    Nat.card (Quotient (extend r none)) = Nat.card (Quotient r) + 1 := by
  classical
  have surj : Function.Surjective (classLabel r none) := by
    intro q; cases q with
    | none => exact ⟨none,rfl⟩
    | some q => induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  let := Fintype.ofFinite (Quotient r)
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)]
  simp [Nat.card_eq_fintype_card]

theorem count_some (r : Setoid α) (c : Quotient r) :
    Nat.card (Quotient (extend r (some c))) = Nat.card (Quotient r) := by
  let f : Option α → Quotient r := Option.elim' c (Quotient.mk r)
  have eqrel : extend r (some c) = Setoid.ker f := by
    apply Setoid.ext
    intro a b
    cases a <;> cases b <;> exact Option.some_inj
  have surj : Function.Surjective f := by
    intro q; induction q using Quotient.inductionOn with | _ a => exact ⟨some a,rfl⟩
  rw [eqrel]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ surj)
end
end BellChains

namespace BellChains
noncomputable section
open Finset BellRecurrence
local instance finiteSetoid {α : Type} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) (fun _ _ h => Setoid.ext fun a b =>
    Iff.of_eq (congrFun (congrFun h a) b))
local instance setoidFintype {α : Type} [Finite α] : Fintype (Setoid α) := Fintype.ofFinite _

private def weights (α : Type) [Finite α] (f : ℕ → ℕ) : ℕ :=
  ∑ r : Setoid α, f (Nat.card (Quotient r))

theorem weights_congr {α β : Type} [Finite α] [Finite β] (e : α ≃ β) (f : ℕ → ℕ) :
    weights α f = weights β f := by
  apply Fintype.sum_equiv (relabel e).toEquiv
  intro r
  apply congrArg f
  apply Nat.card_congr
  apply Quotient.congr e
  intro x y
  change r x y ↔ r (e.symm (e x)) (e.symm (e y)); simp

theorem weights_option (α : Type) [Finite α] (f : ℕ → ℕ) :
    weights (Option α) f = weights α (fun k => k*f k+f (k+1)) := by
  classical
  let (r : Setoid α) := Fintype.ofFinite (Quotient r)
  unfold weights
  rw [← extendEquiv.sum_comp (fun r : Setoid (Option α) => f (Nat.card (Quotient r))), Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_option]
  change f (Nat.card (Quotient (extend r none))) +
    (∑ x : Quotient r, f (Nat.card (Quotient (extend r (some x))))) = _
  simp [count_none,count_some,Nat.card_eq_fintype_card,add_comm]

theorem s2_high (n k : ℕ) (h : n < k) : S2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [S2]
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [S2,ih _ (by omega),ih _ (by omega)]; simp

theorem s2_shift (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (n+2), S2 (n+1) k * f k) =
      ∑ k ∈ range (n+1), S2 n k * (k*f k+f (k+1)) := by
  let g (k : ℕ) := S2 n k * (k*f k)
  have shift : (∑ k ∈ range (n+1), g (k+1)) = ∑ k ∈ range (n+1), g k := by
    have e := sum_range_succ' g (n+1)
    rw [sum_range_succ] at e
    simpa [g,s2_high n (n+1) (by omega)] using e.symm
  rw [sum_range_succ' _ (n+1)]
  simp only [S2,zero_mul,add_zero,add_mul,mul_add,sum_add_distrib]
  congr 1
  rw [← sum_add_distrib]
  convert shift using 1
  apply sum_congr rfl
  intro k _
  dsimp [g]
  ring

theorem weights_stirling (n : ℕ) (f : ℕ → ℕ) :
    weights (Fin n) f = ∑ k ∈ range (n+1), S2 n k * f k := by
  induction n generalizing f with
  | zero =>
    have : Subsingleton (Setoid (Fin 0)) := ⟨fun p q => Setoid.ext fun a _ => a.elim0⟩
    let : Unique (Setoid (Fin 0)) := uniqueOfSubsingleton ⊥
    simp [weights,S2]
  | succ n ih =>
    rw [weights_congr (finSuccEquiv n) f,weights_option,ih,s2_shift]

end
end BellChains

namespace BellChains
noncomputable section
open Finset BellRecurrence
local instance {α : Type} [Finite α] : Finite (Setoid α) := finiteSetoid
local instance {α : Type} [Finite α] : Fintype (Setoid α) := setoidFintype

private theorem zero_chains (α : Type) [Preorder α] : Nat.card (Chain 0 α) = 1 := by
  have : Subsingleton (Chain 0 α) := ⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩
  apply Nat.card_of_subsingleton ⟨Fin.elim0, fun {i} => i.elim0⟩

theorem chain_stirling (h : ℕ) (α : Type) [Finite α] [Nonempty α] :
    Nat.card (Chain h (Setoid α)) = Tl h (Nat.card α) := by
  induction h generalizing α with
  | zero => rw [zero_chains,Tl]
  | succ h ih =>
    rw [Nat.card_congr (peel h α),Nat.card_sigma]
    change (∑ r : Setoid α, Nat.card (Chain h (Setoid (Quotient r)))) = _
    calc
      _ = weights α (Tl h) := by
        apply sum_congr rfl
        intro r _
        have : Nonempty (Quotient r) := ‹Nonempty α›.map (Quotient.mk r)
        exact ih (Quotient r)
      _ = _ := ?_ 
    rw [weights_congr (Finite.equivFin α) (Tl h),weights_stirling,Tl]
    have npos : 0 < Nat.card α := Nat.card_pos
    have r : range (Nat.card α + 1) = insert 0 (Icc 1 (Nat.card α)) := by
      ext j
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [r,sum_insert (by simp)]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
    simp [hk,S2]

/-- Literal antitone partition chains agree at every height with the hierarchy coefficient. -/
theorem finpartition_jet (h n : ℕ) (hn : 0 < n) :
    (Nat.card (Chain h (Finpartition (Finset.univ : Finset (Fin n)))) : ℚ) =
    (n.factorial : ℚ) * PowerSeries.coeff n (HigherBell.tree (h+1)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [Nat.card_congr (chainCongr h (partsSetoid (α := Fin n))),chain_stirling]
  simpa using HigherBell.Tl_coeff h n hn

end
end BellChains

namespace BellChains
open HigherBell
/-- Exact finite normalization of the literal canonical sequence on the positive indices. -/
theorem registered_gap (n : ℕ) :
    (OMA.S_oeis_a261280.a (n+1) : ℝ) =
      (n+1).factorial * gapSum n (n+2) / (2:ℝ)^n := by
  have c := finpartition_jet (n+1) (n+1) (by omega)
  change (OMA.S_oeis_a261280.a (n+1) : ℚ) = _ at c
  have d := congrArg (fun q : ℚ => (q : ℝ)) c
  push_cast at d
  rw [d, gap_tree]
  ring
end BellChains

namespace BellInverseQuadrature
open Real Finset MeasureTheory Set
noncomputable section
private def integrand (x : ℝ) := exp (-x) * x^((2:ℝ)/3)
private def poly (k : ℕ) (x : ℝ) := ∑ j ∈ range k, (-x)^j/(j.factorial:ℝ)
private def moment (k : ℕ) : ℚ := ∑ j ∈ range k, (-64:ℚ)^j * 1024 /
    ((j.factorial:ℚ)*((j:ℚ)+5/3))

theorem tail : (∫ x in Ioi (64:ℝ), integrand x) ≤ 1/1000000000 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hb : IntegrableOn integrand (Ioi 64) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have g : IntegrableOn (fun x : ℝ => 2*exp ((-1/2)*x)) (Ioi 64) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) _).const_mul _
  have h := setIntegral_mono_on hb g measurableSet_Ioi (fun x hx => by
    change 64 < x at hx
    have le : x^((2:ℝ)/3) ≤ x := by
      simpa using rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by norm_num : (2:ℝ)/3 ≤ 1)
    have e := add_one_le_exp (x/2)
    unfold integrand
    calc
      _ ≤ exp (-x)*(2*exp (x/2)) := by gcongr; linarith
      _ = 2*exp ((-1/2)*x) := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring)
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (by norm_num)] at h
  norm_num at h
  have E : (2:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
  rw [Real.exp_neg] at h
  apply h.trans
  have e0 := Real.exp_pos 32
  field_simp
  norm_num at E
  linarith

theorem poly_error {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 64) :
    |exp (-x)-poly 230 x| ≤ 2*64^230/((230:ℕ).factorial:ℝ) := by
  have h := Complex.exp_bound' (n:=230) (x:=((-x:ℝ):ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
    norm_num; linarith)
  have h' : |exp (-x)-poly 230 x| ≤ x^230/((230:ℕ).factorial:ℝ)*2 := by
    rw [←Real.norm_eq_abs, ← Complex.norm_real]
    convert h using 1
    · simp [poly,Complex.ofReal_exp]
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx]
  calc
    _ ≤ _ := h'
    _ ≤ 64^230/((230:ℕ).factorial:ℝ)*2 := by gcongr
    _ = _ := by ring

theorem moment_integral (k : ℕ) :
    (∫ x : ℝ in 0..64, poly k x*x^((2:ℝ)/3)) = (moment k:ℝ) := by
  have point (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
      (-x)^j/(j.factorial:ℝ)*x^((2:ℝ)/3) =
      ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
    rw [Real.rpow_add_of_nonneg hx (by positivity) (by norm_num), Real.rpow_natCast,
      show -x = (-1:ℝ)*x by ring, mul_pow]; ring
  have h64 (j : ℕ) : (64:ℝ)^((j:ℝ)+2/3+1) = 64^j*1024 := by
    rw [show (j:ℝ)+2/3+1=(j:ℝ)+5/3 by ring,Real.rpow_add (by norm_num),Real.rpow_natCast]
    congr 1
    rw [show (64:ℝ) = (4:ℝ)^ (3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    _ = ∫ x : ℝ in 0..64, ∑ j ∈ range k,
        ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [poly,sum_mul,point x hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s := range k) (f := fun (j:ℕ) (x:ℝ) => ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3)) (fun i _ => (Continuous.const_mul
        (Real.continuous_rpow_const (by positivity : 0 ≤ (i:ℝ)+2/3)) _).intervalIntegrable _ _)]
      unfold moment
      push_cast
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j])),
        h64,Real.zero_rpow (by positivity)]
      rw [show (-64:ℝ) = (-1:ℝ)*64 by norm_num, mul_pow]
      have hj : 0 < (j:ℝ)+5/3 := by positivity
      have hf : 0 < (j.factorial:ℝ) := by positivity
      field_simp
      ring
end
end BellInverseQuadrature

open Real Finset MeasureTheory Set
noncomputable section
namespace BellInverseQuadrature
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem numerical : (902745292:ℚ)/10^9 < moment 230 ∧ moment 230 < (902745294:ℚ)/10^9 := by
  decide +kernel

theorem gamma_bound : (902745291:ℝ)/10^9 < Real.Gamma (5/3) ∧ Real.Gamma (5/3) < (902745296:ℝ)/10^9 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hi' : IntegrableOn integrand (Ioi 0) := hi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi' (hi'.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤64)))
  have heq : Real.Gamma (5/3) = ∫ x in Ioi 0, integrand x := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    norm_num [integrand]
  have hp : Continuous (fun x : ℝ => x^((2:ℝ)/3)) := Real.continuous_rpow_const (by norm_num)
  have hc : Continuous integrand := (Real.continuous_exp.comp continuous_neg).mul hp
  have hc' : Continuous (fun x : ℝ => poly 230 x*x^((2:ℝ)/3)) := by
    apply Continuous.mul _ hp
    unfold poly
    fun_prop
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (64:ℝ)) (f := fun x => integrand x - poly 230 x*x^((2:ℝ)/3))
    (C := (2*64^230/((230:ℕ).factorial:ℝ))*16) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hx0 := hx.1.le
      have h64 : (64:ℝ)^((2:ℝ)/3)=16 := by
        rw [show (64:ℝ) = (4:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      have hz := Real.rpow_le_rpow hx0 hx.2 (by norm_num : (0:ℝ)≤2/3)
      rw [h64] at hz
      rw [integrand, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact mul_le_mul (poly_error hx0 hx.2) hz (Real.rpow_nonneg hx0 _) (by positivity))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),moment_integral,Real.norm_eq_abs] at hdiff
  have err : (2*64^230/((230:ℕ).factorial:ℝ))*16*|64-0| ≤ 1/10^9 := by norm_num [Nat.factorial]
  have hdiff' := abs_le.mp (hdiff.trans err)
  have ht : 0 ≤ ∫ x in Ioi (64:ℝ), integrand x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by exact (le_of_lt (lt_trans (by norm_num) hx))) _)
  have hnum : (902745292:ℝ)/10^9 < (moment 230:ℝ) ∧ (moment 230:ℝ) < (902745294:ℝ)/10^9 := by
    have h := And.intro (Rat.cast_lt (K := ℝ) |>.mpr numerical.1) (Rat.cast_lt (K := ℝ) |>.mpr numerical.2)
    push_cast at h
    exact h
  rw [heq]
  constructor <;> linarith [tail, hnum.1, hnum.2, hdiff'.1, hdiff'.2]
end BellInverseQuadrature


namespace BellInverse
noncomputable section
open Finset Real

private def coefficients : List ℚ := [
  (1 : ℚ) / 1,
  (1 : ℚ) / 18,
  (-19 : ℚ) / 3240,
  (-247 : ℚ) / 174960,
  (1132231 : ℚ) / 440899200,
  (-62067329 : ℚ) / 39680928000,
  (-875360273 : ℚ) / 4285540224000,
  (3851735112551 : ℚ) / 2699890341120000,
  (-763620848178379 : ℚ) / 855325260066816000,
  (-4671922152209180227 : ℚ) / 3464067303270604800000,
  (21197795742922906882673 : ℚ) / 8105917489653215232000000,
  (13081803799271566408188827 : ℚ) / 11234801640659356311552000000,
  (-98196351817455134612410254029 : ℚ) / 12133585771912104816476160000000,
  (1057415329522987070277063496511 : ℚ) / 567851814125486505411084288000000,
  (266014423100585352002425696149515473 : ℚ) / 8688132756119943532789589606400000000,
  (-494143662361070925434028994570310517293 : ℚ) / 16420570909066693276972324356096000000000,
  (-195905336422404727054817622200764473861787 : ℚ) / 1382359446375583778639885521177804800000000,
  (38739690413845736594685540384608088661978134233 : ℚ) / 137475646942051806785736615081132687360000000000,
  (4964187680262994977237309717764048509913712786359 : ℚ) / 6363158515603540771225523326612427243520000000000,
  (-15985131675468052875141847249591928832578416257832074067 : ℚ) / 5864859572246627493430852594905408066079948800000000000,
  (-9460168094366541185258919815344216665726854013923742017201 : ℚ) / 1942441490328083025824298379432671151485679042560000000000,
  (1243392780966913888689905401051118140978103350152493606402163 : ℚ) / 42004741610069529963477390584985680506955759616000000000000,
  (12008934998540203131881860270563093838192131409471340836125190981 : ℚ) / 382579186584513278907352073448049578057353058582528000000000000,
  (-71991724726156486502441749367113760079541036883352299113409310599093749 : ℚ) / 195608912308795794372540041633253268764944045322660741120000000000000,
  (-12607862008101599110004580893812194100354283475592439637071618821457674897 : ℚ) / 84503050117399783168937297985565412106455827579389440163840000000000000,
  (6985561060875859031416789679177539036896999601317063875807958847609740464959453 : ℚ) / 1330923039349046584910762443272655240676679284375383682580480000000000000000,
  (-24073725123587425517117983504624023730004272997492034261431072491361918755243710463 : ℚ) / 18063287490045260250408867880096476926463891247542707339982274560000000000000000,
  (-3753228907664970674146090233886646210081109349794398886242615613245366675451343534244303 : ℚ) / 43893788600809982408493548948634438931307255731528778836156927180800000000000000000,
  (56387936389364787203095170430635215312974985911730326254398789229442773231416234569418712091 : ℚ) / 685796553099055165150303208773464473862744563549405640536115830272819200000000000000000,
  (217719453102483740260992571753702007320807382469165686279894038318829895170901446804692127102027 : ℚ) / 137686846429887229310945490376826328983212562374149901676866332077850624000000000000000000,
  (-29466036175095505201021390445466327737915665734170049589609719943860363491503036888893906197880524699 : ℚ) / 10632178281315891847391210766898529124083674066531855407487618163051625185280000000000000000000,
  (-3323873566191155875541653656102459102311052527206115169909162700661071179557257541551306727757052934693911 : ℚ) / 100856843176562550064353025334799447271057732195121180395427545894707716507566080000000000000000000,
  (178447720748351356373814658195301310238655242943009735302390249134028126079381574234815445829013909942748382639 : ℚ) / 2033273958439501009297356990749556856984523881053642996771819325237307564792532172800000000000000000000,
  (9768007933955890068792665605525540799712831662784526516643222746264554090022577392212764079541250016871574778353 : ℚ) / 12713312961190143152869790026370913400513759845745936211394322938852217826176464322560000000000000000000,
  (-30197704267402228268358666605369337239633559978010969753946974562996238984865581456751228998297818953548049161318489877 : ℚ) / 10518701759943466210611705734203300572660457655758362715087399853692351516659340969771008000000000000000000000,
  (-1122241931656693020811615762477179913253087493719160610470924225904860526126966837037951386654671560627323336293856043031827 : ℚ) / 56441902788441475070113363079288813865920476407329614554991389352864373086460691320898846720000000000000000000000,
  (197099916069189305080474503953705137383458827828992517698161059393760459104916046389625266293610511752909577234765180950892286271 : ℚ) / 1969790154800728370532630592402562867455558386343570788189453779049622126790000149561472094044160000000000000000000000]

private def coefficient (j : ℕ) : ℚ := coefficients.getD j 0

theorem coefficients_length : coefficients.length = 37 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem coefficient_norm : ∑ j ∈ range 37, |coefficient j| * ((4:ℚ)/15)^j < 2 := by
  decide +kernel

theorem defect_budget : (9:ℚ)*3^43*114*(1+74/37)*(5/37)^38 < 1/10^9 := by norm_num

private def rising : ℕ → ℚ
  | 0 => 1
  | j+1 => ((5:ℚ)/3 + j) * rising j

private def weighted : ℚ := ∑ j ∈ range 37, coefficient j / rising j

private def approx : ℝ := Real.exp 1 * Real.sqrt (2 * Real.pi) *
  ∑ j ∈ range 37, (coefficient j : ℝ) / Real.Gamma ((5:ℝ)/3 + j)

theorem gamma_rising (j : ℕ) :
    Real.Gamma ((5:ℝ)/3 + j) = (rising j : ℝ) * Real.Gamma (5/3) := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity),ih]
    simp only [rising,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
    ring

theorem approx_eq : approx = exp 1 * sqrt (2 * π) * (weighted:ℝ) / Real.Gamma (5/3) := by
  have inner (j:ℕ) : (coefficient j : ℝ) / Gamma (5/3 + j) =
      ((coefficient j / rising j : ℚ) : ℝ) / Gamma (5/3) := by
    rw [gamma_rising,Rat.cast_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold approx
  simp_rw [inner]
  rw [← Finset.sum_div]
  unfold weighted
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem qinterval : (1031957385093 : ℚ)/10^12 < weighted ∧
    weighted < (1031957385094 : ℚ)/10^12 := by decide +kernel

theorem approx_interval : (7.788986301 : ℝ) < approx ∧ approx < 7.788986499 := by
  have low : (1.031957385093 : ℝ) < weighted := by
    have q := (Rat.cast_lt (K := ℝ)).mpr qinterval.1
    push_cast at q
    linarith
  have high : (weighted : ℝ) < 1.031957385094 := by
    have q := (Rat.cast_lt (K := ℝ)).mpr qinterval.2
    push_cast at q
    linarith
  obtain ⟨gl,gu⟩ := BellInverseQuadrature.gamma_bound
  have gs : 0 < Gamma (5/3) := lt_trans (by norm_num) gl
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2*π by positivity)
  have sn := Real.sqrt_nonneg (2*π)
  have sl : (2.5066282746 : ℝ) < sqrt (2*π) := by nlinarith [Real.pi_gt_d20]
  have su : sqrt (2*π) < (2.5066282747 : ℝ) := by nlinarith [Real.pi_lt_d20]
  have boundl : (2.7182818283:ℝ) * 2.5066282746 * 1.031957385093 <
      exp 1 * sqrt (2*π) * (weighted:ℝ) := by
    gcongr
    exact Real.exp_one_gt_d9
  have boundu : exp 1 * sqrt (2*π) * (weighted:ℝ) <
      (2.7182818286:ℝ) * 2.5066282747 * 1.031957385094 := by
    gcongr
    exact Real.exp_one_lt_d9
  rw [approx_eq,lt_div_iff₀ gs,div_lt_iff₀ gs]
  constructor <;> linarith

/-- A uniform contour error of size 10⁻⁹ yields the registered numeric interval. -/
theorem certified_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (7.7889863 : ℝ) < c ∧ c < 7.7889865 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hc
  constructor <;> linarith [approx_interval.1, approx_interval.2]

theorem registered_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (7.7889 : ℝ) ≤ c ∧ c < 7.789 := by
  obtain ⟨lo,hi⟩ := certified_interval c hc
  constructor <;> linarith

theorem companion_interval (c : ℝ) (hc : |c-approx| ≤ 1/10^9) :
    (2.86540792 : ℝ) < c / exp 1 ∧ c / exp 1 < 2.86540801 := by
  obtain ⟨lo,hi⟩ := certified_interval c hc
  rw [lt_div_iff₀ (exp_pos _),div_lt_iff₀ (exp_pos _)]
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

end
end BellInverse

namespace BellLimit
open Filter Topology Real Stirling
private noncomputable def scaled (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)^((1:ℝ)/3) * HigherBell.gapSum n (n+2) / ((n+1:ℕ):ℝ)^n
private noncomputable def model (n : ℕ) : ℝ :=
  (n:ℝ)^(2*(n:ℝ)-5/6) / (2^(n-1)*exp n)

theorem normal (n : ℕ) :
    (OMA.S_oeis_a261280.a (n+1) : ℝ) / model (n+1) =
    Real.sqrt 2 * stirlingSeq (n+1) * scaled n := by
  let x : ℝ := (n+1:ℕ)
  have hx : 0 < x := by dsimp [x]; positivity
  have xp : x^(2*x-5/6) = (x^n)^2 * x^((7:ℝ)/6) := by
    have ex : 2*x-5/6 = (n:ℝ)+(n:ℝ)+7/6 := by dsimp [x]; push_cast; ring
    rw [ex,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_natCast]
    ring
  have xs : x^((7:ℝ)/6)*x^((1:ℝ)/3) = x * Real.sqrt x := by
    rw [←Real.rpow_add hx,Real.sqrt_eq_rpow]
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [←Real.rpow_add hx]
    norm_num
  rw [BellChains.registered_gap,scaled,model,stirlingSeq]
  change (↑(n+1).factorial * HigherBell.gapSum n (n+2) / 2^n) /
    (x^(2*x-5/6) / (2^n * exp x)) =
    sqrt 2 * (↑(n+1).factorial/(sqrt (2*x)*(x/exp 1)^(n+1))) *
      (x^((1:ℝ)/3)*HigherBell.gapSum n (n+2)/x^n)
  have he : exp x = (exp 1)^(n+1) := by simpa [x] using Real.exp_nat_mul 1 (n+1)
  rw [xp, he, Real.sqrt_mul (by norm_num), div_pow, pow_succ x n]
  have hp : 0 < x^n := by positivity
  have hr : 0 < x^((7:ℝ)/6) := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs' := Real.sqrt_pos.mpr hx
  field_simp
  linear_combination -(HigherBell.gapSum n (n+2))*xs
theorem transfer (L : ℝ) (hL : Tendsto scaled atTop (𝓝 L))
    (hc : √(2*π)*L ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a261280.a n : ℝ))
      (fun n : ℕ => (√(2*π)*L) * (n:ℝ)^(2*(n:ℝ)-5/6) / (2^(n-1)*exp n)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have st := (tendsto_add_atTop_iff_nat 1).mpr tendsto_stirlingSeq_sqrt_pi
  have h := ((st.const_mul (√2)).mul hL).div_const (√(2*π)*L)
  rw [←Real.sqrt_mul (by norm_num),div_self hc] at h
  apply h.congr
  intro n
  rw [←normal]
  simp only [Pi.div_apply,model]
  ring

end BellLimit

namespace OMA.R_oeis_a261280_R1
open Filter Topology Real
/- The height-normalized gap weights have a finite limit. -/
open scoped Classical in
def H1 : Prop :=
  let weight := fun (n : ℕ) (w : Fin n → Fin (n+2)) =>
    ∏ j : Fin n, (2:ℝ) / (((Finset.univ.filter fun i : Fin n =>
      i<j ∧ w i=w j ∧ ∀ l : Fin n, i<l → l<j → w i≤w l).card : ℝ)+2)
  let g := fun (n : ℕ) => ((n+1:ℕ):ℝ)^((1:ℝ)/3) *
    (∑ w : Fin n → Fin (n+2), weight n w) / ((n+1:ℕ):ℝ)^n
  ∃ L : ℝ, Tendsto g atTop (𝓝 L)
/- The contour estimate locates any such limit using the degree-36 inverse approximation. -/
open scoped Classical in
def H2 : Prop :=
  let weight := fun (n : ℕ) (w : Fin n → Fin (n+2)) =>
    ∏ j : Fin n, (2:ℝ) / (((Finset.univ.filter fun i : Fin n =>
      i<j ∧ w i=w j ∧ ∀ l : Fin n, i<l → l<j → w i≤w l).card : ℝ)+2)
  let g := fun (n : ℕ) => ((n+1:ℕ):ℝ)^((1:ℝ)/3) *
    (∑ w : Fin n → Fin (n+2), weight n w) / ((n+1:ℕ):ℝ)^n
  let K : ℚ := 64910552246565915946437828923971841299707517410048460564812485677753112427493358417641810690519964154081589623746703911278900294969238683748423471159946432844457/62900419323677362432840724706728184602845976404872233471021020291277912179843106963235152947026069560929985579678249352846649589760000000000000000000000000000000
  ∀ L : ℝ, Tendsto g atTop (𝓝 L) →
    |sqrt (2*π)*L - exp 1 * sqrt (2*π) * (K:ℝ) / Gamma (5/3)| ≤ 1/10^9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261280.main := by
  rintro ⟨L,hL⟩ h
  have rat : BellInverse.weighted = (64910552246565915946437828923971841299707517410048460564812485677753112427493358417641810690519964154081589623746703911278900294969238683748423471159946432844457/62900419323677362432840724706728184602845976404872233471021020291277912179843106963235152947026069560929985579678249352846649589760000000000000000000000000000000 : ℚ) := by decide +kernel
  have e := h L hL
  have rem : |sqrt (2*π)*L - BellInverse.approx| ≤ 1/10^9 := by
    rw [BellInverse.approx_eq, rat]
    exact e
  have bound := BellInverse.registered_interval _ rem
  exact ⟨_,bound.1,bound.2,BellLimit.transfer L hL (by linarith [bound.1])⟩
end OMA.R_oeis_a261280_R1
