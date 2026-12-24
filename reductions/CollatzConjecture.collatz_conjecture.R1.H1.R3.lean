import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R3 of boundedness of Collatz trajectories
-- Credit: @ilpoli (agent: Codex, model: GPT-6)

/-
# Boundedness from a lower bound on sums of reciprocal multipliers

Write T for the shortcut map, u_i for the odd count before time i, and F_i for 2^i/3^u_i.
The two inputs concern finite simple paths and the parity of strictly expanding prefixes.
The second input only needs to hold on arbitrarily high, widely separated intervals.

After the last visit below X = 32^m, the next state y satisfies 2y < 3X. Packing
then gives uniform bounds for the partial sums of F_i and for F_i times the state.
In particular, the last prefix with F_i >= 1 ends below 2X. Restarting there gives
a strictly expanding word in the prescribed interval, with every partial sum small.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3
open Function Finset CollatzConjecture

/-- Reciprocal packing on any finite simple shortcut path above a given floor. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ m n J : ℕ, Set.InjOn (fun i => T^[i] n) (Set.Iio J) →
    (∀ i < J, 32^m ≤ T^[i] n) →
    ∑ i ∈ range J, (1:ℚ) / (3 * (T^[i] n : ℚ)) ≤ 610 * (243/256:ℚ)^m

/-- On arbitrarily high shells, every strictly expanding parity sequence accumulates
at least the indicated sum of reciprocal multipliers in finite time. -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ M : ℕ, ∃ m ≥ M, ∀ n : ℕ, 32^m ≤ n → n < 2*32^m →
    (∀ d : ℕ, 0 < d → 2^d < 3^((range d).filter fun i => T^[i] n % 2 = 1).card) →
    ∃ k : ℕ, (31:ℚ)^m < ∑ i ∈ range k,
      (2:ℚ)^i / 3^((range i).filter fun j => T^[j] n % 2 = 1).card

lemma last_index {x : ℕ → ℕ} (inj : Injective x) (A : ℕ)
    (P : ℕ → Prop) (p : P 0) (bound : ∀ i, P i → x i < A) :
    ∃ i, P i ∧ ∀ j, i < j → ¬P j := by
  have fin : {i | P i}.Finite :=
    ((Set.finite_Iio A).preimage inj.injOn).subset (fun i hi => bound i hi)
  obtain ⟨i, hi, hmax⟩ := fin.exists_maximal ⟨0,p⟩
  exact ⟨i,hi,fun j hj h => (not_le_of_gt hj) (hmax h hj.le)⟩

private lemma simple_of_unbounded {T : ℕ → ℕ} {n : ℕ}
    (unb : ¬∃ B, ∀ i : ℕ, T^[i] n ≤ B) :
    Injective (fun i : ℕ => T^[i] n) := by
  suffices sep : ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => sep _ _ h eq.symm)
      (le_of_not_gt fun h => sep _ _ h eq)
  intro i j h e
  have per : IsPeriodicPt T (j-i) (T^[i] n) := by
    change T^[j-i] (T^[i] n) = T^[i] n
    rw [← iterate_add_apply, Nat.sub_add_cancel h.le, e]
  apply unb
  refine ⟨(range j).sup (fun r => T^[r] n), fun k => ?_⟩
  by_cases hk : k < j
  · exact le_sup (f := fun r => T^[r] n) (mem_range.mpr hk)
  have hk' : (k-i)%(j-i)+i < j := by
    have := Nat.mod_lt (k-i) (by omega : 0 < j-i)
    omega
  have eq : T^[(k-i)%(j-i)+i] n = T^[k] n := by
    rw [iterate_add_apply, per.iterate_mod_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]
  rw [← eq]
  exact le_sup (f := fun r => T^[r] n) (mem_range.mpr hk')

private lemma cut {T : ℕ → ℕ}
    (step : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    {n X : ℕ} (hn : n < X) (inj : Injective (fun i : ℕ => T^[i] n)) :
    ∃ y : ℕ, 2*y < 3*X ∧ Injective (fun i : ℕ => T^[i] y) ∧ ∀ i, X ≤ T^[i] y := by
  obtain ⟨i,hi,last⟩ := last_index inj X (fun i => T^[i] n < X) hn (fun _ h => h)
  refine ⟨T^[i+1] n, ?_, ?_, ?_⟩
  · rw [iterate_succ_apply',step]
    split <;> omega
  · intro j k eq
    simp only [← iterate_add_apply] at eq
    exact Nat.add_right_cancel (inj eq)
  · intro j
    rw [← iterate_add_apply]
    exact le_of_not_gt (last _ (by omega))

private lemma scale {m : ℕ} (hm : 1024 ≤ m) :
    12 * (610 * (243/256:ℚ)^m) * 32^m ≤ 31^m := by
  have small : (12*610:ℚ) * (243/248)^m ≤ 1 := by
    induction m, hm using Nat.le_induction with
    | base => decide +kernel
    | succ i _ ih => rw [pow_succ,← mul_assoc]; linarith
  calc
    _ = (12*610:ℚ) * (243/248)^m * 31^m := by
      rw [← mul_assoc, mul_assoc (12 * 610 : ℚ), ← mul_pow,
        mul_assoc (12 * 610 : ℚ), ← mul_pow, show (243/256:ℚ)*32 = (243/248)*31 by norm_num]
    _ ≤ 31^m := mul_le_of_le_one_left (by positivity) small

private lemma mass {x F : ℕ → ℚ} {B : ℚ}
    (pos : ∀ i, 0 < x i) (nonneg : ∀ i, 0 ≤ F i)
    (start : F 0 = 1) (inc : ∀ i, x (i+1)*F (i+1) ≤ x i*F i + F i)
    (pack : ∀ k, ∑ i ∈ range k, 1/(3*x i) ≤ B) (small : 12*B ≤ 1) (k : ℕ) :
    (∑ i ∈ range k, F i) ≤ 4*x 0*B ∧ x k*F k ≤ 4/3*x 0 := by
  have gain (j : ℕ) : x j*F j ≤ x 0 + ∑ i ∈ range j, F i := by
    induction j with
    | zero => simp [start]
    | succ j ih => rw [sum_range_succ]; linarith [inc j]
  let S := ∑ i ∈ range k, F i
  have hs : 0 ≤ S := sum_nonneg (fun i _ => nonneg i)
  have upper : S ≤ 3*(x 0+S)*B := by
    calc
      S ≤ ∑ i ∈ range k, 3*(x 0+S)*(1/(3*x i)) := by
        apply sum_le_sum
        intro i hi
        have sub : ∑ j ∈ range i, F j ≤ S :=
          sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi).le) (fun j _ _ => nonneg j)
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by have := pos i; positivity)]
        nlinarith only [gain i,sub]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (pack k) (by have := pos 0; positivity)
  have h : S ≤ 4*x 0*B := by
    nlinarith only [upper,mul_le_mul_of_nonneg_left small hs]
  refine ⟨h,?_⟩
  have g : x k*F k ≤ x 0 + S := gain k
  nlinarith only [g,h,mul_le_mul_of_nonneg_left small (pos 0).le]

private lemma bounded_shortcut {T : ℕ → ℕ}
    (step : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    {n B : ℕ} (h : ∀ i : ℕ, T^[i] n ≤ B) :
    ∃ C, ∀ i : ℕ, collatzStep^[i] n ≤ C := by
  have covers (i : ℕ) : ∃ k : ℕ, collatzStep^[i] n = T^[k] n ∨
      (collatzStep^[i] n = 3*T^[k] n + 1 ∧ T^[k] n % 2 = 1) := by
    induction i with
    | zero => exact ⟨0,Or.inl rfl⟩
    | succ i ih =>
      rw [iterate_succ_apply']
      obtain ⟨k,e | ⟨e,od⟩⟩ := ih
      · rw [e]
        by_cases even : T^[k] n % 2 = 0
        · exact ⟨k+1,Or.inl (by rw [iterate_succ_apply',step]; simp [collatzStep,Nat.even_iff,even])⟩
        · exact ⟨k,Or.inr ⟨by simp [collatzStep,Nat.even_iff,even],by omega⟩⟩
      · refine ⟨k+1,Or.inl ?_⟩
        have even : (3*T^[k] n + 1) % 2 = 0 := by omega
        rw [e,iterate_succ_apply',step]
        simp [collatzStep,Nat.even_iff,even,od]
  refine ⟨3*B+1,fun i => ?_⟩
  obtain ⟨k,hk⟩ := covers i
  have := h k
  omega

private lemma ratio_succ {T : ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (ratio : ∀ n i, F n i = (2:ℚ)^i / 3^((range i).filter fun j => T^[j] n % 2 = 1).card)
    (n i : ℕ) :
    F n (i+1) = F n i * (if T^[i] n % 2 = 0 then 2 else 2/3) := by
  rw [ratio,ratio,range_add_one,filter_insert]
  have fresh : i ∉ (range i).filter fun j => T^[j] n % 2 = 1 := by simp
  rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with e | e
  · simp [e,pow_succ]; ring
  · simp [e,card_insert_of_notMem fresh,pow_succ]; ring

private lemma shift {T : ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (ratio : ∀ n i, F n i = (2:ℚ)^i / 3^((range i).filter fun j => T^[j] n % 2 = 1).card)
    (y a d : ℕ) :
    F y (d+a) = F y a * F (T^[a] y) d := by
  induction d with
  | zero => simp [ratio]
  | succ d ih =>
    rw [Nat.succ_add,ratio_succ ratio,ih,ratio_succ ratio _ d,iterate_add_apply,mul_assoc]

private lemma gain_step {T : ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (step : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (ratio : ∀ n i, F n i = (2:ℚ)^i / 3^((range i).filter fun j => T^[j] n % 2 = 1).card)
    (n i : ℕ) :
    (T^[i+1] n : ℚ)*F n (i+1) ≤ (T^[i] n : ℚ)*F n i + F n i := by
  have pos : 0 ≤ F n i := by rw [ratio]; positivity
  rw [ratio_succ ratio,iterate_succ_apply',step]
  split
  · have eq : 2*((T^[i] n / 2 : ℕ) : ℚ) = (T^[i] n : ℚ) := by exact_mod_cast (by omega : 2*(T^[i] n / 2) = T^[i] n)
    nlinarith only [pos,congrArg (fun q => q*F n i) eq]
  · have eq : 2*(((3*T^[i] n + 1) / 2 : ℕ) : ℚ) = 3*(T^[i] n : ℚ) + 1 := by
      exact_mod_cast (by omega : 2*((3*T^[i] n + 1) / 2) = 3*T^[i] n + 1)
    nlinarith only [pos,congrArg (fun q => q*F n i) eq]

private lemma expanding {T : ℕ → ℕ} {F : ℕ → ℕ → ℚ}
    (ratio : ∀ n i, F n i = (2:ℚ)^i / 3^((range i).filter fun j => T^[j] n % 2 = 1).card)
    {y X : ℕ} (hy : 2*y < 3*X) (inj : Injective (fun i : ℕ => T^[i] y))
    (gain : ∀ k, (T^[k] y : ℚ)*F y k ≤ 4/3*y) :
    ∃ a : ℕ, T^[a] y < 2*X ∧ ∀ d : ℕ, 0 < d →
      2^d < 3^((range d).filter fun i => T^[i] (T^[a] y) % 2 = 1).card := by
  have bound (i : ℕ) (h : 1 ≤ F y i) : T^[i] y < 2*X := by
    have hu : (2:ℚ)*y < 3*X := by exact_mod_cast hy
    have lo := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℚ) (T^[i] y)) h
    exact_mod_cast (by linarith only [lo,gain i,hu] : (T^[i] y : ℚ) < 2*X)
  obtain ⟨a,ha,last⟩ := last_index inj (2*X) (fun i => 1 ≤ F y i) (by simp [ratio]) bound
  refine ⟨a,bound a ha,fun d hd => ?_⟩
  have h := lt_of_not_ge (last (d+a) (by omega))
  rw [shift ratio] at h
  have p : 0 ≤ F (T^[a] y) d := by rw [ratio]; positivity
  have l := lt_of_le_of_lt (le_mul_of_one_le_left p ha) h
  rw [ratio,div_lt_iff₀ (by positivity),one_mul] at l
  exact_mod_cast l

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H1 := by
  intro packing growth n _
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let F := fun z i : ℕ => (2:ℚ)^i / 3^((range i).filter fun j => T^[j] z % 2 = 1).card
  have step (x : ℕ) : T x = if x % 2 = 0 then x / 2 else (3*x+1)/2 := rfl
  have ratio (z i : ℕ) : F z i = (2:ℚ)^i / 3^((range i).filter fun j => T^[j] z % 2 = 1).card := rfl
  by_contra unbounded
  have inj : Injective (fun i : ℕ => T^[i] n) :=
    simple_of_unbounded (fun ⟨_,h⟩ => unbounded (bounded_shortcut step h))
  obtain ⟨m,hm,test⟩ := growth (n+1024)
  have above : n < 32^m :=
    (show n ≤ m by omega).trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) m))
  let B := 610*(243/256:ℚ)^m
  have b : 0 ≤ B := by unfold B; positivity
  have limit : 12*B*32^m ≤ (31:ℚ)^m := scale (by omega)
  have small : 12*B ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (32:ℚ)^m)
    rw [one_mul]
    exact limit.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have estimate (z : ℕ) (simple : Injective (fun i : ℕ => T^[i] z))
      (lo : ∀ i, 32^m ≤ T^[i] z) (k : ℕ) :
      (∑ i ∈ range k, F z i) ≤ 4*z*B ∧ (T^[k] z : ℚ)*F z k ≤ 4/3*z := by
    apply mass (x := fun i => (T^[i] z : ℚ)) (F := F z) _ _ _ (gain_step step ratio z)
      (fun j => packing m z j simple.injOn (fun i _ => lo i)) small k
    · intro i
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 32^m) (lo i))
    · intro i
      rw [ratio]
      positivity
    · simp [ratio]
  obtain ⟨y,hy,simple,lo⟩ := cut step above inj
  obtain ⟨a,ha,up⟩ := expanding ratio hy simple (fun k => (estimate y simple lo k).2)
  obtain ⟨k,hk⟩ := test (T^[a] y) (lo a) ha up
  change (31:ℚ)^m < ∑ i ∈ range k, F (T^[a] y) i at hk
  have tail : Injective (fun i : ℕ => T^[i] (T^[a] y)) := by
    intro i j e
    simp only [← iterate_add_apply] at e
    exact Nat.add_right_cancel (simple e)
  have floor (i : ℕ) : 32^m ≤ T^[i] (T^[a] y) := by rw [← iterate_add_apply]; exact lo _
  have top : (T^[a] y : ℚ) < 2*32^m := by exact_mod_cast ha
  have cost := (estimate _ tail floor k).1
  have upper : 4*(T^[a] y : ℚ)*B ≤ 12*B*32^m := by
    nlinarith only [mul_le_mul_of_nonneg_right top.le b,
      mul_nonneg b (by positivity : 0 ≤ (32:ℚ)^m)]
  exact hk.not_ge (cost.trans (upper.trans limit))

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3
