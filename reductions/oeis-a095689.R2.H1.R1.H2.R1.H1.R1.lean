import OMAReductions.R_oeis_a095689_R2_H1_R1_H2_R1
import Mathlib

/-!
Credit: @Zihanbubu
Based on the reflection matrix of @theopavlove and the fixed-value
blocking argument of Hegarty. Use two different injective projections
depending on the size of the column.
-/
namespace OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1
open Finset
open OMA.S_oeis_a095689 (A094870 terms)
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17b60e212edb6d285fd980de923115d3a4237a80/reductions/oeis-a095689.R2.lean
-- Credit @parton69 (Codex, gpt-6), @gblacher2 for the statement,
-- and Hegarty and @kazionovm for the fixed-value blocking argument.
-- The private lemmas from allowed through greedyInjective are taken
-- from @parton69's reductions/oeis-a095689.R2.lean.
private def allowed (n : ℕ) : Set ℕ :=
  {t | 0 < t ∧ t ∉ terms (n-1) ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n →
    (t:ℤ)-( (terms (n-1)).getD (n-1-i) 0 : ℤ) ≠
      ((terms (n-1)).getD (n-1-i) 0 : ℤ) - ((terms (n-1)).getD (n-1-2*i) 0 : ℤ)}

private theorem termsAppend {n : ℕ} (hn : 0 < n) :
    terms (n+1)=terms n ++ [sInf (allowed (n+1))] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [terms,allowed,Nat.add_sub_cancel]

private theorem termsLength (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : 0 < n
    · rw [termsAppend hn]
      simp [ih]
    · have : n=0 := by omega
      subst n
      rfl

private theorem valueEq {n : ℕ} (hn : 2 ≤ n) : A094870 n=sInf (allowed n) := by
  have ht : terms n=terms (n-1)++[sInf (allowed n)] := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using termsAppend (n:=n-1) (by omega)
  rw [A094870,ht]
  simp

private theorem termsEntry {n : ℕ} (i : ℕ) (hi : i < n) : (terms n).getD i 0=A094870 (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 0 < n
    · by_cases h : i < n
      · rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa [termsLength]),
          ← List.getD_eq_getElem?_getD]
        exact ih h
      · have : i=n := by omega
        subst i
        rw [termsAppend hn,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [termsLength]),
          termsLength,Nat.sub_self]
        simpa using (valueEq (n:=n+1) (by omega)).symm
    · have hn : n=0 := by omega
      subst n
      have hi' : i=0 := by omega
      subst i
      rfl

private theorem termMem {n : ℕ} {j : ℕ} (hj : j ∈ Icc 1 n) : A094870 j ∈ terms n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hi : j-1 < n := by omega
  have hv := termsEntry (n:=n) (j-1) hi
  rw [Nat.sub_add_cancel h₁,List.getD_eq_getElem (terms n) 0 (by simpa [termsLength] using hi)] at hv
  rw [← hv]
  exact List.getElem_mem _

private theorem allowedNonempty (n : ℕ) : (allowed n).Nonempty := by
  classical
  let l := terms (n-1)
  let m := l.toFinset.sup id
  have hMax (j : ℕ) : l.getD j 0 ≤ m := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[j]? with
    | none => simp
    | some x =>
      have hx : x ∈ l.toFinset := List.mem_toFinset.mpr (List.mem_of_getElem? h)
      exact (Finset.le_sup (f:=id) hx : x ≤ m)
  refine ⟨2*m+1,by omega,?_,?_⟩
  · intro hin
    have hm : 2*m+1 ≤ m := Finset.le_sup (f:=id) (List.mem_toFinset.mpr hin)
    omega
  · intro i _ _ eq
    have hM : (l.getD (n-1-i) 0:ℤ) ≤ m := by exact_mod_cast hMax (n-1-i)
    have hL : (0:ℤ) ≤ l.getD (n-1-2*i) 0 := by positivity
    change ((2*m+1:ℕ):ℤ)-(l.getD (n-1-i) 0:ℤ)=
      (l.getD (n-1-i) 0:ℤ)-(l.getD (n-1-2*i) 0:ℤ) at eq
    omega

private theorem valueAllowed {n : ℕ} (hn : 2 ≤ n) : A094870 n ∈ allowed n := by
  rw [valueEq hn]
  exact Nat.sInf_mem (allowedNonempty n)

private theorem positiveValue {n : ℕ} (hn : 0 < n) : 0 < A094870 n := by
  by_cases h : 2 ≤ n
  · exact (valueAllowed h).1
  · have : n=1 := by omega
    subst n
    decide

private theorem greedyInjective : Function.Injective A094870 := by
  intro i j he
  suffices h : ∀ i j, i < j → A094870 i ≠ A094870 j by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hji he.symm).elim
  intro p q hpq heq
  by_cases hp : p=0
  · subst p
    have hz : A094870 0=0 := rfl
    have hpos := positiveValue (by omega : 0 < q)
    omega
  · have hnomem := (valueAllowed (by omega : 2 ≤ q)).2.1
    exact hnomem (heq ▸ termMem (mem_Icc.mpr ⟨by omega,by omega⟩))

def H1 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M, ∀ p : ℕ,
  2 * ((Icc 1 (N-N/K/2)).filter fun j => A094870 j % 2 = p).card ≤ N

def H2 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  2 * ((Icc 1 N).filter fun r => N+N/K/2 < 2*A094870 r).card ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2_H1_R1_H2_R1.H1 := by
  intro par med K hk
  obtain ⟨a,ha⟩ := par K hk
  obtain ⟨b,hb⟩ := med K hk
  refine ⟨max a b, fun N hN t _ => ?_⟩
  let F := (Icc 1 N).filter fun n => n + N/K < t ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)
  have w (n : ℕ) (hn : n ∈ F) := (mem_filter.mp hn).2.2
  choose! i hi hj hw using w
  have bound (n : ℕ) (hn : n ∈ F) : 1 ≤ n ∧ n ≤ N ∧ n + N/K < t :=
    ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_Icc.mp (mem_filter.mp hn).1).2,
      (mem_filter.mp hn).2.1⟩
  have fin : 2 * F.card ≤ N := by
    by_cases h : t ≤ N+N/K/2
    · refine le_trans (Nat.mul_le_mul_left 2 ?_) (ha N (by omega) (t%2))
      apply card_le_card_of_injOn (fun n => n-2*i n)
      · intro n hn
        have := hj n hn
        have := hw n hn
        have := bound n hn
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩ <;> dsimp only <;> omega
      intro n hn m hm e
      change n-2*i n = m-2*i m at e
      have u := hw n hn
      rw [e] at u
      have v := greedyInjective (show A094870 (n-i n) = A094870 (m-i m) by
        have := hw m hm
        omega)
      have := hj n hn
      have := hj m hm
      omega
    refine le_trans (Nat.mul_le_mul_left 2 ?_) (hb N (by omega))
    apply card_le_card_of_injOn (fun n => n-i n)
    · intro n hn
      have := hj n hn
      have := hw n hn
      have := bound n hn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩ <;> dsimp only <;> omega
    intro n hn m hm e
    change n-i n = m-i m at e
    have u := hw n hn
    rw [e] at u
    have v := greedyInjective (show A094870 (n-2*i n) = A094870 (m-2*i m) by
      have := hw m hm
      omega)
    have := hj n hn
    have := hj m hm
    omega
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast fin

end OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1
