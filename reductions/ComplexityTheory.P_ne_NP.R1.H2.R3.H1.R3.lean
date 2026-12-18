import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1
-- Credit: @rara-error

/-!
A multivalued search route. A sampler gives a uniform prefix and one of two
distinct, equally likely two-bit completions. The pair may vary arbitrarily
with the prefix. Even selecting ONE valid completion must be hard.
A deterministic two-step policy gets at most three of the four predictions
right across the two paths. Equality forces its own path to be valid.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3
open ComplexityTheory Finset
open scoped BigOperators

def H1 : Prop :=
  ∃ (G : List Bool → List Bool) (u v : List Bool → Bool × Bool),
    IsPolyTime G ∧ (∀ s, (G s).length = s.length + 1) ∧ (∀ x, u x ≠ v x) ∧
    (∀ (m : ℕ) (F : List Bool → ℚ),
      (𝔼 s : Fin (m+1) → Bool, F (G (List.ofFn s))) =
        𝔼 y : Fin m → Bool,
          let x := List.ofFn y
          (F (x ++ [(u x).1, (u x).2]) + F (x ++ [(v x).1, (v x).2])) / 2) ∧
    ∀ D : List Bool → List Bool, IsPolyTime D → ∃ x,
      D x ≠ [(u x).1, (u x).2] ∧ D x ≠ [(v x).1, (v x).2]

def H2 : Prop :=
  ∀ A : List Bool × List Bool → Bool, IsPolyTime A →
    IsPolyTime (fun x : List Bool =>
      let a := A (x, [false, false])
      [a, A (x ++ [a], [false])])

lemma policy (u v : Bool × Bool) (a : Bool) (b : Bool → Bool) (h : u ≠ v) :
    let score := fun z : Bool × Bool =>
      (if a = z.1 then (1 : ℚ) else 0) + (if b z.1 = z.2 then (1 : ℚ) else 0)
    score u + score v ≤ 3 ∧
      ([a, b a] ≠ [u.1,u.2] ∧ [a, b a] ≠ [v.1,v.2] → score u + score v < 3) := by
  dsimp only
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases a <;>
    cases hf : b false <;> cases ht : b true <;> simp_all <;> norm_num

lemma strictAvg {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℚ) (c : ℚ)
    (i : ι) (h : ∀ j, f j ≤ c) (hh : f i < c) : (𝔼 j, f j) < c := by
  exact expect_lt (fun j _ => h j) ⟨i, mem_univ _, hh⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290286 (@rara-error)
lemma fair (n i : ℕ) (hi : i < n) (B : List Bool → Bool) :
    (𝔼 x : Fin n → Bool, if (B ((List.ofFn x).take i) == (List.ofFn x)[i]?.getD false)
      then (1 : ℚ) else 0) = 1/2 := by
  let flip := fun (x : Fin n → Bool) (j : Fin n) => if j.val = i then !(x j) else x j
  have inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases h : j.val = i <;> simp [flip, h]
  let f := fun x : Fin n → Bool =>
    if (B ((List.ofFn x).take i) == (List.ofFn x)[i]?.getD false) then (1 : ℚ) else 0
  have h (x : Fin n → Bool) : f (flip x) = 1 - f x := by
    have pre : (List.ofFn (flip x)).take i = (List.ofFn x).take i := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have hji : j < i := by simp at hj; omega
      simp [List.getElem_take, flip, hji.ne]
    dsimp only [f]
    rw [pre]
    simp only [List.getElem?_ofFn, dif_pos hi, Option.getD_some]
    cases _hb : B ((List.ofFn x).take i) <;> cases hx : x ⟨i, hi⟩ <;> simp [flip, hx]
  have he : (𝔼 x, (1 - f x)) = 𝔼 x, f x :=
    Fintype.expect_equiv inv.toPerm _ _ (fun x => (h x).symm)
  rw [expect_sub_distrib, Fintype.expect_const] at he
  change (𝔼 x, f x) = 1/2
  linarith



theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.H1 := by
  rintro ⟨G,u,v,hG,len,u_ne,law,hard⟩ closure
  refine ⟨G,hG,len,?_⟩
  intro A hA
  obtain ⟨w, hw⟩ := hard _ (closure A hA)
  let m := w.length
  refine ⟨m+1, ?_⟩
  let gain := fun (x : List Bool) (i : ℕ) =>
    (𝔼 r : Fin (m+1-i+1) → Bool,
      if A (x.take i, List.ofFn r) = x[i]?.getD false then (1 : ℚ) else 0) - 1/2
  change (𝔼 s : Fin (m+1) → Bool, ∑ i ∈ range (m+1+1), gain (G (List.ofFn s)) i) < 1/2
  have early : (𝔼 s : Fin (m+1) → Bool, ∑ i ∈ range m, gain (G (List.ofFn s)) i) = 0 := by
    rw [expect_sum_comm]
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    have peel (y : Fin m → Bool) (z : Bool × Bool) :
        gain (List.ofFn y ++ [z.1,z.2]) i = gain (List.ofFn y) i := by
      have h : i < (List.ofFn y).length := by simpa using lt
      simp only [gain, List.take_append_of_le_length h.le, List.getElem?_append_left h]
    rw [law m (fun x => gain x i)]
    simp only [peel, add_self_div_two]
    unfold gain
    rw [expect_sub_distrib, Fintype.expect_const, expect_comm, sub_eq_zero]
    rw [← Fintype.expect_const (ι := Fin (m+1-i+1) → Bool) (1/2 : ℚ)]
    apply expect_congr rfl
    intro r _
    simpa only [beq_iff_eq] using fair m i lt (fun p => A (p,List.ofFn r))
  let late := fun x => gain x m + gain x (m+1)
  simp only [sum_range_succ, expect_add_distrib, early, zero_add]
  rw [← expect_add_distrib, law m late]
  let score := fun (x : List Bool) (z : Bool × Bool) (r : Fin 2 → Bool) (t : Fin 1 → Bool) =>
    (if A (x,List.ofFn r) = z.1 then (1 : ℚ) else 0) +
    (if A (x ++ [z.1],List.ofFn t) = z.2 then (1 : ℚ) else 0)
  have evalLate (x : List Bool) (hx : x.length = m) (z : Bool × Bool) :
      late (x ++ [z.1,z.2]) = (𝔼 r, 𝔼 t, score x z r t) - 1 := by
    have take : (x ++ [z.1,z.2]).take (m+1) = x ++ [z.1] := by
      rw [← hx, List.take_append]
      simp
    unfold late gain
    rw [show m+1-m+1 = 2 by omega, show m+1-(m+1)+1 = 1 by omega]
    simp only [take, List.take_left' hx,
      List.getElem?_append_right (show x.length ≤ m by omega),
      List.getElem?_append_right (show x.length ≤ m+1 by omega),
      hx, Nat.sub_self, Nat.add_sub_cancel_left, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, score, expect_add_distrib, Fintype.expect_const]
    ring
  let f := fun (y : Fin m → Bool) r t =>
    score (List.ofFn y) (u (List.ofFn y)) r t + score (List.ofFn y) (v (List.ofFn y)) r t
  have bound (y : Fin m → Bool) (r : Fin 2 → Bool) (t : Fin 1 → Bool) : f y r t ≤ 3 :=
    (policy _ _ (A (List.ofFn y,List.ofFn r))
      (fun a => A (List.ofFn y ++ [a], List.ofFn t)) (u_ne (List.ofFn y))).1
  have strict : f w.get (fun _ => false) (fun _ => false) < 3 := by
    unfold f
    rw [List.ofFn_get]
    apply (policy _ _ (A (w,List.ofFn (fun _ : Fin 2 => false)))
      (fun a => A (w ++ [a], List.ofFn (fun _ : Fin 1 => false))) (u_ne w)).2
    simpa using hw
  have total : (𝔼 y, 𝔼 r, 𝔼 t, f y r t) < 3 := by
    refine strictAvg _ _ w.get (fun y => expect_le univ_nonempty fun r _ =>
      expect_le univ_nonempty fun t _ => bound y r t) ?_
    refine strictAvg _ _ (fun _ => false)
      (fun r => expect_le univ_nonempty fun t _ => bound _ r t) ?_
    exact strictAvg _ _ _ (bound _ _) strict
  simp only [f, expect_add_distrib] at total
  simp only [evalLate _ List.length_ofFn, ← expect_div, expect_add_distrib,
    expect_sub_distrib, Fintype.expect_const]
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3
