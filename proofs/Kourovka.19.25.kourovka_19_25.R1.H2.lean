import OMAReductions.R_Kourovka_19_25_kourovka_19_25_R1

/-! The affine-line group in the counterexample of van Doorn, Judin, Monticone
and Morrison. We count its orders, and those of the two other factors, before
combining the three distributions by least common multiples. -/

open Finset

namespace Affine42

structure A where
  u : ZMod 6
  t : ZMod 7
deriving DecidableEq, Fintype

 lemma q0 {a b : A} (hu : a.u = b.u) (ht : a.t = b.t) : a = b := by
  cases a
  cases b
  congr

 def q1 (u : ZMod 6) : ZMod 7 := 3^u.val

 theorem q2 : ∀ u v, q1 (u+v) = q1 u * q1 v := by decide
 theorem q3 : q1 0 = 1 := by decide

instance : Group A where
  one := ⟨0,0⟩
  mul a b := ⟨a.u+b.u,a.t+q1 a.u*b.t⟩
  inv a := ⟨-a.u,-(q1 (-a.u)*a.t)⟩
  mul_assoc a b c := by
    apply q0
    · exact add_assoc _ _ _
    · change a.t + q1 a.u * b.t + q1 (a.u+b.u) * c.t =
        a.t + q1 a.u * (b.t + q1 b.u * c.t)
      rw [q2]
      ring
  one_mul a := by
    apply q0
    · exact zero_add _
    · change 0 + q1 0 * a.t = a.t
      rw [q3, one_mul, zero_add]
  mul_one a := by
    apply q0
    · exact add_zero _
    · change a.t + q1 a.u * 0 = a.t
      rw [mul_zero, add_zero]
  inv_mul_cancel a := by
    apply q0
    · exact neg_add_cancel _
    · exact neg_add_cancel _

 abbrev q4 := Multiplicative (ZMod 6)
 abbrev q5 := Equiv.Perm (Fin 4)

 def q6 (u : q4) : ℕ := ![1,6,3,2,3,6] u.toAdd
 def q7 (p : q5) : ℕ :=
  if p = 1 then 1 else if p ^ 2 = 1 then 2 else if p ^ 3 = 1 then 3 else 4
 def q8 (a : A) : ℕ :=
  if a.u = 0 then (if a.t = 0 then 1 else 7) else q6 (Multiplicative.ofAdd a.u)

 lemma q9 {G : Type} [Group G] (v : G) {n : ℕ}
    (hc : 0 < n ∧ v ^ n = 1 ∧ ∀ i : Fin n, 0 < i.val → v ^ i.val ≠ 1) :
    orderOf v = n :=
  (orderOf_eq_iff hc.1).mpr ⟨hc.2.1, fun i hi hp => hc.2.2 ⟨i,hi⟩ hp⟩

 lemma q10 (u : q4) : orderOf u = q6 u :=
  q9 u ((by decide : ∀ v : q4, 0 < q6 v ∧ v^(q6 v) = 1 ∧
    ∀ i : Fin (q6 v), 0 < i.val → v^i.val ≠ 1) u)
 lemma q11 (p : q5) : orderOf p = q7 p :=
  q9 p ((by decide +kernel : ∀ v : q5, 0 < q7 v ∧ v^(q7 v) = 1 ∧
    ∀ i : Fin (q7 v), 0 < i.val → v^i.val ≠ 1) p)
 lemma q12 (a : A) : orderOf a = q8 a :=
  q9 a ((by decide : ∀ v : A, 0 < q8 v ∧ v^(q8 v) = 1 ∧
    ∀ i : Fin (q8 v), 0 < i.val → v^i.val ≠ 1) a)

 lemma q13 {T : Type} [Fintype T] (o : T → ℕ)
    (rangeOrder : Finset ℕ) (inside : ∀ a, o a ∈ rangeOrder) (m : ℕ → ℕ)
    (count : ∀ n ∈ rangeOrder, (univ.filter (fun a => o a = n)).card = m n)
    (f : ℕ → ℕ) :
    ∑ a, f (o a) = ∑ n ∈ rangeOrder, m n * f n := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := o) (fun a _ => inside a)]
  apply sum_congr rfl
  intro n hn
  rw [← count n hn]
  exact sum_const_nat fun a ha => congrArg f (mem_filter.mp ha).2

 def q14 (n : ℕ) : ℕ := match n with
  | 1 => 1 | 2 => 7 | 3 => 14 | 6 => 14 | 7 => 6 | _ => 0

 def q15 (n : ℕ) : ℕ := match n with
  | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0

 def q16 (n : ℕ) : ℕ := match n with
  | 1 => 1 | 2 => 1 | 3 => 2 | 6 => 2 | _ => 0

 lemma q17 (f : ℕ → ℕ) : ∑ a : A, f (q8 a) =
    ∑ n ∈ ({1,2,3,6,7} : Finset ℕ), q14 n * f n := by
  apply q13 _ _ (by decide)
  intro n hn
  fin_cases hn <;> decide

 lemma q18 (f : ℕ → ℕ) : ∑ p : q5, f (q7 p) =
    ∑ n ∈ ({1,2,3,4} : Finset ℕ), q15 n * f n := by
  apply q13 _ _ (by decide)
  intro n hn
  fin_cases hn <;> decide

 lemma q19 (f : ℕ → ℕ) : ∑ u : q4, f (q6 u) =
    ∑ n ∈ ({1,2,3,6} : Finset ℕ), q16 n * f n := by
  apply q13 _ _ (by decide)
  intro n hn
  fin_cases hn <;> decide

theorem q20 : ∃ (K : Type) (_ : Group K) (_ : Fintype K), Fintype.card K = 42 ∧
    ∑ h : Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × K, Nat.totient (orderOf h) = 23984 := by
  refine ⟨A, inferInstance, inferInstance, by decide, ?_⟩
  simp only [Fintype.sum_prod_type, Prod.orderOf_mk, q10, q11, q12]
  let valuesA : Finset ℕ := {1,2,3,6,7}
  let valuesS : Finset ℕ := {1,2,3,4}
  let valuesC : Finset ℕ := {1,2,3,6}
  let term (c z a : ℕ) := Nat.totient (c.lcm (z.lcm a))
  calc
    _ = ∑ u : q4, ∑ p : q5, ∑ a ∈ valuesA, q14 a * term (q6 u) (q7 p) a := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro p _
      exact q17 (term (q6 u) (q7 p))
    _ = ∑ u : q4, ∑ z ∈ valuesS, q15 z *
        ∑ a ∈ valuesA, q14 a * term (q6 u) z a := by
      apply sum_congr rfl
      intro u _
      exact q18 (fun z => ∑ a ∈ valuesA, q14 a * term (q6 u) z a)
    _ = ∑ c ∈ valuesC, q16 c * ∑ z ∈ valuesS, q15 z *
        ∑ a ∈ valuesA, q14 a * term c z a :=
      q19 (fun c => ∑ z ∈ valuesS, q15 z * ∑ a ∈ valuesA, q14 a * term c z a)
    _ = 23984 := by decide

end Affine42

theorem OMA.solution : OMA.R_Kourovka_19_25_kourovka_19_25_R1.H2 := Affine42.q20
