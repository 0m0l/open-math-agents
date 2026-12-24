import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2

/-!
Finite ternary addresses describe repeated substitution of tripartite bases.
At the first coordinate where the three addresses differ, all three symbols
must occur. Later coordinates are unrestricted. -/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2_H2_R1

/-- Three-witness expansions of a finite ternary base of arbitrary height. -/
def H1 : Prop := ∀ (s h : ℕ) (b : Fin s → Fin h → Fin 3), ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3 ∧ ∃ (i j k : Fin s) (q : Fin h), e={i,j,k} ∧ (∀ l<q, b i l=b j l ∧ b i l=b k l) ∧ b i q=0 ∧ b j q=1 ∧ b k q=2} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- Remaining templates with no ternary address representation. -/
def H2 : Prop := ∀ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)),
    let P := fun e : Finset (Fin s) => e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)
    (¬ ∃ (h : ℕ) (b : Fin s → Fin h → Fin 3), ∀ e, P e → ∃ (i j k : Fin s) (q : Fin h), e={i,j,k} ∧ (∀ l<q, b i l=b j l ∧ b i l=b k l) ∧ b i q=0 ∧ b j q=1 ∧ b k q=2) →
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // P e} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2.H2 := by
  intro tree rest s c _ _
  let P := fun e : Finset (Fin s) => e.card = 3 ∧ c.elim
      (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
      (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)
  by_cases representable : ∃ (h : ℕ) (b : Fin s → Fin h → Fin 3), ∀ e, P e → ∃ (i j k : Fin s) (q : Fin h), e={i,j,k} ∧ (∀ l<q, b i l=b j l ∧ b i l=b k l) ∧ b i q=0 ∧ b j q=1 ∧ b k q=2
  · obtain ⟨h,b,cover⟩ := representable
    let Q := fun e : Finset (Fin s) => e.card=3 ∧ ∃ (i j k : Fin s) (q : Fin h), e={i,j,k} ∧ (∀ l<q, b i l=b j l ∧ b i l=b k l) ∧ b i q=0 ∧ b j q=1 ∧ b k q=2
    have sub := E713Class.expansion_mono P Q (fun e he => ⟨he.1,cover e he⟩)
    intro ε he
    filter_upwards [tree s h b ε he] with n upper
    exact le_trans (Nat.cast_le.mpr sub.extremalNumber_le) upper
  · exact rest s c representable

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R2_H2_R1
