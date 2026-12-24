import OMAReductions.R_opg_fractional_hadwiger_R1

/-! The graph-minor input only concerns integer vertex multiplicities. Rounding
scaled dual weights down loses at most one unit per vertex, independently of
the scaling factor. The separate duality input is independent of minors. -/
namespace OMA.R_opg_fractional_hadwiger_R1_H2_R1

open Finset OMA.S_opg_fractional_hadwiger

/-- Upper half of finite fractional-colouring LP duality, including empty graphs. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : ℝ),
  (∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ 1) →
    ∑ v, w v ≤ b) → chif G ≤ b

/-- Every multiset of vertices contains an independent set carrying at least
a 1/had share of its multiplicity, stated without division. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : V → ℕ),
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ (∑ v, a v) ≤ had G * ∑ v ∈ I, a v

theorem main : H1 → H2 → OMA.R_opg_fractional_hadwiger_R1.H2 := by
  intro dual integer V _ _ G
  apply dual
  intro w nonneg feasible
  by_contra! bad
  have gap : 0 < (∑ v, w v)-(had G : ℝ) := sub_pos.mpr bad
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((Fintype.card V : ℝ)/((∑ v, w v)-(had G : ℝ)))
  have hlarge := (div_lt_iff₀ gap).mp hQ
  let a := fun v => ⌊(Q:ℝ)*w v⌋₊
  have lo (v) : (a v : ℝ) ≤ (Q:ℝ)*w v := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nonneg v))
  have hi (v) : (Q:ℝ)*w v ≤ (a v : ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨I,hI,hcount⟩ := integer V G a
  have htotal : (∑ v, (a v : ℝ)) ≤ (had G : ℝ)* ∑ v ∈ I, (a v : ℝ) := by exact_mod_cast hcount
  have hind : (∑ v ∈ I, (a v : ℝ)) ≤ Q := calc
    _ ≤ ∑ v ∈ I, (Q:ℝ)*w v := sum_le_sum fun v _ => lo v
    _ = _ := (mul_sum ..).symm
    _ ≤ (Q:ℝ)*1 := mul_le_mul_of_nonneg_left (feasible I hI) (Nat.cast_nonneg _)
    _ = _ := mul_one _
  have loss := sum_le_sum (s := (univ : Finset V)) (fun v _ => hi v)
  rw [← mul_sum,sum_add_distrib] at loss
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at loss
  have bound := htotal.trans (mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg _))
  nlinarith
end OMA.R_opg_fractional_hadwiger_R1_H2_R1
