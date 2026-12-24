import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat

/-! Finiteness of dyadic exponents by coordinatewise comparison of supports. -/

private abbrev T (c D k : ℕ) : Set ℕ := {a | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
  ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}

private lemma fixed_size (c D k : ℕ) (hc : 0 < c) : (T c D k).Finite := by
  classical
  by_contra hT
  have := Set.Infinite.to_subtype hT
  let a := Nat.Subtype.orderIsoOfNat (T c D k)
  choose S card pos bal using fun n => (a n).2
  let x n (i : Fin k) := (((S n).equivFinOfCardEq (card n)).symm i : ℕ)
  have transfer n (g : ℕ → ℕ) : ∏ i, g (x n i) = ∏ p ∈ S n, g p :=
    (Fintype.prod_equiv ((S n).equivFinOfCardEq (card n)).symm _ _ fun _ => rfl).trans (Finset.prod_coe_sort _ _)
  obtain ⟨i,j,hij,hx⟩ := wellQuasiOrdered_le x
  have cross : (∏ p ∈ S j, (1+p)) * (∏ p ∈ S i, p) ≤ (∏ p ∈ S i, (1+p)) * (∏ p ∈ S j, p) := by
    simp only [← transfer, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun l _ => by have : x i l ≤ x j l := hx l; nlinarith
  linarith [Nat.mul_le_mul_left ((2^(a i).1+1)*(2^(a j).1+1)*D) cross,
    congrArg ((2^(a i).1+1)*(∏ p ∈ S i, p)*·) (bal j),
    congrArg ((2^(a j).1+1)*(∏ p ∈ S j, p)*·) (bal i),
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right one_lt_two (a.strictMono hij))
      (mul_pos hc (mul_pos (Finset.prod_pos (pos i)) (Finset.prod_pos (pos j))))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2.H2 := fun c D K hc _ =>
  ((Set.finite_Iic K).biUnion fun k _ => fixed_size c D k hc).subset fun _ ⟨S, hK, hp, h⟩ =>
    Set.mem_biUnion hK ⟨S, rfl, hp, h⟩
