import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H1: hypothesis H1 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1
-- Proof: the map b ↦ (k ↦ bit (k mod d) of b (k div d)) is a bijection between the two cubes
-- (injective by Nat.eq_of_testBit_eq, equal cardinalities), and List.ofFn_mul identifies the
-- flattened list with List.ofFn of that map.

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1.H1 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1.H1
  intro d vote
  have hk : ∀ k : Fin (2*d*d), k.val / d < 2*d := fun k =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))
  have hdm : ∀ (i j : ℕ), j < d → (i*d+j)/d = i ∧ (i*d+j) % d = j := by
    intro i j hj
    have hd : 0 < d := by omega
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  let φ : (Fin (2*d) → ZMod (2^d)) → (Fin (2*d*d) → Bool) :=
    fun b k => (b ⟨k.val / d, hk k⟩).val.testBit (k.val % d)
  have hφ : ∀ b, List.ofFn (φ b) =
      (List.ofFn (fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val)).flatten := by
    intro b
    rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    obtain ⟨h1, h2⟩ := hdm i.val j.val j.isLt
    simp only [φ, h1, h2]
  have hinj : Function.Injective φ := by
    intro b b' h
    funext i
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < d
    · have hlt : i.val * d + j < 2*d*d := by
        have := i.isLt
        calc i.val * d + j < i.val * d + d := by omega
          _ = (i.val + 1) * d := by ring
          _ ≤ (2*d) * d := Nat.mul_le_mul_right _ this
      have := congrFun h ⟨i.val*d+j, hlt⟩
      obtain ⟨h1, h2⟩ := hdm i.val j hj
      simpa only [φ, h1, h2] using this
    · have hp : 2^d ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hp),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hp)]
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, Nat.mul_comm d (2*d)]
  exact Fintype.expect_bijective φ hbij _ _ (fun b => by rw [hφ])
