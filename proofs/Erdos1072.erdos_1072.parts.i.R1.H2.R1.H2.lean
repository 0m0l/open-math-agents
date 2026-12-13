import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1.H2 := by
  intro p a b hp hab
  haveI : Fact p.Prime := ⟨hp⟩
  have hb : b ≤ p - 1 := by omega
  have key : (a.factorial : ZMod p) * (((p - 1).descFactorial b : ℕ) : ZMod p) = (((p - 1).factorial : ℕ) : ZMod p) := by
    have h := Nat.factorial_mul_descFactorial hb
    have : p - 1 - b = a := by omega
    rw [this] at h
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod p)) h
  have wil := ZMod.wilsons_lemma (p := p)
  have hd : (((p - 1).descFactorial b : ℕ) : ZMod p) = (-1) ^ b * (b.factorial : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    have : ∀ i ∈ Finset.range b, (((p - 1 - i : ℕ)) : ZMod p) = (-1) * ((i : ZMod p) + 1) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
      push_cast
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [hd, wil] at key
  have hsq : ((-1 : ZMod p) ^ b) * (-1) ^ b = 1 := by
    rw [← mul_pow]; simp
  calc (a.factorial : ZMod p) * (b.factorial : ZMod p)
      = ((-1 : ZMod p) ^ b * (-1) ^ b) * ((a.factorial : ZMod p) * (b.factorial : ZMod p)) := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ b * ((a.factorial : ZMod p) * ((-1) ^ b * (b.factorial : ZMod p))) := by ring
    _ = -((-1 : ZMod p) ^ b) := by rw [key]; ring
