import OMAStatements.S_mo_121879
import Mathlib

namespace OMA.MO121879

open OMA.S_mo_121879

open OMA.S_mo_121879

open OMA.S_mo_121879
theorem main' : 
    (∀ p : ℚ × ℚ, M (M (M p)) = p) ∧
    (∀ a b c d : ℚ,
      b = -c → -a-b = -d → d = a-c → -c-d = b-d →
      a*a+b*c = a → a*b+b*d = b → c*a+d*c = c → c*b+d*d = d →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1)) ∧
    ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
      (z : F), z^2 + z + 1 = 0 →
      (∃ p : V × V, line z p ∧ p ≠ 0) ∧
      (∃ p : V × V, ¬ line z p) ∧
      (∀ p q : V × V, line z p → line z q → line z (p+q)) ∧
      (∀ (r : F) (p : V × V), line z p → line z (r • p)) ∧
      (∀ (T : V →ₗ[F] V) (n : ℕ) (p : V × V), line z p →
        line z ((M^[n]) (T p.1,T p.2)))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact Prod.ext (show -(-p.2 - (p.1 - p.2)) = p.1 by ring) (show -(p.1 - p.2) - (-p.2 - (p.1 - p.2)) = p.2 by ring)
  · intro a b c d h1 h2 _ _ e1 e2 _ _
    have hc : c = -b := by linarith
    have hd : d = a + b := by linarith
    rw [hc] at e1
    rw [hd] at e2
    have hb : b * (2 * a + b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hb with hb0 | hb1
    · have ha : a * (a - 1) = 0 := by
        rw [hb0] at e1
        linarith
      rcases mul_eq_zero.mp ha with ha0 | ha1
      · exact Or.inl ⟨ha0, hb0, by rw [hc, hb0, neg_zero], by rw [hd, ha0, hb0, add_zero]⟩
      · exact Or.inr ⟨by linarith, hb0, by rw [hc, hb0, neg_zero], by linarith⟩
    · exfalso
      have hb2 : b = 1 - 2 * a := by linarith
      rw [hb2] at e1
      nlinarith [sq_nonneg (2 * a - 1)]
  · intro F V _ _ _ _ z hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hM : ∀ q : V × V, line z q → line z (M q) := by
      intro q hq
      have hq' : q.2 = -(z • q.1) := hq
      have h0 : (z ^ 2 + z + 1) • q.1 = 0 := by rw [hz, zero_smul]
      rw [add_smul, add_smul, one_smul, pow_two, mul_smul] at h0
      show q.1 - q.2 = -(z • (-q.2))
      rw [hq', neg_neg, sub_neg_eq_add, eq_neg_iff_add_eq_zero]
      exact (by abel : q.1 + z • q.1 + z • z • q.1 = z • z • q.1 + z • q.1 + q.1).trans h0
    refine ⟨⟨(v, -(z • v)), rfl, fun h => hv (congrArg Prod.fst h)⟩, ⟨(0, v), fun h => hv ?_⟩, ?_, ?_, ?_⟩
    · have h1 : v = -(z • (0 : V)) := h
      rw [h1, smul_zero, neg_zero]
    · intro p q hp hq
      have hp' : p.2 = -(z • p.1) := hp
      have hq' : q.2 = -(z • q.1) := hq
      show p.2 + q.2 = -(z • (p.1 + q.1))
      rw [hp', hq', smul_add, neg_add]
    · intro r p hp
      have hp' : p.2 = -(z • p.1) := hp
      show r • p.2 = -(z • (r • p.1))
      rw [hp', smul_neg, smul_comm]
    · intro T n p hp
      have hp' : p.2 = -(z • p.1) := hp
      induction n with
      | zero =>
        show T p.2 = -(z • T p.1)
        rw [hp', map_neg, map_smul]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hM _ ih

end OMA.MO121879

theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  exact OMA.MO121879.main'
