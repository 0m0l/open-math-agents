import OMAStatements.S_mo_431962
import Mathlib

-- Problem: mo-431962
-- Upstream: https://mathoverflow.net/questions/431962
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_431962

namespace OMA.Aux_mo_431962

lemma powers (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
    intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
  induction m with
  | zero => simp [intFrobPow]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [intFrobPow, ih.1, Prod.mk.injEq, pow_succ]
    constructor <;> constructor <;> ring

lemma strict (p : Int) (m : Nat) (hp : 2 ≤ p) : ¬ p ^ (m + 1) ∣ p ^ m := by
  intro h
  have pos : 0 < p ^ m := pow_pos (by omega) _
  have bound := Int.le_of_dvd pos h
  rw [pow_succ] at bound
  nlinarith

lemma nilpotent (p : Int) (n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
    ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0)) := by
  constructor
  · intro v
    rw [(powers p n v).1]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, (powers p m _).2]
      intro h
      exact strict p m hp (by simpa using h.2)

end OMA.Aux_mo_431962

open OMA.Aux_mo_431962

theorem OMA.solution : type_of% @OMA.S_mo_431962.main := by
  refine ⟨?_, ?_, ?_, powers, nilpotent, ?_⟩
  · intro R inst W v a b
    have inv (x : R) : W.σInv (W.p * W.σ x) = W.p * x := by
      simpa only [W.σ_mul, W.σ_p] using W.σ_left (W.p * x)
    simp only [frob11, versch11, sympPairing, sub_eq_add_neg, W.σ_add,
      W.σ_neg, W.σ_mul, W.σ_p, W.σ_right, inv, W.σ_left]
    exact ⟨trivial, trivial, by ring, by ring⟩
  · intro R inst W a c ha hc v
    have inj : Function.Injective W.σ := Function.LeftInverse.injective W.σ_left
    constructor
    · apply Prod.ext <;> simp only [quatEnd, frob11, W.σ_add, W.σ_mul, W.σ_p, ha, hc] <;> ring
    · apply Prod.ext <;> apply inj <;>
        simp only [quatEnd, versch11, W.σ_add, W.σ_mul, W.σ_p, W.σ_right, ha, hc] <;> ring
  · intro M F V pmul e hF hV he
    exact ⟨rfl, (congrArg F he).trans (hF e), he.symm, hV e⟩
  · intro p hp
    have h := nilpotent p 2 hp (by decide)
    refine ⟨?_, h.1, h.2, ?_⟩
    · intro v
      simp [zeroModPair, intFrobPow]
    · intro he
      exact strict p 1 hp (by simpa using he.1)
