import OMAStatements.S_mo_474803
import Mathlib

-- Problem: mo-474803
-- Upstream: https://mathoverflow.net/questions/474803
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474803
open OMA.S_mo_474803

lemma logPow {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : padicLog p (p ^ m) = m := by
  suffices ∀ fuel, m ≤ fuel → padicLogAux p fuel (p ^ m) = m from
    this _ (Nat.lt_pow_self hp).le
  induction m with
  | zero =>
    intro fuel _
    cases fuel <;> simp [padicLogAux, Nat.mod_eq_of_lt (show 1 < p from hp)]
  | succ m ih =>
    rintro (_ | fuel) h
    · omega
    have pos : 0 < p := by omega
    rw [padicLogAux, if_pos, pow_succ', Nat.mul_div_cancel_left _ pos, ih fuel (by omega)]
    · omega
    · exact ⟨hp, pow_pos pos _, Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))⟩

lemma square {p k : ℕ} {c : ℤ} {f : ℕ → ℤ} (hp : 2 ≤ p) (hf : f 1 = 1)
    (he : ∀ n, heckeOp p k c f n = f p * f n) :
    f p * f p - f (p * p) = c * ↑(p ^ (k - 1) : ℕ) := by
  have h := he p
  rw [heckeOp, if_pos (dvd_refl _), Nat.div_self (by omega), hf, mul_one] at h
  exact sub_eq_of_eq_add' h.symm

lemma good {p k : ℕ} {c : ℤ} {f : ℕ → ℤ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hc : c = 1 ∨ c = -1) (hf : f 1 = 1) (he : ∀ n, heckeOp p k c f n = f p * f n) :
    f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k := by
  unfold recoverWeight
  rw [square hp hf he]
  constructor
  · have : c ≠ 0 := by omega
    have : 0 < p := by omega
    exact mul_ne_zero (by omega) (by positivity)
  · have ha : c.natAbs = 1 := by omega
    rw [Int.natAbs_mul, ha, one_mul, Int.natAbs_natCast, logPow hp]
    omega

end OMA.Aux_mo_474803

open OMA.S_mo_474803 OMA.Aux_mo_474803

theorem OMA.solution : type_of% @OMA.S_mo_474803.main := by
  refine ⟨?_, ⟨fun _ _ _ _ => good, ?_⟩, ?_⟩
  · intro p k c f hp hf he
    have pos : 0 < p := by omega
    let d := c * (↑(p ^ (k - 1) : ℕ) : ℤ)
    have recu (m : ℕ) :
        f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - d * f (p ^ m) := by
      have h := he (p ^ (m + 1))
      rw [heckeOp, if_pos (dvd_pow_self _ (by omega)), ← pow_succ' p (m + 1)] at h
      rw [show p ^ (m + 1) / p = p ^ m by rw [pow_succ', Nat.mul_div_cancel_left _ pos]] at h
      exact eq_sub_of_add_eq h
    refine ⟨square hp hf he, recu, ?_, ?_⟩
    · intro m
      induction m with
      | zero => simpa [pow_two, hf] using square hp hf he
      | succ m ih =>
        rw [recu (m + 1), pow_succ (c * (↑(p ^ (k - 1) : ℕ) : ℤ)) (m + 1)]
        linear_combination d * ih + f (p ^ (m + 2)) * (recu m)
    · intro hc
      refine ⟨by rw [square hp hf he, hc, zero_mul], ?_⟩
      intro m
      induction m with
      | zero => simp [hf]
      | succ m ih =>
        have h := he (p ^ m)
        simpa [heckeOp, hc, ← pow_succ', ih] using h
  · intro p k l c b f g hp hk hl hc hb hf hg he hj h1 h2
    have hw := (good hp hk hc hf he).2
    rw [h1, h2, (good hp hl hb hg hj).2] at hw
    subst l
    refine ⟨rfl, ?_⟩
    have h := square hp hf he
    rw [h1, h2, square hp hg hj] at h
    have : 0 < p := by omega
    exact mul_right_cancel₀ (by positivity) h.symm
  · decide +kernel
