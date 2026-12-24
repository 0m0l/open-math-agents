import OMAStatements.S_arxiv_1812_02032
import Mathlib

-- Problem: arxiv-1812.02032
-- Upstream: https://arxiv.org/abs/1812.02032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.lucasPow (p : ℕ) [Fact p.Prime] (m c : ℕ) : ∀ r s t : ℕ, s < p ^ r → t < p ^ r →
    (((m * p ^ r + s).choose (c * p ^ r + t) : ℕ) : ZMod p)
      = ((m.choose c : ℕ) : ZMod p) * ((s.choose t : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have L : ∀ n k : ℕ, ((n.choose k : ℕ) : ZMod p)
      = (((n % p).choose (k % p) : ℕ) : ZMod p) * (((n / p).choose (k / p) : ℕ) : ZMod p) := by
    intro n k
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
  intro r
  induction r with
  | zero =>
    intro s t hs ht
    have h1 : s = 0 := by simpa using hs
    have h2 : t = 0 := by simpa using ht
    subst h1; subst h2; simp
  | succ r ih =>
    intro s t hs ht
    have e : ∀ x u : ℕ, x * p ^ (r + 1) + u = u + p * (x * p ^ r) := by
      intro x u; ring
    have hs' : s / p < p ^ r := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hs; linarith)
    have ht' : t / p < p ^ r := Nat.div_lt_of_lt_mul (by rw [pow_succ] at ht; linarith)
    rw [L, e, e, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
      Nat.add_comm (s / p), Nat.add_comm (t / p), ih _ _ hs' ht', L s t]
    ring

theorem OMA.key (p r j m c : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hj : j ≤ p ^ r - 2)
    (hm : m ≤ j) (hc : c ≤ j) :
    (((j + m * (p ^ r - 1)).choose (j + c * (p ^ r - 1)) : ℕ) : ZMod p)
      = if m = c then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have e : ∀ x : ℕ, x ≤ j → j + x * (p ^ r - 1) = x * p ^ r + (j - x) := by
    intro x hx
    obtain ⟨Q, hQ⟩ : ∃ Q, p ^ r = Q + 1 := ⟨p ^ r - 1, by omega⟩
    rw [hQ, Nat.add_sub_cancel, Nat.mul_succ]
    omega
  rw [e m hm, e c hc, OMA.lucasPow p m c r _ _ (by omega) (by omega)]
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [Nat.choose_eq_zero_of_lt (show j - m < j - c by omega)]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  have K := fun m c hm hc => OMA.key p r j m c hp hr hj hm hc
  simp only [OMA.S_arxiv_1812_02032.M, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, K _ _ (by omega) (by omega)]
    by_cases h : (a : ℕ) + a + 1 = n
    · rw [if_pos h, if_pos (by omega), mul_one]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  · have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    rw [if_neg hab, K _ _ (by omega) (by omega), K _ _ (by omega) (by omega),
      if_neg (show ¬ (n - ((a : ℕ) + 1) = n - ((b : ℕ) + 1)) by omega)]
    by_cases h : (a : ℕ) + b + 1 = n
    · rw [if_pos h, if_pos (by omega)]; ring
    · rw [if_neg h, if_neg (by omega)]; ring
