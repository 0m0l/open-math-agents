import OMAStatements.S_mo_196087
import Mathlib

namespace OMA.P_mo_196087

theorem inj_aux : ∀ (i j a b : ℕ), (2 * a + 1) * 2 ^ i = (2 * b + 1) * 2 ^ j → a = b ∧ i = j := by
  intro i
  induction i with
  | zero =>
    intro j a b h
    cases j with
    | zero => simp at h; omega
    | succ k =>
      have : (2 * b + 1) * 2 ^ (k + 1) = 2 * ((2 * b + 1) * 2 ^ k) := by ring
      rw [this] at h
      simp at h
      omega
  | succ k ih =>
    intro j a b h
    cases j with
    | zero =>
      have : (2 * a + 1) * 2 ^ (k + 1) = 2 * ((2 * a + 1) * 2 ^ k) := by ring
      rw [this] at h
      simp at h
      omega
    | succ l =>
      have e1 : (2 * a + 1) * 2 ^ (k + 1) = 2 * ((2 * a + 1) * 2 ^ k) := by ring
      have e2 : (2 * b + 1) * 2 ^ (l + 1) = 2 * ((2 * b + 1) * 2 ^ l) := by ring
      rw [e1, e2] at h
      have h' := ih l a b (by omega)
      omega

def phi (p : ℕ × ℕ) : ℕ := (2 * p.1 + 1) * 2 ^ p.2 - 1

theorem phi_pos (p : ℕ × ℕ) : 1 ≤ (2 * p.1 + 1) * 2 ^ p.2 :=
  Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem phi_bij : Function.Bijective phi := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    unfold phi at h
    have h1 := phi_pos (a, i)
    have h2 := phi_pos (b, j)
    simp only at h h1 h2
    have := inj_aux i j a b (by omega)
    rw [this.1, this.2]
  · intro n
    obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    obtain ⟨a, rfl⟩ := hm
    refine ⟨(a, k), ?_⟩
    unfold phi
    simp only
    rw [mul_comm]
    omega

end OMA.P_mo_196087

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hF : Summable (fun i : ℕ => x ^ (2 ^ i)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) ?_
    intro i
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.lt_two_pow_self).le
  refine ⟨hF, ?_, ?_⟩
  · rw [hF.tsum_eq_zero_add]
    have : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := by
      intro i
      rw [← pow_mul, pow_succ, mul_comm]
    rw [tsum_congr this]
    simp
  · set f : ℕ → ℝ := fun n => x ^ (n + 1) with hfdef
    have hf : Summable f := by
      have := (summable_geometric_of_abs_lt_one hx).mul_left x
      refine this.congr ?_
      intro n
      simp [hfdef, pow_succ, mul_comm]
    have hfs : ∑' n, f n = x / (1 - x) := by
      have : ∀ n, f n = x * x ^ n := by intro n; simp [hfdef, pow_succ, mul_comm]
      rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_abs_lt_one hx, div_eq_mul_inv]
    set e : ℕ × ℕ ≃ ℕ := Equiv.ofBijective _ OMA.P_mo_196087.phi_bij with hedef
    set G : ℕ × ℕ → ℝ := fun p => (x ^ (2 * p.1 + 1)) ^ (2 ^ p.2) with hGdef
    have hGe : G = fun p => f (e p) := by
      funext p
      simp only [hGdef, hfdef, hedef, Equiv.ofBijective_apply, OMA.P_mo_196087.phi]
      rw [← pow_mul]
      congr 1
      have := OMA.P_mo_196087.phi_pos p
      omega
    have hG : Summable G := by
      rw [hGe]
      exact (e.summable_iff (f := f)).mpr hf
    refine ⟨hG.prod, ?_⟩
    have h1 := hG.tsum_prod
    have h2 : ∑' p, G p = ∑' n, f n := by
      rw [hGe]
      exact e.tsum_eq f
    rw [← hfs, ← h2, h1]
