import OMAReductions.R_mo_461569_R1_H3_R1
import Mathlib

/-!
For x² - 10y² = 1124, descent by 19 - 6√10 ends at (42,8) or
(318,100). Both seeds lie on the same orbit modulo 112. On that orbit
16 ∣ y forces 7 ∣ y, ruling out all powers of ten from 10⁴ onward.
-/
namespace SuffixPell

private def orbit (x y : ℕ) : Prop :=
  (x = 42 ∧ y = 8) ∨ (x = 46 ∧ y = 68) ∨ (x = 26 ∧ y = 0) ∨
  (x = 46 ∧ y = 44) ∨ (x = 42 ∧ y = 104) ∨ (x = 94 ∧ y = 100) ∨
  (x = 58 ∧ y = 0) ∨ (x = 94 ∧ y = 12)

private lemma advance (u v : ℕ) (h : orbit (u%112) (v%112)) :
    orbit ((19*u+60*v)%112) ((6*u+19*v)%112) := by
  rw [Nat.add_mod, Nat.add_mod (6*u), Nat.mul_mod 19 u, Nat.mul_mod 60 v,
      Nat.mul_mod 6 u, Nat.mul_mod 19 v]
  unfold orbit at h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] <;> norm_num [orbit]

private lemma seeds : ∀ i : Fin 202, (Nat.sqrt (10*i.val^2+1124))^2 = 10*i.val^2+1124 →
    i.val = 8 ∨ i.val = 100 := by decide +kernel

private theorem descend (x y : ℕ) (e : x^2 = 10*y^2+1124) :
    orbit (x%112) (y%112) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases small : y < 202
    · have h := seeds ⟨y,small⟩
      change (Nat.sqrt (10*y^2+1124))^2 = 10*y^2+1124 → y = 8 ∨ y = 100 at h
      rw [← e, Nat.sqrt_eq'] at h
      rcases h rfl with rfl|rfl
      · have : x = 42 := by nlinarith
        rw [this]; norm_num [orbit]
      · have : x = 318 := by nlinarith
        rw [this]; norm_num [orbit]
    have a : 60*y ≤ 19*x := by nlinarith
    have b : 6*x ≤ 19*y := by nlinarith
    have c : 3*y < x := by nlinarith
    let u := 19*x-60*y
    let v := 19*y-6*x
    have eu : u+60*y = 19*x := Nat.sub_add_cancel a
    have ev : v+6*x = 19*y := Nat.sub_add_cancel b
    have eq : u^2 = 10*v^2+1124 := by
      zify at eu ev e ⊢
      linear_combination (↑u + 19 * ↑x - 60 * ↑y) * eu -
        10 * (↑v + 19 * ↑y - 6 * ↑x) * ev + e
    have h := advance u v (ih v (by omega) u eq)
    rwa [show 19*u+60*v = x by omega, show 6*u+19*v = y by omega] at h

end SuffixPell

theorem OMA.solution : OMA.R_mo_461569_R1_H3_R1.H3 := by
  intro x m hx _ ho e
  let k := m / 2
  have hm : m = 2*k+1 := by unfold k; omega
  have hk : 4 ≤ k := by
    by_contra! h
    rw [hm] at e
    interval_cases k <;> norm_num at e <;> nlinarith
  rw [hm, pow_succ 10, mul_comm 2 k, pow_mul, mul_comm _ 10] at e
  have h := SuffixPell.descend x (10^k) e
  have hd : 16 ∣ (10:ℕ)^k := dvd_trans (by decide : 16 ∣ (10:ℕ)^4) (pow_dvd_pow 10 hk)
  have h7 : 7 ∣ (10:ℕ)^k := by
    unfold SuffixPell.orbit at h
    omega
  exact (by decide : ¬ 7 ∣ (10:ℕ)) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7)
