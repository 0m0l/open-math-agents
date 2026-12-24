import OMAReductions.R_oeis_a307792_R1_H1_R2_H3_R1
import Mathlib

/-!
The congruence law makes a direct inverse possible. A valid input
has exactly one matching initial residue and exactly one matching
extension of each prefix. This argument does not depend on how the
original sequence is evaluated.
-/
-- Credit: @pankajarm

private def recover := fun (f : ℕ → ℕ) (u : ℕ) =>
    Nat.rec (motive := fun _ => ℕ)
      (∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0)
      (fun k prev =>
        ∑ j ∈ Finset.range 10, let c := prev + 25*10^k*j
          if f c ≡ 2*u [MOD 2*10^(k+4)] then c else 0)

private theorem start (f : ℕ → ℕ) (u : ℕ) :
    recover f u 0 = ∑ j ∈ Finset.range 25, if f j ≡ 2*u [MOD 2000] then j else 0 := rfl

private theorem step (f : ℕ → ℕ) (u k : ℕ) :
    recover f u (k+1) = ∑ j ∈ Finset.range 10, let c := recover f u k + 25*10^k*j
      if f c ≡ 2*u [MOD 2*10^(k+4)] then c else 0 := rfl

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H3_R1.H2 := by
  intro f hf u
  change ∀ k a : ℕ, a < 25*10^k → f a ≡ 2*u [MOD 2*10^(k+3)] → recover f u k = a
  have uniq (k a c : ℕ) (ha : a < 25*10^k) (hc : c < 25*10^k)
      (h : f a ≡ f c [MOD 2*10^(k+3)]) : a = c := by
    have h' := (hf k a c).mp h
    change a % _ = c % _ at h'
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h'
  intro k
  induction k with
  | zero =>
    intro a ha h
    change a < 25 at ha
    change f a ≡ 2*u [MOD 2000] at h
    rw [start, Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha)]
    · exact if_pos h
    · intro j hj hne
      apply if_neg
      intro hj'
      exact hne (uniq 0 j a (Finset.mem_range.mp hj) ha (hj'.trans h.symm))
  | succ k ih =>
    intro a ha h
    let m := 25*10^k
    have hm : 0 < m := by unfold m; positivity
    have hmul : 25*10^(k+1) = m*10 := by rw [pow_succ, ← mul_assoc]
    have hr := Nat.mod_lt a hm
    have he := Nat.mod_add_div a m
    have hd : a / m < 10 := by
      rw [Nat.div_lt_iff_lt_mul hm, mul_comm, ← hmul]
      exact ha
    have hper := (hf k (a % m) a).mpr (Nat.mod_modEq a m)
    have hprev := ih _ hr (hper.trans
      (h.of_dvd (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 10 (by omega)))))
    rw [step, hprev, Finset.sum_eq_single_of_mem (a / m) (Finset.mem_range.mpr hd)]
    · change (if f (a % m + m*(a/m)) ≡ 2*u [MOD 2*10^(k+4)] then a % m + m*(a/m) else 0) = a
      rw [he, if_pos h]
    · intro j hj hne
      dsimp only
      apply if_neg
      intro htrial
      have hb : a % m + m*j < 25*10^(k+1) := by
        have hj' : j + 1 ≤ 10 := Finset.mem_range.mp hj
        have hl := Nat.mul_le_mul_left m hj'
        rw [Nat.mul_succ] at hl
        rw [hmul]
        omega
      have hc := uniq (k+1) _ a hb ha (htrial.trans h.symm)
      exact hne (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (hc.trans he.symm)))
