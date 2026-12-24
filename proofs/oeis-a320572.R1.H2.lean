import OMAReductions.R_oeis_a320572_R1
import Mathlib

/-!
The residue class n = 140624 mod 250000 is n = 16 w with w = 8789 mod 5^6.
For p + 1 ≤ 4 k, the digits of position at most p of n^k depend only on
w mod 5^(p+1), because 2^(p+1) already divides 16^k. A base-5 suffix tree of
41 nodes (depth at most 14) finds a digit 5 in every class. The tree-certificate
pattern follows the one in reductions/oeis-a320572.R1.lean.
-/

namespace OMA.P_oeis_a320572_R1_H2

def tree5 (hit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, j, r => hit j r
  | fuel+1, j, r => hit j r || (List.range 5).all (fun t =>
      tree5 hit fuel (j+1) (r + 5^(j+1)*t))

theorem tree5_sound {w : ℕ} {hit : ℕ → ℕ → Bool} {P : Prop}
    (local_ok : ∀ j r, w % 5^(j+1) = r → hit j r = true → P) :
    ∀ fuel j r, w % 5^(j+1) = r → tree5 hit fuel j r = true → P := by
  intro fuel
  induction fuel with
  | zero => exact fun j r hr h => local_ok j r hr h
  | succ fuel ih =>
    intro j r hr h
    rcases Bool.or_eq_true_iff.mp h with leaf | branches
    · exact local_ok j r hr leaf
    · let t := (w / 5^(j+1)) % 5
      apply ih (j+1) (r + 5^(j+1)*t)
      · rw [pow_succ 5 (j+1), Nat.mod_mul, hr]
      · exact List.all_eq_true.1 branches t (List.mem_range.2 (Nat.mod_lt _ (by decide)))

def hit5 (j r : ℕ) : Bool :=
  (List.range 14).any fun i => (List.range (j+1)).any fun p =>
    decide (p+1 ≤ 4*(i+1)) && ((16*r)^(i+1) % 10^(p+1) / 10^p == 5)

theorem mem_of_getD {l : List ℕ} {p : ℕ} (h : l.getD p 0 = 5) : 5 ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hh : l[p]? with
  | none => simp [hh] at h
  | some x =>
    simp [hh] at h
    subst h
    exact List.mem_of_getElem? hh

theorem hit5_local {w j r : ℕ} (hr : w % 5^(j+1) = r) (h : hit5 j r = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 5 ∈ Nat.digits 10 ((16*w) ^ k) := by
  obtain ⟨i, hi, ei⟩ := List.any_eq_true.mp h
  obtain ⟨p, hp, ep⟩ := List.any_eq_true.mp ei
  obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp ep
  have hk := List.mem_range.mp hi
  have hpj := List.mem_range.mp hp
  have hs' := of_decide_eq_true hs
  have he' := beq_iff_eq.1 he
  have hw : w ≡ r [MOD 5^(j+1)] := hr ▸ (Nat.mod_modEq ..).symm
  have hdvd : 10^(p+1) ∣ 16^(i+1) * 5^(j+1) := by
    rw [show (10:ℕ) = 2 * 5 by norm_num, mul_pow]
    apply Nat.mul_dvd_mul
    · rw [show (16:ℕ) = 2^4 by norm_num, ← pow_mul]
      exact Nat.pow_dvd_pow 2 hs'
    · exact Nat.pow_dvd_pow 5 (by omega)
  have hm := ((hw.pow (i+1)).mul_left' (16^(i+1))).of_dvd hdvd
  rw [← mul_pow, ← mul_pow] at hm
  refine ⟨i+1, by omega, by omega, ?_⟩
  apply mem_of_getD (p := p)
  rw [Nat.getD_digits _ _ (by norm_num), ← Nat.mod_mul_right_div_self, ← pow_succ, hm]
  exact he'

set_option maxRecDepth 10000 in
theorem cert : tree5 hit5 8 5 8789 = true := by
  decide +kernel

end OMA.P_oeis_a320572_R1_H2

theorem OMA.solution : OMA.R_oeis_a320572_R1.H2 := by
  intro n hn
  have h16 : n = 16 * (n / 16) := by omega
  have hw : (n / 16) % 5^(5+1) = 8789 := by norm_num; omega
  rw [h16]
  exact OMA.P_oeis_a320572_R1_H2.tree5_sound
    (fun j r hr h => OMA.P_oeis_a320572_R1_H2.hit5_local hr h) 8 5 8789 hw
    OMA.P_oeis_a320572_R1_H2.cert
