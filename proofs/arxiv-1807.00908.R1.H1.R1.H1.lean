import OMAReductions.R_arxiv_1807_00908_R1_H1_R1
import Mathlib

namespace Affine7

open OMA.S_arxiv_1807_00908

/-- Follow one step of a progression if all its terms take the same branch. -/
def next (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 1 then none
  else if b % 2 = 0 then some (a / 2, b / 2)
  else if a % 4 = 2 then none
  else if b % 4 = 1 then some (7 * a, 7 * b + 1)
  else some (7 * a, 7 * b - 1)

lemma next_sound {a b c d : ℕ} (h : next a b = some (c,d)) (q : ℕ) :
    f (a*q+b) = c*q+d := by
  have hm (m : ℕ) : (a*q+b) % m = ((a % m)*q+b) % m := by
    rw [Nat.add_mod, Nat.mul_mod]
    rw [Nat.add_mod ((a % m) * q), Nat.mul_mod (a % m), Nat.mod_mod]
    simp only [Nat.mod_mod]
    have hh := Nat.mul_mod (a % m) q m
    rw [Nat.mod_mod] at hh
    rw [hh]
  unfold next at h
  split at h
  · contradiction
  split at h
  · rename_i ha hb
    cases h
    have hm2 : (a*q+b) % 2 = 0 := by rw [hm 2, show a % 2 = 0 by omega]; simpa
    have ha2 : a = 2*(a/2) := by omega
    have hb2 : b = 2*(b/2) := by omega
    unfold f
    rw [if_neg (by omega), if_neg (by omega)]
    conv_lhs => rw [ha2, hb2, show 2 * (a / 2) * q + 2 * (b / 2) = 2 * ((a / 2) * q + b / 2) by ring]
    omega
  · rename_i ha hb
    split at h
    · contradiction
    rename_i ha4
    have ha0 : a % 4 = 0 := by omega
    have hr : (a*q+b) % 4 = b % 4 := by rw [hm 4,ha0]; simp
    split at h
    · rename_i hb4
      cases h
      unfold f
      rw [if_pos (hr.trans hb4)]
      ring
    · rename_i hb4
      cases h
      unfold f
      rw [if_neg (by omega), if_pos (by omega)]
      have hpos : 1 ≤ 7 * b := by omega
      have hmul : 7 * (a*q+b) = (7*a)*q+7*b := by ring
      omega

def cert (base r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ base ∧ b < r)
  | fuel+1, a, b =>
    if a ≤ base ∧ b < r then true
    else match next a b with
      | none => false
      | some (c,d) => cert base r fuel c d

lemma cert_sound {base r fuel a b : ℕ} (h : cert base r fuel a b = true) (q : ℕ) :
    ∃ k : ℕ, f^[k] (a*q+b) < base*q+r := by
  have stop (a b : ℕ) (ht : a ≤ base ∧ b < r) : ∃ k : ℕ, f^[k] (a*q+b) < base*q+r :=
    ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q ht.1) ht.2⟩
  induction fuel generalizing a b with
  | zero => exact stop a b (of_decide_eq_true h)
  | succ fuel ih =>
    by_cases ht : a ≤ base ∧ b < r
    · exact stop a b ht
    simp only [cert, if_neg ht] at h
    split at h
    · contradiction
    · rename_i c d he
      obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1, by rwa [Function.iterate_succ_apply, next_sound he]⟩
end Affine7

private def coveredResidues : List ℕ :=
  [3, 27, 99, 139, 227, 339, 355, 363, 403, 475, 483, 515,
    539, 587, 651, 715, 739, 771, 795, 851, 875, 899, 915, 923,
    987, 1027, 1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427,
    1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939,
    2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387,
    2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923,
    2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347,
    3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803,
    3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235,
    4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811,
    4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251,
    5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715,
    5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147,
    6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619,
    6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131,
    7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571,
    7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043,
    8083, 8107, 8155, 8163]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem residues_certified :
    coveredResidues.all (fun r => Affine7.cert 8192 r 16 8192 r) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hr
  change n % 8192 ∈ coveredResidues at hr
  have h := List.all_eq_true.mp residues_certified _ hr
  obtain ⟨k, hk⟩ := Affine7.cert_sound h (n / 8192)
  have hn : 8192 * (n / 8192) + n % 8192 = n := by omega
  exact ⟨k, hn ▸ hk⟩
