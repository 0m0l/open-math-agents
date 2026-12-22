import OMAStatements.S_mo_221745
import Mathlib

namespace OMA.P_mo_221745
open OMA.S_mo_221745

theorem v2_odd (n : Nat) (h : n % 2 = 1) : v2Nat n = 0 := by
  rw [v2Nat]; simp [h]

theorem v2_even (n : Nat) (h0 : n ≠ 0) (h : n % 2 = 0) : v2Nat n = 1 + v2Nat (n / 2) := by
  rw [v2Nat]; simp [h0, h]

theorem odd_odd (n : Nat) (h : n % 2 = 1) : oddPartNat n = n := by
  rw [oddPartNat]; simp [h]

theorem odd_even (n : Nat) (h0 : n ≠ 0) (h : n % 2 = 0) : oddPartNat n = oddPartNat (n / 2) := by
  rw [oddPartNat]; simp [h0, h]

theorem part1 : ∀ n : Nat, 1 ≤ n →
    2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h0 : n ≠ 0 := by omega
      have := ih (n / 2) (by omega) (by omega)
      rw [v2_even n h0 h, odd_even n h0 h, pow_add, pow_one]
      refine ⟨?_, this.2⟩
      rw [mul_assoc, this.1]; omega
    · rw [v2_odd n h, odd_odd n h]; simp [h]

theorem uniq : ∀ v m n : Nat, 2 ^ v * m = n → m % 2 = 1 → v = v2Nat n ∧ m = oddPartNat n := by
  intro v
  induction v with
  | zero =>
    intro m n h hm
    simp at h; subst h
    exact ⟨(v2_odd m hm).symm, (odd_odd m hm).symm⟩
  | succ v ih =>
    intro m n h hm
    have hm0 : m ≠ 0 := by omega
    have hp : 0 < 2 ^ v := by positivity
    have hn0 : n ≠ 0 := by
      subst h; positivity
    have hn2 : n % 2 = 0 := by subst h; rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_comm]
    have h' : 2 ^ v * m = n / 2 := by
      subst h; rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2 m, <- Nat.mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    have := ih m (n / 2) h' hm
    rw [v2_even n hn0 hn2, odd_even n hn0 hn2]
    omega

theorem rI_add (x y : Int) : redInt2 (x + y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [Int.add_emod, hx, hy]

theorem rI_sub (x y : Int) : redInt2 (x - y) = xor (redInt2 x) (redInt2 y) := by
  unfold redInt2
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [Int.sub_emod, hx, hy]

theorem rI_mul (x y : Int) : redInt2 (x * y) = (redInt2 x && redInt2 y) := by
  unfold redInt2
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy <;>
    simp [Int.mul_emod, hx, hy]

theorem conj : ∀ P Q A : Mat2F2, mat2F2Mul P Q = mat2F2Id →
    mat2F2Tr (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Tr A ∧
    mat2F2Det (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Det A := by
  unfold Mat2F2 mat2F2Mul mat2F2Id mat2F2Tr mat2F2Det
  decide +kernel

theorem cls : ∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id := by
  unfold Mat2F2
  decide +kernel

theorem comm2 : ∀ M N : Mat2F2, mat2F2Det M = true → mat2F2Det N = true →
    mat2F2Tr M = false → mat2F2Tr N = false → mat2F2Tr (mat2F2Mul M N) = false →
    mat2F2Mul M N = mat2F2Mul N M := by
  unfold Mat2F2
  decide +kernel

end OMA.P_mo_221745

open OMA.S_mo_221745 OMA.P_mo_221745 in
/-- 2-adic recursion by strong induction, mod-2 reduction via parity lemmas, F_2 matrix facts by finite kernel check. -/
theorem OMA.solution : type_of% @OMA.S_mo_221745.main := by
  refine ⟨⟨fun n hn => ⟨(part1 n hn).1, (part1 n hn).2, fun v m h hm => uniq v m n h hm⟩, ?_⟩,
    ⟨rfl, ?_, ?_, conj⟩, cls, ?_⟩
  · intro as bs ha hb hs
    have e1 : as.map (fun a => 2 ^ v2Nat a * oddPartNat a) = as := by
      conv_rhs => rw [← List.map_id as]
      exact List.map_congr_left (fun a h => (part1 a (ha a h)).1)
    have e2 : bs.map (fun b => 2 ^ v2Nat b * oddPartNat b) = bs := by
      conv_rhs => rw [← List.map_id bs]
      exact List.map_congr_left (fun a h => (part1 a (hb a h)).1)
    rw [e1, e2]; exact hs
  · intro A B
    simp [redMat2, mat2ZMul, mat2F2Mul, rI_add, rI_mul]
  · intro A
    simp [redMat2, mat2ZTr, mat2ZDet, mat2F2Tr, mat2F2Det, rI_add, rI_mul, rI_sub]
  · intro G mulG rhoBar hmul hdet
    refine ⟨fun htr => ⟨fun g => ((cls _ (hdet g)).1 (htr g)), fun g h => ?_⟩,
      fun g ht => (cls _ (hdet g)).2.1 ht⟩
    have := htr (mulG g h)
    rw [hmul] at this
    exact comm2 _ _ (hdet g) (hdet h) (htr g) (htr h) this
