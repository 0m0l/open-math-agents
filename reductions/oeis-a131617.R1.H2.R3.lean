import OMAReductions.R_oeis_a131617_R1
import Mathlib

/-!
# Negative exponent offsets in the tail of OEIS A131617

Write `s = (9*t + 5) * 3^a`. For exponents `k` such that
`500 * 10^(s-4)` divides `k + a + 4`, the least residue `y` of `3^k` modulo
`10^s` satisfies `3^(a+4) * y = 1 + (45*3^a-1) * 10^s`. Its leading digit
in that suffix is five. The shortest width (`t = 0`) already eliminates all
these progressions. For example, `k = 4996 mod 5000` gives the suffix 54321.

The two remaining questions concern powers of nine and three times powers of
nine outside the eliminated progressions.
-/

namespace OMA.R_oeis_a131617_R1_H2_R3

private theorem width_ge (a t : ℕ) : 5 ≤ ((9*t+5)*3^a) := by
  have hb : 0 < (3 : ℕ)^a := by positivity
  nlinarith

private theorem linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1 + n*x + x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨n+z+x*z, by rw [pow_succ, hz]; ring⟩

private theorem lift_ten (a : ℕ) :
    ∃ z : ℕ, 10^(3^a) = 1 + 9*3^a*(1+9*z) := by
  induction a with
  | zero => exact ⟨0, rfl⟩
  | succ a ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 3^a*(1+9*z)^2 + 3*(3^a)^2*(1+9*z)^3, ?_⟩
    rw [pow_succ 3 a, pow_mul, hz]
    ring

private theorem decimal_expansion (a t : ℕ) :
    ∃ c : ℕ, 10^(((9*t+5)*3^a)) = 1 + 45*3^a + 81*3^a*c := by
  obtain ⟨z, hz⟩ := lift_ten a
  obtain ⟨v, hv⟩ := linear (9*3^a*(1+9*z)) (9*t+5)
  refine ⟨t + (9*t+5)*z + 3^a*(1+9*z)^2*v, ?_⟩
  rw [Nat.mul_comm (9*t+5), pow_mul, hz, hv]
  ring

private theorem period_seed (j : ℕ) :
    ∃ z : ℕ, 3^(500*10^j) = 1 + 10^(j+4)*z := by
  induction j with
  | zero =>
    refine ⟨3^500 / 10000, ?_⟩
    decide +kernel
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := linear (10^(j+4)*z) 10
    refine ⟨z + 10^(j+3)*z^2*w, ?_⟩
    rw [pow_succ 10 j, ← Nat.mul_assoc, pow_mul, hz, hw]
    rw [show j+1+4 = (j+3+1)+1 by omega, show j+4 = j+3+1 by omega]
    simp only [pow_succ]
    ring

private theorem period (s e : ℕ) (hs : 4 ≤ s) (h : 500*10^(s-4) ∣ e) :
    3^e ≡ 1 [MOD 10^s] := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j+4 := ⟨s-4, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  obtain ⟨v, rfl⟩ := h
  obtain ⟨z, hb⟩ := period_seed j
  have he : 3^(500*10^j) ≡ 1 [MOD 10^(j+4)] := by
    rw [hb, Nat.add_modulus_mul_modEq_iff]
  simpa only [pow_mul, one_pow] using he.pow v

/-- An exact formula for the least residue of the inverse of `3^(a+4)`,
transferred to every power with the indicated exponent congruence. -/
private theorem suffix_identity (a t k s : ℕ) (hs : s = (9*t+5)*3^a)
    (h : 500*10^(s-4) ∣ k+(a+4)) :
    3^(a+4) * (3^k % 10^(s)) =
      1 + (45*3^a-1)*10^(s) := by
  have hwidth : 5 ≤ s := hs ▸ width_ge a t
  let b := 3^a
  let W := 10^(s)
  have hb : 0 < b := by dsimp [b]; positivity
  have hW : 1 < W := one_lt_pow₀ (by decide) (by omega)
  have hA : 45*b-1+1 = 45*b := by omega
  have hq : 3^(a+4) = 81*b := by dsimp [b]; rw [pow_add]; ring
  obtain ⟨c, hc⟩ := decimal_expansion a t
  rw [← hs] at hc
  change W = 1 + 45*b + 81*b*c at hc
  let y := 25*b + (45*b-1)*c
  have hy : (81*b)*y = 1 + (45*b-1)*W := by
    rw [hc]
    dsimp [y]
    nlinarith only [hA, congrArg (fun n => n * (45*b)) hA]
  have hyW : y < W := by
    have ht : (81*b)*y < (81*b)*W := calc
      _ = 1 + (45*b-1)*W := hy
      _ < W + (45*b-1)*W := Nat.add_lt_add_right hW _
      _ = (45*b-1+1)*W := by ring
      _ ≤ (81*b)*W := Nat.mul_le_mul_right _ (by omega)
    exact lt_of_mul_lt_mul_left' ht
  have hn : 3^(a+4)*3^k ≡ 1 [MOD W] := by
    rw [← pow_add, Nat.add_comm (a+4)]
    exact period _ _ (by omega) h
  have hi : 3^(a+4)*y ≡ 1 [MOD W] := by
    rw [hq, hy, Nat.add_mul_modulus_modEq_iff]
  have hcop : Nat.Coprime W (3^(a+4)) :=
    (((by decide : Nat.Coprime 10 3).pow_left _).pow_right _)
  have hr := Nat.ModEq.cancel_left_of_coprime hcop (hn.trans hi.symm)
  change 3^k % W = y % W at hr
  rw [Nat.mod_eq_of_lt hyW] at hr
  change 3^(a+4)*(3^k%W) = 1+(45*b-1)*W
  rw [hr, hq, hy]

private lemma digit_of_position (x j : ℕ) (h : x / 10^j % 10 = 5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hx : 0 < x := by
      cases x with
      | zero => simp at h
      | succ y => exact Nat.succ_pos y
    rw [Nat.digits_def' (by decide) hx]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : 0 < x := by
      cases x with
      | zero => simp at h
      | succ y => exact Nat.succ_pos y
    rw [Nat.digits_def' (by decide) hx]
    apply List.mem_cons_of_mem
    apply ih (x/10)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

/-- A certified five at position `5*3^a - 1` for each excluded progression. -/
private theorem negative_has_five (a k : ℕ) (h : 500*10^(5*3^a-4) ∣ k+(a+4)) :
    5 ∈ Nat.digits 10 (3^k) := by
  let s := 5*3^a
  let b := 3^a
  let D := 10^(s-1)
  let y := 3^k % 10^s
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hs : 5 ≤ s := by simpa [s] using width_ge a 0
  have split : 10^s = D*10 := by
    change 10^s = 10^(s-1)*10
    nth_rw 1 [show s = (s-1)+1 by omega]
    rw [pow_succ]
  have he := suffix_identity a 0 k s (by simp [s]) h
  change 3^(a+4)*y = 1+(45*b-1)*10^s at he
  rw [show 3^(a+4) = 81*b by dsimp [b]; rw [pow_add]; ring, split] at he
  have balance : 81*b*y + 10*D = 450*b*D + 1 := by
    calc
      _ = 1+(45*b-1+1)*(D*10) := by rw [he]; ring
      _ = _ := by rw [show 45*b-1+1=45*b by omega]; ring
  have hbD : D ≤ b*D := by simpa using Nat.mul_le_mul_right D hb
  have digit : y/D = 5 := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left (c := 81*b) _ (by omega)
      nlinarith only [balance, hbD, hD]
    · apply lt_of_mul_lt_mul_left' (a := 81*b)
      nlinarith only [balance, hbD, hD]
  apply digit_of_position (3^k) (s-1)
  change (3^k / D) % 10 = 5
  change (3^k % 10^s) / D = 5 at digit
  rwa [split, Nat.mod_mul_right_div_self] at digit

/-- Remaining even exponents, written as powers of nine. -/
def H1 : Prop := ∀ u : ℕ, 10^9 < 2*u →
  (∀ a : ℕ, ¬ 500*10^(5*3^a-4) ∣ 2*u+(a+4)) → 5 ∈ Nat.digits 10 (9^u)

/-- Remaining odd exponents, written as three times a power of nine. -/
def H2 : Prop := ∀ u : ℕ, 10^9 < 2*u+1 →
  (∀ a : ℕ, ¬ 500*10^(5*3^a-4) ∣ 2*u+1+(a+4)) → 5 ∈ Nat.digits 10 (3*9^u)

theorem main : H1 → H2 → OMA.R_oeis_a131617_R1.H2 := by
  intro even odd k hk
  by_cases ex : ∃ a : ℕ, 500*10^(5*3^a-4) ∣ k+(a+4)
  · obtain ⟨a, ha⟩ := ex
    exact negative_has_five a k ha
  · let u := k/2
    by_cases he : k%2 = 0
    · have ek : k = 2*u := by dsimp [u]; omega
      have eq : 3^k = 9^u := by rw [ek, pow_mul]; rfl
      rw [eq]
      apply even u (by omega)
      intro a ha
      exact ex ⟨a, ek ▸ ha⟩
    · have ek : k = 2*u+1 := by dsimp [u]; omega
      have eq : 3^k = 3*9^u := by rw [ek, pow_succ, pow_mul, Nat.mul_comm]; rfl
      rw [eq]
      apply odd u (by omega)
      intro a ha
      exact ex ⟨a, ek ▸ ha⟩

end OMA.R_oeis_a131617_R1_H2_R3
