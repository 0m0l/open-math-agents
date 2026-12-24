import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1
import Mathlib

namespace A307792Lift

private theorem pow81_period {k d : ℕ} (hd : 0 < d) :
    1 ≡ 81^d [MOD 5^(k+1)] ↔ 5^k ∣ d := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hlt : 1 < 81^d := one_lt_pow₀ (by decide) hd.ne'
  have hv := padicValNat.pow_sub_pow (p := 5) (by decide) (by decide : 1 < 81)
    (by decide) (by decide) hd.ne'
  have val80 : padicValNat 5 (81 - 1) = 1 := by
    have val (j : ℕ) := Nat.pow_dvd_iff_le_padicValNat (k := j)
      (by decide : 5 ≠ 1) (by decide : 81 - 1 ≠ 0)
    have := (val 1).mp (by decide)
    have := (val 2).not.mp (by decide)
    omega
  rw [one_pow, val80] at hv
  rw [Nat.modEq_iff_dvd' hlt.le, Nat.pow_dvd_iff_le_padicValNat (by decide : 5 ≠ 1)
    (Nat.sub_ne_zero_of_lt hlt), hv, Nat.pow_dvd_iff_le_padicValNat (by decide : 5 ≠ 1) hd.ne']
  omega

theorem period (k b a : ℕ) :
    (3^(4*(a % 5^k)+1)*7^(4*b+1)) ≡ (3^(4*a+1)*7^(4*b+1)) [MOD 5^(k+1)] := by
  have per := (pow81_period (k := k) (d := 5^k) (by positivity)).mpr (dvd_refl _)
  have rep := per.pow (a / 5^k)
  rw [one_pow, ← pow_mul] at rep
  apply Nat.ModEq.mul_right
  conv_rhs =>
    rw [show 4*a+1 = 4*(a % 5^k)+1+4*(5^k*(a / 5^k)) by
      have := Nat.mod_add_div a (5^k)
      omega, pow_add, pow_mul 3 4, show (3 : ℕ)^4 = 81 by decide]
  simpa only [mul_one] using rep.mul_left (3^(4*(a % 5^k)+1))

private theorem index_mod (a b : ℕ) :
    3^(4*a+1)*7^(4*b+1) ≡ 1 [MOD 5] := by
  have h3 := (show 3^4 ≡ 1 [MOD 5] by decide).pow a
  have h7 := (show 7^4 ≡ 1 [MOD 5] by decide).pow b
  rw [one_pow] at h3 h7
  rw [pow_succ, pow_succ, pow_mul, pow_mul]
  exact ((h3.mul_right 3).mul (h7.mul_right 7)).trans (by decide)

/-- Fixing the power of 7, each additional digit modulo 5 determines one more
base-five digit of the exponent parameter. -/
theorem inj (k b a c : ℕ) (ha : a < 5^k) (hc : c < 5^k)
    (h : (3^(4*a+1)*7^(4*b+1)) * (3^(4*a+1)*7^(4*b+1)+1) ≡
      (3^(4*c+1)*7^(4*b+1)) * (3^(4*c+1)*7^(4*b+1)+1) [MOD 5^(k+1)]) : a = c := by
  let f (j : ℕ) := 3^(4*j+1)*7^(4*b+1)
  change f a * (f a + 1) ≡ f c * (f c + 1) [MOD 5^(k+1)] at h
  have hsum : f a + f c + 1 ≡ 3 [MOD 5] :=
    ((index_mod a b).add (index_mod c b)).add_right 1
  have hcop : Nat.Coprime 5 (f a + f c + 1) := by
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    intro dv
    exact (by decide : ¬ (3 ≡ 0 [MOD 5])) (hsum.symm.trans dv.modEq_zero_nat)
  have heq : f a ≡ f c [MOD 5^(k+1)] := by
    apply Nat.ModEq.cancel_right_of_coprime (hcop.pow_left (k+1)).gcd_eq_one
    calc f a * (f a + f c + 1) = f a * (f a + 1) + f a * f c := by ring
         _ ≡ f c * (f c + 1) + f a * f c [MOD 5^(k+1)] := h.add_right _
         _ = f c * (f a + f c + 1) := by ring
  have noLt (u v : ℕ) (lt : u < v) (hv : v < 5^k) (he : f u ≡ f v [MOD 5^(k+1)]) :
      False := by
    have hcop' : Nat.Coprime 5 (f u) := by
      apply Nat.prime_five.coprime_iff_not_dvd.mpr
      intro dv
      exact (by decide : ¬ (1 ≡ 0 [MOD 5])) ((index_mod u b).symm.trans dv.modEq_zero_nat)
    have hmul : f v = f u * 81^(v-u) := by
      unfold f
      rw [show 4*v+1 = 4*u+1+4*(v-u) by omega, pow_add, pow_mul 3 4, show (3 : ℕ)^4 = 81 by decide]
      ring
    rw [hmul] at he
    have he' : 1 ≡ 81^(v-u) [MOD 5^(k+1)] := by
      apply Nat.ModEq.cancel_left_of_coprime (hcop'.pow_left (k+1)).gcd_eq_one
      simpa only [mul_one] using he
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((pow81_period (Nat.sub_pos_of_lt lt)).mp he')
    omega
  exact le_antisymm (le_of_not_gt fun lt => noLt c a lt ha heq.symm)
    (le_of_not_gt fun lt => noLt a c lt hc heq)

end A307792Lift

private def idx := fun a b : ℕ => 3^(4*a+1)*7^(4*b+1)
private def recover := fun b u : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k prev =>
      ∑ j ∈ Finset.range 5, let c := prev + 5^k*j
        if idx c b * (idx c b+1) ≡ 2*u [MOD 5^(k+2)] then c else 0)

private theorem recover_succ (b u k : ℕ) : recover b u (k+1) =
    ∑ j ∈ Finset.range 5, let c := recover b u k + 5^k*j
      if idx c b * (idx c b+1) ≡ 2*u [MOD 5^(k+2)] then c else 0 := rfl

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H2 := by
  change ∀ k b u a : ℕ, a < 5^k →
    idx a b * (idx a b+1) ≡ 2*u [MOD 5^(k+1)] → recover b u k = a
  intro k
  induction k with
  | zero =>
    intro b u a ha _
    change 0 = a
    simpa using (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).symm
  | succ k ih =>
    intro b u a ha h
    have hp : 0 < 5^k := by positivity
    have hr := Nat.mod_lt a hp
    have he := Nat.mod_add_div a (5^k)
    have hd : a / 5^k < 5 := by
      rw [Nat.div_lt_iff_lt_mul hp, mul_comm, ← pow_succ]
      exact ha
    have hper : idx (a % 5^k) b ≡ idx a b [MOD 5^(k+1)] := A307792Lift.period k b a
    have hprev := ih b u _ hr ((hper.mul (hper.add_right 1)).trans
      (h.of_dvd (pow_dvd_pow 5 (Nat.le_succ _))))
    rw [recover_succ, hprev]
    rw [Finset.sum_eq_single_of_mem (a / 5^k) (Finset.mem_range.mpr hd)]
    · simp only [he, if_pos h]
    · intro j hj hne
      dsimp only
      apply if_neg
      intro hm
      have hbound : a % 5^k + 5^k * j < 5^(k+1) := by
        have hj' : j + 1 ≤ 5 := Finset.mem_range.mp hj
        have hl := Nat.mul_le_mul_left (5^k) hj'
        rw [Nat.mul_succ] at hl
        rw [pow_succ]
        omega
      have hc := A307792Lift.inj (k+1) b _ a hbound ha (hm.trans h.symm)
      apply hne
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel (hc.trans he.symm))
