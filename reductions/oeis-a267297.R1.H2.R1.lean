import OMAReductions.R_oeis_a267297_R1

-- Credit: @kimihiro64

namespace OMA.R_oeis_a267297_R1_H2_R1

private def base : Zsqrtd 2 := ⟨1, 1⟩

private def pellVal (n : ℕ) : ℕ := (base ^ n).im.natAbs

private theorem nonneg_coords (n : ℕ) : 0 < (base^n).re ∧ 0 ≤ (base^n).im := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    change 0 < (base^n).re * 1 + 2 * (base^n).im * 1 ∧
      0 ≤ (base^n).re * 1 + (base^n).im * 1
    constructor <;> simp only [mul_one] <;> omega

private theorem strict_pell : StrictMono pellVal := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hr : (base^(n+1)).im = (base^n).re + (base^n).im := by
    rw [pow_succ, Zsqrtd.im_mul]
    simp [base]
  have h : (base^n).im < (base^(n+1)).im := by
    rw [hr]
    have hk := (nonneg_coords n).1
    omega
  have hv (j : ℕ) : (pellVal j : ℤ) = (base^j).im :=
    Int.natAbs_of_nonneg (nonneg_coords j).2
  exact_mod_cast (show (pellVal n : ℤ) < pellVal (n+1) by
    rw [hv n, hv (n+1)]
    exact h)

private theorem im_dvd_im_pow (x : Zsqrtd 2) (k : ℕ) : x.im ∣ (x^k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private theorem pell_dvd {d j : ℕ} (hd : d ∣ j) : pellVal d ∣ pellVal j := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨w,hw⟩ := im_dvd_im_pow (base^d) k
  refine ⟨w.natAbs, ?_⟩
  simp only [pellVal, pow_mul, hw, Int.natAbs_mul]

private theorem prime_index {j : ℕ} (hj : 2 ≤ j) (h : (pellVal j).Prime) :
    j.Prime := by
  by_contra hn
  obtain ⟨d, hd, hd2, hdj⟩ := Nat.exists_dvd_of_not_prime2 hj hn
  have hbig : 1 < pellVal d := (show 1 < pellVal 2 by decide).trans_le (strict_pell.monotone hd2)
  have hsmall : pellVal d < pellVal j := strict_pell hdj
  rcases h.eq_one_or_self_of_dvd _ (pell_dvd hd) with h₁ | h₂ <;> omega

private theorem composite_of_factor {x d : ℕ} (h₁ : 1 < d) (h₂ : d < x) (hd : d ∣ x) :
    ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

private theorem finite_indices :
    ∀ n : Fin 70, 7 ≤ n.val → Odd n.val →
      (2*n.val-1).Prime → (2*n.val+1).Prime →
      n.val = 9 ∨ n.val = 15 ∨ n.val = 21 ∨ n.val = 51 ∨ n.val = 69 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem finite_exclusion {n : ℕ} (hn : 7 ≤ n) (ht : n < 70) (ho : Odd n)
    (h₁ : (pellVal (2*n-1)).Prime) (h₂ : (pellVal (2*n+1)).Prime) : False := by
  have hl : (2*n-1).Prime := prime_index (by omega) h₁
  have hr : (2*n+1).Prime := prime_index (by omega) h₂
  have hp := finite_indices ⟨n,ht⟩ hn ho hl hr
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (composite_of_factor (d := 37) (x := pellVal 19) (by decide) (by decide +kernel) (by decide +kernel)) h₂
  · exact (composite_of_factor (d := 61) (x := pellVal 31) (by decide) (by decide +kernel) (by decide +kernel)) h₂
  · exact (composite_of_factor (d := 11437) (x := pellVal 43) (by decide) (by decide +kernel) (by decide +kernel)) h₂
  · exact (composite_of_factor (d := 46349) (x := pellVal 103) (by decide) (by decide +kernel) (by decide +kernel)) h₂
  · exact (composite_of_factor (d := 277) (x := pellVal 139) (by decide) (by decide +kernel) (by decide +kernel)) h₂

def H1 : Prop :=
  ∀ n : ℕ, 70 ≤ n → n % 12 = 3 → (2*n-1).Prime → (2*n+1).Prime →
    ¬ ((pellVal (2*n-1)).Prime ∧ (pellVal (2*n+1)).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 70 ≤ n → n % 12 = 9 → (2*n-1).Prime → (2*n+1).Prime →
    ¬ ((pellVal (2*n-1)).Prime ∧ (pellVal (2*n+1)).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a267297_R1.H2 := by
  intro B₁ B₂ n hn ho
  change ¬ ((pellVal (2*n-1)).Prime ∧ (pellVal (2*n+1)).Prime)
  rintro ⟨h₁,h₂⟩
  by_cases ht : n < 70
  · exact finite_exclusion hn ht ho h₁ h₂
  · have hp₁ := prime_index (by omega) h₁
    have hp₂ := prime_index (by omega) h₂
    have h3 : n % 3 = 0 := by
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm | hm | hm
      · exact hm
      · rcases hp₂.eq_one_or_self_of_dvd 3 (by omega) with ha | ha <;> omega
      · rcases hp₁.eq_one_or_self_of_dvd 3 (by omega) with ha | ha <;> omega
    have ho' := Nat.odd_iff.mp ho
    rcases (show n % 12 = 3 ∨ n % 12 = 9 by omega) with h | h
    · exact B₁ n (by omega) h hp₁ hp₂ ⟨h₁,h₂⟩
    · exact B₂ n (by omega) h hp₁ hp₂ ⟨h₁,h₂⟩

end OMA.R_oeis_a267297_R1_H2_R1

