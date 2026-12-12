import OMAReductions.R_Erdos317_erdos_317_variants_claim2_R1

open Finset Filter

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R2


/-- Only the denominator p survives clearing denominators modulo a prime above n/2. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → p ≤ n → n < 2*p →
    ∀ d : ℕ, 1 ≤ d → d ≤ n → d ≠ p → p ∣ ((Icc 1 n).lcm id : ℕ) / d

/-- Find a prime where the LCM cofactor is neither sign of unity. -/
def H2 : Prop :=
  ∀ᶠ u : ℕ in atTop, IsPrimePow u →
    ∃ p : ℕ, p.Prime ∧ p ≤ u - 1 ∧ u - 1 < 2*p ∧
      ¬ (p : ℤ) ∣ (↑(((Icc 1 (u-1)).lcm id) / p) : ℤ) - 1 ∧
      ¬ (p : ℤ) ∣ (↑(((Icc 1 (u-1)).lcm id) / p) : ℤ) + 1

lemma divides {n d : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) : d ∣ ((Icc 1 n).lcm id : ℕ) :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hd, hn⟩)

lemma isolation : H1 := by
  intro n p hp hpn hs d hd hdn hne
  have h := divides hp.pos hpn
  rw [← Nat.mul_div_cancel' (divides hd hdn)] at h
  refine (hp.dvd_mul.mp h).resolve_left ?_
  intro hpd
  have := Nat.le_of_dvd hd hpd
  have := Nat.le_of_dvd (show 0 < d - p by omega) (Nat.dvd_sub hpd (dvd_refl p))
  omega

lemma obstruction (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n)
    (iso : ∀ d : ℕ, 1 ≤ d → d ≤ n → d ≠ p → p ∣ ((Icc 1 n).lcm id : ℕ) / d)
    (hm : ¬ (p : ℤ) ∣ (↑(((Icc 1 n).lcm id : ℕ) / p) : ℤ) - 1)
    (ha : ¬ (p : ℤ) ∣ (↑(((Icc 1 n).lcm id : ℕ) / p) : ℤ) + 1)
    (δ : Fin n → ℚ) (hδ : δ '' Set.univ ⊆ {-1, 0, 1}) :
    |∑ k, δ k / (k + 1)| ≠ 1 / (((Icc 1 n).lcm id : ℕ) : ℚ) := by
  intro he
  have hl : ((Icc 1 n).lcm id : ℕ) ≠ 0 := by simp [Finset.lcm_eq_zero_iff]
  have hq : (0 : ℚ) < ((Icc 1 n).lcm id : ℕ) := by positivity
  have ht : ∀ k : Fin n, ∃ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) ∧ δ k = z := by
    intro k
    rcases hδ ⟨k, trivial, rfl⟩ with h | h | h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨0, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  choose z hz heq using ht
  let f (k : Fin n) : ℤ := z k * ↑(((Icc 1 n).lcm id : ℕ) / (k.val + 1))
  have hsum : (↑(∑ k, f k) : ℚ) = (((Icc 1 n).lcm id : ℕ) : ℚ) * ∑ k, δ k / (k + 1) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc : ((k.val : ℚ) + 1) * ↑(((Icc 1 n).lcm id : ℕ) / (k.val + 1)) = ((Icc 1 n).lcm id : ℕ) := by
      exact_mod_cast Nat.mul_div_cancel' (divides (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 ≤ n))
    simp only [f, Int.cast_mul, Int.cast_natCast, heq]
    rw [← hc]
    field_simp
  have hab : |(∑ k, f k : ℤ)| = 1 := by
    have he' : |(↑(∑ k, f k) : ℚ)| = 1 := by
      rw [hsum, abs_mul, abs_of_pos hq, he]
      field_simp
    exact_mod_cast he'
  let i : Fin n := ⟨p-1, by have := hp.pos; omega⟩
  have hi : i.val + 1 = p := Nat.sub_add_cancel hp.pos
  have hd : (p : ℤ) ∣ (∑ k, f k) - f i := by
    rw [← sum_erase_eq_sub (mem_univ i)]
    refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
    have hki := (mem_erase.mp hk).1
    exact_mod_cast iso (k.val+1) (by omega) (by omega) (by
      intro h
      exact hki (Fin.ext (by omega)))
  unfold f at hd
  rw [hi] at hd
  have hn : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hab with h | h <;>
    rcases hz i with hi' | hi' | hi' <;> rw [h, hi'] at hd
  · apply ha; convert hd using 1; ring
  · apply hn; simpa using hd
  · apply hm; obtain ⟨a, haeq⟩ := hd; use -a; linear_combination -haeq
  · apply hm; convert hd using 1; ring
  · apply hn; simpa using hd
  · apply ha; obtain ⟨a, haeq⟩ := hd; use -a; linear_combination -haeq

theorem main : H1 → H2 → OMA.R_Erdos317_erdos_317_variants_claim2_R1.H2 := by
  intro h₁ h₂
  filter_upwards [h₂] with u hu
  intro hpp
  obtain ⟨p, hp, hn, hs, hm, ha⟩ := hu hpp
  exact obstruction (u-1) p hp hn (h₁ _ _ hp hn hs) hm ha

end OMA.R_Erdos317_erdos_317_variants_claim2_R1_H2_R2
