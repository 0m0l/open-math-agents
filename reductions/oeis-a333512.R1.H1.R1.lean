import OMAReductions.R_oeis_a333512_R1

-- Reduction oeis-a333512.R1.H1.R1 of step oeis-a333512.R1.H1
-- Credit: @mrcoven94
-- The short and long cases follow the division in Section 2.4 of On Consecutive Palindromes.
-- https://repozitorij.mathos.hr/islandora/object/mathos%3A487/datastream/PDF/view

namespace OMA.R_oeis_a333512_R1_H1_R1

private lemma five_digit_form {n b : ℕ} (hb : 1 < b) (hn : n ≠ 0)
    (hl : (Nat.digits b n).length = 5) (hp : (Nat.digits b n).reverse = Nat.digits b n) :
    ∃ a c m : ℕ, 0 < a ∧ a < b ∧ c < b ∧ m < b ∧
      n = a * (b^4 + 1) + c * (b^3 + b) + m * b^2 := by
  obtain ⟨a, tail, htail, hlen⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c, m, c', a', rfl⟩ := List.length_eq_four.mp hlen
  have hd : Nat.digits b n = [a, c, m, c', a'] := htail.symm
  have he : a' = a ∧ c' = c ∧ c = c' ∧ a = a' := by simpa [hd] using hp
  have ha' := he.1
  have hc' := he.2.1
  subst a' c'
  have hlast : (Nat.digits b n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) ≠ 0 :=
    Nat.getLast_digit_ne_zero b hn
  have ha : a ≠ 0 := by simpa [hd] using hlast
  refine ⟨a, c, m, Nat.pos_of_ne_zero ha, ?_, ?_, ?_, ?_⟩
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · rw [← Nat.ofDigits_digits b n, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring

private lemma seven_digit_form {n b : ℕ} (hb : 1 < b) (hn : n ≠ 0)
    (hl : (Nat.digits b n).length = 7) (hp : (Nat.digits b n).reverse = Nat.digits b n) :
    ∃ a c e m : ℕ, 0 < a ∧ a < b ∧ c < b ∧ e < b ∧ m < b ∧
      n = a * (b^6 + 1) + c * (b^5 + b) + e * (b^4 + b^2) + m * b^3 := by
  obtain ⟨a, tail, htail, hlen⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c, tail, htail₂, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨e, tail, htail₃, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨m, e', c', a', rfl⟩ := List.length_eq_four.mp hlen
  rw [← htail₂, ← htail₃] at htail
  have hd : Nat.digits b n = [a, c, e, m, e', c', a'] := htail.symm
  have he : a' = a ∧ c' = c ∧ e' = e ∧ e = e' ∧ c = c' ∧ a = a' := by
    simpa [hd] using hp
  have ha' := he.1
  have hc' := he.2.1
  have he' := he.2.2.1
  subst a' c' e'
  have hlast : (Nat.digits b n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) ≠ 0 :=
    Nat.getLast_digit_ne_zero b hn
  have ha : a ≠ 0 := by simpa [hd] using hlast
  refine ⟨a, c, e, m, Nat.pos_of_ne_zero ha, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · exact Nat.digits_lt_base hb (by rw [hd]; simp)
  · rw [← Nat.ofDigits_digits b n, hd]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    ring

private lemma smaller_power_overlap {b d k : ℕ} (hk : k < d)
    (h : (b + 3)^(d - 1) < b^d) :
    (b + 3)^k < b^(k + 1) := by
  by_contra! hbase
  have he : d - 1 = k + (d - (k + 1)) := by omega
  have hd : d = (k + 1) + (d - (k + 1)) := by omega
  have hmul := Nat.mul_le_mul hbase (Nat.pow_le_pow_left (show b ≤ b + 3 by omega)
    (d - (k + 1)))
  have hall : b^d ≤ (b + 3)^(d - 1) := by
    calc
      b^d = b^(k + 1) * b^(d - (k + 1)) := by
        conv_lhs => rw [hd]
        rw [pow_add]
      _ ≤ (b + 3)^k * (b + 3)^(d - (k + 1)) := hmul
      _ = (b + 3)^(d - 1) := by rw [← pow_add, ← he]
  exact (not_lt_of_ge hall) h

/-- The five-digit case is a system of four polynomial representations. -/
def H1 : Prop :=
  ∀ n b : ℕ, n.Prime → 6 ≤ b → (b + 3)^4 ≤ n → n < b^5 →
    ¬ ∀ i < 4, ∃ a c m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ m < b + i ∧
        n = a * ((b + i)^4 + 1) + c * ((b + i)^3 + (b + i)) + m * (b + i)^2

/-- The seven-digit case has one more symmetric pair of coefficients. -/
def H2 : Prop :=
  ∀ n b : ℕ, n.Prime → 8 ≤ b → (b + 3)^6 ≤ n → n < b^7 →
    ¬ ∀ i < 4, ∃ a c e m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ e < b + i ∧ m < b + i ∧
        n = a * ((b + i)^6 + 1) + c * ((b + i)^5 + (b + i)) +
          e * ((b + i)^4 + (b + i)^2) + m * (b + i)^3

/-- The remaining common odd lengths are at least nine. The extreme bases
give the necessary common interval for the value of the palindrome. -/
def H3 : Prop :=
  ∀ n b d : ℕ, n.Prime → 10 ≤ b → 9 ≤ d → Odd d → (b + 3)^(d - 1) ≤ n → n < b^d →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a333512_R1.H1 := by
  intro hfive hseven hlong n b d hn hb hd hodd hlen hpal
  have hstart : (Nat.digits b n).length = d := by simpa using hlen 0 (by decide)
  have hlow : (b + 3)^(d - 1) ≤ n :=
    (Nat.lt_digits_length_iff (by omega : 1 < b + 3) n).mp (by rw [hlen 3 (by decide)]; omega)
  have hhigh : n < b^d := (Nat.digits_length_le_iff (by omega : 1 < b) n).mp hstart.le
  have hoverlap := lt_of_le_of_lt hlow hhigh
  by_cases hd5 : d = 5
  · rw [hd5] at hlow hhigh hoverlap hlen
    have hb6 : 6 ≤ b := by
      by_contra! h
      interval_cases b <;> norm_num at hoverlap
    exact hfive n b hn hb6 hlow hhigh fun i hi =>
      five_digit_form (by omega) hn.ne_zero (hlen i hi) (hpal i hi)
  by_cases hd7 : d = 7
  · rw [hd7] at hlow hhigh hoverlap hlen
    have hb8 : 8 ≤ b := by
      by_contra! h
      interval_cases b <;> norm_num at hoverlap
    exact hseven n b hn hb8 hlow hhigh fun i hi =>
      seven_digit_form (by omega) hn.ne_zero (hlen i hi) (hpal i hi)
  have hd9 : 9 ≤ d := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have h8 := smaller_power_overlap (k := 8) (by omega) hoverlap
  have hb10 : 10 ≤ b := by
    by_contra! h
    interval_cases b <;> norm_num at h8
  exact hlong n b d hn hb10 hd9 hodd hlow hhigh hpal

end OMA.R_oeis_a333512_R1_H1_R1
