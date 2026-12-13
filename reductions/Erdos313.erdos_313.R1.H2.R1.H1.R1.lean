import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1

/-!
# Completing a prime set by factoring a single integer

For a prefix of product M and cofactor sum S write D = M - S.
The two missing primes x,y must solve Dxy = M(x+y)+1. Completing
the product gives (Dx-M)(Dy-M) = M²+D. Thus each prefix gives a
finite divisor search, without any congruence tests at its old primes.
-/

open Finset

namespace OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R1

private theorem complete_pair (M D a b x y : ℕ) (hd : 0 < D)
    (hab : a * b = M ^ 2 + D) (ha : a + M = D * x) (hb : b + M = D * y) :
    D * x * y = M * (x + y) + 1 := by
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    D * (D * x * y) = (D * x) * (D * y) := by ring
    _ = (a + M) * (b + M) := by rw [ha, hb]
    _ = a * b + M * (a + b) + M ^ 2 := by ring
    _ = M * ((a + M) + (b + M)) + D := by rw [hab]; ring
    _ = D * (M * (x + y) + 1) := by rw [ha, hb]; ring

private theorem local_conditions (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (he : (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1 = ∏ p ∈ P, p) :
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2 := by
  constructor
  · intro p h
    rw [← add_sum_erase P (fun r => ∏ q ∈ P.erase r, q) h,
      add_right_comm] at he
    refine (Nat.dvd_add_iff_left (show p ∣ ∑ r ∈ P.erase p, ∏ q ∈ P.erase r, q from ?_)).mpr ?_
    · apply dvd_sum
      intro r hr
      exact dvd_prod_of_mem (fun q : ℕ => q)
        (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, h⟩)
    · rw [he]
      exact dvd_prod_of_mem (fun r : ℕ => r) h
  · have hc : (∑ p ∈ P, (1 : ℚ) / p) * ((∏ p ∈ P, p : ℕ) : ℚ) + 1 =
        ((∏ p ∈ P, p : ℕ) : ℚ) := by
      conv_rhs => rw [← he]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_prod, Nat.cast_sum, sum_mul]
      congr 1
      apply sum_congr rfl
      intro p hm
      have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hm).ne_zero
      rw [← prod_erase_mul P (fun q : ℕ => (q : ℚ)) hm]
      field_simp
    have hpos : 0 < (∏ p ∈ P, p : ℕ) := he ▸ Nat.zero_lt_succ _
    have hq : (0 : ℚ) < ((∏ p ∈ P, p : ℕ) : ℚ) := by exact_mod_cast hpos
    apply lt_of_mul_lt_mul_right _ hq.le
    linarith

/-- Arbitrarily long prime prefixes with a factor pair whose shifted
factors give two new distinct primes after division by the deficit. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ P : Finset ℕ, k ≤ P.card ∧ (∀ p ∈ P, p.Prime) ∧
    let M := ∏ p ∈ P, p
    ∃ D a b x y : ℕ, 0 < D ∧ (∑ p ∈ P, ∏ q ∈ P.erase p, q) + D = M ∧
      a * b = M ^ 2 + D ∧ a + M = D * x ∧ b + M = D * y ∧
      x.Prime ∧ y.Prime ∧ x ∉ P ∧ y ∉ P ∧ x ≠ y

/-- The cofactor sum obeys a product rule under insertion. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (x : ℕ), x ∉ P →
    (∑ p ∈ insert x P, ∏ q ∈ (insert x P).erase p, q) =
      (∏ p ∈ P, p) + x * (∑ p ∈ P, ∏ q ∈ P.erase p, q)

theorem main : H1 → H2 → OMA.R_Erdos313_erdos_313_R1_H2_R1.H1 := by
  intro hsearch hins k
  obtain ⟨P, hk, hp, D, a, b, x, y, hd, hs, hab, ha, hb, hx, hy, hxp, hyp, hxy⟩ :=
    hsearch k
  have hy' : y ∉ insert x P := by simp [hxy.symm, hyp]
  have hp' : ∀ p ∈ insert y (insert x P), p.Prime := by
    intro p hm
    simp only [mem_insert] at hm
    rcases hm with rfl | rfl | hm
    · exact hy
    · exact hx
    · exact hp p hm
  refine ⟨insert y (insert x P), ?_, hp', local_conditions _ hp' ?_⟩
  · rw [card_insert_of_notMem hy', card_insert_of_notMem hxp]
    omega
  · have he := complete_pair _ _ _ _ _ _ hd hab ha hb
    rw [hins _ _ hy', hins _ _ hxp, prod_insert hy', prod_insert hxp]
    linear_combination x * y * hs - he

end OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R1
