import OMAReductions.R_mo_478556_R1
import Mathlib

/-!
# Proof of MO 478556.R1.H1

We prove that every integer `k ≥ 0` with `k % 6 ≠ 3`, `k % 9 ≠ 4`, and `k % 9 ≠ 5` has infinitely
many representations as a sum of four integer cubes, completing Demjanenko's (1966) theorem for
all nonexceptional residue classes modulo 18.

The proof combines:
1. A sign- and order-agnostic wrapper around `OMA.R_mo_478556_R1.pell_seed` plus a `neg_reps`
   symmetry lemma reducing opposite residue classes modulo 18 and 24 to a single sign.
2. Quadratic and linear polynomial families covering `12x` (with `k = 0` proved directly),
   `24x + 6` (and hence `24x + 18`), `18x + 1`, `18x + 7` (using coprimality modulo 3 and 7),
   and `18x + 8`, together with 16 explicit Pell seeds for the small exceptions.
3. For `k ≡ 2 (mod 18)` (and hence `16 (mod 18)`):
   - When `¬ (83 ∣ k)`, Demjanenko's Pell recurrence on `a² - 3420 b² = 1` produces an infinite
     sequence `(a_n, b_n)` whose cubic sum `S(a_n, b_n)` satisfies `S(a_n, b_n) ≡ 2 (mod 18)` and
     `S(a_n, b_n) ≡ 71 * 50^n (mod 83)`. Since `50` has order `82` mod `83`, infinitely many `n`
     yield `18 * 83 ∣ (k - S(a_n, b_n))`, producing infinitely many distinct representations.
   - When `83 ∣ k`, every residue class modulo `83 * 216` is covered by the five identities
     `54x + 2`, `54x + 20`, `216x + 92`, `216x - 16`, and `83 * (108x + 46)` (plus one seed
     for `k = 8300`).
-/

namespace OMA.P_mo_478556_R1_H1

private lemma neg_reps {k : ℤ}
    (h : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = -k}).Infinite := by
  apply (h.image (f := fun x => -x) neg_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change (∑ i, (-x i) ^ 3) = -k
  simp only [show ∀ t : ℤ, (-t) ^ 3 = -(t ^ 3) by intro t; ring, Finset.sum_neg_distrib]
  exact congrArg Neg.neg hx

private lemma nonsquare_between (m n : ℤ) (hm : 0 ≤ m)
    (hl : m ^ 2 < n) (hu : n < (m + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  have hx : x * x = |x| ^ 2 := by rw [sq_abs, pow_two]
  by_cases h : |x| ≤ m
  · have hh := mul_self_le_mul_self (abs_nonneg x) h
    nlinarith
  · have hh := mul_self_le_mul_self (by omega : 0 ≤ m + 1) (by omega : m + 1 ≤ |x|)
    nlinarith

private lemma pell_seed_unordered (a b c d k : ℤ)
    (hsum : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = k)
    (hu : 0 < a + b) (hv : c + d < 0) (hne : a ≠ b ∨ c ≠ d)
    (hns : ¬ IsSquare (-(a + b) * (c + d))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  have h1 : max a b + min a b = a + b := max_add_min a b
  have h2 : max c d + min c d = c + d := max_add_min c d
  have hcub1 : max a b ^ 3 + min a b ^ 3 = a ^ 3 + b ^ 3 := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]; ring
    · rw [max_eq_left hba, min_eq_right hba]
  have hcub2 : max c d ^ 3 + min c d ^ 3 = c ^ 3 + d ^ 3 := by
    rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd, min_eq_left hcd]; ring
    · rw [max_eq_left hdc, min_eq_right hdc]
  have hgap : 0 < max a b - min a b + (max c d - min c d) := by
    have ha : 0 ≤ max a b - min a b := sub_nonneg.mpr (min_le_max)
    have hc : 0 ≤ max c d - min c d := sub_nonneg.mpr (min_le_max)
    rcases hne with hab | hcd
    · have : 0 < max a b - min a b := by
        rcases lt_or_gt_of_ne hab with h | h
        · rw [max_eq_right h.le, min_eq_left h.le]; omega
        · rw [max_eq_left h.le, min_eq_right h.le]; omega
      omega
    · have : 0 < max c d - min c d := by
        rcases lt_or_gt_of_ne hcd with h | h
        · rw [max_eq_right h.le, min_eq_left h.le]; omega
        · rw [max_eq_left h.le, min_eq_right h.le]; omega
      omega
  exact OMA.R_mo_478556_R1.pell_seed (max a b) (min a b) (max c d) (min c d) k
    (by linarith) (by linarith) (by linarith) min_le_max min_le_max hgap
    (by rw [h1, h2]; exact hns)

private lemma pell_seed_any (a b c d k : ℤ)
    (hsum : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = k)
    (hsign : (0 < a + b ∧ c + d < 0) ∨ (a + b < 0 ∧ 0 < c + d))
    (hne : a ≠ b ∨ c ≠ d)
    (hns : ¬ IsSquare (-(a + b) * (c + d))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact pell_seed_unordered a b c d k hsum hu hv hne hns
  · exact pell_seed_unordered c d a b k (by linarith) hv hu hne.symm
      (by rwa [show -(c + d) * (a + b) = -(a + b) * (c + d) by ring])

private lemma isSquare_right_of_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b) (hb : b ≠ 0)
    (hsq : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨z, hz⟩ := hsq
  set g := Nat.gcd b z
  have hg : g ≠ 0 := by
    intro h0
    exact hb (Nat.gcd_eq_zero_iff.mp h0).1
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b z
  obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right b z
  have hcop' : Nat.Coprime b' z' := by
    have h := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
    have h1 : b / g = b' := by rw [hb', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
    have h2 : z / g = z' := by rw [hz', Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
    rwa [h1, h2] at h
  have heq : a * b' = g * (z' * z') := by
    have h1 : g * (a * b') = g * (g * (z' * z')) := by
      calc
        g * (a * b') = a * (g * b') := by ring
        _ = a * b := by rw [← hb']
        _ = z * z := hz
        _ = (g * z') * (g * z') := by rw [hz']
        _ = g * (g * (z' * z')) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) h1
  have hb'_dvd_g : b' ∣ g := by
    have hd : b' ∣ g * (z' * z') := ⟨a, by rw [← heq]; ring⟩
    exact (hcop'.mul_right hcop').dvd_of_dvd_mul_right hd
  have hg_dvd_b' : g ∣ b' := by
    have hga : Nat.Coprime g a := (hcop.coprime_dvd_right (Nat.gcd_dvd_left b z)).symm
    have hd : g ∣ a * b' := ⟨z' * z', heq⟩
    exact hga.dvd_of_dvd_mul_left hd
  have heqg : g = b' := Nat.dvd_antisymm hg_dvd_b' hb'_dvd_g
  exact ⟨g, by rw [hb', ← heqg]⟩

private lemma not_isSquare_nine_mul (x : ℤ) (hx : 1 ≤ x) :
    ¬ IsSquare (9 * x * (3 * x - 1)) := by
  rintro ⟨w, hw⟩
  have h3w : (3 : ℤ) ∣ w := by
    have h3 : (3 : ℤ) ∣ w * w := ⟨3 * x * (3 * x - 1), by linarith⟩
    exact Int.prime_three.dvd_mul.mp h3 |>.elim id id
  obtain ⟨t, rfl⟩ := h3w
  have heq : x * (3 * x - 1) = t * t := by linarith
  have hnat : x.toNat * (3 * x - 1).toNat = t.natAbs * t.natAbs := by
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), abs_mul_abs_self, heq]
  have hcop : Nat.Coprime x.toNat (3 * x - 1).toNat := by
    have hsub : 3 * x.toNat - 1 = (3 * x - 1).toNat := by omega
    rw [← hsub]
    have h1 : Nat.gcd x.toNat (3 * x.toNat - 1) ∣ 1 := by
      have hd1 : Nat.gcd x.toNat (3 * x.toNat - 1) ∣ 3 * x.toNat :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 3
      have hd2 : Nat.gcd x.toNat (3 * x.toNat - 1) ∣ 3 * x.toNat - 1 :=
        Nat.gcd_dvd_right _ _
      have hdiff : 3 * x.toNat - (3 * x.toNat - 1) = 1 := by omega
      conv_rhs => rw [← hdiff]
      exact Nat.dvd_sub hd1 hd2
    exact Nat.eq_one_of_dvd_one h1
  have hsqb : IsSquare (3 * x - 1).toNat :=
    isSquare_right_of_coprime_mul hcop (by omega) ⟨t.natAbs, hnat⟩
  obtain ⟨r, hr⟩ := hsqb
  have hmod : (r * r) % 3 = 2 := by omega
  have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hmul : (r * r) % 3 = ((r % 3) * (r % 3)) % 3 := Nat.mul_mod r r 3
  rcases hr3 with h | h | h <;> (rw [h] at hmul; norm_num at hmul; omega)

private lemma not_isSquare_seven_mul (y : ℤ) (hy : 1 ≤ y) :
    ¬ IsSquare (y * (7 * y - 1)) := by
  rintro ⟨t, ht⟩
  have hnat : y.toNat * (7 * y - 1).toNat = t.natAbs * t.natAbs := by
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), abs_mul_abs_self, ht]
  have hcop : Nat.Coprime y.toNat (7 * y - 1).toNat := by
    have hsub : 7 * y.toNat - 1 = (7 * y - 1).toNat := by omega
    rw [← hsub]
    have h1 : Nat.gcd y.toNat (7 * y.toNat - 1) ∣ 1 := by
      have hd1 : Nat.gcd y.toNat (7 * y.toNat - 1) ∣ 7 * y.toNat :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 7
      have hd2 : Nat.gcd y.toNat (7 * y.toNat - 1) ∣ 7 * y.toNat - 1 :=
        Nat.gcd_dvd_right _ _
      have hdiff : 7 * y.toNat - (7 * y.toNat - 1) = 1 := by omega
      conv_rhs => rw [← hdiff]
      exact Nat.dvd_sub hd1 hd2
    exact Nat.eq_one_of_dvd_one h1
  have hsqb : IsSquare (7 * y - 1).toNat :=
    isSquare_right_of_coprime_mul hcop (by omega) ⟨t.natAbs, hnat⟩
  obtain ⟨r, hr⟩ := hsqb
  have hmod : (r * r) % 7 = 6 := by omega
  have hr7 : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨
      r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
  have hmul : (r * r) % 7 = ((r % 7) * (r % 7)) % 7 := Nat.mul_mod r r 7
  rcases hr7 with h | h | h | h | h | h | h <;> (rw [h] at hmul; norm_num at hmul; omega)

private lemma zero_infinite : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 0}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![(n : ℤ), -(n : ℤ), 0, 0]) ?_ ?_
  · intro m n h
    have h0 := congrFun h 0
    simpa using h0
  · intro n
    change (∑ i : Fin 4, (![(n : ℤ), -(n : ℤ), 0, 0] i) ^ 3) = 0
    simp [Fin.sum_univ_four]
    ring

private lemma family_12x (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 12 * x}).Infinite := by
  by_cases hx : x = 0
  · subst hx; simpa using zero_infinite
  · apply pell_seed_any
      (42 * x ^ 2 + 2 * x + 1) (21 * x ^ 2 - 8 * x)
      (-42 * x ^ 2 + 2 * x - 1) (-21 * x ^ 2 - 8 * x) (12 * x)
    · ring
    · left
      have hx2 : 1 ≤ x ^ 2 := by rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
      constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
    · left
      intro heq
      have h1 : 21 * x ^ 2 + 10 * x + 1 = 0 := by linarith
      have h2 : (3 * x + 1) * (7 * x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h <;> omega
    · apply nonsquare_between (63 * x ^ 2)
      · positivity
      · have hx2 : 1 ≤ x ^ 2 := by
          rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
        nlinarith [sq_nonneg x]
      · have hx2 : 1 ≤ x ^ 2 := by
          rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
        nlinarith [sq_nonneg x]

private lemma family_24x_add_6 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 24 * x + 6}).Infinite := by
  have hsplit : x ≤ -1 ∨ 0 ≤ x := by omega
  apply pell_seed_any
    (84 * x ^ 2 + 38 * x + 5) (42 * x ^ 2 + 37 * x + 6)
    (-84 * x ^ 2 - 46 * x - 7) (-42 * x ^ 2 - 5 * x + 2) (24 * x + 6)
  · ring
  · left
    constructor <;> (rcases hsplit with h | h <;> nlinarith)
  · left
    intro heq
    have h1 : 42 * x ^ 2 + x - 1 = 0 := by linarith
    have h2 : (7 * x - 1) * (6 * x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h <;> omega
  · apply nonsquare_between (126 * x ^ 2 + 63 * x + 7)
    · rcases hsplit with h | h <;> nlinarith
    · have hdiff : -(84 * x ^ 2 + 38 * x + 5 + (42 * x ^ 2 + 37 * x + 6)) *
          (-84 * x ^ 2 - 46 * x - 7 + (-42 * x ^ 2 - 5 * x + 2)) -
          (126 * x ^ 2 + 63 * x + 7) ^ 2 = 108 * x ^ 2 + 54 * x + 6 := by ring
      have hpos : 0 < 108 * x ^ 2 + 54 * x + 6 := by rcases hsplit with h | h <;> nlinarith
      linarith
    · have hdiff : (126 * x ^ 2 + 63 * x + 7 + 1) ^ 2 -
          -(84 * x ^ 2 + 38 * x + 5 + (42 * x ^ 2 + 37 * x + 6)) *
          (-84 * x ^ 2 - 46 * x - 7 + (-42 * x ^ 2 - 5 * x + 2)) = (12 * x + 3) ^ 2 := by ring
      have hne : 12 * x + 3 ≠ 0 := by omega
      have hpos : 0 < (12 * x + 3) ^ 2 := sq_pos_of_ne_zero hne
      linarith

private lemma family_6x (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 6 * x}).Infinite := by
  have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have : 6 * x = 12 * (x / 2) := by omega
    rw [this]; exact family_12x _
  · have : 6 * x = 24 * (x / 4) + 6 := by omega
    rw [this]; exact family_24x_add_6 _
  · have : 6 * x = 12 * (x / 2) := by omega
    rw [this]; exact family_12x _
  · have : 6 * x = -(24 * (-((x + 1) / 4)) + 6) := by omega
    rw [this]; exact neg_reps (family_24x_add_6 _)

private lemma family_18x_add_1 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 1}).Infinite := by
  by_cases h : -10 ≤ x ∧ x ≤ 0
  · have hx : x = -10 ∨ x = -9 ∨ x = -8 ∨ x = -7 ∨ x = -6 ∨ x = -5 ∨
        x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply OMA.R_mo_478556_R1.pell_seed 4 (-3) 0 (-6) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 2 0 7 (-8) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 2 1 (-3) (-5) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 0 (-1) (-5) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 3 (-2) (-1) (-5) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 1 (-3) (-4) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 0 (-2) (-4) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 0 (-3) (-3) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 1 3 (-4) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 1 2 (-3) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 1 1 0 (-1) <;> norm_num
  · apply pell_seed_any
      (2 * x + 14) (3 * x + 30) (-2 * x - 23) (-3 * x - 26) (18 * x + 1)
    · ring
    · rcases lt_or_gt_of_ne (show x ≠ -10 by omega) with hlt | hgt
      · right; omega
      · left; omega
    · by_cases hne : 2 * x + 14 ≠ 3 * x + 30
      · exact Or.inl hne
      · exact Or.inr (by omega)
    · rcases lt_or_gt_of_ne (show x ≠ -10 by omega) with hlt | hgt
      · have hx11 : x ≤ -11 := by omega
        apply nonsquare_between (-5 * x - 47)
        · omega
        · nlinarith
        · nlinarith
      · have hx1 : 1 ≤ x := by omega
        apply nonsquare_between (5 * x + 46)
        · omega
        · nlinarith
        · nlinarith

private lemma family_18x_add_7 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 7}).Infinite := by
  by_cases hx0 : x = 0
  · subst hx0
    apply OMA.R_mo_478556_R1.pell_seed 2 0 0 (-1) <;> norm_num
  · rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · set y : ℤ := -x
      have hy : 1 ≤ y := by omega
      apply pell_seed_any
        (8 * x - 2) (-9 * x + 2) (x + 2) (6 * x - 1) (18 * x + 7)
      · ring
      · left; omega
      · left; omega
      · have hrew : -(8 * x - 2 + (-9 * x + 2)) * (x + 2 + (6 * x - 1)) =
            y * (7 * y - 1) := by dsimp [y]; ring
        rw [hrew]
        exact not_isSquare_seven_mul y hy
    · apply pell_seed_any
        (x + 2) (8 * x - 2) (6 * x - 1) (-9 * x + 2) (18 * x + 7)
      · ring
      · left; omega
      · left; omega
      · have hrew : -(x + 2 + (8 * x - 2)) * (6 * x - 1 + (-9 * x + 2)) =
            9 * x * (3 * x - 1) := by ring
        rw [hrew]
        exact not_isSquare_nine_mul x (by omega)

private lemma family_18x_add_8 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 8}).Infinite := by
  by_cases h : 8 ≤ x ∧ x ≤ 11
  · have hx : x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · apply OMA.R_mo_478556_R1.pell_seed 5 5 3 (-5) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 6 (-3) 2 (-3) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 6 (-3) 0 (-1) <;> norm_num
    · apply OMA.R_mo_478556_R1.pell_seed 6 (-2) (-1) (-1) <;> norm_num
  · apply pell_seed_any
      (x - 5) (3 * x - 30) (-x + 14) (-3 * x + 29) (18 * x + 8)
    · ring
    · rcases lt_or_gt_of_ne (show x ≠ 8 by omega) with hlt | hgt
      · right; omega
      · left; omega
    · left; omega
    · rcases lt_or_gt_of_ne (show x ≠ 8 by omega) with hlt | hgt
      · have hx7 : x ≤ 7 := by omega
        apply nonsquare_between (-4 * x + 38)
        · omega
        · nlinarith
        · nlinarith
      · have hx12 : 12 ≤ x := by omega
        apply nonsquare_between (4 * x - 40)
        · omega
        · nlinarith
        · nlinarith

private lemma family_54x_add_2 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 54 * x + 2}).Infinite := by
  have hsplit : x ≤ -1 ∨ 0 ≤ x := by omega
  apply pell_seed_any
    (29484 * x ^ 2 + 2211 * x + 43) (-9828 * x ^ 2 - 971 * x - 22)
    (-29484 * x ^ 2 - 2157 * x - 41) (9828 * x ^ 2 + 485 * x + 4) (54 * x + 2)
  · ring
  · left
    constructor <;> (rcases hsplit with h | h <;> nlinarith)
  · left
    intro heq
    nlinarith [sq_nonneg (39312 * x + 1591)]
  · apply nonsquare_between (19656 * x ^ 2 + 1456 * x + 27)
    · rcases hsplit with h | h <;> nlinarith
    · have hdiff : -(29484 * x ^ 2 + 2211 * x + 43 + (-9828 * x ^ 2 - 971 * x - 22)) *
          (-29484 * x ^ 2 - 2157 * x - 41 + (9828 * x ^ 2 + 485 * x + 4)) -
          (19656 * x ^ 2 + 1456 * x + 27) ^ 2 = 31968 * x ^ 2 + 2368 * x + 48 := by ring
      have hpos : 0 < 31968 * x ^ 2 + 2368 * x + 48 := by rcases hsplit with h | h <;> nlinarith
      linarith
    · have hdiff : (19656 * x ^ 2 + 1456 * x + 27 + 1) ^ 2 -
          -(29484 * x ^ 2 + 2211 * x + 43 + (-9828 * x ^ 2 - 971 * x - 22)) *
          (-29484 * x ^ 2 - 2157 * x - 41 + (9828 * x ^ 2 + 485 * x + 4)) =
          7344 * x ^ 2 + 544 * x + 7 := by ring
      have hpos : 0 < 7344 * x ^ 2 + 544 * x + 7 := by rcases hsplit with h | h <;> nlinarith
      linarith

private lemma family_54x_add_20_of_dvd83 (x : ℤ) (h83 : (83 : ℤ) ∣ 54 * x + 20) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 54 * x + 20}).Infinite := by
  have hnot : ¬ (2 ≤ x ∧ x ≤ 5) := by
    rintro ⟨h1, h2⟩
    have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  apply pell_seed_any
    (3 * x - 11) (x + 2) (-3 * x + 10) (-x + 7) (54 * x + 20)
  · ring
  · rcases lt_or_gt_of_ne (show x ≠ 2 by omega) with hlt | hgt
    · right; omega
    · left; omega
  · left; omega
  · rcases lt_or_gt_of_ne (show x ≠ 2 by omega) with hlt | hgt
    · have hx1 : x ≤ 1 := by omega
      apply nonsquare_between (-4 * x + 12)
      · omega
      · nlinarith
      · nlinarith
    · have hx6 : 6 ≤ x := by omega
      apply nonsquare_between (4 * x - 14)
      · omega
      · nlinarith
      · nlinarith

private lemma family_216x_add_92_of_dvd83 (x : ℤ) (h83 : (83 : ℤ) ∣ 216 * x + 92) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 216 * x + 92}).Infinite := by
  by_cases hx38 : x = 38
  · subst hx38
    apply OMA.R_mo_478556_R1.pell_seed 19 13 (-3) (-9)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · apply nonsquare_between 19 <;> norm_num
  · have hnot : ¬ (22 ≤ x ∧ x ≤ 85) := by
      rintro ⟨h1, h2⟩
      obtain ⟨q, hq⟩ := h83
      omega
    apply pell_seed_any
      (3 * x - 164) (x - 35) (-3 * x + 160) (-x + 71) (216 * x + 92)
    · ring
    · rcases lt_or_gt_of_ne (show x ≠ 22 by omega) with hlt | hgt
      · right; omega
      · left; omega
    · left; omega
    · rcases lt_or_gt_of_ne (show x ≠ 22 by omega) with hlt | hgt
      · have hx21 : x ≤ 21 := by omega
        apply nonsquare_between (-4 * x + 214)
        · omega
        · nlinarith
        · nlinarith
      · have hx86 : 86 ≤ x := by omega
        apply nonsquare_between (4 * x - 216)
        · omega
        · nlinarith
        · nlinarith

private lemma family_216x_sub_16 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 216 * x - 16}).Infinite := by
  have hsplit : x ≤ 0 ∨ 1 ≤ x := by omega
  apply pell_seed_any
    (14742 * x ^ 2 - 2157 * x + 82) (-4914 * x ^ 2 + 485 * x - 8)
    (-14742 * x ^ 2 + 2211 * x - 86) (4914 * x ^ 2 - 971 * x + 44) (216 * x - 16)
  · ring
  · left
    constructor <;> (rcases hsplit with h | h <;> nlinarith)
  · left
    intro heq
    nlinarith [sq_nonneg (19656 * x - 1321)]
  · apply nonsquare_between (9828 * x ^ 2 - 1456 * x + 55)
    · rcases hsplit with h | h <;> nlinarith
    · have hdiff : -(14742 * x ^ 2 - 2157 * x + 82 + (-4914 * x ^ 2 + 485 * x - 8)) *
          (-14742 * x ^ 2 + 2211 * x - 86 + (4914 * x ^ 2 - 971 * x + 44)) -
          (9828 * x ^ 2 - 1456 * x + 55) ^ 2 = 12312 * x ^ 2 - 1824 * x + 83 := by ring
      have hpos : 0 < 12312 * x ^ 2 - 1824 * x + 83 := by nlinarith [sq_nonneg (24624 * x - 1824)]
      linarith
    · have hdiff : (9828 * x ^ 2 - 1456 * x + 55 + 1) ^ 2 -
          -(14742 * x ^ 2 - 2157 * x + 82 + (-4914 * x ^ 2 + 485 * x - 8)) *
          (-14742 * x ^ 2 + 2211 * x - 86 + (4914 * x ^ 2 - 971 * x + 44)) =
          7344 * x ^ 2 - 1088 * x + 28 := by ring
      have hpos : 0 < 7344 * x ^ 2 - 1088 * x + 28 := by rcases hsplit with h | h <;> nlinarith
      linarith

private lemma family_83_108x_add_46 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 83 * (108 * x + 46)}).Infinite := by
  have hsplit : x ≤ -1 ∨ 0 ≤ x := by omega
  apply pell_seed_any
    (29484 * x ^ 2 + 25143 * x + 5371) (-9828 * x ^ 2 - 8615 * x - 1889)
    (-29484 * x ^ 2 - 25089 * x - 5348) (9828 * x ^ 2 + 8129 * x + 1682)
    (83 * (108 * x + 46))
  · ring
  · left
    constructor <;> (rcases hsplit with h | h <;> nlinarith)
  · left
    intro heq
    nlinarith [sq_nonneg (39312 * x + 16879)]
  · apply nonsquare_between (19656 * x ^ 2 + 16744 * x + 3572)
    · rcases hsplit with h | h <;> nlinarith
    · have hdiff : -(29484 * x ^ 2 + 25143 * x + 5371 + (-9828 * x ^ 2 - 8615 * x - 1889)) *
          (-29484 * x ^ 2 - 25089 * x - 5348 + (9828 * x ^ 2 + 8129 * x + 1682)) -
          (19656 * x ^ 2 + 16744 * x + 3572) ^ 2 = 31968 * x ^ 2 + 27232 * x + 5828 := by ring
      have hpos : 0 < 31968 * x ^ 2 + 27232 * x + 5828 := by rcases hsplit with h | h <;> nlinarith
      linarith
    · have hdiff : (19656 * x ^ 2 + 16744 * x + 3572 + 1) ^ 2 -
          -(29484 * x ^ 2 + 25143 * x + 5371 + (-9828 * x ^ 2 - 8615 * x - 1889)) *
          (-29484 * x ^ 2 - 25089 * x - 5348 + (9828 * x ^ 2 + 8129 * x + 1682)) =
          7344 * x ^ 2 + 6256 * x + 1317 := by ring
      have hpos : 0 < 7344 * x ^ 2 + 6256 * x + 1317 := by rcases hsplit with h | h <;> nlinarith
      linarith

private def P_dem : ℤ := -112488782561
private def Q_dem : ℤ := -6578430178320
private def R_dem : ℤ := -1923517596

private def demPair : ℕ → ℤ × ℤ
  | 0 => (-3041, -52)
  | n + 1 =>
    let p := demPair n
    (P_dem * p.1 + Q_dem * p.2, R_dem * p.1 + P_dem * p.2)

private def demB1 (a b : ℤ) : ℤ := 27 * a - 928 * b
private def demB2 (a b : ℤ) : ℤ := -9 * a - 602 * b
private def demB3 (a b : ℤ) : ℤ := 25 * a - 2937 * b
private def demB4 (a b : ℤ) : ℤ := -19 * a + 2746 * b
private def demS (a b : ℤ) : ℤ :=
  demB1 a b ^ 3 + demB2 a b ^ 3 + demB3 a b ^ 3 + demB4 a b ^ 3

private lemma dem_cube_shift (a b t : ℤ) :
    (demB1 a b + 10 * t) ^ 3 + (demB2 a b - 19 * t) ^ 3 +
    (demB3 a b - 24 * t) ^ 3 + (demB4 a b + 27 * t) ^ 3 =
      demS a b + 1494 * (a ^ 2 - 3420 * b ^ 2) * t := by
  dsimp [demB1, demB2, demB3, demB4, demS]
  ring

private lemma dem_recover_a (a b t : ℤ) :
    8980 * (demB1 a b + 10 * t) + 13129 * (demB2 a b - 19 * t) +
      5913 * (demB4 a b + 27 * t) = 11952 * a := by
  dsimp [demB1, demB2, demB4]
  ring

private lemma demPair_pell (n : ℕ) :
    (demPair n).1 ^ 2 - 3420 * (demPair n).2 ^ 2 = 1 := by
  induction n with
  | zero => norm_num [demPair]
  | succ n ih =>
    dsimp [demPair]
    have hPQ : P_dem ^ 2 - Q_dem * R_dem = 1 := by norm_num [P_dem, Q_dem, R_dem]
    have hQR : Q_dem = 3420 * R_dem := by norm_num [Q_dem, R_dem]
    set a := (demPair n).1
    set b := (demPair n).2
    calc
      (P_dem * a + Q_dem * b) ^ 2 - 3420 * (R_dem * a + P_dem * b) ^ 2
          = (P_dem ^ 2 - 3420 * R_dem ^ 2) * (a ^ 2 - 3420 * b ^ 2) := by
              rw [hQR]; ring
      _ = (P_dem ^ 2 - Q_dem * R_dem) * (a ^ 2 - 3420 * b ^ 2) := by
              rw [hQR]; ring
      _ = 1 := by rw [hPQ, ih, mul_one]

private lemma demPair_mod6 (n : ℕ) :
    (demPair n).1 % 6 = 1 ∧ (demPair n).2 % 6 = 2 := by
  induction n with
  | zero => norm_num [demPair]
  | succ n ih =>
    dsimp [demPair, P_dem, Q_dem, R_dem]
    obtain ⟨ha, hb⟩ := ih
    constructor <;> omega

private lemma demPair_sameSign (n : ℕ) :
    ((demPair n).1 < 0 ∧ (demPair n).2 < 0) ∨ (0 < (demPair n).1 ∧ 0 < (demPair n).2) := by
  induction n with
  | zero => left; norm_num [demPair]
  | succ n ih =>
    dsimp [demPair]
    have hP : P_dem < 0 := by norm_num [P_dem]
    have hQ : Q_dem < 0 := by norm_num [Q_dem]
    have hR : R_dem < 0 := by norm_num [R_dem]
    rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · right
      exact ⟨by nlinarith, by nlinarith⟩
    · left
      exact ⟨by nlinarith, by nlinarith⟩

private lemma demPair_abs_strictMono : StrictMono (fun n => |(demPair n).1|) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp [demPair]
  have hP : P_dem < -1 := by norm_num [P_dem]
  have hQ : Q_dem < 0 := by norm_num [Q_dem]
  rcases demPair_sameSign n with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hpos : 0 < P_dem * (demPair n).1 + Q_dem * (demPair n).2 := by nlinarith
    rw [abs_of_neg ha, abs_of_pos hpos]
    nlinarith
  · have hneg : P_dem * (demPair n).1 + Q_dem * (demPair n).2 < 0 := by nlinarith
    rw [abs_of_pos ha, abs_of_neg hneg]
    nlinarith

private lemma demPair_S_mod18 (n : ℕ) :
    demS (demPair n).1 (demPair n).2 % 18 = 2 := by
  obtain ⟨ha, hb⟩ := demPair_mod6 n
  set a := (demPair n).1
  set b := (demPair n).2
  set a' := a / 6
  set b' := b / 6
  have hae : a = 6 * a' + 1 := by omega
  have hbe : b = 6 * b' + 2 := by omega
  rw [hae, hbe]
  have hdiv : (18 : ℤ) ∣ demS (6 * a' + 1) (6 * b' + 2) - 2 := by
    refine ⟨(demS (6 * a' + 1) (6 * b' + 2) - 2) / 18, ?_⟩
    have hpoly : demS (6 * a' + 1) (6 * b' + 2) - 2 =
        18 * (1494 * (6 * a' + 1) ^ 3 - 6 * (6 * a' + 1) ^ 2 * (6 * b' + 2) * 1494 +
          (demS (6 * a' + 1) (6 * b' + 2) - 2 -
            18 * (1494 * (6 * a' + 1) ^ 3 - 6 * (6 * a' + 1) ^ 2 * (6 * b' + 2) * 1494)) / 18) := by
      have h18 : ((demS (6 * a' + 1) (6 * b' + 2) : ℤ) : ZMod 18) = 2 := by
        dsimp [demS, demB1, demB2, demB3, demB4]
        push_cast
        have hstep : ∀ x y : ZMod 18, (x + 6 * y) ^ 3 = x ^ 3 := by
          intro x y
          have h18_0 : (18 : ZMod 18) = 0 := by decide
          calc
            (x + 6 * y) ^ 3 = x ^ 3 + 18 * (x ^ 2 * y + 6 * x * y ^ 2 + 12 * y ^ 3) := by ring
            _ = x ^ 3 := by rw [h18_0, zero_mul, add_zero]
        have e1 : (27 * (6 * (a' : ZMod 18) + 1) - 928 * (6 * (b' : ZMod 18) + 2)) =
            (-1829 : ZMod 18) + 6 * (27 * a' - 928 * b') := by ring
        have e2 : (-9 * (6 * (a' : ZMod 18) + 1) - 602 * (6 * (b' : ZMod 18) + 2)) =
            (-1213 : ZMod 18) + 6 * (-9 * a' - 602 * b') := by ring
        have e3 : (25 * (6 * (a' : ZMod 18) + 1) - 2937 * (6 * (b' : ZMod 18) + 2)) =
            (-5849 : ZMod 18) + 6 * (25 * a' - 2937 * b') := by ring
        have e4 : (-19 * (6 * (a' : ZMod 18) + 1) + 2746 * (6 * (b' : ZMod 18) + 2)) =
            (5473 : ZMod 18) + 6 * (-19 * a' + 2746 * b') := by ring
        rw [e1, e2, e3, e4, hstep, hstep, hstep, hstep]
        decide
      have hd : ((18 : ℕ) : ℤ) ∣ demS (6 * a' + 1) (6 * b' + 2) - 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [h18, sub_self]
      obtain ⟨q, hq⟩ := hd
      omega
    omega
  omega

private lemma demPair_S_mod83 (n : ℕ) :
    ((demS (demPair n).1 (demPair n).2 : ℤ) : ZMod 83) = (71 : ZMod 83) * (50 : ZMod 83) ^ n := by
  have heig : ∀ k : ℕ, (((demPair k).1 - 10 * (demPair k).2 : ℤ) : ZMod 83) =
      (52 : ZMod 83) * (6 : ZMod 83) ^ k := by
    intro k
    induction k with
    | zero =>
      dsimp [demPair]
      decide
    | succ k ih =>
      dsimp [demPair]
      push_cast
      have hP83 : (P_dem : ZMod 83) = 10 := by dsimp [P_dem]; decide
      have hQ83 : (Q_dem : ZMod 83) = 40 := by dsimp [Q_dem]; decide
      have hR83 : (R_dem : ZMod 83) = 17 := by dsimp [R_dem]; decide
      rw [hP83, hQ83, hR83]
      have hlin : (10 * ((demPair k).1 : ZMod 83) + 40 * ((demPair k).2 : ZMod 83)) -
          10 * (17 * ((demPair k).1 : ZMod 83) + 10 * ((demPair k).2 : ZMod 83)) =
          (6 : ZMod 83) * (((demPair k).1 : ZMod 83) - 10 * ((demPair k).2 : ZMod 83)) := by
        have h83 : (83 : ZMod 83) = 0 := by decide
        linear_combination -2 * ((demPair k).1 : ZMod 83) * h83
      rw [hlin]
      push_cast at ih
      rw [ih]
      ring
  have hS83 : ∀ a b : ZMod 83,
      (27 * a - 928 * b) ^ 3 + (-9 * a - 602 * b) ^ 3 +
      (25 * a - 2937 * b) ^ 3 + (-19 * a + 2746 * b) ^ 3 =
      (81 : ZMod 83) * (a - 10 * b) ^ 3 := by
    intro a b
    have h83 : (83 : ZMod 83) = 0 := by decide
    linear_combination
      (333 * a ^ 3 - 56703 * a ^ 2 * b + 3338373 * a * b ^ 2 - 68017819 * b ^ 3) * h83
  have hcast : ((demS (demPair n).1 (demPair n).2 : ℤ) : ZMod 83) =
      (81 : ZMod 83) * (((demPair n).1 - 10 * (demPair n).2 : ℤ) : ZMod 83) ^ 3 := by
    dsimp [demS, demB1, demB2, demB3, demB4]
    push_cast
    exact hS83 _ _
  rw [hcast, heig n]
  have h1 : (81 : ZMod 83) * (52 : ZMod 83) ^ 3 = 71 := by decide
  have h2 : (6 : ZMod 83) ^ 3 = 50 := by decide
  rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul, ← mul_assoc, h1, h2]

private lemma pow_50_82 : (50 : ZMod 83) ^ 82 = 1 := by
  have h50 : (50 : ZMod 83) ≠ 0 := by decide
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one h50

private lemma pow_50_41_ne_one : (50 : ZMod 83) ^ 41 ≠ 1 := by
  have h2 : (50 : ZMod 83) ^ 2 = 10 := by decide
  have h4 : (50 : ZMod 83) ^ 4 = 17 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
  have h8 : (50 : ZMod 83) ^ 8 = 40 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
  have h16 : (50 : ZMod 83) ^ 16 = 23 := by rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
  have h32 : (50 : ZMod 83) ^ 32 = 31 := by rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
  have h41 : (50 : ZMod 83) ^ 41 = (50 : ZMod 83) ^ 32 * (50 : ZMod 83) ^ 8 * 50 := by ring
  rw [h41, h32, h8]
  decide

private lemma exists_exp_mod83 (r : ZMod 83) (hr : r ≠ 0) :
    ∃ n0 : Fin 82, (71 : ZMod 83) * (50 : ZMod 83) ^ (n0 : ℕ) = r := by
  have h50_ne : (50 : ZMod 83) ≠ 0 := by decide
  have h50_2 : (50 : ZMod 83) ^ 2 ≠ 1 := by decide
  have h50_1 : (50 : ZMod 83) ≠ 1 := by decide
  have h71_ne : (71 : ZMod 83) ≠ 0 := by decide
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  let g : (ZMod 83)ˣ := Units.mk0 50 h50_ne
  have hg82 : g ^ 82 = 1 := Units.ext (by simpa [g] using pow_50_82)
  have hg41 : g ^ 41 ≠ 1 := fun h => pow_50_41_ne_one (by simpa [g] using congrArg Units.val h)
  have hg2 : g ^ 2 ≠ 1 := fun h => h50_2 (by simpa [g] using congrArg Units.val h)
  have hg1 : g ^ 1 ≠ 1 := fun h => h50_1 (by simpa [g] using congrArg Units.val h)
  have hord : orderOf g = 82 := by
    have hd : orderOf g ∣ 82 := orderOf_dvd_of_pow_eq_one hg82
    have hle : orderOf g ≤ 82 := Nat.le_of_dvd (by decide) hd
    have hcases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 41 ∨ orderOf g = 82 := by
      have : ∀ d ≤ 82, d ∣ 82 → d = 1 ∨ d = 2 ∨ d = 41 ∨ d = 82 := by decide
      exact this (orderOf g) hle hd
    rcases hcases with h | h | h | h
    · exact absurd (h ▸ pow_orderOf_eq_one g) hg1
    · exact absurd (h ▸ pow_orderOf_eq_one g) hg2
    · exact absurd (h ▸ pow_orderOf_eq_one g) hg41
    · exact h
  have hinj : Function.Injective (fun k : Fin 82 => g ^ (k : ℕ)) := by
    intro i j hij
    have heq : (i : ℕ) = (j : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : g ^ ((j : ℕ) - (i : ℕ)) = 1 := by
          have : g ^ (i : ℕ) * g ^ ((j : ℕ) - (i : ℕ)) = g ^ (i : ℕ) * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]; exact hij.symm
          exact mul_left_cancel this
        have hd := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · have h1 : g ^ ((i : ℕ) - (j : ℕ)) = 1 := by
          have : g ^ (j : ℕ) * g ^ ((i : ℕ) - (j : ℕ)) = g ^ (j : ℕ) * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]; exact hij
          exact mul_left_cancel this
        have hd := orderOf_dvd_of_pow_eq_one h1
        rw [hord] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    exact Fin.ext heq
  have hcard : Fintype.card (ZMod 83)ˣ = 82 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by norm_num : Nat.Prime 83)]
  have hsurj : Function.Surjective (fun k : Fin 82 => g ^ (k : ℕ)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩).2
  let u : (ZMod 83)ˣ := (Units.mk0 71 h71_ne)⁻¹ * Units.mk0 r hr
  obtain ⟨n0, hn0⟩ := hsurj u
  refine ⟨n0, ?_⟩
  have hval := congrArg Units.val (congrArg (Units.mk0 71 h71_ne * ·) hn0)
  simpa [g, u] using hval

private lemma family_18x_add_2_not_dvd83 (k : ℤ) (hk18 : k % 18 = 2) (h83 : ¬ (83 : ℤ) ∣ k) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  have hk83 : ((k : ZMod 83)) ≠ 0 := by
    intro h0
    apply h83
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 83).mp h0
  obtain ⟨n0, hn0⟩ := exists_exp_mod83 (k : ZMod 83) hk83
  have h50 : (50 : ZMod 83) ^ 82 = 1 := pow_50_82
  let idx : ℕ → ℕ := fun m => (n0 : ℕ) + 82 * m
  let tval : ℕ → ℤ := fun m =>
    (k - demS (demPair (idx m)).1 (demPair (idx m)).2) / 1494
  let sol : ℕ → Fin 4 → ℤ := fun m =>
    let a := (demPair (idx m)).1
    let b := (demPair (idx m)).2
    let t := tval m
    ![demB1 a b + 10 * t, demB2 a b - 19 * t, demB3 a b - 24 * t, demB4 a b + 27 * t]
  refine Set.infinite_of_injective_forall_mem (f := sol) ?_ ?_
  · intro m1 m2 heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h3 := congrFun heq 3
    dsimp [sol] at h0 h1 h3
    have ha : (demPair (idx m1)).1 = (demPair (idx m2)).1 := by
      have r1 := dem_recover_a (demPair (idx m1)).1 (demPair (idx m1)).2 (tval m1)
      have r2 := dem_recover_a (demPair (idx m2)).1 (demPair (idx m2)).2 (tval m2)
      linarith
    have habs : |(demPair (idx m1)).1| = |(demPair (idx m2)).1| := congrArg abs ha
    have hidx : idx m1 = idx m2 := demPair_abs_strictMono.injective habs
    dsimp [idx] at hidx
    omega
  · intro m
    change (∑ i : Fin 4, (sol m i) ^ 3) = k
    set n := idx m
    set a := (demPair n).1
    set b := (demPair n).2
    have hsum_eq : (∑ i : Fin 4, (sol m i) ^ 3) =
        (demB1 a b + 10 * tval m) ^ 3 + (demB2 a b - 19 * tval m) ^ 3 +
        (demB3 a b - 24 * tval m) ^ 3 + (demB4 a b + 27 * tval m) ^ 3 := by
      simp [Fin.sum_univ_four, sol, n, a, b, add_assoc]
    rw [hsum_eq, dem_cube_shift a b (tval m), demPair_pell n, mul_one]
    have hd18 : (18 : ℤ) ∣ k - demS a b := by
      have h18 : demS a b % 18 = 2 := demPair_S_mod18 n
      refine ⟨(k - demS a b) / 18, by omega⟩
    have hd83 : (83 : ℤ) ∣ k - demS a b := by
      change ((83 : ℕ) : ℤ) ∣ k - demS a b
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [demPair_S_mod83 n]
      dsimp [n, idx]
      rw [pow_add, pow_mul, h50, one_pow, mul_one, hn0, sub_self]
    have hd1494 : (1494 : ℤ) ∣ k - demS a b := by
      obtain ⟨q1, hq1⟩ := hd18
      obtain ⟨q2, hq2⟩ := hd83
      refine ⟨5 * q1 - 23 * q2, ?_⟩
      linarith
    have hmul : 1494 * tval m = k - demS a b := by
      dsimp [tval, n, a, b]
      exact Int.mul_ediv_cancel' hd1494
    linarith

private lemma family_18x_add_2 (k : ℤ) (hk18 : k % 18 = 2) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  by_cases h83 : (83 : ℤ) ∣ k
  · have h54 : k % 54 = 2 ∨ k % 54 = 20 ∨ k % 54 = 38 := by clear h83; omega
    rcases h54 with h | h | h
    · have hk : k = 54 * (k / 54) + 2 := by clear h83; omega
      rw [hk]; exact family_54x_add_2 _
    · have hk : k = 54 * (k / 54) + 20 := by clear h83; omega
      rw [hk] at h83 ⊢
      exact family_54x_add_20_of_dvd83 _ h83
    · have h216 : k % 216 = 38 ∨ k % 216 = 92 ∨ k % 216 = 146 ∨ k % 216 = 200 := by
        clear h83; omega
      rcases h216 with h2 | h2 | h2 | h2
      · obtain ⟨q, rfl⟩ := h83
        set m := 83 * q / 216
        have hm : 83 * q = 216 * m + 38 := by
          have := Int.mul_ediv_add_emod (83 * q) 216
          rw [h2] at this
          linarith
        have hq' : q = 108 * (10 * q - 26 * m - 5) + 46 := by linarith
        rw [hq']; exact family_83_108x_add_46 _
      · have hk : k = 216 * (k / 216) + 92 := by clear h83; omega
        rw [hk] at h83 ⊢
        exact family_216x_add_92_of_dvd83 _ h83
      · obtain ⟨q, rfl⟩ := h83
        set m := 83 * q / 216
        have hm : 83 * q = 216 * m + 146 := by
          have := Int.mul_ediv_add_emod (83 * q) 216
          rw [h2] at this
          linarith
        have hq' : q = 108 * (10 * q - 26 * m - 18) + 46 := by linarith
        rw [hq']; exact family_83_108x_add_46 _
      · have hk : k = 216 * (k / 216 + 1) - 16 := by clear h83; omega
        rw [hk]; exact family_216x_sub_16 _
  · exact family_18x_add_2_not_dvd83 k hk18 h83

private lemma proof_H1 : OMA.R_mo_478556_R1.H1 := by
  intro k _ hk6 hk94 hk95
  have h18 : k % 18 = 0 ∨ k % 18 = 1 ∨ k % 18 = 2 ∨ k % 18 = 6 ∨
      k % 18 = 7 ∨ k % 18 = 8 ∨ k % 18 = 10 ∨ k % 18 = 11 ∨
      k % 18 = 12 ∨ k % 18 = 16 ∨ k % 18 = 17 := by omega
  rcases h18 with h | h | h | h | h | h | h | h | h | h | h
  · have : k = 6 * (k / 6) := by omega
    rw [this]; exact family_6x _
  · have : k = 18 * (k / 18) + 1 := by omega
    rw [this]; exact family_18x_add_1 _
  · exact family_18x_add_2 k h
  · have : k = 6 * (k / 6) := by omega
    rw [this]; exact family_6x _
  · have : k = 18 * (k / 18) + 7 := by omega
    rw [this]; exact family_18x_add_7 _
  · have : k = 18 * (k / 18) + 8 := by omega
    rw [this]; exact family_18x_add_8 _
  · have : k = -(18 * (-(k / 18) - 1) + 8) := by omega
    rw [this]; exact neg_reps (family_18x_add_8 _)
  · have : k = -(18 * (-(k / 18) - 1) + 7) := by omega
    rw [this]; exact neg_reps (family_18x_add_7 _)
  · have : k = 6 * (k / 6) := by omega
    rw [this]; exact family_6x _
  · have hneg : (-k) % 18 = 2 := by omega
    simpa only [neg_neg] using neg_reps (family_18x_add_2 (-k) hneg)
  · have : k = -(18 * (-(k / 18) - 1) + 1) := by omega
    rw [this]; exact neg_reps (family_18x_add_1 _)

end OMA.P_mo_478556_R1_H1

theorem OMA.solution : OMA.R_mo_478556_R1.H1 :=
  OMA.P_mo_478556_R1_H1.proof_H1
