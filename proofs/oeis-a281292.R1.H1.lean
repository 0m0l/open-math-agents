import OMAReductions.R_oeis_a281292_R1

-- Step oeis-a281292.R1.H1 (the interval 1 through 500).
-- Credit: @zhaoyuqi788
-- Source: https://oeis.org/A281292 (the forms 1, p and 2p in the comments).
-- The table only supplies the smaller summand.  Primality, squarefreeness
-- and uniqueness of every representation are all checked in Lean.

namespace A281292Certificate

open OMA.S_oeis_a281292

def GoodNorm (s : ℕ) : Prop :=
  s = 1 ∨ s.Prime ∨ ∃ p : ℕ, s = 2 * p ∧ p.Prime ∧ Nat.Coprime 2 p

lemma sqFree {s : ℕ} (h : GoodNorm s) : Squarefree s := by
  rcases h with rfl | hp | ⟨p, rfl, hp, hc⟩
  · exact squarefree_one
  · exact hp.prime.squarefree
  · exact (Nat.squarefree_mul hc).mpr ⟨Nat.prime_two.prime.squarefree, hp.prime.squarefree⟩

-- If the product of two positive, same-parity factors is divisible by
-- such a norm, at least one of the factors must reach the norm.
lemma obstruction {u v s : ℕ} (h : GoodNorm s) (hu : 0 < u) (hu' : u < s)
    (hv : 0 < v) (hv' : v < s) (he : u % 2 = v % 2) (hd : s ∣ u * v) : False := by
  have bad (d : s ∣ u ∨ s ∣ v) : False := by
    rcases d with d | d
    · exact hu'.not_ge (Nat.le_of_dvd hu d)
    · exact hv'.not_ge (Nat.le_of_dvd hv d)
  rcases h with rfl | hp | ⟨p, rfl, hp, hc⟩
  · omega
  · exact bad (hp.dvd_mul.mp hd)
  · have h2 := Nat.prime_two.dvd_mul.mp (dvd_trans (dvd_mul_right 2 p) hd)
    have hpu := hp.dvd_mul.mp (dvd_trans (dvd_mul_left p 2) hd)
    apply bad
    rcases hpu with du | dv
    · exact Or.inl (hc.mul_dvd_of_dvd_of_dvd (by omega) du)
    · exact Or.inr (hc.mul_dvd_of_dvd_of_dvd (by omega) dv)

-- For different ordered representations with a < c, the product
-- (bc - ad)(bc + ad) equals s(c² - a²). Both factors are below s.
lemma noSmaller {a b c d s : ℕ} (h : GoodNorm s)
    (ha : a^2 + b^2 = s) (hc : c^2 + d^2 = s) (hcd : c ≤ d) (hlt : a < c) : False := by
  have hdb : d < b := by nlinarith
  have hpos : a*d < b*c := by
    calc
      a*d ≤ a*b := Nat.mul_le_mul_left a hdb.le
      _ < c*b := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ = b*c := Nat.mul_comm _ _
  have hsum : b*c + a*d < s := by
    zify at ha hc hlt hcd ⊢
    have ht : (0 : ℤ) < ((d : ℤ) - a)^2 := by
      have hx : (0 : ℤ) < (d : ℤ) - a := by omega
      exact pow_pos hx 2
    nlinarith [sq_nonneg ((b : ℤ) - c)]
  have eq : (b*c - a*d)*(b*c + a*d) = s*(c^2-a^2) := by
    have hsq : a^2 ≤ c^2 := by nlinarith
    zify [hpos.le, hsq] at ha hc ⊢
    linear_combination (c : ℤ)^2 * ha - (a : ℤ)^2 * hc
  exact obstruction (u := b*c - a*d) (v := b*c + a*d) h (by omega) (by omega)
    (by omega) hsum (by omega) ⟨_, eq⟩

lemma member {a b : ℕ} (hab : a ≤ b) (h : GoodNorm (a^2+b^2)) :
    InA281292 (a^2+b^2) := by
  refine ⟨sqFree h, (a, b), ⟨hab, rfl⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hcd, he⟩
  change c ≤ d at hcd
  change c^2 + d^2 = a^2 + b^2 at he
  rcases lt_trichotomy a c with lt | eq | gt
  · exact (noSmaller h rfl he hcd lt).elim
  · subst c
    have : d = b := by nlinarith
    rw [this]
  · exact (noSmaller h he rfl hab gt).elim

-- A composite up to 500² has a prime divisor of 500 factorial.
def primeCheck (p : ℕ) : Bool :=
  if p ≤ 500 then decide p.Prime
  else decide (p ≤ 500^2) && decide (Nat.gcd p (Nat.factorial 500) = 1)

lemma primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hn
    have hpr := Nat.minFac_prime (show p ≠ 1 by omega)
    have he := (Nat.minFac_sq_le_self (by omega : 0 < p) hn).trans h.1
    have hm : p.minFac ≤ 500 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hpr.pos hm)
    exact hpr.not_dvd_one (h.2 ▸ hd)

def normCheck (s : ℕ) : Bool :=
  s == 1 || primeCheck s ||
    (s % 4 == 2 && primeCheck (s / 2))

lemma normCheck_sound {s : ℕ} (h : normCheck s = true) : GoodNorm s := by
  simp only [normCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (rfl | hp) | ⟨he, hp⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (primeCheck_sound hp))
  · exact Or.inr (Or.inr ⟨s/2, by omega, primeCheck_sound hp,
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)⟩)

def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | i, a :: xs => decide (2*a ≤ i) && normCheck (a^2 + (i-a)^2) && checkRows (i+1) xs

lemma rows_sound {i : ℕ} {xs : List ℕ} (h : checkRows i xs = true)
    {n : ℕ} (lo : i ≤ n) (hi : n < i + xs.length) :
    ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x^2 + y^2).toNat := by
  induction xs generalizing i with
  | nil => simp at hi; omega
  | cons a xs ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at hi
    by_cases e : n = i
    · subst n
      have hx := h.1.1
      have hs := member (show a ≤ i-a by omega) (normCheck_sound h.1.2)
      refine ⟨(a : ℤ), ((i-a : ℕ) : ℤ), ?_, ?_⟩
      · rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      · rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, Int.toNat_natCast]
        exact hs
    · exact ih h.2 (by omega) (by omega)

-- Row n contains a, with b = n - a. Each line covers 20 consecutive n.
set_option maxRecDepth 4096 in
def witnesses : List ℕ :=
  [
   0, 1, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 3, 5, 1, 1, 1, 5, 2, 1,
   1, 5, 3, 5, 1, 1, 1, 3, 2, 1, 5, 7, 4, 5, 2, 1, 1, 3, 2, 1,
   1, 11, 3, 5, 4, 1, 2, 5, 2, 1, 5, 1, 4, 5, 1, 3, 1, 13, 2, 1,
   3, 1, 5, 5, 3, 1, 1, 5, 2, 1, 6, 1, 3, 5, 1, 13, 5, 5, 4, 1,
   5, 7, 4, 17, 1, 1, 2, 3, 2, 7, 1, 5, 4, 17, 1, 1, 2, 3, 2, 7,
   3, 1, 3, 7, 2, 3, 5, 13, 7, 13, 1, 5, 3, 5, 3, 3, 1, 5, 2, 17,
   1, 1, 4, 7, 1, 5, 1, 3, 4, 3, 1, 1, 4, 7, 1, 3, 2, 29, 2, 1,
   5, 1, 3, 17, 3, 1, 1, 19, 2, 11, 1, 15, 5, 5, 4, 23, 1, 5, 5, 1,
   1, 7, 3, 5, 2, 1, 10, 5, 2, 1, 1, 1, 3, 5, 6, 1, 1, 9, 2, 11,
   1, 1, 4, 5, 1, 11, 5, 3, 10, 3, 3, 5, 3, 7, 2, 1, 10, 5, 7, 1,
   8, 1, 3, 5, 1, 1, 1, 3, 2, 1, 1, 11, 8, 15, 3, 5, 2, 3, 2, 1,
   3, 1, 3, 5, 1, 11, 7, 5, 7, 7, 1, 1, 4, 17, 2, 5, 1, 3, 9, 13,
   1, 5, 13, 5, 2, 1, 2, 5, 4, 3, 1, 5, 4, 5, 2, 3, 1, 13, 9, 3,
   1, 1, 8, 7, 1, 3, 2, 3, 2, 11, 1, 1, 5, 9, 8, 1, 2, 5, 2, 1,
   1, 5, 8, 5, 1, 15, 5, 13, 2, 1, 8, 7, 4, 19, 2, 3, 10, 3, 4, 1,
   1, 25, 4, 7, 2, 11, 1, 9, 2, 1, 3, 5, 5, 7, 1, 1, 5, 23, 2, 7,
   5, 1, 3, 5, 6, 1, 1, 3, 9, 1, 8, 7, 5, 5, 3, 1, 6, 5, 4, 7,
   1, 17, 5, 7, 16, 1, 5, 13, 2, 1, 1, 5, 3, 5, 4, 5, 16, 15, 2, 11,
   3, 5, 5, 5, 4, 5, 10, 3, 4, 3, 3, 1, 4, 7, 2, 1, 2, 13, 5, 1,
   13, 11, 3, 7, 1, 11, 1, 9, 5, 7, 5, 1, 4, 15, 4, 23, 1, 3, 4, 1,
   1, 17, 3, 5, 2, 1, 1, 23, 2, 1, 8, 5, 3, 5, 3, 1, 5, 3, 10, 11,
   1, 7, 5, 5, 2, 1, 2, 5, 2, 9, 1, 11, 4, 5, 11, 1, 1, 13, 12, 9,
   1, 1, 4, 17, 1, 1, 5, 3, 2, 1, 3, 1, 14, 7, 2, 23, 2, 25, 4, 1,
   6, 1, 5, 9, 1, 5, 1, 5, 9, 3, 1, 1, 4, 25, 1, 3, 2, 29, 2, 19,
   5, 5, 5, 19, 2, 5, 7, 3, 2, 3, 1, 11, 3, 15, 8, 11, 1, 19, 12, 13]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma witness_check : checkRows 1 witnesses = true := by
  decide +kernel

lemma witness_count : witnesses.length = 500 := by
  decide +kernel

end A281292Certificate

open A281292Certificate

theorem OMA.solution : OMA.R_oeis_a281292_R1.H1 := by
  intro n hn htop
  exact rows_sound witness_check hn (by rw [witness_count]; omega)
