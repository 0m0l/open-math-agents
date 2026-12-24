import OMAReductions.R_oeis_a237643_R1

/-!
# A237643 via weighted crossings between consecutive primes

The prime indices j are zero based. A grid point has rank j+1 in the
interval from p j through p (j+1) - 1. We count crossings with the cut-off
included, then use only full gaps after the initial exceptional gap.

H1 concerns the proportion of gaps of length two among indices of one
residue class. H2 bounds the mean signed change of the two endpoint
residues, divided by the gap length with a small positive regularizer.
-/

namespace OMA.R_oeis_a237643_R1_H2_R1

open Finset

/-- A bound on the frequency of twin gaps in each index progression. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ r : ℕ, r < n →
    let p := Nat.nth Nat.Prime
    let L := Nat.primeCounting (2 * p (n-1) * n)
    let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
    3 * (J.filter fun j => p (j+1) - p j = 2).card ≤ J.card

/-- Signed endpoint discrepancy on the same progression of full prime gaps. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ r : ℕ, r < n →
    let p := Nat.nth Nat.Prime
    let L := Nat.primeCounting (2 * p (n-1) * n)
    let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
    let s : ℚ := ↑((Nat.log 2 n)^2)
    let u := fun j => ((p j - 1) % n : ℕ)
    (∑ j ∈ J, s * ((u (j+1) : ℚ) - u j) / (s * ↑(p (j+1) - p j) + 1)) <
      (1 - 1 / (3*s)) * J.card

theorem rank_bound (x j : ℕ) :
    Nat.primeCounting x ≤ j ↔ x < Nat.nth Nat.Prime j :=
  Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

/-- Exact multiplicity of rank j+1, including an upper cut through the last gap. -/
theorem fibers {n : ℕ} (hn : 0 < n) (B j : ℕ) :
    ((Icc 1 B).filter fun k => Nat.primeCounting (k*n) = j+1) =
    Ioc ((Nat.nth Nat.Prime j - 1) / n) (min B ((Nat.nth Nat.Prime (j+1) - 1) / n)) := by
  ext k
  simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff, Nat.div_lt_iff_lt_mul hn,
    Nat.le_div_iff_mul_le hn]
  have h0 := rank_bound (k*n) j
  have h1 := rank_bound (k*n) (j+1)
  have h2 := (Nat.prime_nth_prime j).pos
  have h3 := (Nat.prime_nth_prime (j+1)).pos
  by_cases hk : k = 0
  · subst k
    simp
  · omega

theorem clipped_count {n : ℕ} (hn : 2 ≤ n) (B r : ℕ) :
    ((Icc 1 B).filter fun k => Nat.primeCounting (k*n) % n = r).card =
    ∑ j ∈ (range (Nat.primeCounting (B*n))).filter (fun j => (j+1)%n = r),
      (min B ((Nat.nth Nat.Prime (j+1) - 1)/n) - (Nat.nth Nat.Prime j - 1)/n) := by
  let J := (range (Nat.primeCounting (B*n))).filter (fun j => (j+1)%n = r)
  let rank := fun k => Nat.primeCounting (k*n) - 1
  have hp : ∀ k ∈ Icc 1 B, 0 < Nat.primeCounting (k*n) := by
    intro k hk
    have hh := Nat.mul_le_mul (mem_Icc.mp hk).1 hn
    apply Nat.pos_of_ne_zero
    rw [ne_eq, Nat.primeCounting_eq_zero_iff]
    omega
  have hfilter : ((Icc 1 B).filter fun k => Nat.primeCounting (k*n)%n = r) =
      (Icc 1 B).filter fun k => rank k ∈ J := by
    ext k
    simp only [mem_filter, J, mem_range]
    apply and_congr_right
    intro hk
    have hpos := hp k hk
    have hle := Nat.monotone_primeCounting (Nat.mul_le_mul_right n (mem_Icc.mp hk).2)
    unfold rank
    rw [Nat.sub_add_cancel hpos]
    omega
  rw [hfilter, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl ?_
  intro j _
  have h : ((Icc 1 B).filter fun k => rank k = j) =
      ((Icc 1 B).filter fun k => Nat.primeCounting (k*n) = j+1) := by
    ext k
    simp only [mem_filter]
    apply and_congr_right
    intro hk
    have := hp k hk
    unfold rank
    omega
  rw [h, fibers (by omega : 0 < n), Nat.card_Ioc]

theorem prime_gap {j : ℕ} (hj : 1 ≤ j) :
    Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j = 2 ∨
    4 ≤ Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 := hmono.monotone hj
  rw [Nat.nth_prime_one_eq_three] at h0
  have h1 := hmono (show j < j+1 by omega)
  have ho := (Nat.prime_nth_prime j).odd_of_ne_two (by omega)
  have ho' := (Nat.prime_nth_prime (j+1)).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho ho'
  omega

/-- The loss from normalizing a gap of size g is 1 / (s g + 1).
After scaling by 4s it costs at most one, or two for a twin gap. -/
theorem gap_loss {s : ℚ} (hs : 0 < s) {g : ℕ} (hg : g = 2 ∨ 4 ≤ g) :
    4*s * (1 - s*g/(s*g+1)) ≤ 1 + (if g = 2 then (1 : ℚ) else 0) := by
  have hden : 0 < s*g+1 := by positivity
  rw [one_sub_div hden.ne', ← mul_div_assoc, div_le_iff₀ hden]
  rcases hg with rfl | h
  · norm_num
    linarith
  · rw [if_neg (by omega)]
    have h4 : (4:ℚ) ≤ g := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h4 hs.le]

theorem mass_lower (J : Finset ℕ) (g : ℕ → ℕ) {s : ℚ} (hs : 0 < s)
    (hg : ∀ j ∈ J, g j = 2 ∨ 4 ≤ g j)
    (ht : 3 * (J.filter fun j => g j = 2).card ≤ J.card) :
    (1 - 1 / (3*s)) * (J.card : ℚ) ≤ ∑ j ∈ J, s*g j/(s*g j+1) := by
  have hl := sum_le_sum (s:=J) (fun j hj => gap_loss hs (hg j hj))
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul,
    mul_one] at hl
  have ht' : 3 * ((J.filter fun j => g j = 2).card : ℚ) ≤ J.card := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (show 0 < 3*s by positivity)
  rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel (by positivity)]
  linarith

/-- A pointwise weighted floor-sum identity. Endpoints x and y are one less
than consecutive primes. Integer subtraction inside the casts is exact. -/
theorem floor_identity {x y n : ℕ} (hxy : x ≤ y) (s : ℚ) :
    s * ↑(y-x) / (s * ↑(y-x) + 1) =
    s * ((↑(y%n) : ℚ) - ↑(x%n)) / (s * ↑(y-x) + 1) +
      n * (s * ↑(y/n - x/n) / (s * ↑(y-x) + 1)) := by
  have h1 : (↑(x%n) : ℚ) + n * ↑(x/n) = x := by exact_mod_cast Nat.mod_add_div x n
  have h2 : (↑(y%n) : ℚ) + n * ↑(y/n) = y := by exact_mod_cast Nat.mod_add_div y n
  rw [Nat.cast_sub hxy, Nat.cast_sub (Nat.div_le_div_right hxy)]
  rw [← mul_div_assoc, ← add_div]
  congr 1
  linear_combination s*h1 - s*h2

/-- A lower bound for the number of grid crossings, retaining the full
margin between the two estimates. -/
theorem weighted_count (J : Finset ℕ) (x : ℕ → ℕ) (n : ℕ) {s : ℚ}
    (hs : 0 < s) (hmono : ∀ j ∈ J, x j ≤ x (j+1))
    (hg : ∀ j ∈ J, x (j+1) - x j = 2 ∨ 4 ≤ x (j+1) - x j)
    (ht : 3 * (J.filter fun j => x (j+1) - x j = 2).card ≤ J.card) :
    2 * ((1 - 1/(3*s)) * J.card - ∑ j ∈ J,
      s * ((↑(x (j+1)%n) : ℚ) - ↑(x j%n)) / (s * ↑(x (j+1) - x j) + 1)) ≤
    (n : ℚ) * ↑(∑ j ∈ J, (x (j+1)/n - x j/n)) := by
  have hm := mass_lower J (fun j => x (j+1) - x j) hs hg ht
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hm (le_refl _)) (by norm_num : (0:ℚ) ≤ 2))
  rw [← sum_sub_distrib, mul_sum, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [floor_identity (n:=n) (hmono j hj) s, add_sub_cancel_left]
  have h2 : (2:ℚ) ≤ ↑(x (j+1) - x j) := by
    exact_mod_cast (show 2 ≤ x (j+1) - x j by have := hg j hj; omega)
  have hden : 2*s ≤ s * ↑(x (j+1) - x j) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ (n : ℚ) * ↑(x (j+1)/n - x j/n)
    by positivity)
  nlinarith only [h]

/-- Every complete interior gap contributes its entire floor difference to
the exact clipped count. -/
theorem interior_le_count {n : ℕ} (hn : 2 ≤ n) (B r : ℕ) :
    let p := Nat.nth Nat.Prime
    let L := Nat.primeCounting (B*n)
    let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
    (∑ j ∈ J, ((p (j+1) - 1)/n - (p j - 1)/n)) ≤
      ((Icc 1 B).filter fun k => Nat.primeCounting (k*n)%n = r).card := by
  intro p L J
  rw [clipped_count hn]
  have hsub : J ⊆ (range L).filter (fun j => (j+1) % n = r) := by
    intro j hj
    obtain ⟨h,hr⟩ := mem_filter.mp hj
    have := (mem_Ico.mp h).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun j =>
    min B ((p (j+1) - 1)/n) - (p j - 1)/n) hsub)
  apply sum_le_sum
  intro j hj
  have hjL := (mem_Ico.mp (mem_filter.mp hj).1).2
  have hend : p (j+1) ≤ B*n := by
    apply le_of_not_gt
    intro h
    have hh : L ≤ j+1 := (rank_bound (B*n) (j+1)).mpr h
    omega
  have hlt : (p (j+1) - 1)/n < B+1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < n), Nat.succ_mul]
    omega
  rw [min_eq_right (show (p (j+1) - 1)/n ≤ B by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a237643_R1.H2 := by
  intro h1 h2 n hn r hr
  let p := Nat.nth Nat.Prime
  let B := 2 * p (n-1)
  let L := Nat.primeCounting (B*n)
  let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
  let s : ℚ := ↑((Nat.log 2 n)^2)
  let x := fun j => p j - 1
  have hs : 0 < s := by
    have hp : 0 < Nat.log 2 n := Nat.log_pos (by decide) (by omega)
    unfold s
    positivity
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hm : ∀ j ∈ J, x j ≤ x (j+1) :=
    fun j _ => Nat.sub_le_sub_right (hmono.monotone (by omega : j ≤ j+1)) _
  have hx : ∀ j, x (j+1) - x j = p (j+1) - p j := by
    intro j
    have hpos : 0 < p j := (Nat.prime_nth_prime j).pos
    have hlt := hmono (show j < j+1 by omega)
    unfold x
    omega
  have hg : ∀ j ∈ J, x (j+1) - x j = 2 ∨ 4 ≤ x (j+1) - x j := by
    intro j hj
    rw [hx]
    exact prime_gap (mem_Ico.mp (mem_filter.mp hj).1).1
  have ht : 3 * (J.filter fun j => x (j+1) - x j = 2).card ≤ J.card := by
    simp only [hx]
    exact h1 n hn r hr
  have hd : (∑ j ∈ J, s * ((↑(x (j+1)%n) : ℚ) - ↑(x j%n)) /
      (s * ↑(x (j+1) - x j) + 1)) < (1 - 1/(3*s)) * J.card := by
    simp only [hx]
    exact h2 n hn r hr
  have hmarg := weighted_count J x n hs hm hg ht
  have hpos := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℚ) < 2) (sub_pos.mpr hd)) hmarg
  have hc : 0 < (∑ j ∈ J, (x (j+1)/n - x j/n)) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hpos
    simp at hpos
  have hit := lt_of_lt_of_le hc (interior_le_count (by omega : 2 ≤ n) B r)
  obtain ⟨k,hk⟩ := card_pos.mp hit
  obtain ⟨hk,hkr⟩ := mem_filter.mp hk
  exact ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, hkr⟩

end OMA.R_oeis_a237643_R1_H2_R1

