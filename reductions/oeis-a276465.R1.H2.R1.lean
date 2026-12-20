import OMAReductions.R_oeis_a276465_R1

-- Reduction oeis-a276465.R1.H2.R1 of step oeis-a276465.R1.H2.
-- Credit: @kimihiro64
-- Decimal-column method: Dev Singh, iis:2612.00957.
-- Here two columns exclude the entire family n = 63*t with t 100-rough,
-- without a bound on n, the divisor count, or the number of large primes.

namespace OMA.R_oeis_a276465_R1_H2_R1

open OMA.S_oeis_a276465 (frac S)

private def width (n : ℕ) := (Nat.digits 10 n).length
private def weight (n j : ℕ) := (n/j)*10^(width n-width (n/j))
private def rough (t : ℕ) : Prop := ∀ j : ℕ, 2 ≤ j → j ≤ 100 → j.Coprime t
private def family (n : ℕ) : Prop := ∃ t : ℕ, n = 63*t ∧ rough t

private theorem normalized (n : ℕ) :
    ((∑ j ∈ n.divisors, weight n j : ℕ) : ℚ) = S n * 10^(width n) := by
  let w := fun d : ℕ => d*10^(width n-width d)
  change ((∑ j ∈ n.divisors, w (n/j) : ℕ) : ℚ) = _
  have hswap : (∑ j ∈ n.divisors, w (n/j)) = ∑ d ∈ n.divisors, w d :=
    Nat.sum_div_divisors n w
  rw [hswap]
  unfold S
  simp only [w]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hw : width d ≤ width n := Nat.le_length_digits_le 10 d n
    (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
  have hp : (10:ℚ)^(width n) = 10^(width n-width d)*10^(width d) := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  change (d:ℚ)*10^(width n-width d) = (d:ℚ)/10^(width d)*10^(width n)
  rw [hp]
  field_simp

private theorem two_columns {n : ℕ} (hn : 0<n) (hL : 2 ≤ width n)
    (hi : ∃ z : ℤ, S n = z) : 100 ∣ ∑ j ∈ n.divisors.filter (· < 100), weight n j := by
  obtain ⟨z,hz⟩ := hi
  have hsum := normalized n
  have hnon : 0 ≤ S n := by
    unfold S
    apply Finset.sum_nonneg
    intro d hd
    unfold frac
    positivity
  rw [hz] at hnon
  have hz0 : 0 ≤ z := by exact_mod_cast hnon
  have hcast : (z:ℚ) = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hz0).symm
  rw [hz, hcast, mul_comm] at hsum
  have hall : 10^(width n) ∣ ∑ j ∈ n.divisors, weight n j := by
    refine ⟨z.toNat,?_⟩
    exact_mod_cast hsum
  have h100 : 100 ∣ ∑ j ∈ n.divisors, weight n j :=
    (pow_dvd_pow (10:ℕ) hL).trans hall
  have hrest : 100 ∣ ∑ j ∈ n.divisors.filter (fun j => ¬ j < 100), weight n j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hd, hj⟩ := Finset.mem_filter.mp hj
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hpos : 0 < n/j := Nat.div_pos (Nat.le_of_dvd hn hdiv) (Nat.pos_of_mem_divisors hd)
    have hwpos : 0 < width (n/j) := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr
      (show 10^0 ≤ n/j from hpos)
    have hlo : 10^(width (n/j)-1) ≤ n/j :=
      (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (Nat.sub_lt hwpos (by decide : 0<1))
    have hgeom : 100*(n/j) ≤ n := by
      calc
        100*(n/j) ≤ j*(n/j) := Nat.mul_le_mul_right _ (by omega)
        _ = n := Nat.mul_div_cancel' hdiv
    have hs : 10^(2+(width (n/j)-1)) ≤ n := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left 100 hlo).trans hgeom
    have hgt := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr hs
    change 2+(width (n/j)-1) < width n at hgt
    exact dvd_mul_of_dvd_right (pow_dvd_pow (10:ℕ) (by omega : 2 ≤ width n-width (n/j))) _
  apply (Nat.dvd_add_iff_left hrest).mpr
  simpa only [Finset.sum_filter_add_sum_filter_not] using h100

private def coeff (r j : ℕ) : ℕ := if 10*j ≤ r then 1 else if j ≤ r then 10 else 0
private def slots : Finset ℕ := {1,3,7,9,21,63}

private theorem slots_eq {n t : ℕ} (hn : 0<n) (he : n=63*t) (ht : rough t) :
    n.divisors.filter (· < 100) = slots := by
  have htab : ∀ j : Fin 100, j.val ∣ 63 ↔ j.val ∈ slots := by decide
  ext j
  constructor
  · intro hj
    obtain ⟨hd, hj⟩ := Finset.mem_filter.mp hj
    have hp := Nat.pos_of_mem_divisors hd
    have hdv := Nat.dvd_of_mem_divisors hd
    rw [he] at hdv
    have hd63 : j ∣ 63 := by
      by_cases h : j=1
      · simp [h]
      · exact (ht j (by omega) hj.le).dvd_of_dvd_mul_right hdv
    exact (htab ⟨j,hj⟩).mp hd63
  · intro hj
    have hj100 : j<100 := by
      simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    have h63 : j ∣ 63 := (htab ⟨j,hj100⟩).mpr hj
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.symm ▸ h63.trans (dvd_mul_right 63 t), hn.ne'⟩, hj100⟩

private theorem coeff_weight {n j : ℕ} (hL : 2 ≤ width n) (hj : 0<j) :
    (weight n j : ZMod 100) =
      ((n/j : ℕ) : ZMod 100) * (coeff (n/10^(width n-2)) j : ZMod 100) := by
  let L := width n
  let B := (10:ℕ)^(L-2)
  let r := n/B
  let w := width (n/j)
  have hB : 0<B := by dsimp [B]; positivity
  have hpow : (10:ℕ)^(L-1) = B*10 := by
    dsimp [B]
    rw [show L-1=L-2+1 by omega,pow_succ]
  have hw : w ≤ L := Nat.le_length_digits_le 10 (n/j) n (Nat.div_le_self _ _)
  have ht : L ≤ w ↔ 10*j ≤ r := by
    calc
      L ≤ w ↔ L-1 < w := by omega
      _ ↔ (10:ℕ)^(L-1) ≤ n/j := Nat.lt_digits_length_iff (by decide) _
      _ ↔ B*(10*j) ≤ n := by
        rw [Nat.le_div_iff_mul_le hj,hpow,mul_assoc]
      _ ↔ 10*j ≤ r := by rw [Nat.le_div_iff_mul_le hB,mul_comm]
  have hs : L-1 ≤ w ↔ j ≤ r := by
    calc
      L-1 ≤ w ↔ L-2 < w := by omega
      _ ↔ B ≤ n/j := Nat.lt_digits_length_iff (by decide) _
      _ ↔ B*j ≤ n := Nat.le_div_iff_mul_le hj
      _ ↔ j ≤ r := by rw [Nat.le_div_iff_mul_le hB,mul_comm]
  change (((n/j)*10^(L-w) : ℕ) : ZMod 100) =
    ((n/j : ℕ) : ZMod 100)*(coeff r j : ZMod 100)
  by_cases htop : 10*j ≤ r
  · have hh := ht.mpr htop
    simp [coeff, htop, show L-w=0 by omega]
  by_cases hsecond : j ≤ r
  · have hh := hs.mpr hsecond
    have hh' := mt ht.mp htop
    simp [coeff, htop, hsecond, show L-w=1 by omega]
  · have hh := mt hs.mp hsecond
    have hz : (100:ℕ) ∣ (n/j)*10^(L-w) := dvd_mul_of_dvd_right
      (pow_dvd_pow (10:ℕ) (by omega : 2 ≤ L-w)) _
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hz]
    simp [coeff, htop, hsecond]

/-- An unbounded family with arbitrarily many large prime divisors. -/
theorem exclude_rough_cofactor {n t : ℕ} (hn : 100<n) (he : n=63*t)
    (ht : rough t) : ¬ ∃ z : ℤ, S n = z := by
  intro h
  let L := width n
  let B := (10:ℕ)^(L-2)
  let r := n/B
  have hL : 2 ≤ L := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr
    (by norm_num; omega)
  have hB : 0<B := by dsimp [B]; positivity
  have high : n < (10:ℕ)^L := Nat.lt_base_pow_length_digits (by decide)
  have hp : (10:ℕ)^L = B*100 := by
    dsimp [B]
    rw [show L=L-2+2 by omega,pow_add]
    norm_num
  have hr : r<100 := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [mul_comm, ← hp]; exact high)
  have hLpos : 0<L := by omega
  have low : (10:ℕ)^(L-1) ≤ n := (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (Nat.sub_lt hLpos (by decide : 0<1))
  have hp' : (10:ℕ)^(L-1) = B*10 := by
    dsimp [B]
    rw [show L-1=L-2+1 by omega,pow_succ]
  have hrlo : 10≤r := (Nat.le_div_iff_mul_le hB).mpr (by rw [mul_comm, ← hp']; exact low)
  have hd := two_columns (by omega : 0<n) hL h
  rw [slots_eq (by omega : 0<n) he ht] at hd
  have hz : (∑ j ∈ slots, (weight n j : ZMod 100)) = 0 := by
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have htab : ∀ j : Fin 100, j.val ∈ slots → 0 < j.val ∧ j.val ∣ 63 := by decide
  have hh (j : ℕ) (hj : j ∈ slots) : 0<j ∧ j∣63 := by
    have hj100 : j<100 := by
      simp only [slots, Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    exact htab ⟨j,hj100⟩ hj
  have hs : (∑ j ∈ slots, (weight n j : ZMod 100)) =
      (t : ZMod 100) * (∑ j ∈ slots, (((63/j)*coeff r j : ℕ) : ZMod 100)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hpj, hdj⟩ := hh j hj
    have he' : n = ((63/j)*t)*j := by
      rw [he]
      calc
        63*t = ((63/j)*j)*t := by rw [Nat.div_mul_cancel hdj]
        _ = ((63/j)*t)*j := by ring
    have hq : n/j = (63/j)*t := by rw [he', Nat.mul_div_cancel _ hpj]
    rw [coeff_weight hL hpj, hq]
    push_cast
    ring
  rw [hs, ← Nat.cast_sum, ← Nat.cast_mul] at hz
  have hdiv : 100 ∣ t * (∑ j ∈ slots, (63/j)*coeff r j) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hfinal := (ht 100 (by decide) (by decide)).dvd_of_dvd_mul_left hdiv
  have check : ∀ r' : Fin 100, 10 ≤ r'.val → ¬ 100 ∣ ∑ j ∈ slots, (63/j)*coeff r'.val j := by decide
  exact check ⟨r,hr⟩ hrlo hfinal

/-- The coprime-to-ten tail outside the excluded rough-cofactor family. -/
def H1 : Prop := ∀ n : ℕ, 100<n → n.Coprime 10 → ¬ family n →
  ((∃ z : ℤ, S n = z) ↔ n=16450)

/-- The remaining tail with a factor of two or five. -/
def H2 : Prop := ∀ n : ℕ, 100<n → ¬ n.Coprime 10 →
  ((∃ z : ℤ, S n = z) ↔ n=16450)

theorem main : H1 → H2 → OMA.R_oeis_a276465_R1.H2 := by
  intro h1 h2 n hn _
  by_cases hc : n.Coprime 10
  · by_cases hf : family n
    · obtain ⟨t, he, ht⟩ := hf
      have hn' : n ≠ 16450 := by
        intro h
        have bad : (16450 : ℕ).Coprime 10 := h ▸ hc
        exact (by decide : ¬ (16450 : ℕ).Coprime 10) bad
      exact ⟨fun hi => (exclude_rough_cofactor hn he ht hi).elim, fun hi => (hn' hi).elim⟩
    · exact h1 n hn hc hf
  · exact h2 n hn hc

end OMA.R_oeis_a276465_R1_H2_R1
