import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/Erdos686.erdos_686.variants.square.R1.H2.R1.H2.R1.H2.R1.H1

/-!
For `p ≥ 11` prime and length `k ≥ 3`, a block quotient of `p^2`
requires `p ≤ n`. If `k ≤ p`, the numerator has at most one multiple
of `p`, so one factor is divisible by `p^2`. When `n < p`, each factor
ratio is then at least `(p-1)/2`, whose cube exceeds `p^2`. For `k > p`
and `n < p`, disjointness makes every ratio at least `3/2`, and
`(3/2)^(p+1)` exceeds `p^2`. The prime `3` has an explicit length-three
witness, leaving `2,5,7` as the small roots.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1

private theorem block_positive (n k : ℕ) : 0 < ∏ i ∈ Finset.Icc 1 k, (n+i) := by
  apply Finset.prod_pos
  intro i hi
  have hlo := (Finset.mem_Icc.mp hi).1
  omega

private theorem scaled_block (c n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, c*(n+i)) = c^k * (∏ i ∈ Finset.Icc 1 k, (n+i)) := by
  rw [Finset.prod_mul_distrib]
  simp

private theorem prime_dvd_some_factor {p : ℕ} (hp : p.Prime) (m : ℕ) (s : Finset ℕ) :
    p ∣ (∏ i ∈ s, (m+i)) → ∃ i ∈ s, p ∣ m+i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, hp.dvd_mul]
    rintro (h | h)
    · exact ⟨j, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, h⟩

private theorem square_dvd_one_factor {p k m : ℕ} (hp : p.Prime) (hk : k ≤ p)
    (hdiv : p^2 ∣ ∏ i ∈ Finset.Icc 1 k, (m+i)) :
    ∃ i ∈ Finset.Icc 1 k, p^2 ∣ m+i := by
  have hp₂ : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right p p
  obtain ⟨i, hi, hdi⟩ := prime_dvd_some_factor hp m _ (hp₂.trans hdiv)
  have hiBounds := Finset.mem_Icc.mp hi
  have hnot (j : ℕ) (hj : j ∈ (Finset.Icc 1 k).erase i) : ¬ p ∣ m+j := by
    intro hdj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    have hjBounds := Finset.mem_Icc.mp hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := Nat.le_of_dvd (by omega : 0 < (m+i)-(m+j)) (Nat.dvd_sub hdi hdj)
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < (m+j)-(m+i)) (Nat.dvd_sub hdj hdi)
      omega
  have hnotProd : ¬ p ∣ ∏ j ∈ (Finset.Icc 1 k).erase i, (m+j) := by
    intro hd
    obtain ⟨j, hj, hjd⟩ := prime_dvd_some_factor hp m _ hd
    exact hnot j hj hjd
  have hc := (hp.coprime_iff_not_dvd.mpr hnotProd).pow_left 2
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k) (fun j => m+j) hi] at hdiv
  exact ⟨i, hi, hc.dvd_of_dvd_mul_right hdiv⟩

private theorem geometric_bound (p : ℕ) (hp : 11 ≤ p) : p^2 * 2^(p+1) < 3^(p+1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction d with
  | zero => norm_num
  | succ d ih =>
    let b := 11+d
    have hb : 11 ≤ b := by dsimp only [b]; omega
    have hmul := Nat.mul_le_mul_right b hb
    have hstep : 2*(b+1)^2 ≤ 3*b^2 := by nlinarith
    have hprev : b^2 * 2^(b+1) < 3^(b+1) := ih
    change (b+1)^2 * 2^((b+1)+1) < 3^((b+1)+1)
    calc
      _ = (2*(b+1)^2)*2^(b+1) := by rw [pow_succ 2 (b+1)]; ring
      _ ≤ (3*b^2)*2^(b+1) := Nat.mul_le_mul_right _ hstep
      _ = 3*(b^2*2^(b+1)) := by ring
      _ < 3*3^(b+1) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
      _ = _ := by rw [pow_succ 3 (b+1)]; ring

private theorem larger_geometric_bound {p k : ℕ} (hp : 11 ≤ p) (hk : p < k) :
    p^2*2^k < 3^k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : p+1 ≤ k)
  calc
    _ = (p^2*2^(p+1))*2^d := by rw [hd, pow_add]; ring
    _ < 3^(p+1)*2^d := Nat.mul_lt_mul_of_pos_right (geometric_bound p hp) (by positivity)
    _ ≤ 3^(p+1)*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by
      rw [hd]
      exact (pow_add (3 : ℕ) (p+1) d).symm

private theorem start_ge_prime {p k n m : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p)
    (hk : 3 ≤ k) (hm : n+k ≤ m)
    (heq : ((p^2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m+i) : ℕ) : ℚ) /
      ((∏ i ∈ Finset.Icc 1 k, (n+i) : ℕ) : ℚ)) : p ≤ n := by
  by_contra! hn
  let D := ∏ i ∈ Finset.Icc 1 k, (n+i)
  let N := ∏ i ∈ Finset.Icc 1 k, (m+i)
  have hD : 0 < D := block_positive n k
  have hcast : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hprod : p^2*D = N := by exact_mod_cast (eq_div_iff hcast).mp heq
  by_cases hshort : k ≤ p
  · have hdiv : p^2 ∣ N := ⟨D, hprod.symm⟩
    obtain ⟨j, hj, hd⟩ := square_dvd_one_factor hp hshort hdiv
    have hjBounds := Finset.mem_Icc.mp hj
    have hmax := Nat.le_of_dvd (by omega : 0 < m+j) hd
    let r := p/2
    have hp₂ := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
    have hrp : p = 2*r+1 := by dsimp only [r]; omega
    have hr : 5 ≤ r := by omega
    have hr₂ : 5*r ≤ r^2 := by simpa only [pow_two] using Nat.mul_le_mul_right r hr
    have hr₃ : 5*r^2 ≤ r^3 := by
      calc
        _ ≤ r*r^2 := Nat.mul_le_mul_right (r^2) hr
        _ = _ := by ring
    have hroot : p^2 < r^3 := by rw [hrp]; nlinarith
    have hmul : r*(2*p)+p = p^2 := by
      calc
        _ = (2*r+1)*p := by ring
        _ = _ := by rw [← hrp, pow_two]
    have hb : r^k*D ≤ N := by
      dsimp only [D, N]
      rw [← scaled_block]
      refine Finset.prod_le_prod' fun i hi => ?_
      have hiBounds := Finset.mem_Icc.mp hi
      have hscale := Nat.mul_le_mul_left r (by omega : n+i ≤ 2*p)
      omega
    rw [← hprod] at hb
    have hpower : p^2 < r^k := hroot.trans_le (Nat.pow_le_pow_right (by omega : 0 < r) hk)
    exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_right hpower hD)
  · have hk' : p < k := by omega
    have hb : 3^k*D ≤ 2^k*N := by
      dsimp only [D, N]
      rw [← scaled_block, ← scaled_block]
      refine Finset.prod_le_prod' fun i hi => ?_
      have hiBounds := Finset.mem_Icc.mp hi
      omega
    rw [← hprod, show 2^k*(p^2*D) = (p^2*2^k)*D by ring] at hb
    exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_right (larger_geometric_bound hp₁₁ hk') hD)

private theorem large_root_witness_iff {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) :
    (∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) ↔
    (∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ p ≤ n ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))) := by
  constructor
  · rintro ⟨k, hk, n, m, hm, h₄, heq⟩
    exact ⟨k, hk, n, m, hm, h₄, start_ge_prime hp hp₁₁ hk hm heq, heq⟩
  · rintro ⟨k, hk, n, m, hm, h₄, _, heq⟩
    exact ⟨k, hk, n, m, hm, h₄, heq⟩

/-- The remaining small prime roots are `2,5,7`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p < 11 → p ≠ 3 →
    (¬ ∃ s : ℕ, p^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, p^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, p^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

/-- For prime roots at least `11`, the lower block can start at `n ≥ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    (¬ ∃ s : ℕ, p^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, p^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, p^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ p ≤ n ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hp heven hodd hpell
  by_cases h₃ : p = 3
  · subst p
    refine ⟨3, by decide, 11, 25, by decide, by decide, ?_⟩
    have hs : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
    norm_num [hs, Finset.prod_insert]
  · by_cases h₁₁ : 11 ≤ p
    · exact (large_root_witness_iff hp h₁₁).mpr (h2 p hp h₁₁ heven hodd hpell)
    · exact h1 p hp (by omega) h₃ heven hodd hpell

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1
