import OMAReductions.R_oeis_a000166_R1_H3_R4_H3_R2

-- Step oeis-a000166.R1.H3.R4.H3.R2.H1: hypothesis H1 of reduction oeis-a000166.R1.H3.R4.H3.R2
-- H1 := ∀ p : ℕ, p.Prime → p ≤ 262144 →     ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11
--
-- Proof: (-1)^(p-1) D(p-1) ≡ 0! + 1! + ⋯ + (p-1)! (mod p) from D(n+1) = (n+1) D(n) - (-1)^n,
-- and j! ≡ 0 (mod p) for j ≥ p, so every exceptional prime p ≤ 2^18 divides
-- gcd(∑_{j<2^18} j! - 1, (2^18)!), which a kernel product tree evaluates to 99 = 3^2 * 11.

namespace OMA_A166_H1

/-- Combine the data of two adjacent intervals `[a,b)`, `[b,c)`:
`(∏ (i+1), ∑_j ∏_{i<j} (i+1))`. -/
def comb (x y : ℕ × ℕ) : ℕ × ℕ :=
  match x, y with
  | (A1, B1), (A2, B2) => (A1 * A2, B1 + A1 * B2)

/-- Product tree over the interval `[a, a + 2^d)`. -/
def abT (d : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun a => (a + 1, 1))
    (fun d ih a => comb (ih a) (ih (a + 2 ^ d))) d

theorem abT_spec (d a : ℕ) : abT d a =
    (∏ i ∈ Finset.Ico a (a + 2 ^ d), (i + 1),
     ∑ j ∈ Finset.Ico a (a + 2 ^ d), ∏ i ∈ Finset.Ico a j, (i + 1)) := by
  induction d generalizing a with
  | zero => simp [abT]
  | succ d ih =>
    have h1 : abT (d+1) a = comb (abT d a) (abT d (a + 2^d)) := rfl
    rw [h1, ih, ih]
    simp only [comb]
    have hm : a ≤ a + 2^d := Nat.le_add_right _ _
    have hm2 : a + 2^d ≤ a + 2^(d+1) := by rw [pow_succ]; omega
    have he : a + 2^d + 2^d = a + 2^(d+1) := by rw [pow_succ]; omega
    rw [he]
    congr 1
    · exact Finset.prod_Ico_consecutive _ hm hm2
    · rw [← Finset.sum_Ico_consecutive _ hm hm2, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.prod_Ico_consecutive _ hm hj.1

theorem fact_prod (j : ℕ) : ∏ i ∈ Finset.Ico 0 j, (i + 1) = j.factorial := by
  rw [← Finset.range_eq_Ico]; exact Finset.prod_range_add_one_eq_factorial j

def leafE (a : ℕ) : ℕ × ℕ := ((a+1)*(a+2)*(a+3)*(a+4)*(a+5)*(a+6)*(a+7)*(a+8)*(a+9)*(a+10)*(a+11)*(a+12)*(a+13)*(a+14)*(a+15)*(a+16), (1 + (a+1) * (1 + (a+2) * (1 + (a+3) * (1 + (a+4) * (1 + (a+5) * (1 + (a+6) * (1 + (a+7) * (1 + (a+8) * (1 + (a+9) * (1 + (a+10) * (1 + (a+11) * (1 + (a+12) * (1 + (a+13) * (1 + (a+14) * (1 + (a+15)))))))))))))))))
def abT' (d : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) leafE
    (fun d ih a => comb (ih a) (ih (a + 16 * 2 ^ d))) d

theorem abT_zero (a : ℕ) : abT 0 a = (a + 1, 1) := rfl

theorem abT_succ (d a : ℕ) : abT (d + 1) a = comb (abT d a) (abT d (a + 2 ^ d)) := rfl

theorem comb_mk (x1 y1 x2 y2 : ℕ) : comb (x1, y1) (x2, y2) = (x1 * x2, y1 + x1 * y2) := rfl

theorem leaf_eq (a : ℕ) : leafE a = abT 4 a := by
  rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl]
  simp only [abT_succ, abT_zero, comb_mk]
  simp only [leafE, Prod.mk.injEq]
  constructor <;> ring

theorem abT'_eq (d a : ℕ) : abT' d a = abT (d + 4) a := by
  induction d generalizing a with
  | zero => exact leaf_eq a
  | succ d ih =>
    have h1 : abT' (d+1) a = comb (abT' d a) (abT' d (a + 16 * 2^d)) := rfl
    have h2 : abT (d+1+4) a = comb (abT (d+4) a) (abT (d+4) (a + 2^(d+4))) := rfl
    have h3 : 2^(d+4) = 16 * 2^d := by rw [pow_add]; ring
    rw [h1, h2, ih, ih, h3]

-- The kernel computation: `gcd(∑_{j<2^18} j! - 1, (2^18)!) = 99 = 3^2 * 11`
-- (product tree of depth 14 over blocks of 16 consecutive factors).
set_option maxRecDepth 100000 in
theorem key_raw : Nat.gcd ((abT' 14 0).2 - 1) (abT' 14 0).1 = 99 := by decide +kernel

theorem key_gen (d g : ℕ) (h : Nat.gcd ((abT d 0).2 - 1) (abT d 0).1 = g) :
    Nat.gcd ((∑ j ∈ Finset.range (2 ^ d), j.factorial) - 1) (2 ^ d).factorial = g := by
  rw [abT_spec] at h
  have hA : ∏ i ∈ Finset.Ico 0 (0 + 2 ^ d), (i + 1) = (2 ^ d).factorial := by
    rw [zero_add]; exact fact_prod _
  have hB : ∑ j ∈ Finset.Ico 0 (0 + 2 ^ d), ∏ i ∈ Finset.Ico 0 j, (i + 1) =
      ∑ j ∈ Finset.range (2 ^ d), j.factorial := by
    rw [zero_add, ← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl (fun j _ => fact_prod j)
  rw [hA, hB] at h
  exact h

theorem key_gen' (d g : ℕ) (h : Nat.gcd ((abT' d 0).2 - 1) (abT' d 0).1 = g) :
    Nat.gcd ((∑ j ∈ Finset.range (2 ^ (d + 4)), j.factorial) - 1) (2 ^ (d + 4)).factorial = g := by
  rw [abT'_eq] at h
  exact key_gen (d + 4) g h

theorem e_succ (n : ℕ) : (-1:ℤ)^(n+1) * (numDerangements (n+1) : ℤ) =
    -((n:ℤ)+1) * ((-1:ℤ)^n * numDerangements n) + 1 := by
  rw [numDerangements_succ, pow_succ]
  have h : ((-1:ℤ)^n)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination h

theorem claim (p : ℕ) (k : ℕ) (hk : k ≤ p - 1) :
    ((((-1:ℤ)^(p-1) * numDerangements (p-1) : ℤ)) : ZMod p) =
      ∑ j ∈ Finset.range k, (j.factorial : ZMod p) +
        (k.factorial : ZMod p) * ((((-1:ℤ)^(p-1-k) * numDerangements (p-1-k) : ℤ)) : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, p - 1 - k = m + 1 := ⟨p - 1 - (k+1), by omega⟩
    have hm' : p - 1 - (k+1) = m := by omega
    rw [hm, hm', e_succ]
    have hz : ((m:ZMod p) + 1) + ((k:ZMod p) + 1) = 0 := by
      have h0 : (m + 1 + (k + 1) : ℕ) = p := by omega
      have : ((m:ZMod p) + 1) + ((k:ZMod p) + 1) = ((m + 1 + (k + 1) : ℕ) : ZMod p) := by
        push_cast; ring
      rw [this, h0, ZMod.natCast_self]
    generalize ((-1:ℤ)^m * (numDerangements m : ℤ)) = Y
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    push_cast
    linear_combination (-((k.factorial : ZMod p) * (Y : ZMod p))) * hz

/-- `(-1)^(p-1) D(p-1) ≡ 0! + 1! + ⋯ + (p-1)! (mod p)`. -/
theorem left_fact (p : ℕ) (hp : 0 < p) :
    ((((-1:ℤ)^(p-1) * numDerangements (p-1) : ℤ)) : ZMod p) =
      ∑ j ∈ Finset.range p, (j.factorial : ZMod p) := by
  have h := claim p (p - 1) le_rfl
  rw [Nat.sub_self] at h
  have e0 : ((((-1:ℤ)^0 * numDerangements 0 : ℤ)) : ZMod p) = 1 := by simp
  rw [e0, mul_one] at h
  rw [h]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ (fun j => (j.factorial : ZMod (q+1))) q]
  simp

theorem main_gen (N : ℕ)
    (key : Nat.gcd ((∑ j ∈ Finset.range N, j.factorial) - 1) N.factorial = 99) :
    ∀ p : ℕ, p.Prime → p ≤ N →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] →
      p = 3 ∨ p = 11 := by
  intro p hp hle hcong
  have hp0 : 0 < p := hp.pos
  have h1 : ((((-1:ℤ)^(p-1) * numDerangements (p-1) : ℤ)) : ZMod p) = ((1 : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcong
  rw [left_fact p hp0, Int.cast_one] at h1
  have hN : p ≤ N := hle
  have hL : ((∑ j ∈ Finset.range N, j.factorial : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have hz : ∑ j ∈ Finset.Ico p N, (j.factorial : ZMod p) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp0 hj.1)
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, h1, hz, add_zero, Nat.cast_one]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hL
  have hpos : 1 ≤ ∑ j ∈ Finset.range N, j.factorial :=
    Finset.sum_pos (fun j _ => Nat.factorial_pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hd1 : p ∣ (∑ j ∈ Finset.range N, j.factorial) - 1 :=
    (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  have hd2 : p ∣ N.factorial := Nat.dvd_factorial hp0 hN
  have hd := Nat.dvd_gcd hd1 hd2
  rw [key] at hd
  have h99 : (99 : ℕ) = 3 * 3 * 11 := by norm_num
  rw [h99] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h <;>
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)

theorem main_H1 : ∀ p : ℕ, p.Prime → p ≤ 262144 →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)] →
      p = 3 ∨ p = 11 := by
  intro p hp hle
  have h2 : (262144 : ℕ) = 2 ^ (14 + 4) := by norm_num
  rw [h2] at hle
  exact main_gen (2 ^ (14 + 4)) (key_gen' 14 99 key_raw) p hp hle

end OMA_A166_H1

theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R4_H3_R2.H1 :=
  OMA_A166_H1.main_H1
