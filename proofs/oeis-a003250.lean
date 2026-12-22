import OMAStatements.S_oeis_a003250
open OMA.S_oeis_a003250 Real goldenRatio
theorem OMA.solution : type_of% @OMA.S_oeis_a003250.main := by
  have q := goldenRatio_sq
  have := one_lt_goldenRatio
  have := goldenRatio_lt_two
  have hB (j : ℕ) : (B j : ℤ) = j + ⌊j * φ⌋ := by
    rw [B,Int.natCast_floor_eq_floor (by positivity),← Int.floor_natCast_add]
    congr 1;linear_combination j * q
  have hC (j : ℕ) : (C j : ℤ) = 2 * j + ⌊j * φ⌋ := by
    rw [C,Int.natCast_floor_eq_floor (by positivity),← Int.floor_intCast_add (2 * j)]
    congr 1;push_cast [goldenRatio];ring
  have i : B.Injective := StrictMono.injective fun x y h => by
    have := hB x;have := hB y
    have := Int.floor_le_floor (a := x * φ) (b := y * φ) (by gcongr);omega
  intro n _
  have K m (h : B m = C (s n)) : (∃! m,B m = C (s n)) ∧ (a n : ℤ) = m :=
    ⟨⟨m,h,fun x e => i (e.trans h.symm)⟩,
      congrArg Nat.cast (i ((Nat.sInf_mem (s := {m | B m = C (s n)}) ⟨m,h⟩).trans h.symm))⟩
  by_cases hP : s n = 0
  · simpa [hP] using K 0 (by simp [B,C,hP])
  set k := s n
  obtain ⟨-,hk⟩ : P k := Nat.nth_mem_of_ne_zero hP
  have u := Int.floor_le (k * φ)
  have := Int.lt_floor_add_one (k * φ)
  set F := ⌊k * φ⌋
  have e : (C k : ℝ) = 2 * k + F := by exact_mod_cast hC k
  have : k * φ ^ 2 = k * φ + k := by rw [q];ring
  have : F * φ ^ 2 = F * φ + F := by rw [q];ring
  have f : ⌊(B k : ℝ) * φ⌋ = 2 * F + k := by
    rw [show (B k : ℝ) = k + F by exact_mod_cast hB k,Int.floor_eq_iff];push_cast
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 u) (by linarith : (0:ℝ) ≤ 2 - φ),
      mul_pos (by linarith : 0 < (F:ℝ) + 1 - k * φ) (by linarith : (0:ℝ) < 2 - φ)]
  have b := Int.floor_le ((C k : ℝ) * φ)
  have := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast [hC,hB (C k),f,hB] at this
  have h : (3 * F + k + 1 : ℝ) ≤ (2 * k + F) * φ := by
    rw [← e];exact_mod_cast (by omega : ⌊(C k : ℝ) * φ⌋ = 3 * F + k + 1) ▸ b
  have hm : ⌊(3 - φ) * k⌋ = 3 * k - F - 1 := by
    rw [Int.floor_eq_iff];push_cast
    constructor <;> nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3 - φ) (by linarith : (0:ℝ) ≤ φ + 1)]
  obtain ⟨m,g⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (by nlinarith : (0:ℝ) ≤ (3 - φ) * k))
  rw [g] at hm ⊢
  refine K m ?_
  have : ⌊(m : ℝ) * φ⌋ = 2 * F - k + 1 := by
    rw [show (m : ℝ) = 3 * k - F - 1 by exact_mod_cast hm,Int.floor_eq_iff];push_cast
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ φ + 1)]
  have := hB m;have := hC k;omega
