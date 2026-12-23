import OMAReductions.R_arxiv_2005_01272_R2

namespace OMA.R_arxiv_2005_01272_R2_H1_R1

open OMA.S_arxiv_2005_01272 PowerSeries Finset

def H1 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, d ^ r : ℚ)
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  let M : ℕ → PowerSeries ℚ := fun a =>
    if a = 0 then P else mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)
  let N : ℕ → PowerSeries ℚ := fun a => mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)
  D P = S 1 * P ∧
  (12 : ℚ) • D E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • D E4 = E2 * E4 - E6 ∧ (2 : ℚ) • D E6 = E2 * E6 - E4 ^ 2 ∧
  1 + (480 : ℚ) • S 7 = E4 ^ 2 ∧ 1 - (264 : ℚ) • S 9 = E4 * E6 ∧
  (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • S 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 ∧
  1 - (24 : ℚ) • S 13 = E4 ^ 2 * E6 ∧
  P ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • X ∧
  (∀ a, 1 ≤ a → M a = (2 : ℚ) • ∑ j ∈ Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (S (2 * j - 1) * M (a - j))) ∧
  (∀ a, 1 ≤ a → P ^ 2 * ((((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a +
      ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) +
      ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1)) =
    ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
      (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
        (M i * M j * M (a - i - j)))

def H2 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, d ^ r : ℚ)
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  let M : ℕ → PowerSeries ℚ := fun a =>
    if a = 0 then P else mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)
  (D P = S 1 * P ∧
   (12 : ℚ) • D E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • D E4 = E2 * E4 - E6 ∧ (2 : ℚ) • D E6 = E2 * E6 - E4 ^ 2 ∧
   1 + (480 : ℚ) • S 7 = E4 ^ 2 ∧
   P ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • X ∧
   (∀ a, 1 ≤ a → M a = (2 : ℚ) • ∑ j ∈ Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (S (2 * j - 1) * M (a - j)))) →
  ∀ n : ℕ,
    (∀ i ∈ ({0, 2, 5, 6} : Finset ℕ),
      Mω 1 7 (7 * n + i) - Mω 6 7 (7 * n + i) + 2 * Mω 3 7 (7 * n + i) - 2 * Mω 4 7 (7 * n + i) ≡ 0 [ZMOD 7]) ∧
    (∀ i ∈ ({0, 1, 4, 5} : Finset ℕ),
      Mω 2 7 (7 * n + i) - Mω 5 7 (7 * n + i) - 3 * Mω 3 7 (7 * n + i) + 3 * Mω 4 7 (7 * n + i) ≡ 0 [ZMOD 7])

def H3 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, d ^ r : ℚ)
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  let M : ℕ → PowerSeries ℚ := fun a =>
    if a = 0 then P else mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)
  let N : ℕ → PowerSeries ℚ := fun a => mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)
  let t : ℕ → ℕ → ℤ := fun m k => NT m 11 k - NT (11 - m) 11 k
  (D P = S 1 * P ∧
   (12 : ℚ) • D E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • D E4 = E2 * E4 - E6 ∧ (2 : ℚ) • D E6 = E2 * E6 - E4 ^ 2 ∧
   1 + (480 : ℚ) • S 7 = E4 ^ 2 ∧ 1 - (264 : ℚ) • S 9 = E4 * E6 ∧
   (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • S 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 ∧
   P ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • X ∧
   (∀ a, 1 ≤ a → M a = (2 : ℚ) • ∑ j ∈ Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (S (2 * j - 1) * M (a - j))) ∧
   (∀ a, 1 ≤ a → P ^ 2 * ((((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a +
       ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) +
       ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1)) =
     ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
       (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
         (M i * M j * M (a - i - j)))) →
  ∀ n : ℕ,
    (t 1 (11 * n + 6) + 3 * t 2 (11 * n + 6) - 4 * t 3 (11 * n + 6) + 3 * t 4 (11 * n + 6) + 3 * t 5 (11 * n + 6) ≡ 0 [ZMOD 11]) ∧
    (t 1 (11 * n + 1) - 3 * t 2 (11 * n + 1) + 5 * t 3 (11 * n + 1) - 2 * t 4 (11 * n + 1) + 4 * t 5 (11 * n + 1) ≡ 0 [ZMOD 11])

def H4 : Prop :=
  let S : ℕ → PowerSeries ℚ := fun r => mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, d ^ r : ℚ)
  let E2 := 1 - (24 : ℚ) • S 1
  let E4 := 1 + (240 : ℚ) • S 3
  let E6 := 1 - (504 : ℚ) • S 5
  let P : PowerSeries ℚ := mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
  let D : PowerSeries ℚ → PowerSeries ℚ := fun f => mk fun n => (n : ℚ) * coeff n f
  let M : ℕ → PowerSeries ℚ := fun a =>
    if a = 0 then P else mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)
  let N : ℕ → PowerSeries ℚ := fun a => mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)
  let t : ℕ → ℕ → ℤ := fun m k => NT m 13 k - NT (13 - m) 13 k
  (D P = S 1 * P ∧
   (12 : ℚ) • D E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • D E4 = E2 * E4 - E6 ∧ (2 : ℚ) • D E6 = E2 * E6 - E4 ^ 2 ∧
   1 + (480 : ℚ) • S 7 = E4 ^ 2 ∧ 1 - (264 : ℚ) • S 9 = E4 * E6 ∧
   (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • S 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 ∧
   1 - (24 : ℚ) • S 13 = E4 ^ 2 * E6 ∧
   P ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • X ∧
   (∀ a, 1 ≤ a → M a = (2 : ℚ) • ∑ j ∈ Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (S (2 * j - 1) * M (a - j))) ∧
   (∀ a, 1 ≤ a → P ^ 2 * ((((a - 1) * (2 * a - 1) : ℕ) : ℚ) • N a +
       ∑ k ∈ Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • D (N (a - k)) +
       ∑ k ∈ Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • N (a - k + 1)) =
     ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1 - i),
       (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
         (M i * M j * M (a - i - j)))) →
  ∀ n : ℕ,
    (t 1 (13 * n + 1) + t 2 (13 * n + 1) + 6 * t 3 (13 * n + 1) + 3 * t 6 (13 * n + 1) ≡ 0 [ZMOD 13]) ∧
    (t 1 (13 * n + 3) + 3 * t 3 (13 * n + 3) - 4 * t 4 (13 * n + 3) + t 5 (13 * n + 3) - 2 * t 6 (13 * n + 3) ≡ 0 [ZMOD 13])

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2005_01272_R2.H1 := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨hDP, hE2, hE4, hE6, hE8, hE10, hE12, hE14, hDel, hM, hN⟩
  have h7 := h2 ⟨hDP, hE2, hE4, hE6, hE8, hDel, hM⟩
  have h11 := h3 ⟨hDP, hE2, hE4, hE6, hE8, hE10, hE12, hDel, hM, hN⟩
  have h13 := h4 ⟨hDP, hE2, hE4, hE6, hE8, hE10, hE12, hE14, hDel, hM, hN⟩
  intro n
  refine ⟨?_, ?_, ?_, ?_, (h7 n).1, (h7 n).2⟩
  · have h := (h11 n).1; dsimp only at h; convert h using 1; ring
  · have h := (h11 n).2; dsimp only at h; convert h using 1; ring
  · have h := (h13 n).1; dsimp only at h; convert h using 1; ring
  · have h := (h13 n).2; dsimp only at h; convert h using 1; ring

end OMA.R_arxiv_2005_01272_R2_H1_R1
