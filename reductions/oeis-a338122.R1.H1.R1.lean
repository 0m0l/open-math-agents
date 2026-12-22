import OMAReductions.R_oeis_a338122_R1

-- Reduction of the finite-period check for the three equally spaced fans.
-- Credit: @gabrielmontufar
-- The carrier set merges coincident lines when n is even.
-- Source: https://oeis.org/A338122

namespace OMA.R_oeis_a338122_R1_H1_R1

open OMA.S_oeis_a338122

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem arithmetic : ∀ i : Fin 123, 3 ≤ i.val →
    let n := i.val
    let m := n / 2
    let b : ℕ := 3 * n - (if n % 12 = 0 then 6 else 0)
    let p : ℕ :=
      if n % 2 = 1 then
        if n % 3 = 0 then 3 * m ^ 2
        else 3 * (m * (m + 1) + (if n % 12 = 5 ∨ n % 12 = 7 then 1 else 0))
      else if m % 3 ≠ 0 then 3 * m ^ 2
      else if m % 2 = 1 then 3 * m * (m - 1)
      else 3 * (m - 2) ^ 2
    let s : ℕ :=
      if n % 2 = 1 then 3 * ((2 * n + 2) / 3 - 7 * n / 12 - 1)
      else
        (3 * (m - (if m % 3 = 0 then 1 else 0) - (if m % 6 = 0 then 2 else 0)) - 2)
        + (if m % 3 = 0 then m - 3 - (if m % 2 = 0 then 3 else 0) else 0)
        + (if m % 2 = 0 then
            3 * (m - 2 - (if m % 4 = 0 then 2 else 0) - (if m % 6 = 0 then 4 else 0))
          else 0)
        + (if m % 30 = 0 then 48 else 0)
    let lin (r : ℕ) : ℤ := match r % 12 with
      | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11
    let offset (r : ℕ) : ℤ := match r % 12 with
      | 0 => if r = 0 then 0 else if r = 60 then -24 else if r % 24 = 0 then 192 else 168
      | 1 => -10 | 3 => -2 | 4 | 8 => if r % 24 = 4 ∨ r % 24 = 20 then 24 else 48
      | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0
    2 * (9 * (n : ℤ) + 3 * (b : ℤ) + 3 * ((2 * p : ℕ) : ℤ) - ((6 * s : ℕ) : ℤ) - 12) =
      3 * (3 * (n : ℤ) ^ 2 + lin (n % 120) * n + offset (n % 120)) := by
  decide +kernel

/-- Planar incidence identity. The two incidence counts are ordered, so
their weights in the scaled identity are three and one. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 122 → ∀ C : Set (Set ℂ),
    C = Set.range (fun ij : Fin 3 × Fin n =>
      {z : ℂ | ∃ t : ℝ, (n % 2 = 0 ∨ 0 ≤ t) ∧
        z = rootPoint 3 ij.1.val +
          (t : ℂ) * (rootPoint 3 ij.1.val * rootPoint n ij.2.val)}) →
    let p :=
      Nat.card {p : Set ℂ × Set ℂ // p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧
        ∃ z : ℂ, z ∈ p.1 ∧ z ∈ p.2 ∧ ∀ i : Fin 3, z ≠ rootPoint 3 i.val}
    let s :=
      Nat.card {p : Set ℂ × Set ℂ × Set ℂ //
        p.1 ∈ C ∧ p.2.1 ∈ C ∧ p.2.2 ∈ C ∧
        p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
        ∃ z : ℂ, z ∈ p.1 ∧ z ∈ p.2.1 ∧ z ∈ p.2.2 ∧
          ∀ i : Fin 3, z ≠ rootPoint 3 i.val}
    let b : ℕ := (if n % 2 = 0 then 2 else 1) * Nat.card ↥C
    (6 : ℤ) * regionCount n = 9 * (n : ℤ) + 3 * (b : ℤ) + 3 * (p : ℤ) - (s : ℤ) - 12

/-- Counts of unbounded ends and ordered incidences of two distinct carriers. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 122 → ∀ C : Set (Set ℂ),
    C = Set.range (fun ij : Fin 3 × Fin n =>
      {z : ℂ | ∃ t : ℝ, (n % 2 = 0 ∨ 0 ≤ t) ∧
        z = rootPoint 3 ij.1.val +
          (t : ℂ) * (rootPoint 3 ij.1.val * rootPoint n ij.2.val)}) →
    let m := n / 2
    let p : ℕ :=
      if n % 2 = 1 then
        if n % 3 = 0 then 3 * m ^ 2
        else 3 * (m * (m + 1) + (if n % 12 = 5 ∨ n % 12 = 7 then 1 else 0))
      else if m % 3 ≠ 0 then 3 * m ^ 2
      else if m % 2 = 1 then 3 * m * (m - 1)
      else 3 * (m - 2) ^ 2
    ((if n % 2 = 0 then 2 else 1) * Nat.card ↥C) = 3 * n - (if n % 12 = 0 then 6 else 0) ∧
      (Nat.card {p : Set ℂ × Set ℂ // p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧
        ∃ z : ℂ, z ∈ p.1 ∧ z ∈ p.2 ∧ ∀ i : Fin 3, z ≠ rootPoint 3 i.val}) = 2 * p

/-- Count of ordered incidences of three distinct carriers away from the centres. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 122 → ∀ C : Set (Set ℂ),
    C = Set.range (fun ij : Fin 3 × Fin n =>
      {z : ℂ | ∃ t : ℝ, (n % 2 = 0 ∨ 0 ≤ t) ∧
        z = rootPoint 3 ij.1.val +
          (t : ℂ) * (rootPoint 3 ij.1.val * rootPoint n ij.2.val)}) →
    let m := n / 2
    let s : ℕ :=
      if n % 2 = 1 then 3 * ((2 * n + 2) / 3 - 7 * n / 12 - 1)
      else
        (3 * (m - (if m % 3 = 0 then 1 else 0) - (if m % 6 = 0 then 2 else 0)) - 2)
        + (if m % 3 = 0 then m - 3 - (if m % 2 = 0 then 3 else 0) else 0)
        + (if m % 2 = 0 then
            3 * (m - 2 - (if m % 4 = 0 then 2 else 0) - (if m % 6 = 0 then 4 else 0))
          else 0)
        + (if m % 30 = 0 then 48 else 0)
    (Nat.card {p : Set ℂ × Set ℂ × Set ℂ //
      p.1 ∈ C ∧ p.2.1 ∈ C ∧ p.2.2 ∈ C ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      ∃ z : ℂ, z ∈ p.1 ∧ z ∈ p.2.1 ∧ z ∈ p.2.2 ∧
        ∀ i : Fin 3, z ≠ rootPoint 3 i.val}) = 6 * s

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338122_R1.H1 := by
  intro geometry pairs triples
  unfold OMA.R_oeis_a338122_R1.H1
  dsimp only
  intro n hn hu
  let C : Set (Set ℂ) := Set.range (fun ij : Fin 3 × Fin n =>
      {z : ℂ | ∃ t : ℝ, (n % 2 = 0 ∨ 0 ≤ t) ∧
        z = rootPoint 3 ij.1.val +
          (t : ℂ) * (rootPoint 3 ij.1.val * rootPoint n ij.2.val)})
  have g := geometry n hn hu C rfl
  have p := pairs n hn hu C rfl
  have t := triples n hn hu C rfl
  dsimp only at g p t
  rw [p.1, p.2, t] at g
  have a := arithmetic ⟨n, Nat.lt_succ_of_le hu⟩ hn
  dsimp only at a
  have total := (congrArg (fun x : ℤ => 2 * x) g).trans a
  rw [show (2 : ℤ) * (6 * regionCount n) = 3 * (4 * regionCount n) by ring] at total
  have four := mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) total
  have sectors := OMA.R_oeis_a338122_R1.regions_by_sectors.1 n (by omega)
  dsimp only at sectors
  rw [sectors, mul_add, ← mul_assoc] at four
  exact four

end OMA.R_oeis_a338122_R1_H1_R1
