-- Credit: @MBimrose
-- Formalizes the proof of R. Balasubramanian and K. Soundararajan, “On a conjecture of R. L. Graham,” Acta Arith. 75 (1996), 1–38, §§5–6; https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf
import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2

/-!
# Reduction of `Erdos402...H3.R2.H2` (weighted mass of the outer prime window)

The outer window `[2n-2G, 2n-G]` is cut at `2n-3G/2`.  On the left half the weight
`2n-p` is at least `3G/2`, on the right half it is at least `G`, so count lower bounds
of density `3/10` (i.e. `3*G ≤ 10*L*card`) on the two halves give
`mass ≥ (3/2)(3/10)G²/L + (3/10)G²/L = (3/4)G²/L`.

Only the two prime-counting inputs are external; the weighted-sum transfer is proved.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H2_R1

/-- Weighted-sum transfer from the two half-window prime-count bounds. -/
private lemma transfer (n : ℕ) (hn : 2220000600000 < n) :
  let L := Real.log (n:ℝ)
  let G : ℝ := if L < 50 then (n:ℝ)/(5*L^2) else if L < 2000 then (n:ℝ)/(30*L) else 40*(n:ℝ)/L^2
  let P := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-2*G ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*(n:ℝ)-G)
  let PL := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-2*G ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*(n:ℝ)-3*G/2)
  let PR := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-3*G/2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(n:ℝ)-G)
  (3*G ≤ 10*L*(PL.card:ℝ)) → (3*G ≤ 10*L*(PR.card:ℝ)) →
  (3/4:ℝ)*G^2/L ≤ ((∑ p ∈ P, (2*n-p) : ℕ) : ℝ) := by
  intro L G P PL PR hHypL hHypR
  -- basic positivity facts
  have hn1 : (1:ℝ) < (n:ℝ) := by
    have h : (1:ℕ) < n := by omega
    exact_mod_cast h
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hLpos : 0 < L := Real.log_pos hn1
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have h10L : (0:ℝ) < 10 * L := by linarith
  have hGpos : 0 < G := by
    show 0 < (if L < 50 then (n:ℝ) / (5 * L^2)
      else if L < 2000 then (n:ℝ) / (30 * L) else 40 * (n:ℝ) / L^2)
    split_ifs with h1 h2
    · have h5 : (0:ℝ) < 5 * L^2 := by nlinarith [sq_nonneg L]
      positivity
    · have h30 : (0:ℝ) < 30 * L := by linarith
      positivity
    · have hsq : (0:ℝ) < L^2 := by nlinarith [sq_nonneg L]
      positivity
  have hGnonneg : (0:ℝ) ≤ G := le_of_lt hGpos
  -- ordering facts about the two half-windows
  have hcutL : 2*(n:ℝ) - 3*G/2 ≤ 2*(n:ℝ) - G := by linarith
  have hlo : 2*(n:ℝ) - 2*G ≤ 2*(n:ℝ) - 3*G/2 := by linarith
  -- step 1: `P` splits into the left half `PL` and the right half `PR`
  have hPLeq : P.filter (fun p : ℕ => (p:ℝ) ≤ 2*(n:ℝ) - 3*G/2) = PL := by
    simp only [P, PL, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · rintro ⟨⟨hpr, hlo', hhi⟩, hhalf⟩
      exact ⟨hpr, hlo', hhalf⟩
    · rintro ⟨hpr, hlo', hhalf⟩
      exact ⟨⟨hpr, hlo', by linarith⟩, hhalf⟩
  have hPReq : P.filter (fun p : ℕ => ¬ ((p:ℝ) ≤ 2*(n:ℝ) - 3*G/2)) = PR := by
    simp only [P, PR, Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · rintro ⟨⟨hpr, hlo', hhi⟩, hgt⟩
      exact ⟨hpr, not_le.mp hgt, hhi⟩
    · rintro ⟨hpr, hgt, hhi⟩
      exact ⟨⟨hpr, by linarith, hhi⟩, not_le.mpr hgt⟩
  -- step 2: pointwise lower bounds on the weights in each half
  have hpointL : ∀ p ∈ PL, (3*G/2 : ℝ) ≤ ((2*n - p : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hmem, hpr, hlo', hhi⟩ := Finset.mem_filter.mp hp
    have hp2n : p ≤ 2*n := (Finset.mem_Ioc.mp hmem).2
    rw [Nat.cast_sub hp2n]
    push_cast
    linarith
  have hpointR : ∀ p ∈ PR, (G : ℝ) ≤ ((2*n - p : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hmem, hpr, hgt, hhi⟩ := Finset.mem_filter.mp hp
    have hp2n : p ≤ 2*n := (Finset.mem_Ioc.mp hmem).2
    rw [Nat.cast_sub hp2n]
    push_cast
    linarith
  -- step 3: bound each half-sum
  have hboundL : (3*G/2) * (PL.card : ℝ) ≤ ∑ p ∈ PL, ((2*n - p : ℕ) : ℝ) := by
    calc (3*G/2) * (PL.card : ℝ) = ∑ p ∈ PL, (3*G/2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ PL, ((2*n - p : ℕ) : ℝ) := Finset.sum_le_sum hpointL
  have hboundR : G * (PR.card : ℝ) ≤ ∑ p ∈ PR, ((2*n - p : ℕ) : ℝ) := by
    calc G * (PR.card : ℝ) = ∑ p ∈ PR, (G : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ PR, ((2*n - p : ℕ) : ℝ) := Finset.sum_le_sum hpointR
  -- split the full mass over `P`
  have hcast : ((∑ p ∈ P, (2*n-p) : ℕ) : ℝ) = ∑ p ∈ P, ((2*n - p : ℕ) : ℝ) := by
    push_cast
    rfl
  have hsplit : ∑ p ∈ P, ((2*n - p : ℕ) : ℝ)
      = ∑ p ∈ PL, ((2*n - p : ℕ) : ℝ) + ∑ p ∈ PR, ((2*n - p : ℕ) : ℝ) := by
    rw [← hPLeq, ← hPReq, ← Finset.sum_filter_add_sum_filter_not (s := P)
      (p := fun p : ℕ => (p:ℝ) ≤ 2*(n:ℝ) - 3*G/2)
      (f := fun p : ℕ => ((2*n - p : ℕ) : ℝ))]
  have hSge : (3*G/2) * (PL.card : ℝ) + G * (PR.card : ℝ)
      ≤ ∑ p ∈ P, ((2*n - p : ℕ) : ℝ) := by
    rw [hsplit]
    linarith
  -- step 4: turn the prime-count hypotheses into cardinality lower bounds
  have hcardL : 3*G/(10*L) ≤ (PL.card : ℝ) := by
    rw [div_le_iff₀ h10L]
    linarith
  have hcardR : 3*G/(10*L) ≤ (PR.card : ℝ) := by
    rw [div_le_iff₀ h10L]
    linarith
  have hA : (3*G/2) * (3*G/(10*L)) ≤ (3*G/2) * (PL.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcardL (by positivity)
  have hB : G * (3*G/(10*L)) ≤ G * (PR.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcardR hGnonneg
  have harith : (3/4:ℝ)*G^2/L = (3*G/2)*(3*G/(10*L)) + G*(3*G/(10*L)) := by
    field_simp
    ring
  rw [hcast]
  linarith

/-- Primes of the left half of the outer window, at density `3/10` of `G/L`. -/
def H1 : Prop := ∀ n : ℕ, 2220000600000 < n →
  let L := Real.log (n:ℝ)
  let G : ℝ := if L < 50 then (n:ℝ)/(5*L^2) else if L < 2000 then (n:ℝ)/(30*L) else 40*(n:ℝ)/L^2
  let R := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-2*G ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*(n:ℝ)-3*G/2)
  3*G ≤ 10*L*(R.card:ℝ)

/-- Primes of the right half of the outer window, at density `3/10` of `G/L`. -/
def H2 : Prop := ∀ n : ℕ, 2220000600000 < n →
  let L := Real.log (n:ℝ)
  let G : ℝ := if L < 50 then (n:ℝ)/(5*L^2) else if L < 2000 then (n:ℝ)/(30*L) else 40*(n:ℝ)/L^2
  let R := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-3*G/2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(n:ℝ)-G)
  3*G ≤ 10*L*(R.card:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 n hn
  exact transfer n hn (h1 n hn) (h2 n hn)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H2_R1
