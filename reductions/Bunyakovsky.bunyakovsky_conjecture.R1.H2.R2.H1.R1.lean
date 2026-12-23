import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2
import Mathlib

/-!
Sift at the cube root of each value. The complementary sum can be studied
by extracting the least prime factor, independently of the unrestricted
parity sum. A common scale below the expected prime count suffices.
-/
namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
    ∀ B : ℕ, ∃ N ≥ B, 2 * (↑(N / (N.log2 + 1)^2 : ℕ) : ℤ) <
      (((Finset.range N).filter (fun k => 1 < v k ∧ v k < (v k).minFac ^ 3)).card : ℤ)

def H2 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
    ∃ B : ℕ, ∀ N ≥ B,
    ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (v k).primeFactorsList.length ≤ (↑(N / (N.log2 + 1)^2 : ℕ) : ℤ)

def H3 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
    ∃ B : ℕ, ∀ N ≥ B,
    -(↑(N / (N.log2 + 1)^2 : ℕ) : ℤ) ≤
      ∑ k ∈ (Finset.range N).filter (fun k => ¬ (1 < v k ∧ v k < (v k).minFac ^ 3)),
        (-1 : ℤ) ^ (v k).primeFactorsList.length

private theorem two_factors (m : ℕ) (hr : 1 < m ∧ m < m.minFac ^ 3) (hc : ¬ m.Prime) :
    m.primeFactorsList.length = 2 := by
  obtain ⟨hm, hlt⟩ := hr
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq : q.Prime := by
    have hpos : 0 < q := Nat.pos_of_ne_zero (by
      intro h
      rw [h, mul_zero] at he
      omega)
    have hne : q ≠ 1 := by
      intro h
      rw [h, mul_one] at he
      exact hc (he ▸ hp)
    by_contra hn
    have hd : q ∣ m := ⟨p, by rw [mul_comm, he]⟩
    have hle : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le ((Nat.minFac_dvd q).trans hd)
    have hs : p ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hpos hn)
    exact (not_le_of_gt hlt) (calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p hs
      _ = m := he)
  change (m / m.minFac).Prime at hq
  obtain _ | _ | n := m
  · omega
  · omega
  · rw [Nat.primeFactorsList]
    change ((n + 2).minFac :: ((n + 2) / (n + 2).minFac).primeFactorsList).length = 2
    rw [Nat.primeFactorsList_prime hq]
    rfl

theorem main : H1 → H2 → H3 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.H1 := by
  intro hcount hall hsmall g hd hi ha hb hc ho
  let v := fun k : ℕ => (g.eval (k : ℤ)).natAbs
  let good := fun k => 1 < v k ∧ v k < (v k).minFac ^ 3
  let weight := fun k => (-1 : ℤ) ^ (v k).primeFactorsList.length
  unfold H1 at hcount
  unfold H2 at hall
  unfold H3 at hsmall
  obtain ⟨A, hA⟩ := hall g hd hi ha hb hc ho
  obtain ⟨B, hB⟩ := hsmall g hd hi ha hb hc ho
  obtain ⟨N, hN, hmany⟩ := hcount g hd hi ha hb hc ho (max A B)
  specialize hA N (le_trans (le_max_left _ _) hN)
  specialize hB N (le_trans (le_max_right _ _) hN)
  by_contra h
  have he : ∑ k ∈ (Finset.range N).filter good, weight k =
      (((Finset.range N).filter good).card : ℤ) := by
    calc
      _ = ∑ _k ∈ (Finset.range N).filter good, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have ht := two_factors (v k) (Finset.mem_filter.mp hk).2 (fun hp => h ⟨k, hp⟩)
        norm_num [weight, ht]
      _ = _ := by simp
  have splitSum := Finset.sum_filter_add_sum_filter_not (Finset.range N) good weight
  dsimp only [good, weight, v] at he splitSum hA hB hmany
  omega

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R1
