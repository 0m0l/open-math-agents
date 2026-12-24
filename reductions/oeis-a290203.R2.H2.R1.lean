import OMAReductions.R_oeis_a290203_R2

/-!
Reduction of oeis-a290203.R2.H2.
Credit: @kimihiro64

The merged reduction records three experimental sieve-escape rows. This file
certifies those rows using Kummer's theorem, binomial symmetry, and the fact
that the full power of p dividing m must divide k if p does not divide C(m,k).
The finite certificates use small carry calculations, not large binomial integers.
-/

namespace OMA.R_oeis_a290203_R2_H2_R1

open Nat

private def detects (p m k : ℕ) : Bool :=
  (List.range 16).any (fun i =>
    decide (p^(i+1) ≤ k % p^(i+1) + (m-k) % p^(i+1)))

private theorem detects_sound {p m k : ℕ} (hp : p.Prime) (hk : k ≤ m)
    (h : detects p m k = true) : p ∣ m.choose k := by
  obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp h
  let _ : Fact p.Prime := ⟨hp⟩
  let B := max (i+2) (Nat.log p m+1)
  have hb : Nat.log p m < B := by dsimp [B]; omega
  have hiB : i+1 < B := by dsimp [B]; omega
  have hmem : i+1 ∈ (Finset.Ico 1 B).filter
      (fun j => p^j ≤ k % p^j + (m-k) % p^j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hiB⟩, of_decide_eq_true hc⟩
  have hv : 0 < padicValNat p (m.choose k) := by
    rw [padicValNat_choose hk hb]
    exact Finset.card_pos.mpr ⟨i+1,hmem⟩
  exact (dvd_iff_padicValNat_ne_zero (Nat.choose_ne_zero hk)).mpr (by omega)

private def cell (m p q a j : ℕ) : Bool :=
  let k := p^a * (j+1)
  if k ≤ m/2 then detects p m k || detects q m k else true

private def grid (m p q a : ℕ) : Bool :=
  (List.range ((m/2/p^a)/64+1)).all (fun b =>
    (List.range 64).all (fun i => cell m p q a (64*b+i)))

private def Cover (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m-1 → p ∣ m.choose k ∨ q ∣ m.choose k

private theorem certify {m p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : p^a ∣ m) (hg : grid m p q a = true) : Cover m := by
  refine ⟨p,q,hp,hq,?_⟩
  have half (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ m/2) :
      p ∣ m.choose k ∨ q ∣ m.choose k := by
    by_cases hpk : p ∣ m.choose k
    · exact Or.inl hpk
    obtain ⟨u, he⟩ := OMA.R_oeis_a290203_R2.pow_dvd_of_not_dvd_choose hp hm
      (by omega : 0 < k) (by omega : k ≤ m) hpk
    have hup : 0 < u := by
      by_contra! hh
      have hz : u = 0 := by omega
      simp [hz] at he
      omega
    have hus : u ≤ m/2/p^a := (Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)).mpr (by
      rw [Nat.mul_comm u, ← he]
      exact hu)
    let j := u-1
    have hj : j/64 < (m/2/p^a)/64+1 := by dsimp [j]; omega
    have hi : j % 64 < 64 := Nat.mod_lt _ (by decide)
    have hrow := List.all_eq_true.mp hg (j/64) (List.mem_range.mpr hj)
    have hh := List.all_eq_true.mp hrow (j%64) (List.mem_range.mpr hi)
    have hj' : 64*(j/64)+j%64 = j := by omega
    rw [hj'] at hh
    have hk' : p^a*(j+1) = k := by
      rw [show j+1 = u by dsimp [j]; omega, ← he]
    simp only [cell, hk', if_pos hu, Bool.or_eq_true] at hh
    exact hh.imp (detects_sound hp (by omega)) (detects_sound hq (by omega))
  intro k hk hu
  by_cases h : k ≤ m/2
  · exact half k hk h
  · have hsym := Nat.choose_symm (show k ≤ m by omega)
    rw [← hsym]
    exact half (m-k) (by omega) (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem grid₁ : grid 14280 2 59 3 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem grid₂ : grid 17290 5 2161 1 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem grid₃ : grid 22610 2 7 1 = true := by decide

/-- The three explicit rows recorded as sieve escapes in R2 have good prime pairs. -/
theorem three_rows (m : ℕ) (h : m = 14280 ∨ m = 17290 ∨ m = 22610) :
    Cover m := by
  rcases h with rfl | rfl | rfl
  · exact certify (by decide) (by decide) (by decide) grid₁
  · exact certify (by decide) (by norm_num) (by decide) grid₂
  · exact certify (by decide) (by decide) (by decide) grid₃

private def NoSieve (m : ℕ) : Prop :=
  ¬ ∃ p a Q : ℕ, p.Prime ∧ Q.Prime ∧ p ^ a ∣ m ∧
    ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p ^ a ∣ k

/-- Odd rows in the sieve complement. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → NoSieve m → Odd m → Cover m

/-- Even rows other than the three explicitly certified. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → NoSieve m → Even m →
  m ≠ 14280 → m ≠ 17290 → m ≠ 22610 → Cover m

theorem main : H1 → H2 → OMA.R_oeis_a290203_R2.H2 := by
  intro h1 h2 m hm hs
  by_cases h : m = 14280 ∨ m = 17290 ∨ m = 22610
  · exact three_rows m h
  rcases Nat.even_or_odd m with he | ho
  · exact h2 m hm hs he (by omega) (by omega) (by omega)
  · exact h1 m hm hs ho

end OMA.R_oeis_a290203_R2_H2_R1
