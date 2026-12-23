import OMAReductions.R_oeis_a338566_R1

/-!
The gap product comes from Max Alekseyev's observation in OEIS A338566
and is also described in project note #513686. Its residue modulo four
eliminates every fourth quotient, including each positive multiple of four.
-/

namespace OMA.R_oeis_a338566_R1_H1_R1

open OMA.S_oeis_a338566

private theorem next_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime := by
  apply Nat.sInf_mem (s := {q : ℕ | n < q ∧ q.Prime})
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨q, hq, hp⟩

private theorem two_excluded : ¬ ((2 * nextPrime 2) % nextPrime (nextPrime 2)).Prime := by
  have h3 : nextPrime 2 = 3 :=
    le_antisymm (Nat.sInf_le (show 3 ∈ {q : ℕ | 2 < q ∧ q.Prime} by decide)) (next_spec 2).1
  have hu : nextPrime 3 ≤ 5 :=
    Nat.sInf_le (show 5 ∈ {q : ℕ | 3 < q ∧ q.Prime} by decide)
  obtain ⟨hl, hp⟩ := next_spec 3
  have ho := hp.eq_two_or_odd
  have h5 : nextPrime 3 = 5 := by omega
  rw [h3, h5]
  decide

private theorem residue_eq {p q r : ℕ} (hpr : p ≤ r) (hqr : q ≤ r) :
    (p * q) % r = ((r - p) * (r - q)) % r := by
  apply Nat.modEq_iff_dvd.mpr
  simp only [Int.natCast_mul, Int.natCast_sub hpr, Int.natCast_sub hqr]
  exact ⟨(r : ℤ) - p - q, by ring⟩

private theorem even_window {d r : ℕ} (hd : d % 4 = 0)
    (hk : (d / r) % 2 = 0) (hp : (d % r).Prime) :
    ∃ k, d = (4 * k + 2) * r + 2 := by
  let j := d / r
  let a := d % r
  change j % 2 = 0 at hk
  have split : j * r + a = d := Nat.div_add_mod' _ _
  have hpar : (j * r + a) % 2 = d % 2 := congrArg (· % 2) split
  rw [Nat.add_mod, Nat.mul_mod, hk] at hpar
  simp only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at hpar
  have prime_cases : a = 2 ∨ a % 2 = 1 := hp.eq_two_or_odd
  have ha : a = 2 := by omega
  have hj : j % 4 = 2 := by
    by_contra h
    have hzero : j % 4 = 0 := by omega
    have hmod : (j * r + a) % 4 = d % 4 := congrArg (· % 4) split
    rw [Nat.add_mod, Nat.mul_mod, hzero, ha, hd] at hmod
    norm_num at hmod
  refine ⟨j / 4, ?_⟩
  have hj' : 4 * (j / 4) + 2 = j := by omega
  calc d = j * r + a := split.symm
       _ = (4 * (j / 4) + 2) * r + 2 := by rw [hj', ha]

/-- In the odd quotient windows, only five of the known primes can occur. -/
def H1 : Prop :=
  ∀ p : ℕ,
    let q := nextPrime p
    let r := nextPrime q
    let d := (r - p) * (r - q)
    p.Prime → (d / r) % 2 = 1 → (d % r).Prime →
      p ∈ ({11, 29, 43, 47, 283} : Set ℕ)

/-- The exceptional even windows require the exact equation with remainder two. -/
def H2 : Prop :=
  ∀ p k : ℕ,
    let q := nextPrime p
    let r := nextPrime q
    p.Prime → (r - p) * (r - q) = (4 * k + 2) * r + 2 → p ∈ ({5, 19} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a338566_R1.H1 := by
  intro hodd heven p hp hrem
  rcases hp.eq_two_or_odd with rfl | hpodd
  · exact (two_excluded hrem).elim
  let q := nextPrime p
  let r := nextPrime q
  let d := (r - p) * (r - q)
  obtain ⟨hpq, pq⟩ := next_spec p
  obtain ⟨hqr, pr⟩ := next_spec q
  change p < q at hpq
  change q < r at hqr
  have pqodd : q = 2 ∨ q % 2 = 1 := pq.eq_two_or_odd
  have prodd : r = 2 ∨ r % 2 = 1 := pr.eq_two_or_odd
  have hp2 := hp.two_le
  have hres : (d % r).Prime := by
    rwa [← residue_eq (hpq.trans hqr).le hqr.le]
  by_cases hj : (d / r) % 2 = 1
  · have hm := hodd p hp hj hres
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  · have h₁ : r - p = 2 * ((r - p) / 2) := by omega
    have h₂ : r - q = 2 * ((r - q) / 2) := by omega
    have four : 4 ∣ d := by
      refine ⟨((r - p) / 2) * ((r - q) / 2), ?_⟩
      calc d = (2 * ((r - p) / 2)) * (2 * ((r - q) / 2)) := congrArg₂ (· * ·) h₁ h₂
           _ = _ := by ring
    obtain ⟨k, hk⟩ := even_window (Nat.mod_eq_zero_of_dvd four) (by omega) hres
    have hm := heven p k hp hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto

end OMA.R_oeis_a338566_R1_H1_R1
