import OMAReductions.R_oeis_a235923_R1

-- Reduction oeis-a235923.R1.H1.R1 of step oeis-a235923.R1.H1
-- Credit: @MacChan1203
-- Source: OEIS A235923, Conjecture 1 (Vladimir Shevelev).
-- D counts primes in the half-open interval (x/2, x].
-- H1 is a weak consequence of the prime number theorem, independent of digits.
-- H2 only tests finite windows for each proposed input and output.
-- A failed smaller base needs just one witness, even if it is prime.

namespace OMA.R_oeis_a235923_R1_H1_R1

open OMA.S_oeis_a235923

def H1 : Prop :=
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x → x ≤ (D x)^2

def H2 : Prop :=
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  let test := fun q : ℕ =>
    ∀ x : ℕ, q ≤ x → x ≤ (D (q - 1))^2 → D (q - 1) < D x
  ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∀ B : ℕ, ∃ p : ℕ,
    let readBase := fun j : ℕ => Nat.ofDigits 10 (Nat.digits j p)
    B < p ∧ B ≤ D (p - 1) ∧ test p ∧ B < readBase k ∧ test (readBase k) ∧
    ∀ j : ℕ, 2 ≤ j → j < k → 0 < readBase j ∧
      ∃ x : ℕ, readBase j ≤ x ∧ D x ≤ D (readBase j - 1)

theorem main : H1 → H2 → OMA.R_oeis_a235923_R1.H1 := by
  classical
  intro htail hcert k hk hk'
  change ¬ Set.Finite {i : ℕ | 1 ≤ i ∧ a i = k}
  intro hfin
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  obtain ⟨N, hN⟩ := htail
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  obtain ⟨p, hp, hindex, tp, hq, tq, bad⟩ := hcert k hk hk' (N + M)
  let readBase := fun j : ℕ => Nat.ofDigits 10 (Nat.digits j p)
  have record : ∀ q : ℕ, N + M < q →
      (∀ x : ℕ, q ≤ x → x ≤ (D (q - 1))^2 → D (q - 1) < D x) →
      R (D (q - 1) + 1) = q := by
    intro q hq' check
    let S := {m : ℕ | ∀ x : ℕ, m ≤ x → D (q - 1) + 1 ≤ D x}
    have hmem : q ∈ S := by
      intro x hx
      by_cases h : x ≤ (D (q - 1))^2
      · exact check x hx h
      · by_contra hn
        have hle : D x ≤ D (q - 1) := by omega
        exact h (le_trans (hN x (by omega)) (Nat.pow_le_pow_left hle 2))
    change sInf S = q
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra hn
    have hs : sInf S ∈ S := Nat.sInf_mem ⟨q, hmem⟩
    have hbad : D (q - 1) + 1 ≤ D (q - 1) := hs (q - 1) (by omega)
    omega
  let n := D (p - 1) + 1
  have hn : R n = p := record p hp tp
  let T := {j : ℕ | 1 < j ∧ IsRamanujanPrime (readBase j)}
  have hkt : k ∈ T :=
    ⟨hk, D (readBase k - 1) + 1, Nat.succ_pos _, record (readBase k) hq tq⟩
  have ha : a n = k := by
    unfold a
    rw [hn]
    change sInf T = k
    apply le_antisymm (Nat.sInf_le hkt)
    by_contra hnlt
    let j := sInf T
    have hj : j ∈ T := Nat.sInf_mem ⟨k, hkt⟩
    obtain ⟨hj2, i, _, hi⟩ := hj
    obtain ⟨hpos, x, hx, hlow⟩ := bad j hj2 (lt_of_not_ge hnlt)
    let U := {m : ℕ | ∀ y : ℕ, m ≤ y → i ≤ D y}
    change sInf U = readBase j at hi
    change 0 < readBase j at hpos
    change readBase j ≤ x at hx
    change D x ≤ D (readBase j - 1) at hlow
    have hu : U.Nonempty := Nat.nonempty_of_pos_sInf (by rw [hi]; exact hpos)
    have hr : readBase j ∈ U := by
      rw [← hi]
      exact Nat.sInf_mem hu
    have hprev : readBase j - 1 ∈ U := by
      intro y hy
      rcases lt_or_ge y (readBase j) with hlt | hge
      · have he : y = readBase j - 1 := by omega
        rw [he]
        exact le_trans (hr x hx) hlow
      · exact hr y hge
    have hh : sInf U ≤ readBase j - 1 := Nat.sInf_le hprev
    omega
  have small : n ≤ M := hM (show n ∈ {i : ℕ | 1 ≤ i ∧ a i = k} from
    ⟨Nat.succ_pos _, ha⟩)
  change N + M ≤ D (p - 1) at hindex
  unfold n at small
  omega

end OMA.R_oeis_a235923_R1_H1_R1
