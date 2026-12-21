import OMAStatements.S_oeis_a233542

-- Reduction oeis-a233542.R3 of A233542, part (i).
-- Credit: @PythonProgrammer77

/-!
Use additive gaps between factors. A composite survivor x with least
prime factor p must have x = p(p+2h) for some h < j. Hence x+h² is
a square. Conversely every square counted below gives a nontrivial
factorization, even when the factors are composite.

Write M = floor(sqrt(n-1)), L = floor(log2 n), G = floor(log2 L).
The lower estimate chooses a level j for each n with budget Mj/(LG).
The upper estimate counts square values at all the allowed levels.
At level zero the test is exact trial division. This handles the
initial range without requiring an upper estimate there.
-/

namespace OMA.R_oeis_a233542_R3

/-- Find a level with enough survivors. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n →
    let M := Nat.sqrt (n - 1)
    let L := Nat.log 2 n
    let G := Nat.log 2 L
    let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
    ∃ j : ℕ, (if n ≤ 8192 then j = 0 else 3 ≤ j ∧ j ≤ G) ∧
      M * j / (L * G) < ((Finset.Icc 1 M).filter fun k =>
        2 ≤ F k ∧ F k < (F k).minFac * ((F k).minFac + 2 * j)).card

/-- An upper bound involving only squares and totients. Count each k once. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 8192 < n →
    let M := Nat.sqrt (n - 1)
    let L := Nat.log 2 n
    let G := Nat.log 2 L
    let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
    ∀ j : ℕ, 3 ≤ j → j ≤ G →
      ((Finset.Icc 1 M).filter fun k =>
        ∃ h t : ℕ, h < j ∧ h + 2 ≤ t ∧ F k + h ^ 2 = t ^ 2).card ≤ M * j / (L * G)

theorem odd_value {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 5 < k ^ 2 + m) :
    ((k ^ 2).totient * m.totient - 1) % 2 = 1 := by
  have hp : 0 < (k ^ 2).totient * m.totient :=
    Nat.mul_pos (Nat.totient_pos.mpr (by positivity)) (Nat.totient_pos.mpr hm)
  have he : Even ((k ^ 2).totient * m.totient) := by
    by_cases h : 2 < k ^ 2
    · exact (Nat.totient_even h).mul_right _
    · exact (Nat.totient_even (by omega : 2 < m)).mul_left _
  obtain ⟨u, hu⟩ := he
  omega

theorem square_defect {x j : ℕ} (ho : x % 2 = 1) (h2 : 2 ≤ x)
    (hs : x < x.minFac * (x.minFac + 2 * j)) (hc : ¬ x.Prime) :
    ∃ h t : ℕ, h < j ∧ h + 2 ≤ t ∧ x + h ^ 2 = t ^ 2 := by
  let p := x.minFac
  let q := x / p
  have hp : 2 ≤ p := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have he : p * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hlo : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hhi : q < p + 2*j := Nat.lt_of_mul_lt_mul_left (he.trans_lt hs)
  have heo : p % 2 * (q % 2) % 2 = 1 := by rw [← Nat.mul_mod, he, ho]
  have hp1 : p % 2 = 1 := by
    by_contra hn
    rw [show p % 2 = 0 by omega, zero_mul] at heo
    contradiction
  rw [hp1, one_mul, Nat.mod_mod] at heo
  let h := (q-p)/2
  have hq : q = p + 2*h := by unfold h; omega
  refine ⟨h, p+h, by omega, by omega, ?_⟩
  rw [← he, hq]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233542.main := by
  classical
  intro lower upper n hn
  let M := Nat.sqrt (n-1)
  let L := Nat.log 2 n
  let G := Nat.log 2 L
  let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
  obtain ⟨j,hj,hlo⟩ := lower n hn
  have hhi : ((Finset.Icc 1 M).filter fun k =>
      ∃ h t : ℕ, h < j ∧ h + 2 ≤ t ∧ F k + h ^ 2 = t ^ 2).card ≤ M * j / (L * G) := by
    split at hj
    · subst j
      simp
    · exact upper n (by omega) j hj.1 hj.2
  obtain ⟨k,hk,hno⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hhi hlo)
  obtain ⟨hi,h2,hs⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hi
  have hsq := Nat.le_sqrt.mp hk2
  rw [← sq] at hsq
  have hm : 1 ≤ n - k^2 := by omega
  refine ⟨k,n-k^2,hk1,hm,by omega,?_⟩
  by_contra hc
  have ho := odd_value hk1 hm (by omega)
  exact hno (Finset.mem_filter.mpr ⟨hi, square_defect ho h2 hs hc⟩)

end OMA.R_oeis_a233542_R3
