import OMAReductions.R_oeis_a365938_R1_H1_R1

-- Step oeis-a365938.R1.H1.R1.H1
-- Credit: @DTitovAI
open OMA.S_oeis_a365938 OMA.R_oeis_a365938_R1_H1_R1

-- Strip a prime factor at each step. The base case permits any fuel bound.
private def phiAux : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | t + 1, n =>
    if n = 1 then 1 else
      let p := n.minFac
      let q := n / p
      (if p ∣ q then p else p - 1) * phiAux t q

private theorem phiAux_eq (t n : ℕ) : phiAux t n = n.totient := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [phiAux]
    split
    · subst n
      simp
    · rename_i hn
      have hp := Nat.minFac_prime hn
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      dsimp only
      rw [ih]
      split
      · rename_i h
        rw [← Nat.totient_mul_of_prime_of_dvd hp h, he]
      · rename_i h
        rw [← Nat.totient_mul_of_prime_of_not_dvd hp h, he]

private def rows (s w : ℕ) : ℕ → List ℕ
  | 0 => (List.range w).map fun i => phiAux 11 (s + i + 1)
  | k + 1 =>
    let r := rows s w k
    r.zipWith (fun a b => (a - b) + (b - a)) r.tail

private def good (s w k : ℕ) : Bool :=
  (rows s w k).all (fun x => x == 0 || x == 2)

private theorem rows_get (s w k j : ℕ) (h : j + k < w) :
    (rows s w k)[j]? = some (G k (s + j)) := by
  induction k generalizing j with
  | zero =>
    simp [rows, phiAux_eq, G, show j < w by omega]
  | succ k ih =>
    have ha := ih j (by omega)
    have hb := ih (j + 1) (by omega)
    rw [rows]
    rw [List.getElem?_zipWith', tail_get?, ha, hb, G, natAbs_diff, Nat.add_assoc s j 1]
    simp only [Option.map_some, Option.bind_some, Option.some.injEq]
    split <;> omega

private theorem good_at {s w k : ℕ} (hc : good s w k = true) (j : ℕ)
    (hs : s ≤ j) (hw : j + k < s + w) : G k j = 0 ∨ G k j = 2 := by
  have he := rows_get s w k (j - s) (by omega)
  rw [show s + (j - s) = j by omega] at he
  unfold good at hc
  simpa using (List.all_eq_true.mp hc (G k j) (List.mem_of_getElem? he))

-- Each interval includes the 122 extra inputs required by its final row.
-- The overlap lets the kernel check the four finite computations separately.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : good 2 348 122 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : good 228 348 122 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : good 454 348 122 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : good 680 346 122 = true := by decide +kernel

private theorem row122 (j : ℕ) (hj : 2 ≤ j) (h : 122 + j ≤ 1025) :
    G 122 j = 0 ∨ G 122 j = 2 := by
  by_cases h₁ : j < 228
  · exact good_at block1 j hj (by omega)
  by_cases h₂ : j < 454
  · exact good_at block2 j (by omega) (by omega)
  by_cases h₃ : j < 680
  · exact good_at block3 j (by omega) (by omega)
  exact good_at block4 j (by omega) (by omega)

-- Absolute differences preserve the set {0, 2}. The bound on k+j keeps
-- both predecessors in the part of the triangle certified above.
private theorem smallEntries (k : ℕ) (hk : 122 ≤ k) :
    ∀ j : ℕ, 2 ≤ j → k + j ≤ 1025 → G k j = 0 ∨ G k j = 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact row122
  | succ k hk ih =>
    intro j hj h
    have ha := ih j hj (by omega)
    have hb := ih (j + 1) (by omega) (by omega)
    rw [G, natAbs_diff]
    split <;> omega

-- Two consecutive values in the parent's finite box determine the entry
-- immediately to the right, since an absolute difference of zero forces equality.
private theorem nextToOne (k : ℕ) (ha : G k 0 = 1) (hb : G (k + 1) 0 = 0) :
    G k 1 = 1 := by
  rw [G, natAbs_diff, ha] at hb
  change (if 1 ≤ G k 1 then G k 1 - 1 else 1 - G k 1) = 0 at hb
  split at hb <;> omega

-- At the boundary, the distance from 1 to either 0 or 2 is 1.
private theorem boundary (k : ℕ) (hk : 122 ≤ k) (hu : k ≤ 1024) : G k 1 = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply nextToOne 122
    · exact (finite_box 122 (by decide)).trans (by decide)
    · exact (finite_box 123 (by decide)).trans (by decide)
  | succ k hk ih =>
    have ha := ih (by omega)
    have hb := smallEntries k hk 2 (by decide) (by omega)
    rw [G, natAbs_diff, ha]
    change (if 1 ≤ G k 2 then G k 2 - 1 else 1 - G k 2) = 1
    rcases hb with hb | hb <;> rw [hb] <;> decide

-- With a constant neighbour 1, the initial column toggles at every step.
private theorem alternate (k : ℕ) (hk : 122 ≤ k) (hu : k ≤ 1024) :
    G k 0 = if Even k then 1 else 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact finite_box 122 (by decide)
  | succ k hk ih =>
    have hb := boundary k hk (by omega)
    have ha := ih (by omega)
    rw [G, natAbs_diff, ha, show 0 + 1 = (1 : ℕ) by rfl, hb]
    by_cases he : Even k
    · have hn : ¬ Even (k + 1) := fun h => Nat.even_add_one.mp h he
      rw [if_pos he, if_neg hn]
      decide
    · have hn : Even (k + 1) := Nat.even_add_one.mpr he
      rw [if_neg he, if_pos hn]
      decide

theorem OMA.solution : OMA.R_oeis_a365938_R1_H1_R1.H1 := by
  intro k hk hu
  exact alternate k (by omega) hu
