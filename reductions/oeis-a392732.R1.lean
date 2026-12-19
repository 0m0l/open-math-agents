import OMAStatements.S_oeis_a392732

-- Reduction oeis-a392732.R1 of A392732: Least positive integer m such that 2^(k*(k-1)/2) (k = 1..n) are pairwise incongruent modulo m.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Parts (i), (ii), (iii) of Sun's conjecture are kept as H1, H2, H3. Part (iv), the fourteen
-- exceptional sets E(c), is proved here from H2: every c listed there has c, -c not = 3 (mod 8),
-- so H2 settles all n > |c| + 1, and for 1 <= n <= |c| + 1 the value D(c,n) (at most 47) is
-- computed exactly by `decide` (a separating modulus m0 plus failure of every smaller modulus).

namespace OMA.R_oeis_a392732_R1
open OMA.S_oeis_a392732

/-- Sun's part (i): `D(c,n)/n → 4` for every integer `c` with `|c| > 1`. -/
def H1 : Prop :=
  ∀ c : ℤ, 1 < |c| →
    Filter.Tendsto (fun n : ℕ => (D c n : ℝ) / n) Filter.atTop (nhds 4)

/-- Sun's part (ii): `D(c,n)` is prime for `n > |c| + 1` when `c, -c ≢ 3 (mod 8)`. -/
def H2 : Prop :=
  ∀ c : ℤ, 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
    ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime

/-- Sun's part (iii): for `c ≡ ±3 (mod 8)` infinitely many values `D(c,n)` are powers of two. -/
def H3 : Prop :=
  ∀ c : ℤ, (c % 8 = 3 ∨ (-c) % 8 = 3) →
    Set.Infinite {d : ℕ | (∃ j : ℕ, d = 2 ^ j) ∧ ∃ n : ℕ, 0 < n ∧ D c n = d}

theorem D_eq_of {c : ℤ} {n m0 : ℕ} (h0 : 0 < m0) (hs : Separates c n m0)
    (hlt : ∀ m < m0, 0 < m → ¬ Separates c n m) : D c n = m0 := by
  have hmem : m0 ∈ {m : ℕ | 0 < m ∧ Separates c n m} := ⟨h0, hs⟩
  unfold D
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨m0, hmem⟩
  rintro k ⟨hk, hsk⟩
  by_contra hcon
  exact hlt k (by omega) hk hsk

theorem good_iff {c : ℤ} {S : Finset ℕ} {n : ℕ}
    (h : ∃ m0 < 48, 0 < m0 ∧ Separates c n m0 ∧ (∀ m < m0, 0 < m → ¬ Separates c n m) ∧
      (n ∈ S ↔ ¬ m0.Prime)) :
    (n ∈ S ↔ ¬ (D c n).Prime) := by
  obtain ⟨m0, -, h0, hs, hlt, hiff⟩ := h
  rw [D_eq_of h0 hs hlt]
  exact hiff

theorem E_set (c : ℤ) (S : Finset ℕ)
    (h2 : ∀ c : ℤ, 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
      ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime)
    (hc : 1 < |c|) (h8 : ¬ c % 8 = 3)
    (h8' : ¬ (-c) % 8 = 3) (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ c.natAbs + 1)
    (hchk : ∀ n ∈ Finset.Icc 1 (c.natAbs + 1), ∃ m0 < 48, 0 < m0 ∧ Separates c n m0 ∧
      (∀ m < m0, 0 < m → ¬ Separates c n m) ∧ (n ∈ S ↔ ¬ m0.Prime)) :
    E c = (S : Set ℕ) := by
  ext n
  rw [Finset.mem_coe]
  show (0 < n ∧ ¬ (D c n).Prime) ↔ n ∈ S
  constructor
  · rintro ⟨hn, hnp⟩
    by_cases hle : n ≤ c.natAbs + 1
    · exact (good_iff (hchk n (Finset.mem_Icc.mpr ⟨hn, hle⟩))).mpr hnp
    · exact absurd (h2 c hc h8 h8' n (by omega)) hnp
  · intro hn
    obtain ⟨h1, hle⟩ := hS n hn
    exact ⟨h1, (good_iff (hchk n (Finset.mem_Icc.mpr ⟨h1, hle⟩))).mp hn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a392732.main := by
  intro h1 h2 h3
  refine ⟨h1, h2, h3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using E_set 2 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-2) {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 4 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 6 {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-6) {1, 3} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-4) {1, 5} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 7 {1, 2} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-7) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 8 {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-8) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 9 {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-9) {1} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set 10 {1, 3, 4, 5} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)
  · simpa using E_set (-10) {1, 3, 4} h2 (by norm_num) (by decide) (by decide) (by decide)
      (by unfold Separates; decide)

end OMA.R_oeis_a392732_R1
