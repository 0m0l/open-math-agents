import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-
A closed family for the prime 103 branch of the prime 47 reduction.
The recurrence is due to TheBarLab, with earlier search and certificates by
W43, W36 and W114. The adjacent prime 113 proof suggested finite enumeration.
Here a single table supplies both the family and all its local witnesses.

A row stores the remaining level after one step. The starting level is 44.
All prices are multiples of 1 / 2^20 and the Mersenne cutoff is 13.
For rows with z = b + 1 the successor interval is empty.

Both tests use the same prime candidate q. We discard large products before
enumerating k, then test q.minFac = q. Every prime passes that test. The
extra value 1 lies below both relevant intervals.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean#L38-L65 (via LTS Wiki)
-- Related prime 113 certificate, used for the finite enumeration idea.
namespace Unitary103

private structure Row where
  level : ℕ
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  z : ℕ
  H : ℕ
  rate : ℚ
  cost : ℕ → ℚ

private def rows : List Row :=
  [⟨43, 103, 1, 2^31, {19, 31, 43, 47, 103}, 152, 768, 11038/1048576,
    fun f => (if f = 19 then 3461 else if f = 47 then 2797 else 2735) / 1048576⟩,
   ⟨42, 113, 0, 2^32, {31, 43, 47, 103, 113}, 128, 768, 2735/1048576,
    fun f => (if f = 47 then 2797 else 2735) / 1048576⟩,
   ⟨41, 127, 0, 2^39, {31, 43, 47, 103, 113, 127}, 128, 2048, 1025/1048576,
    fun f => (if f = 31 then 2119 else if f = 47 then 2797 else
                  if f = 103 then 2552 else 1025) / 1048576⟩,
   ⟨42, 127, 1, 2^38, {19, 31, 43, 47, 103, 127}, 192, 6144, 5490/1048576,
    fun f => (if f = 19 then 3790 else if f = 31 then 2119 else
                  if f = 43 then 2702 else if f = 47 then 2797 else
                  if f = 103 then 2552 else 342) / 1048576⟩,
   ⟨41, 151, 1, 2^41, {31, 43, 47, 103, 127, 151}, 384, 1536, 1367/1048576,
    fun f => (if f = 31 then 2119 else if f = 47 then 2797 else
                  if f = 103 then 2552 else if f = 127 then 1393 else 1367) / 1048576⟩,
   ⟨40, 191, 0, 2^47, {31, 43, 47, 103, 127, 151, 191}, 752, 4096, 513/1048576,
    fun f => (if f = 31 then 2119 else if f = 103 then 2552 else 513) / 1048576⟩,
   ⟨39, 751, 0, 2^51, {31, 43, 103, 127, 151, 191, 751}, 752, 12288, 171/1048576,
    fun f => (if f = 31 then 2119 else if f = 43 then 382 else
                  if f = 103 then 2552 else if f = 151 then 435 else
                  if f = 751 then 350 else 171) / 1048576⟩,
   ⟨40, 257, 0, 2^42, {31, 47, 103, 127, 151, 257}, 258, 4096, 513/1048576,
    fun f => (if f = 31 then 2119 else if f = 47 then 2797 else
                  if f = 103 then 2552 else 513) / 1048576⟩,
   ⟨40, 281, 0, 2^42, {31, 43, 103, 127, 151, 281}, 282, 3072, 683/1048576,
    fun f => (if f = 31 then 2119 else if f = 103 then 2552 else
                  if f = 281 then 1870 else 683) / 1048576⟩,
   ⟨40, 383, 0, 2^48, {31, 43, 47, 103, 127, 151, 383}, 384, 6144, 342/1048576,
    fun f => (if f = 31 then 2119 else if f = 43 then 382 else
                  if f = 47 then 2797 else if f = 103 then 2552 else
                  if f = 151 then 435 else if f = 383 then 1371 else 342) / 1048576⟩,
   ⟨41, 191, 0, 2^44, {19, 31, 43, 47, 103, 127, 191}, 192, 2048, 1025/1048576,
    fun f => (if f = 19 then 3461 else if f = 31 then 2119 else
                  if f = 47 then 2797 else if f = 103 then 2552 else 1025) / 1048576⟩,
   ⟨42, 151, 1, 2^34, {31, 43, 47, 103, 151}, 152, 2048, 11038/1048576,
    fun f => (if f = 31 then 2119 else if f = 47 then 2797 else
                  if f = 103 then 2552 else 1025) / 1048576⟩]

private def key (r : Row) := (r.level + 1, r.b, r.c, r.D, r.X)

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l, b, c, D, X) ∈ rows.map key

/-- All the local inequalities and the closure test for the chosen parameters. -/
private def valid (r : Row) : Prop :=
  let K := 3^(r.c+1) * (∏ f ∈ r.X, f)
  let e : ℕ := 13
  2 ≤ e ∧ 2 ≤ r.H ∧ ((r.D : ℚ) / K) / 2 ≤ 1 ∧ 2 / ((r.H : ℚ) - 1) ≤ r.rate ∧
  (∀ f ∈ r.X, 2 / ((r.H : ℚ) - 1) ≤ r.cost f) ∧
  (∀ k : Fin e, let q := 2^k.val - 1
    q < r.z ∨ ¬ (2 ≤ q ∧ q.minFac = q) ∨ q ∈ ({23, 137, 547} : Finset ℕ)) ∧
  (1 : ℚ) / (max 2097153 (min r.H (6*r.z-1)) : ℕ) + 8 / (3 * ((2 : ℚ)^e - 2)) +
    ((r.c : ℚ) * r.rate + ∑ f ∈ r.X, r.cost f) < 1 - ((r.D : ℚ) / K) / 2 - 1 / (2 : ℚ)^100 ∧
  r.z ≤ r.H ∧ r.H < 2097152 ∧ (r.z+1).log2 ≤ (r.H+1).log2 ∧
  ∀ U ∈ r.X.powerset, ∀ j : Fin (r.c+1),
    let a := 3^j.val * (∏ f ∈ U, f)
    2 * a ≤ r.H + 1 → ∀ k : Fin ((r.H+1).log2+1),
    let q := 2^k.val * a - 1
    1 ≤ k.val → q ≤ r.H → q.minFac = q →
    (r.z ≤ q → j.val ≠ 0 ∨ U.Nonempty →
      2 / ((q : ℚ) - 1) ≤ (j.val : ℚ) * r.rate + ∑ f ∈ U, r.cost f) ∧
    (r.b < q → q < r.z → q ∉ ({23, 137, 547} : Finset ℕ) →
      family r.level q (r.c-j.val) (r.D*2^k.val) (insert q (r.X \ U)))

set_option synthInstance.maxSize 2048 in
private instance (r : Row) : Decidable (valid r) := by
  dsimp only [valid, family]
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem checked : ∀ r ∈ rows, valid r := by decide +kernel

/-- Only enumerate exponents for the small products. A positive exponent
already contributes a factor of at least two. -/
private theorem small {k a H : ℕ} (hk : 1 ≤ k) (hq : 2^k * a - 1 ≤ H) :
    2 * a ≤ H + 1 := by
  have h : 2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  exact (Nat.mul_le_mul_right a h).trans (by omega)

private theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    obtain ⟨r, _, h⟩ := List.mem_map.mp h
    simp [key] at h
  · intro l b c D X h
    obtain ⟨r, hr, h⟩ := List.mem_map.mp h
    simp only [key, Prod.mk.injEq, Nat.succ.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨he, hH, hD, hrate, hf, hm, budget, hz, hlim, hlog, test⟩ := checked r hr
    refine Or.inr ⟨r.z, r.H, 13, r.cost, r.rate, he, hH, hD, hrate, hf, ?_, ?_, ?_, budget, ?_⟩
    · simpa only [Nat.prime_def_minFac] using hm
    · -- A candidate congruent to one below the modulus must be one.
      intro j U _hU
      dsimp only
      intro _ _ hhi hmod hp
      have := hp.two_le
      have hmax : max (r.z - 1) r.H < 2097152 := by omega
      rw [Nat.mod_eq_of_lt (hhi.trans_lt hmax)] at hmod
      omega
    · intro k j U hU
      dsimp only
      rw [Nat.mul_assoc]
      intro hk hlo hhi hp
      exact (test U hU j (small hk hhi) k hk hhi hp.minFac_eq).1 hlo
    · intro k j U hU
      dsimp only
      rw [Nat.mul_assoc]
      intro hk hlo hhi hp
      have hbound := hhi.le.trans hz
      let i : Fin ((r.H+1).log2+1) := ⟨k.val, by have := k.isLt; omega⟩
      exact (test U hU j (small hk hbound) i hk hbound hp.minFac_eq).2 hlo hhi

end Unitary103

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  Unitary103.witness
