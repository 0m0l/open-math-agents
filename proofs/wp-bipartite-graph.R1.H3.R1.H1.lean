import OMAReductions.R_wp_bipartite_graph_R1_H3_R1
import Mathlib
open Bool renaming eq_false_iff → 𝓹,noConfusion → 𝓽
open Finset renaming univ → 𝒝,mem_filter → 𝒠,mem_univ → 𝒡,mem_powersetCard → 𝒧,card_univ → 𝒬,mem_map → 𝒰,mem_singleton → 𝒶,mem_insert → 𝒸,sum_const → 𝒻,card_union_le → 𝒾,card_eq_two → 𝓄,sum_add_distrib → 𝓈,card_biUnion_le → 𝓉,exists_mem_notMem_of_card_lt_card → 𝓋,card_le_univ → 𝓍,subset_univ → 𝓐,mem_biUnion → 𝓑,card_le_one → 𝓒,sum_le_sum → 𝓖,sum_congr → 𝓙,mem_union → 𝓚,card_insert_of_notMem → 𝓜,card_powersetCard → 𝓨,card_le_card → 𝓲,mem_product → 𝓵,card_compl → 𝓸,mem_compl → 𝓼
open Fintype renaming card → 𝒜,card_congr → 𝒞,card_fin → 𝒣,card_subtype_compl → 𝒥,card_sigma → 𝒯,card_sum → 𝒱,equivOfCardEq → 𝒲,card_pos_iff → 𝒵,card_subtype_or_disjoint → 𝒹,card_coe → 𝒺,card_subtype → 𝒽,card_equiv → 𝓏,card_prod → 𝓔,equivFin → 𝓘,card_embedding_eq → 𝓣,card_eq_one_iff → 𝓩,card_unique → 𝓱
open Function renaming Embedding → 𝓃,comp_def → 𝓆,Injective → 𝓴
open List renaming finRange → 𝒪,mem_finRange → 𝒳,count_eq_one_of_mem → 𝒷,mem_cons → 𝒼,count_map_of_injective → 𝒿,filter_eq → 𝓀,flatMap_congr → 𝓁,count_eq_zero → 𝓂,count_append → 𝓅,isChain_cons_cons → 𝓇,filter_flatMap → 𝓌,mem_map → 𝓓,isChain_map → 𝓗,replicate → 𝓠,pairwise_iff_getElem → 𝓢,idxOf_lt_length_iff → 𝓧,isChain_append → 𝓮,filterMap_cons → 𝓯,filterMap_map → 𝓳,count_filter → 𝓶,append_assoc → 𝓷,mem_flatMap → 𝓻,filter_map → 𝓾,count_cons → 𝓿
open List.IsInfix renaming filter → 𝓰
open Nat renaming choose → 𝒢,card → 𝒤,card_congr → 𝒦,choose_mul_factorial_mul_factorial → 𝒨,card_eq_fintype_card → 𝒩,factorial_pos → 𝒭,mul_le_mul_right → 𝒴,le_add_left → 𝓊,factorial_succ → 𝓎,mul_pos → 𝓛,eq_of_mul_eq_mul_right → 𝓡,lt_irrefl → 𝓥,add_sub_cancel_right → 𝓦,card_sum → 𝓪,factorial_ne_zero → 𝓫,cast_id → 𝓬,card_of_isEmpty → 𝓭,card_sigma → 𝔀


/-!
# Proof of H1: Balanced 6-by-6 Bipartite Matrix Bound (k = 3)

Credit and attribution:
* Reusable word/rank/orientation/block construction infrastructure (Crown.Ranks,
  Crown.Orientations, Crown.Orders, Crown.Blocks, Crown.PairingWords) is adapted from the
  Lean 4 formalization by Matthew J. Colbrook and Catherine Drysdale, Crown graphs maximise
  the representation number of bipartite graphs, arXiv:2609.35842,
  https://github.com/miinadietrich/crown_graphs_maximise (Apache License 2.0), and from
  proofs/wp-bipartite-graph.R1.H3.R1.H4.lean.
* The 6-by-6 balanced bound (`Crown.SixCover`) is a new compact zero-SAT proof:
  every 6-by-6 Boolean bipartite matrix admits an oriented 3-pairing whose zero-completion
  (`zeroRow`) has no pairwise strict domination (`PairBad`), bypassing all 3-pair implication
  closures and 39 MB of LRAT SAT certificates via 2-mask S_6 root symmetry breaking and 27
  depth-2 multi-witness cover trees checked purely by kernel `rfl`.
-/
-- Upstream NOTICE: Copyright 2026 Matthew J. Colbrook and Catherine Drysdale.
namespace Crown.Arithmetic

/-- The factorial quotient from D15/P05. Every argument is signed, including
the shifted first argument. A negative argument gives zero before `toNat`
is used, so natural truncated subtraction cannot alter the domain. -/
def M (k x y z : ℤ) : ℕ :=
  if 0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧
      x + y + z = 2 * k then
    x.toNat.factorial * y.toNat.factorial * z.toNat.factorial /
      ((k - x).toNat.factorial * (k - y).toNat.factorial * (k - z).toNat.factorial)
  else 0

/-- Number of oriented, unordered pairings, as a numerical expression.
Its interpretation as a count is a separate combinatorial obligation. -/
def Q (k : ℕ) : ℕ := (2 * k).factorial / k.factorial

/-- P07/P08, with signed shifts in every occurrence of `M`. -/
def P (k x y z t : ℕ) : ℕ :=
  if t = 0 then
    2 * M k x y z + y * (y - 1) * M ((k : ℤ) - 1) x ((y : ℤ) - 2) z +
      x * (x - 1) * M ((k : ℤ) - 1) ((x : ℤ) - 2) y z
  else if t = 1 then
    2 * y * M ((k : ℤ) - 1) x ((y : ℤ) - 1) z +
      2 * x * M ((k : ℤ) - 1) ((x : ℤ) - 1) y z
  else 0

/-- The full natural-number domain for a table entry, including attainment. -/
def IsSliceMaximum (k z t a : ℕ) : Prop :=
  (∀ x y : ℕ, x + y + z + t = 2 * k → P k x y z t ≤ a) ∧
  ∃ x y : ℕ, x + y + z + t = 2 * k ∧ P k x y z t = a

/-- A reduced finite test: the partition equation uniquely determines `y`.
The guard proves that subtraction has not truncated a negative number. -/
def FiniteSliceMaximum (k z t a : ℕ) : Prop :=
  (∀ x : Fin (2 * k + 1), x.val + z + t ≤ 2 * k →
    P k x.val (2 * k - (x.val + z + t)) z t ≤ a) ∧
  ∃ x : Fin (2 * k + 1), x.val + z + t ≤ 2 * k ∧
    P k x.val (2 * k - (x.val + z + t)) z t = a

instance (k z t a : ℕ) : Decidable (FiniteSliceMaximum k z t a) :=
  by unfold FiniteSliceMaximum; infer_instance

def table60 : Fin 7 → ℕ := ![5040, 5040, 7200, 8640, 8064, 5040, 1440]
def table61 : Fin 7 → ℕ := ![1440, 2400, 2880, 3456, 2880, 1440, 0]
def table70 : Fin 8 → ℕ := ![40320, 40320, 60480, 79200, 86400, 72000, 40320, 10080]
def table71 : Fin 8 → ℕ := ![10080, 17280, 21600, 28800, 28800, 23040, 10080, 0]

def theta (k : ℕ) : ℚ := 2 / (((2 * k - 1) * 𝒢 (2 * k - 2) (k - 1) : ℕ) : ℚ)

end Crown.Arithmetic

namespace Crown.Counting

/-- Each of k independently oriented pairs has two choices. -/
abbrev Orientations (k : ℕ) := Fin k → Bool

end Crown.Counting

namespace Crown.Arithmetic

theorem Q_mul_factorial (k : ℕ) : Q k * k.factorial = (2 * k).factorial := by
  exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega : k ≤ 2 * k))

theorem Q_pos (k : ℕ) : 0 < Q k := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact 𝓫 (2 * k) (by simpa [hzero] using (Q_mul_factorial k).symm)

theorem M_denominator_pos (k x y z : ℤ) :
    0 < (k - x).toNat.factorial * (k - y).toNat.factorial * (k - z).toNat.factorial := 𝓛 (𝓛 (𝒭 _) (𝒭 _)) (𝒭 _)

theorem M_eq_zero_of_negative {k x y z : ℤ}
    (h : k < 0 ∨ x < 0 ∨ y < 0 ∨ z < 0) : M k x y z = 0 := by
  unfold M
  split_ifs with hc
  · omega
  · rfl

theorem M_eq_zero_of_large_z {k x y z : ℤ} (h : k < z) : M k x y z = 0 := by
  unfold M
  split_ifs with hc
  · omega
  · rfl

theorem P_eq_zero_of_two_le_t {k x y z t : ℕ} (h : 2 ≤ t) : P k x y z t = 0 := by
  simp [P, show t ≠ 0 by omega, show t ≠ 1 by omega]

theorem P_eq_zero_of_large_z {k x y z t : ℕ} (h : k < z) : P k x y z t = 0 := by
  have h₀ : (k : ℤ) < z := by omega
  have h₁ : (k : ℤ) - 1 < z := by omega
  simp [P, M_eq_zero_of_large_z h₀, M_eq_zero_of_large_z h₁]

theorem finiteSliceMaximum_iff (k z t a : ℕ) :
    FiniteSliceMaximum k z t a ↔ IsSliceMaximum k z t a := by
  constructor
  · rintro ⟨hbound, x, hx, heq⟩
    constructor
    · intro u v huv
      have hu : u < 2 * k + 1 := by omega
      have hv : v = 2 * k - (u + z + t) := by omega
      subst v
      exact hbound ⟨u, hu⟩ (by change u + z + t ≤ 2 * k; omega)
    · exact ⟨x.val, 2 * k - (x.val + z + t), by omega, heq⟩
  · rintro ⟨hbound, x, y, hxy, heq⟩
    constructor
    · intro u hu
      exact hbound u.val (2 * k - (u.val + z + t)) (by omega)
    · have hx : x < 2 * k + 1 := by omega
      have hy : y = 2 * k - (x + z + t) := by omega
      subst y
      exact ⟨⟨x, hx⟩, by change x + z + t ≤ 2 * k; omega, heq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table60 : ∀ z : Fin 7, FiniteSliceMaximum 6 z.val 0 (table60 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table61 : ∀ z : Fin 7, FiniteSliceMaximum 6 z.val 1 (table61 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table70 : ∀ z : Fin 8, FiniteSliceMaximum 7 z.val 0 (table70 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table71 : ∀ z : Fin 8, FiniteSliceMaximum 7 z.val 1 (table71 z) := by
  decide

/-- P09, all seven entries in the first row, with full-domain upper bounds
and witnesses of equality. -/
theorem table60_exact (z : Fin 7) : IsSliceMaximum 6 z.val 0 (table60 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table60 z)

theorem table61_exact (z : Fin 7) : IsSliceMaximum 6 z.val 1 (table61 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table61 z)

theorem table70_exact (z : Fin 8) : IsSliceMaximum 7 z.val 0 (table70 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table70 z)

theorem table71_exact (z : Fin 8) : IsSliceMaximum 7 z.val 1 (table71 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table71 z)

theorem P6_le (x y z t : ℕ) (h : x + y + z + t = 12) : P 6 x y z t ≤ 8640 := by
  by_cases hz : z ≤ 6
  · have hz' : z < 7 := by omega
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact (table60_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 7, table60 j ≤ 8640) ⟨z, hz'⟩)
      · exact (table61_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 7, table61 j ≤ 8640) ⟨z, hz'⟩)
    · simp [P_eq_zero_of_two_le_t ht]
  · simp [P_eq_zero_of_large_z (by omega : 6 < z)]

theorem P7_le (x y z t : ℕ) (h : x + y + z + t = 14) : P 7 x y z t ≤ 86400 := by
  by_cases hz : z ≤ 7
  · have hz' : z < 8 := by omega
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact (table70_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 8, table70 j ≤ 86400) ⟨z, hz'⟩)
      · exact (table71_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 8, table71 j ≤ 86400) ⟨z, hz'⟩)
    · simp [P_eq_zero_of_two_le_t ht]
  · simp [P_eq_zero_of_large_z (by omega : 7 < z)]

theorem Q6 : Q 6 = 665280 := by decide
theorem Q7 : Q 7 = 17297280 := by decide
theorem P6_maximum_attained : ∃ x y z t, x + y + z + t = 12 ∧ P 6 x y z t = 8640 := by
  obtain ⟨x, y, hxy, heq⟩ := (table60_exact 3).2
  exact ⟨x, y, 3, 0, hxy, heq⟩
theorem P7_maximum_attained : ∃ x y z t, x + y + z + t = 14 ∧ P 7 x y z t = 86400 := by
  obtain ⟨x, y, hxy, heq⟩ := (table70_exact 4).2
  exact ⟨x, y, 4, 0, hxy, heq⟩

theorem P6_ratio : (8640 : ℚ) / Q 6 = 1 / 77 := by norm_num [Q6]
theorem P7_ratio : (86400 : ℚ) / Q 7 = 5 / 1001 := by norm_num [Q7]
theorem union6 : ((𝒢 12 2 : ℕ) : ℚ) / 77 = 6 / 7 ∧ (6 / 7 : ℚ) < 1 := by
  norm_num [𝒢]
theorem union7 : ((𝒢 14 2 : ℕ) : ℚ) * (5 / 1001) = 5 / 11 ∧ (5 / 11 : ℚ) < 1 := by
  norm_num [𝒢]

/-- P03 after cancellation: C(2k,2)·2^(1-k)<1 is equivalent,
for k≥1, to k(2k−1)<2^(k−1). This is the exact all-k inequality. -/
theorem orientation_tail (k : ℕ) (hk : 8 ≤ k) : k * (2 * k - 1) < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) * (2 * (k + 1) - 1) < 2 * (k * (2 * k - 1)) := by
      have hsub : 2 * k - 1 + 1 = 2 * k := by omega
      have hsub' : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub']
      have hmul : 8 * k ≤ k * k := 𝒴 k hk
      have hprod := congrArg (fun t : ℕ => k * t) hsub
      nlinarith
    have he : k + 1 - 1 = k - 1 + 1 := by omega
    rw [he, pow_succ]
    omega

theorem orientation_base : (120 : ℚ) / 128 = 15 / 16 ∧ (15 / 16 : ℚ) < 1 := by
  norm_num

theorem orientation_ratio_lt (k : ℕ) (hk : 8 ≤ k) :
    ((k + 1) * (2 * k + 1) : ℕ) < 2 * k * (2 * k - 1) := by
  have hsub : 2 * k - 1 + 1 = 2 * k := by omega
  have hmul : 8 * k ≤ k * k := 𝒴 k hk
  have hprod := congrArg (fun t : ℕ => k * t) hsub
  nlinarith

theorem choose_even_two (k : ℕ) : 𝒢 (2 * k) 2 = k * (2 * k - 1) := by
  rw [Nat.choose_two_right]
  have heq : 2 * k * (2 * k - 1) = k * (2 * k - 1) * 2 := by ac_rfl
  rw [heq]
  omega

/-- P03 in the direct finite-count form: the union of at most two forbidden
orientations per unordered vertex pair has cardinality smaller than 2^k. -/
theorem orientation_count_lt (k : ℕ) (hk : 8 ≤ k) :
    2 * 𝒢 (2 * k) 2 < 2 ^ k := by
  rw [choose_even_two]
  have ht := orientation_tail k hk
  have he : k - 1 + 1 = k := by omega
  have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, he]
  rw [hp]
  omega

/-! ## The five-pair constants -/

theorem Q5 : Q 5 = 30240 := by decide

theorem M_swap_xy (k x y z : ℤ) : M k x y z = M k y x z := by
  unfold M
  have hc :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ y ∧ 0 ≤ x ∧ 0 ≤ z ∧ y ≤ k ∧ x ≤ k ∧ z ≤ k ∧ y + x + z = 2 * k) := by omega
  simp only [hc]
  split_ifs <;> simp [mul_comm, mul_assoc]

theorem M_swap_yz (k x y z : ℤ) : M k x y z = M k x z y := by
  unfold M
  have hc :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ z ∧ 0 ≤ y ∧ x ≤ k ∧ z ≤ k ∧ y ≤ k ∧ x + z + y = 2 * k) := by omega
  simp only [hc]
  split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- Full permutation symmetry, including invalid signed inputs. -/
theorem M_permutation (k x y z a b c : ℤ) (h : [x, y, z].Perm [a, b, c]) :
    M k x y z = M k a b c := by
  have hs : x + y + z = a + b + c := by
    simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc] using h.sum_eq
  have hd :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ a + b + c = 2 * k) := by
    have hm : (∀ v ∈ [x, y, z], 0 ≤ v ∧ v ≤ k) ↔
        (∀ v ∈ [a, b, c], 0 ≤ v ∧ v ≤ k) := by
      constructor
      · intro hv v hmem
        exact hv v (h.mem_iff.mpr hmem)
      · intro hv v hmem
        exact hv v (h.mem_iff.mp hmem)
    simp only [𝒼, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, and_assoc] at hm
    omega
  have hn := (h.map (fun v : ℤ => v.toNat.factorial)).prod_eq
  have he := (h.map (fun v : ℤ => (k - v).toNat.factorial)).prod_eq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn he
  unfold M
  simp only [hd]
  split_ifs
  · simpa only [mul_assoc] using congrArg₂ (fun u v : ℕ => u / v) hn he
  · rfl

/-- P13: all sorted nonnegative triples of pair counts are precisely these
five possibilities. Permuting the three classes uses `M_swap_xy/y z`. -/
theorem pair_counts_five_coverage (α β γ : ℕ) (hab : α ≤ β) (hbc : β ≤ γ)
    (hsum : α + β + γ = 5) :
    (α = 0 ∧ β = 0 ∧ γ = 5) ∨ (α = 0 ∧ β = 1 ∧ γ = 4) ∨
    (α = 0 ∧ β = 2 ∧ γ = 3) ∨ (α = 1 ∧ β = 1 ∧ γ = 3) ∨
    (α = 1 ∧ β = 2 ∧ γ = 2) := by omega

theorem pair_counts_five_values :
    M 5 0 5 5 = 120 ∧ M 5 1 4 5 = 120 ∧ M 5 2 3 5 = 120 ∧
    M 5 2 4 4 = 192 ∧ M 5 3 3 4 = 216 := by decide

/-- P13 exhaustiveness up to an actual list permutation. Unlike an informal
sorting convention, this assertion retains every order of the three inputs. -/
theorem pair_counts_five_permutations (α β γ : ℕ) (hsum : α + β + γ = 5) :
    [α, β, γ].Perm [0, 0, 5] ∨ [α, β, γ].Perm [0, 1, 4] ∨
    [α, β, γ].Perm [0, 2, 3] ∨ [α, β, γ].Perm [1, 1, 3] ∨
    [α, β, γ].Perm [1, 2, 2] := by
  have hfinite : ∀ a b : Fin 6, a.val + b.val ≤ 5 →
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 0, 5] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 1, 4] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 2, 3] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [1, 1, 3] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [1, 2, 2] := by decide
  have hγ : γ = 5 - (α + β) := by omega
  subst γ
  exact hfinite ⟨α, by omega⟩ ⟨β, by omega⟩ (by change α + β ≤ 5; omega)

/-- Only the five unordered pair-count triples require numerical evaluation.
Permutation symmetry covers every ordering of the input classes. -/
theorem M5_complement_le (α β γ : ℕ) (hsum : α + β + γ = 5) :
    M 5 ((5 : ℤ) - α) ((5 : ℤ) - β) ((5 : ℤ) - γ) ≤ 216 := by
  rcases pair_counts_five_permutations α β γ hsum with h | h | h | h | h
  all_goals
    have hm := h.map (fun v : ℕ => (5 : ℤ) - v)
    simp only [List.map_cons, List.map_nil] at hm
    have heq := M_permutation 5 _ _ _ _ _ _ hm
    rw [heq]
    decide

/-- P12: the bound includes every signed input, not only a finite box. -/
theorem M5_le (x y z : ℤ) : M 5 x y z ≤ 216 := by
  by_cases hc : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 5 ∧ x + y + z = 10
  · have hsum : (5 - x).toNat + (5 - y).toNat + (5 - z).toNat = 5 := by omega
    have heq : M 5 x y z =
        M 5 (5 - ((5 - x).toNat : ℤ)) (5 - ((5 - y).toNat : ℤ)) (5 - ((5 - z).toNat : ℤ)) := by
      congr 1 <;> omega
    rw [heq]
    exact M5_complement_le _ _ _ hsum
  · have hzero : M 5 x y z = 0 := by
      unfold M
      split_ifs with h
      · omega
      · rfl
    simp [hzero]

theorem M5_maximum_attained : M 5 3 3 4 = 216 := by decide
theorem pair5_ratio : (432 : ℚ) / Q 5 = 1 / 70 := by norm_num [Q5]

/-- P14: the complete closed domain, including d=9,10. -/
theorem triple_candidates_five (d : ℕ) (hd : d ≤ 10) :
    d * 𝒢 (10 - d) 2 ≤ 63 := by
  interval_cases d <;> norm_num [𝒢]

theorem triple_candidates_five_attained : 3 * 𝒢 (10 - 3) 2 = 63 := by decide

theorem theta5 : theta 5 = 1 / 315 := by norm_num [theta, 𝒢]
theorem union5 : ((𝒢 10 2 : ℕ) : ℚ) / 70 + 63 / 315 = 59 / 70 ∧
    (59 / 70 : ℚ) < 1 := by norm_num [𝒢]

/-! ## Natural ceiling arithmetic for §6

`(N + 3) / 4` is the natural-number ceiling of N/4. These statements expose
that expression directly; they do not use a rounded real approximation.
-/

theorem small_parts_bound (m n : ℕ) (hN : 9 ≤ m + n) : 3 ≤ (m + n + 3) / 4 := by omega

theorem even_unbalanced_bound (k n : ℕ) (hn : 2 * k < n) :
    k + 1 ≤ (2 * k + n + 3) / 4 := by omega

theorem odd_unbalanced_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    k + 1 ≤ (2 * k - 1 + n + 3) / 4 := by omega

theorem odd_near_balanced_bound (k n : ℕ) (hk : 1 ≤ k)
    (hlo : 2 * k - 1 ≤ n) (hhi : n ≤ 2 * k + 1) :
    (2 * k - 1 + n + 3) / 4 = k := by omega

theorem odd_near_balanced_parameter (k : ℕ) (hm : 7 ≤ 2 * k - 1) : 4 ≤ k := by omega

end Crown.Arithmetic

open scoped BigOperators

namespace Crown.Counting

/-- The exact finite union bound. The bad sets need not be disjoint. -/
theorem exists_avoiding_of_sum_card_lt {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω)
    (hsmall : (∑ i ∈ indices, (bad i).card) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  have hunion : (indices.biUnion bad).card < samples.card :=
    𝓉.trans_lt hsmall
  obtain ⟨ω, hω, hgood⟩ := 𝓋 hunion
  refine ⟨ω, hω, ?_⟩
  intro i hi hbad
  exact hgood (𝓑.mpr ⟨i, hi, hbad⟩)

/-- A finite union bound with a separately proved bound for each event. -/
theorem exists_avoiding_of_bounds {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ι → ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound i)
    (hsmall : (∑ i ∈ indices, bound i) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_sum_card_lt
  exact (𝓖 hbound).trans_lt hsmall

/-- The equal-event-bound form used for independently oriented pairs. -/
theorem exists_avoiding_of_uniform_bound {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound)
    (hsmall : indices.card * bound < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_bounds indices samples bad (fun _ => bound) hbound
  simpa using hsmall

/-- The pair/triple form of the union bound, with potentially different
index types and overlapping bad events. -/
theorem exists_avoiding_two_families {ι κ Ω : Type*} [DecidableEq Ω]
    (left : Finset ι) (right : Finset κ) (samples : Finset Ω)
    (badLeft : ι → Finset Ω) (badRight : κ → Finset Ω)
    (hsmall : (∑ i ∈ left, (badLeft i).card) +
      (∑ j ∈ right, (badRight j).card) < samples.card) :
    ∃ ω ∈ samples,
      (∀ i ∈ left, ω ∉ badLeft i) ∧ (∀ j ∈ right, ω ∉ badRight j) := by
  have hcard : (left.biUnion badLeft ∪ right.biUnion badRight).card < samples.card :=
    calc
      _ ≤ (left.biUnion badLeft).card + (right.biUnion badRight).card := 𝒾 ..
      _ ≤ (∑ i ∈ left, (badLeft i).card) + (∑ j ∈ right, (badRight j).card) :=
        Nat.add_le_add 𝓉 𝓉
      _ < samples.card := hsmall
  obtain ⟨ω, hω, hgood⟩ := 𝓋 hcard
  refine ⟨ω, hω, ?_, ?_⟩
  · intro i hi hbad
    exact hgood (Finset.mem_union_left _ (𝓑.mpr ⟨i, hi, hbad⟩))
  · intro j hj hbad
    exact hgood (Finset.mem_union_right _ (𝓑.mpr ⟨j, hj, hbad⟩))

theorem card_orientations (k : ℕ) : 𝒜 (Orientations k) = 2 ^ k := by
  simp [Orientations]

theorem card_vertex_pairs (k : ℕ) :
    ((𝒝 : Finset (Fin (2 * k))).powersetCard 2).card = 𝒢 (2 * k) 2 := by
  simp

/-- P03 as an existence argument once the P01/P02 per-pair bounds have
been established. Its hypotheses explicitly retain those semantic duties. -/
theorem exists_good_orientation (k : ℕ) (hk : 8 ≤ k)
    (bad : Finset (Fin (2 * k)) → Finset (Orientations k))
    (hbound : ∀ pair ∈ (𝒝 : Finset (Fin (2 * k))).powersetCard 2,
      (bad pair).card ≤ 2) :
    ∃ ω : Orientations k,
      ∀ pair ∈ (𝒝 : Finset (Fin (2 * k))).powersetCard 2, ω ∉ bad pair := by
  have hsmall : ((𝒝 : Finset (Fin (2 * k))).powersetCard 2).card * 2 <
      (𝒝 : Finset (Orientations k)).card := by
    rw [card_vertex_pairs, 𝒬, card_orientations]
    simpa [Nat.mul_comm] using Arithmetic.orientation_count_lt k hk
  obtain ⟨ω, _, hgood⟩ := exists_avoiding_of_uniform_bound
    ((𝒝 : Finset (Fin (2 * k))).powersetCard 2)
    (𝒝 : Finset (Orientations k)) bad 2 hbound hsmall
  exact ⟨ω, hgood⟩

end Crown.Counting

namespace Crown.Ranks

universe u v w
variable {I : Type u} {V : Type v} {X : Type w}

abbrev InitialRow (I : Type u) := I → Option (Fin 3)
abbrev CompletedRow (I : Type u) := I → Fin 5

variable {ρ σ : InitialRow I} {r : CompletedRow I}

def prescribed (u : Fin 3) : Fin 5 := ⟨u.val + 1, by omega⟩

def completeEntry (a : Option (Fin 3)) (t : Bool) : Fin 5 :=
  match a with
  | none => if t then 4 else 0
  | some u => prescribed u

def complete (ρ : InitialRow I) (t : Bool) : CompletedRow I :=
  fun i => completeEntry (ρ i) t

def Completes (ρ : InitialRow I) (r : CompletedRow I) : Prop :=
  ∀ i, match ρ i with
  | none => r i = 0 ∨ r i = 4
  | some u => r i = prescribed u

def StrictBelow (r s : CompletedRow I) : Prop := ∀ i, r i < s i

def PotentialEntry (a b : Option (Fin 3)) : Prop :=
  ∀ u v : Fin 3, a = some u → b = some v → u < v

def PotentialBelow (ρ σ : InitialRow I) : Prop :=
  ∀ i, PotentialEntry (ρ i) (σ i)

def Fixed (ρ : InitialRow I) : Prop := ∀ i, ρ i ≠ none

def HasStar (ρ : InitialRow I) : Prop := ∃ i, ρ i = none

def OneStar (ρ : InitialRow I) : Prop :=
  ∃ j, ρ j = none ∧ ∀ i, ρ i = none → i = j

def MultiStar (ρ : InitialRow I) : Prop :=
  ∃ i j, i ≠ j ∧ ρ i = none ∧ ρ j = none

theorem complete_completes (ρ : InitialRow I) (t : Bool) :
    Completes ρ (complete ρ t) := by
  intro i
  cases h : ρ i with
  | none => cases t <;> simp [complete, completeEntry, h]
  | some u => simp [complete, completeEntry, h]

/-- The coordinate truth table, including the case of two coincident stars. -/
theorem completeEntry_lt_iff :
    ∀ (a b : Option (Fin 3)) (t u : Bool),
      completeEntry a t < completeEntry b u ↔
        PotentialEntry a b ∧ (a = none → t = false) ∧
          (b = none → u = true) := by
  intro a b t u
  cases a <;> cases b <;> cases t <;> cases u <;>
    simp [completeEntry, PotentialEntry, prescribed, -Fin.val_fin_lt, Fin.lt_def] <;> omega

/-- Strict comparison between uniformly completed rows. -/
theorem strictBelow_complete_iff (ρ σ : InitialRow I) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔
      PotentialBelow ρ σ ∧ (HasStar ρ → t = false) ∧
        (HasStar σ → u = true) := by
  constructor
  · intro h
    refine ⟨fun i => ((completeEntry_lt_iff _ _ _ _).mp (h i)).1, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.1 hi
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.2 hi
  · rintro ⟨h, ht, hu⟩ i
    exact (completeEntry_lt_iff _ _ _ _).mpr
      ⟨h i, fun hi => ht ⟨i, hi⟩, fun hi => hu ⟨i, hi⟩⟩

theorem fixed_not_hasStar (h : Fixed ρ) : ¬ HasStar ρ := by
  rintro ⟨i, hi⟩
  exact h i hi

theorem oneStar_hasStar (h : OneStar ρ) : HasStar ρ := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi⟩

/-- A fixed row has a unique completion. -/
theorem fixed_completion_unique (hρ : Fixed ρ) (hr : Completes ρ r) (t : Bool) :
    r = complete ρ t := by
  funext i
  cases hi : ρ i with
  | none => exact False.elim (hρ i hi)
  | some u => simpa [complete, completeEntry, hi] using hr i

/-- Every completion of a one-star row is represented by its Boolean variable. -/
theorem oneStar_completion_coverage (hρ : OneStar ρ) (hr : Completes ρ r) :
    ∃ t : Bool, r = complete ρ t := by
  obtain ⟨j, hj, hu⟩ := hρ
  have hstar : r j = 0 ∨ r j = 4 := by simpa [hj] using hr j
  rcases hstar with hz | hf
  · refine ⟨false, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hz
    | some u => simpa [complete, completeEntry, hi] using hr i
  · refine ⟨true, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hf
    | some u => simpa [complete, completeEntry, hi] using hr i

/-- The first line of the manuscript's Boolean constraint table. -/
theorem fixed_fixed_comparison (hρ : Fixed ρ) (hσ : Fixed σ) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔ PotentialBelow ρ σ := by
  simp [strictBelow_complete_iff, fixed_not_hasStar hρ, fixed_not_hasStar hσ]

/-- The second line of the table: the lower row's star must receive 4. -/
theorem oneStar_fixed_constraint (hρ : OneStar ρ) (hσ : Fixed σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ t = true := by
  have hs := oneStar_hasStar hρ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hσ, false_implies, and_true, true_and]
  cases t <;> decide

/-- The third line of the table: the upper row's star must receive 0. -/
theorem fixed_oneStar_constraint (hρ : Fixed ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ u = false := by
  have hs := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hρ, false_implies, true_and]
  cases u <;> decide

/-- The fourth line of the table, without a distinct-star-coordinate assumption. -/
theorem oneStar_oneStar_constraint (hρ : OneStar ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ (u = true → t = true) := by
  have hsρ := oneStar_hasStar hρ
  have hsσ := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hsρ, hsσ, true_implies, true_and]
  cases t <;> cases u <;> decide

/-- A completed row containing both extremes cannot compare with any row. -/
theorem extremes_incomparable (r : CompletedRow I)
    (hz : ∃ i, r i = 0) (hf : ∃ i, r i = 4) (s : CompletedRow I) :
    ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hf
  constructor
  · intro h
    have hlt := h j
    rw [hj] at hlt
    have hb := (s j).isLt
    change 4 < (s j).val at hlt
    omega
  · intro h
    have hlt := h i
    rw [hi] at hlt
    change (s i).val < 0 at hlt
    omega

/-- L09: a row with at least two stars admits a universally incomparable completion. -/
theorem multiStar_completion (ρ : InitialRow I) (h : MultiStar ρ) :
    ∃ r : CompletedRow I, Completes ρ r ∧
      ∀ s : CompletedRow I, ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h
  let r : CompletedRow I := fun a =>
    if a = j then 4 else completeEntry (ρ a) false
  refine ⟨r, ?_, ?_⟩
  · intro a
    by_cases ha : a = j
    · subst a
      simp [r, hj]
    · cases he : ρ a with
      | none => simp [r, ha, he, completeEntry]
      | some u => simp [r, ha, he, completeEntry]
  · intro s
    apply extremes_incomparable r
    · exact ⟨i, by simp [r, hij, hi, completeEntry]⟩
    · exact ⟨j, by simp [r]⟩

/-- Four prescribed ranks cannot increase strictly within one coordinate. -/
theorem no_four_prescribed (a b c d : Fin 3) :
    ¬ (a < b ∧ b < c ∧ c < d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [Fin.lt_def]
  omega

/-- Three strictly increasing prescribed ranks are exactly 1,2,3 in manuscript notation. -/
theorem three_prescribed_values (a b c : Fin 3) (hab : a < b) (hbc : b < c) :
    a.val = 0 ∧ b.val = 1 ∧ c.val = 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [Fin.lt_def] at hab hbc
  omega

theorem no_four_nonstar (a b c d : InitialRow I) (i : I)
    (ha : a i ≠ none) (hb : b i ≠ none) (hc : c i ≠ none) (hd : d i ≠ none)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  cases ea : a i with
  | none => exact ha ea
  | some av =>
    cases eb : b i with
    | none => exact hb eb
    | some bv =>
      cases ec : c i with
      | none => exact hc ec
      | some cv =>
        cases ed : d i with
        | none => exact hd ed
        | some dv =>
          exact no_four_prescribed av bv cv dv
            ⟨hab i av bv ea eb, hbc i bv cv eb ec, hcd i cv dv ec ed⟩

/-- At least four coordinates leave one outside any three specified coordinates. -/
theorem coordinate_avoiding_three (hk : 4 ≤ k) (a b c : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b ∨ i = c := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    by_cases hb : i = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (Classical.byContradiction (fun hc => hn ⟨i, ha, hb, hc⟩)))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2 h3
  omega

/-- The long-path impossibility used in L13: a fixed row cannot be followed
by three one-star rows in an increasing potential chain when k ≥ 4. -/
theorem no_fixed_three_star_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : OneStar d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨id, _, hud⟩ := hd
  obtain ⟨i, hib, hic, hid⟩ := coordinate_avoiding_three hk ib ic id
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h))
    (fun h => hid (hud i h)) hab hbc hcd

/-- The two-intermediate-row impossibility used in L13. -/
theorem no_fixed_two_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic, _⟩ := coordinate_avoiding_three hk ib ic ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem no_three_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : OneStar a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ia, _, hua⟩ := ha
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hia, hib, hic⟩ := coordinate_avoiding_three hk ia ib ic
  exact no_four_nonstar a b c d i
    (fun h => hia (hua i h)) (fun h => hib (hub i h))
    (fun h => hic (huc i h)) (hd i) hab hbc hcd

/-! The abstract implication-closure argument used by the finite test. -/

/-- Closure of the directly forced-1 variables under directed implications. -/
inductive Forced (one : X → Prop) (edge : X → X → Prop) : X → Prop
  | seed {x} : one x → Forced one edge x
  | step {x y} : Forced one edge x → edge x y → Forced one edge y

def ValidChoice (one zero : X → Prop) (edge : X → X → Prop) (t : X → Bool) : Prop :=
  (∀ x, one x → t x = true) ∧ (∀ x, zero x → t x = false) ∧
    (∀ x y, edge x y → t x = true → t y = true)

theorem forced_true (h : ValidChoice one zero edge t) (hf : Forced one edge x) :
    t x = true := by
  induction hf with
  | seed ho => exact h.1 _ ho
  | step _ he ih => exact h.2.2 _ _ he ih

/-- L11's implication-closure criterion; it holds without a finiteness restriction.
The separate obstruction from a fixed/fixed pair is handled by the rank table. -/
theorem choice_exists_iff (one zero : X → Prop) (edge : X → X → Prop) :
    (∃ t, ValidChoice one zero edge t) ↔
      ¬ ∃ x, Forced one edge x ∧ zero x := by
  classical
  constructor
  · rintro ⟨t, ht⟩ ⟨x, hf, hz⟩
    have htrue := forced_true ht hf
    have hfalse := ht.2.1 x hz
    simp [htrue] at hfalse
  · intro hn
    let t : X → Bool := fun x => decide (Forced one edge x)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro x hx
      exact decide_eq_true (Forced.seed hx)
    · intro x hx
      apply decide_eq_false
      intro hf
      exact hn ⟨x, hf, hx⟩
    · intro x y he hx
      have hf : Forced one edge x := of_decide_eq_true hx
      exact decide_eq_true (Forced.step hf he)

def DirectOne (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ u, Fixed (rows u) ∧ PotentialBelow (rows b) (rows u)

def DirectZero (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ l, Fixed (rows l) ∧ PotentialBelow (rows l) (rows b)

def Implies (rows : V → InitialRow I) (b c : V) : Prop :=
  OneStar (rows b) ∧ OneStar (rows c) ∧ PotentialBelow (rows c) (rows b)

/-- With k ≥ 4, every forced variable is direct or one implication from direct. -/
theorem forced_short (hk : 4 ≤ k) (rows : V → InitialRow (Fin k))
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨
      (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
        PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed_chain hk (rows y) (rows x)
        (rows c) (rows u) he.2.1 he.1 hc hu he.2.2 hxc hcu)

/-- L12's implication part: a contradictory closure contains a direct conflict. -/
theorem forced_zero_iff_direct (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short hk rows hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed_chain hk (rows l) (rows b)
        (rows c) (rows u) hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem rank_choice_exists_iff (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t) ↔
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [choice_exists_iff, forced_zero_iff_direct hk rows]

def Feasible (rows : V → InitialRow I) : Prop :=
  ∃ r : V → CompletedRow I, (∀ b, Completes (rows b) (r b)) ∧
    ∀ b c, ¬ StrictBelow (r b) (r c)

/-- With a nonempty coordinate type, including equal row indices in `Feasible`
is equivalent to the manuscript's restriction to distinct vertices. -/
theorem feasible_iff_distinct [Nonempty I] (rows : V → InitialRow I) :
    Feasible rows ↔ ∃ r : V → CompletedRow I,
      (∀ b, Completes (rows b) (r b)) ∧
        ∀ b c, b ≠ c → ¬ StrictBelow (r b) (r c) := by
  constructor
  · rintro ⟨r, hr, hn⟩
    exact ⟨r, hr, fun b c _ => hn b c⟩
  · rintro ⟨r, hr, hn⟩
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hbc : b = c
    · subst c
      obtain ⟨i⟩ := ‹Nonempty I›
      exact 𝓥 _ (hlt i)
    · exact hn b c hbc hlt

def NoFixedPair (rows : V → InitialRow I) : Prop :=
  ∀ b c, Fixed (rows b) → Fixed (rows c) → ¬ PotentialBelow (rows b) (rows c)

theorem fixed_or_oneStar_of_not_multiStar (ρ : InitialRow I) (h : ¬ MultiStar ρ) :
    Fixed ρ ∨ OneStar ρ := by
  classical
  by_cases hs : HasStar ρ
  · obtain ⟨j, hj⟩ := hs
    refine Or.inr ⟨j, hj, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun hij => h ⟨i, j, hij, hi, hj⟩)
  · exact Or.inl (fun i hi => hs ⟨i, hi⟩)

/-- L09--L11 combined: the rank completion problem is exactly its Boolean system
together with the absence of fixed-pair obstructions. -/
theorem feasible_iff_constraints (rows : V → InitialRow I) :
    Feasible rows ↔ NoFixedPair rows ∧
      ∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t := by
  classical
  constructor
  · rintro ⟨r, hr, hn⟩
    have hp : NoFixedPair rows := by
      intro b c hb hc hbc
      apply hn b c
      rw [fixed_completion_unique hb (hr b) false,
        fixed_completion_unique hc (hr c) false]
      exact (fixed_fixed_comparison hb hc false false).mpr hbc
    let t : V → Bool := fun b =>
      if h : OneStar (rows b) then
        Classical.choose (oneStar_completion_coverage h (hr b)) else false
    have ht : ∀ b, OneStar (rows b) → r b = complete (rows b) (t b) := by
      intro b hb
      simp only [t, dif_pos hb]
      exact Classical.choose_spec (oneStar_completion_coverage hb (hr b))
    refine ⟨hp, t, ?_, ?_, ?_⟩
    · rintro b ⟨hb, u, hu, hbu⟩
      apply (oneStar_fixed_constraint hb hu hbu (t b) false).mp
      rw [← ht b hb, ← fixed_completion_unique hu (hr u) false]
      exact hn b u
    · rintro b ⟨hb, l, hl, hlb⟩
      apply (fixed_oneStar_constraint hl hb hlb false (t b)).mp
      rw [← fixed_completion_unique hl (hr l) false, ← ht b hb]
      exact hn l b
    · rintro b c ⟨hb, hc, hcb⟩ hbt
      apply (oneStar_oneStar_constraint hc hb hcb (t c) (t b)).mp _ hbt
      rw [← ht c hc, ← ht b hb]
      exact hn c b
  · rintro ⟨hp, t, ht⟩
    let r : V → CompletedRow I := fun b =>
      if h : MultiStar (rows b) then Classical.choose (multiStar_completion (rows b) h)
      else complete (rows b) (t b)
    have hr : ∀ b, Completes (rows b) (r b) := by
      intro b
      by_cases hb : MultiStar (rows b)
      · simpa only [r, dif_pos hb] using
          (Classical.choose_spec (multiStar_completion (rows b) hb)).1
      · simpa only [r, dif_neg hb] using complete_completes (rows b) (t b)
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hb : MultiStar (rows b)
    · have hi := (Classical.choose_spec (multiStar_completion (rows b) hb)).2 (r c)
      exact hi.1 (by simpa only [r, dif_pos hb] using hlt)
    by_cases hc : MultiStar (rows c)
    · have hi := (Classical.choose_spec (multiStar_completion (rows c) hc)).2 (r b)
      exact hi.2 (by simpa only [r, dif_pos hc] using hlt)
    have hcomp : StrictBelow (complete (rows b) (t b)) (complete (rows c) (t c)) := by
      simpa only [r, dif_neg hb, dif_neg hc] using hlt
    obtain ⟨hpot, htb, htc⟩ := (strictBelow_complete_iff _ _ _ _).mp hcomp
    rcases fixed_or_oneStar_of_not_multiStar (rows b) hb with hbf | hbs
    · rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · exact hp b c hbf hcf hpot
      · have hzero := ht.2.1 c ⟨hcs, b, hbf, hpot⟩
        have hone := htc (oneStar_hasStar hcs)
        simp [hzero] at hone
    · have hzero := htb (oneStar_hasStar hbs)
      rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · have hone := ht.1 b ⟨hbs, c, hcf, hpot⟩
        simp [hzero] at hone
      · have hone := ht.2.2 c b ⟨hcs, hbs, hpot⟩ (htc (oneStar_hasStar hcs))
        simp [hzero] at hone

/-- L12: complete obstruction classification for arbitrary rank families, k ≥ 4. -/
theorem feasible_iff_no_obstructions (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    Feasible rows ↔ NoFixedPair rows ∧
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, rank_choice_exists_iff hk rows]

/-- The rank pattern in the central row obstruction is forced: off its star,
the lower, central and upper prescribed ranks are exactly 1,2,3. -/
theorem central_triple_values (l c u : InitialRow I) (j : I)
    (hl : Fixed l) (hc : OneStar c) (hu : Fixed u) (hj : c j = none)
    (hlc : PotentialBelow l c) (hcu : PotentialBelow c u) :
    ∀ i, i ≠ j → l i = some 0 ∧ c i = some 1 ∧ u i = some 2 := by
  obtain ⟨j', _, huniq⟩ := hc
  intro i hij
  have hc' : c i ≠ none := fun he => hij ((huniq i he).trans (huniq j hj).symm)
  cases el : l i with
  | none => exact False.elim (hl i el)
  | some lv =>
    cases ec : c i with
    | none => exact False.elim (hc' ec)
    | some cv =>
      cases eu : u i with
      | none => exact False.elim (hu i eu)
      | some uv =>
        obtain ⟨h0, h1, h2⟩ := three_prescribed_values lv cv uv
          (hlc i lv cv el ec) (hcu i cv uv ec eu)
        exact ⟨congrArg some (Fin.ext h0),
          congrArg some (Fin.ext h1), congrArg some (Fin.ext h2)⟩


end Crown.Ranks

/-!
# Independently orienting a fixed pairing

An input row gives the two adjacency bits at each pair. An orientation either
retains or exchanges the endpoints. This module establishes the at-most-two
bad-orientation bound of P01/P02 directly from these neighbourhood bits.
The values `some 0`, `some 1`, `some 2` use the rank encoding of `Crown.Ranks`
and therefore represent the manuscript's prescribed ranks 1, 2, 3.
-/

namespace Crown.Orientations

open Crown.Ranks

abbrev NeighbourRow (I : Type*) := I → Bool × Bool

def entry : Bool × Bool → Bool → Option (Fin 3)
  | (false, false), _ => none
  | (true, true), _ => some 1
  | (true, false), o => if o then some 2 else some 0
  | (false, true), o => if o then some 0 else some 2

def row {I : Type*} (N : NeighbourRow I) (o : I → Bool) : InitialRow I :=
  fun i => entry (N i) (o i)

def zeroRow {I : Type*} (N : NeighbourRow I) (o : I → Bool) : CompletedRow I :=
  complete (row N o) false

def DoubleStar {I : Type*} (N : NeighbourRow I) : Prop :=
  ∃ i j, i ≠ j ∧ N i = (false, false) ∧ N j = (false, false)

/-- Multi-star rows are completed with both extremes, so only the other
rows contribute bad events. The remaining stars receive zero. -/
def PairBad {I : Type*} (N M : NeighbourRow I) (o : I → Bool) : Prop :=
  ¬ DoubleStar N ∧ ¬ DoubleStar M ∧
    (StrictBelow (zeroRow N o) (zeroRow M o) ∨ StrictBelow (zeroRow M o) (zeroRow N o))

noncomputable def badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact 𝒝.filter (PairBad N M)

noncomputable def directedBad {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact 𝒝.filter (fun o => StrictBelow (zeroRow N o) (zeroRow M o))

theorem entry_none_iff : ∀ p : Bool × Bool, ∀ o : Bool,
    entry p o = none ↔ p = (false, false) := by decide

/-- A strict comparison of two prescribed ranks can hold for at most one
of the two orientations of the same pair. -/
theorem prescribed_comparison_orientation_unique :
    ∀ p q : Bool × Bool, ∀ a b : Bool,
      p ≠ (false, false) → q ≠ (false, false) →
      completeEntry (entry p a) false < completeEntry (entry q a) false →
      completeEntry (entry p b) false < completeEntry (entry q b) false → a = b := by decide

theorem doubleStar_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    DoubleStar N ↔ MultiStar (row N o) := by
  simp only [DoubleStar, MultiStar, row, entry_none_iff]

theorem fixed_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    Fixed (row N o) ↔ ∀ i, N i ≠ (false, false) := by
  constructor
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mpr hi)
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mp hi)

theorem pairBad_swap {I : Type*} (N M : NeighbourRow I) (o : I → Bool) :
    PairBad N M o ↔ PairBad M N o := by
  constructor <;> rintro ⟨hN, hM, h⟩ <;> exact ⟨hM, hN, h.symm⟩

theorem mem_badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) (o : Counting.Orientations k) :
    o ∈ badOrientations N M ↔ PairBad N M o := by
  classical
  simp [badOrientations]

theorem strict_zero_upper_fixed {I : Type*} (N M : NeighbourRow I) (o : I → Bool)
    (h : StrictBelow (zeroRow N o) (zeroRow M o)) : ∀ i, M i ≠ (false, false) := by
  intro i hi
  have hz : zeroRow M o i = 0 := by
    simp [zeroRow, complete, row, entry, hi, completeEntry]
  have hlt := h i
  rw [hz] at hlt
  exact Nat.not_lt_zero _ hlt

theorem bad_card_le_two_of_star {k : ℕ} (N M : NeighbourRow (Fin k))
    (j : Fin k) (hj : N j = (false, false)) : (badOrientations N M).card ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun o : Counting.Orientations k => o j) (badOrientations N M) := by
    intro a ha b hb hab
    have ha' := (mem_badOrientations N M a).mp ha
    have hb' := (mem_badOrientations N M b).mp hb
    have hforwardA : StrictBelow (zeroRow N a) (zeroRow M a) :=
      ha'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N a h j hj)
    have hforwardB : StrictBelow (zeroRow N b) (zeroRow M b) :=
      hb'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N b h j hj)
    funext i
    by_cases hij : i = j
    · simpa [hij] using hab
    · have hNi : N i ≠ (false, false) := fun hi => ha'.1 ⟨i, j, hij, hi, hj⟩
      exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
        hNi (strict_zero_upper_fixed N M a hforwardA i) (hforwardA i) (hforwardB i)
  have hcard := Finset.card_le_card_of_injOn (fun o : Counting.Orientations k => o j)
    (t := (𝒝 : Finset Bool)) (fun _ _ => 𝒡 _) hinj
  simpa using hcard

theorem directed_bad_card_le_one {k : ℕ} (N M : NeighbourRow (Fin k))
    (hN : ∀ i, N i ≠ (false, false)) (hM : ∀ i, M i ≠ (false, false)) :
    (directedBad N M).card ≤ 1 := by
  classical
  unfold directedBad
  apply 𝓒.mpr
  intro a ha b hb
  have ha' := (𝒠.mp ha).2
  have hb' := (𝒠.mp hb).2
  funext i
  exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
    (hN i) (hM i) (ha' i) (hb' i)

/-- P01/P02: every unordered pair of rows excludes at most two orientations,
with no restriction on repeated or empty neighbourhoods. -/
theorem bad_card_le_two {k : ℕ} (N M : NeighbourRow (Fin k)) :
    (badOrientations N M).card ≤ 2 := by
  classical
  by_cases hN : ∃ j, N j = (false, false)
  · obtain ⟨j, hj⟩ := hN
    exact bad_card_le_two_of_star N M j hj
  by_cases hM : ∃ j, M j = (false, false)
  · obtain ⟨j, hj⟩ := hM
    have heq : badOrientations N M = badOrientations M N := by
      ext o
      simp only [mem_badOrientations, pairBad_swap N M o]
    rw [heq]
    exact bad_card_le_two_of_star M N j hj
  have hN' : ∀ i, N i ≠ (false, false) := by simpa using hN
  have hM' : ∀ i, M i ≠ (false, false) := by simpa using hM
  let left := directedBad N M
  let right := directedBad M N
  have hsub : badOrientations N M ⊆ left ∪ right := by
    intro o ho
    have h := ((mem_badOrientations N M o).mp ho).2.2
    simpa [left, right, directedBad] using h
  have hleft : left.card ≤ 1 := directed_bad_card_le_one N M hN' hM'
  have hright : right.card ≤ 1 := directed_bad_card_le_one M N hM' hN'
  calc
    _ ≤ (left ∪ right).card := 𝓲 hsub
    _ ≤ left.card + right.card := 𝒾 ..
    _ ≤ 2 := by omega

theorem not_doubleStar_of_fixed {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : Fixed (row N o)) : ¬ DoubleStar N := by
  intro hd
  obtain ⟨i, j, hij, hi, hj⟩ := (doubleStar_iff N o).mp hd
  exact h i hi

theorem not_doubleStar_of_oneStar {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : OneStar (row N o)) : ¬ DoubleStar N := by
  obtain ⟨j, hj, huniq⟩ := h
  intro hd
  obtain ⟨a, b, hab, ha, hb⟩ := (doubleStar_iff N o).mp hd
  exact hab ((huniq a ha).trans (huniq b hb).symm)

/-- Excluding the bad events really gives the manuscript's feasibility
predicate. Multi-star rows are restored by the already proved rank lemma. -/
theorem feasible_of_no_pairBad {I V : Type*} [Nonempty I]
    (N : V → NeighbourRow I) (o : I → Bool)
    (hgood : ∀ b c, b ≠ c → ¬ PairBad (N b) (N c) o) :
    Feasible (fun b => row (N b) o) := by
  classical
  have hnone : ∀ b, ¬ DirectOne (fun b => row (N b) o) b := by
    rintro b ⟨hb, c, hc, hpot⟩
    have hbc : b ≠ c := by
      intro heq
      subst c
      exact fixed_not_hasStar hc (oneStar_hasStar hb)
    apply hgood b c hbc
    refine ⟨not_doubleStar_of_oneStar (N b) o hb,
      not_doubleStar_of_fixed (N c) o hc, Or.inl ?_⟩
    exact (strictBelow_complete_iff (row (N b) o) (row (N c) o) false false).mpr
      ⟨hpot, fun _ => rfl, fun hs => False.elim (fixed_not_hasStar hc hs)⟩
  apply (feasible_iff_constraints _).mpr
  constructor
  · intro b c hb hc hpot
    have hs := (fixed_fixed_comparison hb hc false false).mpr hpot
    by_cases hbc : b = c
    · subst c
      exact 𝓥 _ (hs (Classical.arbitrary I))
    · exact hgood b c hbc ⟨not_doubleStar_of_fixed (N b) o hb,
        not_doubleStar_of_fixed (N c) o hc, Or.inl hs⟩
  · refine ⟨fun _ => false, ?_, ?_, ?_⟩
    · intro b hb
      exact False.elim (hnone b hb)
    · intro b hb
      rfl
    · intro b c hedge hb
      exact hb

noncomputable def badPairFamily {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (pair : Finset (Fin (2 * k))) : Finset (Counting.Orientations k) := by
  classical
  exact 𝒝.filter (fun o =>
    ∃ b ∈ pair, ∃ c ∈ pair, b ≠ c ∧ PairBad (N b) (N c) o)

theorem badPairFamily_pair {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (b c : Fin (2 * k)) (hbc : b ≠ c) :
    badPairFamily N {b, c} = badOrientations (N b) (N c) := by
  classical
  ext o
  simp only [badPairFamily, 𝒠, 𝒡, true_and, mem_badOrientations]
  constructor
  · rintro ⟨u, hu, v, hv, huv, hbad⟩
    simp only [𝒸, 𝒶] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hbad
    · exact (pairBad_swap _ _ _).mp hbad
    · exact False.elim (huv rfl)
  · intro hbad
    exact ⟨b, by simp, c, by simp, hbc, hbad⟩

/-- P01--P03: every set of 2k neighbourhood rows on a fixed k-pair
partition has a feasible orientation when k≥8. All row values are allowed,
including duplicate, empty and complete neighbourhoods. -/
theorem exists_feasible_orientation (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → NeighbourRow (Fin k)) :
    ∃ o : Counting.Orientations k, Feasible (fun b => row (N b) o) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hbound : ∀ pair ∈ (𝒝 : Finset (Fin (2 * k))).powersetCard 2,
      (badPairFamily N pair).card ≤ 2 := by
    intro pair hp
    obtain ⟨b, c, hbc, rfl⟩ := 𝓄.mp (𝒧.mp hp).2
    rw [badPairFamily_pair N b c hbc]
    exact bad_card_le_two (N b) (N c)
  obtain ⟨o, ho⟩ := Counting.exists_good_orientation k hk (badPairFamily N) hbound
  refine ⟨o, feasible_of_no_pairBad N o ?_⟩
  intro b c hbc hbad
  have hp : ({b, c} : Finset (Fin (2 * k))) ∈
      (𝒝 : Finset (Fin (2 * k))).powersetCard 2 := by
    apply 𝒧.mpr
    exact ⟨𝓐 _, by simp [hbc]⟩
  apply ho {b, c} hp
  rw [badPairFamily_pair N b c hbc]
  exact (mem_badOrientations (N b) (N c) o).mpr hbad


end Crown.Orientations

namespace Crown.Orders

open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def enumeration : List V := (𝒝 : Finset V).toList

theorem mem_enumeration (b : V) : b ∈ enumeration (V := V) := by
  simp [enumeration]

theorem enumeration_nodup : (enumeration (V := V)).Nodup := Finset.nodup_toList _

noncomputable def sortByKey {K : Type*} [LinearOrder K] (key : V → K) : List V :=
  (enumeration (V := V)).mergeSort (fun b c => key b ≤ key c)

theorem sortByKey_perm {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Perm enumeration := List.mergeSort_perm _ _

theorem sortByKey_nodup {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Nodup := (sortByKey_perm key).nodup_iff.mpr enumeration_nodup

theorem mem_sortByKey {K : Type*} [LinearOrder K] (key : V → K) (b : V) :
    b ∈ sortByKey key := (sortByKey_perm key).mem_iff.mpr (mem_enumeration b)

theorem sortByKey_pairwise {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Pairwise (fun b c => key b ≤ key c) := by
  let rel : V → V → Prop := fun b c => key b ≤ key c
  let : IsTrans V rel := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel enumeration

variable [DecidableEq V]

def Before (l : List V) (b c : V) : Prop := l.idxOf b < l.idxOf c

theorem key_le_of_before {K : Type*} [LinearOrder K] (key : V → K)
    (h : Before (sortByKey key) b c) : key b ≤ key c := by
  have hb := 𝓧.mpr (mem_sortByKey key b)
  have hc := 𝓧.mpr (mem_sortByKey key c)
  have hs := 𝓢.mp (sortByKey_pairwise key)
    _ _ hb hc h
  simpa using hs

omit [Fintype V] in
theorem before_or_before (l : List V) (hb : b ∈ l) (_hc : c ∈ l) (hbc : b ≠ c) :
    Before l b c ∨ Before l c b := by
  have hn : l.idxOf b ≠ l.idxOf c := fun h => hbc ((List.idxOf_inj hb).mp h)
  exact lt_or_gt_of_ne hn

variable {k : ℕ}

def rankSum (r : V → Ranks.CompletedRow (Fin k)) (b : V) : ℕ :=
  ∑ i, (r b i).val

noncomputable def firstKey (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) (b : V) :
    ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  toLex ((r b z).val, toLex (OrderDual.toDual (rankSum r b), enumeration.idxOf b))

noncomputable def firstOrder (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) : List V :=
  sortByKey (firstKey r z)

noncomputable def laterKey (r : V → Ranks.CompletedRow (Fin k))
    (z i : Fin k) (b : V) : ℕ ×ₗ ℕᵒᵈ :=
  toLex ((r b i).val, OrderDual.toDual ((firstOrder r z).idxOf b))

noncomputable def orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) : List V :=
  if i = z then firstOrder r z else sortByKey (laterKey r z i)

theorem orders_nodup (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) :
    (orders r z i).Nodup := by
  unfold orders firstOrder
  split <;> apply sortByKey_nodup

theorem mem_orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) (b : V) :
    b ∈ orders r z i := by
  unfold orders firstOrder
  split <;> apply mem_sortByKey

theorem first_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k)
    (h : Before (firstOrder r z) b c) :
    (r b z).val ≤ (r c z).val ∧
      ((r b z).val = (r c z).val → rankSum r c ≤ rankSum r b) := by
  have hh := key_le_of_before (firstKey r z) h
  have hh' := Prod.Lex.toLex_le_toLex'.mp hh
  refine ⟨hh'.1, ?_⟩
  intro he
  have hh'' := Prod.Lex.toLex_le_toLex'.mp (hh'.2 he)
  exact hh''.1

theorem later_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (sortByKey (laterKey r z i)) b c) :
    (r b i).val ≤ (r c i).val ∧
      ((r b i).val = (r c i).val →
        (firstOrder r z).idxOf c ≤ (firstOrder r z).idxOf b) := by
  exact Prod.Lex.toLex_le_toLex'.mp (key_le_of_before (laterKey r z i) h)

theorem coordinate_mono (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (orders r z i) b c) : r b i ≤ r c i := by
  by_cases hi : i = z
  · subst i
    have h' : Before (firstOrder r z) b c := by simpa [orders] using h
    exact (first_key_consequences r z h').1
  · have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h
    exact (later_key_consequences r z i h').1

/-- Constant relative order in all constructed permutations forces a strict
all-coordinate comparison. The strict sum argument needs a second coordinate. -/
theorem all_before_strict (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (z : Fin k) (h : ∀ i, Before (orders r z i) b c) : Ranks.StrictBelow (r b) (r c) := by
  have hz : Before (firstOrder r z) b c := by simpa [orders] using h z
  have hle : ∀ i, (r b i).val ≤ (r c i).val := fun i => coordinate_mono r z i (h i)
  have hstrict : ∀ i, i ≠ z → (r b i).val < (r c i).val := by
    intro i hi
    have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h i
    have he := (later_key_consequences r z i h').2
    change (firstOrder r z).idxOf b < (firstOrder r z).idxOf c at hz
    have hneq : (r b i).val ≠ (r c i).val := fun hh => (not_le_of_gt hz) (he hh)
    exact lt_of_le_of_ne (hle i) hneq
  have hzlt : (r b z).val < (r c z).val := by
    have hneq : (r b z).val ≠ (r c z).val := by
      intro he
      have hsumle := (first_key_consequences r z hz).2 he
      have hother : ∃ i : Fin k, i ≠ z := by
        by_cases hz0 : z = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hz0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
      obtain ⟨i, hi⟩ := hother
      have hsumlt : rankSum r b < rankSum r c :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, 𝒡 _, hstrict i hi⟩
      exact (not_le_of_gt hsumlt) hsumle
    exact lt_of_le_of_ne (hle z) hneq
  intro i
  by_cases hi : i = z
  · simpa [hi] using hzlt
  · exact hstrict i hi

/-- L04: actual permutations, nondecreasing in their own coordinates, with both
relative orders for each distinct pair. -/
theorem coordinate_orders (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (hn : ∀ b c, b ≠ c → ¬ Ranks.StrictBelow (r b) (r c)) :
    ∃ π : Fin k → List V,
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨orders r z, fun i => ⟨orders_nodup r z i, mem_orders r z i⟩,
    fun i b c h => coordinate_mono r z i h, ?_⟩
  have hex : ∀ b c, b ≠ c → ∃ i, Before (orders r z i) b c := by
    intro b c hbc
    by_contra! hnone
    have hall : ∀ i, Before (orders r z i) c b := by
      intro i
      exact (before_or_before _ (mem_orders r z i b) (mem_orders r z i c) hbc).resolve_left
        (hnone i)
    exact hn c b (Ne.symm hbc) (all_before_strict hk r z hall)
  intro b c hbc
  exact ⟨hex b c hbc, hex c b (Ne.symm hbc)⟩

/-- A feasible initial rank family supplies all rank and permutation data used
by the block construction, without an extra ordering hypothesis. -/
theorem feasible_coordinate_orders (hk : 2 ≤ k)
    (rows : V → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    ∃ (r : V → Ranks.CompletedRow (Fin k)) (π : Fin k → List V),
      (∀ b, Ranks.Completes (rows b) (r b)) ∧
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨π, hπ, hm, hb⟩ := coordinate_orders hk r (fun b c _ => hn b c)
  exact ⟨r, π, hr, hπ, hm, hb⟩


end Crown.Orders

/-!
# Uniform word representations

These definitions express the graph invariant used by Colbrook and Drysdale,
*Crown graphs maximise the representation number of bipartite graphs*.
The alternation relation concerns distinct vertices; a uniform representation
uses every vertex with positive multiplicity. Lists and simple graphs use
Mathlib's standard definitions.
-/

namespace Crown

/-- Restrict a word to two letters, retaining their original order. -/
def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b

/-- Two letters alternate when their restricted word has unequal neighbours. -/
def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)

/-- Every letter occurs exactly `k` times. Positivity is supplied by `Represents`. -/
def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k

/-- A positive uniform representation captures every edge and every nonedge. -/
def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)

/-- A graph has a representation in which every letter occurs `k` times. -/
def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w

/-- Existence of a positive uniform word representation. -/
def Representable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ k, KRepresentable G k

/-- Least positive uniform multiplicity, or zero for a nonrepresentable graph.
Results using this invariant must establish representability independently. -/
noncomputable def representationNumber {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : Representable G then Nat.find h else 0

/-- The crown has two sides of size `n`, with only equal-index cross edges deleted. -/
def crownGraph (n : ℕ) : SimpleGraph (Bool × Fin n) where
  Adj a b := a.1 ≠ b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Natural-number ceiling of division by four. -/
def quarterCeil (n : ℕ) : ℕ := (n + 3) / 4

/-- Natural-number ceiling of division by two. -/
def halfCeil (n : ℕ) : ℕ := (n + 1) / 2

/-- Exact crown value claimed in the manuscript, including all small orders. -/
def crownValue (n : ℕ) : ℕ :=
  if n ≤ 3 then 2 else if n = 4 then 3 else halfCeil n

end Crown

/-!
# Elementary properties of uniform representations

These lemmas connect positive multiplicity, least multiplicity and word length.
In particular the default zero value for a nonrepresentable graph never supplies
a representation or a spurious positive representation-number conclusion.
-/

namespace Crown

variable {V : Type*} [DecidableEq V]

theorem restrictPair_comm (w : List V) (a b : V) :
    restrictPair w a b = restrictPair w b a := by
  simp [restrictPair, or_comm]

theorem alternates_comm (w : List V) (a b : V) :
    Alternates w a b ↔ Alternates w b a := by
  rw [Alternates, Alternates, restrictPair_comm]

theorem kRepresentable_pos {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : 0 < k := by
  obtain ⟨w, hw⟩ := h
  exact hw.1

theorem representationNumber_spec {G : SimpleGraph V} (h : Representable G) :
    KRepresentable G (representationNumber G) := by
  classical
  simpa [representationNumber, h] using Nat.find_spec h

theorem representationNumber_pos {G : SimpleGraph V} (h : Representable G) :
    0 < representationNumber G :=
  kRepresentable_pos (representationNumber_spec h)

theorem representationNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : representationNumber G ≤ k := by
  classical
  have hex : Representable G := ⟨k, h⟩
  simpa [representationNumber, hex] using Nat.find_min' hex h

theorem representationNumber_eq_zero_iff {G : SimpleGraph V} :
    representationNumber G = 0 ↔ ¬Representable G := by
  classical
  constructor
  · intro hz hr
    have := representationNumber_pos hr
    omega
  · intro hr
    simp [representationNumber, hr]

theorem sum_counts [Fintype V] (w : List V) :
    (∑ v : V, w.count v) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [𝓿, 𝓈, ih]

theorem uniform_length [Fintype V] {k : ℕ} {w : List V}
    (h : Uniform k w) : w.length = 𝒜 V * k := by
  calc
    w.length = ∑ v : V, w.count v := (sum_counts w).symm
    _ = ∑ _v : V, k := 𝓙 rfl (fun v _ => h v)
    _ = 𝒜 V * k := by simp

theorem restrictPair_append (u w : List V) (a b : V) :
    restrictPair (u ++ w) a b = restrictPair u a b ++ restrictPair w a b := by
  simp [restrictPair]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : 𝓴 f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem alternates_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : 𝓴 f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, 𝓗, hf.ne_iff]

theorem isChain_of_sublist_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hc : List.IsChain R l₂) (h : l₁ <:+: l₂) : List.IsChain R l₁ := by
  rcases h with ⟨s, t, rfl⟩
  exact ((𝓮.mp hc).1 |> 𝓮.mp).2.1

/-- A repeated letter inside a restricted word prevents alternation. -/
theorem not_alternates_of_repeat {w : List V} {a b x : V}
    (h : [x, x] <:+: restrictPair w a b) : ¬Alternates w a b := by
  intro hc
  have hx := isChain_of_sublist_append hc h
  simp at hx

/-- A representing word transports along an equivalence of labelled graphs. -/
theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [𝒿 w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternates_map e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))


/-- Deletion of all letters outside a vertex predicate, with the retained
letters regarded as vertices of the induced graph. -/
def restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem map_restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) :
    (restrictVertices p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold restrictVertices
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem restrictPair_filter (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem alternates_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (restrictVertices p w) a b ↔ Alternates w a.val b.val := by
  rw [← alternates_map Subtype.val Subtype.val_injective, map_restrictVertices]
  simp only [Alternates, restrictPair_filter p w a.val b.val a.property b.property]

theorem count_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (restrictVertices p w).count a = w.count a.val := by
  rw [← 𝒿 (restrictVertices p w) Subtype.val
    Subtype.val_injective, map_restrictVertices]
  exact 𝓶 (by simp [a.property])

/-- Induced-subgraph deletion preserves the same positive multiplicity. -/
theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (restrictVertices p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (count_restrictVertices p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (restrictVertices p w) =
        @List.count _ Subtype.instBEq a (restrictVertices p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [alternates_restrictVertices]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem kRepresentable_induce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨restrictVertices p w, represents_induce hw p⟩


/-- Multiplicity one forces every distinct pair to be adjacent. -/
theorem one_uniform_complete {G : SimpleGraph V} (h : KRepresentable G 1) :
    ∀ a b, a ≠ b → G.Adj a b := by
  obtain ⟨w, hw⟩ := h
  have hnd : w.Nodup := List.nodup_iff_count.mpr (fun a => by rw [hw.2.1 a])
  intro a b hab
  apply (hw.2.2 a b hab).mpr
  exact (hnd.filter _).isChain

theorem two_le_representationNumber_of_nonedge {G : SimpleGraph V}
    (hr : Representable G) {a b : V} (hab : a ≠ b) (hn : ¬G.Adj a b) :
    2 ≤ representationNumber G := by
  have hp := representationNumber_pos hr
  have hs := representationNumber_spec hr
  by_contra h
  have he : representationNumber G = 1 := by omega
  rw [he] at hs
  exact hn (one_uniform_complete hs a b hab)


/-- A representation of a larger graph restricts along any induced embedding. -/
theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := kRepresentable_induce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)


/-- The least multiplicity gives the least length among all positive uniform
representations, with an attaining word. -/
theorem minimum_uniform_length [Fintype V] {G : SimpleGraph V}
    (hr : Representable G) :
    ∃ w, Represents G (representationNumber G) w ∧
      w.length = 𝒜 V * representationNumber G ∧
      ∀ k u, Represents G k u → w.length ≤ u.length := by
  obtain ⟨w, hw⟩ := representationNumber_spec hr
  refine ⟨w, hw, uniform_length hw.2.1, ?_⟩
  intro k u hu
  rw [uniform_length hw.2.1, uniform_length hu.2.1]
  exact Nat.mul_le_mul_left _ (representationNumber_le ⟨u, hu⟩)


end Crown

/-!
# The explicit five-gap word

The alphabet is the disjoint union of the paired part `Fin k × Bool` and
the other vertex part `B`.  Boolean `false` labels x and `true` labels y.
The definitions below are literally the words W_i, D_i and their concatenation
from equations (2.3)--(2.4) of the Colbrook–Drysdale manuscript, with zero-based
indices. The construction adapts the method of Mozhui and Krishna, Section 2,
*On the conjecture of the representation number of bipartite graphs*
(arXiv:2506.01057v1), as developed in that manuscript.
-/

namespace Crown.Blocks

open scoped BigOperators

variable {k : ℕ} {B : Type*} [DecidableEq B]

abbrev Alphabet (k : ℕ) (B : Type*) := Sum (Fin k × Bool) B

-- Use the equality test chosen by `Crown.Uniform`, including on the sum type.
local instance : BEq (Alphabet k B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Alphabet k B) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def x (i : Fin k) : Alphabet k B := Sum.inl (i, false)
def y (i : Fin k) : Alphabet k B := Sum.inl (i, true)

def gap (rank : B → Fin 5) (π : List B) (j : Fin 5) : List (Alphabet k B) :=
  (π.filter fun b => rank b = j).map Sum.inr

def block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    List (Alphabet k B) :=
  gap (fun b => r b i) (π i) 0 ++ [x i] ++
  gap (fun b => r b i) (π i) 1 ++ [y i] ++
  gap (fun b => r b i) (π i) 2 ++ [x i] ++
  gap (fun b => r b i) (π i) 3 ++ [y i] ++
  gap (fun b => r b i) (π i) 4

def retained (i : Fin k) : List (Fin k) :=
  (𝒪 k).filter fun j => j ≠ i ∧ j ≠ finRotate k i

def separator (i : Fin k) : List (Alphabet k B) :=
  (retained i).map y ++ (retained i).map x

def word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) :
    List (Alphabet k B) :=
  (𝒪 k).flatMap fun i => block r π i ++ separator i

theorem count_gap_left (rank : B → Fin 5) (π : List B) (j : Fin 5)
    (a : Fin k × Bool) : (gap rank π j).count (Sum.inl a) = 0 := by
  simp [gap, 𝓂]

theorem count_gap_right (rank : B → Fin 5) (π : List B) (j : Fin 5) (b : B) :
    (gap rank π j : List (Alphabet k B)).count (Sum.inr b) =
      if rank b = j then π.count b else 0 := by
  rw [gap, 𝒿 _ Sum.inr Sum.inr_injective]
  by_cases h : rank b = j
  · simp [h]
  · simp [h, 𝓂]

theorem count_block_left (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i).count (Sum.inl (j, side)) = if j = i then 2 else 0 := by
  simp only [block, 𝓅, count_gap_left]
  by_cases h : j = i
  · subst j
    cases side <;> simp [x, y]
  · cases side <;> simp [x, y, h, Ne.symm h]

theorem count_block_right (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (b : B) : (block r π i).count (Sum.inr b) = (π i).count b := by
  have hb : r b i = 0 ∨ r b i = 1 ∨ r b i = 2 ∨ r b i = 3 ∨ r b i = 4 := by
    have hv := (r b i).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hb with hb | hb | hb | hb | hb <;>
    simp [block, x, y, count_gap_right, hb]

theorem count_side_list (is : List (Fin k)) (a b : Bool) (j : Fin k) :
    (is.map (fun i => Sum.inl (i, a) : Fin k → Alphabet k B)).count (Sum.inl (j, b)) =
      if a = b then is.count j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases a <;> cases b <;> simp [ih, 𝓿]

theorem count_retained (i j : Fin k) :
    (retained i).count j = if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  simp only [retained]
  split_ifs with h
  · rw [𝓶 (by simpa only [decide_eq_true_eq] using h), List.count_finRange]
  · apply 𝓂.mpr
    simpa only [List.mem_filter, 𝒳, true_and, decide_eq_true_eq] using h

theorem count_separator_left (i j : Fin k) (side : Bool) :
    (separator i : List (Alphabet k B)).count (Sum.inl (j, side)) =
      if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  rw [separator, 𝓅]
  change ((retained i).map (fun j => Sum.inl (j, true) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) +
    ((retained i).map (fun j => Sum.inl (j, false) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) = _
  rw [count_side_list, count_side_list]
  cases side <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_add, add_zero, count_retained]

theorem count_separator_right (i : Fin k) (b : B) :
    (separator i : List (Alphabet k B)).count (Sum.inr b) = 0 := by
  simp [separator, x, y, 𝓂]

theorem rotate_ne (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split_ifs at hv with hi
    · simp [hi] at hv
      omega
    · omega

theorem count_block_separator_balance (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i ++ separator i).count (Sum.inl (j, side)) +
      (if j = finRotate k i then 1 else 0) = 1 + (if j = i then 1 else 0) := by
  have hi := rotate_ne hk i
  simp only [𝓅, count_block_left, count_separator_left]
  by_cases hji : j = i <;> by_cases hjr : j = finRotate k i <;>
    simp_all

theorem count_word_eq_sum (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a : Alphabet k B) :
    (word r π).count a = ∑ i : Fin k, (block r π i ++ separator i).count a := by
  rw [word, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange k)]
  simp

/-- Each letter has exactly k occurrences in the displayed construction.
Uniformity already holds for k = 2; the representation proof requires k ≥ 3. -/
theorem word_uniform (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k))
    (π : Fin k → List B) (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) :
    Crown.Uniform k (word r π) := by
  intro a
  rw [count_word_eq_sum]
  cases a with
  | inr b =>
    have hc : ∀ i, (block r π i ++ separator i).count (Sum.inr b) = 1 := by
      intro i
      simp only [𝓅, count_block_right, count_separator_right, Nat.add_zero]
      exact 𝒷 (hπ i).1 ((hπ i).2 b)
    simp [hc]
  | inl a =>
    obtain ⟨j, side⟩ := a
    have hs := 𝓙 (s₁ := 𝒝) (s₂ := 𝒝) rfl
      (fun i _ => count_block_separator_balance hk r π i j side)
    have hr : (∑ i : Fin k, if j = finRotate k i then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (finRotate k) (fun i => if j = i then (1 : ℕ) else 0)]
      simp
    rw [𝓈, 𝓈, hr] at hs
    have hone : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    have hj : (∑ i : Fin k, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [hone, hj] at hs
    omega

theorem restrictPair_cons (d : B) (l : List B) (b c : B) :
    Crown.restrictPair (d :: l) b c =
      if d = b ∨ d = c then d :: Crown.restrictPair l b c else Crown.restrictPair l b c := by
  simp [Crown.restrictPair, List.filter_cons]

theorem restrictPair_of_not_mem_left (l : List B) (b c : B) (hb : b ∉ l) :
    Crown.restrictPair l b c = l.filter (fun x => x = c) := by
  apply List.filter_congr
  intro d hd
  have hdb : d ≠ b := fun he => hb (he ▸ hd)
  simp [hdb]

/-- Restriction of a permutation to two distinct letters remembers their relative order. -/
theorem restrictPair_permutation (l : List B) (hn : l.Nodup) (b c : B)
    (hb : b ∈ l) (hc : c ∈ l) (hbc : b ≠ c) :
    Crown.restrictPair l b c = if l.idxOf b < l.idxOf c then [b, c] else [c, b] := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hdb : d = b
    · subst d
      have hcl : c ∈ l := (𝒼.mp hc).resolve_left (Ne.symm hbc)
      have ht : Crown.restrictPair l b c = [c] := by
        rw [restrictPair_of_not_mem_left l b c hn'.1, 𝓀, 𝒷 hn'.2 hcl]
        rfl
      simp [restrictPair_cons, ht, hbc]
    by_cases hdc : d = c
    · subst d
      have hbl : b ∈ l := (𝒼.mp hb).resolve_left hbc
      have ht : Crown.restrictPair l b c = [b] := by
        rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left l c b hn'.1, 𝓀, 𝒷 hn'.2 hbl]
        rfl
      simp [restrictPair_cons, ht, hbc.symm]
    · have hbl : b ∈ l := (𝒼.mp hb).resolve_left (Ne.symm hdb)
      have hcl : c ∈ l := (𝒼.mp hc).resolve_left (Ne.symm hdc)
      have hh := ih hn'.2 hbl hcl
      simpa [restrictPair_cons, Orders.Before, List.idxOf_cons, hdb, hdc,
        Ne.symm hdb, Ne.symm hdc] using hh

def buckets (rank : B → Fin 5) (l : List B) : List B :=
  l.filter (fun b => rank b = 0) ++ l.filter (fun b => rank b = 1) ++
    l.filter (fun b => rank b = 2) ++ l.filter (fun b => rank b = 3) ++
      l.filter (fun b => rank b = 4)

omit [DecidableEq B] in
/-- Nondecreasing ranks make the five rank classes consecutive subwords. -/
theorem buckets_eq (rank : B → Fin 5) (l : List B)
    (hs : l.Pairwise (fun b c => rank b ≤ rank c)) : buckets rank l = l := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp hs
    have hz : ∀ j : Fin 5, j < rank d → l.filter (fun b => rank b = j) = [] := by
      intro j hj
      apply List.filter_eq_nil_iff.mpr
      intro b hb he
      have he' : rank b = j := of_decide_eq_true he
      have hh := hd b hb
      rw [he'] at hh
      exact (not_le_of_gt hj) hh
    have hi := ih hl
    have hr : rank d = 0 ∨ rank d = 1 ∨ rank d = 2 ∨ rank d = 3 ∨ rank d = 4 := by
      have hv := (rank d).isLt
      simp only [Fin.ext_iff]
      omega
    conv_rhs => rw [← hi]
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [buckets, hr, hz]

theorem pairwise_of_before (l : List B) (hn : l.Nodup) (rank : B → Fin 5)
    (hm : ∀ b c, Orders.Before l b c → rank b ≤ rank c) :
    l.Pairwise (fun b c => rank b ≤ rank c) := by
  apply 𝓢.mpr
  intro i j hi hj hij
  apply hm
  simpa only [Orders.Before, hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij

def rightProjection (w : List (Alphabet k B)) : List B := w.filterMap Sum.getRight?

omit [DecidableEq B] in
theorem rightProjection_block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (hs : (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (block r π i) = π i := by
  simpa [rightProjection, block, gap, x, y, 𝓳, 𝓯,
    Sum.getRight?, 𝓆,
    buckets] using buckets_eq (fun b => r b i) (π i) hs

omit [DecidableEq B] in
theorem rightProjection_separator (i : Fin k) :
    rightProjection (separator i : List (Alphabet k B)) = [] := by
  simp [rightProjection, separator, x, y, 𝓳, 𝓆]

omit [DecidableEq B] in
theorem rightProjection_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (word r π) = (𝒪 k).flatMap π := by
  simp only [rightProjection, word, List.filterMap_flatMap]
  apply 𝓁
  intro i _
  change rightProjection (block r π i ++ separator i) = π i
  simp only [rightProjection, List.filterMap_append]
  change rightProjection (block r π i) ++ rightProjection (separator i) = π i
  rw [rightProjection_block r π i (hs i), rightProjection_separator, List.append_nil]

theorem restrictPair_rightProjection (w : List (Alphabet k B)) (b c : B) :
    Crown.restrictPair w (Sum.inr b) (Sum.inr c) =
      (Crown.restrictPair (rightProjection w) b c).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a => simpa [Crown.restrictPair, rightProjection, 𝓯] using ih
    | inr a =>
      by_cases h : a = b ∨ a = c <;>
        simp [Crown.restrictPair, rightProjection, h] at ih ⊢ <;> exact ih

omit [DecidableEq B] in
theorem block_infix_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : block r π i <:+: word r π := by
  obtain ⟨as, bs, he⟩ := List.mem_iff_append.mp (𝒳 i)
  refine ⟨as.flatMap (fun j => block r π j ++ separator j),
    separator i ++ bs.flatMap (fun j => block r π j ++ separator j), ?_⟩
  simp [word, he, List.flatMap_append, 𝓷]

theorem restrict_gap_left_pair (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a b : Fin k × Bool) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inl b) = [] := by
  simp [Crown.restrictPair, gap, 𝓾, 𝓆]

theorem different_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (s t : Bool) (hij : i ≠ j) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, s)) (Sum.inl (j, t)) := by
  have hr : Crown.restrictPair (block r π i) (Sum.inl (i, s)) (Sum.inl (j, t)) =
      [Sum.inl (i, s), Sum.inl (i, s)] := by
    simp only [block, Crown.restrictPair_append, restrict_gap_left_pair]
    cases s <;> cases t <;>
      simp [Crown.restrictPair, x, y, hij]
  apply Crown.not_alternates_of_repeat (x := Sum.inl (i, s))
  rw [← hr]
  exact 𝓰 _ (block_infix_word r π i)

def pairChunk (b c : B) (t : Bool) : List B := if t then [b, c] else [c, b]

omit [DecidableEq B] in
theorem pairChunk_front_eq (b c : B) (s t : Bool) (w : List B)
    (hc : (pairChunk b c s ++ pairChunk b c t ++ w).IsChain (· ≠ ·)) : s = t := by
  cases s <;> cases t <;> first | rfl | simp [pairChunk, 𝓇] at hc

omit [DecidableEq B] in
theorem pairChunks_same_head (b c : B) (t : Bool) (ts : List Bool)
    (hc : (pairChunk b c t ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·)) :
    ∀ u ∈ ts, u = t := by
  induction ts generalizing t with
  | nil => simp
  | cons s ts ih =>
    have he : t = s := pairChunk_front_eq b c t s (ts.flatMap (pairChunk b c))
      (by simpa only [List.flatMap_cons, 𝓷] using hc)
    have ht : (pairChunk b c s ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
      cases t <;> exact hc.tail.tail
    intro u hu
    rcases 𝒼.mp hu with hus | hu
    · exact hus.trans he.symm
    · exact (ih s ht u hu).trans he.symm

omit [DecidableEq B] in
theorem pairChunks_nonchain (b c : B) (ts : List Bool)
    (hf : false ∈ ts) (ht : true ∈ ts) :
    ¬ (ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
  intro hc
  cases ts with
  | nil => simp at hf
  | cons s ts =>
    have hh := pairChunks_same_head b c s ts hc
    cases s with
    | false => exact 𝓽 (hh true (by simpa using ht))
    | true => exact 𝓽 (hh false (by simpa using hf))

theorem permutations_nonedge (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates ((𝒪 k).flatMap π) b c := by
  let ts : List Bool := (𝒪 k).map fun i => decide ((π i).idxOf b < (π i).idxOf c)
  have hrestrict : Crown.restrictPair ((𝒪 k).flatMap π) b c =
      ts.flatMap (pairChunk b c) := by
    simp only [Crown.restrictPair, 𝓌, ts, List.flatMap_map]
    apply 𝓁
    intro i _
    simpa only [Crown.restrictPair, pairChunk, decide_eq_true_eq] using
      restrictPair_permutation (π i) (hπ i).1 b c ((hπ i).2 b) ((hπ i).2 c) hbc
  have htrue : true ∈ ts := by
    obtain ⟨i, hi⟩ := hf
    exact 𝓓.mpr ⟨i, 𝒳 i, decide_eq_true hi⟩
  have hfalse : false ∈ ts := by
    obtain ⟨i, hi⟩ := hr
    exact 𝓓.mpr ⟨i, 𝒳 i, decide_eq_false (not_lt_of_gt hi)⟩
  unfold Crown.Alternates
  rw [hrestrict]
  exact pairChunks_nonchain b c ts hfalse htrue

theorem right_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates (word r π) (Sum.inr b) (Sum.inr c) := by
  have hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i) :=
    fun i => pairwise_of_before (π i) (hπ i).1 (fun b => r b i) (hm i)
  unfold Crown.Alternates
  rw [restrictPair_rightProjection, rightProjection_word r π hs, 𝓗]
  simpa only [Sum.inr.injEq, ne_eq, Crown.Alternates] using permutations_nonedge π hπ b c hbc hf hr

theorem restrict_block_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) : Crown.restrictPair (block r π j) (x i) (y i) =
      if j = i then [x i, y i, x i, y i] else [] := by
  simp only [block, x, y, Crown.restrictPair_append, restrict_gap_left_pair]
  by_cases h : j = i
  · subst j
    simp [Crown.restrictPair]
  · simp [Crown.restrictPair, h]

theorem restrict_side_list (js : List (Fin k)) (side : Bool) (i : Fin k) :
    Crown.restrictPair (js.map (fun j => Sum.inl (j, side) : Fin k → Alphabet k B))
      (x i) (y i) = 𝓠 (js.count i) (Sum.inl (i, side)) := by
  cases side <;>
    simp [Crown.restrictPair, x, y, 𝓾, 𝓆, 𝓀, List.map_replicate]

theorem restrict_separator_same_pair (i j : Fin k) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (x i) (y i) =
      if i ≠ j ∧ i ≠ finRotate k j then [y i, x i] else [] := by
  rw [separator, Crown.restrictPair_append]
  change Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, true))) (x i) (y i) ++
    Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, false))) (x i) (y i) = _
  rw [restrict_side_list, restrict_side_list, count_retained]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, x, y, -finRotate_apply]

def pairTokens (i j : Fin k) : List Bool :=
  (if j = i then [true, true] else []) ++
    if i ≠ j ∧ i ≠ finRotate k j then [false] else []

theorem restrict_word_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : Crown.restrictPair (word r π) (x i) (y i) =
      ((𝒪 k).flatMap (pairTokens i)).flatMap (pairChunk (x i : Alphabet k B) (y i)) := by
  simp only [word, Crown.restrictPair, 𝓌, List.flatMap_assoc]
  apply 𝓁
  intro j _
  change Crown.restrictPair (block r π j ++ separator j) (x i) (y i) = _
  rw [Crown.restrictPair_append, restrict_block_same_pair, restrict_separator_same_pair]
  by_cases hj : j = i <;> by_cases hi : i ≠ j ∧ i ≠ finRotate k j <;>
    simp [pairTokens, pairChunk, hj, hi, -finRotate_apply]

theorem coordinate_avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, ha, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem same_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    ¬ Crown.Alternates (word r π) (x i) (y i) := by
  have ht : true ∈ (𝒪 k).flatMap (pairTokens i) := by
    exact 𝓻.mpr ⟨i, 𝒳 i, by simp [pairTokens]⟩
  have hf : false ∈ (𝒪 k).flatMap (pairTokens i) := by
    obtain ⟨j, hji, hjr⟩ := coordinate_avoiding_two hk i ((finRotate k).symm i)
    have hir : i ≠ finRotate k j := by
      intro he
      apply hjr
      rw [he, Equiv.symm_apply_apply]
    exact 𝓻.mpr ⟨j, 𝒳 j,
      by simp [pairTokens, hji, Ne.symm hji, hir, -finRotate_apply]⟩
  unfold Crown.Alternates
  rw [restrict_word_same_pair]
  exact pairChunks_nonchain (x i) (y i) _ hf ht

def RankAdjacent (q : Fin 5) (side : Bool) : Prop :=
  if side then q = 2 ∨ q = 3 else q = 1 ∨ q = 2

def beforeCount (q : Fin 5) (side : Bool) : ℕ :=
  (q.val + if side then 0 else 1) / 2

def crossLocal (q : Fin 5) (side : Bool) (a b : Alphabet k B) : List (Alphabet k B) := 𝓠 (beforeCount q side) a ++ [b] ++ 𝓠 (2 - beforeCount q side) a

theorem rank_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hq := q.isLt
  simp only [Fin.ext_iff]
  omega

omit [DecidableEq B] in
theorem crossLocal_edge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : RankAdjacent q side) : crossLocal q side a b = [a, b, a] := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount] at h ⊢

omit [DecidableEq B] in
theorem crossLocal_nonedge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : ¬ RankAdjacent q side) : ¬ (crossLocal q side a b).IsChain (· ≠ ·) := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount, 𝓇] at h ⊢

theorem restrict_gap_cross (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a : Fin k × Bool) (b : B) (hb : π.count b = 1) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inr b) =
      if rank b = q then [Sum.inr b] else [] := by
  rw [restrictPair_of_not_mem_left _ _ _ (by simp [gap]), 𝓀, count_gap_right]
  by_cases h : rank b = q <;> simp [h, hb]

theorem restrict_block_cross (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1) :
    Crown.restrictPair (block r π j) (Sum.inl (i, side)) (Sum.inr b) =
      if j = i then crossLocal (r b i) side (Sum.inl (i, side)) (Sum.inr b)
      else [Sum.inr b] := by
  simp only [block, Crown.restrictPair_append, restrict_gap_cross _ _ _ _ _ hb]
  by_cases hji : j = i
  · subst j
    rcases rank_cases (r b i) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, crossLocal, beforeCount]
  · rcases rank_cases (r b j) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, hji]

theorem restrict_separator_cross (i j : Fin k) (side : Bool) (b : B) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (Sum.inl (i, side)) (Sum.inr b) =
      if i ≠ j ∧ i ≠ finRotate k j then [Sum.inl (i, side)] else [] := by
  rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left _ _ _
    (by simp [separator, x, y]), 𝓀, count_separator_left]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, -finRotate_apply]

theorem cross_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : (π i).count b = 1)
    (hn : ¬ RankAdjacent (r b i) side) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  intro hc
  have hi := 𝓰
    (fun a => decide (a = Sum.inl (i, side) ∨ a = Sum.inr b)) (block_infix_word r π i)
  have hlocal := Crown.isChain_of_sublist_append hc hi
  change (Crown.restrictPair (block r π i) (Sum.inl (i, side)) (Sum.inr b)).IsChain (· ≠ ·) at hlocal
  rw [restrict_block_cross r π i i side b hb, if_pos rfl] at hlocal
  exact crossLocal_nonedge (r b i) side (Sum.inl (i, side)) (Sum.inr b) hn hlocal

def edgeCell (a b : Alphabet k B) (i j : Fin k) : List (Alphabet k B) :=
  if j = i then [a, b, a] else if i = finRotate k j then [b] else [b, a]

omit [DecidableEq B] in
theorem edgeCell_nonempty (a b : Alphabet k B) (i j : Fin k) : edgeCell a b i j ≠ [] := by
  unfold edgeCell
  split_ifs <;> simp

omit [DecidableEq B] in
theorem edgeCell_chain (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    (edgeCell a b i j).IsChain (· ≠ ·) := by
  unfold edgeCell
  split_ifs <;> simp [𝓇, hab, Ne.symm hab]

omit [DecidableEq B] in
theorem edgeCell_boundary (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    ∀ u ∈ (edgeCell a b i j).getLast?, ∀ v ∈ (edgeCell a b i (finRotate k j)).head?, u ≠ v := by
  by_cases hji : j = i
  · subst j
    have hi := rotate_ne hk i
    simp only [edgeCell, if_neg hi]
    split_ifs <;> simp [hab]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := Ne.symm (rotate_ne hk j)
      simp [edgeCell, hir, hjr, Ne.symm hab, -finRotate_apply]
    · simp only [edgeCell, if_neg hji, if_neg hir, if_neg (Ne.symm hir)]
      split_ifs <;> simp [hab]

theorem finRange_successor_chain (k : ℕ) :
    (𝒪 k).IsChain (fun i j => j = finRotate k i) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  simp only [List.length_finRange] at hn
  simp only [List.getElem_finRange]
  cases k with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega : n < m)).symm

omit [DecidableEq B] in
theorem edgeCells_chain (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i : Fin k) :
    ((𝒪 k).flatMap (edgeCell a b i)).IsChain (· ≠ ·) := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).mpr
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, _, rfl⟩ := 𝓓.mp hl
      exact edgeCell_chain a b hab i j
    · rw [𝓗]
      apply (finRange_successor_chain k).imp
      intro j l he
      subst l
      exact edgeCell_boundary hk a b hab i j
  · intro he
    obtain ⟨j, _, hj⟩ := 𝓓.mp he
    exact edgeCell_nonempty a b i j hj

theorem restrict_cell_edge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.restrictPair (block r π j ++ separator j) (Sum.inl (i, side)) (Sum.inr b) =
      edgeCell (Sum.inl (i, side)) (Sum.inr b) i j := by
  rw [Crown.restrictPair_append, restrict_block_cross r π i j side b hb,
    restrict_separator_cross]
  by_cases hji : j = i
  · subst j
    simp [edgeCell, crossLocal_edge _ _ _ _ he]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := fun hh => hji (hh.trans hir.symm)
      simp [edgeCell, hir, hjr, -finRotate_apply]
    · simp [edgeCell, hji, Ne.symm hji, hir, -finRotate_apply]

theorem cross_edge (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  have hw : Crown.restrictPair (word r π) (Sum.inl (i, side)) (Sum.inr b) =
      (𝒪 k).flatMap (edgeCell (Sum.inl (i, side)) (Sum.inr b) i) := by
    simp only [word, Crown.restrictPair, 𝓌]
    apply 𝓁
    intro j _
    exact restrict_cell_edge r π i j side b (hb j) he
  unfold Crown.Alternates
  rw [hw]
  exact edgeCells_chain hk _ _ (by simp) i

theorem cross_iff (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) ↔ RankAdjacent (r b i) side := by
  constructor
  · intro ha
    exact Classical.byContradiction (fun hn => cross_nonedge r π i side b (hb i) hn ha)
  · exact cross_edge hk r π i side b hb

theorem left_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a b : Fin k × Bool) (hab : a ≠ b) :
    ¬ Crown.Alternates (word r π) (Sum.inl a) (Sum.inl b) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hab rfl)
    · exact same_pair_nonedge hk r π i
    · rw [Crown.alternates_comm]
      exact same_pair_nonedge hk r π i
    · exact False.elim (hab rfl)
  · exact different_pair_nonedge r π i j s t hij

def rankGraph (r : B → Ranks.CompletedRow (Fin k)) : SimpleGraph (Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => RankAdjacent (r b p.1) p.2
    | Sum.inr b, Sum.inl p => RankAdjacent (r b p.1) p.2
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- L06--L07: the explicit construction represents the graph prescribed by
the completed ranks, and has exactly k occurrences of every vertex. -/
theorem word_represents_rankGraph (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (ho : ∀ b c, b ≠ c → (∃ i, Orders.Before (π i) b c) ∧
      (∃ i, Orders.Before (π i) c b)) :
    Crown.Represents (rankGraph r) k (word r π) := by
  have hk2 : 2 ≤ k := by omega
  have hc : ∀ b j, (π j).count b = 1 :=
    fun b j => 𝒷 (hπ j).1 ((hπ j).2 b)
  refine ⟨by omega, word_uniform hk2 r π hπ, ?_⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hn := left_pair_nonedge hk r π a b (fun he => hab (congrArg Sum.inl he))
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩
    | inr b => exact (cross_iff hk2 r π a.1 a.2 b (hc b)).symm
  | inr a =>
    cases b with
    | inl b =>
      rw [Crown.alternates_comm]
      exact (cross_iff hk2 r π b.1 b.2 a (hc a)).symm
    | inr b =>
      have hab' : a ≠ b := fun he => hab (congrArg Sum.inr he)
      have hn := right_pair_nonedge r π hπ hm a b hab' (ho a b hab').1 (ho a b hab').2
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩

/-- The graph of an initial rank table. Choosing zero for stars specifies
its adjacency only; it makes no assertion that this completion is feasible. -/
def initialRankGraph (rows : B → Ranks.InitialRow (Fin k)) : SimpleGraph (Alphabet k B) :=
  rankGraph (fun b => Ranks.complete (rows b) false)

theorem completion_preserves_adjacency (ρ : Ranks.InitialRow (Fin k))
    (r : Ranks.CompletedRow (Fin k)) (hr : Ranks.Completes ρ r) (i : Fin k) (side : Bool) :
    RankAdjacent (r i) side ↔ RankAdjacent (Ranks.complete ρ false i) side := by
  cases hi : ρ i with
  | none =>
    have he : r i = 0 ∨ r i = 4 := by simpa [hi] using hr i
    rcases he with he | he <;> cases side <;>
      simp [RankAdjacent, Ranks.complete, Ranks.completeEntry, hi, he]
  | some u =>
    have he : r i = Ranks.prescribed u := by simpa [hi] using hr i
    simp [Ranks.complete, Ranks.completeEntry, hi, he]

theorem completion_graph_eq (rows : B → Ranks.InitialRow (Fin k))
    (r : B → Ranks.CompletedRow (Fin k)) (hr : ∀ b, Ranks.Completes (rows b) (r b)) :
    rankGraph r = initialRankGraph rows := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact completion_preserves_adjacency (rows b) (r b) (hr b) a.1 a.2
  | inr a =>
    cases b with
    | inl b => exact completion_preserves_adjacency (rows a) (r a) (hr a) b.1 b.2
    | inr b => rfl

/-- A feasible oriented rank table gives a genuine k-uniform graph representation.
The vertex type contains every paired endpoint and every row label, including
distinct labels with identical rows. -/
theorem feasible_representable [Fintype B] (hk : 3 ≤ k)
    (rows : B → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    Crown.KRepresentable (initialRankGraph rows) k := by
  obtain ⟨r, π, hr, hπ, hm, ho⟩ := Orders.feasible_coordinate_orders (by omega : 2 ≤ k) rows hf
  rw [← completion_graph_eq rows r hr]
  exact ⟨word r π, word_represents_rankGraph hk r π hπ hm ho⟩


end Crown.Blocks

/-!
# Balanced bipartite graphs with at least sixteen vertices in each part

The raw adjacency bits remain unrestricted. The orientation supplied by
`Crown.Orientations` exchanges the two endpoints of selected pairs; the
explicit equivalence below transports the constructed word back to the
original graph. Thus no feasibility assumption occurs in the conclusion.
-/

namespace Crown.BalancedLarge

variable {k : ℕ} {B : Type*}

def bit (p : Bool × Bool) (side : Bool) : Bool := if side then p.2 else p.1

def rawGraph (N : B → Orientations.NeighbourRow (Fin k)) :
    SimpleGraph (Blocks.Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => bit (N b p.1) p.2 = true
    | Sum.inr b, Sum.inl p => bit (N b p.1) p.2 = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def endpointSwap (o : Fin k → Bool) : (Fin k × Bool) ≃ (Fin k × Bool) where
  toFun p := (p.1, xor p.2 (o p.1))
  invFun p := (p.1, xor p.2 (o p.1))
  left_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]
  right_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]

def alphabetSwap (o : Fin k → Bool) : Blocks.Alphabet k B ≃ Blocks.Alphabet k B :=
  Equiv.sumCongr (endpointSwap o) (Equiv.refl B)

theorem entry_adjacent : ∀ p : Bool × Bool, ∀ o s : Bool,
    Blocks.RankAdjacent (Ranks.completeEntry (Orientations.entry p o) false) s ↔
      bit p (xor s o) = true := by
  rintro ⟨a, b⟩ o s
  cases a <;> cases b <;> cases o <;> cases s <;>
    simp [Blocks.RankAdjacent, Ranks.completeEntry, Ranks.prescribed, Orientations.entry, bit]

theorem swap_adj (N : B → Orientations.NeighbourRow (Fin k)) (o : Fin k → Bool)
    (a b : Blocks.Alphabet k B) :
    (rawGraph N).Adj (alphabetSwap o a) (alphabetSwap o b) ↔
      (Blocks.initialRankGraph (fun b => Orientations.row (N b) o)).Adj a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact (entry_adjacent (N b a.1) (o a.1) a.2).symm
  | inr a =>
    cases b with
    | inl b => exact (entry_adjacent (N a b.1) (o b.1) b.2).symm
    | inr b => rfl

/-- P03 followed by the full block construction: every unrestricted
2k-row adjacency table has a k-uniform representative for k≥8. -/
theorem raw_representable (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (rawGraph N) k := by
  obtain ⟨o, ho⟩ := Orientations.exists_feasible_orientation k hk N
  obtain ⟨w, hw⟩ := Blocks.feasible_representable (by omega : 3 ≤ k)
    (fun b => Orientations.row (N b) o) ho
  exact ⟨w.map (alphabetSwap o), Crown.represents_equiv (alphabetSwap o) (swap_adj N o) hw⟩

/-- A bipartite graph with arbitrary Boolean adjacency matrix. -/
def matrixGraph {A B : Type*} (M : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj a b := match a, b with
    | Sum.inl a, Sum.inr b => M a b = true
    | Sum.inr b, Sum.inl a => M a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

noncomputable def pairEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2 * k) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

/-- Every bipartite graph with two labelled parts of size 2k is
k-representable when k≥8. No condition is imposed on its adjacency matrix. -/
theorem matrix_representable (k : ℕ) (hk : 8 ≤ k)
    (M : Fin (2 * k) → Fin (2 * k) → Bool) :
    Crown.KRepresentable (matrixGraph M) k := by
  let N : Fin (2 * k) → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (pairEquiv k (i, false)) b, M (pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (pairEquiv k) (Equiv.refl (Fin (2 * k)))
  obtain ⟨w, hw⟩ := raw_representable k hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.BalancedLarge

/-! Transport of the block construction along an arbitrary pairing of one
part of a bipartite graph. The feasibility hypothesis is explicit here;
the counting and certificate arguments supply it in the applications. -/

namespace Crown.PairingWords

open Crown.BalancedLarge

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] {k : ℕ}

def neighbours (p : (Fin k × Bool) ≃ A) (M : A → B → Bool) :
    B → Orientations.NeighbourRow (Fin k) :=
  fun b i => (M (p (i, false)) b, M (p (i, true)) b)

theorem of_feasible (hk : 3 ≤ k) (p : (Fin k × Bool) ≃ A)
    (M : A → B → Bool)
    (h : Ranks.Feasible (fun b => Orientations.row (neighbours p M b) (fun _ => false))) :
    KRepresentable (matrixGraph M) k := by
  classical
  obtain ⟨w, hw⟩ := Blocks.feasible_representable hk _ h
  have hr : KRepresentable (rawGraph (neighbours p M)) k :=
    ⟨w.map (alphabetSwap (fun _ => false)),
      represents_equiv (alphabetSwap (fun _ => false))
        (swap_adj (neighbours p M) (fun _ => false)) hw⟩
  obtain ⟨v, hv⟩ := hr
  let e := Equiv.sumCongr p (Equiv.refl B)
  refine ⟨v.map e, represents_equiv e ?_ hv⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.PairingWords

/-!
# Balanced six-by-six case via zero-completion (zeroRow) and 27 depth-2 cover trees

Every 6-by-6 Boolean bipartite matrix admits an oriented 3-pairing whose zero-completion
has no pairwise strict domination (`PairBad`). After discarding rows of degree <= 1 (which
are always MultiStar in every 3-pairing) and normalizing the two highest-degree distinct
rows by a coordinate permutation in S_6, all 27 canonical roots close by depth-2 multi-witness
cover trees checked purely in the Lean 4 kernel via `rfl`.
-/

namespace Crown.SixCover

open Crown.Ranks Crown.Orientations Crown.BalancedLarge Crown.PairingWords

mutual
  inductive CoverTree where
    | l (ps : List Nat)
    | b (pi : Nat) (kids : CoverKids)

  inductive CoverKids where
    | n
    | c (m : Nat) (t : CoverTree) (rest : CoverKids)
end

def all64 : Nat := 0xFFFFFFFFFFFFFFFF

def bitMask6 : Nat → Nat
  | 0 => 0xAAAAAAAAAAAAAAAA
  | 1 => 0xCCCCCCCCCCCCCCCC
  | 2 => 0xF0F0F0F0F0F0F0F0
  | 3 => 0xFF00FF00FF00FF00
  | 4 => 0xFFFF0000FFFF0000
  | 5 => 0xFFFFFFFF00000000
  | _ => 0

def nMask6 (a : Nat) : Nat := all64 ^^^ bitMask6 a

def rankPair (m a b : Nat) : Nat :=
  match m.testBit a, m.testBit b with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

def gtMaskPair (a b : Nat) : Nat → Nat
  | 0 => bitMask6 a ||| bitMask6 b
  | 1 => bitMask6 b
  | 2 => nMask6 a &&& bitMask6 b
  | _ => 0

def ltMaskPair (a b : Nat) : Nat → Nat
  | 1 => nMask6 a &&& nMask6 b
  | 2 => nMask6 b
  | 3 => bitMask6 a ||| nMask6 b
  | _ => 0

def badAdjTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat) : Nat :=
  let (a0, b0, a1, b1, a2, b2) := t
  let r0 := rankPair m a0 b0
  let r1 := rankPair m a1 b1
  let r2 := rankPair m a2 b2
  let stars := (if r0 == 0 then 1 else 0) + (if r1 == 0 then 1 else 0) + (if r2 == 0 then 1 else 0)
  if stars ≥ 2 then 0
  else
    let z0 := nMask6 a0 &&& nMask6 b0
    let z1 := nMask6 a1 &&& nMask6 b1
    let z2 := nMask6 a2 &&& nMask6 b2
    let nonMs := all64 ^^^ ((z0 &&& z1) ||| (z0 &&& z2) ||| (z1 &&& z2))
    let gt := gtMaskPair a0 b0 r0 &&& gtMaskPair a1 b1 r1 &&& gtMaskPair a2 b2 r2
    let lt := ltMaskPair a0 b0 r0 &&& ltMaskPair a1 b1 r1 &&& ltMaskPair a2 b2 r2
    (gt ||| lt) &&& nonMs

def popcount6 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0)

def canonM0 (d0 : Nat) : Nat :=
  (List.range 6).foldl (fun acc k => if 6 - d0 ≤ k then acc ||| (1 <<< k) else acc) 0

def canonM1 (d0 d1 a : Nat) : Nat :=
  (List.range 6).foldl (fun acc k =>
    if 6 - a ≤ k ∨ (6 - d0 - (d1 - a) ≤ k ∧ k < 6 - d0) then acc ||| (1 <<< k) else acc) 0

def canonAvail (d0 d1 a : Nat) : Nat :=
  let m0 := canonM0 d0
  let m1 := canonM1 d0 d1 a
  (List.range 64).foldl (fun acc m =>
    if m ≠ m0 ∧ m ≠ m1 ∧ 2 ≤ popcount6 m ∧ popcount6 m ≤ d1 then acc ||| (1 <<< m) else acc) 0

def clearBit (mask m : Nat) : Nat :=
  mask &&& (all64 ^^^ (1 <<< m))

def allBitsAux : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, mask, f => (if mask.testBit k then f k else true) && allBitsAux k mask f

def allBitsMask (mask : Nat) (f : Nat → Bool) : Bool :=
  allBitsAux 64 mask f

def removeKids (avail : Nat) : CoverKids → Nat
  | .n => avail
  | .c m _ rest => removeKids (clearBit avail m) rest
def pairingTuple (pi : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  if pi < 60 then
    if pi < 30 then
      if pi < 15 then
        if pi < 7 then
          if pi < 3 then
            if pi < 1 then
              (0,1,2,3,4,5)
            else
              if pi < 2 then
                (0,1,2,3,5,4)
              else
                (0,1,3,2,4,5)
          else
            if pi < 5 then
              if pi < 4 then
                (0,1,3,2,5,4)
              else
                (0,1,2,4,3,5)
            else
              if pi < 6 then
                (0,1,2,4,5,3)
              else
                (0,1,4,2,3,5)
        else
          if pi < 11 then
            if pi < 9 then
              if pi < 8 then
                (0,1,4,2,5,3)
              else
                (0,1,2,5,3,4)
            else
              if pi < 10 then
                (0,1,2,5,4,3)
              else
                (0,1,5,2,3,4)
          else
            if pi < 13 then
              if pi < 12 then
                (0,1,5,2,4,3)
              else
                (1,0,2,3,4,5)
            else
              if pi < 14 then
                (1,0,2,3,5,4)
              else
                (1,0,3,2,4,5)
      else
        if pi < 22 then
          if pi < 18 then
            if pi < 16 then
              (1,0,3,2,5,4)
            else
              if pi < 17 then
                (1,0,2,4,3,5)
              else
                (1,0,2,4,5,3)
          else
            if pi < 20 then
              if pi < 19 then
                (1,0,4,2,3,5)
              else
                (1,0,4,2,5,3)
            else
              if pi < 21 then
                (1,0,2,5,3,4)
              else
                (1,0,2,5,4,3)
        else
          if pi < 26 then
            if pi < 24 then
              if pi < 23 then
                (1,0,5,2,3,4)
              else
                (1,0,5,2,4,3)
            else
              if pi < 25 then
                (0,2,1,3,4,5)
              else
                (0,2,1,3,5,4)
          else
            if pi < 28 then
              if pi < 27 then
                (0,2,3,1,4,5)
              else
                (0,2,3,1,5,4)
            else
              if pi < 29 then
                (0,2,1,4,3,5)
              else
                (0,2,1,4,5,3)
    else
      if pi < 45 then
        if pi < 37 then
          if pi < 33 then
            if pi < 31 then
              (0,2,4,1,3,5)
            else
              if pi < 32 then
                (0,2,4,1,5,3)
              else
                (0,2,1,5,3,4)
          else
            if pi < 35 then
              if pi < 34 then
                (0,2,1,5,4,3)
              else
                (0,2,5,1,3,4)
            else
              if pi < 36 then
                (0,2,5,1,4,3)
              else
                (2,0,1,3,4,5)
        else
          if pi < 41 then
            if pi < 39 then
              if pi < 38 then
                (2,0,1,3,5,4)
              else
                (2,0,3,1,4,5)
            else
              if pi < 40 then
                (2,0,3,1,5,4)
              else
                (2,0,1,4,3,5)
          else
            if pi < 43 then
              if pi < 42 then
                (2,0,1,4,5,3)
              else
                (2,0,4,1,3,5)
            else
              if pi < 44 then
                (2,0,4,1,5,3)
              else
                (2,0,1,5,3,4)
      else
        if pi < 52 then
          if pi < 48 then
            if pi < 46 then
              (2,0,1,5,4,3)
            else
              if pi < 47 then
                (2,0,5,1,3,4)
              else
                (2,0,5,1,4,3)
          else
            if pi < 50 then
              if pi < 49 then
                (0,3,1,2,4,5)
              else
                (0,3,1,2,5,4)
            else
              if pi < 51 then
                (0,3,2,1,4,5)
              else
                (0,3,2,1,5,4)
        else
          if pi < 56 then
            if pi < 54 then
              if pi < 53 then
                (0,3,1,4,2,5)
              else
                (0,3,1,4,5,2)
            else
              if pi < 55 then
                (0,3,4,1,2,5)
              else
                (0,3,4,1,5,2)
          else
            if pi < 58 then
              if pi < 57 then
                (0,3,1,5,2,4)
              else
                (0,3,1,5,4,2)
            else
              if pi < 59 then
                (0,3,5,1,2,4)
              else
                (0,3,5,1,4,2)
  else
    if pi < 90 then
      if pi < 75 then
        if pi < 67 then
          if pi < 63 then
            if pi < 61 then
              (3,0,1,2,4,5)
            else
              if pi < 62 then
                (3,0,1,2,5,4)
              else
                (3,0,2,1,4,5)
          else
            if pi < 65 then
              if pi < 64 then
                (3,0,2,1,5,4)
              else
                (3,0,1,4,2,5)
            else
              if pi < 66 then
                (3,0,1,4,5,2)
              else
                (3,0,4,1,2,5)
        else
          if pi < 71 then
            if pi < 69 then
              if pi < 68 then
                (3,0,4,1,5,2)
              else
                (3,0,1,5,2,4)
            else
              if pi < 70 then
                (3,0,1,5,4,2)
              else
                (3,0,5,1,2,4)
          else
            if pi < 73 then
              if pi < 72 then
                (3,0,5,1,4,2)
              else
                (0,4,1,2,3,5)
            else
              if pi < 74 then
                (0,4,1,2,5,3)
              else
                (0,4,2,1,3,5)
      else
        if pi < 82 then
          if pi < 78 then
            if pi < 76 then
              (0,4,2,1,5,3)
            else
              if pi < 77 then
                (0,4,1,3,2,5)
              else
                (0,4,1,3,5,2)
          else
            if pi < 80 then
              if pi < 79 then
                (0,4,3,1,2,5)
              else
                (0,4,3,1,5,2)
            else
              if pi < 81 then
                (0,4,1,5,2,3)
              else
                (0,4,1,5,3,2)
        else
          if pi < 86 then
            if pi < 84 then
              if pi < 83 then
                (0,4,5,1,2,3)
              else
                (0,4,5,1,3,2)
            else
              if pi < 85 then
                (4,0,1,2,3,5)
              else
                (4,0,1,2,5,3)
          else
            if pi < 88 then
              if pi < 87 then
                (4,0,2,1,3,5)
              else
                (4,0,2,1,5,3)
            else
              if pi < 89 then
                (4,0,1,3,2,5)
              else
                (4,0,1,3,5,2)
    else
      if pi < 105 then
        if pi < 97 then
          if pi < 93 then
            if pi < 91 then
              (4,0,3,1,2,5)
            else
              if pi < 92 then
                (4,0,3,1,5,2)
              else
                (4,0,1,5,2,3)
          else
            if pi < 95 then
              if pi < 94 then
                (4,0,1,5,3,2)
              else
                (4,0,5,1,2,3)
            else
              if pi < 96 then
                (4,0,5,1,3,2)
              else
                (0,5,1,2,3,4)
        else
          if pi < 101 then
            if pi < 99 then
              if pi < 98 then
                (0,5,1,2,4,3)
              else
                (0,5,2,1,3,4)
            else
              if pi < 100 then
                (0,5,2,1,4,3)
              else
                (0,5,1,3,2,4)
          else
            if pi < 103 then
              if pi < 102 then
                (0,5,1,3,4,2)
              else
                (0,5,3,1,2,4)
            else
              if pi < 104 then
                (0,5,3,1,4,2)
              else
                (0,5,1,4,2,3)
      else
        if pi < 112 then
          if pi < 108 then
            if pi < 106 then
              (0,5,1,4,3,2)
            else
              if pi < 107 then
                (0,5,4,1,2,3)
              else
                (0,5,4,1,3,2)
          else
            if pi < 110 then
              if pi < 109 then
                (5,0,1,2,3,4)
              else
                (5,0,1,2,4,3)
            else
              if pi < 111 then
                (5,0,2,1,3,4)
              else
                (5,0,2,1,4,3)
        else
          if pi < 116 then
            if pi < 114 then
              if pi < 113 then
                (5,0,1,3,2,4)
              else
                (5,0,1,3,4,2)
            else
              if pi < 115 then
                (5,0,3,1,2,4)
              else
                (5,0,3,1,4,2)
          else
            if pi < 118 then
              if pi < 117 then
                (5,0,1,4,2,3)
              else
                (5,0,1,4,3,2)
            else
              if pi < 119 then
                (5,0,4,1,2,3)
              else
                (5,0,4,1,3,2)


def badAdjFast (pi m : Nat) : Nat := badAdjTuple (pairingTuple pi) m

def incOkAux (pi : Nat) : List Nat → Bool
  | [] => true
  | u :: us => us.all (fun v => !(badAdjFast pi u).testBit v) && incOkAux pi us

def incKill (pi : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => badAdjFast pi u ||| incKill pi us

def killWith (pi avail kInc m1 : Nat) : Nat :=
  if kInc.testBit m1 then avail else (kInc ||| badAdjFast pi m1) &&& avail

def interKillWith (avail m1 : Nat) : List (Nat × Nat) → Nat → Bool
  | [], acc => acc == 0
  | (pi, kInc) :: rest, acc =>
    let acc' := acc &&& killWith pi avail kInc m1
    if acc' == 0 then true else interKillWith avail m1 rest acc'

def checkLeaf2 (ps : List Nat) (inc : List Nat) (avail : Nat) : Bool :=
  !ps.isEmpty &&
  ps.all (fun pi => decide (pi < 120) && incOkAux pi inc) &&
  let pk := ps.map (fun pi => (pi, incKill pi inc &&& avail))
  allBitsMask avail (fun m1 => interKillWith avail m1 pk avail)

mutual
  def checkTree : CoverTree → List Nat → Nat → Nat → Bool
    | .l ps, inc, avail, r => decide (r ≤ 2) && checkLeaf2 ps inc avail
    | .b pi kids, inc, avail, r =>
      decide (pi < 120) && incOkAux pi inc &&
      let rem := removeKids avail kids
      ((incKill pi inc &&& rem) == 0) &&
      allBitsMask rem (fun m => (badAdjFast pi m &&& rem) == 0) &&
      checkKids kids inc avail r

  def checkKids : CoverKids → List Nat → Nat → Nat → Bool
    | .n, _, _, _ => true
    | .c m t rest, inc, avail, r =>
      decide (m < 64) && decide (0 < r) &&
      checkTree t (m :: inc) (clearBit avail m) (r - 1) &&
      checkKids rest inc (clearBit avail m) r
end
def tree_0 : CoverTree :=
  .b 0 (.c 17 (.b 1 (.c 5 (.l [3,12,13,14]) (.c 33 (.l [4,52,14]) (.c 36 (.l [3,25,12]) .n)))) (.c 20 (.b 2 (.c 24 (.l [24,1,15]) (.c 9 (.l [14,1,13,25]) .n))) (.c 5 (.b 2 (.c 9 (.l [12,38,15]) (.c 24 (.l [3,12,28]) .n))) .n)))

def tree_1 : CoverTree :=
  .b 0 (.c 42 (.b 3 (.c 21 (.l [4,25,45]) (.c 40 (.l [13,74,24]) (.c 41 (.l [63,35,60,1]) (.c 26 (.l [10,110,19]) (.c 38 (.l [10,63,85]) (.c 22 (.l [13,14,4]) (.c 9 (.l [45,5,7,39]) (.c 33 (.l [45,103,4]) .n))))))))) (.c 26 (.b 2 (.c 37 (.l [8,117,24]) (.c 24 (.l [9,25,16]) (.c 25 (.l [62,55,72]) (.c 22 (.l [6,62,109]) (.c 38 (.l [12,15,8]) (.c 9 (.l [41,9,7,38]) (.c 17 (.l [41,79,4]) .n)))))))) (.c 41 (.b 1 (.c 22 (.l [50,69,13,0]) (.c 25 (.l [22,48,4]) (.c 5 (.l [15,48,42]) (.c 33 (.l [50,17,8]) (.c 37 (.l [50,17,8]) (.c 36 (.l [50,69,4]) .n))))))) (.c 5 (.b 3 (.c 21 (.l [21,28,7]) (.c 9 (.l [65,12,7]) (.c 33 (.l [65,12,2]) (.c 40 (.l [49,12,2]) (.c 22 (.l [65,55,38]) (.c 38 (.l [83,10]) .n))))))) (.c 21 (.b 1 (.c 25 (.l [51,21,4]) (.c 37 (.l [74,17,33]) (.c 22 (.l [51,93,4]) (.c 33 (.l [12,2,39]) (.c 36 (.l [83,12,7]) .n)))))) (.c 38 (.b 0 (.c 49 (.l [9,117,1]) (.c 17 (.l [1,117,4]) (.c 20 (.l [1,117,4]) (.c 19 (.l [50,4]) .n))))) (.c 17 (.b 3 (.c 9 (.l [51,65,12]) (.c 33 (.l [4,65,12]) (.c 40 (.l [51,74,21]) (.c 22 (.l [51,65,4]) .n))))) (.c 20 (.b 3 (.c 22 (.l [51,65,4]) (.c 40 (.l [1,103,16]) (.c 9 (.l [22,1,24]) (.c 33 (.l [22,103,4]) .n))))) .n))))))))

def tree_2 : CoverTree :=
  .b 0 (.c 58 (.b 2 (.c 54 (.l [19,42,79,63]) (.c 46 (.l [15,94,98,42]) (.c 28 (.l [59,22,87,30]) (.c 42 (.l [103,43,60,3]) (.c 45 (.l [68,71,77,37,5]) (.c 9 (.l [93,37,7,14]) (.c 43 (.l [79,93,37,3]) (.c 24 (.l [12,117,7,15]) (.c 17 (.l [93,38,79,4]) (.c 25 (.l [38,89,27,10]) (.c 37 (.l [107,90,19,3]) (.c 11 (.l [107,62,19,12]) (.c 13 (.l [6,118,10]) (.c 19 (.l [103,118,78]) (.c 38 (.l [93,79,43]) (.c 22 (.l [6,37,7]) (.c 39 (.l [27,68,57]) .n)))))))))))))))))) (.c 45 (.b 0 (.c 46 (.l [39,45,32,35]) (.c 41 (.l [50,39,109,2]) (.c 52 (.l [3,68,86,41]) (.c 13 (.l [9,79,13,2]) (.c 28 (.l [7,78,13,1]) (.c 5 (.l [107,47,64]) (.c 17 (.l [98,58,56]) (.c 20 (.l [98,58,56]) (.c 43 (.l [98,1,22,7]) (.c 39 (.l [0,47,74,1]) (.c 42 (.l [38,47,79]) (.c 38 (.l [9,62,27]) (.c 26 (.l [9,62,27]) (.c 7 (.l [0,38,111]) (.c 21 (.l [107,51,16]) (.c 19 (.l [0,9,1]) .n))))))))))))))))) (.c 46 (.b 12 (.c 42 (.l [36,63,35,14]) (.c 52 (.l [15,102,42,56]) (.c 14 (.l [89,1,3,106]) (.c 6 (.l [19,1,62,3]) (.c 18 (.l [44,43,10]) (.c 20 (.l [19,93,3,13]) (.c 43 (.l [84,89,3,16]) (.c 57 (.l [19,114,18,118]) (.c 39 (.l [12,68,5]) (.c 41 (.l [62,118,65]) (.c 37 (.l [88,20,13]) (.c 25 (.l [88,20,49]) (.c 7 (.l [12,47,40]) (.c 22 (.l [93,37,4]) (.c 19 (.l [12,21,1]) .n)))))))))))))))) (.c 28 (.b 0 (.c 57 (.l [54,67,64,5]) (.c 20 (.l [30,64,82,1]) (.c 43 (.l [30,64,71,1,5]) (.c 39 (.l [9,43,40,3]) (.c 21 (.l [12,87,74,4]) (.c 26 (.l [9,43,16,0]) (.c 13 (.l [36,117,6]) (.c 5 (.l [36,117,2]) (.c 17 (.l [58,74,15]) (.c 41 (.l [54,78,11]) (.c 42 (.l [36,58,4]) (.c 38 (.l [9,10]) (.c 7 (.l [54,117]) (.c 19 (.l [0,9,1]) .n))))))))))))))) (.c 21 (.b 2 (.c 54 (.l [93,118,73,16]) (.c 42 (.l [103,58,88,40,11]) (.c 17 (.l [93,37,34]) (.c 22 (.l [107,44,89]) (.c 9 (.l [12,11,46]) (.c 25 (.l [27,89,44]) (.c 37 (.l [107,44,89]) (.c 13 (.l [2,79,43,5]) (.c 24 (.l [34,85,32]) (.c 38 (.l [34,69,43]) (.c 39 (.l [98,37,11,8,17]) (.c 11 (.l [2,107,6]) (.c 43 (.l [2,107,1]) .n)))))))))))))) (.c 41 (.b 99 (.c 22 (.l [99,67,102,17]) (.c 44 (.l [106,68,91]) (.c 20 (.l [78,15,31,1]) (.c 43 (.l [78,116,35]) (.c 42 (.l [42,35,116,1]) (.c 5 (.l [66,15,7]) (.c 17 (.l [66,15,58]) (.c 49 (.l [50,106,15]) (.c 11 (.l [99,50,14]) (.c 37 (.l [50,99,7]) (.c 50 (.l [106,1]) (.c 7 (.l [106,1]) .n))))))))))))) (.c 42 (.b 4 (.c 54 (.l [45,31,63]) (.c 44 (.l [92,102,59]) (.c 5 (.l [10,38,13]) (.c 50 (.l [82,88,26]) (.c 38 (.l [78,36,31]) (.c 9 (.l [45,82,71]) (.c 12 (.l [26,92,75]) (.c 13 (.l [103,92,49]) (.c 49 (.l [78,30,14]) (.c 51 (.l [74,92,3,14]) (.c 7 (.l [78,4,3]) (.c 23 (.l [4,78,2]) .n))))))))))))) (.c 26 (.b 0 (.c 5 (.l [61,12,11]) (.c 19 (.l [99,78,61]) (.c 17 (.l [98,61,12]) (.c 20 (.l [98,61,31]) (.c 13 (.l [9,61,31]) (.c 38 (.l [54,98,0]) (.c 7 (.l [54,85]) (.c 15 (.l [54,98,2]) (.c 43 (.l [98,55,15]) (.c 39 (.l [0,9,10]) .n))))))))))) (.c 38 (.b 0 (.c 17 (.l [117,36,1]) (.c 7 (.l [54,117,35]) (.c 5 (.l [117,36,11]) (.c 20 (.l [117,78,51]) (.c 49 (.l [9,117,5]) (.c 13 (.l [99,55,0]) (.c 19 (.l [99,40]) (.c 43 (.l [98,55,15]) (.c 51 (.l [99,54]) .n)))))))))) (.c 13 (.b 0 (.c 5 (.l [61,92,6]) (.c 17 (.l [61,92,5]) (.c 7 (.l [61,92,5]) (.c 20 (.l [61,103,51]) (.c 27 (.l [9,99,61,6]) (.c 43 (.l [51,117,103,3]) (.c 19 (.l [0,9,1]) (.c 39 (.l [0,9,1]) .n))))))))) (.c 43 (.b 107 (.c 39 (.l [98,61,7,13]) (.c 54 (.l [14,17,7,1]) (.c 9 (.l [93,17,7,14]) (.c 17 (.l [102,3,17]) (.c 24 (.l [102,3,17]) (.c 19 (.l [26,75,15]) (.c 25 (.l [14,3,4,18]) (.c 7 (.l [30,1]) .n))))))))) (.c 20 (.b 107 (.c 54 (.l [108,75,24]) (.c 17 (.l [61,51,4,3,13]) (.c 24 (.l [61,51,33]) (.c 39 (.l [65,51,7,24,10]) (.c 25 (.l [18,3,56,4]) (.c 9 (.l [93,13,7]) (.c 7 (.l [30,1]) .n)))))))) (.c 5 (.b 21 (.c 57 (.l [38,65,7]) (.c 6 (.l [61,66,7]) (.c 7 (.l [92,61,2]) (.c 22 (.l [37,38,7]) (.c 19 (.l [36,117,2]) (.c 39 (.l [92,3,13]) (.c 18 (.l [38,37,3]) .n)))))))) (.c 7 (.b 0 (.c 30 (.l [54,61,21]) (.c 39 (.l [0,61,1]) (.c 19 (.l [0,82,15]) (.c 17 (.l [38,61,1]) .n))))) (.c 19 (.b 0 (.c 54 (.l [50,75,21]) (.c 17 (.l [36,117,1]) (.c 39 (.l [0,9,13]) .n)))) (.c 39 (.b 0 (.c 17 (.l [92,61,1]) (.c 49 (.l [9,54,61]) .n))) (.c 17 (.b 21 (.c 57 (.l [38,65,1]) (.c 18 (.l [38,51,15]) (.c 22 (.l [38,51,23]) (.c 6 (.l [18,89,3]) .n))))) .n)))))))))))))))))

def tree_3 : CoverTree :=
  .b 0 (.c 47 (.b 0 (.c 31 (.l [16,23,9,10]) (.c 46 (.l [17,14,3,0]) (.c 38 (.l [15,1,12]) (.c 43 (.l [37,14,27,4,2]) (.c 15 (.l [13,18,74,7]) (.c 42 (.l [13,3,14]) (.c 53 (.l [41,38,24,3]) (.c 41 (.l [15,111,97,1]) (.c 29 (.l [16,47,10,19,0]) (.c 28 (.l [108,43,104,2]) (.c 13 (.l [61,12,1]) (.c 5 (.l [61,21,2,18]) (.c 52 (.l [61,8,11,2]) (.c 23 (.l [37,62,31,4]) (.c 20 (.l [108,8,11]) (.c 17 (.l [108,12,47]) (.c 7 (.l [54,111,44,2]) (.c 49 (.l [9,71,12]) (.c 21 (.l [44,111,27]) (.c 19 (.l [50,22,1]) .n))))))))))))))))))))) (.c 58 (.b 0 (.c 46 (.l [14,13,3]) (.c 43 (.l [14,39,73,13]) (.c 42 (.l [36,6,5,31]) (.c 31 (.l [21,22,2,8,3]) (.c 38 (.l [15,12,11]) (.c 28 (.l [87,15,97,2]) (.c 5 (.l [38,37,24]) (.c 17 (.l [38,37,27]) (.c 20 (.l [37,3,18]) (.c 45 (.l [38,41,31,13]) (.c 39 (.l [12,87,77,0]) (.c 41 (.l [42,118,15,1]) (.c 29 (.l [12,38,94,2]) (.c 23 (.l [38,118,12]) (.c 19 (.l [42,41,28]) (.c 15 (.l [38,45,72]) (.c 21 (.l [12,118,25]) (.c 13 (.l [61,12,5]) (.c 7 (.l [38,61,12]) .n)))))))))))))))))))) (.c 46 (.b 4 (.c 15 (.l [84,13,78,70,1]) (.c 45 (.l [71,64,75,3,1]) (.c 43 (.l [23,16,83,6,1]) (.c 44 (.l [19,38,75,12]) (.c 50 (.l [21,39,32,3]) (.c 28 (.l [43,60,74,12]) (.c 5 (.l [85,86,72]) (.c 9 (.l [85,86,75]) (.c 12 (.l [85,96,106,1]) (.c 7 (.l [102,86,15,3]) (.c 29 (.l [4,67,1,7]) (.c 23 (.l [8,90,44,1]) (.c 41 (.l [8,62,13,1]) (.c 51 (.l [89,10,76]) (.c 13 (.l [90,110,16]) (.c 11 (.l [98,89,0]) (.c 21 (.l [8,19]) (.c 49 (.l [4,98,3]) .n))))))))))))))))))) (.c 45 (.b 0 (.c 39 (.l [15,47,74,11,13]) (.c 29 (.l [115,112,4,6,3]) (.c 15 (.l [38,41,83,61,2]) (.c 43 (.l [37,67,77,68,6]) (.c 41 (.l [62,41,65,1,0]) (.c 13 (.l [71,37,101,7]) (.c 52 (.l [61,42,1,2,3]) (.c 38 (.l [43,117,38,55,0]) (.c 28 (.l [115,105,37]) (.c 5 (.l [38,37,28]) (.c 42 (.l [38,13,31,6]) (.c 20 (.l [115,37,105]) (.c 17 (.l [38,47,12]) (.c 21 (.l [111,66,21,8]) (.c 7 (.l [54,38,47]) (.c 23 (.l [54,47,73]) (.c 19 (.l [50,47,38]) .n)))))))))))))))))) (.c 39 (.b 0 (.c 23 (.l [113,114,52,53,7]) (.c 43 (.l [39,36,73,8,13]) (.c 15 (.l [12,22,75,39,0]) (.c 38 (.l [12,39,32,7]) (.c 7 (.l [19,39,103,20]) (.c 28 (.l [36,15,8,63]) (.c 5 (.l [12,22,7,2]) (.c 42 (.l [4,76,11,41,3]) (.c 20 (.l [8,15,97,3]) (.c 17 (.l [12,22,111]) (.c 19 (.l [50,16,49,3]) (.c 21 (.l [12,111,77]) (.c 49 (.l [9,61,33]) (.c 13 (.l [9,24,0]) (.c 41 (.l [0,106,7]) (.c 29 (.l [0,9,3]) .n))))))))))))))))) (.c 29 (.b 0 (.c 23 (.l [14,17,98,4,2]) (.c 59 (.l [91,64,53,57]) (.c 15 (.l [18,17,98,24,2]) (.c 28 (.l [71,36,22,2]) (.c 21 (.l [95,21,64,57]) (.c 42 (.l [38,24,58,3]) (.c 13 (.l [9,60,83,0]) (.c 38 (.l [9,60,83,0]) (.c 5 (.l [38,24,27]) (.c 17 (.l [38,52,83]) (.c 20 (.l [115,102,57,1]) (.c 7 (.l [106,39,88,109]) (.c 19 (.l [106,91,4]) (.c 41 (.l [0,52,18,2]) (.c 43 (.l [76,51,91,4]) .n)))))))))))))))) (.c 15 (.b 0 (.c 23 (.l [69,70,100,26,12]) (.c 43 (.l [41,42,72,80,1]) (.c 7 (.l [18,46,59,13]) (.c 13 (.l [45,65,11,1]) (.c 5 (.l [21,46,25,6]) (.c 26 (.l [9,104,3,44,2]) (.c 42 (.l [5,30,20,25]) (.c 28 (.l [50,1,16,5]) (.c 38 (.l [50,69,63]) (.c 20 (.l [51,22,97,5]) (.c 17 (.l [66,45,15]) (.c 19 (.l [50,69,3]) (.c 21 (.l [66,51,48]) (.c 41 (.l [50,0,14]) .n))))))))))))))) (.c 38 (.b 50 (.c 25 (.l [93,3,47,85,0]) (.c 42 (.l [60,43,73]) (.c 22 (.l [71,54,16]) (.c 44 (.l [19,62,72,1]) (.c 17 (.l [36,39,25]) (.c 43 (.l [113,114,60,35]) (.c 23 (.l [54,57,67]) (.c 5 (.l [15,12,11]) (.c 20 (.l [15,48,55]) (.c 7 (.l [54,12,118]) (.c 35 (.l [9,95,4]) (.c 13 (.l [9,95,1]) (.c 21 (.l [66,12,1]) .n)))))))))))))) (.c 28 (.b 18 (.c 61 (.l [115,78,88]) (.c 26 (.l [19,39,105,13]) (.c 56 (.l [113,5,64,2]) (.c 43 (.l [60,17,7,14]) (.c 24 (.l [23,5,64,0]) (.c 53 (.l [115,116,18]) (.c 42 (.l [60,67,13,23]) (.c 10 (.l [115,26,21]) (.c 18 (.l [115,26,20,0]) (.c 13 (.l [60,115,12]) (.c 37 (.l [89,30,21]) (.c 11 (.l [84,9]) .n))))))))))))) (.c 43 (.b 2 (.c 27 (.l [85,110,28,25,7]) (.c 31 (.l [14,17,7,31]) (.c 42 (.l [13,119,18,4]) (.c 11 (.l [37,93,27,38]) (.c 9 (.l [37,14,38,7,1]) (.c 24 (.l [37,102,101,4]) (.c 17 (.l [14,17,115]) (.c 19 (.l [26,20,25]) (.c 25 (.l [115,14,73]) (.c 49 (.l [6,37,26]) (.c 13 (.l [6,48,7]) (.c 37 (.l [2,107,4]) .n))))))))))))) (.c 42 (.b 38 (.c 30 (.l [42,13,24,8]) (.c 14 (.l [42,41,27]) (.c 21 (.l [23,6,16]) (.c 26 (.l [42,41,24]) (.c 20 (.l [14,13,3]) (.c 51 (.l [36,43,26,5]) (.c 12 (.l [14,13,3]) (.c 24 (.l [20,110,29]) (.c 35 (.l [14,119,13]) (.c 41 (.l [42,5]) (.c 13 (.l [90,3]) .n)))))))))))) (.c 23 (.b 106 (.c 53 (.l [62,65,7,21,2]) (.c 21 (.l [93,37,3,2]) (.c 5 (.l [93,47,83]) (.c 17 (.l [93,47,83]) (.c 20 (.l [26,31,108,1]) (.c 37 (.l [50,38,65]) (.c 49 (.l [54,93,43]) (.c 13 (.l [99,31,17]) (.c 11 (.l [54,106,14]) .n)))))))))) (.c 13 (.b 0 (.c 5 (.l [61,86,48,7]) (.c 59 (.l [61,118,103,7]) (.c 26 (.l [61,86,48,7]) (.c 7 (.l [61,86,48,7]) (.c 21 (.l [95,41,96]) (.c 41 (.l [15,9,1]) (.c 17 (.l [65,12,1]) (.c 20 (.l [65,24,1]) (.c 27 (.l [9,45,5]) (.c 19 (.l [99,45,15]) .n))))))))))) (.c 21 (.b 89 (.c 31 (.l [66,85,28]) (.c 50 (.l [62,28,17]) (.c 26 (.l [85,62,27]) (.c 34 (.l [18,8,7,21]) (.c 7 (.l [85,62,17]) (.c 18 (.l [41,115,4]) (.c 48 (.l [69,21,4]) (.c 41 (.l [113,8]) .n))))))))) (.c 20 (.b 89 (.c 31 (.l [30,22,51]) (.c 50 (.l [22,26,52]) (.c 26 (.l [85,78,3,16]) (.c 18 (.l [65,26,1]) (.c 48 (.l [65,26,1]) (.c 41 (.l [113,18,4]) (.c 7 (.l [23,60,3]) (.c 34 (.l [115,4,7]) .n))))))))) (.c 41 (.b 0 (.c 60 (.l [50,85,28]) (.c 52 (.l [42,41,24]) (.c 5 (.l [42,47,15]) (.c 17 (.l [42,47,15]) (.c 7 (.l [54,111,14]) (.c 19 (.l [50,22,1]) .n))))))) (.c 19 (.b 106 (.c 17 (.l [42,65,12]) (.c 49 (.l [50,38,22]) (.c 11 (.l [50,89,16]) (.c 5 (.l [26,45,15]) (.c 53 (.l [50,109,1]) (.c 37 (.l [50,22,4]) .n))))))) (.c 17 (.b 21 (.c 59 (.l [38,61,12]) (.c 57 (.l [38,61,12]) (.c 22 (.l [38,61,47]) (.c 18 (.l [38,61,43]) (.c 7 (.l [92,15,38]) (.c 6 (.l [89,38,27]) .n))))))) (.c 7 (.b 106 (.c 5 (.l [30,61,7]) (.c 37 (.l [30,22,7]) (.c 11 (.l [54,23,20]) (.c 53 (.l [54,46,7]) (.c 49 (.l [54,61,38]) .n)))))) (.c 5 (.b 21 (.c 59 (.l [24,30,7]) (.c 22 (.l [24,30,7]) (.c 57 (.l [38,61,12]) (.c 6 (.l [30,24,7]) (.c 18 (.l [30,61,7]) .n)))))) .n))))))))))))))))))))

def tree_4 : CoverTree :=
  .b 12 (.c 20 (.b 13 (.c 36 (.l [14,15,4]) .n)) .n)

def tree_5 : CoverTree :=
  .b 12 (.c 20 (.b 13 (.c 36 (.l [14,15,4]) .n)) .n)

def tree_6 : CoverTree :=
  .b 12 (.c 42 (.b 13 (.c 26 (.l [14,116,12]) (.c 36 (.l [23,60,6]) (.c 21 (.l [87,37,39]) (.c 41 (.l [63,15,1]) (.c 25 (.l [63,14,3]) .n)))))) (.c 20 (.b 13 (.c 26 (.l [19,61,10]) (.c 36 (.l [19,61,3]) (.c 21 (.l [37,71,42]) (.c 25 (.l [63,14,4]) (.c 41 (.l [63,15,1]) .n)))))) (.c 41 (.b 62 (.c 35 (.l [111,15,71]) (.c 37 (.l [111,67,62]) (.c 19 (.l [86,19,1]) .n)))) (.c 25 (.b 62 (.c 19 (.l [88,14,3]) (.c 35 (.l [92,110,0]) (.c 37 (.l [38,23,0]) .n)))) (.c 37 (.b 118 (.c 7 (.l [36,37,3]) (.c 11 (.l [36,67,0]) .n))) .n)))))

def tree_7 : CoverTree :=
  .b 12 (.c 42 (.b 13 (.c 26 (.l [16,117,19]) (.c 36 (.l [20,67,6]) (.c 41 (.l [17,63,16]) (.c 25 (.l [94,63,1]) (.c 21 (.l [17,36,2]) .n)))))) (.c 20 (.b 13 (.c 26 (.l [16,71,10]) (.c 36 (.l [40,67,3]) (.c 25 (.l [70,60,4]) (.c 21 (.l [17,2]) (.c 41 (.l [17,2]) .n)))))) (.c 41 (.b 62 (.c 35 (.l [118,16,19]) (.c 37 (.l [66,15]) (.c 19 (.l [66,15]) .n)))) (.c 25 (.b 21 (.c 49 (.l [62,94,23]) (.c 13 (.l [45,44,1]) .n))) (.c 37 (.b 21 (.c 49 (.l [36,37,3]) (.c 13 (.l [66,20,0]) .n))) .n)))))

def tree_8 : CoverTree :=
  .b 108 (.c 52 (.b 108 (.c 53 (.l [87,110,25,89,2]) (.c 10 (.l [95,82,48,19]) (.c 51 (.l [18,15,94,44,0]) (.c 26 (.l [86,61,48,19,4]) (.c 29 (.l [86,24,70,75,3]) (.c 45 (.l [65,86,11,2]) (.c 27 (.l [65,18,23,8]) (.c 30 (.l [65,69,8,0]) (.c 14 (.l [65,69,42]) (.c 21 (.l [69,46,13,11]) (.c 19 (.l [65,69,26]) (.c 13 (.l [65,69,38]) (.c 23 (.l [14,87,102,23,2]) (.c 15 (.l [108,110,0]) .n))))))))))))))) (.c 26 (.b 67 (.c 48 (.l [114,15,18,8]) (.c 14 (.l [95,118,70,77]) (.c 29 (.l [71,81,94,38,9,1]) (.c 43 (.l [71,78,77,13,15]) (.c 51 (.l [19,9,72,45,10]) (.c 53 (.l [43,90,46,50,2]) (.c 46 (.l [62,61,113,16,14]) (.c 21 (.l [114,19,69,8]) (.c 7 (.l [61,43,26,23]) (.c 35 (.l [71,118,70,106]) (.c 15 (.l [60,108,99,42]) (.c 23 (.l [43,38,97]) (.c 39 (.l [15,47,74,0]) .n)))))))))))))) (.c 53 (.b 70 (.c 51 (.l [89,3,2,5,15,19]) (.c 29 (.l [90,39,24,51,42]) (.c 12 (.l [89,38,77,43,26]) (.c 36 (.l [90,85,24,2]) (.c 28 (.l [87,110,97,67,26]) (.c 30 (.l [70,90,78,24]) (.c 27 (.l [90,85,24,98,11]) (.c 23 (.l [87,51,6,90,1]) (.c 39 (.l [70,94,78,114]) (.c 13 (.l [114,86,20,0]) (.c 19 (.l [87,42,98,1]) (.c 7 (.l [46,42,43]) (.c 15 (.l [70,42,74]) .n)))))))))))))) (.c 29 (.b 70 (.c 28 (.l [39,90,32,6]) (.c 27 (.l [93,3,9,11,43,4]) (.c 30 (.l [62,28,63,69,15]) (.c 12 (.l [94,84,33,7]) (.c 36 (.l [90,28,35,24]) (.c 49 (.l [114,87,17,6,1]) (.c 51 (.l [94,84,51,33,2]) (.c 23 (.l [86,51,7,4,6,13]) (.c 15 (.l [70,75,42,0]) (.c 19 (.l [94,91,82]) (.c 7 (.l [39,87,38,2]) (.c 39 (.l [70,111,33]) .n))))))))))))) (.c 27 (.b 23 (.c 18 (.l [65,62,8,10]) (.c 48 (.l [60,65,8,62]) (.c 14 (.l [89,91,99,96]) (.c 46 (.l [84,61,8,65,5]) (.c 19 (.l [60,65,8,1,3]) (.c 41 (.l [60,85,9,66]) (.c 15 (.l [14,105,50,46,9]) (.c 45 (.l [67,7,28,61,8]) (.c 23 (.l [89,14,97,4]) (.c 13 (.l [67,61,118,7]) (.c 21 (.l [89,84,8]) .n)))))))))))) (.c 45 (.b 63 (.c 36 (.l [65,62,7,2,3]) (.c 12 (.l [94,5,81,89]) (.c 14 (.l [70,87,5,2]) (.c 38 (.l [114,43,1,94]) (.c 13 (.l [114,94,1,2]) (.c 51 (.l [65,111,26,29,0]) (.c 21 (.l [114,66,4,2]) (.c 35 (.l [110,94,26,31]) (.c 19 (.l [90,15,1]) (.c 23 (.l [90,82,28]) .n))))))))))) (.c 51 (.b 23 (.c 48 (.l [65,60,70,0]) (.c 18 (.l [65,71,66,2]) (.c 14 (.l [89,69,24,1]) (.c 46 (.l [109,93,17,1]) (.c 19 (.l [109,93,15,3,13]) (.c 23 (.l [89,14,48]) (.c 21 (.l [89,93,48,1]) (.c 13 (.l [61,24,18]) (.c 15 (.l [14,108,24]) .n)))))))))) (.c 14 (.b 108 (.c 60 (.l [87,65,21,51]) (.c 10 (.l [89,66,43]) (.c 15 (.l [65,84,51,101]) (.c 13 (.l [65,69,90]) (.c 19 (.l [109,84,50,4]) (.c 21 (.l [89,46,1]) (.c 23 (.l [84,89,4]) .n)))))))) (.c 10 (.b 23 (.c 48 (.l [114,109,25,2]) (.c 46 (.l [63,89,90,0]) (.c 18 (.l [114,47,25,4]) (.c 13 (.l [114,47,25,10]) (.c 15 (.l [63,98,48,42,1]) (.c 19 (.l [109,67,51]) (.c 21 (.l [89,114,2]) (.c 23 (.l [89,87,30]) .n))))))))) (.c 19 (.b 84 (.c 43 (.l [65,69,4,1]) (.c 42 (.l [65,90,28]) (.c 35 (.l [65,69,67]) (.c 13 (.l [90,65,43]) (.c 37 (.l [113,90,3]) (.c 15 (.l [60,90,3,113]) (.c 39 (.l [109,66,51,15,8]) .n)))))))) (.c 21 (.b 71 (.c 48 (.l [114,84,28]) (.c 30 (.l [84,114,28]) (.c 23 (.l [89,43,72,1]) (.c 37 (.l [70,89,3]) (.c 7 (.l [84,39,93]) (.c 15 (.l [84,114,72,3]) (.c 39 (.l [39,85,11,12]) .n)))))))) (.c 13 (.b 108 (.c 34 (.l [110,69,7,0]) (.c 38 (.l [117,69,38]) (.c 35 (.l [65,93,2]) (.c 23 (.l [90,60,7,47]) (.c 39 (.l [61,15,0]) .n)))))) (.c 23 (.b 23 (.c 18 (.l [84,94,50,65]) (.c 48 (.l [84,28,50,1]) (.c 34 (.l [84,47,74]) (.c 38 (.l [113,84,4,14]) (.c 15 (.l [84,89,65,5]) (.c 46 (.l [23,89,1]) .n))))))) (.c 15 (.b 108 (.c 34 (.l [63,14,0]) (.c 35 (.l [61,65,9]) .n))) .n))))))))))))))

def tree_9 : CoverTree :=
  .b 108 (.c 30 (.b 108 (.c 10 (.l [38,37,43,19]) (.c 14 (.l [40,111,26,2]) (.c 52 (.l [86,85,60,9]) (.c 29 (.l [38,60,28,4,0]) (.c 26 (.l [84,61,39,0]) (.c 53 (.l [13,115,46,9]) (.c 23 (.l [40,14,87,4]) (.c 15 (.l [108,40,93]) (.c 27 (.l [108,84,40]) (.c 45 (.l [117,39,47]) (.c 21 (.l [84,40,48]) (.c 13 (.l [117,43]) (.c 19 (.l [117,43]) (.c 51 (.l [23,117,0]) .n))))))))))))))) (.c 10 (.b 15 (.c 44 (.l [38,37,27]) (.c 22 (.l [67,37,102,6]) (.c 40 (.l [116,42,12]) (.c 29 (.l [46,36,118,31]) (.c 45 (.l [39,26,25,13,0]) (.c 53 (.l [39,45,66,4]) (.c 57 (.l [95,113,54,53]) (.c 27 (.l [22,12,113]) (.c 25 (.l [109,70,92]) (.c 21 (.l [17,39,71]) (.c 37 (.l [13,109,38]) (.c 23 (.l [116,12,2]) (.c 39 (.l [116,109,0]) .n)))))))))))))) (.c 14 (.b 13 (.c 44 (.l [111,44,30,0]) (.c 26 (.l [95,41,92,43]) (.c 36 (.l [113,40,2]) (.c 29 (.l [70,69,3,43,0]) (.c 45 (.l [70,26,25,74]) (.c 57 (.l [65,66,51]) (.c 53 (.l [17,42,27,2]) (.c 25 (.l [44,65,18,46]) (.c 41 (.l [17,18,8]) (.c 21 (.l [17,18,8]) (.c 27 (.l [36,65,18]) (.c 43 (.l [17,65,60]) (.c 23 (.l [36,17,2]) .n)))))))))))))) (.c 53 (.b 112 (.c 57 (.l [87,110,113,69,0]) (.c 29 (.l [47,95,88,64,1]) (.c 45 (.l [37,42,67,68]) (.c 6 (.l [19,90,95,27]) (.c 22 (.l [88,37,119,6]) (.c 23 (.l [88,41,14,7]) (.c 51 (.l [116,88,52,0]) (.c 19 (.l [116,91,42,4]) (.c 25 (.l [88,46,24,3]) (.c 13 (.l [114,116,12]) (.c 27 (.l [88,19,26]) (.c 15 (.l [112,114,2]) .n))))))))))))) (.c 29 (.b 71 (.c 45 (.l [46,71,64,88,1]) (.c 46 (.l [60,44,94]) (.c 48 (.l [60,44,94,0]) (.c 15 (.l [84,20,108,27]) (.c 23 (.l [60,44,108,7]) (.c 27 (.l [93,64,7,92]) (.c 7 (.l [47,84,63,3]) (.c 37 (.l [67,87,0]) (.c 19 (.l [95,36,8]) (.c 39 (.l [47,39,35]) (.c 51 (.l [71,69,1]) .n)))))))))))) (.c 26 (.b 15 (.c 44 (.l [84,61,12]) (.c 22 (.l [61,84,39]) (.c 40 (.l [84,64,47]) (.c 27 (.l [84,61,12]) (.c 57 (.l [15,118,44,26]) (.c 25 (.l [46,88,31,10]) (.c 11 (.l [112,55,14]) (.c 21 (.l [112,118,2]) (.c 23 (.l [64,37,6]) (.c 15 (.l [15,39,41]) .n))))))))))) (.c 45 (.b 117 (.c 57 (.l [108,118,42,37]) (.c 15 (.l [40,61,13,2]) (.c 39 (.l [108,40,47,13]) (.c 7 (.l [108,43,62,2]) (.c 21 (.l [40,71,28,4]) (.c 25 (.l [119,108,20]) (.c 23 (.l [40,13,30]) (.c 27 (.l [117,119,0]) .n))))))))) (.c 21 (.b 17 (.c 52 (.l [69,44,19]) (.c 36 (.l [84,40,19]) (.c 25 (.l [44,84,46,12]) (.c 13 (.l [93,41,91,12]) (.c 49 (.l [84,113,13]) (.c 57 (.l [84,89,46,1]) (.c 27 (.l [84,44,85]) (.c 15 (.l [40,17,34]) (.c 51 (.l [112,113,1]) .n)))))))))) (.c 23 (.b 13 (.c 6 (.l [84,94,55,4,1]) (.c 44 (.l [84,88,37,4]) (.c 34 (.l [84,20,43]) (.c 36 (.l [84,20,117]) (.c 27 (.l [84,20,117,8]) (.c 50 (.l [84,64,37,7]) (.c 57 (.l [84,94,74,14]) (.c 41 (.l [41,84,23,14]) (.c 25 (.l [88,20,93]) .n)))))))))) (.c 13 (.b 117 (.c 15 (.l [117,60,16,0]) (.c 25 (.l [65,47,92]) (.c 57 (.l [117,110,1]) (.c 7 (.l [15,92,16]) (.c 27 (.l [117,20,9]) (.c 39 (.l [13,15,0]) .n))))))) (.c 15 (.b 108 (.c 34 (.l [40,60,0]) (.c 27 (.l [108,60,40,0]) (.c 35 (.l [61,17,65]) (.c 19 (.l [117,60,16,3]) (.c 51 (.l [108,13,18]) .n)))))) (.c 27 (.b 108 (.c 19 (.l [117,22,12]) (.c 40 (.l [23,84,8]) (.c 51 (.l [108,22,19]) (.c 41 (.l [22,84,50]) .n))))) (.c 51 (.b 108 (.c 56 (.l [117,23,3]) (.c 19 (.l [117,109,12]) (.c 40 (.l [23,13,0]) .n)))) (.c 19 (.b 22 (.c 54 (.l [117,35]) (.c 22 (.l [117,75]) (.c 40 (.l [109,13,4]) (.c 11 (.l [117,99]) .n))))) .n))))))))))))))

def tree_10 : CoverTree :=
  .b 38 (.c 59 (.b 67 (.c 55 (.l [7,41,22,69,21]) (.c 31 (.l [2,117,16,36,19]) (.c 47 (.l [3,37,23,70,4]) (.c 46 (.l [91,53,58,81,0]) (.c 41 (.l [91,68,57,0]) (.c 30 (.l [115,57,54,105,1]) (.c 29 (.l [119,88,82,81]) (.c 26 (.l [71,102,112,42]) (.c 25 (.l [115,64,53,1]) (.c 48 (.l [26,114,36,69]) (.c 40 (.l [59,89,105,38]) (.c 24 (.l [59,65,21,7]) (.c 14 (.l [91,103,65,8]) (.c 21 (.l [71,107,69,3]) (.c 35 (.l [71,103,65,4]) (.c 39 (.l [59,15,78,7]) (.c 23 (.l [30,60,66,2]) (.c 15 (.l [108,86,1,5]) (.c 7 (.l [26,86,117]) .n)))))))))))))))))))) (.c 55 (.b 43 (.c 31 (.l [0,116,20,60,23]) (.c 47 (.l [1,61,19,46,4]) (.c 46 (.l [87,29,34,80,2]) (.c 20 (.l [7,41,18,35]) (.c 37 (.l [87,45,108,97,2]) (.c 36 (.l [99,23,10,14]) (.c 30 (.l [111,110,30,117,2]) (.c 48 (.l [1,92,46,22]) (.c 29 (.l [118,31,104,90,0]) (.c 22 (.l [47,75,29,108]) (.c 21 (.l [111,41,84,52]) (.c 14 (.l [87,99,41,4]) (.c 35 (.l [47,99,41,4]) (.c 25 (.l [47,106,45,1]) (.c 43 (.l [35,13,74,7]) (.c 27 (.l [54,36,42,0]) (.c 15 (.l [112,90,3,9]) (.c 11 (.l [50,90,116]) .n))))))))))))))))))) (.c 47 (.b 39 (.c 31 (.l [4,84,22,38,0]) (.c 42 (.l [63,35,45,52,1]) (.c 37 (.l [70,32,45,2,0]) (.c 30 (.l [46,32,109,99,9]) (.c 36 (.l [27,44,9,60]) (.c 40 (.l [5,68,47,23]) (.c 29 (.l [114,27,100,66,0]) (.c 12 (.l [5,61,111,19]) (.c 14 (.l [46,51,25,109]) (.c 13 (.l [114,61,25,35]) (.c 22 (.l [114,108,98,20]) (.c 35 (.l [46,27,37,31]) (.c 25 (.l [46,27,44,5]) (.c 51 (.l [27,37,54,1]) (.c 27 (.l [34,86,40]) (.c 23 (.l [112,66,78]) (.c 19 (.l [40,10,86,1]) .n)))))))))))))))))) (.c 46 (.b 38 (.c 56 (.l [114,113,96,111,1]) (.c 45 (.l [39,47,40,83]) (.c 14 (.l [42,118,67,51,4]) (.c 38 (.l [39,36,32,98]) (.c 20 (.l [63,60,56,89]) (.c 24 (.l [47,88,39,1]) (.c 12 (.l [47,88,1,13]) (.c 21 (.l [62,114,69,3,14]) (.c 39 (.l [47,88,74,16]) (.c 43 (.l [63,60,56,5]) (.c 41 (.l [62,95,47,1]) (.c 13 (.l [86,47,83,1]) (.c 26 (.l [62,47,27]) (.c 35 (.l [47,119,84,0]) (.c 51 (.l [38,58,45]) (.c 19 (.l [42,1]) .n))))))))))))))))) (.c 45 (.b 38 (.c 52 (.l [46,35,56,71,1]) (.c 13 (.l [90,95,31,41,1]) (.c 41 (.l [39,26,100,68]) (.c 20 (.l [115,39,26,32]) (.c 24 (.l [94,44,19,10]) (.c 12 (.l [115,30,15,3]) (.c 26 (.l [62,46,99,2,0]) (.c 39 (.l [63,50,96,31]) (.c 43 (.l [115,30,64,1]) (.c 38 (.l [62,118,65,1]) (.c 14 (.l [66,115,116,3]) (.c 21 (.l [62,115,37]) (.c 35 (.l [115,94,30,0]) (.c 51 (.l [38,108,103]) (.c 19 (.l [90,3]) .n)))))))))))))))) (.c 12 (.b 38 (.c 31 (.l [6,36,15,67,1]) (.c 51 (.l [94,34,117,60]) (.c 20 (.l [67,112,101,27]) (.c 24 (.l [47,34,13,0]) (.c 38 (.l [71,118,36,35]) (.c 41 (.l [111,95,26,85]) (.c 21 (.l [115,112,3,2]) (.c 26 (.l [47,34,13,9]) (.c 23 (.l [47,103,84,7]) (.c 27 (.l [115,45,54,0]) (.c 39 (.l [87,36,65,7]) (.c 43 (.l [115,60,30,1]) (.c 19 (.l [94,36,50]) (.c 35 (.l [94,9,27]) .n))))))))))))))) (.c 24 (.b 66 (.c 44 (.l [47,44,34]) (.c 52 (.l [46,78,36,1]) (.c 31 (.l [70,36,78,56]) (.c 39 (.l [46,36,74,85]) (.c 20 (.l [70,35,32,3]) (.c 42 (.l [94,110,64,45]) (.c 13 (.l [118,110,36,29]) (.c 15 (.l [70,50,25,58]) (.c 23 (.l [111,68,74,8]) (.c 43 (.l [39,44,113,1]) (.c 51 (.l [118,54,88,0]) (.c 7 (.l [46,47,54]) (.c 35 (.l [46,4,36]) .n)))))))))))))) (.c 20 (.b 42 (.c 44 (.l [71,68,58]) (.c 31 (.l [46,60,74,32]) (.c 54 (.l [95,70,35,22]) (.c 43 (.l [71,64,26,31,4]) (.c 38 (.l [95,114,40,34]) (.c 13 (.l [119,114,60,53]) (.c 15 (.l [46,26,49,34]) (.c 27 (.l [115,44,78,4]) (.c 39 (.l [63,68,109,3]) (.c 51 (.l [119,30,51,1]) (.c 11 (.l [70,30,67]) (.c 35 (.l [70,8,60]) .n))))))))))))) (.c 51 (.b 38 (.c 28 (.l [43,60,107,108,1]) (.c 31 (.l [45,54,91,14,2]) (.c 35 (.l [94,107,36,106,39]) (.c 39 (.l [43,0,34,113,59]) (.c 43 (.l [95,26,93,6,61]) (.c 29 (.l [94,60,0,34,2]) (.c 30 (.l [94,50,93,92,48]) (.c 13 (.l [94,60,107,92,9]) (.c 14 (.l [94,50,34,30,1]) (.c 21 (.l [62,51,105,25,17]) (.c 26 (.l [62,61,80,9,6]) (.c 38 (.l [38,60,5,24]) (.c 41 (.l [38,26,22]) (.c 15 (.l [26,108,5]) .n))))))))))))))) (.c 43 (.b 71 (.c 31 (.l [46,74,20,18,6,1]) (.c 15 (.l [46,74,64,57,1]) (.c 39 (.l [39,4,35,46,83,33]) (.c 48 (.l [70,60,78,29]) (.c 27 (.l [67,109,55,26,19]) (.c 30 (.l [115,78,35,100,2]) (.c 14 (.l [115,26,69,110,29]) (.c 37 (.l [115,64,26,13,11]) (.c 25 (.l [115,31,60,5,7]) (.c 7 (.l [46,60,31]) (.c 19 (.l [91,20,5,8]) (.c 23 (.l [11,14,37]) .n))))))))))))) (.c 39 (.b 47 (.c 31 (.l [70,78,16,21,9,3]) (.c 15 (.l [70,78,40,33,3]) (.c 48 (.l [46,36,74,27]) (.c 23 (.l [43,113,31,50,19]) (.c 30 (.l [111,74,59,96,0]) (.c 14 (.l [111,50,45,114,53]) (.c 41 (.l [111,40,50,15,7]) (.c 21 (.l [111,55,36,10,11]) (.c 11 (.l [39,36,55,0]) (.c 19 (.l [87,16,10,4]) (.c 27 (.l [7,12,61]) .n)))))))))))) (.c 38 (.b 62 (.c 25 (.l [86,115,110,0]) (.c 42 (.l [90,118,78]) (.c 14 (.l [66,95,99]) (.c 22 (.l [66,114,55]) (.c 13 (.l [86,114,16]) (.c 37 (.l [66,95,59]) (.c 35 (.l [71,99,114]) (.c 19 (.l [66,10]) .n))))))))) (.c 41 (.b 42 (.c 44 (.l [62,111,26]) (.c 54 (.l [86,95,40]) (.c 13 (.l [86,95,31,0]) (.c 35 (.l [46,118,30]) (.c 11 (.l [66,11,9]) (.c 15 (.l [42,66,6]) (.c 21 (.l [66,11]) .n)))))))) (.c 13 (.b 38 (.c 21 (.l [90,118,55]) (.c 26 (.l [86,71,46]) (.c 14 (.l [42,95,93]) (.c 27 (.l [90,61,35]) (.c 19 (.l [90,118,31]) (.c 35 (.l [114,6,12]) .n))))))) (.c 14 (.b 38 (.c 26 (.l [42,95,41]) (.c 21 (.l [66,111,51]) (.c 23 (.l [42,51,45]) (.c 19 (.l [42,95,26]) (.c 35 (.l [46,21,2]) .n)))))) (.c 21 (.b 38 (.c 57 (.l [62,70,8,1]) (.c 26 (.l [62,47,27]) (.c 15 (.l [66,114,44]) (.c 35 (.l [115,92,39]) .n))))) (.c 26 (.b 38 (.c 54 (.l [42,114,4]) (.c 15 (.l [86,46,44]) (.c 35 (.l [47,68,39]) .n)))) (.c 35 (.b 0 (.c 28 (.l [47,9,40]) (.c 58 (.l [110,103,47]) (.c 5 (.l [70,45,31]) (.c 17 (.l [102,70,16]) (.c 42 (.l [102,119,36]) (.c 7 (.l [106,46,26,2]) (.c 19 (.l [119,50,4]) (.c 23 (.l [102,70,44]) .n))))))))) (.c 19 (.b 38 (.c 15 (.l [66,86]) .n)) .n)))))))))))))))))))

def tree_11 : CoverTree :=
  .b 0 .n

def tree_12 : CoverTree :=
  .b 0 .n

def tree_13 : CoverTree :=
  .b 0 .n

def tree_14 : CoverTree :=
  .b 0 (.c 41 (.b 1 (.c 42 (.l [46,119,4]) (.c 25 (.l [111,3,31]) (.c 26 (.l [118,19,2]) (.c 22 (.l [5,111,4]) .n))))) (.c 42 (.b 13 (.c 26 (.l [47,15,63]) (.c 25 (.l [94,7,2]) (.c 21 (.l [17,47,2]) .n)))) (.c 38 (.b 9 (.c 50 (.l [12,21,1]) (.c 14 (.l [12,20,3]) .n))) (.c 26 (.b 2 (.c 37 (.l [21,9,10]) (.c 22 (.l [12,2]) .n))) .n))))

def tree_15 : CoverTree :=
  .b 0 (.c 42 (.b 3 (.c 26 (.l [38,95,19]) (.c 38 (.l [63,87,1]) (.c 21 (.l [7,42,27]) (.c 22 (.l [13,38,2]) .n))))) (.c 26 (.b 2 (.c 22 (.l [62,111,0]) (.c 37 (.l [11,42,37]) (.c 38 (.l [12,39,3]) .n)))) (.c 38 (.b 1 (.c 22 (.l [66,12,7]) (.c 25 (.l [70,87,9]) .n))) (.c 41 (.b 1 (.c 25 (.l [2,42,7]) (.c 22 (.l [17,62,5]) .n))) .n))))

def tree_16 : CoverTree :=
  .b 0 (.c 41 (.b 1 (.c 42 (.l [3,70,4]) (.c 25 (.l [2,66,3]) (.c 26 (.l [118,11,2]) (.c 22 (.l [17,5,2]) .n))))) (.c 42 (.b 13 (.c 26 (.l [14,67,10]) (.c 25 (.l [94,7,2]) (.c 21 (.l [5,17,2]) .n)))) (.c 26 (.b 9 (.c 50 (.l [12,21,3]) (.c 14 (.l [12,21,2]) .n))) (.c 38 (.b 1 (.c 22 (.l [9,21]) (.c 25 (.l [21,9,3]) .n))) .n))))

def tree_17 : CoverTree :=
  .b 1 (.c 58 (.b 10 (.c 54 (.l [19,21,22,31,9]) (.c 9 (.l [95,88,13,11]) (.c 30 (.l [14,17,43,0,15]) (.c 46 (.l [15,21,47,1,14]) (.c 27 (.l [6,83,11,0]) (.c 53 (.l [31,17,30]) (.c 22 (.l [103,7,37,30]) (.c 25 (.l [22,31,45,2]) (.c 23 (.l [112,103,109,11]) (.c 29 (.l [10,83,2,7]) (.c 11 (.l [15,83,11]) (.c 21 (.l [79,112,2]) (.c 14 (.l [15,22,21]) (.c 15 (.l [15,3,41]) .n))))))))))))))) (.c 54 (.b 118 (.c 23 (.l [12,82,7,13,2]) (.c 39 (.l [13,106,11,12,3]) (.c 46 (.l [94,15,18,21,1]) (.c 57 (.l [67,106,65]) (.c 42 (.l [94,15,7,45]) (.c 27 (.l [71,106,117,91]) (.c 43 (.l [84,75,89,2]) (.c 29 (.l [94,50,18,0]) (.c 7 (.l [12,87,58]) (.c 25 (.l [94,21,99,7]) (.c 11 (.l [13,9,50,7]) (.c 15 (.l [12,17,54,0]) .n))))))))))))) (.c 57 (.b 7 (.c 27 (.l [2,10,23,50,6]) (.c 29 (.l [2,5,94,10]) (.c 45 (.l [3,9,118,6]) (.c 26 (.l [11,6,118,34,2]) (.c 30 (.l [65,23,50,9]) (.c 46 (.l [3,89,84,43]) (.c 39 (.l [11,51,117,1]) (.c 13 (.l [3,55,69]) (.c 38 (.l [11,83,58,5]) (.c 14 (.l [2,82,51,3]) (.c 15 (.l [3,107,75,1]) .n)))))))))))) (.c 27 (.b 0 (.c 43 (.l [2,10,23,55,65]) (.c 5 (.l [2,36,23,11]) (.c 46 (.l [36,27,111,65,19]) (.c 45 (.l [0,10,91,26,9]) (.c 41 (.l [2,35,113,54,3]) (.c 42 (.l [14,88,83,26]) (.c 7 (.l [9,0,22,21]) (.c 13 (.l [9,45,83]) (.c 38 (.l [9,50,34,7]) (.c 39 (.l [0,9,36]) (.c 15 (.l [0,2,30]) .n)))))))))))) (.c 30 (.b 0 (.c 26 (.l [12,43,103,112]) (.c 46 (.l [13,18,91,21,6]) (.c 5 (.l [12,26,17,6]) (.c 43 (.l [26,37,22,48,2]) (.c 39 (.l [13,106,45,0]) (.c 38 (.l [12,43,17,45,9]) (.c 42 (.l [14,94,26,17,45]) (.c 7 (.l [106,21,26]) (.c 41 (.l [106,115,30]) (.c 45 (.l [0,118,6]) .n))))))))))) (.c 5 (.b 0 (.c 39 (.l [13,27,11,3]) (.c 45 (.l [3,37,71,6]) (.c 38 (.l [12,35,69,7]) (.c 41 (.l [2,43,30,17]) (.c 43 (.l [6,3,89,2]) (.c 46 (.l [92,13,115,12]) (.c 26 (.l [2,35,30]) (.c 42 (.l [14,30,41]) .n))))))))) (.c 23 (.b 0 (.c 39 (.l [5,106,89,31]) (.c 46 (.l [1,92,89,37,25]) (.c 26 (.l [106,35,41]) (.c 45 (.l [5,106,55,26]) (.c 38 (.l [5,54,93,84]) (.c 41 (.l [7,106,41]) (.c 42 (.l [7,92,75]) (.c 43 (.l [7,51,26]) .n))))))))) (.c 29 (.b 82 (.c 21 (.l [1,9,103,14]) (.c 56 (.l [5,95,21,2]) (.c 22 (.l [5,30,76]) (.c 26 (.l [10,54,14]) (.c 43 (.l [3,5,2]) (.c 11 (.l [3,1,36]) (.c 15 (.l [82,50,34]) .n)))))))) (.c 22 (.b 5 (.c 21 (.l [51,89,41,69]) (.c 26 (.l [9,65,112]) (.c 25 (.l [58,65,0]) (.c 46 (.l [13,30]) (.c 14 (.l [13,75,26]) (.c 7 (.l [5,13,30]) (.c 15 (.l [13,75,30]) .n)))))))) (.c 25 (.b 82 (.c 21 (.l [27,58,45]) (.c 26 (.l [27,23,65,2]) (.c 43 (.l [3,45]) (.c 11 (.l [3,58,36]) (.c 13 (.l [82,3,45]) (.c 15 (.l [3,58,45]) .n))))))) (.c 26 (.b 15 (.c 10 (.l [10,41,2]) (.c 53 (.l [11,41,6]) (.c 21 (.l [11,41,12]) (.c 37 (.l [15,54,45,34,48]) (.c 11 (.l [15,10,0]) (.c 14 (.l [15,116,0]) .n))))))) (.c 42 (.b 1 (.c 7 (.l [82,34,14]) (.c 13 (.l [5,41,6]) (.c 15 (.l [3,58,45]) .n)))) (.c 7 (.b 1 (.c 46 (.l [82,17,12]) (.c 13 (.l [1,10,2]) .n))) (.c 13 (.b 1 (.c 43 (.l [5,83,2]) .n)) .n))))))))))))))

def tree_18 : CoverTree :=
  .b 10 (.c 30 (.b 108 (.c 10 (.l [38,37,43,19]) (.c 26 (.l [14,39,16,15]) (.c 14 (.l [18,17,0,3]) (.c 52 (.l [14,116,4,12,20]) (.c 29 (.l [38,40,72,2]) (.c 27 (.l [84,61,12,26,0]) (.c 21 (.l [40,19,2,8]) (.c 13 (.l [117,118,13]) (.c 19 (.l [117,118,13]) (.c 23 (.l [84,13,68,47]) (.c 53 (.l [115,39,12,6]) (.c 15 (.l [108,117,2]) (.c 45 (.l [117,63,22]) (.c 51 (.l [23,117,0]) .n))))))))))))))) (.c 54 (.b 19 (.c 46 (.l [13,14,7,62]) (.c 18 (.l [43,40,46,14]) (.c 57 (.l [67,69,101,7]) (.c 22 (.l [23,20,6,5]) (.c 25 (.l [109,46,20,18]) (.c 37 (.l [109,20,88,0]) (.c 19 (.l [60,17,55]) (.c 14 (.l [109,46,17,15]) (.c 13 (.l [116,55,14]) (.c 29 (.l [71,88,20,7]) (.c 45 (.l [116,55,22]) (.c 27 (.l [23,60,68,12]) (.c 15 (.l [116,84,10]) .n)))))))))))))) (.c 46 (.b 15 (.c 10 (.l [39,36,47,18]) (.c 57 (.l [91,93,105,3]) (.c 14 (.l [22,21,2,1]) (.c 25 (.l [108,47,21,14]) (.c 37 (.l [108,21,64,3]) (.c 11 (.l [84,13,79]) (.c 22 (.l [108,47,13,12]) (.c 21 (.l [112,79,14]) (.c 29 (.l [95,64,21,3]) (.c 53 (.l [112,79,23]) (.c 27 (.l [22,84,92,16]) (.c 23 (.l [112,60,11]) .n))))))))))))) (.c 9 (.b 3 (.c 26 (.l [68,55,69,2]) (.c 33 (.l [64,67,12]) (.c 29 (.l [55,64,66,2]) (.c 53 (.l [7,41,63,2]) (.c 27 (.l [22,55,18,7]) (.c 22 (.l [117,31,41]) (.c 38 (.l [15,40,11]) (.c 21 (.l [68,17,2]) (.c 35 (.l [68,65,0]) (.c 23 (.l [7,42,37]) (.c 39 (.l [22,116,12]) .n)))))))))))) (.c 25 (.b 10 (.c 50 (.l [64,115,21]) (.c 29 (.l [6,34,12,20]) (.c 11 (.l [88,115,44]) (.c 21 (.l [68,115,21]) (.c 22 (.l [65,31,21]) (.c 14 (.l [22,94,2,10]) (.c 51 (.l [31,65,21,11]) (.c 53 (.l [10,92,7,11]) (.c 23 (.l [6,94,44,7]) (.c 15 (.l [10,22,16]) .n))))))))))) (.c 22 (.b 19 (.c 57 (.l [6,59,89,0]) (.c 14 (.l [103,70,69,61]) (.c 29 (.l [6,59,16,2]) (.c 27 (.l [6,59,40,0]) (.c 53 (.l [47,13,107,6]) (.c 13 (.l [13,6,12]) (.c 37 (.l [23,44,65]) (.c 45 (.l [30,37,59]) (.c 15 (.l [14,37,40,30]) (.c 39 (.l [23,37,17]) .n))))))))))) (.c 14 (.b 15 (.c 57 (.l [79,26,46,1]) (.c 29 (.l [79,26,12,3]) (.c 27 (.l [83,2,36,0]) (.c 45 (.l [79,17,2]) (.c 21 (.l [79,17,2]) (.c 37 (.l [22,45,89]) (.c 53 (.l [79,109,17]) (.c 23 (.l [18,41,36,26]) (.c 39 (.l [22,41,13]) .n)))))))))) (.c 29 (.b 34 (.c 13 (.l [79,26,12,10]) (.c 52 (.l [79,30,35]) (.c 27 (.l [30,79,36]) (.c 23 (.l [30,55,16,7]) (.c 15 (.l [34,6,16]) (.c 51 (.l [34,83,35]) (.c 19 (.l [83,43,88]) .n)))))))) (.c 53 (.b 34 (.c 51 (.l [11,116,79]) (.c 23 (.l [116,107,31,8]) (.c 27 (.l [34,59,6]) (.c 13 (.l [39,79,6]) (.c 19 (.l [83,116,6]) (.c 15 (.l [39,27,17]) .n))))))) (.c 27 (.b 10 (.c 11 (.l [83,14,11]) (.c 50 (.l [22,30,36,2]) (.c 23 (.l [6,59,16,2]) (.c 15 (.l [10,30,16]) (.c 21 (.l [79,19,92]) .n)))))) (.c 11 (.b 34 (.c 19 (.l [83,112,26]) (.c 15 (.l [39,2,45]) (.c 13 (.l [71,13,92]) (.c 51 (.l [11,23,3]) (.c 23 (.l [19,7,13,2]) .n)))))) (.c 21 (.b 34 (.c 13 (.l [79,37,36]) (.c 23 (.l [19,30,20]) (.c 19 (.l [79,17,6]) (.c 51 (.l [11,79,12]) (.c 15 (.l [39,46,21]) .n)))))) (.c 23 (.b 35 (.c 17 (.l [43,112,20,1]) (.c 33 (.l [43,6,44]) (.c 15 (.l [6,17,57]) (.c 35 (.l [31,55,13]) (.c 43 (.l [35,19,13]) .n)))))) (.c 15 (.b 10 (.c 33 (.l [15,22,21]) (.c 37 (.l [3,79,17,12]) .n))) .n))))))))))))))

def tree_19 : CoverTree :=
  .b 0 .n

def tree_20 : CoverTree :=
  .b 0 .n

def tree_21 : CoverTree :=
  .b 0 .n

def tree_22 : CoverTree :=
  .b 0 (.c 26 (.b 2 (.c 42 (.l [6,32,7]) (.c 22 (.l [9,111,12]) (.c 37 (.l [8,11,3]) (.c 38 (.l [8,34,3]) .n))))) (.c 42 (.b 3 (.c 38 (.l [5,87,12]) (.c 21 (.l [4,7,2]) (.c 22 (.l [4,30,2]) .n)))) (.c 38 (.b 1 (.c 22 (.l [50,9,0]) (.c 25 (.l [50,51,3]) .n))) (.c 41 (.b 1 (.c 25 (.l [51,2,1]) (.c 22 (.l [17,51,2]) .n))) .n))))

def tree_23 : CoverTree :=
  .b 1 (.c 42 (.b 5 (.c 50 (.l [13,73,32]) (.c 26 (.l [10,37,1]) (.c 14 (.l [74,75,0]) (.c 25 (.l [59,75,0]) .n))))) (.c 25 (.b 8 (.c 49 (.l [9,50,3]) (.c 50 (.l [21,32,7]) (.c 22 (.l [9,24,1]) .n)))) (.c 26 (.b 12 (.c 37 (.l [118,37,8]) (.c 41 (.l [41,11]) .n))) (.c 22 (.b 5 (.c 50 (.l [17,13,8]) (.c 14 (.l [12,16,8]) .n))) .n))))

def tree_24 : CoverTree :=
  .b 0 (.c 41 (.b 1 (.c 42 (.l [3,41,4]) (.c 25 (.l [48,61,2]) (.c 22 (.l [118,50,4]) (.c 26 (.l [41,10]) .n))))) (.c 42 (.b 13 (.c 26 (.l [24,27,4]) (.c 21 (.l [94,36,1]) (.c 25 (.l [45,3]) .n)))) (.c 26 (.b 9 (.c 50 (.l [12,21,3]) (.c 14 (.l [8,0]) .n))) (.c 38 (.b 1 (.c 22 (.l [9,20]) (.c 25 (.l [21,9,3]) .n))) .n))))

def tree_25 : CoverTree :=
  .b 0 .n

def tree_26 : CoverTree :=
  .b 0 .n

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_0_ok : checkTree tree_0 [63,48] 1194019133032 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_1_ok : checkTree tree_1 [63,56] 6499754791829224 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_2_ok : checkTree tree_2 [63,60] 540291211353587432 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_3_ok : checkTree tree_3 [63,62] 4611686014132354792 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_4_ok : checkTree tree_4 [62,33] 282660405909096 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_5_ok : checkTree tree_5 [62,48] 1194019133032 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_6_ok : checkTree tree_6 [62,49] 77994398876335848 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_7_ok : checkTree tree_7 [62,56] 6499754791829224 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_8_ok : checkTree tree_8 [62,57] 1549097527884578536 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_9_ok : checkTree tree_9 [62,60] 540291211353587432 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_10_ok : checkTree tree_10 [62,61] 2305843004918660840 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_11_ok : checkTree tree_11 [60,3] 282668995843680 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_12_ok : checkTree tree_12 [60,34] 282651815974504 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_13_ok : checkTree tree_13 [60,48] 1194019133032 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_14_ok : checkTree tree_14 [60,35] 78557314470018792 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_15_ok : checkTree tree_15 [60,50] 77431448922914536 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_16_ok : checkTree tree_16 [60,56] 6499754791829224 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_17_ok : checkTree tree_17 [60,51] 538039411539902184 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_18_ok : checkTree tree_18 [60,58] 252060835201875688 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_19_ok : checkTree tree_19 [56,6] 282668995843624 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_20_ok : checkTree tree_20 [56,36] 282600276366952 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_21_ok : checkTree tree_21 [56,48] 1194019133032 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_22_ok : checkTree tree_22 [56,7] 6499754791829096 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_23_ok : checkTree tree_23 [56,38] 6499479913922280 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_24_ok : checkTree tree_24 [56,52] 1996155164458728 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_25_ok : checkTree tree_25 [48,12] 1194019128936 4 = true := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem tree_26_ok : checkTree tree_26 [48,40] 94507505256 4 = true := rfl

-- Root dispatch table for all 27 canonical (d0, d1, a) triples:
theorem check_canon_root (d0 d1 a : Nat) (hd0 : 2 ≤ d0) (hd0le : d0 ≤ 6)
    (hd1 : 2 ≤ d1) (hd1le : d1 ≤ d0) (ha_le1 : a ≤ d0) (ha_le2 : a ≤ d1)
    (ha_ge : d1 ≤ a + (6 - d0)) (hne : ¬(a = d0 ∧ d1 = a)) :
    ∃ tr : CoverTree, checkTree tr [canonM0 d0, canonM1 d0 d1 a] (canonAvail d0 d1 a) 4 = true := by
  have hmem : (d0, d1, a) ∈
      [(6,2,2),(6,3,3),(6,4,4),(6,5,5),(5,2,1),(5,2,2),(5,3,2),(5,3,3),(5,4,3),(5,4,4),(5,5,4),
       (4,2,0),(4,2,1),(4,2,2),(4,3,1),(4,3,2),(4,3,3),(4,4,2),(4,4,3),
       (3,2,0),(3,2,1),(3,2,2),(3,3,0),(3,3,1),(3,3,2),(2,2,0),(2,2,1)] := by
    interval_cases d0 <;> interval_cases d1 <;> interval_cases a <;> first | omega | decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨tree_0, tree_0_ok⟩
  · exact ⟨tree_1, tree_1_ok⟩
  · exact ⟨tree_2, tree_2_ok⟩
  · exact ⟨tree_3, tree_3_ok⟩
  · exact ⟨tree_4, tree_4_ok⟩
  · exact ⟨tree_5, tree_5_ok⟩
  · exact ⟨tree_6, tree_6_ok⟩
  · exact ⟨tree_7, tree_7_ok⟩
  · exact ⟨tree_8, tree_8_ok⟩
  · exact ⟨tree_9, tree_9_ok⟩
  · exact ⟨tree_10, tree_10_ok⟩
  · exact ⟨tree_11, tree_11_ok⟩
  · exact ⟨tree_12, tree_12_ok⟩
  · exact ⟨tree_13, tree_13_ok⟩
  · exact ⟨tree_14, tree_14_ok⟩
  · exact ⟨tree_15, tree_15_ok⟩
  · exact ⟨tree_16, tree_16_ok⟩
  · exact ⟨tree_17, tree_17_ok⟩
  · exact ⟨tree_18, tree_18_ok⟩
  · exact ⟨tree_19, tree_19_ok⟩
  · exact ⟨tree_20, tree_20_ok⟩
  · exact ⟨tree_21, tree_21_ok⟩
  · exact ⟨tree_22, tree_22_ok⟩
  · exact ⟨tree_23, tree_23_ok⟩
  · exact ⟨tree_24, tree_24_ok⟩
  · exact ⟨tree_25, tree_25_ok⟩
  · exact ⟨tree_26, tree_26_ok⟩

/-! Soundness of bitmask encoding, `badAdjTuple`, `checkTree`, and S_6 root symmetry breaking. -/

def validTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a0, b0, a1, b1, a2, b2) := t
  let l := [a0, b0, a1, b1, a2, b2]
  l.all (fun x => decide (x < 6)) && l.Nodup

theorem all_pairings_valid :
    (List.range 120).all (fun pi => validTuple (pairingTuple pi)) = true := by
  decide

theorem pairingTuple_valid {pi : Nat} (hpi : pi < 120) : validTuple (pairingTuple pi) = true := by
  have h := List.all_eq_true.mp all_pairings_valid pi (List.mem_range.mpr hpi)
  exact h

private theorem bitMask6_testBit (a : Fin 6) (m : Fin 64) :
    (bitMask6 a.val).testBit m.val = m.val.testBit a.val := by
  revert a m; decide

private theorem all64_testBit (m : Fin 64) : all64.testBit m.val = true := by
  revert m; decide

private theorem nMask6_testBit (a : Fin 6) (m : Fin 64) :
    (nMask6 a.val).testBit m.val = !(m.val.testBit a.val) := by
  simp [nMask6, Nat.testBit_xor, all64_testBit, bitMask6_testBit]

private theorem gtMaskPair_testBit (a b : Fin 6) (m1 m2 : Fin 64) :
    (gtMaskPair a.val b.val (rankPair m1.val a.val b.val)).testBit m2.val =
      decide (rankPair m1.val a.val b.val < rankPair m2.val a.val b.val) := by
  cases h1 : m1.val.testBit a.val <;> cases h2 : m1.val.testBit b.val <;>
    cases h3 : m2.val.testBit a.val <;> cases h4 : m2.val.testBit b.val <;>
    simp [gtMaskPair, rankPair, Nat.testBit_or, Nat.testBit_and,
      bitMask6_testBit, nMask6_testBit, h1, h2, h3, h4]

private theorem ltMaskPair_testBit (a b : Fin 6) (m1 m2 : Fin 64) :
    (ltMaskPair a.val b.val (rankPair m1.val a.val b.val)).testBit m2.val =
      decide (rankPair m2.val a.val b.val < rankPair m1.val a.val b.val) := by
  cases h1 : m1.val.testBit a.val <;> cases h2 : m1.val.testBit b.val <;>
    cases h3 : m2.val.testBit a.val <;> cases h4 : m2.val.testBit b.val <;>
    simp [ltMaskPair, rankPair, Nat.testBit_or, Nat.testBit_and,
      bitMask6_testBit, nMask6_testBit, h1, h2, h3, h4]

def starsTuple (t : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat) : Nat :=
  let (a0, b0, a1, b1, a2, b2) := t
  (if rankPair m a0 b0 == 0 then 1 else 0) +
  (if rankPair m a1 b1 == 0 then 1 else 0) +
  (if rankPair m a2 b2 == 0 then 1 else 0)

private theorem bool_maj2_aux (b0 b1 b2 : Bool) :
    (true ^^ (b0 && b1 || b0 && b2 || b1 && b2)) =
      decide (((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)) < 2) := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem badAdjTuple_testBit {t : Nat × Nat × Nat × Nat × Nat × Nat}
    (ht : validTuple t = true) {m1 m2 : Nat} (hm1 : m1 < 64) (hm2 : m2 < 64) :
    (badAdjTuple t m1).testBit m2 = true ↔
      starsTuple t m1 < 2 ∧ starsTuple t m2 < 2 ∧
      ((rankPair m1 t.1 t.2.1 < rankPair m2 t.1 t.2.1 ∧
        rankPair m1 t.2.2.1 t.2.2.2.1 < rankPair m2 t.2.2.1 t.2.2.2.1 ∧
        rankPair m1 t.2.2.2.2.1 t.2.2.2.2.2 < rankPair m2 t.2.2.2.2.1 t.2.2.2.2.2) ∨
       (rankPair m2 t.1 t.2.1 < rankPair m1 t.1 t.2.1 ∧
        rankPair m2 t.2.2.1 t.2.2.2.1 < rankPair m1 t.2.2.1 t.2.2.2.1 ∧
        rankPair m2 t.2.2.2.2.1 t.2.2.2.2.2 < rankPair m1 t.2.2.2.2.1 t.2.2.2.2.2)) := by
  rcases t with ⟨a0, b0, a1, b1, a2, b2⟩
  simp only [validTuple, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq] at ht
  have ha0 : a0 < 6 := ht.1 a0 (by simp)
  have hb0 : b0 < 6 := ht.1 b0 (by simp)
  have ha1 : a1 < 6 := ht.1 a1 (by simp)
  have hb1 : b1 < 6 := ht.1 b1 (by simp)
  have ha2 : a2 < 6 := ht.1 a2 (by simp)
  have hb2 : b2 < 6 := ht.1 b2 (by simp)
  let fa0 : Fin 6 := ⟨a0, ha0⟩
  let fb0 : Fin 6 := ⟨b0, hb0⟩
  let fa1 : Fin 6 := ⟨a1, ha1⟩
  let fb1 : Fin 6 := ⟨b1, hb1⟩
  let fa2 : Fin 6 := ⟨a2, ha2⟩
  let fb2 : Fin 6 := ⟨b2, hb2⟩
  let fm1 : Fin 64 := ⟨m1, hm1⟩
  let fm2 : Fin 64 := ⟨m2, hm2⟩
  have hnonMs : (all64 ^^^ ((nMask6 a0 &&& nMask6 b0 &&& (nMask6 a1 &&& nMask6 b1)) |||
      (nMask6 a0 &&& nMask6 b0 &&& (nMask6 a2 &&& nMask6 b2)) |||
      (nMask6 a1 &&& nMask6 b1 &&& (nMask6 a2 &&& nMask6 b2)))).testBit m2 =
      decide (starsTuple (a0, b0, a1, b1, a2, b2) m2 < 2) := by
    have hpair : ∀ (x y : Fin 6),
        ((nMask6 x.val).testBit fm2.val && (nMask6 y.val).testBit fm2.val) =
          (rankPair m2 x.val y.val == 0) := by
      intro x y
      rw [nMask6_testBit, nMask6_testBit]
      cases hA : fm2.val.testBit x.val <;> cases hB : fm2.val.testBit y.val <;>
        simp [rankPair, fm2, hA, hB]
    have hall64 : all64.testBit m2 = true := all64_testBit fm2
    have h0 := hpair fa0 fb0
    have h1 := hpair fa1 fb1
    have h2 := hpair fa2 fb2
    dsimp only [fa0, fb0, fa1, fb1, fa2, fb2, fm2] at h0 h1 h2
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, hall64, h0, h1, h2]
    exact bool_maj2_aux (rankPair m2 a0 b0 == 0) (rankPair m2 a1 b1 == 0) (rankPair m2 a2 b2 == 0)
  unfold badAdjTuple
  dsimp only
  change (if starsTuple (a0, b0, a1, b1, a2, b2) m1 ≥ 2 then 0 else _).testBit m2 = true ↔ _
  by_cases hs1 : starsTuple (a0, b0, a1, b1, a2, b2) m1 ≥ 2
  · rw [if_pos hs1]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro h; omega
  · rw [if_neg hs1]
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    rw [gtMaskPair_testBit fa0 fb0 fm1 fm2, gtMaskPair_testBit fa1 fb1 fm1 fm2,
      gtMaskPair_testBit fa2 fb2 fm1 fm2, ltMaskPair_testBit fa0 fb0 fm1 fm2,
      ltMaskPair_testBit fa1 fb1 fm1 fm2, ltMaskPair_testBit fa2 fb2 fm1 fm2, hnonMs]
    simp only [decide_eq_true_eq, fa0, fb0, fa1, fb1, fa2, fb2, fm1, fm2]
    constructor
    · rintro ⟨⟨⟨hgt0, hgt1⟩, hgt2⟩ | ⟨⟨hlt0, hlt1⟩, hlt2⟩, hs2⟩
      · exact ⟨by omega, hs2, Or.inl ⟨hgt0, hgt1, hgt2⟩⟩
      · exact ⟨by omega, hs2, Or.inr ⟨hlt0, hlt1, hlt2⟩⟩
    · rintro ⟨_, hs2, ⟨hgt0, hgt1, hgt2⟩ | ⟨hlt0, hlt1, hlt2⟩⟩
      · exact ⟨Or.inl ⟨⟨hgt0, hgt1⟩, hgt2⟩, hs2⟩
      · exact ⟨Or.inr ⟨⟨hlt0, hlt1⟩, hlt2⟩, hs2⟩

theorem badAdjFast_symm {pi m1 m2 : Nat} (hpi : pi < 120) (hm1 : m1 < 64) (hm2 : m2 < 64) :
    (badAdjFast pi m1).testBit m2 = (badAdjFast pi m2).testBit m1 := by
  apply Bool.eq_iff_iff.mpr
  rw [badAdjFast, badAdjFast, badAdjTuple_testBit (pairingTuple_valid hpi) hm1 hm2,
    badAdjTuple_testBit (pairingTuple_valid hpi) hm2 hm1]
  tauto

theorem badAdjFast_irrefl {pi m : Nat} (hpi : pi < 120) (hm : m < 64) :
    (badAdjFast pi m).testBit m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [badAdjFast, badAdjTuple_testBit (pairingTuple_valid hpi) hm hm] at h
  rcases h with ⟨_, _, ⟨h', _, _⟩ | ⟨h', _, _⟩⟩ <;> omega

/-! Soundness of bitmask helpers and `checkTree`. -/

theorem clearBit_testBit {mask m x : Nat} (hm : m < 64) (hx : x < 64) :
    (clearBit mask m).testBit x = (mask.testBit x && decide (x ≠ m)) := by
  simp only [clearBit, Nat.testBit_and, Nat.testBit_xor, all64_testBit ⟨x, hx⟩,
    Nat.testBit_shiftLeft, ge_iff_le]
  by_cases hxm : x = m
  · subst hxm
    simp
  · have hbit : (1 : Nat).testBit (x - m) = false ∨ ¬ m ≤ x := by
      by_cases hle : m ≤ x
      · left
        have hpos : 0 < x - m := by omega
        cases h : x - m with
        | zero => omega
        | succ k => simp [Nat.testBit_succ]
      · right; exact hle
    rcases hbit with h1 | h2
    · simp [hxm, h1]
    · simp [hxm, h2]

theorem allBitsAux_sound : ∀ (k mask : Nat) (f : Nat → Bool),
    allBitsAux k mask f = true → ∀ m < k, mask.testBit m = true → f m = true
  | 0, _, _, _, m, hm, _ => by omega
  | k + 1, mask, f, h, m, hm, hbit => by
    simp only [allBitsAux, Bool.and_eq_true] at h
    by_cases hmk : m = k
    · subst hmk
      simpa [hbit] using h.1
    · exact allBitsAux_sound k mask f h.2 m (by omega) hbit

theorem allBitsMask_sound {mask : Nat} {f : Nat → Bool}
    (h : allBitsMask mask f = true) {m : Nat} (hm : m < 64) (hbit : mask.testBit m = true) :
    f m = true :=
  allBitsAux_sound 64 mask f h m hm hbit

theorem incOkAux_sound {pi : Nat} (hpi : pi < 120) :
    ∀ {inc : List Nat}, (∀ u ∈ inc, u < 64) → incOkAux pi inc = true →
      ∀ u ∈ inc, ∀ v ∈ inc, (badAdjFast pi u).testBit v = false
  | [], _, _, _, hu, _, _ => nomatch hu
  | a :: as, hlt, hok, u, hu, v, hv => by
    simp only [incOkAux, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    have ha : a < 64 := hlt a (List.Mem.head _)
    have hlt' : ∀ x ∈ as, x < 64 := fun x hx => hlt x (List.Mem.tail _ hx)
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact badAdjFast_irrefl hpi ha
    · exact hok.1 v hv'
    · rw [badAdjFast_symm hpi (hlt' u hu') ha]
      exact hok.1 u hu'
    · exact incOkAux_sound hpi hlt' hok.2 u hu' v hv'

theorem incKill_testBit {pi : Nat} :
    ∀ (inc : List Nat) (x : Nat),
      (incKill pi inc).testBit x = false ↔ ∀ u ∈ inc, (badAdjFast pi u).testBit x = false
  | [], x => by simp [incKill]
  | a :: as, x => by
    simp only [incKill, Nat.testBit_or, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp]
    rw [incKill_testBit as x]

theorem land_eq_zero_testBit {a b x : Nat} (h : (a &&& b) = 0) (hb : b.testBit x = true) :
    a.testBit x = false := by
  have ht : (a &&& b).testBit x = false := by rw [h]; simp
  rw [Nat.testBit_and, hb, Bool.and_true] at ht
  exact ht

theorem interKillWith_sound {avail m1 : Nat} :
    ∀ (l : List (Nat × Nat)) (acc : Nat),
      interKillWith avail m1 l acc = true →
      ∀ x, acc.testBit x = true →
        ∃ p ∈ l, (killWith p.1 avail p.2 m1).testBit x = false
  | [], acc, h, x, hx => by
    simp only [interKillWith, beq_iff_eq] at h
    rw [h] at hx
    simp at hx
  | (pi, kInc) :: rest, acc, h, x, hx => by
    simp only [interKillWith] at h
    by_cases hkw : (killWith pi avail kInc m1).testBit x = false
    · exact ⟨(pi, kInc), List.Mem.head _, hkw⟩
    · have hkwT : (killWith pi avail kInc m1).testBit x = true := by
        cases h' : (killWith pi avail kInc m1).testBit x
        · exact False.elim (hkw h')
        · rfl
      have hacc' : (acc &&& killWith pi avail kInc m1).testBit x = true := by
        rw [Nat.testBit_and, hx, hkwT]; rfl
      have hne0 : (acc &&& killWith pi avail kInc m1) ≠ 0 := by
        intro hz; rw [hz] at hacc'; simp at hacc'
      have hbeq : ((acc &&& killWith pi avail kInc m1) == 0) = false := beq_false_of_ne hne0
      rw [hbeq] at h
      obtain ⟨p, hp, hpf⟩ := interKillWith_sound rest (acc &&& killWith pi avail kInc m1) h x hacc'
      exact ⟨p, List.Mem.tail _ hp, hpf⟩

def NoConflict (pi : Nat) (S : Finset Nat) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (badAdjFast pi u).testBit v = false

def StateOK (inc : List Nat) (avail : Nat) (r : Nat) (S : Finset Nat) : Prop :=
  (∀ m ∈ S, m < 64) ∧
  (∀ u ∈ inc, u ∈ S) ∧
  (∀ m ∈ S, m ∉ inc → avail.testBit m = true) ∧
  (S.filter (fun m => m ∉ inc)).card ≤ r

private theorem checkLeaf2_sound {ps inc : List Nat} {avail r : Nat} {S : Finset Nat}
    (hr : r ≤ 2) (hchk : checkLeaf2 ps inc avail = true) (hst : StateOK inc avail r S) :
    ∃ pi < 120, NoConflict pi S := by
  obtain ⟨hSlt, hincS, havail, hcard⟩ := hst
  simp only [checkLeaf2, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hne, hps⟩, hall⟩ := hchk
  set T := S.filter (fun m => m ∉ inc)
  have hTle : T.card ≤ 2 := hcard.trans hr
  have hT_lt : ∀ m ∈ T, m < 64 := fun m hm => hSlt m (Finset.mem_filter.mp hm).1
  have hT_av : ∀ m ∈ T, avail.testBit m = true := fun m hm =>
    havail m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have hinc_lt : ∀ u ∈ inc, u < 64 := fun u hu => hSlt u (hincS u hu)
  by_cases hT0 : T.card = 0
  · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons pi rest =>
      have hpi_ok := hps pi (List.Mem.head _)
      refine ⟨pi, hpi_ok.1, ?_⟩
      intro u hu v hv
      have hu_in : u ∈ inc := by
        by_contra hnot
        have : u ∈ T := Finset.mem_filter.mpr ⟨hu, hnot⟩
        rw [hTe] at this; exact Finset.notMem_empty u this
      have hv_in : v ∈ inc := by
        by_contra hnot
        have : v ∈ T := Finset.mem_filter.mpr ⟨hv, hnot⟩
        rw [hTe] at this; exact Finset.notMem_empty v this
      exact incOkAux_sound hpi_ok.1 hinc_lt hpi_ok.2 u hu_in v hv_in
  · by_cases hT1 : T.card = 1
    · obtain ⟨m1, hTeq⟩ := Finset.card_eq_one.mp hT1
      have hm1T : m1 ∈ T := by rw [hTeq]; exact Finset.mem_singleton_self m1
      have hm1_lt : m1 < 64 := hT_lt m1 hm1T
      have hm1_av : avail.testBit m1 = true := hT_av m1 hm1T
      have hinter := allBitsMask_sound hall hm1_lt hm1_av
      obtain ⟨p, hp_mem, hpf⟩ := interKillWith_sound _ avail hinter m1 hm1_av
      obtain ⟨pi, hpi_ps, rfl⟩ := List.mem_map.mp hp_mem
      have hpi_ok := hps pi hpi_ps
      have hk_false : (incKill pi inc &&& avail).testBit m1 = false := by
        by_contra hne_f
        have ht : (incKill pi inc &&& avail).testBit m1 = true := by
          cases h' : (incKill pi inc &&& avail).testBit m1
          · exact False.elim (hne_f h')
          · rfl
        simp only [killWith, ht, ite_true] at hpf
        rw [hm1_av] at hpf; cases hpf
      have hinc_m1 : ∀ u ∈ inc, (badAdjFast pi u).testBit m1 = false := by
        rw [← incKill_testBit]
        rw [Nat.testBit_and, hm1_av, Bool.and_true] at hk_false
        exact hk_false
      refine ⟨pi, hpi_ok.1, ?_⟩
      intro u hu v hv
      have hor : ∀ x ∈ S, x ∈ inc ∨ x = m1 := by
        intro x hx
        by_cases hxi : x ∈ inc
        · exact Or.inl hxi
        · right
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hxi⟩
          rw [hTeq] at hxT
          exact Finset.mem_singleton.mp hxT
      rcases hor u hu with hui | rfl <;> rcases hor v hv with hvi | rfl
      · exact incOkAux_sound hpi_ok.1 hinc_lt hpi_ok.2 u hui v hvi
      · exact hinc_m1 u hui
      · rw [badAdjFast_symm hpi_ok.1 hm1_lt (hinc_lt v hvi)]
        exact hinc_m1 v hvi
      · exact badAdjFast_irrefl hpi_ok.1 hm1_lt
    · have hT2 : T.card = 2 := by omega
      obtain ⟨m1, m2, hm12, hTeq⟩ := Finset.card_eq_two.mp hT2
      have hm1T : m1 ∈ T := by rw [hTeq]; simp
      have hm2T : m2 ∈ T := by rw [hTeq]; simp
      have hm1_lt : m1 < 64 := hT_lt m1 hm1T
      have hm2_lt : m2 < 64 := hT_lt m2 hm2T
      have hm1_av : avail.testBit m1 = true := hT_av m1 hm1T
      have hm2_av : avail.testBit m2 = true := hT_av m2 hm2T
      have hinter := allBitsMask_sound hall hm1_lt hm1_av
      obtain ⟨p, hp_mem, hpf⟩ := interKillWith_sound _ avail hinter m2 hm2_av
      obtain ⟨pi, hpi_ps, rfl⟩ := List.mem_map.mp hp_mem
      have hpi_ok := hps pi hpi_ps
      have hk1_false : (incKill pi inc &&& avail).testBit m1 = false := by
        by_contra hne_f
        have ht : (incKill pi inc &&& avail).testBit m1 = true := by
          cases h' : (incKill pi inc &&& avail).testBit m1
          · exact False.elim (hne_f h')
          · rfl
        simp only [killWith, ht, ite_true] at hpf
        rw [hm2_av] at hpf; cases hpf
      simp only [killWith, hk1_false, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or,
        hm2_av, Bool.and_true, Bool.or_eq_false_iff] at hpf
      have hinc_m1 : ∀ u ∈ inc, (badAdjFast pi u).testBit m1 = false := by
        rw [← incKill_testBit]
        rw [Nat.testBit_and, hm1_av, Bool.and_true] at hk1_false
        exact hk1_false
      have hinc_m2 : ∀ u ∈ inc, (badAdjFast pi u).testBit m2 = false := by
        rw [← incKill_testBit]
        exact hpf.1
      have hm1m2 : (badAdjFast pi m1).testBit m2 = false := hpf.2
      refine ⟨pi, hpi_ok.1, ?_⟩
      intro u hu v hv
      have hor : ∀ x ∈ S, x ∈ inc ∨ x = m1 ∨ x = m2 := by
        intro x hx
        by_cases hxi : x ∈ inc
        · exact Or.inl hxi
        · right
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hxi⟩
          rw [hTeq] at hxT
          simpa using hxT
      rcases hor u hu with hui | rfl | rfl <;> rcases hor v hv with hvi | rfl | rfl
      · exact incOkAux_sound hpi_ok.1 hinc_lt hpi_ok.2 u hui v hvi
      · exact hinc_m1 u hui
      · exact hinc_m2 u hui
      · rw [badAdjFast_symm hpi_ok.1 hm1_lt (hinc_lt v hvi)]; exact hinc_m1 v hvi
      · exact badAdjFast_irrefl hpi_ok.1 hm1_lt
      · exact hm1m2
      · rw [badAdjFast_symm hpi_ok.1 hm2_lt (hinc_lt v hvi)]; exact hinc_m2 v hvi
      · rw [badAdjFast_symm hpi_ok.1 hm2_lt hm1_lt]; exact hm1m2
      · exact badAdjFast_irrefl hpi_ok.1 hm2_lt

private theorem stateOK_cons {inc : List Nat} {avail r m : Nat} {S : Finset Nat}
    (hm64 : m < 64) (hr0 : 0 < r) (hmS : m ∈ S) (hmn : m ∉ inc)
    (hst : StateOK inc avail r S) :
    StateOK (m :: inc) (clearBit avail m) (r - 1) S := by
  obtain ⟨hSlt, hincS, havail, hcard⟩ := hst
  refine ⟨hSlt, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hmS
    · exact hincS u hu'
  · intro x hxS hxn
    have hxm : x ≠ m := fun he => hxn (he ▸ List.Mem.head _)
    have hxi : x ∉ inc := fun hi => hxn (List.Mem.tail _ hi)
    rw [clearBit_testBit hm64 (hSlt x hxS), havail x hxS hxi]
    simp [hxm]
  · have hsub : S.filter (fun x => x ∉ m :: inc) = (S.filter (fun x => x ∉ inc)).erase m := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
      tauto
    have hmT : m ∈ S.filter (fun x => x ∉ inc) := Finset.mem_filter.mpr ⟨hmS, hmn⟩
    rw [hsub, Finset.card_erase_of_mem hmT]
    omega

mutual
  theorem checkTree_sound : ∀ (tr : CoverTree) (inc : List Nat) (avail r : Nat) (S : Finset Nat),
      checkTree tr inc avail r = true → StateOK inc avail r S →
      ∃ pi < 120, NoConflict pi S
    | .l ps, inc, avail, r, S, hchk, hst => by
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact checkLeaf2_sound hchk.1 hchk.2 hst
    | .b pi kids, inc, avail, r, S, hchk, hst => by
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨⟨hpi, hincok⟩, ⟨⟨hki, hrem⟩, hkids⟩⟩ := hchk
      have hres := checkKids_sound kids inc avail r S hkids hst
      rcases hres with hfound | hall_rem
      · exact hfound
      · refine ⟨pi, hpi, ?_⟩
        obtain ⟨hSlt, hincS, _, _⟩ := hst
        have hinc_lt : ∀ u ∈ inc, u < 64 := fun u hu => hSlt u (hincS u hu)
        intro u hu v hv
        by_cases hui : u ∈ inc <;> by_cases hvi : v ∈ inc
        · exact incOkAux_sound hpi hinc_lt hincok u hui v hvi
        · have hvrem : (removeKids avail kids).testBit v = true := hall_rem v hv hvi
          have hkv : (incKill pi inc).testBit v = false := land_eq_zero_testBit hki hvrem
          exact (incKill_testBit inc v).mp hkv u hui
        · have hurem : (removeKids avail kids).testBit u = true := hall_rem u hu hui
          have hku : (incKill pi inc).testBit u = false := land_eq_zero_testBit hki hurem
          rw [badAdjFast_symm hpi (hSlt u hu) (hinc_lt v hvi)]
          exact (incKill_testBit inc u).mp hku v hvi
        · have hurem : (removeKids avail kids).testBit u = true := hall_rem u hu hui
          have hvrem : (removeKids avail kids).testBit v = true := hall_rem v hv hvi
          have hu0 := allBitsMask_sound hrem (hSlt u hu) hurem
          simp only [beq_iff_eq] at hu0
          exact land_eq_zero_testBit hu0 hvrem

  theorem checkKids_sound : ∀ (kids : CoverKids) (inc : List Nat) (avail r : Nat) (S : Finset Nat),
      checkKids kids inc avail r = true → StateOK inc avail r S →
      (∃ pi < 120, NoConflict pi S) ∨
        (∀ x ∈ S, x ∉ inc → (removeKids avail kids).testBit x = true)
    | .n, inc, avail, r, S, _, hst => Or.inr hst.2.2.1
    | .c m t rest, inc, avail, r, S, hchk, hst => by
      simp only [checkKids, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hm64, hr0⟩, ht⟩, hrest⟩ := hchk
      by_cases hmT : m ∈ S ∧ m ∉ inc
      · exact Or.inl (checkTree_sound t (m :: inc) (clearBit avail m) (r - 1) S ht
          (stateOK_cons hm64 hr0 hmT.1 hmT.2 hst))
      · have hst' : StateOK inc (clearBit avail m) r S := by
          obtain ⟨hSlt, hincS, havail, hcard⟩ := hst
          refine ⟨hSlt, hincS, ?_, hcard⟩
          intro x hxS hxn
          have hxm : x ≠ m := fun he => hmT ⟨he ▸ hxS, he ▸ hxn⟩
          rw [clearBit_testBit hm64 (hSlt x hxS), havail x hxS hxn]
          simp [hxm]
        exact checkKids_sound rest inc (clearBit avail m) r S hrest hst'
end

/-! Connecting valid pairing tuples and S_6 coordinate permutations to `Crown.Orientations.PairBad`. -/

def maskOfRow6 (u : Fin 6 → Bool) : Nat :=
  (List.range 6).foldl (fun acc k =>
    if hk : k < 6 then if u ⟨k, hk⟩ then acc ||| (1 <<< k) else acc else acc) 0

private theorem foldl_or_bit {n : Nat} (f : Nat → Bool) :
    ∀ (l : List Nat) (acc : Nat),
      ((l.foldl (fun a k => if f k then a ||| (1 <<< k) else a) acc).testBit n) =
        (acc.testBit n || (n ∈ l ∧ f n = true)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons k ks ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hfk : f k = true
    · simp only [hfk, ite_true, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hnk : n = k
      · subst hnk; simp [hfk]
      · have h1 : (decide (k ≤ n) && (1 : Nat).testBit (n - k)) = false := by
          by_cases hle : k ≤ n
          · have hpos : 0 < n - k := by omega
            cases h : n - k with
            | zero => omega
            | succ j => simp [hle, Nat.testBit_succ]
          · simp [hle]
        simp [hnk, h1]
    · simp only [hfk]
      by_cases hnk : n = k
      · subst hnk; simp [hfk]
      · simp [hnk]

private theorem foldl_or_lt_two_pow {B : Nat} (f : Nat → Bool) :
    ∀ (l : List Nat) (acc : Nat), acc < 2 ^ B → (∀ k ∈ l, k < B) →
      l.foldl (fun a k => if f k then a ||| (1 <<< k) else a) acc < 2 ^ B := by
  intro l
  induction l with
  | nil => intro acc h _; exact h
  | cons k ks ih =>
    intro acc hacc hlt
    simp only [List.foldl_cons]
    apply ih _ _ (fun j hj => hlt j (List.Mem.tail _ hj))
    split_ifs
    · apply Nat.or_lt_two_pow hacc
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (hlt k (List.Mem.head _))
    · exact hacc

theorem maskOfRow6_lt (u : Fin 6 → Bool) : maskOfRow6 u < 64 := by
  have h : maskOfRow6 u =
      (List.range 6).foldl
        (fun acc k => if (if hk : k < 6 then u ⟨k, hk⟩ else false) then acc ||| (1 <<< k) else acc) 0 := by
    unfold maskOfRow6
    congr 1; funext acc k; by_cases hk : k < 6 <;> simp [hk]
  rw [h]
  exact foldl_or_lt_two_pow (B := 6) _ (List.range 6) 0 (by decide) (fun k hk => List.mem_range.mp hk)

theorem maskOfRow6_testBit (u : Fin 6 → Bool) (i : Fin 6) :
    (maskOfRow6 u).testBit i.val = u i := by
  have h : maskOfRow6 u =
      (List.range 6).foldl
        (fun acc k => if (if hk : k < 6 then u ⟨k, hk⟩ else false) then acc ||| (1 <<< k) else acc) 0 := by
    unfold maskOfRow6
    congr 1; funext acc k; by_cases hk : k < 6 <;> simp [hk]
  rw [h, foldl_or_bit]
  simp [List.mem_range, i.isLt]

theorem canonM0_testBit (d0 : Nat) (i : Fin 6) :
    (canonM0 d0).testBit i.val = decide (6 - d0 ≤ i.val) := by
  have h : canonM0 d0 =
      (List.range 6).foldl (fun acc k => if decide (6 - d0 ≤ k) then acc ||| (1 <<< k) else acc) 0 := by
    unfold canonM0; congr 1; funext acc k; simp
  rw [h, foldl_or_bit]
  simp [List.mem_range, i.isLt]

theorem canonM1_testBit (d0 d1 a : Nat) (i : Fin 6) :
    (canonM1 d0 d1 a).testBit i.val =
      decide (6 - a ≤ i.val ∨ (6 - d0 - (d1 - a) ≤ i.val ∧ i.val < 6 - d0)) := by
  have h : canonM1 d0 d1 a =
      (List.range 6).foldl (fun acc k =>
        if decide (6 - a ≤ k ∨ (6 - d0 - (d1 - a) ≤ k ∧ k < 6 - d0)) then acc ||| (1 <<< k) else acc) 0 := by
    unfold canonM1; congr 1; funext acc k; simp
  rw [h, foldl_or_bit]
  simp [List.mem_range, i.isLt]

theorem canonM0_lt (d0 : Nat) : canonM0 d0 < 64 := by
  have h : canonM0 d0 =
      (List.range 6).foldl (fun acc k => if decide (6 - d0 ≤ k) then acc ||| (1 <<< k) else acc) 0 := by
    unfold canonM0; congr 1; funext acc k; simp
  rw [h]
  exact foldl_or_lt_two_pow (B := 6) _ (List.range 6) 0 (by decide) (fun k hk => List.mem_range.mp hk)

theorem canonM1_lt (d0 d1 a : Nat) : canonM1 d0 d1 a < 64 := by
  have h : canonM1 d0 d1 a =
      (List.range 6).foldl (fun acc k =>
        if decide (6 - a ≤ k ∨ (6 - d0 - (d1 - a) ≤ k ∧ k < 6 - d0)) then acc ||| (1 <<< k) else acc) 0 := by
    unfold canonM1; congr 1; funext acc k; simp
  rw [h]
  exact foldl_or_lt_two_pow (B := 6) _ (List.range 6) 0 (by decide) (fun k hk => List.mem_range.mp hk)

theorem canonAvail_testBit (d0 d1 a : Nat) {m : Nat} (hm : m < 64) :
    (canonAvail d0 d1 a).testBit m =
      decide (m ≠ canonM0 d0 ∧ m ≠ canonM1 d0 d1 a ∧ 2 ≤ popcount6 m ∧ popcount6 m ≤ d1) := by
  have h : canonAvail d0 d1 a =
      (List.range 64).foldl (fun acc k =>
        if decide (k ≠ canonM0 d0 ∧ k ≠ canonM1 d0 d1 a ∧ 2 ≤ popcount6 k ∧ popcount6 k ≤ d1)
        then acc ||| (1 <<< k) else acc) 0 := by
    unfold canonAvail; dsimp only; congr 1; funext acc k; simp
  rw [h, foldl_or_bit]
  simp [List.mem_range, hm]

theorem mask_ext_lt64 {m1 m2 : Nat} (h1 : m1 < 64) (h2 : m2 < 64)
    (heq : ∀ i : Fin 6, m1.testBit i.val = m2.testBit i.val) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · exact heq ⟨k, hk⟩
  · have hpow : 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]

theorem popcount6_eq_card (u : Fin 6 → Bool) :
    popcount6 (maskOfRow6 u) = (Finset.univ.filter (fun i : Fin 6 => u i = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  have h0 : (maskOfRow6 u).testBit 0 = u 0 := maskOfRow6_testBit u 0
  have h1 : (maskOfRow6 u).testBit 1 = u 1 := maskOfRow6_testBit u 1
  have h2 : (maskOfRow6 u).testBit 2 = u 2 := maskOfRow6_testBit u 2
  have h3 : (maskOfRow6 u).testBit 3 = u 3 := maskOfRow6_testBit u 3
  have h4 : (maskOfRow6 u).testBit 4 = u 4 := maskOfRow6_testBit u 4
  have h5 : (maskOfRow6 u).testBit 5 = u 5 := maskOfRow6_testBit u 5
  simp only [popcount6, h0, h1, h2, h3, h4, h5]

noncomputable def equivOfTuple (t : Nat × Nat × Nat × Nat × Nat × Nat)
    (ht : validTuple t = true) : (Fin 3 × Bool) ≃ Fin 6 := by
  rcases t with ⟨a0, b0, a1, b1, a2, b2⟩
  simp only [validTuple, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq, List.nodup_cons, not_or] at ht
  have ha0 : a0 < 6 := ht.1 a0 (by simp)
  have hb0 : b0 < 6 := ht.1 b0 (by simp)
  have ha1 : a1 < 6 := ht.1 a1 (by simp)
  have hb1 : b1 < 6 := ht.1 b1 (by simp)
  have ha2 : a2 < 6 := ht.1 a2 (by simp)
  have hb2 : b2 < 6 := ht.1 b2 (by simp)
  let f : Fin 3 × Bool → Fin 6 := fun p =>
    match p.1.val, p.2 with
    | 0, false => ⟨a0, ha0⟩
    | 0, true => ⟨b0, hb0⟩
    | 1, false => ⟨a1, ha1⟩
    | 1, true => ⟨b1, hb1⟩
    | _, false => ⟨a2, ha2⟩
    | _, true => ⟨b2, hb2⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    rcases p with ⟨i, s⟩; rcases q with ⟨j, r⟩
    fin_cases i <;> fin_cases j <;> cases s <;> cases r <;>
      simp only [f, Fin.mk.injEq] at hpq <;>
      first | rfl | (exfalso; simp_all)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by decide⟩)

theorem equivOfTuple_vals (t : Nat × Nat × Nat × Nat × Nat × Nat) (ht : validTuple t = true) :
    (equivOfTuple t ht (0, false)).val = t.1 ∧
    (equivOfTuple t ht (0, true)).val = t.2.1 ∧
    (equivOfTuple t ht (1, false)).val = t.2.2.1 ∧
    (equivOfTuple t ht (1, true)).val = t.2.2.2.1 ∧
    (equivOfTuple t ht (2, false)).val = t.2.2.2.2.1 ∧
    (equivOfTuple t ht (2, true)).val = t.2.2.2.2.2 := by
  rcases t with ⟨a0, b0, a1, b1, a2, b2⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem no_pairBad_of_badAdj_false {pi : Nat} (hpi : pi < 120)
    (u v : Fin 6 → Bool) (hfalse : (badAdjFast pi (maskOfRow6 u)).testBit (maskOfRow6 v) = false) :
    let e := equivOfTuple (pairingTuple pi) (pairingTuple_valid hpi)
    ¬ PairBad
        (fun i : Fin 3 => (u (e (i, false)), u (e (i, true))))
        (fun i : Fin 3 => (v (e (i, false)), v (e (i, true))))
        (fun _ => false) := by
  intro e hbad
  have hval := pairingTuple_valid hpi
  set t := pairingTuple pi
  have he_val := equivOfTuple_vals t hval
  have ht0 : ∀ (x : Fin 6 → Bool),
      (zeroRow (fun j : Fin 3 => (x (e (j, false)), x (e (j, true)))) (fun _ => false) 0).val =
        rankPair (maskOfRow6 x) t.1 t.2.1 := by
    intro x
    change (completeEntry (entry (x (e (0, false)), x (e (0, true))) false) false).val = _
    have h1 : (maskOfRow6 x).testBit t.1 = x (e (0, false)) := by
      rw [← he_val.1, maskOfRow6_testBit]
    have h2 : (maskOfRow6 x).testBit t.2.1 = x (e (0, true)) := by
      rw [← he_val.2.1, maskOfRow6_testBit]
    rw [rankPair, h1, h2]
    cases x (e (0, false)) <;> cases x (e (0, true)) <;> rfl
  have ht1 : ∀ (x : Fin 6 → Bool),
      (zeroRow (fun j : Fin 3 => (x (e (j, false)), x (e (j, true)))) (fun _ => false) 1).val =
        rankPair (maskOfRow6 x) t.2.2.1 t.2.2.2.1 := by
    intro x
    change (completeEntry (entry (x (e (1, false)), x (e (1, true))) false) false).val = _
    have h1 : (maskOfRow6 x).testBit t.2.2.1 = x (e (1, false)) := by
      rw [← he_val.2.2.1, maskOfRow6_testBit]
    have h2 : (maskOfRow6 x).testBit t.2.2.2.1 = x (e (1, true)) := by
      rw [← he_val.2.2.2.1, maskOfRow6_testBit]
    rw [rankPair, h1, h2]
    cases x (e (1, false)) <;> cases x (e (1, true)) <;> rfl
  have ht2 : ∀ (x : Fin 6 → Bool),
      (zeroRow (fun j : Fin 3 => (x (e (j, false)), x (e (j, true)))) (fun _ => false) 2).val =
        rankPair (maskOfRow6 x) t.2.2.2.2.1 t.2.2.2.2.2 := by
    intro x
    change (completeEntry (entry (x (e (2, false)), x (e (2, true))) false) false).val = _
    have h1 : (maskOfRow6 x).testBit t.2.2.2.2.1 = x (e (2, false)) := by
      rw [← he_val.2.2.2.2.1, maskOfRow6_testBit]
    have h2 : (maskOfRow6 x).testBit t.2.2.2.2.2 = x (e (2, true)) := by
      rw [← he_val.2.2.2.2.2, maskOfRow6_testBit]
    rw [rankPair, h1, h2]
    cases x (e (2, false)) <;> cases x (e (2, true)) <;> rfl
  have hstars_lt2 : ∀ (x : Fin 6 → Bool),
      ¬ DoubleStar (fun i : Fin 3 => (x (e (i, false)), x (e (i, true)))) →
      starsTuple t (maskOfRow6 x) < 2 := by
    intro x hnds
    have hzero_iff : ∀ i : Fin 3,
        (zeroRow (fun j : Fin 3 => (x (e (j, false)), x (e (j, true)))) (fun _ => false) i).val = 0 ↔
          (x (e (i, false)), x (e (i, true))) = (false, false) := by
      intro i
      change (completeEntry (entry (x (e (i, false)), x (e (i, true))) false) false).val = 0 ↔ _
      cases x (e (i, false)) <;> cases x (e (i, true)) <;> decide
    have h0 := ht0 x
    have h1 := ht1 x
    have h2 := ht2 x
    by_contra hge
    simp only [starsTuple] at hge
    have hcases : (rankPair (maskOfRow6 x) t.1 t.2.1 = 0 ∧ rankPair (maskOfRow6 x) t.2.2.1 t.2.2.2.1 = 0) ∨
        (rankPair (maskOfRow6 x) t.1 t.2.1 = 0 ∧ rankPair (maskOfRow6 x) t.2.2.2.2.1 t.2.2.2.2.2 = 0) ∨
        (rankPair (maskOfRow6 x) t.2.2.1 t.2.2.2.1 = 0 ∧ rankPair (maskOfRow6 x) t.2.2.2.2.1 t.2.2.2.2.2 = 0) := by
      split_ifs at hge <;> simp_all
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hnds ⟨0, 1, by decide, (hzero_iff 0).mp (h0.trans ha), (hzero_iff 1).mp (h1.trans hb)⟩
    · exact hnds ⟨0, 2, by decide, (hzero_iff 0).mp (h0.trans ha), (hzero_iff 2).mp (h2.trans hb)⟩
    · exact hnds ⟨1, 2, by decide, (hzero_iff 1).mp (h1.trans ha), (hzero_iff 2).mp (h2.trans hb)⟩
  have hsu := hstars_lt2 u hbad.1
  have hsv := hstars_lt2 v hbad.2.1
  have hlt_or :
      (rankPair (maskOfRow6 u) t.1 t.2.1 < rankPair (maskOfRow6 v) t.1 t.2.1 ∧
       rankPair (maskOfRow6 u) t.2.2.1 t.2.2.2.1 < rankPair (maskOfRow6 v) t.2.2.1 t.2.2.2.1 ∧
       rankPair (maskOfRow6 u) t.2.2.2.2.1 t.2.2.2.2.2 < rankPair (maskOfRow6 v) t.2.2.2.2.1 t.2.2.2.2.2) ∨
      (rankPair (maskOfRow6 v) t.1 t.2.1 < rankPair (maskOfRow6 u) t.1 t.2.1 ∧
       rankPair (maskOfRow6 v) t.2.2.1 t.2.2.2.1 < rankPair (maskOfRow6 u) t.2.2.1 t.2.2.2.1 ∧
       rankPair (maskOfRow6 v) t.2.2.2.2.1 t.2.2.2.2.2 < rankPair (maskOfRow6 u) t.2.2.2.2.1 t.2.2.2.2.2) := by
    rcases hbad.2.2 with hlt | hgt
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [← ht0 u, ← ht0 v]; exact hlt 0
      · rw [← ht1 u, ← ht1 v]; exact hlt 1
      · rw [← ht2 u, ← ht2 v]; exact hlt 2
    · right
      refine ⟨?_, ?_, ?_⟩
      · rw [← ht0 u, ← ht0 v]; exact hgt 0
      · rw [← ht1 u, ← ht1 v]; exact hgt 1
      · rw [← ht2 u, ← ht2 v]; exact hgt 2
  have htrue := (badAdjTuple_testBit hval (maskOfRow6_lt u) (maskOfRow6_lt v)).mpr ⟨hsu, hsv, hlt_or⟩
  change (badAdjTuple t (maskOfRow6 u)).testBit (maskOfRow6 v) = false at hfalse
  rw [hfalse] at htrue
  cases htrue

theorem doubleStar_of_popcount_le_one (u : Fin 6 → Bool) (e : (Fin 3 × Bool) ≃ Fin 6)
    (h : popcount6 (maskOfRow6 u) ≤ 1) :
    DoubleStar (fun i : Fin 3 => (u (e (i, false)), u (e (i, true)))) := by
  rw [popcount6_eq_card] at h
  -- At most 1 of the 3 pairs can contain a true bit, so at least 2 pairs are (false, false).
  by_contra hnds
  have hne : ∀ i j : Fin 3, i ≠ j →
      (u (e (i, false)) = true ∨ u (e (i, true)) = true) ∨
      (u (e (j, false)) = true ∨ u (e (j, true)) = true) := by
    intro i j hij
    by_contra hboth
    push Not at hboth
    apply hnds
    refine ⟨i, j, hij, ?_, ?_⟩
    · ext <;> simp [Bool.eq_false_iff.mpr hboth.1.1, Bool.eq_false_iff.mpr hboth.1.2]
    · ext <;> simp [Bool.eq_false_iff.mpr hboth.2.1, Bool.eq_false_iff.mpr hboth.2.2]
  -- Count pairs with at least one true bit: must be >= 2, giving 2 distinct true vertices.
  have hex : ∃ i j : Fin 3, i ≠ j ∧
      (u (e (i, false)) = true ∨ u (e (i, true)) = true) ∧
      (u (e (j, false)) = true ∨ u (e (j, true)) = true) := by
    by_cases h0 : u (e (0, false)) = true ∨ u (e (0, true)) = true
    · rcases hne 1 2 (by decide) with h1 | h2
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
    · have h1 : u (e (1, false)) = true ∨ u (e (1, true)) = true :=
        (hne 0 1 (by decide)).resolve_left h0
      have h2 : u (e (2, false)) = true ∨ u (e (2, true)) = true :=
        (hne 0 2 (by decide)).resolve_left h0
      exact ⟨1, 2, by decide, h1, h2⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hex
  obtain ⟨si, hsi⟩ : ∃ s : Bool, u (e (i, s)) = true := by
    rcases hi with h' | h'
    · exact ⟨false, h'⟩
    · exact ⟨true, h'⟩
  obtain ⟨sj, hsj⟩ : ∃ s : Bool, u (e (j, s)) = true := by
    rcases hj with h' | h'
    · exact ⟨false, h'⟩
    · exact ⟨true, h'⟩
  have hne_v : e (i, si) ≠ e (j, sj) := fun he => hij (congrArg Prod.fst (e.injective he))
  have hsub : ({e (i, si), e (j, sj)} : Finset (Fin 6)) ⊆
      Finset.univ.filter (fun v : Fin 6 => u v = true) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hsi, hsj]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne_v] at h2
  omega

/-- Existence of a coordinate permutation normalizing two distinct rows (u0, u1)
into (canonM0 d0, canonM1 d0 d1 a). -/
theorem exists_normalizing_perm (u0 u1 : Fin 6 → Bool)
    (d0 d1 a : Nat)
    (hd0 : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).card = d0)
    (hd1 : (Finset.univ.filter (fun i : Fin 6 => u1 i = true)).card = d1)
    (ha : (Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true)).card = a) :
    ∃ σ : Fin 6 ≃ Fin 6,
      maskOfRow6 (fun i => u0 (σ.symm i)) = canonM0 d0 ∧
      maskOfRow6 (fun i => u1 (σ.symm i)) = canonM1 d0 d1 a := by
  classical
  let cSrc : Fin 6 → Fin 4 := fun i =>
    match u0 i, u1 i with
    | true, true => 0
    | true, false => 1
    | false, true => 2
    | false, false => 3
  let cTgt : Fin 6 → Fin 4 := fun k =>
    if 6 - a ≤ k.val then 0
    else if 6 - d0 ≤ k.val then 1
    else if 6 - d0 - (d1 - a) ≤ k.val then 2
    else 3
  have hd0_le : d0 ≤ 6 := by
    rw [← hd0]
    exact (Finset.card_le_univ _).trans (by simp)
  have ha_le0 : a ≤ d0 := by
    rw [← ha, ← hd0]
    exact Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
  have ha_le1 : a ≤ d1 := by
    rw [← ha, ← hd1]
    exact Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
  have hb_card : (Finset.univ.filter (fun i : Fin 6 => u0 i = false ∧ u1 i = true)).card = d1 - a := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun i : Fin 6 => u1 i = true)) (fun i => u0 i = true)
    have h1 : (Finset.univ.filter (fun i : Fin 6 => u1 i = true)).filter (fun i => u0 i = true) =
        Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by
      ext i; simp [and_comm]
    have h2 : (Finset.univ.filter (fun i : Fin 6 => u1 i = true)).filter (fun i => ¬ u0 i = true) =
        Finset.univ.filter (fun i : Fin 6 => u0 i = false ∧ u1 i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases u0 i <;> simp
    rw [h1, h2, ha, hd1] at hpart
    omega
  have hb_le : d1 - a ≤ 6 - d0 := by
    rw [← hb_card]
    have hsub : Finset.univ.filter (fun i : Fin 6 => u0 i = false ∧ u1 i = true) ⊆
        Finset.univ.filter (fun i : Fin 6 => ¬ u0 i = true) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simp [hi.1]
    have h1 := Finset.card_le_card hsub
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (fun i => u0 i = true)
    rw [hd0, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hcard_eq : ∀ q : Fin 4, Fintype.card {i : Fin 6 // cSrc i = q} = Fintype.card {k : Fin 6 // cTgt k = q} := by
    intro q
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hcntTgt : ∀ lo hi : Nat, lo ≤ hi → hi ≤ 6 →
        (Finset.univ.filter (fun k : Fin 6 => lo ≤ k.val ∧ k.val < hi)).card = hi - lo := by
      intro lo hi hlo hhi
      have hbij : (Finset.univ.filter (fun k : Fin 6 => lo ≤ k.val ∧ k.val < hi)).card =
          (Finset.Ico lo hi).card := by
        apply Finset.card_bij (fun k _ => k.val)
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_Ico.mpr hk
        · intro k1 _ k2 _ he; exact Fin.ext he
        · intro n hn
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
          exact ⟨⟨n, by omega⟩, by simp [h1, h2], rfl⟩
      rw [hbij, Nat.card_Ico]
    fin_cases q <;> dsimp only
    · change (Finset.univ.filter (fun i : Fin 6 => cSrc i = 0)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 0)).card
      have hsrc : Finset.univ.filter (fun i : Fin 6 => cSrc i = 0) =
          Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by
        ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
        cases u0 i <;> cases u1 i <;> decide
      have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 0) =
          Finset.univ.filter (fun k : Fin 6 => 6 - a ≤ k.val ∧ k.val < 6) := by
        ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all [k.isLt]
      rw [hsrc, htgt, ha, hcntTgt (6 - a) 6 (by omega) (by omega)]
      omega
    · change (Finset.univ.filter (fun i : Fin 6 => cSrc i = 1)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 1)).card
      have hsrc : (Finset.univ.filter (fun i : Fin 6 => cSrc i = 1)).card = d0 - a := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun i : Fin 6 => u0 i = true)) (fun i => u1 i = true)
        have h1 : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).filter (fun i => u1 i = true) =
            Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by
          ext i; simp
        have h2 : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).filter (fun i => ¬ u1 i = true) =
            Finset.univ.filter (fun i : Fin 6 => cSrc i = 1) := by
          ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
          cases u0 i <;> cases u1 i <;> decide
        rw [h1, h2, ha, hd0] at hpart
        omega
      have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 1) =
          Finset.univ.filter (fun k : Fin 6 => 6 - d0 ≤ k.val ∧ k.val < 6 - a) := by
        ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all; omega
      rw [hsrc, htgt, hcntTgt (6 - d0) (6 - a) (by omega) (by omega)]
      omega
    · change (Finset.univ.filter (fun i : Fin 6 => cSrc i = 2)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 2)).card
      have hsrc : Finset.univ.filter (fun i : Fin 6 => cSrc i = 2) =
          Finset.univ.filter (fun i : Fin 6 => u0 i = false ∧ u1 i = true) := by
        ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
        cases u0 i <;> cases u1 i <;> decide
      have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 2) =
          Finset.univ.filter (fun k : Fin 6 => 6 - d0 - (d1 - a) ≤ k.val ∧ k.val < 6 - d0) := by
        ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all <;> omega
      rw [hsrc, htgt, hb_card, hcntTgt (6 - d0 - (d1 - a)) (6 - d0) (by omega) (by omega)]
      omega
    · have hsum_s : ∑ r : Fin 4, (Finset.univ.filter (fun i : Fin 6 => cSrc i = r)).card = 6 := by
        have he : (Σ r : Fin 4, {i : Fin 6 // cSrc i = r}) ≃ Fin 6 := Equiv.sigmaFiberEquiv cSrc
        have hc := Fintype.card_congr he
        simp only [Fintype.card_sigma, Fintype.card_subtype, Fintype.card_fin] at hc
        exact hc
      have hsum_t : ∑ r : Fin 4, (Finset.univ.filter (fun k : Fin 6 => cTgt k = r)).card = 6 := by
        have he : (Σ r : Fin 4, {k : Fin 6 // cTgt k = r}) ≃ Fin 6 := Equiv.sigmaFiberEquiv cTgt
        have hc := Fintype.card_congr he
        simp only [Fintype.card_sigma, Fintype.card_subtype, Fintype.card_fin] at hc
        exact hc
      have h0 : (Finset.univ.filter (fun i : Fin 6 => cSrc i = 0)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 0)).card := by
        have hsrc : Finset.univ.filter (fun i : Fin 6 => cSrc i = 0) =
            Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by
          ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
          cases u0 i <;> cases u1 i <;> decide
        have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 0) =
            Finset.univ.filter (fun k : Fin 6 => 6 - a ≤ k.val ∧ k.val < 6) := by
          ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all [k.isLt]
        rw [hsrc, htgt, ha, hcntTgt (6 - a) 6 (by omega) (by omega)]; omega
      have h1 : (Finset.univ.filter (fun i : Fin 6 => cSrc i = 1)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 1)).card := by
        have hsrc : (Finset.univ.filter (fun i : Fin 6 => cSrc i = 1)).card = d0 - a := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun i : Fin 6 => u0 i = true)) (fun i => u1 i = true)
          have hA : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).filter (fun i => u1 i = true) =
              Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by ext i; simp
          have hB : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).filter (fun i => ¬ u1 i = true) =
              Finset.univ.filter (fun i : Fin 6 => cSrc i = 1) := by
            ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
            cases u0 i <;> cases u1 i <;> decide
          rw [hA, hB, ha, hd0] at hpart; omega
        have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 1) =
            Finset.univ.filter (fun k : Fin 6 => 6 - d0 ≤ k.val ∧ k.val < 6 - a) := by
          ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all; omega
        rw [hsrc, htgt, hcntTgt (6 - d0) (6 - a) (by omega) (by omega)]; omega
      have h2 : (Finset.univ.filter (fun i : Fin 6 => cSrc i = 2)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 2)).card := by
        have hsrc : Finset.univ.filter (fun i : Fin 6 => cSrc i = 2) =
            Finset.univ.filter (fun i : Fin 6 => u0 i = false ∧ u1 i = true) := by
          ext i; simp only [cSrc, Finset.mem_filter, Finset.mem_univ, true_and]
          cases u0 i <;> cases u1 i <;> decide
        have htgt : Finset.univ.filter (fun k : Fin 6 => cTgt k = 2) =
            Finset.univ.filter (fun k : Fin 6 => 6 - d0 - (d1 - a) ≤ k.val ∧ k.val < 6 - d0) := by
          ext k; simp only [cTgt, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all <;> omega
        rw [hsrc, htgt, hb_card, hcntTgt (6 - d0 - (d1 - a)) (6 - d0) (by omega) (by omega)]; omega
      change (Finset.univ.filter (fun i : Fin 6 => cSrc i = 3)).card =
          (Finset.univ.filter (fun k : Fin 6 => cTgt k = 3)).card
      rw [Fin.sum_univ_four] at hsum_s hsum_t
      omega
  let σ : Fin 6 ≃ Fin 6 :=
    (Equiv.sigmaFiberEquiv cSrc).symm.trans
      ((Equiv.sigmaCongrRight (fun q => Fintype.equivOfCardEq (hcard_eq q))).trans
        (Equiv.sigmaFiberEquiv cTgt))
  have hpres : ∀ k : Fin 6, cSrc (σ.symm k) = cTgt k := by
    intro k
    have h1 : σ.symm k = ((Fintype.equivOfCardEq (hcard_eq (cTgt k))).symm ⟨k, rfl⟩).val := rfl
    rw [h1]
    exact ((Fintype.equivOfCardEq (hcard_eq (cTgt k))).symm ⟨k, rfl⟩).property
  have hcanon0_lt : canonM0 d0 < 64 := canonM0_lt d0
  have hcanon1_lt : canonM1 d0 d1 a < 64 := canonM1_lt d0 d1 a
  refine ⟨σ, ?_, ?_⟩
  · apply mask_ext_lt64 (maskOfRow6_lt _) hcanon0_lt
    intro k
    rw [maskOfRow6_testBit, canonM0_testBit]
    have hp := hpres k
    dsimp only [cSrc, cTgt] at hp
    cases hu0 : u0 (σ.symm k) <;> cases hu1 : u1 (σ.symm k) <;>
      simp only [hu0, hu1] at hp <;> (split_ifs at hp <;> simp_all; try omega)
  · apply mask_ext_lt64 (maskOfRow6_lt _) hcanon1_lt
    intro k
    rw [maskOfRow6_testBit, canonM1_testBit]
    have hp := hpres k
    dsimp only [cSrc, cTgt] at hp
    cases hu0 : u0 (σ.symm k) <;> cases hu1 : u1 (σ.symm k) <;>
      simp only [hu0, hu1] at hp <;> (split_ifs at hp <;> simp_all; try omega)

theorem exists_pairing_six (M : Fin 6 → Fin 6 → Bool) :
    ∃ e : (Fin 3 × Bool) ≃ Fin 6,
      ∀ b1 b2 : Fin 6, b1 ≠ b2 →
        ¬ PairBad (neighbours e M b1) (neighbours e M b2) (fun _ => false) := by
  classical
  let rowOf : Fin 6 → (Fin 6 → Bool) := fun b a => M a b
  let Rrows : Finset (Fin 6 → Bool) :=
    (Finset.univ.image rowOf).filter (fun u => 2 ≤ popcount6 (maskOfRow6 u))
  by_cases hRle : Rrows.card ≤ 1
  · let e0 := equivOfTuple (pairingTuple 0) (pairingTuple_valid (by decide))
    refine ⟨e0, fun b1 b2 _ hbad => ?_⟩
    have hge1 : 2 ≤ popcount6 (maskOfRow6 (rowOf b1)) := by
      by_contra hlt
      exact hbad.1 (doubleStar_of_popcount_le_one (rowOf b1) e0 (by omega))
    have hge2 : 2 ≤ popcount6 (maskOfRow6 (rowOf b2)) := by
      by_contra hlt
      exact hbad.2.1 (doubleStar_of_popcount_le_one (rowOf b2) e0 (by omega))
    have hm1 : rowOf b1 ∈ Rrows := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem rowOf (Finset.mem_univ b1), hge1⟩
    have hm2 : rowOf b2 ∈ Rrows := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem rowOf (Finset.mem_univ b2), hge2⟩
    have heq : rowOf b1 = rowOf b2 := Finset.card_le_one.mp hRle _ hm1 _ hm2
    have hne_pair : neighbours e0 M b1 = neighbours e0 M b2 := by
      funext i
      change (rowOf b1 (e0 (i, false)), rowOf b1 (e0 (i, true))) =
        (rowOf b2 (e0 (i, false)), rowOf b2 (e0 (i, true)))
      rw [heq]
    rw [hne_pair] at hbad
    rcases hbad.2.2 with hlt | hlt <;> exact Nat.lt_irrefl _ (hlt 0)
  · have hR2 : 2 ≤ Rrows.card := by omega
    have hRne : Rrows.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0R, hu0max⟩ := Finset.exists_max_image Rrows (fun u => popcount6 (maskOfRow6 u)) hRne
    have hEne : (Rrows.erase u0).Nonempty := by
      have hc : (Rrows.erase u0).card = Rrows.card - 1 := Finset.card_erase_of_mem hu0R
      exact Finset.card_pos.mp (by omega)
    obtain ⟨u1, hu1E, hu1max⟩ := Finset.exists_max_image (Rrows.erase u0) (fun u => popcount6 (maskOfRow6 u)) hEne
    have hu1R : u1 ∈ Rrows := (Finset.mem_erase.mp hu1E).2
    have hu1ne0 : u1 ≠ u0 := (Finset.mem_erase.mp hu1E).1
    set d0 := popcount6 (maskOfRow6 u0)
    set d1 := popcount6 (maskOfRow6 u1)
    set a := (Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true)).card
    have hd0_eq : (Finset.univ.filter (fun i : Fin 6 => u0 i = true)).card = d0 :=
      (popcount6_eq_card u0).symm
    have hd1_eq : (Finset.univ.filter (fun i : Fin 6 => u1 i = true)).card = d1 :=
      (popcount6_eq_card u1).symm
    have hd0_ge : 2 ≤ d0 := (Finset.mem_filter.mp hu0R).2
    have hd0_le : d0 ≤ 6 := by rw [← hd0_eq]; exact (Finset.card_le_univ _).trans (by simp)
    have hd1_ge : 2 ≤ d1 := (Finset.mem_filter.mp hu1R).2
    have hd1_le : d1 ≤ d0 := hu0max u1 hu1R
    have ha_le1 : a ≤ d0 := by
      rw [← hd0_eq]; exact Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
    have ha_le2 : a ≤ d1 := by
      rw [← hd1_eq]; exact Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
    have ha_ge : d1 ≤ a + (6 - d0) := by
      have hcard_u : (Finset.univ.filter (fun i : Fin 6 => u0 i = true) ∪
          Finset.univ.filter (fun i : Fin 6 => u1 i = true)).card ≤ 6 :=
        (Finset.card_le_univ _).trans (by simp)
      have hincl := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun i : Fin 6 => u0 i = true))
        (Finset.univ.filter (fun i : Fin 6 => u1 i = true))
      have hint_eq : Finset.univ.filter (fun i : Fin 6 => u0 i = true) ∩
          Finset.univ.filter (fun i : Fin 6 => u1 i = true) =
          Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) := by
        ext i; simp
      rw [hint_eq, hd0_eq, hd1_eq] at hincl
      omega
    have hne_ad : ¬(a = d0 ∧ d1 = a) := by
      rintro ⟨h1, h2⟩
      apply hu1ne0
      have hsub0 : Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) ⊆
          Finset.univ.filter (fun i : Fin 6 => u0 i = true) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
      have hsub1 : Finset.univ.filter (fun i : Fin 6 => u0 i = true ∧ u1 i = true) ⊆
          Finset.univ.filter (fun i : Fin 6 => u1 i = true) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have heq0 := Finset.eq_of_subset_of_card_le hsub0 (by rw [hd0_eq, ← h1])
      have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hd1_eq, h2])
      have heq01 : Finset.univ.filter (fun i : Fin 6 => u0 i = true) =
          Finset.univ.filter (fun i : Fin 6 => u1 i = true) := heq0.symm.trans heq1
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 6 => u0 j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin 6 => u1 j = true) := by rw [heq01]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hu0' : u0 i <;> cases hu1' : u1 i <;> simp_all
    obtain ⟨σ, hσ0, hσ1⟩ := exists_normalizing_perm u0 u1 d0 d1 a hd0_eq hd1_eq rfl
    let pull : (Fin 6 → Bool) → Nat := fun u => maskOfRow6 (fun i => u (σ.symm i))
    have hpull_pop : ∀ u : Fin 6 → Bool, popcount6 (pull u) = popcount6 (maskOfRow6 u) := by
      intro u
      rw [popcount6_eq_card, popcount6_eq_card]
      apply Finset.card_bij (fun i _ => σ.symm i)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i1 _ i2 _ he; exact σ.symm.injective he
      · intro j hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hj ⊢
        exact hj
    have hpull_inj : Function.Injective pull := by
      intro u v huv
      funext i
      have hbit := congrArg (fun n => n.testBit (σ i).val) huv
      simp only [pull, maskOfRow6_testBit, Equiv.symm_apply_apply] at hbit
      exact hbit
    set S : Finset Nat := Rrows.image pull
    have hScard : S.card ≤ 6 := by
      calc
        S.card ≤ Rrows.card := Finset.card_image_le
        _ ≤ (Finset.univ.image rowOf).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
        _ = 6 := by simp
    have hst : StateOK [canonM0 d0, canonM1 d0 d1 a] (canonAvail d0 d1 a) 4 S := by
      have hm0S : canonM0 d0 ∈ S := hσ0 ▸ Finset.mem_image_of_mem pull hu0R
      have hm1S : canonM1 d0 d1 a ∈ S := hσ1 ▸ Finset.mem_image_of_mem pull hu1R
      have hne01 : canonM0 d0 ≠ canonM1 d0 d1 a := by
        rw [← hσ0, ← hσ1]
        exact fun he => hu1ne0 (hpull_inj he).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
        exact maskOfRow6_lt _
      · intro m hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hm0S
        · exact hm1S
      · intro m hm hmn
        obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hm
        have hlt64 : pull u < 64 := maskOfRow6_lt _
        rw [canonAvail_testBit d0 d1 a hlt64, decide_eq_true_eq]
        have hne_u0 : pull u ≠ canonM0 d0 := fun he => hmn (he ▸ List.Mem.head _)
        have hne_u1 : pull u ≠ canonM1 d0 d1 a := fun he => hmn (he ▸ List.Mem.tail _ (List.Mem.head _))
        have hu_ne_u0 : u ≠ u0 := fun he => hne_u0 (by rw [he]; exact hσ0)
        have hpop_ge : 2 ≤ popcount6 (pull u) := by
          rw [hpull_pop]; exact (Finset.mem_filter.mp huR).2
        have hpop_le : popcount6 (pull u) ≤ d1 := by
          rw [hpull_pop]
          exact hu1max u (Finset.mem_erase.mpr ⟨hu_ne_u0, huR⟩)
        exact ⟨hne_u0, hne_u1, hpop_ge, hpop_le⟩
      · have hpair_sub : ({canonM0 d0, canonM1 d0 d1 a} : Finset Nat) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hdisj : Disjoint (S.filter (fun m => m ∉ [canonM0 d0, canonM1 d0 d1 a]))
            ({canonM0 d0, canonM1 d0 d1 a} : Finset Nat) := by
          rw [Finset.disjoint_left]
          intro x hx hxp
          have hxn := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · exact hxn (List.Mem.head _)
          · exact hxn (List.Mem.tail _ (List.Mem.head _))
        have hunion_sub : S.filter (fun m => m ∉ [canonM0 d0, canonM1 d0 d1 a]) ∪
            {canonM0 d0, canonM1 d0 d1 a} ⊆ S :=
          Finset.union_subset (Finset.filter_subset _ S) hpair_sub
        have hc := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne01] at hc
        omega
    obtain ⟨tr, htr⟩ := check_canon_root d0 d1 a hd0_ge hd0_le hd1_ge hd1_le ha_le1 ha_le2 ha_ge hne_ad
    obtain ⟨pi, hpi, hnc⟩ := checkTree_sound tr [canonM0 d0, canonM1 d0 d1 a] (canonAvail d0 d1 a) 4 S htr hst
    let e_pi := equivOfTuple (pairingTuple pi) (pairingTuple_valid hpi)
    let e : (Fin 3 × Bool) ≃ Fin 6 := e_pi.trans σ.symm
    refine ⟨e, fun b1 b2 _ hbad => ?_⟩
    have hge1 : 2 ≤ popcount6 (maskOfRow6 (rowOf b1)) := by
      by_contra hlt
      exact hbad.1 (doubleStar_of_popcount_le_one (rowOf b1) e (by omega))
    have hge2 : 2 ≤ popcount6 (maskOfRow6 (rowOf b2)) := by
      by_contra hlt
      exact hbad.2.1 (doubleStar_of_popcount_le_one (rowOf b2) e (by omega))
    have hm1 : pull (rowOf b1) ∈ S := Finset.mem_image_of_mem pull
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rowOf (Finset.mem_univ b1), hge1⟩)
    have hm2 : pull (rowOf b2) ∈ S := Finset.mem_image_of_mem pull
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rowOf (Finset.mem_univ b2), hge2⟩)
    have hfalse := hnc (pull (rowOf b1)) hm1 (pull (rowOf b2)) hm2
    have hnpb := no_pairBad_of_badAdj_false hpi
      (fun i => rowOf b1 (σ.symm i)) (fun i => rowOf b2 (σ.symm i)) hfalse
    exact hnpb hbad

theorem matrix_representable (M : Fin 6 → Fin 6 → Bool) :
    Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) 3 := by
  obtain ⟨e, he⟩ := exists_pairing_six M
  have hfeas : Ranks.Feasible (fun b => Orientations.row (neighbours e M b) (fun _ => false)) :=
    Orientations.feasible_of_no_pairBad (neighbours e M) (fun _ => false) he
  exact Crown.PairingWords.of_feasible (by decide) e M hfeas

end Crown.SixCover

section Bridge

private theorem crown_to_oma {A B : Type} [DecidableEq A] [DecidableEq B] {k : ℕ}
    {M : A → B → Bool} (h : Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) k) :
    ∃ w, OMA.S_wp_bipartite_graph.IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  obtain ⟨w, _, hunif, halt⟩ := h
  refine ⟨w, hunif, fun a b hab => ?_⟩
  have hadj :
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true).Adj a b ↔
        (Crown.BalancedLarge.matrixGraph M).Adj a b := by
    cases a <;> cases b <;> simp [SimpleGraph.fromRel_adj, Crown.BalancedLarge.matrixGraph]
  have hfilt :
      Crown.Alternates w a b ↔ OMA.S_wp_bipartite_graph.Alternate w a b := Iff.rfl
  exact hadj.trans ((halt a b hab).trans hfilt)

end Bridge

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1_H3_R1.H1 := by
  intro M
  exact crown_to_oma (Crown.SixCover.matrix_representable M)
