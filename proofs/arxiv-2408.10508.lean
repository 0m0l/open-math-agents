import OMAStatements.S_arxiv_2408_10508
import Mathlib

/-!
A quantitative form of Ji, Li and Wang's middle-stair conjecture. Theorem
`ParallelFiring.transient` gives a polynomial bound on the time to period two.
The argument uses a centered integer potential on the entire orbit.
The earlier proof of the qualitative result is by @DanielZagaynov
(commit 7512fe06e0ed2e82aa0aa274d9c8d62ed634e182). The firing indicator,
odometer, and their update equations below adapt that proof.
See also Wang and Lannan, arXiv:2608.04153, for the qualitative result.
-/

namespace ParallelFiring
open Finset Matrix OMA.S_arxiv_2408_10508

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem symmetry (u v : V → ℤ) :
    u ⬝ᵥ (G.lapMatrix ℤ *ᵥ v) = v ⬝ᵥ (G.lapMatrix ℤ *ᵥ u) := by
  simpa only [(G.isSymm_lapMatrix ℤ).eq] using dotProduct_transpose_mulVec (G.lapMatrix ℤ) u v

private theorem mass_zero (u : V → ℤ) : ∑ v, (G.lapMatrix ℤ *ᵥ u) v = 0 := by
  rw [← one_dotProduct, symmetry,
    show G.lapMatrix ℤ *ᵥ 1 = 0 from G.lapMatrix_mulVec_const_eq_zero, dotProduct_zero]

variable (σ : V → ℕ)

def chips (t : ℕ) (v : V) : ℤ := (step G)^[t] σ v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L5-L6 (via LTS Wiki)
def fire (t : ℕ) (v : V) : ℤ := if G.degree v ≤ (step G)^[t] σ v then 1 else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L13-L15 (via LTS Wiki)
def odom : ℕ → V → ℤ
  | 0 => 0
  | t+1 => odom t + fire G σ t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L49-L64 (via LTS Wiki)
private theorem advance (t : ℕ) :
    chips G σ (t+1) = chips G σ t - G.lapMatrix ℤ *ᵥ fire G σ t := by
  funext v
  rw [Pi.sub_apply, G.lapMatrix_mulVec_apply]
  simp only [chips, Function.iterate_succ_apply', step, fire, sum_boole]
  split <;> simp [*]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L105-L114 (via LTS Wiki)
private theorem balance (t : ℕ) :
    G.lapMatrix ℤ *ᵥ odom G σ t = chips G σ 0 - chips G σ t := by
  induction t with
  | zero => simp [odom]
  | succ t ih => rw [odom, mulVec_add, ih, advance]; abel

private theorem total (t : ℕ) :
    ∑ v, chips G σ t v = (∑ v, σ v : ℕ) := by
  have h := mass_zero G (odom G σ t)
  rw [balance] at h
  simp only [Pi.sub_apply, sum_sub_distrib, sub_eq_zero, chips, Function.iterate_zero,
    id_eq, ← Nat.cast_sum] at h
  simpa only [chips, Nat.cast_sum] using h.symm

/-- Truncate the odometer at its height at y. Its new Laplacian is still
bounded above by the initial chips. At y the edge to x absorbs the drop. -/
private theorem edge_bound (t : ℕ) {x y : V} (h : G.Adj x y) :
    odom G σ t x - odom G σ t y ≤ (∑ v, σ v : ℕ) := by
  let u := odom G σ t
  let f (v : V) := max (u v - u y) 0
  have hf (v : V) : 0 ≤ f v := le_max_right _ _
  have cap (v : V) (_ : v ∈ univ) : 0 ≤ (σ v : ℤ) - (G.lapMatrix ℤ *ᵥ f) v := by
    rw [G.lapMatrix_mulVec_apply]
    by_cases hv : u v ≤ u y
    · rw [show f v = 0 from max_eq_right (by omega), mul_zero]
      have := sum_nonneg (s := G.neighborFinset v) (fun w _ => hf w)
      omega
    have hh : (G.lapMatrix ℤ *ᵥ u) v = (σ v : ℤ) - chips G σ t v :=
      congrFun (balance G σ t) v
    rw [G.lapMatrix_mulVec_apply] at hh
    have hle := sum_le_sum (s := G.neighborFinset v)
      (fun w _ => (le_max_left (u w - u y) 0 : u w - u y ≤ f w))
    rw [sum_sub_distrib, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at hle
    rw [show f v = u v - u y from max_eq_left (by omega), mul_sub]
    have hc : 0 ≤ chips G σ t v := Int.natCast_nonneg _
    linarith
  have hi := single_le_sum cap (mem_univ y)
  rw [sum_sub_distrib, mass_zero, G.lapMatrix_mulVec_apply, show f y = 0 by simp [f]] at hi
  have hj := single_le_sum (s := G.neighborFinset y) (fun v _ => hf v)
    ((G.mem_neighborFinset y x).mpr h.symm)
  rw [Nat.cast_sum]
  change u x - u y ≤ _
  linarith [show u x - u y ≤ f x from le_max_left _ _, Int.natCast_nonneg (σ y)]

private theorem spread (hc : G.Connected) (t : ℕ) (x y : V) :
    odom G σ t x - odom G σ t y ≤ (G.diam : ℤ) * (∑ v, σ v : ℕ) := by
  have := hc.nonempty
  have walk {a b : V} (p : G.Walk a b) :
      odom G σ t a - odom G σ t b ≤ (p.length : ℤ) * (∑ v, σ v : ℕ) := by
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [edge_bound G σ t h]
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  have h := (hp.le.trans (G.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc)))
  exact (walk p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

/-- Distance in chips from the upper end of the open band. -/
def gap : ℤ := 2 * (G.edgeFinset.card : ℤ) - (∑ v, σ v : ℕ)

def margin : ℤ := min (gap G σ) (Fintype.card V - gap G σ)

/-- Center the firing thresholds without changing the sign decision. -/
def score (t : ℕ) (v : V) : ℤ :=
  Fintype.card V * (chips G σ t v - G.degree v) + gap G σ

private theorem centered (t : ℕ) : ∑ v, score G σ t v = 0 := by
  unfold score gap
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, total, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  ring

private theorem score_balance (t : ℕ) : score G σ t =
    score G σ 0 - (Fintype.card V : ℤ) • (G.lapMatrix ℤ *ᵥ odom G σ t) := by
  rw [balance]
  funext v
  simp only [score, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem score_bound (hc : G.Connected) (hk : gap G σ < Fintype.card V)
    (hk' : 0 < gap G σ) (t j : ℕ) :
    odom G σ t ⬝ᵥ score G σ j ≤
      (G.diam : ℤ) * (∑ v, σ v : ℕ) * Fintype.card V * (∑ v, σ v : ℕ) := by
  have := hc.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,_,hl⟩ := exists_min_image univ (odom G σ t) univ_nonempty
  rw [← total G σ j]
  let D := (G.diam : ℤ) * (∑ v, chips G σ j v)
  calc
    _ = ∑ v, (odom G σ t v - odom G σ t a) * score G σ j v := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, centered, mul_zero, sub_zero, dotProduct]
    _ ≤ ∑ v, D * Fintype.card V * chips G σ j v := by
      refine sum_le_sum fun v hv => ?_
      have hdeg : (1 : ℤ) ≤ G.degree v := by
        exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
      have hle : score G σ j v ≤ Fintype.card V * chips G σ j v := by
        unfold score
        nlinarith
      have hD : odom G σ t v - odom G σ t a ≤ D := by
        unfold D
        rw [total]
        exact spread G σ hc t v a
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (hl v hv))).trans
        (mul_le_mul_of_nonneg_right hD (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    _ = _ := by rw [← mul_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L116-L134 (via LTS Wiki)
/-- The cross term uses successive odometers, so a two-step change in
the odometer appears after taking a single difference in the potential. -/
def potential (t : ℕ) : ℤ :=
  odom G σ t ⬝ᵥ score G σ 0 + odom G σ (t+1) ⬝ᵥ score G σ t

private theorem increment (t : ℕ) :
    potential G σ (t+1) - potential G σ t =
      (fire G σ t + fire G σ (t+1) - 1) ⬝ᵥ score G σ (t+1) := by
  have swap : potential G σ t =
      odom G σ (t+1) ⬝ᵥ score G σ 0 + odom G σ t ⬝ᵥ score G σ (t+1) := by
    unfold potential
    rw [score_balance G σ t, score_balance G σ (t+1), dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, symmetry]
    ring
  rw [swap, potential, add_sub_add_left_eq_sub, ← sub_dotProduct,
    sub_dotProduct (fire G σ t + _), one_dotProduct, centered, sub_zero]
  congr 1
  rw [odom, odom]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L200-L219 (via LTS Wiki)
omit [DecidableEq V] in
/-- Each vertex that repeats its firing decision contributes at least
the distance to the closer endpoint of the chip band. -/
private theorem contribution (t : ℕ) (v : V) :
    (if fire G σ t v = fire G σ (t+1) v then margin G σ else 0) ≤
      (fire G σ t v + fire G σ (t+1) v - 1) * score G σ (t+1) v := by
  unfold score chips margin fire
  have hp := Int.natCast_nonneg (Fintype.card V)
  by_cases h : G.degree v ≤ (step G)^[t+1] σ v
  · have hz : 0 ≤ ((step G)^[t+1] σ v : ℤ) - G.degree v := by omega
    have := mul_nonneg hp hz
    split_ifs <;> norm_num only [zero_mul, one_mul] <;> omega
  · have hz : ((step G)^[t+1] σ v : ℤ) - G.degree v ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hz hp
    rw [mul_neg_one] at this
    split_ifs <;> norm_num only [zero_mul, neg_one_mul] <;> omega


def repeats (t : ℕ) : ℕ :=
  (univ.filter fun v => fire G σ t v = fire G σ (t+1) v).card

/-- A bound on the weighted number of repeats. -/
noncomputable def budget : ℤ :=
  2 * G.diam * (∑ v, σ v : ℕ) * Fintype.card V * (∑ v, σ v : ℕ)

/-- Count all vertex-time pairs that break alternation, over any time horizon. -/
theorem repeat_bound (hc : G.Connected) (hm : 0 < margin G σ) (T : ℕ) :
    (∑ t ∈ range T, repeats G σ t : ℕ) * margin G σ ≤ budget G σ := by
  obtain ⟨hg,hk⟩ := lt_min_iff.mp hm
  have start : 0 ≤ potential G σ 0 := by
    simp only [potential, odom, zero_dotProduct, zero_add]
    apply sum_nonneg
    intro v _
    unfold fire score chips
    split
    next h =>
      rw [one_mul]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) hg.le
    next => simp
  have step (t : ℕ) : (repeats G σ t : ℤ) * margin G σ ≤
      potential G σ (t+1) - potential G σ t := by
    rw [increment]
    have h := sum_le_sum (s := univ) (fun v _ => contribution G σ t v)
    rw [← sum_filter, sum_const, nsmul_eq_mul] at h
    exact h
  rw [Nat.cast_sum, sum_mul]
  refine (sum_le_sum (fun t _ => step t)).trans ?_
  rw [sum_range_sub]
  have bound := score_bound G σ hc (sub_pos.mp hk) hg
  have h := add_le_add (bound T 0) (bound (T+1) T)
  unfold budget
  unfold potential at start ⊢
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/proofs/arxiv-2408.10508.lean#L265-L373 (via LTS Wiki)
private theorem two_cycle (t : ℕ) (hc : G.Connected) (ht : repeats G σ t = 0) :
    (step G)^[t+2] σ = (step G)^[t] σ ∧ (step G)^[t+1] σ ≠ (step G)^[t] σ := by
  have halt : fire G σ t + fire G σ (t+1) = 1 := by
    funext v
    have ne : fire G σ t v ≠ fire G σ (t+1) v := by
      intro he
      have pos : 0 < repeats G σ t := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,he⟩⟩
      omega
    simp only [Pi.add_apply, Pi.one_apply, fire] at ne ⊢
    split_ifs <;> omega
  constructor
  · have h : chips G σ (t+2) = chips G σ t := by
      rw [advance, advance, sub_sub, ← mulVec_add, halt,
        show G.lapMatrix ℤ *ᵥ 1 = 0 from G.lapMatrix_mulVec_const_eq_zero, sub_zero]
    exact funext fun v => Nat.cast_injective (R := ℤ) (congrFun h v)
  · intro he
    obtain ⟨v⟩ := hc.nonempty
    have h := congrFun halt v
    simp only [Pi.add_apply, Pi.one_apply, fire, he] at h
    omega

/-- If the total M is inside the open middle band, period two starts
by time 2 diam(G) |V| M² divided by the distance to the nearer endpoint. -/
theorem transient (hc : G.Connected)
    (h1 : 2 * G.edgeFinset.card - Fintype.card V < ∑ v, σ v)
    (h2 : ∑ v, σ v < 2 * G.edgeFinset.card) :
    ∃ t : ℕ, (t : ℤ) * margin G σ ≤ budget G σ ∧
      (step G)^[t+2] σ = (step G)^[t] σ ∧ (step G)^[t+1] σ ≠ (step G)^[t] σ := by
  have hm : 0 < margin G σ := by unfold margin gap; omega
  have bound := repeat_bound G σ hc hm
  by_contra h
  have all (T : ℕ) : T ≤ ∑ t ∈ range T, repeats G σ t := by
    induction T with
    | zero => omega
    | succ T ih =>
      rw [sum_range_succ]
      by_cases hr : repeats G σ T = 0
      · have ht := (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ih) hm.le).trans (bound T)
        exact (h ⟨T, ht, two_cycle G σ T hc hr⟩).elim
      · omega
  let T := (budget G σ).toNat + 1
  have hle := (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (all T)) hm.le).trans (bound T)
  have hlow : (T : ℤ) ≤ T * margin G σ :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  dsimp [T] at hle hlow
  omega

end ParallelFiring

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_10508.main := by
  intro V _ _ G _ hc σ h1 h2
  obtain ⟨t, _, h⟩ := ParallelFiring.transient G σ hc h1 h2
  exact ⟨t, h⟩
