import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from the independence-number form (Lovász–Saks, Nisan–Wigderson)

This file reduces the log-rank conjecture to a statement about large independent sets: every
finite simple graph on `n` vertices whose real adjacency matrix has rank `r` has an independent
set of size at least `n / 2^(C log₂^k r + C)`.

* The independence form follows from the log-rank conjecture: a depth-`d` protocol for the
  adjacency function `(u, v) ↦ [u ~ v]` (communication matrix `A(G)`) has at most `2^d`
  `0`-leaves containing diagonal entries `(v, v)`; for such a leaf `S × T` the vertices of
  `S ∩ T` are pairwise non-adjacent, so one of them contains at least `n / 2^d` vertices.
  It is weaker than the chromatic-number form (`α(G) ≥ n / χ(G)`), so the open core here is
  weaker than the colouring core of `R9`; still it is equivalent to the target.
* Conversely (`main` below), fix `f` with `r = rank M_f`, and form the conflict graph on the
  `1`-entries of `f`: distinct `p = (x, y)` and `q = (x', y')` are adjacent unless
  `f x y' = f x' y = true`. An independent set `I` spans an all-ones rectangle (the rows of
  `I` times the columns of `I`), which has at least `|I|` entries (`rect_of_indep`). The
  adjacency matrix is `J - A ⊙ B` with `rank A, rank B ≤ r`, so its rank is at most
  `r^2 + 1` (`rank_conflict_le`, via `rank_hadamard_le`). Either the `1`-entries or the
  `0`-entries (of `!f`, rank at most `r + 1`) fill half of `X × Y`, so `f` has a monochromatic
  rectangle with at least a `2^(-(C' log^k r + C'))` fraction of the entries (`mono_rect`).
  This is exactly the hypothesis of the Nisan–Wigderson theorem `H2`, and the resulting
  protocol tree with `2^(polylog r)` leaves is balanced to depth `polylog r` as in `R5`.

Hypotheses:
* `H1` (open core): the independence-number form above.
* `H2` (true, Nisan–Wigderson), verbatim `R5.H2`: a monochromatic rectangle bound gives
  protocols with at most `2^(C' log^k' r + C')` leaves.
-/

namespace OMA.R_wpc_log_rank_conjecture_R12

open OMA.S_wpc_log_rank_conjecture

/-- Independence-number form: every finite simple graph on `n` vertices whose real adjacency
matrix has rank `r` has an independent set of size at least `n / 2^(C log₂^k r + C)`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      (Fintype.card V : ℝ) ≤
        (S.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C)

/-- Nisan–Wigderson: a monochromatic rectangle bound gives protocols with at most
`2^(C' log^k' r + C')` leaves. The leaf count is the structural recursion with value `1` on
leaves and the sum of the children's counts on internal nodes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (C : ℝ),
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤
          (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)) →
    ∃ (k' : ℕ) (C' : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X]
      [DecidableEq Y] (f : X → Y → Bool), ∃ P : Protocol X Y,
        (∀ x y, P.eval x y = f x y) ∧
        ((Protocol.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ a b => a + b)
            (fun _ _ _ a b => a + b) P : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (C' * Real.logb 2 (commMatrix f).rank ^ k' + C')


/-- A Hadamard (entrywise) product has rank at most the product of the ranks: its columns lie
in the image of the tensor product of the two column spaces under pointwise multiplication. -/
lemma rank_hadamard_le {V W : Type} [Fintype V] [Fintype W] (A B : Matrix V W ℝ) :
    (Matrix.hadamard A B).rank ≤ A.rank * B.rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols A,
    Matrix.rank_eq_finrank_span_cols B]
  set SA := Submodule.span ℝ (Set.range A.col)
  set SB := Submodule.span ℝ (Set.range B.col)
  let φ : TensorProduct ℝ SA SB →ₗ[ℝ] (V → ℝ) :=
    TensorProduct.lift ((LinearMap.mul ℝ (V → ℝ)).compl₁₂ SA.subtype SB.subtype)
  have hle : Submodule.span ℝ (Set.range (Matrix.hadamard A B).col) ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨(⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ : SA) ⊗ₜ
      (⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩ : SB), ?_⟩
    ext i
    simp [φ, Matrix.col, Matrix.hadamard]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.hadamard A B).col))
      ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (TensorProduct ℝ SA SB) := LinearMap.finrank_range_le φ
    _ = _ := Module.finrank_tensorProduct

lemma rank_sub_le {V W : Type} [Fintype W] (A B : Matrix V W ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  exact Submodule.sub_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- The conflict graph on the `1`-entries of `f` has adjacency matrix `J - A ⊙ B` with
`rank A, rank B ≤ rank M_f`, so its rank is at most `(rank M_f)^2 + 1`. -/
lemma rank_conflict_le {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (G : SimpleGraph {p : X × Y // f p.1 p.2 = true}) [DecidableRel G.Adj]
    (hG : ∀ p q, G.Adj p q ↔ (p ≠ q ∧ ¬(f p.1.1 q.1.2 = true ∧ f q.1.1 p.1.2 = true))) :
    (G.adjMatrix ℝ).rank ≤ (commMatrix f).rank * (commMatrix f).rank + 1 := by
  classical
  set M := commMatrix f with hM
  set A := M.submatrix (fun p : {p : X × Y // f p.1 p.2 = true} => p.1.1)
    (fun q : {p : X × Y // f p.1 p.2 = true} => q.1.2) with hA
  set B := M.transpose.submatrix (fun p : {p : X × Y // f p.1 p.2 = true} => p.1.2)
    (fun q : {p : X × Y // f p.1 p.2 = true} => q.1.1) with hB
  have e : G.adjMatrix ℝ = Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) -
      Matrix.hadamard A B := by
    ext p q
    rw [SimpleGraph.adjMatrix_apply]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.hadamard_apply, hA, hB, hM,
      Matrix.submatrix_apply, Matrix.transpose_apply, commMatrix]
    by_cases hpq : p = q
    · subst hpq
      simp [p.2]
    · rcases Bool.eq_false_or_eq_true (f p.1.1 q.1.2) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (f q.1.1 p.1.2) with h2 | h2 <;>
      simp [hG, hpq, h1, h2]
  have hrA : A.rank ≤ M.rank := Matrix.rank_submatrix_le _ _ _
  have hrB : B.rank ≤ M.rank :=
    (Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_transpose M).le
  have hH := rank_hadamard_le A B
  have hJ := Matrix.rank_vecMulVec_le (fun _ : {p : X × Y // f p.1 p.2 = true} => (1 : ℝ))
    (fun _ : {p : X × Y // f p.1 p.2 = true} => (1 : ℝ))
  have hS := rank_sub_le (Matrix.vecMulVec (fun _ : {p : X × Y // f p.1 p.2 = true} => (1 : ℝ))
    (fun _ : {p : X × Y // f p.1 p.2 = true} => (1 : ℝ))) (Matrix.hadamard A B)
  have hAB := Nat.mul_le_mul hrA hrB
  rw [e]
  omega

/-- A colouring of the conflict graph with `m` colours gives `m` all-ones rectangles covering
the `1`-entries: colour class `i` contributes its rows times its columns. -/
lemma cover_of_coloring {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (m : ℕ) (c : {p : X × Y // f p.1 p.2 = true} → Fin m)
    (hc : ∀ p q, p ≠ q → ¬(f p.1.1 q.1.2 = true ∧ f q.1.1 p.1.2 = true) → c p ≠ c q) :
    ∃ W : Finset (Finset X × Finset Y),
      (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧ W.card ≤ m := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin m =>
      ((Finset.univ.filter (fun p => c p = i)).image (fun p => p.1.1),
        (Finset.univ.filter (fun p => c p = i)).image (fun p => p.1.2))), ?_, ?_, ?_⟩
  · intro S hS x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_cases hpq : p = q
    · subst hpq
      exact p.2
    · by_contra hf
      exact hc p q hpq (fun h => hf h.1) (hp.trans hq.symm)
  · intro x y hf
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c ⟨(x, y), hf⟩)), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨(x, y), hf⟩, by simp, rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨(x, y), hf⟩, by simp, rfl⟩
  · exact Finset.card_image_le.trans (by simp)

lemma logb_rank_nonneg (r : ℕ) : 0 ≤ Real.logb 2 (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma logb_le_succ (r r' : ℕ) (h : r' ≤ r + 1) :
    Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (r : ℝ) + 1 := by
  have h0 := logb_rank_nonneg r
  rcases Nat.eq_zero_or_pos r' with h' | h'
  · simp only [h', Nat.cast_zero, Real.logb_zero]
    linarith
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have : r' = 1 := by omega
    simp only [this, Nat.cast_one, Real.logb_one]
    linarith
  · have hle : (r' : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : r' ≤ 2 * r)
    calc Real.logb 2 (r' : ℝ) ≤ Real.logb 2 (2 * r) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h') hle
      _ = Real.logb 2 2 + Real.logb 2 r :=
          Real.logb_mul (by norm_num) (by exact_mod_cast hr.ne')
      _ = Real.logb 2 r + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; ring


/-- `M_{!f} = J - M_f`, so the rank grows by at most one. -/
lemma rank_not_le {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix (fun x y => !f x y)).rank ≤ (commMatrix f).rank + 1 := by
  have e : commMatrix (fun x y => !f x y) =
      Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) - commMatrix f := by
    ext x y
    simp only [commMatrix, Matrix.sub_apply, Matrix.vecMulVec_apply]
    rcases Bool.eq_false_or_eq_true (f x y) with h | h <;> simp [h]
  have hsub : ∀ A B : Matrix X Y ℝ, (A - B).rank ≤ A.rank + B.rank := by
    intro A B
    unfold Matrix.rank
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  rw [e]
  have := hsub (Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))) (commMatrix f)
  have := Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
  omega

lemma logb_le_sq (r n : ℕ) (h : n ≤ r * r + 1) :
    Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) + 1 := by
  have h0 := logb_rank_nonneg r
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [hn, Nat.cast_zero, Real.logb_zero]
    linarith
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have : n = 1 := by subst hr; omega
    simp only [this, Nat.cast_one, Real.logb_one]
    linarith
  · have h2 : n ≤ 2 * (r * r) := by nlinarith
    have h3 : (n : ℝ) ≤ 2 * ((r : ℝ) * r) := by exact_mod_cast h2
    have hle : (n : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by rw [sq]; exact h3
    have hr' : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hr.ne')
    calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 (2 * (r : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn) hle
      _ = Real.logb 2 2 + Real.logb 2 ((r : ℝ) ^ 2) := Real.logb_mul (by norm_num) hr'
      _ = 2 * Real.logb 2 r + 1 := by
          rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow]; push_cast; ring

lemma pow_bound (L L' : ℝ) (k : ℕ) (hL : 0 ≤ L) (hL' : 0 ≤ L') (h : L' ≤ 2 * L + 3) :
    L' ^ k ≤ 5 ^ k * (L ^ k + 1) := by
  have hLk : 0 ≤ L ^ k := pow_nonneg hL k
  rcases le_total L 1 with h1 | h1
  · calc L' ^ k ≤ 5 ^ k := pow_le_pow_left₀ hL' (by linarith) k
      _ ≤ 5 ^ k * (L ^ k + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc L' ^ k ≤ (5 * L) ^ k := pow_le_pow_left₀ hL' (by linarith) k
      _ = 5 ^ k * L ^ k := mul_pow 5 L k
      _ ≤ 5 ^ k * (L ^ k + 1) := by
          have : (0 : ℝ) ≤ 5 ^ k := by positivity
          nlinarith

/-- An independent set of the conflict graph spans an all-ones rectangle with at least as many
entries: its rows times its columns. -/
lemma rect_of_indep {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (S : Finset {p : X × Y // f p.1 p.2 = true})
    (hS : ∀ p ∈ S, ∀ q ∈ S, f p.1.1 q.1.2 = true) :
    ∃ (A : Finset X) (B : Finset Y), (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      S.card ≤ A.card * B.card := by
  refine ⟨S.image (fun p => p.1.1), S.image (fun p => p.1.2), ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hS p hp q hq
  · rw [← Finset.card_product]
    calc S.card = (S.image (fun p => p.1)).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := Finset.card_le_card (by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)

/-- `H1` applied to the conflict graph of `f`: an all-ones rectangle whose size times
`2^(C L'^k + C)` bounds the number of `1`-entries, with `L' ≤ 2 log₂ rank M_f + 1`. -/
lemma ones_rect (k : ℕ) (C : ℝ)
    (h1n : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
        (Fintype.card V : ℝ) ≤
          (S.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C))
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (L' : ℝ), (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      0 ≤ L' ∧ L' ≤ 2 * Real.logb 2 ((commMatrix f).rank : ℝ) + 1 ∧
      ((Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card : ℝ) ≤
        (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * L' ^ k + C) := by
  classical
  let G : SimpleGraph {p : X × Y // f p.1 p.2 = true} :=
    { Adj := fun p q => p ≠ q ∧ ¬(f p.1.1 q.1.2 = true ∧ f q.1.1 p.1.2 = true)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2, h'.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨S, hS, hm⟩ := h1n _ G
  obtain ⟨A, B, hAB, hcard⟩ := rect_of_indep f S (fun p hp q hq => by
    by_cases hpq : p = q
    · subst hpq
      exact p.2
    · have hna : ¬ G.Adj p q := hS hp hq hpq
      by_contra hf
      exact hna ⟨hpq, fun h => hf h.1⟩)
  refine ⟨A, B, _, hAB, logb_rank_nonneg _,
    logb_le_sq _ _ (rank_conflict_le f G (fun _ _ => Iff.rfl)), ?_⟩
  have hV : (Fintype.card {p : X × Y // f p.1 p.2 = true} : ℝ) =
      ((Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card : ℝ) := by
    rw [Fintype.card_subtype]
  rw [← hV]
  calc (Fintype.card {p : X × Y // f p.1 p.2 = true} : ℝ)
      ≤ (S.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C) := hm
    _ ≤ (A.card : ℝ) * B.card *
        (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma two_mul_rpow_le (E F : ℝ) (h : E + 1 ≤ F) : 2 * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ F := by
  have e : (2 : ℝ) ^ (E + 1) = 2 ^ E * 2 := Real.rpow_add_one (by norm_num) E
  calc 2 * (2 : ℝ) ^ E = 2 ^ (E + 1) := by rw [e]; ring
    _ ≤ 2 ^ F := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The monochromatic rectangle bound: one of the colours fills half of `X × Y`, and the
rectangle from `ones_rect` for that colour is large. -/
lemma mono_rect (k : ℕ) (C : ℝ)
    (h1n : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
        (Fintype.card V : ℝ) ≤
          (S.card : ℝ) * (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C))
    (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (c : Bool), (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤ (A.card : ℝ) * B.card *
        (2 : ℝ) ^ ((|C| * 5 ^ k + |C| + 1) * Real.logb 2 (commMatrix f).rank ^ k +
          (|C| * 5 ^ k + |C| + 1)) := by
  classical
  set a : ℝ := |C| * 5 ^ k + |C| with hadef
  set L := Real.logb 2 ((commMatrix f).rank : ℝ) with hL
  have hL0 : 0 ≤ L := logb_rank_nonneg _
  set u := L ^ k with hu
  have hu0 : 0 ≤ u := pow_nonneg hL0 k
  have hC : ∀ v : ℝ, 0 ≤ v → C * v + C ≤ |C| * v + |C| := fun v hv => by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hv, le_abs_self C]
  have hz : ∀ L' : ℝ, 0 ≤ L' → L' ≤ 2 * L + 3 →
      C * L' ^ k + C + 1 ≤ (a + 1) * u + (a + 1) := by
    intro L' h0 h1
    have hp : L' ^ k ≤ 5 ^ k * (u + 1) := pow_bound L L' k hL0 h0 h1
    have := hC (L' ^ k) (pow_nonneg h0 k)
    have h2' : |C| * L' ^ k ≤ |C| * (5 ^ k * (u + 1)) :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg C)
    have h3' : 0 ≤ |C| * u := mul_nonneg (abs_nonneg C) hu0
    have h4' : a * u = |C| * 5 ^ k * u + |C| * u := by rw [hadef]; ring
    nlinarith
  obtain ⟨A1, B1, L1, hA1, hL10, hL1, hn1⟩ := ones_rect k C h1n f
  obtain ⟨A0, B0, L0, hA0, hL00, hL0', hn0⟩ := ones_rect k C h1n (fun x y => !f x y)
  have hL0'' := logb_le_succ _ _ (rank_not_le f)
  have hsum : (Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card +
      (Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true)).card =
        Fintype.card X * Fintype.card Y := by
    rw [← Fintype.card_prod, ← Finset.card_univ]
    have e : Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true) =
        Finset.univ.filter (fun p : X × Y => ¬ f p.1 p.2 = true) :=
      Finset.filter_congr (fun p _ => by simp)
    rw [e]
    exact Finset.card_filter_add_card_filter_not _
  have hsumR : ((Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card : ℝ) +
      ((Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true)).card : ℝ) =
        (Fintype.card X : ℝ) * Fintype.card Y := by exact_mod_cast hsum
  rcases le_total (Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true)).card
    (Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card with h | h
  · refine ⟨A1, B1, true, hA1, ?_⟩
    have hE := two_mul_rpow_le _ _ (hz L1 hL10 (by linarith))
    have hn : ((Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true)).card : ℝ) ≤
        (Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card := by exact_mod_cast h
    have hAB : 0 ≤ (A1.card : ℝ) * B1.card := by positivity
    calc (Fintype.card X : ℝ) * Fintype.card Y
        ≤ 2 * ((A1.card : ℝ) * B1.card * (2 : ℝ) ^ (C * L1 ^ k + C)) := by linarith
      _ = (A1.card : ℝ) * B1.card * (2 * (2 : ℝ) ^ (C * L1 ^ k + C)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hAB
  · refine ⟨A0, B0, false, fun x hx y hy => by simpa using hA0 x hx y hy, ?_⟩
    have hE := two_mul_rpow_le _ _ (hz L0 hL00 (by linarith))
    have hn : ((Finset.univ.filter (fun p : X × Y => f p.1 p.2 = true)).card : ℝ) ≤
        (Finset.univ.filter (fun p : X × Y => (!f p.1 p.2) = true)).card := by exact_mod_cast h
    have hAB : 0 ≤ (A0.card : ℝ) * B0.card := by positivity
    calc (Fintype.card X : ℝ) * Fintype.card Y
        ≤ 2 * ((A0.card : ℝ) * B0.card * (2 : ℝ) ^ (C * L0 ^ k + C)) := by linarith
      _ = (A0.card : ℝ) * B0.card * (2 * (2 : ℝ) ^ (C * L0 ^ k + C)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hAB

section Balance

variable {X Y : Type} (lv : Protocol X Y → ℕ)
  (hl : ∀ b, lv (.leaf b) = 1)
  (ha : ∀ g p q, lv (.alice g p q) = lv p + lv q)
  (hb : ∀ g p q, lv (.bob g p q) = lv p + lv q)

include hl ha hb in
lemma depth_lt_leaves (P : Protocol X Y) : P.depth + 1 ≤ lv P := by
  induction P with
  | leaf b => simp [Protocol.depth, hl]
  | alice g p q ihp ihq =>
    rw [ha]; simp only [Protocol.depth]; omega
  | bob g p q ihp ihq =>
    rw [hb]; simp only [Protocol.depth]; omega

include hl ha hb in
/-- A subtree `V` with between `t / 2` and `t` leaves, the rectangle `a × b` of inputs reaching
it, and the rest `R` of the tree with `V` replaced by a leaf. -/
lemma split (P : Protocol X Y) (t : ℕ) (ht : 1 ≤ t) (hP : t < lv P) :
    ∃ (V R : Protocol X Y) (a : X → Bool) (b : Y → Bool),
      t < 2 * lv V ∧ lv V ≤ t ∧ lv R + lv V ≤ lv P + 1 ∧
      (∀ x y, a x = true → b y = true → P.eval x y = V.eval x y) ∧
      (∀ x y, ¬ (a x = true ∧ b y = true) → P.eval x y = R.eval x y) := by
  induction P with
  | leaf c => rw [hl] at hP; omega
  | alice g p q ihp ihq =>
    rw [ha] at hP
    by_cases hpq : lv p ≤ lv q
    · by_cases hq : lv q ≤ t
      · refine ⟨q, .alice g p (.leaf false), g, fun _ => true, by omega, hq, ?_, ?_, ?_⟩
        · rw [ha, ha, hl]; omega
        · intro x y hx _
          simp [Protocol.eval, hx]
        · intro x y h
          have hx : g x = false := by simpa using h
          simp [Protocol.eval, hx]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihq (by omega)
        refine ⟨V, .alice g p R, fun x => g x && a x, b, h1, h2, ?_, ?_, ?_⟩
        · rw [ha, ha]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true] at hx
          simp only [Protocol.eval, hx.1, if_true]
          exact h4 x y hx.2 hy
        · intro x y h
          cases hgx : g x
          · simp [Protocol.eval, hgx]
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨by simp [hgx, hab.1], hab.2⟩
            simp only [Protocol.eval, hgx, if_true]
            exact h5 x y this
    · by_cases hp : lv p ≤ t
      · refine ⟨p, .alice g (.leaf false) q, fun x => !g x, fun _ => true, by omega, hp, ?_, ?_, ?_⟩
        · rw [ha, ha, hl]; omega
        · intro x y hx _
          have : g x = false := by simpa using hx
          simp [Protocol.eval, this]
        · intro x y h
          have hx : g x = true := by simpa using h
          simp [Protocol.eval, hx]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihp (by omega)
        refine ⟨V, .alice g R q, fun x => !g x && a x, b, h1, h2, ?_, ?_, ?_⟩
        · rw [ha, ha]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          simp only [Protocol.eval, hx.1]
          exact h4 x y hx.2 hy
        · intro x y h
          cases hgx : g x
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨by simp [hgx, hab.1], hab.2⟩
            simp only [Protocol.eval, hgx]
            exact h5 x y this
          · simp [Protocol.eval, hgx]
  | bob g p q ihp ihq =>
    rw [hb] at hP
    by_cases hpq : lv p ≤ lv q
    · by_cases hq : lv q ≤ t
      · refine ⟨q, .bob g p (.leaf false), fun _ => true, g, by omega, hq, ?_, ?_, ?_⟩
        · rw [hb, hb, hl]; omega
        · intro x y _ hy
          simp [Protocol.eval, hy]
        · intro x y h
          have hy : g y = false := by simpa using h
          simp [Protocol.eval, hy]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihq (by omega)
        refine ⟨V, .bob g p R, a, fun y => g y && b y, h1, h2, ?_, ?_, ?_⟩
        · rw [hb, hb]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true] at hy
          simp only [Protocol.eval, hy.1, if_true]
          exact h4 x y hx hy.2
        · intro x y h
          cases hgy : g y
          · simp [Protocol.eval, hgy]
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨hab.1, by simp [hgy, hab.2]⟩
            simp only [Protocol.eval, hgy, if_true]
            exact h5 x y this
    · by_cases hp : lv p ≤ t
      · refine ⟨p, .bob g (.leaf false) q, fun _ => true, fun y => !g y, by omega, hp, ?_, ?_, ?_⟩
        · rw [hb, hb, hl]; omega
        · intro x y _ hy
          have : g y = false := by simpa using hy
          simp [Protocol.eval, this]
        · intro x y h
          have hy : g y = true := by simpa using h
          simp [Protocol.eval, hy]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihp (by omega)
        refine ⟨V, .bob g R q, a, fun y => !g y && b y, h1, h2, ?_, ?_, ?_⟩
        · rw [hb, hb]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
          simp only [Protocol.eval, hy.1]
          exact h4 x y hx hy.2
        · intro x y h
          cases hgy : g y
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨hab.1, by simp [hgy, hab.2]⟩
            simp only [Protocol.eval, hgy]
            exact h5 x y this
          · simp [Protocol.eval, hgy]

include hl ha hb in
/-- Balancing: `n` rounds of splitting handle up to `5 (6/5)^n` leaves. -/
lemma balance (n : ℕ) : ∀ P : Protocol X Y, lv P * 5 ^ n ≤ 6 ^ n * 5 →
    ∃ Q : Protocol X Y, Q.depth ≤ 2 * n + 4 ∧ ∀ x y, Q.eval x y = P.eval x y := by
  induction n with
  | zero =>
    intro P hP
    have := depth_lt_leaves lv hl ha hb P
    exact ⟨P, by simp at hP; omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro P hP
    by_cases h5 : lv P ≤ 5
    · have := depth_lt_leaves lv hl ha hb P
      exact ⟨P, by omega, fun _ _ => rfl⟩
    · set L := lv P with hL
      have ht1 : 1 ≤ 2 * L / 3 := by omega
      have ht2 : 2 * L / 3 < L := by omega
      obtain ⟨V, R, a, b, h1, h2, h3, h4, h5'⟩ := split lv hl ha hb P (2 * L / 3) ht1 ht2
      have hV : 6 * lv V ≤ 5 * L := by omega
      have hR : 6 * lv R ≤ 5 * L := by omega
      have hP' : L * (5 * 5 ^ n) ≤ 6 * 6 ^ n * 5 := by
        rw [pow_succ, pow_succ] at hP; nlinarith
      have key : ∀ m, 6 * m ≤ 5 * L → m * 5 ^ n ≤ 6 ^ n * 5 := by
        intro m hm
        have h6 : 6 * (m * 5 ^ n) ≤ 6 * (6 ^ n * 5) := by
          calc 6 * (m * 5 ^ n) = (6 * m) * 5 ^ n := by ring
            _ ≤ (5 * L) * 5 ^ n := Nat.mul_le_mul_right _ hm
            _ = L * (5 * 5 ^ n) := by ring
            _ ≤ 6 * 6 ^ n * 5 := hP'
            _ = 6 * (6 ^ n * 5) := by ring
        omega
      obtain ⟨QV, hQV, eV⟩ := ih V (key _ hV)
      obtain ⟨QR, hQR, eR⟩ := ih R (key _ hR)
      refine ⟨.alice a QR (.bob b QR QV), ?_, ?_⟩
      · simp only [Protocol.depth]; omega
      · intro x y
        cases hax : a x <;> cases hby : b y <;>
          simp only [Protocol.eval, hax, hby, eV, eR, Bool.false_eq_true, if_false, if_true]
        · exact (h5' x y (by simp [hax])).symm
        · exact (h5' x y (by simp [hax])).symm
        · exact (h5' x y (by simp [hby])).symm
        · exact (h4 x y hax hby).symm

include hl ha hb in
lemma balance_pow (B : ℕ) (P : Protocol X Y) (hP : lv P ≤ 2 ^ B) :
    ∃ Q : Protocol X Y, Q.depth ≤ 8 * B + 4 ∧ ∀ x y, Q.eval x y = P.eval x y := by
  have h : lv P * 5 ^ (4 * B) ≤ 6 ^ (4 * B) * 5 := by
    calc lv P * 5 ^ (4 * B) ≤ 2 ^ B * 5 ^ (4 * B) := Nat.mul_le_mul_right _ hP
      _ = 1250 ^ B := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ 1296 ^ B := Nat.pow_le_pow_left (by norm_num) B
      _ = 6 ^ (4 * B) := by rw [pow_mul]; norm_num
      _ ≤ 6 ^ (4 * B) * 5 := Nat.le_mul_of_pos_right _ (by norm_num)
  obtain ⟨Q, hQ, e⟩ := balance lv hl ha hb (4 * B) P h
  exact ⟨Q, by omega, e⟩

end Balance

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C0, h0⟩ h2
  have h1 := mono_rect k C0 h0
  set C := |C0| * 5 ^ k + |C0| + 1 with hCdef
  obtain ⟨k', C', hP⟩ := h2 k C h1
  refine ⟨k', 8 * |C'| + 12, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨P, hPf, hPl⟩ := hP X Y f
  set lv : Protocol X Y → ℕ := fun P => Protocol.rec (motive := fun _ => ℕ) (fun _ => 1)
    (fun _ _ _ a b => a + b) (fun _ _ _ a b => a + b) P with hlv
  set L := Real.logb 2 ((commMatrix f).rank : ℝ) ^ k' with hLdef
  have hL : 0 ≤ L := pow_nonneg (logb_rank_nonneg _) _
  set z := C' * L + C' with hz
  set B := ⌈z⌉₊ with hB
  have hleaf : lv P ≤ 2 ^ B := by
    have h2B : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (B : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil z)
    rw [Real.rpow_natCast] at h2B
    have : (lv P : ℝ) ≤ (2 : ℝ) ^ B := le_trans hPl h2B
    exact_mod_cast this
  obtain ⟨Q, hQd, hQe⟩ := balance_pow lv (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    B P hleaf
  have hcc : commComplexity f ≤ 8 * B + 4 := by
    have : commComplexity f ≤ Q.depth :=
      Nat.sInf_le ⟨Q, rfl, fun x y => (hQe x y).trans (hPf x y)⟩
    omega
  have hBz : (B : ℝ) ≤ |C'| * L + |C'| + 1 := by
    have hzle : z ≤ |C'| * L + |C'| := by
      have : C' * L ≤ |C'| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hL
      have := le_abs_self C'
      linarith
    rcases le_or_gt z 0 with hz0 | hz0
    · have : B = 0 := Nat.ceil_eq_zero.mpr hz0
      rw [this]; simp only [Nat.cast_zero]
      have := abs_nonneg C'
      have : 0 ≤ |C'| * L := mul_nonneg (abs_nonneg _) hL
      linarith
    · have := Nat.ceil_lt_add_one hz0.le
      linarith
  have hcc' : (commComplexity f : ℝ) ≤ 8 * (B : ℝ) + 4 := by exact_mod_cast hcc
  have hexp : (8 * |C'| + 12) * L = 8 * (|C'| * L) + 12 * L := by ring
  rw [hexp]
  linarith

end OMA.R_wpc_log_rank_conjecture_R12
