import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from the chromatic-number form (Lovász–Saks)

Lovász and Saks related the log-rank conjecture to a graph colouring question going back to
van Nuffelen's conjecture `χ(G) ≤ rank A(G)` (refuted by Alon and Seymour): is the chromatic
number of every graph at most `2^(polylog rank A(G))`, where `A(G)` is the real adjacency matrix?
This file reduces the log-rank conjecture to that colouring form.

* The colouring form follows from the log-rank conjecture: take a protocol of depth `d` for the
  adjacency function `(u, v) ↦ [u ~ v]`, whose communication matrix is `A(G)`. Every diagonal
  entry `(v, v)` is `0` and lies in a `0`-leaf rectangle `S × T`; the vertices of `S ∩ T` are
  pairwise non-adjacent, so the at most `2^d` such leaves colour `G`.
* Conversely (`main` below), fix `f` with `r = rank M_f` and form the conflict graph on the
  `1`-entries of `f`: distinct `p = (x, y)` and `q = (x', y')` are adjacent unless
  `f x y' = f x' y = true`. A colour class `I` spans an all-ones rectangle (the rows of `I` times
  the columns of `I`), so a colouring with `m` colours is a cover of the `1`-entries by `m`
  all-ones rectangles (`cover_of_coloring`). The adjacency matrix is `J - A ⊙ B`, with
  `A p q = M_f x y'` and `B p q = M_f x' y` both of rank at most `r`, and a Hadamard product has
  rank at most the product of the ranks (`rank_hadamard_le`, via the tensor product of the
  column spaces). Hence `rank A(G) ≤ r^2 + 1` (`rank_conflict_le`) and
  `log₂ rank A(G) ≤ 2 log₂ r + 1`. Applying this to `f` and to `!f` (rank at most `r + 1`) gives
  covers of both kinds with `2^(polylog r)` rectangles, and the Aho–Ullman–Yannakakis protocol
  finishes.

Hypotheses:
* `H1` (open core, equivalent to the conjecture by the two directions above): every finite
  simple graph whose adjacency matrix has rank `r` is `2^(C log₂^k r + C)`-colourable.
* `H2` (true, Aho–Ullman–Yannakakis): if the `1`-entries and the `0`-entries of `f` are each
  covered by at most `2^b` monochromatic rectangles, then `D(f) ≤ 9 (b + 2)^2`. The players keep
  the set `W` of `1`-rectangles that may still contain `(x, y)`. A `0`-rectangle `R` and a
  `1`-rectangle `S` share no row or share no column, so for `R ∋ (x, y)` at least half of `W`
  misses the rows of `R` or at least half misses its columns. Alice names such an `R` through
  row `x` if she has one, else Bob names one through column `y`, and `W` halves; if neither can,
  the answer is `1`. This gives `2^((b + 2)(b + 1))` leaves, and protocol balancing gives
  depth `8 (b + 2)(b + 1) + 4`.
-/

namespace OMA.R_wpc_log_rank_conjecture_R9

open OMA.S_wpc_log_rank_conjecture

/-- Chromatic-number form: every finite simple graph whose real adjacency matrix has rank `r`
can be properly coloured with at most `2^(C log₂^k r + C)` colours. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∃ m : ℕ, G.Colorable m ∧
      (m : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C)

/-- Aho–Ullman–Yannakakis: if the `1`-entries and the `0`-entries of `f` are each covered by
at most `2^b` monochromatic rectangles, then `D(f) ≤ 9 (b + 2)^2`. -/
def H2 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (b : ℕ) (W Z : Finset (Finset X × Finset Y)),
    (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) →
    (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) →
    (∀ R ∈ Z, ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false) →
    (∀ x y, f x y = false → ∃ R ∈ Z, x ∈ R.1 ∧ y ∈ R.2) →
    W.card ≤ 2 ^ b → Z.card ≤ 2 ^ b → commComplexity f ≤ 9 * (b + 2) ^ 2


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

/-- `H1` applied to the conflict graph of `f`: a cover of the `1`-entries by all-ones
rectangles, with the exponent controlled by `log₂ rank A(G) ≤ 2 log₂ rank M_f + 1`. -/
lemma cover_of_graph (k : ℕ) (C : ℝ)
    (h1n : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ m : ℕ, G.Colorable m ∧
        (m : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 (G.adjMatrix ℝ).rank ^ k + C))
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (W : Finset (Finset X × Finset Y)) (L' : ℝ),
      (∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2) ∧
      0 ≤ L' ∧ L' ≤ 2 * Real.logb 2 ((commMatrix f).rank : ℝ) + 1 ∧
      (W.card : ℝ) ≤ (2 : ℝ) ^ (C * L' ^ k + C) := by
  classical
  let G : SimpleGraph {p : X × Y // f p.1 p.2 = true} :=
    { Adj := fun p q => p ≠ q ∧ ¬(f p.1.1 q.1.2 = true ∧ f q.1.1 p.1.2 = true)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2, h'.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let _ : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨m, ⟨col⟩, hm⟩ := h1n _ G
  obtain ⟨W, hW1, hW2, hW3⟩ :=
    cover_of_coloring f m col (fun p q hpq hf => col.valid ⟨hpq, hf⟩)
  exact ⟨W, _, hW1, hW2, logb_rank_nonneg _,
    logb_le_sq _ _ (rank_conflict_le f G (fun _ _ => Iff.rfl)), (Nat.cast_le.mpr hW3).trans hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C, h1n⟩ h2
  set a : ℝ := |C| * 5 ^ k + |C| with hadef
  have hCk : 0 ≤ |C| * 5 ^ k := by positivity
  have hCa : |C| ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith [abs_nonneg C]
  refine ⟨2 * k, 18 * (a + 3) ^ 2, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨W, L1, hW1, hWc, hL10, hL1, hWcard⟩ := cover_of_graph k C h1n f
  obtain ⟨Z, L2, hZ1, hZc, hL20, hL2, hZcard⟩ := cover_of_graph k C h1n (fun x y => !f x y)
  have hL2' := logb_le_succ _ _ (rank_not_le f)
  set L := Real.logb 2 ((commMatrix f).rank : ℝ) with hL
  have hL0 : 0 ≤ L := logb_rank_nonneg _
  set u := L ^ k with hu
  have hu0 : 0 ≤ u := pow_nonneg hL0 k
  have hau : 0 ≤ a * u + a := by positivity
  set b := ⌈a * u + a⌉₊ with hb
  have hC : ∀ v : ℝ, 0 ≤ v → C * v + C ≤ |C| * v + |C| := fun v hv => by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hv, le_abs_self C]
  have hcard : ∀ (n : ℕ) (z : ℝ), (n : ℝ) ≤ (2 : ℝ) ^ z → z ≤ a * u + a → n ≤ 2 ^ b := by
    intro n z hn hz
    have h2 : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (b : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (hz.trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at h2
    exact_mod_cast hn.trans h2
  have hz : ∀ L' : ℝ, 0 ≤ L' → L' ≤ 2 * L + 3 → C * L' ^ k + C ≤ a * u + a := by
    intro L' h0 h1
    have hp : L' ^ k ≤ 5 ^ k * (u + 1) := pow_bound L L' k hL0 h0 h1
    have := hC (L' ^ k) (pow_nonneg h0 k)
    have h2' : |C| * L' ^ k ≤ |C| * (5 ^ k * (u + 1)) :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg C)
    have h3' : 0 ≤ |C| * u := mul_nonneg (abs_nonneg C) hu0
    have h4' : a * u = |C| * 5 ^ k * u + |C| * u := by rw [hadef]; ring
    nlinarith
  have hW2 : W.card ≤ 2 ^ b := hcard _ _ hWcard (hz L1 hL10 (by linarith))
  have hZ2 : Z.card ≤ 2 ^ b := hcard _ _ hZcard (hz L2 hL20 (by linarith))
  have hcc := h2 X Y f b W Z hW1 hWc (fun R hR x hx y hy => by simpa using hZ1 R hR x hx y hy)
    (fun x y hf => hZc x y (by simp [hf])) hW2 hZ2
  have hcc' : (commComplexity f : ℝ) ≤ 9 * ((b : ℝ) + 2) ^ 2 := by exact_mod_cast hcc
  have hbt : (b : ℝ) ≤ a * u + a + 1 := (Nat.ceil_lt_add_one hau).le
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL2 : L ^ (2 * k) = u ^ 2 := by rw [hu, pow_mul']
  rw [hL2]
  have e1 : ((b : ℝ) + 2) ^ 2 ≤ (a * (u + 1) + 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e2 : a * (u + 1) + 3 ≤ (a + 3) * (u + 1) := by nlinarith
  have e3 : (a * (u + 1) + 3) ^ 2 ≤ ((a + 3) * (u + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have e4 : (u + 1) ^ 2 ≤ 2 * (u ^ 2 + 1) := by nlinarith [sq_nonneg (u - 1)]
  have e5 : ((a + 3) * (u + 1)) ^ 2 ≤ (a + 3) ^ 2 * (2 * (u ^ 2 + 1)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left e4 (by positivity)
  nlinarith [sq_nonneg u]

end OMA.R_wpc_log_rank_conjecture_R9
