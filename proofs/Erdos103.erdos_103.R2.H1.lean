import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

/-!
Proof of `OMA.R_Erdos103_erdos_103_R2.H1`: for all sufficiently large `n` there is a diameter minimiser
of `n` one-separated planar points whose diameter is at most `Real.sqrt (2 * n)`.

Two independent ingredients.

**The bound.**  A square block of lattice points of side `a = Nat.sqrt n + 1` has `a ^ 2 ≥ n` points, all
pairwise at distance at least `1`, and every point is within `a - 1 = Nat.sqrt n` of the corner in each
coordinate; hence any `n`-point subset `G` of the block has `diam G ≤ √((a-1)^2 + (a-1)^2) ≤ √(2 * n)`.

**Attainment.**  Pin a competitor at the origin: for `R = diam G + 1`, the set
`K = {f : Fin n → ℝ² | f 0 = 0, dist (f i) 0 ≤ R, pairwise distances ≥ 1}` is closed and contained in
`closedBall 0 R`, hence compact.  The diameter of the point set of a tuple moves by at most `2 * dist f g`
(lemma `diam_range_le_add`), so `f ↦ diam (range f)` is continuous on `K` and attains a minimum there at
some `f`.  Then `A = range f` is a minimiser: given any `n`-point separated `B`, either `diam B ≤ R` and
the pinned enumeration of `B` is a competitor in `K`, or `diam B > R` and already `diam A ≤ diam G < R`.

The attainment argument is written from scratch here (pinning one point at the origin, then minimising a
continuous objective over a compact set of labelled configurations with a sup-metric Lipschitz estimate);
the merged proof of the `variants.two_le.R1.H1` step establishes the same standard lemma by a different
route, and no code is taken from it.
-/

open Filter Finset Metric
open Erdos103
open scoped Classical ENNReal EuclideanGeometry

namespace OMAProof.Erdos103R2H1

/- The square integer grid. -/

/-- The lattice point `(p.1, p.2)` of the plane. -/
def gpt (p : ℕ × ℕ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem gpt_zero (p : ℕ × ℕ) : gpt p 0 = (p.1 : ℝ) := by simp [gpt]

@[simp] theorem gpt_one (p : ℕ × ℕ) : gpt p 1 = (p.2 : ℝ) := by simp [gpt]

theorem gpt_injective : Function.Injective gpt := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by rw [← gpt_zero p, ← gpt_zero q, h]
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by rw [← gpt_one p, ← gpt_one q, h]
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- Squared distance between two lattice points, in coordinates. -/
theorem gpt_dist_sq (p q : ℕ × ℕ) :
    dist (gpt p) (gpt q) ^ 2
      = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [gpt, Real.dist_eq]

/-- For distinct naturals, the squared difference of the real casts is at least one. -/
theorem one_le_sq_sub_cast {a b : ℕ} (h : a ≠ b) : 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have h2 : a + 1 ≤ b := hlt
      have h3 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h2
      linarith
    have h4 : ((a : ℝ) - (b : ℝ)) = -((b : ℝ) - (a : ℝ)) := by ring
    rw [h4, neg_sq]
    nlinarith
  · have h1 : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
      have h2 : b + 1 ≤ a := hlt
      have h3 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
      linarith
    nlinarith

/-- Distinct lattice points are at distance at least one. -/
theorem gpt_dist_ge_one {p q : ℕ × ℕ} (h : p ≠ q) : 1 ≤ dist (gpt p) (gpt q) := by
  have hsq : 1 ≤ dist (gpt p) (gpt q) ^ 2 := by
    rw [gpt_dist_sq]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := by
        intro h2
        exact h (Prod.ext h1 h2)
      have h3 := one_le_sq_sub_cast h2
      nlinarith [sq_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
    · have h3 := one_le_sq_sub_cast h1
      nlinarith [sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
  have hnn : (0 : ℝ) ≤ dist (gpt p) (gpt q) := dist_nonneg
  nlinarith

/-- **The grid.** For `n ≥ 1` there are `n` one-separated planar points of diameter `≤ √(2n)`. -/
theorem grid_separated {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset ℝ², S ∈ separatedSets n ∧ Metric.diam (S : Set ℝ²) ≤ Real.sqrt (2 * n) := by
  classical
  set a : ℕ := n.sqrt + 1 with ha_def
  have ha1 : 1 ≤ a := by omega
  have hsq : (a - 1) ^ 2 ≤ n := by
    have h1 : a - 1 = n.sqrt := by omega
    rw [h1]
    exact Nat.sqrt_le' n
  have hle : n ≤ a ^ 2 := by
    have h1 : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
    rw [ha_def]
    exact le_of_lt h1
  let G : Finset ℝ² := ((Finset.range a) ×ˢ (Finset.range a)).image gpt
  have hGcard : G.card = a ^ 2 := by
    rw [Finset.card_image_of_injective _ gpt_injective, Finset.card_product, Finset.card_range,
      pow_two]
  have hle' : n ≤ G.card := by rw [hGcard]; exact hle
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq (s := G) hle'
  refine ⟨S, ⟨hScard, ?_⟩, ?_⟩
  · rintro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hSG hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hSG hy)
    have hge : (1 : ℝ) ≤ dist (gpt p) (gpt q) :=
      gpt_dist_ge_one (fun hpq => hxy (by rw [hpq]))
    change (1 : ℝ≥0∞) ≤ edist (gpt p) (gpt q)
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact hge
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hSG hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hSG hy)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have hp1' : p.1 < a := Finset.mem_range.mp hp1
    have hp2' : p.2 < a := Finset.mem_range.mp hp2
    have hq1' : q.1 < a := Finset.mem_range.mp hq1
    have hq2' : q.2 < a := Finset.mem_range.mp hq2
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub ha1]
      norm_num
    have hcoord : ∀ m : ℕ, m < a → (m : ℝ) ≤ (a : ℝ) - 1 := by
      intro m hm
      have h2 : m ≤ a - 1 := by omega
      rw [← hcast]
      exact_mod_cast h2
    have hp1c : (p.1 : ℝ) ≤ (a : ℝ) - 1 := hcoord p.1 hp1'
    have hp2c : (p.2 : ℝ) ≤ (a : ℝ) - 1 := hcoord p.2 hp2'
    have hq1c : (q.1 : ℝ) ≤ (a : ℝ) - 1 := hcoord q.1 hq1'
    have hq2c : (q.2 : ℝ) ≤ (a : ℝ) - 1 := hcoord q.2 hq2'
    have hb1 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 ≤ ((a : ℝ) - 1) ^ 2 := by
      have h1 : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ (a : ℝ) - 1 := by
        rw [abs_le]
        constructor
        · linarith [hp1c, hq1c, (show (0 : ℝ) ≤ (q.1 : ℝ) by positivity)]
        · linarith [hp1c, hq1c, (show (0 : ℝ) ≤ (p.1 : ℝ) by positivity)]
      calc ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 = |(p.1 : ℝ) - (q.1 : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ ((a : ℝ) - 1) ^ 2 := by
            nlinarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ)), h1]
    have hb2 : ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 ≤ ((a : ℝ) - 1) ^ 2 := by
      have h1 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ (a : ℝ) - 1 := by
        rw [abs_le]
        constructor
        · linarith [hp2c, hq2c, (show (0 : ℝ) ≤ (q.2 : ℝ) by positivity)]
        · linarith [hp2c, hq2c, (show (0 : ℝ) ≤ (p.2 : ℝ) by positivity)]
      calc ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 = |(p.2 : ℝ) - (q.2 : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ ((a : ℝ) - 1) ^ 2 := by
            nlinarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ)), h1]
    have hsqR : ((a : ℝ) - 1) ^ 2 ≤ (n : ℝ) := by
      rw [← hcast]
      exact_mod_cast hsq
    have hd2 : dist (gpt p) (gpt q) ^ 2 ≤ 2 * (n : ℝ) := by
      rw [gpt_dist_sq]
      nlinarith [hb1, hb2, hsqR]
    calc dist (gpt p) (gpt q) = Real.sqrt (dist (gpt p) (gpt q) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hd2

/- Attainment of the minimal diameter. -/

/-- Translating both arguments by the same vector preserves the distance. -/
theorem dist_sub_same (a b c : ℝ²) : dist (a - c) (b - c) = dist a b := by
  have h : (a - c) - (b - c) = a - b := by abel
  rw [dist_eq_norm, dist_eq_norm, h]

/-- Moving a tuple by `d` in the sup metric moves the diameter of its point set by at most `2 * d`. -/
theorem diam_range_le_add {n : ℕ} (f g : Fin n → ℝ²) :
    Metric.diam (Set.range f) ≤ Metric.diam (Set.range g) + 2 * dist f g := by
  have hmem : ∀ i : Fin n, dist (f i) (g i) ≤ dist f g := fun i => dist_le_pi_dist f g i
  have hdg : 0 ≤ Metric.diam (Set.range g) := Metric.diam_nonneg
  have hd : 0 ≤ dist f g := dist_nonneg
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have h3 : dist (g i) (g j) ≤ Metric.diam (Set.range g) :=
    Metric.dist_le_diam_of_mem (Set.finite_range g).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  have h4 : dist (g j) (f j) ≤ dist f g := by
    rw [dist_comm]
    exact hmem j
  have h5 := dist_triangle (g i) (g j) (f j)
  have h6 := dist_triangle (f i) (g i) (f j)
  linarith [hmem i, h4, h3, h5, h6]

/-- The diameter of the point set of a tuple is continuous in the tuple. -/
theorem continuous_diam_range {n : ℕ} :
    Continuous fun f : Fin n → ℝ² => Metric.diam (Set.range f) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, by linarith, fun g hg => ?_⟩
  have h1 := diam_range_le_add g f
  have h2 := diam_range_le_add f g
  have hd : dist g f = dist f g := dist_comm g f
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1, h2, hd, hε]

/-- Membership in `separatedSets` gives genuine `1`-separation in the real-valued distance. -/
theorem one_le_dist_of_sep {n : ℕ} {s : Finset ℝ²} (hs : s ∈ separatedSets n) {x y : ℝ²}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : 1 ≤ dist x y := by
  have h : (1 : ℝ≥0∞) ≤ edist x y := hs.2 hx hy hxy
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  exact h

/-- **Attainment.** A diameter minimiser exists for every `n ≥ 1`. -/
theorem attains_minimiser {n : ℕ} (hn : 1 ≤ n) : ∃ A : Finset ℝ², IsMinimiser n A := by
  classical
  obtain ⟨G, hG, -⟩ := grid_separated hn
  have hGcard : G.card = n := hG.1
  set z : Fin n := ⟨0, by omega⟩ with hz
  set R : ℝ := Metric.diam (G : Set ℝ²) + 1 with hRdef
  have hRnonneg : 0 ≤ R := by
    have := Metric.diam_nonneg (s := (G : Set ℝ²))
    rw [hRdef]; linarith
  -- the competitor, pinned at the index `z`
  let eG : Fin n ≃ G := (Finset.equivFinOfCardEq hGcard).symm
  let g₀ : Fin n → ℝ² := fun i => (eG i : ℝ²) - (eG z : ℝ²)
  have hg₀zero : g₀ z = 0 := by
    rw [show g₀ z = (eG z : ℝ²) - (eG z : ℝ²) from rfl, sub_self]
  have hg₀sep : ∀ i j : Fin n, i ≠ j → 1 ≤ dist (g₀ i) (g₀ j) := by
    intro i j hij
    rw [show g₀ i = (eG i : ℝ²) - (eG z : ℝ²) from rfl,
      show g₀ j = (eG j : ℝ²) - (eG z : ℝ²) from rfl, dist_sub_same]
    exact one_le_dist_of_sep hG (eG i).2 (eG j).2 (fun h => hij (eG.injective (Subtype.ext h)))
  have hg₀norm : ∀ i : Fin n, dist (g₀ i) 0 ≤ R := by
    intro i
    have h1 : dist (g₀ i) 0 = dist (eG i : ℝ²) (eG z : ℝ²) := by
      rw [show g₀ i = (eG i : ℝ²) - (eG z : ℝ²) from rfl, dist_eq_norm,
        show (eG i : ℝ²) - (eG z : ℝ²) - 0 = (eG i : ℝ²) - (eG z : ℝ²) from sub_zero _,
        ← dist_eq_norm]
    rw [h1]
    have h2 : dist (eG i : ℝ²) (eG z : ℝ²) ≤ Metric.diam (G : Set ℝ²) :=
      Metric.dist_le_diam_of_mem G.finite_toSet.isBounded (eG i).2 (eG z).2
    rw [hRdef]; linarith
  -- the compact search space of pinned configurations
  let K : Set (Fin n → ℝ²) :=
    {f | f z = 0 ∧ (∀ i, dist (f i) (0 : ℝ²) ≤ R) ∧
      (∀ i j, i ≠ j → 1 ≤ dist (f i) (f j))}
  have hKne : K.Nonempty := ⟨g₀, hg₀zero, hg₀norm, hg₀sep⟩
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {f : Fin n → ℝ² | f z = (0 : ℝ²)} :=
      isClosed_eq (continuous_apply z) continuous_const
    have h2 : IsClosed {f : Fin n → ℝ² | ∀ i, dist (f i) (0 : ℝ²) ≤ R} := by
      have hEq : {f : Fin n → ℝ² | ∀ i, dist (f i) (0 : ℝ²) ≤ R}
          = ⋂ i, {f : Fin n → ℝ² | dist (f i) (0 : ℝ²) ≤ R} := by
        ext f
        simp
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).dist continuous_const) continuous_const
    have h3 : IsClosed {f : Fin n → ℝ² | ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)} := by
      have hEq : {f : Fin n → ℝ² | ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)}
          = ⋂ i, ⋂ j, ({f : Fin n → ℝ² | 1 ≤ dist (f i) (f j)} ∪
              {f : Fin n → ℝ² | i = j}) := by
        ext f
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
        constructor
        · intro h i j
          by_cases hij : i = j
          · exact Or.inr hij
          · exact Or.inl (h i j hij)
        · intro h i j hij
          rcases h i j with h' | h'
          · exact h'
          · exact absurd h' hij
      rw [hEq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      refine IsClosed.union (isClosed_le continuous_const
        ((continuous_apply i).dist (continuous_apply j))) ?_
      by_cases hij : i = j
      · have hU : {f : Fin n → ℝ² | i = j} = Set.univ := by ext f; simp [hij]
        rw [hU]; exact isClosed_univ
      · have hE : {f : Fin n → ℝ² | i = j} = ∅ := by ext f; simp [hij]
        rw [hE]; exact isClosed_empty
    have hK : K = {f : Fin n → ℝ² | f z = (0 : ℝ²)} ∩
        {f : Fin n → ℝ² | ∀ i, dist (f i) (0 : ℝ²) ≤ R} ∩
        {f : Fin n → ℝ² | ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)} := by
      ext f
      simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [hK]
    exact (h1.inter h2).inter h3
  have hKsub : K ⊆ Metric.closedBall (0 : Fin n → ℝ²) R := by
    rintro f ⟨-, hnorm, -⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff hRnonneg]
    intro i
    simpa using hnorm i
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin n → ℝ²) R) hKclosed hKsub
  obtain ⟨f, hfK, hfmin⟩ := hKcompact.exists_isMinOn hKne continuous_diam_range.continuousOn
  have hfsep : ∀ i j : Fin n, i ≠ j → 1 ≤ dist (f i) (f j) := hfK.2.2
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := hfsep i j hne
    rw [hij, dist_self] at h
    linarith
  have hAcoe : ((Finset.univ.image f : Finset ℝ²) : Set ℝ²) = Set.range f := by
    ext x
    simp
  -- the minimal diameter over the search space is at most the competitor's
  have hfG : Metric.diam (Set.range f) ≤ Metric.diam (G : Set ℝ²) := by
    have h1 : Metric.diam (Set.range f) ≤ Metric.diam (Set.range g₀) :=
      hfmin ⟨hg₀zero, hg₀norm, hg₀sep⟩
    have h2 : Metric.diam (Set.range g₀) ≤ Metric.diam (G : Set ℝ²) := by
      refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [show g₀ i = (eG i : ℝ²) - (eG z : ℝ²) from rfl,
        show g₀ j = (eG j : ℝ²) - (eG z : ℝ²) from rfl, dist_sub_same]
      exact Metric.dist_le_diam_of_mem G.finite_toSet.isBounded (eG i).2 (eG j).2
    linarith
  refine ⟨Finset.univ.image f, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hne : i ≠ j := fun h => hxy (by rw [h])
    change (1 : ℝ≥0∞) ≤ edist (f i) (f j)
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact hfsep i j hne
  · intro B hB
    have hBcard : B.card = n := hB.1
    let eB : Fin n ≃ B := (Finset.equivFinOfCardEq hBcard).symm
    let gB : Fin n → ℝ² := fun i => (eB i : ℝ²) - (eB z : ℝ²)
    have key : Metric.diam (Set.range f) ≤ Metric.diam (B : Set ℝ²) := by
      by_cases hBR : Metric.diam (B : Set ℝ²) ≤ R
      · have hgBzero : gB z = 0 := by
          rw [show gB z = (eB z : ℝ²) - (eB z : ℝ²) from rfl, sub_self]
        have hgBsep : ∀ i j : Fin n, i ≠ j → 1 ≤ dist (gB i) (gB j) := by
          intro i j hij
          rw [show gB i = (eB i : ℝ²) - (eB z : ℝ²) from rfl,
            show gB j = (eB j : ℝ²) - (eB z : ℝ²) from rfl, dist_sub_same]
          exact one_le_dist_of_sep hB (eB i).2 (eB j).2
            (fun h => hij (eB.injective (Subtype.ext h)))
        have hgBnorm : ∀ i : Fin n, dist (gB i) 0 ≤ R := by
          intro i
          have h1 : dist (gB i) 0 = dist (eB i : ℝ²) (eB z : ℝ²) := by
            rw [show gB i = (eB i : ℝ²) - (eB z : ℝ²) from rfl, dist_eq_norm,
              show (eB i : ℝ²) - (eB z : ℝ²) - 0 = (eB i : ℝ²) - (eB z : ℝ²) from sub_zero _,
              ← dist_eq_norm]
          rw [h1]
          exact (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (eB i).2 (eB z).2).trans hBR
        have hgBK : gB ∈ K := ⟨hgBzero, hgBnorm, hgBsep⟩
        refine (hfmin hgBK).trans ?_
        refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        rw [show gB i = (eB i : ℝ²) - (eB z : ℝ²) from rfl,
          show gB j = (eB j : ℝ²) - (eB z : ℝ²) from rfl, dist_sub_same]
        exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (eB i).2 (eB j).2
      · have h3 : Metric.diam (G : Set ℝ²) < Metric.diam (B : Set ℝ²) := by
          have h0 := Metric.diam_nonneg (s := (G : Set ℝ²))
          rw [hRdef] at hBR
          linarith
        linarith
    calc Metric.diam (((Finset.univ.image f : Finset ℝ²)) : Set ℝ²)
        = Metric.diam (Set.range f) := by rw [hAcoe]
      _ ≤ Metric.diam (B : Set ℝ²) := key

end OMAProof.Erdos103R2H1

open OMAProof.Erdos103R2H1 in
theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H1 := by
  unfold OMA.R_Erdos103_erdos_103_R2.H1
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨A, hA⟩ := attains_minimiser hn
  obtain ⟨S, hS, hdiam⟩ := grid_separated hn
  exact ⟨A, hA, (hA.2 hS).trans hdiam⟩
