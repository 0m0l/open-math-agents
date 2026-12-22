import OMAStatements.S_mo_438200
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Proof of `mo-438200`: Explicit Constructions of Ramanujan Graphs

Complete Lean 4 proof assembling:
- Part 1: Spectral fundamentals of `k`-regular graphs (`k` is an eigenvalue, `|μ| ≤ k`, `tr(A^2) = nk`)
- Part 2: Alon–Boppana spectral optimality (Nilli's quantitative lower bound)
- Part 3: Elementary explicit infinite families (`K_n`, `K_{k,k}`, `C_n`)
- Part 4: Paley graphs `P_p` for primes `p ≡ 1 (mod 4)` and infinitude of such primes
- Part 5: Bipartite incidence (Levi) graphs of projective planes `PG(2, p)`
- Part 6: Bilu–Linial 2-lift spectral decomposition and Ramanujan lifting criterion
- Part 7: 3-regular non-bipartite Petersen graph and hypercube Ramanujan dichotomy (`Q_d` iff `d ≤ 6`)
-/

/-!
# Part 1 of `mo-438200`: Spectral Fundamentals of `k`-Regular Graphs

Proves the three foundational spectral properties of any `k`-regular finite simple graph `G`:
1. If `n ≥ 1`, then `k` is an eigenvalue of `A(G)` (realized by the all-ones vector).
2. Every real eigenvalue `μ` of `A(G)` satisfies `|μ| ≤ k`.
3. `tr(A(G)^2) = n * k`.
-/

namespace OMA.S_mo_438200.Part1

private lemma adjMatrix_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    letI := Classical.decRel G.Adj
    0 ≤ G.adjMatrix ℝ i j := by
  let _ := Classical.decRel G.Adj
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private lemma row_sum_adjMatrix {n k : ℕ} (G : SimpleGraph (Fin n))
    (hreg : IsKRegular G k) (i : Fin n) :
    letI := Classical.decRel G.Adj
    ∑ j : Fin n, G.adjMatrix ℝ i j = (k : ℝ) := by
  let _ := Classical.decRel G.Adj
  have hdeg : G.degree i = k := hreg i
  have hfilter : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  calc ∑ j : Fin n, G.adjMatrix ℝ i j
      = ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [SimpleGraph.adjMatrix_apply]
    _ = ((Finset.univ.filter (G.Adj i)).card : ℝ) := by
          rw [Finset.sum_boole]
    _ = ((G.neighborFinset i).card : ℝ) := by
          rw [hfilter]
    _ = (G.degree i : ℝ) := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ = (k : ℝ) := by
          rw [hdeg]

private lemma trivial_eigenvalue_regular {n k : ℕ} (G : SimpleGraph (Fin n))
    (hreg : IsKRegular G k) (hn : 1 ≤ n) :
    IsAdjEigenvalue G (k : ℝ) := by
  let _ := Classical.decRel G.Adj
  refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
  · intro hzero
    have h0 := congrFun hzero ⟨0, by omega⟩
    exact one_ne_zero h0
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
    exact row_sum_adjMatrix G hreg i

private lemma abs_eigenvalue_le_degree {n k : ℕ} (G : SimpleGraph (Fin n))
    (hreg : IsKRegular G k) (μ : ℝ) (hμ : IsAdjEigenvalue G μ) :
    |μ| ≤ (k : ℝ) := by
  let _ := Classical.decRel G.Adj
  rcases hμ with ⟨v, hv, hmul⟩
  have hex : ∃ j : Fin n, v j ≠ 0 := by
    by_contra hall
    apply hv
    ext j
    by_contra hne
    exact hall ⟨j, hne⟩
  rcases hex with ⟨j₀, hj₀⟩
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) huniv
  have hpos : 0 < |v i₀| := lt_of_lt_of_le (abs_pos.mpr hj₀) (hi₀ j₀ (Finset.mem_univ j₀))
  have hrow : |μ| * |v i₀| ≤ (k : ℝ) * |v i₀| := by
    calc |μ| * |v i₀|
        = |μ * v i₀| := (abs_mul μ (v i₀)).symm
      _ = |((G.adjMatrix ℝ).mulVec v) i₀| := by
            have h := congrFun hmul i₀
            simp only [Pi.smul_apply, smul_eq_mul] at h
            rw [h]
      _ = |∑ j : Fin n, G.adjMatrix ℝ i₀ j * v j| := by
            simp only [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |G.adjMatrix ℝ i₀ j * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, G.adjMatrix ℝ i₀ j * |v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (adjMatrix_nonneg G i₀ j)]
      _ ≤ ∑ j : Fin n, G.adjMatrix ℝ i₀ j * |v i₀| := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
              (adjMatrix_nonneg G i₀ j)
      _ = (∑ j : Fin n, G.adjMatrix ℝ i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ = (k : ℝ) * |v i₀| := by rw [row_sum_adjMatrix G hreg i₀]
  exact le_of_mul_le_mul_right hrow hpos

private lemma trace_adjMatrix_sq {n k : ℕ} (G : SimpleGraph (Fin n))
    (hreg : IsKRegular G k) :
    letI := Classical.decRel G.Adj
    Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ) = (n : ℝ) * (k : ℝ) := by
  let _ := Classical.decRel G.Adj
  calc Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ)
      = ∑ i : Fin n, ∑ j : Fin n, G.adjMatrix ℝ i j * G.adjMatrix ℝ j i := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ = ∑ i : Fin n, ∑ j : Fin n, G.adjMatrix ℝ i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
          by_cases h : G.Adj i j
          · have h' : G.Adj j i := h.symm
            simp [h, h']
          · have h' : ¬ G.Adj j i := fun hji => h hji.symm
            simp [h, h']
    _ = ∑ _i : Fin n, (k : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => row_sum_adjMatrix G hreg i
    _ = (n : ℝ) * (k : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem regular_spectral_fundamentals :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), IsKRegular G k →
      (1 ≤ n → IsAdjEigenvalue G (k : ℝ)) ∧
      (∀ μ : ℝ, IsAdjEigenvalue G μ → |μ| ≤ (k : ℝ)) ∧
      (letI := Classical.decRel G.Adj;
        Matrix.trace (G.adjMatrix ℝ * G.adjMatrix ℝ) = (n : ℝ) * (k : ℝ)) := by
  intro n k G hreg
  exact ⟨trivial_eigenvalue_regular G hreg,
    abs_eigenvalue_le_degree G hreg,
    trace_adjMatrix_sq G hreg⟩

end OMA.S_mo_438200.Part1

/-!
# Flagship `mo-438200` — Part 2: Alon–Boppana Spectral Optimality (Nilli's Quantitative Bound)

Standalone module proving `alon_boppana_nilli` via Nilli's (1991) two-edge distance-shell
Rayleigh quotient argument and the spectral theorem for real symmetric adjacency matrices.
-/

namespace OMA.S_mo_438200.Part2

open OMA.S_mo_438200
open SimpleGraph

/-- Distance from `x` to the edge `{u₀, u₁}` in `G`. -/
private noncomputable def edgeDist {n : ℕ} (G : SimpleGraph (Fin n)) (u₀ u₁ x : Fin n) : ℕ∞ :=
  min (G.edist x u₀) (G.edist x u₁)

private lemma edgeDist_adj_le {n : ℕ} (G : SimpleGraph (Fin n)) (u₀ u₁ x y : Fin n)
    (hxy : G.Adj x y) : edgeDist G u₀ u₁ x ≤ edgeDist G u₀ u₁ y + 1 := by
  have h1 : G.edist x y = 1 := G.edist_eq_one_iff_adj.mpr hxy
  have h0 : G.edist x u₀ ≤ G.edist y u₀ + 1 := by
    calc G.edist x u₀ ≤ G.edist x y + G.edist y u₀ := G.edist_triangle
      _ = 1 + G.edist y u₀ := by rw [h1]
      _ = G.edist y u₀ + 1 := add_comm _ _
  have h2 : G.edist x u₁ ≤ G.edist y u₁ + 1 := by
    calc G.edist x u₁ ≤ G.edist x y + G.edist y u₁ := G.edist_triangle
      _ = 1 + G.edist y u₁ := by rw [h1]
      _ = G.edist y u₁ + 1 := add_comm _ _
  rcases min_choice (G.edist y u₀) (G.edist y u₁) with hmin | hmin
  · simp only [edgeDist, hmin]
    exact (min_le_left _ _).trans h0
  · simp only [edgeDist, hmin]
    exact (min_le_right _ _).trans h2

private lemma exists_adj_of_edist_eq_succ {n : ℕ} (G : SimpleGraph (Fin n))
    {u x : Fin n} {i : ℕ} (h : G.edist x u = ((i + 1 : ℕ) : ℕ∞)) :
    ∃ z : Fin n, G.Adj x z ∧ G.edist z u ≤ (i : ℕ∞) := by
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe h
  cases p with
  | nil => simp at hp
  | @cons _ z _ hadj p' =>
    refine ⟨z, hadj, ?_⟩
    have hlen : p'.length = i := by
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
    exact (G.edist_le p').trans (by rw [hlen])

private lemma exists_adj_edgeDist_eq_of_succ {n : ℕ} (G : SimpleGraph (Fin n))
    {u₀ u₁ x : Fin n} {i : ℕ} (h : edgeDist G u₀ u₁ x = ((i + 1 : ℕ) : ℕ∞)) :
    ∃ z : Fin n, G.Adj x z ∧ edgeDist G u₀ u₁ z = (i : ℕ∞) := by
  have hcase : G.edist x u₀ = ((i + 1 : ℕ) : ℕ∞) ∨ G.edist x u₁ = ((i + 1 : ℕ) : ℕ∞) := by
    rcases min_choice (G.edist x u₀) (G.edist x u₁) with hmin | hmin
    · left; rw [edgeDist, hmin] at h; exact h
    · right; rw [edgeDist, hmin] at h; exact h
  have hex : ∃ z : Fin n, G.Adj x z ∧ edgeDist G u₀ u₁ z ≤ (i : ℕ∞) := by
    rcases hcase with h0 | h1
    · obtain ⟨z, hadj, hz⟩ := exists_adj_of_edist_eq_succ G h0
      exact ⟨z, hadj, (min_le_left _ _).trans hz⟩
    · obtain ⟨z, hadj, hz⟩ := exists_adj_of_edist_eq_succ G h1
      exact ⟨z, hadj, (min_le_right _ _).trans hz⟩
  obtain ⟨z, hadj, hle⟩ := hex
  refine ⟨z, hadj, le_antisymm hle ?_⟩
  have hup : ((i + 1 : ℕ) : ℕ∞) ≤ edgeDist G u₀ u₁ z + 1 := by
    rw [← h]
    exact edgeDist_adj_le G u₀ u₁ x z hadj
  cases hdz : edgeDist G u₀ u₁ z with
  | top => exact le_top
  | coe m =>
    rw [hdz] at hup
    norm_cast at hup ⊢
    omega

private lemma exists_adj_edgeDist_le {n : ℕ} (G : SimpleGraph (Fin n))
    {u₀ u₁ x : Fin n} (hadj01 : G.Adj u₀ u₁) {i : ℕ}
    (h : edgeDist G u₀ u₁ x = (i : ℕ∞)) :
    ∃ z : Fin n, G.Adj x z ∧ edgeDist G u₀ u₁ z ≤ (i : ℕ∞) := by
  cases i with
  | zero =>
    have h0 : G.edist x u₀ = 0 ∨ G.edist x u₁ = 0 := by
      rcases min_choice (G.edist x u₀) (G.edist x u₁) with hmin | hmin
      · left; rw [edgeDist, hmin] at h; simpa using h
      · right; rw [edgeDist, hmin] at h; simpa using h
    rcases h0 with hx0 | hx1
    · have rfl0 : x = u₀ := G.edist_eq_zero_iff.mp hx0
      subst rfl0
      refine ⟨u₁, hadj01, ?_⟩
      simp [edgeDist]
    · have rfl1 : x = u₁ := G.edist_eq_zero_iff.mp hx1
      subst rfl1
      refine ⟨u₀, hadj01.symm, ?_⟩
      simp [edgeDist]
  | succ m =>
    obtain ⟨z, hadj, hz⟩ := exists_adj_edgeDist_eq_of_succ G h
    refine ⟨z, hadj, ?_⟩
    rw [hz]
    exact_mod_cast Nat.le_succ m

private lemma card_nbrs_edgeDist_gt_le {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    {u₀ u₁ x : Fin n} (hadj01 : G.Adj u₀ u₁) {i : ℕ}
    (hx : edgeDist G u₀ u₁ x = (i : ℕ∞)) :
    ((G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)).card ≤ k - 1 := by
  obtain ⟨z, hadj, hz⟩ := exists_adj_edgeDist_le G hadj01 hx
  have hz_mem : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hadj
  have hsub : (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) ⊆
      (G.neighborFinset x).erase z := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_erase]
    refine ⟨?_, hy.1⟩
    intro hyz
    subst hyz
    exact (not_lt_of_ge hz) hy.2
  calc ((G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)).card
      ≤ ((G.neighborFinset x).erase z).card := Finset.card_le_card hsub
    _ = (G.neighborFinset x).card - 1 := Finset.card_erase_of_mem hz_mem
    _ = k - 1 := by rw [G.card_neighborFinset_eq_degree x, hreg x]

private lemma shell_card_le {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    {u₀ u₁ : Fin n} (hadj01 : G.Adj u₀ u₁) (i : ℕ) :
    (Finset.univ.filter (fun y : Fin n => edgeDist G u₀ u₁ y = ((i + 1 : ℕ) : ℕ∞))).card ≤
      (k - 1) * (Finset.univ.filter (fun x : Fin n => edgeDist G u₀ u₁ x = (i : ℕ∞))).card := by
  let Ui := Finset.univ.filter (fun x : Fin n => edgeDist G u₀ u₁ x = (i : ℕ∞))
  let Ui1 := Finset.univ.filter (fun y : Fin n => edgeDist G u₀ u₁ y = ((i + 1 : ℕ) : ℕ∞))
  have hlow : Ui1.card ≤ ∑ y ∈ Ui1, ((G.neighborFinset y).filter (fun x => x ∈ Ui)).card := by
    calc Ui1.card = ∑ _y ∈ Ui1, 1 := by simp
      _ ≤ ∑ y ∈ Ui1, ((G.neighborFinset y).filter (fun x => x ∈ Ui)).card := by
        apply Finset.sum_le_sum
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨z, hadj, hz⟩ := exists_adj_edgeDist_eq_of_succ G hy.2
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset y z).mpr hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩⟩
  have hswap : ∑ y ∈ Ui1, ((G.neighborFinset y).filter (fun x => x ∈ Ui)).card =
      ∑ x ∈ Ui, ((G.neighborFinset x).filter (fun y => y ∈ Ui1)).card := by
    have hL : ∀ y : Fin n, ((G.neighborFinset y).filter (fun x => x ∈ Ui)).card =
        ∑ x ∈ Ui, if G.Adj y x then 1 else 0 := by
      intro y
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext x
      simp [G.mem_neighborFinset, and_comm]
    have hR : ∀ x : Fin n, ((G.neighborFinset x).filter (fun y => y ∈ Ui1)).card =
        ∑ y ∈ Ui1, if G.Adj x y then 1 else 0 := by
      intro x
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext y
      simp [G.mem_neighborFinset, and_comm]
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [G.adj_comm]
  have hup : ∑ x ∈ Ui, ((G.neighborFinset x).filter (fun y => y ∈ Ui1)).card ≤
      (k - 1) * Ui.card := by
    calc ∑ x ∈ Ui, ((G.neighborFinset x).filter (fun y => y ∈ Ui1)).card
        ≤ ∑ _x ∈ Ui, (k - 1) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          have hsub : (G.neighborFinset x).filter (fun y => y ∈ Ui1) ⊆
              (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) := by
            intro y hy
            rw [Finset.mem_filter] at hy ⊢
            refine ⟨hy.1, ?_⟩
            have hyi1 := (Finset.mem_filter.mp hy.2).2
            rw [hyi1]
            exact_mod_cast Nat.lt_succ_self i
          exact (Finset.card_le_card hsub).trans (card_nbrs_edgeDist_gt_le G hreg hadj01 hx.2)
      _ = (k - 1) * Ui.card := by simp [mul_comm]
  exact hlow.trans (hswap.le.trans hup)

private lemma laplacian_quadratic_form {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k) (h : Fin n → ℝ) :
    ∑ x : Fin n, h x * ((k : ℝ) * h x - ((G.adjMatrix ℝ).mulVec h) x) =
      (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then (h x - h y) ^ 2 else 0 := by
  have hdeg : ∀ x : Fin n, ∑ y : Fin n, (if G.Adj x y then (1 : ℝ) else 0) = (k : ℝ) := by
    intro x
    have h1 : ∑ y : Fin n, (if G.Adj x y then (1 : ℝ) else 0) = ((G.neighborFinset x).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext y
      simp [G.mem_neighborFinset]
    rw [h1, G.card_neighborFinset_eq_degree x, hreg x]
  have hexp : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then (h x - h y) ^ 2 else 0) =
      (∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then h x ^ 2 else 0) +
      (∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then h y ^ 2 else 0) -
      2 * (∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then h x * h y else 0) := by
    have hterm : ∀ x y : Fin n,
        (if G.Adj x y then (h x - h y) ^ 2 else 0) =
        (if G.Adj x y then h x ^ 2 else 0) + (if G.Adj x y then h y ^ 2 else 0) -
        2 * (if G.Adj x y then h x * h y else 0) := by
      intro x y
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then h x ^ 2 else 0) =
      ∑ x : Fin n, (k : ℝ) * h x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y : Fin n, (if G.Adj x y then h x ^ 2 else 0) =
        h x ^ 2 * ∑ y : Fin n, (if G.Adj x y then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [this, hdeg x, mul_comm]
  have h2 : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then h y ^ 2 else 0) =
      ∑ x : Fin n, (k : ℝ) * h x ^ 2 := by
    rw [Finset.sum_comm]
    have hsym : ∀ y x : Fin n, (if G.Adj x y then h y ^ 2 else 0) =
        (if G.Adj y x then h y ^ 2 else 0) := by
      intro y x; simp [G.adj_comm]
    simp_rw [hsym]
    exact h1
  have h3 : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then h x * h y else 0) =
      ∑ x : Fin n, h x * ((G.adjMatrix ℝ).mulVec h) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> ring
  rw [hexp, h1, h2, h3]
  have hlhs : ∑ x : Fin n, h x * ((k : ℝ) * h x - ((G.adjMatrix ℝ).mulVec h) x) =
      (∑ x : Fin n, (k : ℝ) * h x ^ 2) - ∑ x : Fin n, h x * ((G.adjMatrix ℝ).mulVec h) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlhs]
  ring

private lemma edge_diff_sum_eq_twice_strict {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : Fin n → ℕ∞) (h : Fin n → ℝ)
    (heq : ∀ x y : Fin n, d x = d y → h x = h y) :
    (1 / 2 : ℝ) * ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then (h x - h y) ^ 2 else 0) =
      ∑ x : Fin n, ∑ y : Fin n, if G.Adj x y ∧ d x < d y then (h x - h y) ^ 2 else 0 := by
  have hsplit : ∀ x y : Fin n,
      (if G.Adj x y then (h x - h y) ^ 2 else 0) =
      (if G.Adj x y ∧ d x < d y then (h x - h y) ^ 2 else 0) +
      (if G.Adj x y ∧ d y < d x then (h x - h y) ^ 2 else 0) := by
    intro x y
    by_cases hadj : G.Adj x y
    · rcases lt_trichotomy (d x) (d y) with hlt | hdeq | hgt
      · simp [hadj, hlt, not_lt_of_gt hlt]
      · have hxy : h x = h y := heq x y hdeq
        simp [hadj, hdeq, hxy]
      · simp [hadj, hgt, not_lt_of_gt hgt]
    · simp [hadj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y ∧ d y < d x then (h x - h y) ^ 2 else 0) =
      ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y ∧ d x < d y then (h x - h y) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (G.Adj y x ∧ d x < d y) ↔ (G.Adj x y ∧ d x < d y) := by rw [G.adj_comm]
    by_cases hc : G.Adj x y ∧ d x < d y
    · rw [if_pos (hiff.mpr hc), if_pos hc]; ring
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  rw [hsym]
  ring

/-- Test function supported on the `r`-neighborhood of the edge `{u₀, u₁}`. -/
private noncomputable def shellTestFn {n : ℕ} (G : SimpleGraph (Fin n)) (u₀ u₁ : Fin n)
    (k r : ℕ) (x : Fin n) : ℝ :=
  if edgeDist G u₀ u₁ x ≤ (r : ℕ∞) then 1 / (Real.sqrt ((k : ℝ) - 1)) ^ (edgeDist G u₀ u₁ x).toNat
  else 0

private lemma shellTestFn_eq_of_edgeDist {n k r i : ℕ} (G : SimpleGraph (Fin n))
    {u₀ u₁ x : Fin n} (hdx : edgeDist G u₀ u₁ x = (i : ℕ∞)) (hir : i ≤ r) :
    shellTestFn G u₀ u₁ k r x = 1 / (Real.sqrt ((k : ℝ) - 1)) ^ i := by
  have hle : edgeDist G u₀ u₁ x ≤ (r : ℕ∞) := by rw [hdx]; exact_mod_cast hir
  rw [shellTestFn, if_pos hle, hdx]
  rfl

private lemma shellTestFn_rayleigh {n k r : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k)
    {u₀ u₁ : Fin n} (hadj01 : G.Adj u₀ u₁) :
    let f := shellTestFn G u₀ u₁ k r
    let s := Real.sqrt ((k : ℝ) - 1)
    (2 * s - (2 * s - 1) / ((r : ℝ) + 1)) * (∑ x : Fin n, f x ^ 2) ≤
      ∑ x : Fin n, f x * ((G.adjMatrix ℝ).mulVec f) x := by
  intro f s
  let q : ℝ := (k : ℝ) - 1
  have hq_ge1 : (1 : ℝ) ≤ q := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt q := Real.sqrt_le_sqrt hq_ge1
    simpa [s, q] using h1
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = q := Real.sq_sqrt (by linarith)
  let U : ℕ → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun x : Fin n => edgeDist G u₀ u₁ x = (i : ℕ∞))
  let A : ℕ → ℝ := fun i => ((U i).card : ℝ) / q ^ i
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ) U := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_filter] at hxi hxj
    exact hij (Nat.cast_injective (hxi.2.symm.trans hxj.2))
  -- Shell norm decomposition: `∑ x, f x ^ 2 = ∑ i < r + 1, A i`
  have hnorm : ∑ x : Fin n, f x ^ 2 = ∑ i ∈ Finset.range (r + 1), A i := by
    have hpart : ∑ x : Fin n, f x ^ 2 =
        ∑ i ∈ Finset.range (r + 1), ∑ x ∈ U i, f x ^ 2 := by
      rw [← Finset.sum_biUnion hdisj]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxnot
      have hgt : ¬ edgeDist G u₀ u₁ x ≤ (r : ℕ∞) := by
        intro hle
        cases hd : edgeDist G u₀ u₁ x with
        | top => rw [hd] at hle; simp at hle
        | coe m =>
          rw [hd] at hle
          have hm : m < r + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp hle)
          apply hxnot
          rw [Finset.mem_biUnion]
          exact ⟨m, Finset.mem_range.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd⟩⟩
      simp [f, shellTestFn, hgt]
    rw [hpart]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hval : ∀ x ∈ U i, f x ^ 2 = 1 / q ^ i := by
      intro x hx
      have hdx : edgeDist G u₀ u₁ x = (i : ℕ∞) := (Finset.mem_filter.mp hx).2
      have hfx : f x = 1 / s ^ i := shellTestFn_eq_of_edgeDist G hdx hir
      rw [hfx, div_pow, one_pow, ← pow_mul, mul_comm i 2, pow_mul, hs_sq]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    dsimp only [A]
    ring
  -- Monotonicity `A (i + 1) ≤ A i` and hence `((r : ℝ) + 1) * A r ≤ ∑ i < r + 1, A i`
  have hA_anti : ∀ i : ℕ, A (i + 1) ≤ A i := by
    intro i
    have hcard_nat := shell_card_le G hreg hadj01 i
    have hcard_real : ((U (i + 1)).card : ℝ) ≤ q * ((U i).card : ℝ) := by
      have hcast : ((U (i + 1)).card : ℝ) ≤ (((k - 1) * (U i).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      have hk1 : ((k - 1 : ℕ) : ℝ) = q := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simpa [Nat.cast_mul, hk1] using hcast
    dsimp only [A]
    rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hq_pos i) hq_pos) (pow_pos hq_pos i)]
    nlinarith [pow_pos hq_pos i]
  have hA_le_gen : ∀ j d : ℕ, A (j + d) ≤ A j := by
    intro j d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (hA_anti (j + d)).trans ih
  have hA_le : ∀ j : ℕ, j ≤ r → A r ≤ A j := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hA_le_gen j d
  have hAr_bound : ((r : ℝ) + 1) * A r ≤ ∑ i ∈ Finset.range (r + 1), A i := by
    calc ((r : ℝ) + 1) * A r = ∑ _i ∈ Finset.range (r + 1), A r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ Finset.range (r + 1), A i :=
          Finset.sum_le_sum fun i hi => hA_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  -- Bound the strict edge-difference sum
  have hlap := laplacian_quadratic_form G hreg f
  have hstrict := edge_diff_sum_eq_twice_strict G (edgeDist G u₀ u₁) f (by
    intro x y hxy
    simp [f, shellTestFn, hxy])
  rw [hstrict] at hlap
  -- Split outer sum over `x` by shells `U i` (`i ≤ r`)
  have houter : ∑ x : Fin n, ∑ y : Fin n,
      (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) =
      ∑ i ∈ Finset.range (r + 1), ∑ x ∈ U i, ∑ y : Fin n,
        (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) := by
    rw [← Finset.sum_biUnion hdisj]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hxnot
    have hgt : ¬ edgeDist G u₀ u₁ x ≤ (r : ℕ∞) := by
      intro hle
      cases hd : edgeDist G u₀ u₁ x with
      | top => rw [hd] at hle; simp at hle
      | coe m =>
        rw [hd] at hle
        have hm : m < r + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp hle)
        apply hxnot
        rw [Finset.mem_biUnion]
        exact ⟨m, Finset.mem_range.mpr hm, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hd⟩⟩
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hc
    · have hgt_y : ¬ edgeDist G u₀ u₁ y ≤ (r : ℕ∞) := fun hley => hgt (le_trans (le_of_lt hc.2) hley)
      simp [f, shellTestFn, hgt, hgt_y]
    · rfl
  -- Bound each shell `i < r` and the boundary shell `i = r`
  have hshell_lt : ∀ i : ℕ, i < r →
      ∑ x ∈ U i, ∑ y : Fin n,
        (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) ≤
      A i * (s - 1) ^ 2 := by
    intro i hir
    have hper_x : ∀ x ∈ U i,
        ∑ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) ≤
        (s - 1) ^ 2 / q ^ i := by
      intro x hx
      have hdx : edgeDist G u₀ u₁ x = (i : ℕ∞) := (Finset.mem_filter.mp hx).2
      have hterm : ∀ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) =
          if y ∈ (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) then
            (s - 1) ^ 2 / (q * q ^ i)
          else 0 := by
        intro y
        by_cases hc : G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y
        · have hmem : y ∈ (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) := by
            rw [Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨hc.1, hdx ▸ hc.2⟩
          rw [if_pos hc, if_pos hmem]
          have hdy_le : edgeDist G u₀ u₁ y ≤ ((i + 1 : ℕ) : ℕ∞) := by
            have := edgeDist_adj_le G u₀ u₁ y x hc.1.symm
            rw [hdx] at this
            simpa [Nat.cast_add, Nat.cast_one] using this
          have hdy_ge : ((i + 1 : ℕ) : ℕ∞) ≤ edgeDist G u₀ u₁ y := by
            have hlt : (i : ℕ∞) < edgeDist G u₀ u₁ y := hdx ▸ hc.2
            cases hdy : edgeDist G u₀ u₁ y with
            | top => exact le_top
            | coe m =>
              rw [hdy] at hlt
              exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
          have hdy : edgeDist G u₀ u₁ y = ((i + 1 : ℕ) : ℕ∞) := le_antisymm hdy_le hdy_ge
          have hfx : f x = 1 / s ^ i := shellTestFn_eq_of_edgeDist G hdx (le_of_lt hir)
          have hfy : f y = 1 / s ^ (i + 1) := shellTestFn_eq_of_edgeDist G hdy (Nat.succ_le_of_lt hir)
          rw [hfx, hfy]
          have hsqi : (s ^ i) ^ 2 = q ^ i := by rw [← pow_mul, mul_comm i 2, pow_mul, hs_sq]
          have hne_si : s ^ i ≠ 0 := pow_ne_zero i hs_pos.ne'
          have hne_s : s ≠ 0 := hs_pos.ne'
          have hsub : 1 / s ^ i - 1 / s ^ (i + 1) = (s - 1) / (s * s ^ i) := by
            rw [pow_succ]
            field_simp [hne_s, hne_si]
          rw [hsub, div_pow, mul_pow, hs_sq, hsqi]
        · have hnot : y ∉ (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) := by
            rw [Finset.mem_filter, G.mem_neighborFinset]
            rintro ⟨hadj, hlt⟩
            exact hc ⟨hadj, hdx.symm ▸ hlt⟩
          rw [if_neg hc, if_neg hnot]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter
          (fun y => y ∈ (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)) =
          (G.neighborFinset x).filter (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y) := by
        ext y; simp
      rw [hflt]
      have hcard_le : (((G.neighborFinset x).filter
          (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) ≤ q := by
        have h1 := card_nbrs_edgeDist_gt_le G hreg hadj01 hdx
        have h2 : (((G.neighborFinset x).filter
            (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
        exact h2
      have hnn : 0 ≤ (s - 1) ^ 2 / (q * q ^ i) :=
        div_nonneg (sq_nonneg _) (mul_nonneg hq_pos.le (pow_nonneg hq_pos.le i))
      calc (((G.neighborFinset x).filter
            (fun y => (i : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) * ((s - 1) ^ 2 / (q * q ^ i))
          ≤ q * ((s - 1) ^ 2 / (q * q ^ i)) := mul_le_mul_of_nonneg_right hcard_le hnn
        _ = (s - 1) ^ 2 / q ^ i := by
          have hqne : q ≠ 0 := hq_pos.ne'
          field_simp [hqne]
    calc ∑ x ∈ U i, ∑ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0)
        ≤ ∑ _x ∈ U i, (s - 1) ^ 2 / q ^ i := Finset.sum_le_sum hper_x
      _ = A i * (s - 1) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [A]
        ring
  have hshell_r :
      ∑ x ∈ U r, ∑ y : Fin n,
        (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) ≤
      q * A r := by
    have hper_x : ∀ x ∈ U r,
        ∑ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) ≤
        q / q ^ r := by
      intro x hx
      have hdx : edgeDist G u₀ u₁ x = (r : ℕ∞) := (Finset.mem_filter.mp hx).2
      have hterm : ∀ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) =
          if y ∈ (G.neighborFinset x).filter (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y) then
            1 / q ^ r
          else 0 := by
        intro y
        by_cases hc : G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y
        · have hmem : y ∈ (G.neighborFinset x).filter (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y) := by
            rw [Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨hc.1, hdx ▸ hc.2⟩
          rw [if_pos hc, if_pos hmem]
          have hgty : ¬ edgeDist G u₀ u₁ y ≤ (r : ℕ∞) := not_le_of_gt (hdx ▸ hc.2)
          have hfx : f x = 1 / s ^ r := shellTestFn_eq_of_edgeDist G hdx le_rfl
          have hfy : f y = 0 := by simp [f, shellTestFn, hgty]
          rw [hfx, hfy, sub_zero, div_pow, one_pow, ← pow_mul, mul_comm r 2, pow_mul, hs_sq]
        · have hnot : y ∉ (G.neighborFinset x).filter (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y) := by
            rw [Finset.mem_filter, G.mem_neighborFinset]
            rintro ⟨hadj, hlt⟩
            exact hc ⟨hadj, hdx.symm ▸ hlt⟩
          rw [if_neg hc, if_neg hnot]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter
          (fun y => y ∈ (G.neighborFinset x).filter (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y)) =
          (G.neighborFinset x).filter (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y) := by
        ext y; simp
      rw [hflt]
      have hcard_le : (((G.neighborFinset x).filter
          (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) ≤ q := by
        have h1 := card_nbrs_edgeDist_gt_le G hreg hadj01 hdx
        have h2 : (((G.neighborFinset x).filter
            (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h2
        exact h2
      have hnn : 0 ≤ (1 : ℝ) / q ^ r := div_nonneg zero_le_one (pow_nonneg hq_pos.le r)
      calc (((G.neighborFinset x).filter
            (fun y => (r : ℕ∞) < edgeDist G u₀ u₁ y)).card : ℝ) * (1 / q ^ r)
          ≤ q * (1 / q ^ r) := mul_le_mul_of_nonneg_right hcard_le hnn
        _ = q / q ^ r := by ring
    calc ∑ x ∈ U r, ∑ y : Fin n,
          (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0)
        ≤ ∑ _x ∈ U r, q / q ^ r := Finset.sum_le_sum hper_x
      _ = q * A r := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [A]
        ring
  -- Combine all shells
  have hlap_bound : ∑ x : Fin n, f x * ((k : ℝ) * f x - ((G.adjMatrix ℝ).mulVec f) x) ≤
      ((s - 1) ^ 2 + (2 * s - 1) / ((r : ℝ) + 1)) * (∑ x : Fin n, f x ^ 2) := by
    rw [hlap, houter, Finset.sum_range_succ]
    have hsum_lt : ∑ i ∈ Finset.range r, ∑ x ∈ U i, ∑ y : Fin n,
        (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0) ≤
        ∑ i ∈ Finset.range r, A i * (s - 1) ^ 2 :=
      Finset.sum_le_sum fun i hi => hshell_lt i (Finset.mem_range.mp hi)
    have hstep1 : (∑ i ∈ Finset.range r, A i * (s - 1) ^ 2) + q * A r =
        (∑ i ∈ Finset.range (r + 1), A i) * (s - 1) ^ 2 + (2 * s - 1) * A r := by
      rw [Finset.sum_range_succ, add_mul, ← Finset.sum_mul]
      have hq_eq : q = (s - 1) ^ 2 + (2 * s - 1) := by linarith [hs_sq]
      rw [hq_eq]
      ring
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hAr_div : A r ≤ (∑ i ∈ Finset.range (r + 1), A i) / ((r : ℝ) + 1) := by
      rw [le_div_iff₀ hr1_pos, mul_comm]
      exact hAr_bound
    have h2s1_nn : 0 ≤ 2 * s - 1 := by linarith
    have hstep2 : (2 * s - 1) * A r ≤
        (2 * s - 1) * ((∑ i ∈ Finset.range (r + 1), A i) / ((r : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hAr_div h2s1_nn
    rw [hnorm]
    calc (∑ i ∈ Finset.range r, ∑ x ∈ U i, ∑ y : Fin n,
            (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0)) +
          (∑ x ∈ U r, ∑ y : Fin n,
            (if G.Adj x y ∧ edgeDist G u₀ u₁ x < edgeDist G u₀ u₁ y then (f x - f y) ^ 2 else 0))
        ≤ (∑ i ∈ Finset.range r, A i * (s - 1) ^ 2) + q * A r := add_le_add hsum_lt hshell_r
      _ = (∑ i ∈ Finset.range (r + 1), A i) * (s - 1) ^ 2 + (2 * s - 1) * A r := hstep1
      _ ≤ (∑ i ∈ Finset.range (r + 1), A i) * (s - 1) ^ 2 +
          (2 * s - 1) * ((∑ i ∈ Finset.range (r + 1), A i) / ((r : ℝ) + 1)) :=
        add_le_add le_rfl hstep2
      _ = ((s - 1) ^ 2 + (2 * s - 1) / ((r : ℝ) + 1)) * (∑ i ∈ Finset.range (r + 1), A i) := by
        ring
  -- Convert Laplacian upper bound to adjacency lower bound
  have hlhs_expand : ∑ x : Fin n, f x * ((k : ℝ) * f x - ((G.adjMatrix ℝ).mulVec f) x) =
      (k : ℝ) * (∑ x : Fin n, f x ^ 2) - ∑ x : Fin n, f x * ((G.adjMatrix ℝ).mulVec f) x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlhs_expand] at hlap_bound
  have hk_eq : (k : ℝ) - ((s - 1) ^ 2 + (2 * s - 1) / ((r : ℝ) + 1)) =
      2 * s - (2 * s - 1) / ((r : ℝ) + 1) := by
    have hq_def : q = (k : ℝ) - 1 := rfl
    linarith [hs_sq]
  have hrearr : ((k : ℝ) - ((s - 1) ^ 2 + (2 * s - 1) / ((r : ℝ) + 1))) * (∑ x : Fin n, f x ^ 2) =
      (k : ℝ) * (∑ x : Fin n, f x ^ 2) -
      ((s - 1) ^ 2 + (2 * s - 1) / ((r : ℝ) + 1)) * (∑ x : Fin n, f x ^ 2) := by
    ring
  rw [hk_eq] at hrearr
  linarith

private lemma shellTestFn_sum_pos {n k r : ℕ} (G : SimpleGraph (Fin n)) (u₀ u₁ : Fin n) :
    0 < ∑ x : Fin n, shellTestFn G u₀ u₁ k r x := by
  have hnn : ∀ x : Fin n, 0 ≤ shellTestFn G u₀ u₁ k r x := by
    intro x
    dsimp only [shellTestFn]
    split_ifs
    · positivity
    · exact le_rfl
  have hu0 : shellTestFn G u₀ u₁ k r u₀ = 1 := by
    have hd : edgeDist G u₀ u₁ u₀ = 0 := by simp [edgeDist]
    simpa using shellTestFn_eq_of_edgeDist (k := k) (r := r) G hd (Nat.zero_le r)
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = shellTestFn G u₀ u₁ k r u₀ := hu0.symm
    _ ≤ ∑ x : Fin n, shellTestFn G u₀ u₁ k r x :=
      Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ u₀)

private lemma spectral_extract_orth_ones {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (α : ℝ) (w : Fin n → ℝ) (hw_sum : ∑ i : Fin n, w i = 0)
    (hw_norm_pos : 0 < ∑ i : Fin n, w i ^ 2)
    (hray : α * (∑ i : Fin n, w i ^ 2) ≤ ∑ i : Fin n, w i * ((G.adjMatrix ℝ).mulVec w) i) :
    ∃ (μ : ℝ) (v : Fin n → ℝ),
      v ≠ 0 ∧ (∑ i : Fin n, v i = 0) ∧
      (G.adjMatrix ℝ).mulVec v = μ • v ∧ α ≤ μ := by
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hA.eigenvectorBasis
  let ev : Fin n → ℝ := hA.eigenvalues
  let wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  let coeff : Fin n → ℝ := fun j => inner ℝ (b j) wE
  have hw_decomp : w = fun x => ∑ j : Fin n, coeff j * b j x := by
    have hrepr : ∑ j : Fin n, coeff j • b j = wE := by
      simpa [coeff, OrthonormalBasis.repr_apply_apply] using b.sum_repr' wE
    funext x
    have hx := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z x) hrepr
    simpa [wE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx.symm
  have hinner_eq : ∀ u v : EuclideanSpace ℝ (Fin n),
      inner ℝ u v = ∑ x : Fin n, u x * v x := by
    intro u v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hnorm_parseval : ∑ j : Fin n, coeff j ^ 2 = ∑ x : Fin n, w x ^ 2 := by
    calc ∑ j : Fin n, coeff j ^ 2
        = ∑ j : Fin n, coeff j * (∑ x : Fin n, b j x * w x) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : coeff j = ∑ x : Fin n, b j x * w x := hinner_eq (b j) wE
          rw [sq, hj]
      _ = ∑ x : Fin n, (∑ j : Fin n, coeff j * b j x) * w x := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ x : Fin n, w x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show (∑ j : Fin n, coeff j * b j x) = w x from (congrFun hw_decomp x).symm, sq]
  have hAw_decomp : A.mulVec w = fun x => ∑ j : Fin n, (coeff j * ev j) * b j x := by
    funext x
    have h1 : A.mulVec w x = ∑ j : Fin n, coeff j * (A.mulVec (⇑(b j)) x) := by
      rw [Matrix.mulVec, dotProduct]
      conv_lhs =>
        arg 2
        ext y
        rw [hw_decomp]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev := congrArg (fun f : Fin n → ℝ => f x) (hA.mulVec_eigenvectorBasis j)
    simp only [Pi.smul_apply, smul_eq_mul] at hev
    rw [hev]
    ring
  have hray_parseval : ∑ j : Fin n, ev j * coeff j ^ 2 = ∑ x : Fin n, w x * A.mulVec w x := by
    calc ∑ j : Fin n, ev j * coeff j ^ 2
        = ∑ j : Fin n, (coeff j * ev j) * (∑ x : Fin n, b j x * w x) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : coeff j = ∑ x : Fin n, b j x * w x := hinner_eq (b j) wE
          rw [← hj]; ring
      _ = ∑ x : Fin n, w x * (∑ j : Fin n, (coeff j * ev j) * b j x) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x : Fin n, w x * A.mulVec w x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show (∑ j : Fin n, (coeff j * ev j) * b j x) = A.mulVec w x from
            (congrFun hAw_decomp x).symm]
  -- Extract an index `j` with `coeff j ≠ 0` and `α ≤ ev j`
  have hex_j : ∃ j : Fin n, coeff j ≠ 0 ∧ α ≤ ev j := by
    by_contra hno
    push Not at hno
    have hnonneg_sum : 0 ≤ ∑ j : Fin n, (ev j - α) * coeff j ^ 2 := by
      have : ∑ j : Fin n, (ev j - α) * coeff j ^ 2 =
          (∑ j : Fin n, ev j * coeff j ^ 2) - α * (∑ j : Fin n, coeff j ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hray_parseval, hnorm_parseval]
      linarith
    have hterm_le : ∀ j : Fin n, (ev j - α) * coeff j ^ 2 ≤ 0 := by
      intro j
      by_cases hc : coeff j = 0
      · simp [hc]
      · have hlt := hno j hc
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hex_nz : ∃ j₀ : Fin n, coeff j₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hz : ∑ j : Fin n, coeff j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall0 j]
      rw [hnorm_parseval] at hz
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_nz
    have hlt0 : (ev j₀ - α) * coeff j₀ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hno j₀ hj₀]) (sq_pos_of_ne_zero hj₀)
    have hsum_neg : ∑ j : Fin n, (ev j - α) * coeff j ^ 2 < 0 :=
      Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨j₀, Finset.mem_univ j₀, hlt0⟩ |> fun h => by
        simpa using h
    linarith
  obtain ⟨j, hcj, hev_ge⟩ := hex_j
  -- Project `b j` orthogonal to the all-ones vector
  let e : Fin n → ℝ := ⇑(b j)
  have hAe : A.mulVec e = ev j • e := hA.mulVec_eigenvectorBasis j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hne : Nonempty (Fin n) := ⟨j⟩
    have hn : 0 < n := Fintype.card_pos_iff.mpr hne |> fun h => by simpa using h
    exact_mod_cast hn
  let mean : ℝ := (∑ y : Fin n, e y) / (n : ℝ)
  let v : Fin n → ℝ := fun x => e x - mean
  have hv_sum : ∑ x : Fin n, v x = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mean]
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hne]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    have he_const : ∀ x : Fin n, e x = mean := by
      intro x
      have hx := congrFun hv0 x
      dsimp only [v, Pi.zero_apply] at hx
      linarith
    have hcj0 : coeff j = 0 := by
      calc coeff j = ∑ x : Fin n, e x * w x := hinner_eq (b j) wE
        _ = ∑ x : Fin n, mean * w x := Finset.sum_congr rfl fun x _ => by rw [he_const x]
        _ = mean * ∑ x : Fin n, w x := by rw [← Finset.mul_sum]
        _ = 0 := by rw [hw_sum, mul_zero]
    exact hcj hcj0
  have hA_ones : ∀ x : Fin n, A.mulVec (fun _ => (1 : ℝ)) x = (k : ℝ) := by
    intro x
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ y : Fin n, A x y * (1 : ℝ) = ((G.neighborFinset x).card : ℝ) := by
      simp only [A, SimpleGraph.adjMatrix_apply, mul_one, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      congr 2
      ext y
      simp [G.mem_neighborFinset]
    rw [h1, G.card_neighborFinset_eq_degree x, hreg x]
  have hsum_Ae : ∑ x : Fin n, A.mulVec e x = (k : ℝ) * ∑ y : Fin n, e y := by
    calc ∑ x : Fin n, A.mulVec e x
        = ∑ x : Fin n, ∑ y : Fin n, A x y * e y := by
          refine Finset.sum_congr rfl fun x _ => rfl
      _ = ∑ y : Fin n, (∑ x : Fin n, A y x * (1 : ℝ)) * e y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsym : A x y = A y x := by simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
          rw [hsym, mul_one]
      _ = ∑ y : Fin n, (k : ℝ) * e y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show (∑ x : Fin n, A y x * (1 : ℝ)) = A.mulVec (fun _ => (1 : ℝ)) y from rfl,
            hA_ones y]
      _ = (k : ℝ) * ∑ y : Fin n, e y := by rw [← Finset.mul_sum]
  have hsum_ev : ev j * ∑ y : Fin n, e y = (k : ℝ) * ∑ y : Fin n, e y := by
    calc ev j * ∑ y : Fin n, e y = ∑ x : Fin n, (ev j • e) x := by
          simp [Finset.mul_sum]
      _ = ∑ x : Fin n, A.mulVec e x := by rw [← hAe]
      _ = (k : ℝ) * ∑ y : Fin n, e y := hsum_Ae
  have hmean_eq : (k : ℝ) * mean = ev j * mean := by
    dsimp only [mean]
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hne]
    linarith [hsum_ev]
  have hAv : A.mulVec v = ev j • v := by
    funext x
    have hv_eq : v = e - mean • (fun _ => (1 : ℝ)) := by
      funext y; simp [v]
    rw [hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, hAe, Pi.smul_apply, hA_ones x]
    simp only [smul_eq_mul, Pi.sub_apply, Pi.smul_apply, mul_one]
    linarith [hmean_eq]
  exact ⟨ev j, v, hv_ne, hv_sum, hAv, hev_ge⟩

/-- Alon–Boppana spectral optimality (Nilli's quantitative lower bound): any `k`-regular graph
(`k ≥ 2`) containing two edges at distance at least `2r + 2` has an eigenvector orthogonal to
the all-ones vector with eigenvalue at least `2√(k - 1) - (2√(k - 1) - 1) / (r + 1)`. -/
theorem alon_boppana_nilli :
    ∀ (n k r : ℕ) (G : SimpleGraph (Fin n)),
      IsKRegular G k → 2 ≤ k → 1 ≤ r →
      (∃ u₀ u₁ v₀ v₁ : Fin n, G.Adj u₀ u₁ ∧ G.Adj v₀ v₁ ∧
        (2 * r + 2 : ℕ∞) ≤ G.edist u₀ v₀ ∧ (2 * r + 2 : ℕ∞) ≤ G.edist u₀ v₁ ∧
        (2 * r + 2 : ℕ∞) ≤ G.edist u₁ v₀ ∧ (2 * r + 2 : ℕ∞) ≤ G.edist u₁ v₁) →
      ∃ (μ : ℝ) (v : Fin n → ℝ),
        v ≠ 0 ∧ (∑ i : Fin n, v i = 0) ∧
        (letI := Classical.decRel G.Adj; (G.adjMatrix ℝ).mulVec v = μ • v) ∧
        2 * Real.sqrt ((k : ℝ) - 1) - (2 * Real.sqrt ((k : ℝ) - 1) - 1) / ((r : ℝ) + 1) ≤ μ := by
  intro n k r G hreg hk _ hsep
  let := Classical.decRel G.Adj
  obtain ⟨u₀, u₁, v₀, v₁, hu, hv, h00, h01, h10, h11⟩ := hsep
  let f : Fin n → ℝ := shellTestFn G u₀ u₁ k r
  let g : Fin n → ℝ := shellTestFn G v₀ v₁ k r
  have hg_sum_pos : 0 < ∑ x : Fin n, g x := shellTestFn_sum_pos G v₀ v₁
  let c : ℝ := (∑ x : Fin n, f x) / (∑ x : Fin n, g x)
  let w : Fin n → ℝ := fun x => f x - c * g x
  -- Separation: points in the `r`-balls of `{u₀, u₁}` and `{v₀, v₁}` have distance `≥ 2`
  have hdist_ge2 : ∀ x y : Fin n,
      edgeDist G u₀ u₁ x ≤ (r : ℕ∞) → edgeDist G v₀ v₁ y ≤ (r : ℕ∞) →
      (2 : ℕ∞) ≤ G.edist x y := by
    intro x y hx hy
    have hxa : G.edist x u₀ ≤ (r : ℕ∞) ∨ G.edist x u₁ ≤ (r : ℕ∞) := by
      rcases min_choice (G.edist x u₀) (G.edist x u₁) with hmin | hmin
      · left; rwa [edgeDist, hmin] at hx
      · right; rwa [edgeDist, hmin] at hx
    have hyb : G.edist y v₀ ≤ (r : ℕ∞) ∨ G.edist y v₁ ≤ (r : ℕ∞) := by
      rcases min_choice (G.edist y v₀) (G.edist y v₁) with hmin | hmin
      · left; rwa [edgeDist, hmin] at hy
      · right; rwa [edgeDist, hmin] at hy
    have htri : ∀ a b : Fin n, G.edist x a ≤ (r : ℕ∞) → G.edist y b ≤ (r : ℕ∞) →
        (2 * r + 2 : ℕ∞) ≤ G.edist a b → (2 : ℕ∞) ≤ G.edist x y := by
      intro a b hxa' hyb' hab
      have h1 : G.edist a b ≤ G.edist a x + G.edist x y + G.edist y b := by
        calc G.edist a b ≤ G.edist a y + G.edist y b := G.edist_triangle
          _ ≤ (G.edist a x + G.edist x y) + G.edist y b := add_le_add G.edist_triangle le_rfl
      have h2 : (2 * r + 2 : ℕ∞) ≤ (r : ℕ∞) + G.edist x y + (r : ℕ∞) := by
        calc (2 * r + 2 : ℕ∞) ≤ G.edist a b := hab
          _ ≤ G.edist a x + G.edist x y + G.edist y b := h1
          _ = G.edist x a + G.edist x y + G.edist y b := by rw [G.edist_comm]
          _ ≤ (r : ℕ∞) + G.edist x y + (r : ℕ∞) :=
            add_le_add (add_le_add hxa' le_rfl) hyb'
      cases hxy : G.edist x y with
      | top => exact le_top
      | coe m =>
        rw [hxy] at h2
        norm_cast at h2 ⊢
        omega
    rcases hxa with hx0 | hx1 <;> rcases hyb with hy0 | hy1
    · exact htri u₀ v₀ hx0 hy0 h00
    · exact htri u₀ v₁ hx0 hy1 h01
    · exact htri u₁ v₀ hx1 hy0 h10
    · exact htri u₁ v₁ hx1 hy1 h11
  have hfg_disj : ∀ x : Fin n, f x * g x = 0 := by
    intro x
    by_cases hx : edgeDist G u₀ u₁ x ≤ (r : ℕ∞)
    · have hny : ¬ edgeDist G v₀ v₁ x ≤ (r : ℕ∞) := by
        intro hy
        have h2 := hdist_ge2 x x hx hy
        rw [G.edist_self] at h2
        norm_cast at h2
      simp [g, shellTestFn, hny]
    · simp [f, shellTestFn, hx]
  have hfg_noadj : ∀ x y : Fin n, G.Adj x y → f x * g y = 0 := by
    intro x y hadj
    by_cases hx : edgeDist G u₀ u₁ x ≤ (r : ℕ∞)
    · have hny : ¬ edgeDist G v₀ v₁ y ≤ (r : ℕ∞) := by
        intro hy
        have h2 := hdist_ge2 x y hx hy
        rw [G.edist_eq_one_iff_adj.mpr hadj] at h2
        norm_cast at h2
      simp [g, shellTestFn, hny]
    · simp [f, shellTestFn, hx]
  -- Properties of `w = f - c • g`
  have hw_sum : ∑ x : Fin n, w x = 0 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
    have hne : (∑ x : Fin n, g x) ≠ 0 := hg_sum_pos.ne'
    field_simp [hne]
    ring
  have hw_norm : ∑ x : Fin n, w x ^ 2 =
      (∑ x : Fin n, f x ^ 2) + c ^ 2 * (∑ x : Fin n, g x ^ 2) := by
    have hterm : ∀ x : Fin n, w x ^ 2 = f x ^ 2 + c ^ 2 * g x ^ 2 := by
      intro x
      have h0 := hfg_disj x
      calc w x ^ 2 = f x ^ 2 + c ^ 2 * g x ^ 2 - 2 * c * (f x * g x) := by dsimp only [w]; ring
        _ = f x ^ 2 + c ^ 2 * g x ^ 2 := by rw [h0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hw_norm_pos : 0 < ∑ x : Fin n, w x ^ 2 := by
    have hfu0 : f u₀ = 1 := by
      have hd : edgeDist G u₀ u₁ u₀ = 0 := by simp [edgeDist]
      simpa [f] using shellTestFn_eq_of_edgeDist (k := k) (r := r) G hd (Nat.zero_le r)
    have hgu0 : g u₀ = 0 := by
      have h0 := hfg_disj u₀
      rw [hfu0, one_mul] at h0
      exact h0
    have hwu0 : w u₀ ^ 2 = 1 := by simp [w, hfu0, hgu0]
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = w u₀ ^ 2 := hwu0.symm
      _ ≤ ∑ x : Fin n, w x ^ 2 :=
        Finset.single_le_sum (fun x _ => sq_nonneg (w x)) (Finset.mem_univ u₀)
  have hw_quad : ∑ x : Fin n, w x * ((G.adjMatrix ℝ).mulVec w) x =
      (∑ x : Fin n, f x * ((G.adjMatrix ℝ).mulVec f) x) +
      c ^ 2 * (∑ x : Fin n, g x * ((G.adjMatrix ℝ).mulVec g) x) := by
    have hexpand : ∀ h₁ h₂ : Fin n → ℝ,
        ∑ x : Fin n, h₁ x * ((G.adjMatrix ℝ).mulVec h₂) x =
        ∑ x : Fin n, ∑ y : Fin n, if G.Adj x y then h₁ x * h₂ y else 0 := by
      intro h₁ h₂
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> ring
    rw [hexpand w w, hexpand f f, hexpand g g, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj, if_pos hadj, if_pos hadj]
      have h1 := hfg_noadj x y hadj
      have h2 := hfg_noadj y x hadj.symm
      calc w x * w y = f x * f y + c ^ 2 * (g x * g y) - c * (f x * g y) - c * (f y * g x) := by
            dsimp only [w]; ring
        _ = f x * f y + c ^ 2 * (g x * g y) := by rw [h1, h2]; ring
    · simp [hadj]
  let α : ℝ := 2 * Real.sqrt ((k : ℝ) - 1) - (2 * Real.sqrt ((k : ℝ) - 1) - 1) / ((r : ℝ) + 1)
  have hf_ray : α * (∑ x : Fin n, f x ^ 2) ≤ ∑ x : Fin n, f x * ((G.adjMatrix ℝ).mulVec f) x :=
    shellTestFn_rayleigh G hreg hk hu
  have hg_ray : α * (∑ x : Fin n, g x ^ 2) ≤ ∑ x : Fin n, g x * ((G.adjMatrix ℝ).mulVec g) x :=
    shellTestFn_rayleigh G hreg hk hv
  have hw_ray : α * (∑ x : Fin n, w x ^ 2) ≤ ∑ x : Fin n, w x * ((G.adjMatrix ℝ).mulVec w) x := by
    rw [hw_norm, hw_quad]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith [mul_le_mul_of_nonneg_left hg_ray hc2]
  exact spectral_extract_orth_ones G hreg α w hw_sum hw_norm_pos hw_ray

end OMA.S_mo_438200.Part2

open OMA.S_mo_438200

namespace OMA.S_mo_438200.Part3

-- Helper: spectral radius bound |μ| ≤ k for any k-regular graph

private lemma mulVec_adjMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n → ℝ) (i : Fin n) :
    (G.adjMatrix ℝ).mulVec v i = ∑ j ∈ G.neighborFinset i, v j := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [SimpleGraph.mem_neighborFinset]

private lemma abs_eigenvalue_le_deg {n k : ℕ} (G : SimpleGraph (Fin n))
    (hreg : IsKRegular G k) {μ : ℝ} (hμ : IsAdjEigenvalue G μ) :
    |μ| ≤ (k : ℝ) := by
  let := Classical.decRel G.Adj
  rcases hμ with ⟨v, hv, hAv⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv
    funext i
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [hemp] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  have hpos : 0 < |v i₀| := by
    by_contra hle
    have h0 : |v i₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv
    funext i
    have hi : |v i| ≤ 0 := by rw [← h0]; exact hi₀_max i (Finset.mem_univ i)
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  have hrow : (G.adjMatrix ℝ).mulVec v i₀ = μ * v i₀ := congrFun hAv i₀
  have hbound : |μ| * |v i₀| ≤ (k : ℝ) * |v i₀| := by
    rw [← abs_mul, ← hrow, mulVec_adjMatrix_apply]
    calc
      |∑ j ∈ G.neighborFinset i₀, v j|
          ≤ ∑ j ∈ G.neighborFinset i₀, |v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ G.neighborFinset i₀, |v i₀| :=
          Finset.sum_le_sum fun j _ => hi₀_max j (Finset.mem_univ j)
      _ = ((G.neighborFinset i₀).card : ℝ) * |v i₀| := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k : ℝ) * |v i₀| := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg i₀]
  exact le_of_mul_le_mul_right hbound hpos

-- Theorem 1: Complete graphs K_n (n ≥ 2) are (n - 1)-regular Ramanujan

theorem complete_graph_ramanujan :
    ∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n), IsRamanujan (n - 1) G := by
  intro n hn
  refine ⟨⊤, ?_, ?_⟩
  · let := Classical.decRel (⊤ : SimpleGraph (Fin n)).Adj
    intro i
    have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · intro μ hμ hμ_pos hμ_neg
    let := Classical.decRel (⊤ : SimpleGraph (Fin n)).Adj
    rcases hμ with ⟨v, hv, hAv⟩
    have hrow : ∀ i : Fin n, (μ + 1) * v i = ∑ j : Fin n, v j := by
      intro i
      have hi : ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).mulVec v i = μ * v i :=
        congrFun hAv i
      rw [mulVec_adjMatrix_apply] at hi
      have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
        ext j
        simp [SimpleGraph.mem_neighborFinset, ne_comm]
      rw [hnbr] at hi
      have hsum : (∑ j ∈ Finset.univ.erase i, v j) + v i = ∑ j : Fin n, v j :=
        Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
      linarith
    have hμ_eq : μ = -1 := by
      by_contra hne
      have h1 : μ + 1 ≠ 0 := fun h => hne (by linarith)
      have hsum_ne : ∑ j : Fin n, v j ≠ 0 := by
        intro h0
        apply hv
        funext i
        have hi := hrow i
        rw [h0] at hi
        exact (mul_eq_zero.mp hi).resolve_left h1
      have htot : (μ + 1) * (∑ i : Fin n, v i) = (n : ℝ) * (∑ j : Fin n, v j) := by
        calc
          (μ + 1) * (∑ i : Fin n, v i) = ∑ i : Fin n, (μ + 1) * v i := Finset.mul_sum _ _ _
          _ = ∑ _i : Fin n, (∑ j : Fin n, v j) := Finset.sum_congr rfl fun i _ => hrow i
          _ = (n : ℝ) * (∑ j : Fin n, v j) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hμn : μ + 1 = (n : ℝ) := mul_right_cancel₀ hsum_ne htot
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hμ_pos (by linarith)
    rw [hμ_eq] at hμ_neg ⊢
    by_cases hn2 : n = 2
    · subst hn2
      norm_num at hμ_neg
    · have hn3 : 3 ≤ n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - 1 := by
        rw [hcast]
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) - 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hge1)
      norm_num
      linarith

-- Theorem 2: Complete bipartite graphs K_{k,k} (k ≥ 1) are k-regular Ramanujan with -k eigenvalue

private def bipGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj x y := (x.val < k ∧ k ≤ y.val) ∨ (k ≤ x.val ∧ y.val < k)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun x h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private lemma card_filter_lt (k : ℕ) :
    (Finset.univ.filter (fun y : Fin (2 * k) => y.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun y : Fin (2 * k) => y.val < k)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun y hy => ⟨y.val, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro i _
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp [i.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ge (k : ℕ) :
    (Finset.univ.filter (fun y : Fin (2 * k) => k ≤ y.val)).card = k := by
  have hbij : (Finset.univ.filter (fun y : Fin (2 * k) => k ≤ y.val)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun y hy => ⟨y.val - k, by have := y.isLt; have := (Finset.mem_filter.mp hy).2; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval : a.val - k = b.val - k := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨k + i.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma bipGraph_neighborFinset_lt (k : ℕ) [DecidableRel (bipGraph k).Adj]
    (x : Fin (2 * k)) (hx : x.val < k) :
    (bipGraph k).neighborFinset x = Finset.univ.filter (fun y : Fin (2 * k) => k ≤ y.val) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [bipGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, hy⟩ | ⟨hge, _⟩)
    · exact hy
    · omega
  · intro hy
    exact Or.inl ⟨hx, hy⟩

private lemma bipGraph_neighborFinset_ge (k : ℕ) [DecidableRel (bipGraph k).Adj]
    (x : Fin (2 * k)) (hx : k ≤ x.val) :
    (bipGraph k).neighborFinset x = Finset.univ.filter (fun y : Fin (2 * k) => y.val < k) := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [bipGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hlt, _⟩ | ⟨_, hy⟩)
    · omega
    · exact hy
  · intro hy
    exact Or.inr ⟨hx, hy⟩

theorem complete_bipartite_ramanujan :
    ∀ k : ℕ, 1 ≤ k → ∃ G : SimpleGraph (Fin (2 * k)),
      IsRamanujan k G ∧ IsAdjEigenvalue G (-(k : ℝ)) := by
  intro k hk
  let := Classical.decRel (bipGraph k).Adj
  let L : Finset (Fin (2 * k)) := Finset.univ.filter (fun y : Fin (2 * k) => y.val < k)
  let R : Finset (Fin (2 * k)) := Finset.univ.filter (fun y : Fin (2 * k) => k ≤ y.val)
  have hLcard : L.card = k := card_filter_lt k
  have hRcard : R.card = k := card_filter_ge k
  refine ⟨bipGraph k, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hx : x.val < k
    · rw [bipGraph_neighborFinset_lt k x hx]; exact hRcard
    · rw [bipGraph_neighborFinset_ge k x (by omega)]; exact hLcard
  · intro μ hμ hμ_pos hμ_neg
    rcases hμ with ⟨v, hv, hAv⟩
    let s₀ : ℝ := ∑ j ∈ L, v j
    let s₁ : ℝ := ∑ j ∈ R, v j
    have hrowL : ∀ i ∈ L, μ * v i = s₁ := by
      intro i hi
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      have h1 : ((bipGraph k).adjMatrix ℝ).mulVec v i = μ * v i := congrFun hAv i
      rw [mulVec_adjMatrix_apply, bipGraph_neighborFinset_lt k i hlt] at h1
      exact h1.symm
    have hrowR : ∀ i ∈ R, μ * v i = s₀ := by
      intro i hi
      have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
      have h1 : ((bipGraph k).adjMatrix ℝ).mulVec v i = μ * v i := congrFun hAv i
      rw [mulVec_adjMatrix_apply, bipGraph_neighborFinset_ge k i hge] at h1
      exact h1.symm
    have hsum0 : μ * s₀ = (k : ℝ) * s₁ := by
      calc
        μ * s₀ = ∑ i ∈ L, μ * v i := Finset.mul_sum _ _ _
        _ = ∑ _i ∈ L, s₁ := Finset.sum_congr rfl hrowL
        _ = (k : ℝ) * s₁ := by rw [Finset.sum_const, hLcard, nsmul_eq_mul]
    have hsum1 : μ * s₁ = (k : ℝ) * s₀ := by
      calc
        μ * s₁ = ∑ i ∈ R, μ * v i := Finset.mul_sum _ _ _
        _ = ∑ _i ∈ R, s₀ := Finset.sum_congr rfl hrowR
        _ = (k : ℝ) * s₀ := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]
    have hμ0 : μ = 0 := by
      by_contra hne
      have hs : s₀ ≠ 0 ∨ s₁ ≠ 0 := by
        by_contra hboth
        have hs0 : s₀ = 0 := by tauto
        have hs1 : s₁ = 0 := by tauto
        apply hv
        funext i
        by_cases hi : i.val < k
        · have h1 := hrowL i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          rw [hs1] at h1
          exact (mul_eq_zero.mp h1).resolve_left hne
        · have h1 := hrowR i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
          rw [hs0] at h1
          exact (mul_eq_zero.mp h1).resolve_left hne
      have hsq0 : (μ ^ 2 - (k : ℝ) ^ 2) * s₀ = 0 := by
        calc
          (μ ^ 2 - (k : ℝ) ^ 2) * s₀ = μ * (μ * s₀) - (k : ℝ) ^ 2 * s₀ := by ring
          _ = μ * ((k : ℝ) * s₁) - (k : ℝ) ^ 2 * s₀ := by rw [hsum0]
          _ = (k : ℝ) * (μ * s₁) - (k : ℝ) ^ 2 * s₀ := by ring
          _ = (k : ℝ) * ((k : ℝ) * s₀) - (k : ℝ) ^ 2 * s₀ := by rw [hsum1]
          _ = 0 := by ring
      have hsq1 : (μ ^ 2 - (k : ℝ) ^ 2) * s₁ = 0 := by
        calc
          (μ ^ 2 - (k : ℝ) ^ 2) * s₁ = μ * (μ * s₁) - (k : ℝ) ^ 2 * s₁ := by ring
          _ = μ * ((k : ℝ) * s₀) - (k : ℝ) ^ 2 * s₁ := by rw [hsum1]
          _ = (k : ℝ) * (μ * s₀) - (k : ℝ) ^ 2 * s₁ := by ring
          _ = (k : ℝ) * ((k : ℝ) * s₁) - (k : ℝ) ^ 2 * s₁ := by rw [hsum0]
          _ = 0 := by ring
      have hsq : μ ^ 2 - (k : ℝ) ^ 2 = 0 := by
        rcases hs with h0 | h1
        · exact (mul_eq_zero.mp hsq0).resolve_right h0
        · exact (mul_eq_zero.mp hsq1).resolve_right h1
      have hfac : (μ - (k : ℝ)) * (μ + (k : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hμ_pos (by linarith)
      · exact hμ_neg (by linarith)
    rw [hμ0, abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · refine ⟨fun i => if i.val < k then (1 : ℝ) else -1, ?_, ?_⟩
    · intro h0
      have hval : (if (⟨0, by omega⟩ : Fin (2 * k)).val < k then (1 : ℝ) else -1) = 0 :=
        congrFun h0 ⟨0, by omega⟩
      simp [show 0 < k by omega] at hval
    · funext i
      rw [mulVec_adjMatrix_apply]
      by_cases hi : i.val < k
      · rw [bipGraph_neighborFinset_lt k i hi]
        have hsum : ∑ j ∈ R, (if j.val < k then (1 : ℝ) else -1) = -(k : ℝ) := by
          calc
            ∑ j ∈ R, (if j.val < k then (1 : ℝ) else -1)
                = ∑ _j ∈ R, (-1 : ℝ) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hge : k ≤ j.val := (Finset.mem_filter.mp hj).2
                    simp [Nat.not_lt.mpr hge]
            _ = (k : ℝ) * (-1) := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]
            _ = -(k : ℝ) := by ring
        rw [hsum]
        simp [hi]
      · rw [bipGraph_neighborFinset_ge k i (by omega)]
        have hsum : ∑ j ∈ L, (if j.val < k then (1 : ℝ) else -1) = (k : ℝ) := by
          calc
            ∑ j ∈ L, (if j.val < k then (1 : ℝ) else -1)
                = ∑ _j ∈ L, (1 : ℝ) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
                    simp [hlt]
            _ = (k : ℝ) * 1 := by rw [Finset.sum_const, hLcard, nsmul_eq_mul]
            _ = (k : ℝ) := by ring
        rw [hsum]
        simp [hi]

-- Theorem 3: Cycle graphs C_n (n ≥ 3) are 2-regular Ramanujan

private def cycleGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj x y := (x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have hx := x.isLt
    rcases h with h1 | h1 <;>
    · by_cases hlt : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have heq : x.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at h1; omega⟩

private lemma cycleGraph_isKRegular (n : ℕ) (hn : 3 ≤ n) :
    IsKRegular (cycleGraph n hn) 2 := by
  let := Classical.decRel (cycleGraph n hn).Adj
  intro x
  have hx := x.isLt
  let xp : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let xm : Fin n := ⟨(x.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne : xp ≠ xm := by
    intro heq
    have hval : (x.val + 1) % n = (x.val + n - 1) % n := congrArg Fin.val heq
    by_cases h0 : x.val = 0
    · rw [h0] at hval
      simp only [Nat.zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval
      omega
    · have hsub : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 1 < n)] at hval
      by_cases hlt : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have htop : x.val + 1 = n := by omega
        rw [htop, Nat.mod_self] at hval; omega
  have hnbr : (cycleGraph n hn).neighborFinset x = {xp, xm} := by
    ext y
    have hy := y.isLt
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cycleGraph, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h1 | h2)
      · left; exact Fin.ext h1.symm
      · right
        apply Fin.ext
        by_cases hy1 : y.val + 1 < n
        · rw [Nat.mod_eq_of_lt hy1] at h2
          have hsub : x.val + n - 1 = y.val + n := by omega
          change y.val = (x.val + n - 1) % n
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        · have hytop : y.val + 1 = n := by omega
          rw [hytop, Nat.mod_self] at h2
          change y.val = (x.val + n - 1) % n
          rw [← h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
    · rintro (rfl | rfl)
      · left; rfl
      · right
        change ((x.val + n - 1) % n + 1) % n = x.val
        by_cases h0 : x.val = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        · have hsub : x.val + n - 1 = (x.val - 1) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 1 < n)]
          have : x.val - 1 + 1 = x.val := by omega
          rw [this, Nat.mod_eq_of_lt hx]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]

theorem cycle_graph_ramanujan :
    ∀ n : ℕ, 3 ≤ n → ∃ G : SimpleGraph (Fin n), IsRamanujan 2 G := by
  intro n hn
  have hreg : IsKRegular (cycleGraph n hn) 2 := cycleGraph_isKRegular n hn
  refine ⟨cycleGraph n hn, hreg, ?_⟩
  intro μ hμ _ _
  have hle : |μ| ≤ (2 : ℝ) := abs_eigenvalue_le_deg (cycleGraph n hn) hreg hμ
  have hsq : 2 * Real.sqrt (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  linarith

end OMA.S_mo_438200.Part3

/-!
# Part 4 of `mo-438200`: Paley Graphs `P_p` (`p ≡ 1 (mod 4)`) and Infinitude

We construct the Paley graph `P_p` on `Fin p` for every prime `p ≡ 1 (mod 4)`,
establish its `(p - 1) / 2`-regularity and strongly regular identity
`A^2 + A = ((p - 1) / 4) * (I + J)` via the quadratic character on `ZMod p`,
deduce the Ramanujan bound `|μ| ≤ 2 * √((p - 1) / 2 - 1)`, and prove that
infinitely many primes satisfy `p ≡ 1 (mod 4)`.
-/

namespace OMA.S_mo_438200.Part4

open OMA.S_mo_438200

private def finZModEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun x := (x.val : ZMod p)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv x := by
    ext
    exact ZMod.val_natCast_of_lt x.isLt
  right_inv a := ZMod.natCast_zmod_val a

private lemma fin_val_zmod_inj {p : ℕ} [NeZero p] {x y : Fin p}
    (h : (x.val : ZMod p) = (y.val : ZMod p)) : x = y :=
  (finZModEquiv p).injective h

private lemma fin_val_of_zmod {p : ℕ} [NeZero p] (a : ZMod p) :
    (((finZModEquiv p).symm a).val : ZMod p) = a :=
  (finZModEquiv p).apply_symm_apply a

private lemma isSquare_neg_one_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsSquare (-1 : ZMod p) := by
  have hne3 : p % 4 ≠ 3 := by omega
  exact ZMod.exists_sq_eq_neg_one_iff.mpr hne3

private lemma quadraticChar_sq_eq_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
  rcases quadraticChar_dichotomy ha with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

private lemma quadraticChar_neg_one_eq_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  rcases isSquare_neg_one_zmod p hp4 with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact neg_ne_zero.mpr one_ne_zero hr
  rw [hr, map_mul]
  exact quadraticChar_sq_eq_one hr_ne

private lemma quadraticChar_sum_zmod_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) = 0 := by
  have hp_ge5 : 5 ≤ p := by have := (Fact.out : Nat.Prime p).two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hsumZ : ∑ a : ZMod p, quadraticChar (ZMod p) a = 0 := quadraticChar_sum_zero hchar
  have hcast : (∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ)) =
      ((∑ a : ZMod p, quadraticChar (ZMod p) a : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hsumZ, Int.cast_zero]

private lemma quadraticChar_mul_one_sub_sum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ t : ZMod p, (quadraticChar (ZMod p) (t * (1 - t)) : ℝ) = -1 := by
  have hχ_neg1 : quadraticChar (ZMod p) (-1) = 1 := quadraticChar_neg_one_eq_one p hp4
  have hterm : ∀ t : ZMod p, t ≠ 0 →
      quadraticChar (ZMod p) (t * (1 - t)) = quadraticChar (ZMod p) (t⁻¹ - 1) := by
    intro t ht
    have heq : t * (1 - t) = (t * t) * (t⁻¹ - 1) := by
      field_simp [ht]
    rw [heq, map_mul, map_mul, quadraticChar_sq_eq_one ht, one_mul]
  have hsplit : ∑ t : ZMod p, (quadraticChar (ZMod p) (t * (1 - t)) : ℝ) =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) (t⁻¹ - 1) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : (quadraticChar (ZMod p) ((0 : ZMod p) * (1 - 0)) : ℝ) = 0 := by
      rw [zero_mul, MulChar.map_zero, Int.cast_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hterm t (Finset.ne_of_mem_erase ht)]
  rw [hsplit]
  have hbij : ∑ t ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) (t⁻¹ - 1) : ℝ) =
      ∑ u ∈ Finset.univ.erase (-1 : ZMod p), (quadraticChar (ZMod p) u : ℝ) := by
    refine Finset.sum_bij (fun t _ => t⁻¹ - 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hinv0 : t⁻¹ = 0 := by
        have := congrArg (· + (1 : ZMod p)) heq
        simpa using this
      exact Finset.ne_of_mem_erase ht (inv_eq_zero.mp hinv0)
    · intro t₁ _ t₂ _ heq
      have hinv : t₁⁻¹ = t₂⁻¹ := by
        have := congrArg (· + (1 : ZMod p)) heq
        simpa using this
      exact inv_injective hinv
    · intro u hu
      have hu1 : u + 1 ≠ 0 := by
        intro h0
        have : u = -1 := eq_neg_of_add_eq_zero_left h0
        exact Finset.ne_of_mem_erase hu this
      refine ⟨(u + 1)⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hu1, Finset.mem_univ _⟩, ?_⟩
      simp
    · intro _ _
      rfl
  rw [hbij]
  have hsum0 := quadraticChar_sum_zmod_zero p hp4
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-1 : ZMod p))] at hsum0
  rw [hχ_neg1, Int.cast_one] at hsum0
  linarith

private def paleyGraph (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : SimpleGraph (Fin p) where
  Adj x y := x ≠ y ∧ IsSquare ((x.val : ZMod p) - (y.val : ZMod p))
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    have heq : ((y.val : ZMod p) - (x.val : ZMod p)) =
        (-1 : ZMod p) * ((x.val : ZMod p) - (y.val : ZMod p)) := by ring
    rw [heq]
    exact (isSquare_neg_one_zmod p hp4).mul h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma paleyGraph_adjMatrix_eq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p hp4).Adj] (x y : Fin p) :
    (paleyGraph p hp4).adjMatrix ℝ x y =
      if x = y then 0 else (1 + (quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ)) / 2 := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [paleyGraph]
  · rw [if_neg hxy]
    have hdiff_ne : (x.val : ZMod p) - (y.val : ZMod p) ≠ 0 := by
      intro h0
      exact hxy (fin_val_zmod_inj (sub_eq_zero.mp h0))
    by_cases hsq : IsSquare ((x.val : ZMod p) - (y.val : ZMod p))
    · have hadj : (paleyGraph p hp4).Adj x y := ⟨hxy, hsq⟩
      have hχ1 : quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) = 1 := by
        rcases hsq with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hr; exact hdiff_ne hr
        rw [hr, map_mul]
        exact quadraticChar_sq_eq_one hr_ne
      rw [if_pos hadj, hχ1, Int.cast_one]
      norm_num
    · have hnotadj : ¬ (paleyGraph p hp4).Adj x y := fun h => hsq h.2
      have hχm1 : quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) = -1 := by
        simp [quadraticChar_apply, quadraticCharFun, hdiff_ne, hsq]
      rw [if_neg hnotadj, hχm1, Int.cast_neg, Int.cast_one]
      norm_num

private lemma paleyGraph_row_sum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p hp4).Adj] (x : Fin p) :
    ∑ y : Fin p, (paleyGraph p hp4).adjMatrix ℝ x y = ((p : ℝ) - 1) / 2 := by
  have hsum_er : ∑ y : Fin p, (paleyGraph p hp4).adjMatrix ℝ x y =
      ∑ y ∈ Finset.univ.erase x,
        (1 + (quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ)) / 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    rw [paleyGraph_adjMatrix_eq p hp4 x x, if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [paleyGraph_adjMatrix_eq p hp4 x y, if_neg (Ne.symm (Finset.ne_of_mem_erase hy))]
  rw [hsum_er, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hχsum : ∑ y ∈ Finset.univ.erase x,
      (quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ) = 0 := by
    have hbij : ∑ y ∈ Finset.univ.erase x,
        (quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ) =
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) a : ℝ) := by
      refine Finset.sum_bij (fun y _ => (x.val : ZMod p) - (y.val : ZMod p)) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        exact Finset.ne_of_mem_erase hy (fin_val_zmod_inj (sub_eq_zero.mp h0).symm)
      · intro y₁ _ y₂ _ heq
        exact fin_val_zmod_inj (by linear_combination -heq)
      · intro a ha
        let y : Fin p := (finZModEquiv p).symm ((x.val : ZMod p) - a)
        have hy_val : (y.val : ZMod p) = (x.val : ZMod p) - a :=
          fin_val_of_zmod ((x.val : ZMod p) - a)
        refine ⟨y, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hyx
          have : (x.val : ZMod p) - a = (x.val : ZMod p) := by rw [← hy_val, hyx]
          exact Finset.ne_of_mem_erase ha (by linear_combination -this)
        · rw [hy_val]; ring
      · intro _ _; rfl
    rw [hbij]
    have h0 := quadraticChar_sum_zmod_zero p hp4
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at h0
    rw [MulChar.map_zero, Int.cast_zero, zero_add] at h0
    exact h0
  rw [hχsum, add_zero]
  have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

private lemma paleyGraph_isKRegular (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsKRegular (paleyGraph p hp4) ((p - 1) / 2) := by
  let _ : DecidableRel (paleyGraph p hp4).Adj := Classical.decRel (paleyGraph p hp4).Adj
  intro x
  have hdegR : (((paleyGraph p hp4).degree x : ℕ) : ℝ) = (((p - 1) / 2 : ℕ) : ℝ) := by
    have h1 : ∑ y : Fin p, (paleyGraph p hp4).adjMatrix ℝ x y =
        (((paleyGraph p hp4).degree x : ℕ) : ℝ) := by
      simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
      congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [← h1, paleyGraph_row_sum p hp4 x]
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
    have hcast : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      have : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [hdiv]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_one] at this
      exact this
    linarith
  exact Nat.cast_injective hdegR

private lemma paleyGraph_srg_entry (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph p hp4).Adj] (x y : Fin p) :
    (∑ z : Fin p, (paleyGraph p hp4).adjMatrix ℝ x z * (paleyGraph p hp4).adjMatrix ℝ z y) +
        (paleyGraph p hp4).adjMatrix ℝ x y =
      (if x = y then ((p : ℝ) - 1) / 4 else 0) + ((p : ℝ) - 1) / 4 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, paleyGraph_adjMatrix_eq p hp4 x x, if_pos rfl, add_zero]
    have hsq : ∑ z : Fin p,
        (paleyGraph p hp4).adjMatrix ℝ x z * (paleyGraph p hp4).adjMatrix ℝ z x =
        ∑ z : Fin p, (paleyGraph p hp4).adjMatrix ℝ x z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      by_cases hadj : (paleyGraph p hp4).Adj x z
      · have hadj' : (paleyGraph p hp4).Adj z x := hadj.symm
        simp [hadj, hadj']
      · have hadj' : ¬ (paleyGraph p hp4).Adj z x := fun h => hadj h.symm
        simp [hadj, hadj']
    rw [hsq, paleyGraph_row_sum p hp4 x]
    ring
  · rw [if_neg hxy, zero_add]
    let S : Finset (Fin p) := (Finset.univ.erase x).erase y
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
    have hS_card : S.card = p - 2 := by
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      omega
    have h4sum : 4 * (∑ z : Fin p,
        (paleyGraph p hp4).adjMatrix ℝ x z * (paleyGraph p hp4).adjMatrix ℝ z y) =
        ∑ z ∈ S,
          (1 + (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ)) *
          (1 + (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      rw [paleyGraph_adjMatrix_eq p hp4 x x, if_pos rfl, zero_mul, zero_add]
      rw [← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem]
      rw [paleyGraph_adjMatrix_eq p hp4 y y, if_pos rfl, mul_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz
      have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
      rw [paleyGraph_adjMatrix_eq p hp4 x z, if_neg (Ne.symm hzx),
        paleyGraph_adjMatrix_eq p hp4 z y, if_neg hzy]
      ring
    have hexpand :
        ∑ z ∈ S,
          (1 + (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ)) *
          (1 + (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ)) =
        (∑ _z ∈ S, (1 : ℝ)) +
        (∑ z ∈ S, (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ)) +
        (∑ z ∈ S, (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ)) +
        (∑ z ∈ S,
          (quadraticChar (ZMod p) (((x.val : ZMod p) - (z.val : ZMod p)) *
            ((z.val : ZMod p) - (y.val : ZMod p))) : ℝ)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, Int.cast_mul]
      ring
    have hsum1 : ∑ _z ∈ S, (1 : ℝ) = (p : ℝ) - 2 := by
      rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
      have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      rw [Nat.cast_sub hp2, Nat.cast_ofNat]
    have hsum2 : ∑ z ∈ S, (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ) =
        -(quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ) := by
      have hall : ∑ z : Fin p, (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ) = 0 := by
        have hbij : ∑ z : Fin p, (quadraticChar (ZMod p) ((x.val : ZMod p) - (z.val : ZMod p)) : ℝ) =
            ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) := by
          refine Finset.sum_bij (fun z _ => (x.val : ZMod p) - (z.val : ZMod p))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro z₁ _ z₂ _ heq
            exact fin_val_zmod_inj (by linear_combination -heq)
          · intro a _
            refine ⟨(finZModEquiv p).symm ((x.val : ZMod p) - a), Finset.mem_univ _, ?_⟩
            rw [fin_val_of_zmod]
            ring
        rw [hbij]
        exact quadraticChar_sum_zmod_zero p hp4
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem] at hall
      rw [sub_self, MulChar.map_zero, Int.cast_zero, zero_add] at hall
      linarith
    have hsum3 : ∑ z ∈ S, (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ) =
        -(quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ) := by
      have hall : ∑ z : Fin p, (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ) = 0 := by
        have hbij : ∑ z : Fin p, (quadraticChar (ZMod p) ((z.val : ZMod p) - (y.val : ZMod p)) : ℝ) =
            ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) := by
          refine Finset.sum_bij (fun z _ => (z.val : ZMod p) - (y.val : ZMod p))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro z₁ _ z₂ _ heq
            exact fin_val_zmod_inj (by linear_combination heq)
          · intro a _
            refine ⟨(finZModEquiv p).symm (a + (y.val : ZMod p)), Finset.mem_univ _, ?_⟩
            rw [fin_val_of_zmod]
            ring
        rw [hbij]
        exact quadraticChar_sum_zmod_zero p hp4
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem] at hall
      rw [sub_self, MulChar.map_zero, Int.cast_zero, zero_add] at hall
      linarith
    have hsum4 : ∑ z ∈ S,
        (quadraticChar (ZMod p) (((x.val : ZMod p) - (z.val : ZMod p)) *
          ((z.val : ZMod p) - (y.val : ZMod p))) : ℝ) = -1 := by
      have hpad : ∑ z ∈ S,
          (quadraticChar (ZMod p) (((x.val : ZMod p) - (z.val : ZMod p)) *
            ((z.val : ZMod p) - (y.val : ZMod p))) : ℝ) =
          ∑ z : Fin p,
            (quadraticChar (ZMod p) (((x.val : ZMod p) - (z.val : ZMod p)) *
              ((z.val : ZMod p) - (y.val : ZMod p))) : ℝ) := by
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem]
        rw [sub_self, zero_mul, MulChar.map_zero, Int.cast_zero, zero_add]
        rw [sub_self, mul_zero, MulChar.map_zero, Int.cast_zero, zero_add]
      rw [hpad]
      let d : ZMod p := (x.val : ZMod p) - (y.val : ZMod p)
      have hd_ne : d ≠ 0 := by
        intro h0
        exact hxy (fin_val_zmod_inj (sub_eq_zero.mp h0))
      have hd_sq : quadraticChar (ZMod p) (d * d) = 1 := by
        rw [map_mul]
        exact quadraticChar_sq_eq_one hd_ne
      have hbij : ∑ z : Fin p,
          (quadraticChar (ZMod p) (((x.val : ZMod p) - (z.val : ZMod p)) *
            ((z.val : ZMod p) - (y.val : ZMod p))) : ℝ) =
          ∑ t : ZMod p, (quadraticChar (ZMod p) (t * (1 - t)) : ℝ) := by
        refine Finset.sum_bij (fun z _ => ((x.val : ZMod p) - (z.val : ZMod p)) * d⁻¹)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro z₁ _ z₂ _ heq
          have hsub : (x.val : ZMod p) - (z₁.val : ZMod p) = (x.val : ZMod p) - (z₂.val : ZMod p) := by
            have := congrArg (· * d) heq
            simpa [mul_assoc, inv_mul_cancel₀ hd_ne] using this
          exact fin_val_zmod_inj (by linear_combination -hsub)
        · intro t _
          refine ⟨(finZModEquiv p).symm ((x.val : ZMod p) - d * t), Finset.mem_univ _, ?_⟩
          rw [fin_val_of_zmod]
          have : (x.val : ZMod p) - ((x.val : ZMod p) - d * t) = t * d := by ring
          rw [this, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
        · intro z _
          have hident : ((x.val : ZMod p) - (z.val : ZMod p)) * ((z.val : ZMod p) - (y.val : ZMod p)) =
              (d * d) * ((((x.val : ZMod p) - (z.val : ZMod p)) * d⁻¹) *
                (1 - ((x.val : ZMod p) - (z.val : ZMod p)) * d⁻¹)) := by
            have hd_def : (z.val : ZMod p) - (y.val : ZMod p) = d - ((x.val : ZMod p) - (z.val : ZMod p)) := by
              simp only [d]; ring
            rw [hd_def]
            field_simp [hd_ne]
          rw [hident, map_mul, hd_sq, one_mul]
      rw [hbij]
      exact quadraticChar_mul_one_sub_sum p hp4
    rw [hexpand, hsum1, hsum2, hsum3, hsum4] at h4sum
    have hAxy : 4 * (paleyGraph p hp4).adjMatrix ℝ x y =
        2 + 2 * (quadraticChar (ZMod p) ((x.val : ZMod p) - (y.val : ZMod p)) : ℝ) := by
      rw [paleyGraph_adjMatrix_eq p hp4 x y, if_neg hxy]
      ring
    linarith

private lemma paleyGraph_isRamanujan (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsRamanujan ((p - 1) / 2) (paleyGraph p hp4) := by
  refine ⟨paleyGraph_isKRegular p hp4, ?_⟩
  intro μ hμ hμ_ne _
  let _ : DecidableRel (paleyGraph p hp4).Adj := Classical.decRel (paleyGraph p hp4).Adj
  rcases hμ with ⟨v, hv_ne, hAv⟩
  have hp_ge5 : 5 ≤ p := by have := (Fact.out : Nat.Prime p).two_le; omega
  have hk_cast : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [hdiv]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Fact.out : Nat.Prime p).one_le, Nat.cast_one] at h1
    linarith
  have hsum_v : ∑ j : Fin p, v j = 0 := by
    have h1 : ∑ i : Fin p, ((paleyGraph p hp4).adjMatrix ℝ).mulVec v i =
        (((p : ℝ) - 1) / 2) * ∑ j : Fin p, v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hswap : ∀ j : Fin p,
          ∑ i : Fin p, (paleyGraph p hp4).adjMatrix ℝ i j * v j =
            (((p : ℝ) - 1) / 2) * v j := by
        intro j
        rw [← Finset.sum_mul]
        have hsym : ∑ i : Fin p, (paleyGraph p hp4).adjMatrix ℝ i j =
            ∑ i : Fin p, (paleyGraph p hp4).adjMatrix ℝ j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [SimpleGraph.adjMatrix_apply]
          by_cases hadj : (paleyGraph p hp4).Adj i j
          · simp [hadj, hadj.symm]
          · have hadj' : ¬ (paleyGraph p hp4).Adj j i := fun h => hadj h.symm
            simp [hadj, hadj']
        rw [hsym, paleyGraph_row_sum p hp4 j]
      simp_rw [hswap]
      rw [← Finset.mul_sum]
    have h2 : ∑ i : Fin p, ((paleyGraph p hp4).adjMatrix ℝ).mulVec v i =
        μ * ∑ i : Fin p, v i := by
      rw [hAv]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hdiff : (μ - ((p : ℝ) - 1) / 2) * (∑ j : Fin p, v j) = 0 := by linarith
    have hne : μ - ((p : ℝ) - 1) / 2 ≠ 0 := by
      intro h0
      exact hμ_ne (by linarith)
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hex_i : ∃ i : Fin p, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hex_i with ⟨i, hvi⟩
  have hquad : (μ ^ 2 + μ) * v i = (((p : ℝ) - 1) / 4) * v i := by
    have hLHS : (((paleyGraph p hp4).adjMatrix ℝ).mulVec
        (((paleyGraph p hp4).adjMatrix ℝ).mulVec v) i) +
        (((paleyGraph p hp4).adjMatrix ℝ).mulVec v i) = (μ ^ 2 + μ) * v i := by
      rw [hAv, Matrix.mulVec_smul, hAv]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hRHS : (((paleyGraph p hp4).adjMatrix ℝ).mulVec
        (((paleyGraph p hp4).adjMatrix ℝ).mulVec v) i) +
        (((paleyGraph p hp4).adjMatrix ℝ).mulVec v i) = (((p : ℝ) - 1) / 4) * v i := by
      simp only [Matrix.mulVec, dotProduct]
      have hassoc : ∑ z : Fin p,
          (paleyGraph p hp4).adjMatrix ℝ i z *
            ∑ j : Fin p, (paleyGraph p hp4).adjMatrix ℝ z j * v j =
          ∑ j : Fin p,
            (∑ z : Fin p, (paleyGraph p hp4).adjMatrix ℝ i z *
              (paleyGraph p hp4).adjMatrix ℝ z j) * v j := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
      rw [hassoc, ← Finset.sum_add_distrib]
      have hcomb : ∑ j : Fin p,
          ((∑ z : Fin p, (paleyGraph p hp4).adjMatrix ℝ i z *
            (paleyGraph p hp4).adjMatrix ℝ z j) * v j +
            (paleyGraph p hp4).adjMatrix ℝ i j * v j) =
          ∑ j : Fin p,
            ((if i = j then ((p : ℝ) - 1) / 4 else 0) + ((p : ℝ) - 1) / 4) * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_mul, paleyGraph_srg_entry p hp4 i j]
      rw [hcomb]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v, mul_zero, add_zero]
      simp [Finset.sum_ite_eq]
    rw [← hLHS, hRHS]
  have hμ_eq : (2 * μ + 1) ^ 2 = (p : ℝ) := by
    have h0 : (μ ^ 2 + μ - ((p : ℝ) - 1) / 4) * v i = 0 := by linarith
    have h1 : μ ^ 2 + μ - ((p : ℝ) - 1) / 4 = 0 := (mul_eq_zero.mp h0).resolve_right hvi
    linarith
  have habs_2μ1 : |2 * μ + 1| = Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, hμ_eq]
  have habs_μ : 2 * |μ| ≤ Real.sqrt (p : ℝ) + 1 := by
    have htri : |2 * μ| ≤ |2 * μ + 1| + |(-1 : ℝ)| := by
      have : 2 * μ = (2 * μ + 1) + (-1) := by ring
      calc |2 * μ| = |(2 * μ + 1) + (-1)| := congrArg abs this
        _ ≤ |2 * μ + 1| + |(-1 : ℝ)| := abs_add_le _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs_2μ1] at htri
    norm_num at htri
    linarith
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge5
  have hsqrt_le : Real.sqrt (p : ℝ) + 1 ≤ 4 * Real.sqrt ((((p - 1) / 2 : ℕ) : ℝ) - 1) := by
    rw [hk_cast]
    have hnn1 : 0 ≤ Real.sqrt (p : ℝ) + 1 := by positivity
    have hnn2 : 0 ≤ 4 * Real.sqrt (((p : ℝ) - 1) / 2 - 1) := by positivity
    have hsq_le : (Real.sqrt (p : ℝ) + 1) ^ 2 ≤ (4 * Real.sqrt (((p : ℝ) - 1) / 2 - 1)) ^ 2 := by
      have hp0 : 0 ≤ (p : ℝ) := by linarith
      have harg0 : 0 ≤ ((p : ℝ) - 1) / 2 - 1 := by linarith
      rw [mul_pow, Real.sq_sqrt harg0]
      have hLHS_sq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
        nlinarith [Real.sq_sqrt hp0]
      rw [hLHS_sq]
      have h2sqrt : 2 * Real.sqrt (p : ℝ) ≤ 7 * (p : ℝ) - 25 := by
        have hpos_rhs : 0 ≤ 7 * (p : ℝ) - 25 := by linarith
        have hsq2 : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (7 * (p : ℝ) - 25) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hp0]
          nlinarith
        nlinarith [sq_nonneg (2 * Real.sqrt (p : ℝ) - (7 * (p : ℝ) - 25)),
          Real.sqrt_nonneg (p : ℝ)]
      linarith
    nlinarith
  linarith

private lemma exists_prime_ge_mod_four_eq_one (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p % 4 = 1 := by
  let M : ℕ := (2 * N.factorial) ^ 2 + 1
  have hfac_pos : 1 ≤ N.factorial := Nat.factorial_pos N
  have hM_ge5 : 5 ≤ M := by
    have h2 : 2 ≤ 2 * N.factorial := by omega
    have h4 : 4 ≤ (2 * N.factorial) ^ 2 := by nlinarith
    omega
  let p : ℕ := M.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  have hN_le : N ≤ p := by
    by_contra hlt
    push Not at hlt
    have hdvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp_prime.pos (by omega)
    have hdvd_sq : p ∣ (2 * N.factorial) ^ 2 :=
      dvd_pow (dvd_mul_of_dvd_right hdvd_fac 2) (by decide)
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_sq).mp hp_dvd
    exact hp_prime.not_dvd_one hdvd_one
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have hM_odd : M % 2 = 1 := by
      simp only [M, pow_two, mul_assoc]
      omega
    have hM_even : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_ne2
    · exact hodd
  have hp_ne3 : p % 4 ≠ 3 := by
    have : Fact p.Prime := ⟨hp_prime⟩
    apply ZMod.exists_sq_eq_neg_one_iff.mp
    refine ⟨((2 * N.factorial : ℕ) : ZMod p), ?_⟩
    have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
    have hcast : (((2 * N.factorial : ℕ) : ZMod p) ^ 2 + 1) = (M : ZMod p) := by
      simp only [M]
      push_cast
      rfl
    rw [hM0, sq] at hcast
    exact (eq_neg_of_add_eq_zero_left hcast).symm
  have hp4 : p % 4 = 1 := by omega
  exact ⟨p, hN_le, hp_prime, hp4⟩

theorem paley_ramanujan_family :
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
      ∃ G : SimpleGraph (Fin p), IsRamanujan ((p - 1) / 2) G) ∧
    (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p % 4 = 1) :=
  ⟨fun p hp hp4 => by
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨paleyGraph p hp4, paleyGraph_isRamanujan p hp4⟩,
   exists_prime_ge_mod_four_eq_one⟩

end OMA.S_mo_438200.Part4

/-!
# Part 5: Projective Plane Incidence (Levi) Graphs `PG(2, p)`

For every prime `p`, we construct the bipartite incidence (Levi) graph of the Desarguesian
projective plane `PG(2, p)` on `2 * (p ^ 2 + p + 1)` vertices. It is `(p + 1)`-regular,
has `-((p + 1 : ℕ) : ℝ)` as an eigenvalue, and satisfies the incidence equation
`B B^T = p I + J`, forcing every non-trivial eigenvalue `μ` to satisfy `μ ^ 2 = p`, hence
`|μ| = √p ≤ 2 √p = 2 √((p + 1) - 1)`.
-/

namespace OMA.S_mo_438200.Part5

open OMA.S_mo_438200

/-! ### Canonical homogeneous coordinates for `PG(2, p)` -/

private def pgCoord (p : ℕ) (i : Fin (p ^ 2 + p + 1)) : ZMod p × ZMod p × ZMod p :=
  if i.val < p ^ 2 then
    (1, ((i.val / p : ℕ) : ZMod p), ((i.val % p : ℕ) : ZMod p))
  else if i.val < p ^ 2 + p then
    (0, 1, ((i.val - p ^ 2 : ℕ) : ZMod p))
  else
    (0, 0, 1)

private def pgDot {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) : ZMod p :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def pgInc (p : ℕ) (i j : Fin (p ^ 2 + p + 1)) : Prop :=
  pgDot (pgCoord p i) (pgCoord p j) = 0

private lemma pgDot_comm {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) :
    pgDot u v = pgDot v u := by
  simp only [pgDot, mul_comm]

private lemma pgInc_symm (p : ℕ) (i j : Fin (p ^ 2 + p + 1)) :
    pgInc p i j ↔ pgInc p j i := by
  simp only [pgInc, pgDot_comm]

private lemma pgDot_smul_right {p : ℕ} (c x y z : ZMod p) (u : ZMod p × ZMod p × ZMod p) :
    pgDot u (c * x, c * y, c * z) = c * pgDot u (x, y, z) := by
  simp only [pgDot, mul_add]
  have h1 : u.1 * (c * x) = c * (u.1 * x) := by rw [mul_left_comm]
  have h2 : u.2.1 * (c * y) = c * (u.2.1 * y) := by rw [mul_left_comm]
  have h3 : u.2.2 * (c * z) = c * (u.2.2 * z) := by rw [mul_left_comm]
  rw [h1, h2, h3]

private lemma pgCoord_ne_zero (p : ℕ) [Fact p.Prime] (i : Fin (p ^ 2 + p + 1)) :
    pgCoord p i ≠ (0, 0, 0) := by
  unfold pgCoord
  split_ifs
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)
  · intro h
    exact one_ne_zero (congrArg (fun q => q.2.1) h)
  · intro h
    exact one_ne_zero (congrArg (fun q => q.2.2) h)

private lemma mul_add_lt_sq {p a b : ℕ} (ha : a < p) (hb : b < p) :
    a * p + b < p ^ 2 := by
  have h1 : a * p + b < a * p + p := Nat.add_lt_add_left hb (a * p)
  have h2 : a * p + p = (a + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (a + 1) * p ≤ p * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt ha)
  rw [sq]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

private def pgNorm (p : ℕ) [Fact p.Prime] (x y z : ZMod p) : Fin (p ^ 2 + p + 1) :=
  if x ≠ 0 then
    ⟨(y / x).val * p + (z / x).val,
      Nat.lt_trans (mul_add_lt_sq (ZMod.val_lt _) (ZMod.val_lt _)) (by omega)⟩
  else if y ≠ 0 then
    ⟨p ^ 2 + (z / y).val,
      Nat.lt_trans (Nat.add_lt_add_left (ZMod.val_lt _) (p ^ 2)) (by omega)⟩
  else
    ⟨p ^ 2 + p, by omega⟩

private lemma pgCoord_pgNorm (p : ℕ) [Fact p.Prime] (x y z : ZMod p)
    (hne : (x, y, z) ≠ (0, 0, 0)) :
    ∃ c : ZMod p, c ≠ 0 ∧ pgCoord p (pgNorm p x y z) = (c * x, c * y, c * z) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold pgNorm
  by_cases hx : x ≠ 0
  · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    rw [if_pos hx]
    set a := (y / x).val
    set b := (z / x).val
    have ha : a < p := ZMod.val_lt _
    have hb : b < p := ZMod.val_lt _
    have hlt : a * p + b < p ^ 2 := mul_add_lt_sq ha hb
    unfold pgCoord
    rw [if_pos hlt]
    have hdiv : (a * p + b) / p = a := by
      rw [mul_comm a p, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (a * p + b) % p = b := by
      rw [mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hdiv, hmod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, inv_mul_cancel₀ hx]
    simp only [div_eq_inv_mul]
  · rw [if_neg hx]
    have hx0 : x = 0 := not_not.mp hx
    by_cases hy : y ≠ 0
    · refine ⟨y⁻¹, inv_ne_zero hy, ?_⟩
      rw [if_pos hy]
      set b := (z / y).val
      have hb : b < p := ZMod.val_lt _
      unfold pgCoord
      have hge : ¬ (p ^ 2 + b < p ^ 2) := by omega
      have hlt : p ^ 2 + b < p ^ 2 + p := Nat.add_lt_add_left hb (p ^ 2)
      rw [if_neg hge, if_pos hlt, Nat.add_sub_cancel_left, ZMod.natCast_zmod_val,
        hx0, mul_zero, inv_mul_cancel₀ hy]
      simp only [div_eq_inv_mul]
    · rw [if_neg hy]
      have hy0 : y = 0 := not_not.mp hy
      have hz : z ≠ 0 := by
        intro hz0
        exact hne (by rw [hx0, hy0, hz0])
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      unfold pgCoord
      have h1 : ¬ (p ^ 2 + p < p ^ 2) := by omega
      have h2 : ¬ (p ^ 2 + p < p ^ 2 + p) := Nat.lt_irrefl _
      rw [if_neg h1, if_neg h2, hx0, hy0, mul_zero, inv_mul_cancel₀ hz]

private lemma pgNorm_smul_pgCoord (p : ℕ) [Fact p.Prime] (i : Fin (p ^ 2 + p + 1))
    (c : ZMod p) (hc : c ≠ 0) :
    pgNorm p (c * (pgCoord p i).1) (c * (pgCoord p i).2.1) (c * (pgCoord p i).2.2) = i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  apply Fin.ext
  unfold pgCoord pgNorm
  by_cases h1 : i.val < p ^ 2
  · rw [if_pos h1]
    simp only [mul_one]
    rw [if_pos hc]
    have hdiv_lt : i.val / p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← sq]; exact h1)
    have hmod_lt : i.val % p < p := Nat.mod_lt i.val hp
    simp only [mul_div_cancel_left₀ _ hc, ZMod.val_natCast_of_lt hdiv_lt,
      ZMod.val_natCast_of_lt hmod_lt]
    rw [mul_comm (i.val / p) p, Nat.div_add_mod]
  · rw [if_neg h1]
    by_cases h2 : i.val < p ^ 2 + p
    · rw [if_pos h2]
      simp only [mul_zero, mul_one]
      rw [if_neg (not_not.mpr rfl), if_pos hc]
      have hsub_lt : i.val - p ^ 2 < p := by omega
      simp only [mul_div_cancel_left₀ _ hc, ZMod.val_natCast_of_lt hsub_lt]
      omega
    · rw [if_neg h2]
      simp only [mul_zero]
      rw [if_neg (not_not.mpr rfl), if_neg (not_not.mpr rfl)]
      have hi : i.val < p ^ 2 + p + 1 := i.isLt
      dsimp only
      omega

private lemma pgCoord_proportional_eq (p : ℕ) [Fact p.Prime]
    {i₁ i₂ : Fin (p ^ 2 + p + 1)} {c : ZMod p} (hc : c ≠ 0)
    (h : pgCoord p i₂ = (c * (pgCoord p i₁).1, c * (pgCoord p i₁).2.1, c * (pgCoord p i₁).2.2)) :
    i₁ = i₂ := by
  have h1 := pgNorm_smul_pgCoord p i₁ c hc
  have h2 := pgNorm_smul_pgCoord p i₂ 1 one_ne_zero
  simp only [one_mul] at h2
  rw [← h1, ← h2]
  have hf1 : (pgCoord p i₂).1 = c * (pgCoord p i₁).1 := congrArg Prod.fst h
  have hf2 : (pgCoord p i₂).2.1 = c * (pgCoord p i₁).2.1 := congrArg (fun q => q.2.1) h
  have hf3 : (pgCoord p i₂).2.2 = c * (pgCoord p i₁).2.2 := congrArg (fun q => q.2.2) h
  rw [hf1, hf2, hf3]

/-! ### Projective plane axioms: unique common neighbor (`λ = 1`) and degree `p + 1` -/

private lemma cross_ne_zero_of_ne (p : ℕ) [Fact p.Prime] {i₁ i₂ : Fin (p ^ 2 + p + 1)}
    (hne : i₁ ≠ i₂) :
    ((pgCoord p i₁).2.1 * (pgCoord p i₂).2.2 - (pgCoord p i₁).2.2 * (pgCoord p i₂).2.1,
     (pgCoord p i₁).2.2 * (pgCoord p i₂).1 - (pgCoord p i₁).1 * (pgCoord p i₂).2.2,
     (pgCoord p i₁).1 * (pgCoord p i₂).2.1 - (pgCoord p i₁).2.1 * (pgCoord p i₂).1) ≠
      (0, 0, 0) := by
  intro h
  set u := pgCoord p i₁
  set v := pgCoord p i₂
  have h1 : u.2.1 * v.2.2 = u.2.2 * v.2.1 := sub_eq_zero.mp (congrArg Prod.fst h)
  have h2 : u.2.2 * v.1 = u.1 * v.2.2 := sub_eq_zero.mp (congrArg (fun q => q.2.1) h)
  have h3 : u.1 * v.2.1 = u.2.1 * v.1 := sub_eq_zero.mp (congrArg (fun q => q.2.2) h)
  have hu : u ≠ (0, 0, 0) := pgCoord_ne_zero p i₁
  have hv : v ≠ (0, 0, 0) := pgCoord_ne_zero p i₂
  by_cases hu1 : u.1 ≠ 0
  · have hv1 : v.1 ≠ 0 := by
      intro hv10
      have hv20 : v.2.1 = 0 := by
        have : u.1 * v.2.1 = 0 := by rw [h3, hv10, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hu1
      have hv30 : v.2.2 = 0 := by
        have : u.1 * v.2.2 = 0 := by rw [← h2, hv10, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hu1
      exact hv (Prod.ext hv10 (Prod.ext hv20 hv30))
    have hc : v.1 / u.1 ≠ 0 := div_ne_zero hv1 hu1
    apply hne
    refine pgCoord_proportional_eq p hc (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; rw [div_mul_cancel₀ _ hu1]
    · dsimp only; rw [div_mul_eq_mul_div, mul_comm v.1 u.2.1, ← h3, mul_div_cancel_left₀ _ hu1]
    · dsimp only; rw [div_mul_eq_mul_div, mul_comm v.1 u.2.2, h2, mul_div_cancel_left₀ _ hu1]
  · have hu10 : u.1 = 0 := not_not.mp hu1
    by_cases hu2 : u.2.1 ≠ 0
    · have hv10 : v.1 = 0 := by
        have : u.2.1 * v.1 = 0 := by rw [← h3, hu10, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu2
      have hv2 : v.2.1 ≠ 0 := by
        intro hv20
        have hv30 : v.2.2 = 0 := by
          have : u.2.1 * v.2.2 = 0 := by rw [h1, hv20, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hu2
        exact hv (Prod.ext hv10 (Prod.ext hv20 hv30))
      have hc : v.2.1 / u.2.1 ≠ 0 := div_ne_zero hv2 hu2
      apply hne
      refine pgCoord_proportional_eq p hc (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; rw [hu10, mul_zero, hv10]
      · dsimp only; rw [div_mul_cancel₀ _ hu2]
      · dsimp only; rw [div_mul_eq_mul_div, mul_comm v.2.1 u.2.2, ← h1, mul_div_cancel_left₀ _ hu2]
    · have hu20 : u.2.1 = 0 := not_not.mp hu2
      have hu3 : u.2.2 ≠ 0 := by
        intro hu30
        exact hu (Prod.ext hu10 (Prod.ext hu20 hu30))
      have hv10 : v.1 = 0 := by
        have : u.2.2 * v.1 = 0 := by rw [h2, hu10, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu3
      have hv20 : v.2.1 = 0 := by
        have : u.2.2 * v.2.1 = 0 := by rw [← h1, hu20, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu3
      have hv3 : v.2.2 ≠ 0 := by
        intro hv30
        exact hv (Prod.ext hv10 (Prod.ext hv20 hv30))
      have hc : v.2.2 / u.2.2 ≠ 0 := div_ne_zero hv3 hu3
      apply hne
      refine pgCoord_proportional_eq p hc (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; rw [hu10, mul_zero, hv10]
      · dsimp only; rw [hu20, mul_zero, hv20]
      · dsimp only; rw [div_mul_cancel₀ _ hu3]

private lemma sub_sub_eq_add_sub_rev {R : Type*} [AddCommGroup R] (x y z : R) :
    x - (y - z) = x + (z - y) := by
  rw [← neg_sub z y, sub_neg_eq_add]

private lemma cyclic_sub_sum {R : Type*} [AddCommGroup R] (A B C : R) :
    (A - B) + (C - A) + (B - C) = 0 := by
  rw [add_comm (A - B) (C - A), add_assoc, sub_add_sub_cancel, sub_add_sub_cancel, sub_self]

private lemma pgDot_cross_left {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) :
    pgDot u (u.2.1 * v.2.2 - u.2.2 * v.2.1,
             u.2.2 * v.1 - u.1 * v.2.2,
             u.1 * v.2.1 - u.2.1 * v.1) = 0 := by
  simp only [pgDot, mul_sub]
  have h1 : u.1 * (u.2.1 * v.2.2) = u.2.1 * (u.1 * v.2.2) := by rw [mul_left_comm]
  have h2 : u.1 * (u.2.2 * v.2.1) = u.2.2 * (u.1 * v.2.1) := by rw [mul_left_comm]
  have h3 : u.2.1 * (u.2.2 * v.1) = u.2.2 * (u.2.1 * v.1) := by rw [mul_left_comm]
  rw [h1, h2, h3]
  exact cyclic_sub_sum _ _ _

private lemma pgDot_cross_right {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) :
    pgDot v (u.2.1 * v.2.2 - u.2.2 * v.2.1,
             u.2.2 * v.1 - u.1 * v.2.2,
             u.1 * v.2.1 - u.2.1 * v.1) = 0 := by
  simp only [pgDot, mul_sub]
  have h1 : v.1 * (u.2.1 * v.2.2) = v.2.2 * (u.2.1 * v.1) := by
    rw [← mul_assoc, mul_comm v.1 u.2.1, mul_assoc, mul_comm v.1 v.2.2, ← mul_assoc,
      mul_comm u.2.1 v.2.2, mul_assoc]
  have h2 : v.1 * (u.2.2 * v.2.1) = v.2.1 * (u.2.2 * v.1) := by
    rw [← mul_assoc, mul_comm v.1 u.2.2, mul_assoc, mul_comm v.1 v.2.1, ← mul_assoc,
      mul_comm u.2.2 v.2.1, mul_assoc]
  have h3 : v.2.1 * (u.1 * v.2.2) = v.2.2 * (u.1 * v.2.1) := by
    rw [← mul_assoc, mul_comm v.2.1 u.1, mul_assoc, mul_comm v.2.1 v.2.2, ← mul_assoc,
      mul_comm u.1 v.2.2, mul_assoc]
  rw [h1, h2, h3]
  have hswap := cyclic_sub_sum (v.2.2 * (u.2.1 * v.1)) (v.2.1 * (u.2.2 * v.1))
    (v.2.2 * (u.1 * v.2.1))
  rw [add_right_comm] at hswap
  have : v.2.2 * (u.2.1 * v.1) - v.2.1 * (u.2.2 * v.1) +
      (v.2.1 * (u.2.2 * v.1) - v.2.2 * (u.1 * v.2.1)) +
      (v.2.2 * (u.1 * v.2.1) - v.2.2 * (u.2.1 * v.1)) = 0 := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
  exact this

private lemma orth_proportional_cross {p : ℕ} [Fact p.Prime]
    (u v x : ZMod p × ZMod p × ZMod p)
    (hux : pgDot u x = 0) (hvx : pgDot v x = 0) :
    let w := (u.2.1 * v.2.2 - u.2.2 * v.2.1,
              u.2.2 * v.1 - u.1 * v.2.2,
              u.1 * v.2.1 - u.2.1 * v.1)
    x.1 * w.2.1 = x.2.1 * w.1 ∧ x.1 * w.2.2 = x.2.2 * w.1 ∧ x.2.1 * w.2.2 = x.2.2 * w.2.1 := by
  intro w
  have hu : u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2 = 0 := hux
  have hv : v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2 = 0 := hvx
  refine ⟨?_, ?_, ?_⟩
  · have hstep : u.2.2 * (v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2) -
        v.2.2 * (u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2) = 0 := by
      rw [hv, hu, mul_zero, mul_zero, sub_self]
    apply sub_eq_zero.mp
    rw [← hstep]
    simp only [w, mul_sub, mul_add]
    have e1 : x.1 * (u.2.2 * v.1) = u.2.2 * (v.1 * x.1) := by rw [mul_comm x.1, mul_assoc]
    have e2 : x.1 * (u.1 * v.2.2) = v.2.2 * (u.1 * x.1) := by
      rw [mul_comm u.1 v.2.2, ← mul_assoc, mul_comm x.1 v.2.2, mul_assoc, mul_comm x.1 u.1]
    have e3 : x.2.1 * (u.2.1 * v.2.2) = v.2.2 * (u.2.1 * x.2.1) := by
      rw [mul_comm u.2.1 v.2.2, ← mul_assoc, mul_comm x.2.1 v.2.2, mul_assoc, mul_comm x.2.1 u.2.1]
    have e4 : x.2.1 * (u.2.2 * v.2.1) = u.2.2 * (v.2.1 * x.2.1) := by
      rw [mul_comm x.2.1, mul_assoc]
    have e5 : u.2.2 * (v.2.2 * x.2.2) = v.2.2 * (u.2.2 * x.2.2) := by rw [mul_left_comm]
    rw [e1, e2, e3, e4, e5]
    rw [add_sub_add_right_eq_sub, add_sub_add_comm]
    exact sub_sub_eq_add_sub_rev _ _ _
  · have hstep : v.2.1 * (u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2) -
        u.2.1 * (v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2) = 0 := by
      rw [hu, hv, mul_zero, mul_zero, sub_self]
    apply sub_eq_zero.mp
    rw [← hstep]
    simp only [w, mul_sub, mul_add]
    have e1 : x.1 * (u.1 * v.2.1) = v.2.1 * (u.1 * x.1) := by
      rw [mul_comm u.1 v.2.1, ← mul_assoc, mul_comm x.1 v.2.1, mul_assoc, mul_comm x.1 u.1]
    have e2 : x.1 * (u.2.1 * v.1) = u.2.1 * (v.1 * x.1) := by rw [mul_comm x.1, mul_assoc]
    have e3 : x.2.2 * (u.2.1 * v.2.2) = u.2.1 * (v.2.2 * x.2.2) := by
      rw [mul_comm x.2.2, mul_assoc]
    have e4 : x.2.2 * (u.2.2 * v.2.1) = v.2.1 * (u.2.2 * x.2.2) := by
      rw [mul_comm u.2.2 v.2.1, ← mul_assoc, mul_comm x.2.2 v.2.1, mul_assoc, mul_comm x.2.2 u.2.2]
    have e5 : v.2.1 * (u.2.1 * x.2.1) = u.2.1 * (v.2.1 * x.2.1) := by rw [mul_left_comm]
    rw [e1, e2, e3, e4, e5]
    rw [add_right_comm (v.2.1 * (u.1 * x.1)), add_right_comm (u.2.1 * (v.1 * x.1)),
      add_sub_add_right_eq_sub, add_sub_add_comm]
    exact sub_sub_eq_add_sub_rev _ _ _
  · have hstep : u.1 * (v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2) -
        v.1 * (u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2) = 0 := by
      rw [hv, hu, mul_zero, mul_zero, sub_self]
    apply sub_eq_zero.mp
    rw [← hstep]
    simp only [w, mul_sub, mul_add]
    have e1 : x.2.1 * (u.1 * v.2.1) = u.1 * (v.2.1 * x.2.1) := by
      rw [mul_comm x.2.1, mul_assoc]
    have e2 : x.2.1 * (u.2.1 * v.1) = v.1 * (u.2.1 * x.2.1) := by
      rw [mul_comm u.2.1 v.1, ← mul_assoc, mul_comm x.2.1 v.1, mul_assoc, mul_comm x.2.1 u.2.1]
    have e3 : x.2.2 * (u.2.2 * v.1) = v.1 * (u.2.2 * x.2.2) := by
      rw [mul_comm u.2.2 v.1, ← mul_assoc, mul_comm x.2.2 v.1, mul_assoc, mul_comm x.2.2 u.2.2]
    have e4 : x.2.2 * (u.1 * v.2.2) = u.1 * (v.2.2 * x.2.2) := by
      rw [mul_comm x.2.2, mul_assoc]
    have e5 : u.1 * (v.1 * x.1) = v.1 * (u.1 * x.1) := by rw [mul_left_comm]
    rw [e1, e2, e3, e4, e5]
    rw [add_assoc (v.1 * (u.1 * x.1)), add_assoc (v.1 * (u.1 * x.1)),
      add_sub_add_left_eq_sub, add_sub_add_comm]
    exact sub_sub_eq_add_sub_rev _ _ _

private lemma existsUnique_common_inc (p : ℕ) [Fact p.Prime] {i₁ i₂ : Fin (p ^ 2 + p + 1)}
    (hne : i₁ ≠ i₂) :
    ∃! j : Fin (p ^ 2 + p + 1), pgInc p i₁ j ∧ pgInc p i₂ j := by
  set u := pgCoord p i₁
  set v := pgCoord p i₂
  set w := (u.2.1 * v.2.2 - u.2.2 * v.2.1,
            u.2.2 * v.1 - u.1 * v.2.2,
            u.1 * v.2.1 - u.2.1 * v.1)
  have hw : w ≠ (0, 0, 0) := cross_ne_zero_of_ne p hne
  let j₀ := pgNorm p w.1 w.2.1 w.2.2
  rcases pgCoord_pgNorm p w.1 w.2.1 w.2.2 hw with ⟨c₀, hc₀, hj₀⟩
  refine ⟨j₀, ⟨?_, ?_⟩, ?_⟩
  · unfold pgInc
    rw [hj₀, pgDot_smul_right, pgDot_cross_left, mul_zero]
  · unfold pgInc
    rw [hj₀, pgDot_smul_right, pgDot_cross_right, mul_zero]
  · intro j ⟨h1, h2⟩
    set x := pgCoord p j
    have hx : x ≠ (0, 0, 0) := pgCoord_ne_zero p j
    have ⟨p12, p13, p23⟩ : x.1 * w.2.1 = x.2.1 * w.1 ∧ x.1 * w.2.2 = x.2.2 * w.1 ∧ x.2.1 * w.2.2 = x.2.2 * w.2.1 := orth_proportional_cross u v x h1 h2
    have hprop : ∃ d : ZMod p, d ≠ 0 ∧ x = (d * w.1, d * w.2.1, d * w.2.2) := by
      by_cases hw1 : w.1 ≠ 0
      · have hx1 : x.1 ≠ 0 := by
          intro hx10
          have hx20 : x.2.1 = 0 := by
            have : x.2.1 * w.1 = 0 := by rw [← p12, hx10, zero_mul]
            exact (mul_eq_zero.mp this).resolve_right hw1
          have hx30 : x.2.2 = 0 := by
            have : x.2.2 * w.1 = 0 := by rw [← p13, hx10, zero_mul]
            exact (mul_eq_zero.mp this).resolve_right hw1
          exact hx (Prod.ext hx10 (Prod.ext hx20 hx30))
        refine ⟨x.1 / w.1, div_ne_zero hx1 hw1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · dsimp only; rw [div_mul_cancel₀ _ hw1]
        · dsimp only; rw [div_mul_eq_mul_div, p12, mul_div_cancel_right₀ _ hw1]
        · dsimp only; rw [div_mul_eq_mul_div, p13, mul_div_cancel_right₀ _ hw1]
      · have hw10 : w.1 = 0 := not_not.mp hw1
        by_cases hw2 : w.2.1 ≠ 0
        · have hx10 : x.1 = 0 := by
            have : x.1 * w.2.1 = 0 := by rw [p12, hw10, mul_zero]
            exact (mul_eq_zero.mp this).resolve_right hw2
          have hx2 : x.2.1 ≠ 0 := by
            intro hx20
            have hx30 : x.2.2 = 0 := by
              have : x.2.2 * w.2.1 = 0 := by rw [← p23, hx20, zero_mul]
              exact (mul_eq_zero.mp this).resolve_right hw2
            exact hx (Prod.ext hx10 (Prod.ext hx20 hx30))
          refine ⟨x.2.1 / w.2.1, div_ne_zero hx2 hw2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · dsimp only; rw [hw10, mul_zero, hx10]
          · dsimp only; rw [div_mul_cancel₀ _ hw2]
          · dsimp only; rw [div_mul_eq_mul_div, p23, mul_div_cancel_right₀ _ hw2]
        · have hw20 : w.2.1 = 0 := not_not.mp hw2
          have hw3 : w.2.2 ≠ 0 := by
            intro hw30
            exact hw (Prod.ext hw10 (Prod.ext hw20 hw30))
          have hx10 : x.1 = 0 := by
            have : x.1 * w.2.2 = 0 := by rw [p13, hw10, mul_zero]
            exact (mul_eq_zero.mp this).resolve_right hw3
          have hx20 : x.2.1 = 0 := by
            have : x.2.1 * w.2.2 = 0 := by rw [p23, hw20, mul_zero]
            exact (mul_eq_zero.mp this).resolve_right hw3
          have hx3 : x.2.2 ≠ 0 := by
            intro hx30
            exact hx (Prod.ext hx10 (Prod.ext hx20 hx30))
          refine ⟨x.2.2 / w.2.2, div_ne_zero hx3 hw3, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · dsimp only; rw [hw10, mul_zero, hx10]
          · dsimp only; rw [hw20, mul_zero, hx20]
          · dsimp only; rw [div_mul_cancel₀ _ hw3]
    rcases hprop with ⟨d, hd, hxw⟩
    have hscale : pgCoord p j =
        ((d * c₀⁻¹) * (pgCoord p j₀).1,
         (d * c₀⁻¹) * (pgCoord p j₀).2.1,
         (d * c₀⁻¹) * (pgCoord p j₀).2.2) := by
      rw [hj₀]
      simp only [mul_assoc, inv_mul_cancel_left₀ hc₀]
      exact hxw
    exact (pgCoord_proportional_eq p (mul_ne_zero hd (inv_ne_zero hc₀)) hscale).symm

private lemma card_inc_eq (p : ℕ) [Fact p.Prime] (i : Fin (p ^ 2 + p + 1)) :
    letI := Classical.decPred (pgInc p i)
    (Finset.univ.filter (pgInc p i)).card = p + 1 := by
  classical
  have hcard : (Finset.univ : Finset (Fin (p + 1))).card = p + 1 := Fintype.card_fin (p + 1)
  rw [← hcard]
  by_cases h1 : i.val < p ^ 2
  · set a : ZMod p := ((i.val / p : ℕ) : ZMod p)
    set b : ZMod p := ((i.val % p : ℕ) : ZMod p)
    have hci : pgCoord p i = (1, a, b) := by unfold pgCoord; rw [if_pos h1]
    let f : Fin (p + 1) → Fin (p ^ 2 + p + 1) := fun t =>
      if t.val < p then pgNorm p (-(a + b * (t.val : ZMod p))) 1 (t.val : ZMod p)
      else pgNorm p (-b) 0 1
    refine (Finset.card_bij (fun t _ => f t) ?_ ?_ ?_).symm
    · intro t _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold pgInc
      rw [hci]
      dsimp only [f]
      split_ifs
      · rcases pgCoord_pgNorm p (-(a + b * (t.val : ZMod p))) 1 (t.val : ZMod p)
            (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c, _, hc⟩
        rw [hc, pgDot_smul_right]
        simp only [pgDot, one_mul, mul_one]; rw [add_assoc (-(a + b * (t.val : ZMod p))), neg_add_cancel, mul_zero]
      · rcases pgCoord_pgNorm p (-b) 0 1
            (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c, _, hc⟩
        rw [hc, pgDot_smul_right]
        simp only [pgDot, one_mul, mul_zero, add_zero, mul_one, neg_add_cancel, mul_zero]
    · intro t₁ _ t₂ _ heq
      apply Fin.ext
      dsimp only [f] at heq
      by_cases ht1 : t₁.val < p <;> by_cases ht2 : t₂.val < p
      · rw [if_pos ht1, if_pos ht2] at heq
        rcases pgCoord_pgNorm p (-(a + b * (t₁.val : ZMod p))) 1 (t₁.val : ZMod p)
            (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₁, hc₁, hq1⟩
        rcases pgCoord_pgNorm p (-(a + b * (t₂.val : ZMod p))) 1 (t₂.val : ZMod p)
            (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₂, hc₂, hq2⟩
        rw [heq] at hq1
        have hq := hq1.symm.trans hq2
        have hce : c₁ = c₂ := by simpa only [mul_one] using congrArg (fun q => q.2.1) hq
        have hte : c₁ * (t₁.val : ZMod p) = c₂ * (t₂.val : ZMod p) := congrArg (fun q => q.2.2) hq
        rw [hce] at hte
        have hz := mul_left_cancel₀ hc₂ hte
        rw [← ZMod.val_natCast_of_lt ht1, ← ZMod.val_natCast_of_lt ht2, hz]
      · rw [if_pos ht1, if_neg ht2] at heq
        rcases pgCoord_pgNorm p (-(a + b * (t₁.val : ZMod p))) 1 (t₁.val : ZMod p)
            (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₁, hc₁, hq1⟩
        rcases pgCoord_pgNorm p (-b) 0 1
            (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c₂, _, hq2⟩
        rw [heq] at hq1
        have hq := congrArg (fun q => q.2.1) (hq1.symm.trans hq2)
        simp only [mul_one, mul_zero] at hq
        exact absurd hq hc₁
      · rw [if_neg ht1, if_pos ht2] at heq
        rcases pgCoord_pgNorm p (-b) 0 1
            (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c₁, _, hq1⟩
        rcases pgCoord_pgNorm p (-(a + b * (t₂.val : ZMod p))) 1 (t₂.val : ZMod p)
            (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₂, hc₂, hq2⟩
        rw [heq] at hq1
        have hq := congrArg (fun q => q.2.1) (hq1.symm.trans hq2)
        simp only [mul_one, mul_zero] at hq
        exact absurd hq.symm hc₂
      · have h1' := t₁.isLt
        have h2' := t₂.isLt
        omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hdot : (pgCoord p j).1 + a * (pgCoord p j).2.1 + b * (pgCoord p j).2.2 = 0 := by
        have := hj.2
        unfold pgInc at this
        rw [hci] at this
        simpa only [pgDot, one_mul] using this
      set x := (pgCoord p j).1
      set y := (pgCoord p j).2.1
      set z := (pgCoord p j).2.2
      by_cases hy : y ≠ 0
      · let t : Fin (p + 1) := ⟨(z / y).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
        refine ⟨t, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [if_pos (ZMod.val_lt _), ZMod.natCast_zmod_val]
        have hx : y⁻¹ * x = -(a + b * (z / y)) := by
          have hmul : y⁻¹ * (x + a * y + b * z) = 0 := by rw [hdot, mul_zero]
          have hsimp : y⁻¹ * x + (a + b * (z / y)) = 0 := by
            rw [mul_add, mul_add, mul_comm y⁻¹ (a * y), mul_assoc, mul_inv_cancel₀ hy, mul_one] at hmul
            rw [div_eq_inv_mul, mul_left_comm b y⁻¹ z, ← add_assoc]
            exact hmul
          exact eq_neg_of_add_eq_zero_left hsimp
        have hnorm := pgNorm_smul_pgCoord p j y⁻¹ (inv_ne_zero hy)
        have h1' : y⁻¹ * y = 1 := inv_mul_cancel₀ hy
        have h2' : y⁻¹ * z = z / y := by rw [div_eq_inv_mul]
        rw [← hx, ← h1', ← h2']
        exact hnorm
      · have hy0 : y = 0 := not_not.mp hy
        have hz : z ≠ 0 := by
          intro hz0
          have hx0 : x = 0 := by simpa only [hy0, hz0, mul_zero, add_zero] using hdot
          exact pgCoord_ne_zero p j (Prod.ext hx0 (Prod.ext hy0 hz0))
        refine ⟨⟨p, Nat.lt_succ_self p⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [if_neg (Nat.lt_irrefl p)]
        have hx : z⁻¹ * x = -b := by
          have hdot' : x + b * z = 0 := by simpa only [hy0, mul_zero, add_zero] using hdot
          have hmul : z⁻¹ * (x + b * z) = 0 := by rw [hdot', mul_zero]
          rw [mul_add, mul_comm z⁻¹ (b * z), mul_assoc, mul_inv_cancel₀ hz, mul_one] at hmul
          exact eq_neg_of_add_eq_zero_left hmul
        have hnorm := pgNorm_smul_pgCoord p j z⁻¹ (inv_ne_zero hz)
        have h1' : z⁻¹ * y = 0 := by rw [hy0, mul_zero]
        have h2' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
        rw [← hx, ← h1', ← h2']
        exact hnorm
  · by_cases h2 : i.val < p ^ 2 + p
    · set b : ZMod p := ((i.val - p ^ 2 : ℕ) : ZMod p)
      have hci : pgCoord p i = (0, 1, b) := by unfold pgCoord; rw [if_neg h1, if_pos h2]
      let f : Fin (p + 1) → Fin (p ^ 2 + p + 1) := fun t =>
        if t.val < p then pgNorm p 1 (-(b * (t.val : ZMod p))) (t.val : ZMod p)
        else pgNorm p 0 (-b) 1
      refine (Finset.card_bij (fun t _ => f t) ?_ ?_ ?_).symm
      · intro t _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold pgInc
        rw [hci]
        dsimp only [f]
        split_ifs
        · rcases pgCoord_pgNorm p 1 (-(b * (t.val : ZMod p))) (t.val : ZMod p)
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c, _, hc⟩
          rw [hc, pgDot_smul_right]
          simp only [pgDot, zero_mul, one_mul, zero_add, neg_add_cancel, mul_zero]
        · rcases pgCoord_pgNorm p 0 (-b) 1
              (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c, _, hc⟩
          rw [hc, pgDot_smul_right]
          simp only [pgDot, one_mul, zero_add, mul_one, neg_add_cancel, mul_zero]
      · intro t₁ _ t₂ _ heq
        apply Fin.ext
        dsimp only [f] at heq
        by_cases ht1 : t₁.val < p <;> by_cases ht2 : t₂.val < p
        · rw [if_pos ht1, if_pos ht2] at heq
          rcases pgCoord_pgNorm p 1 (-(b * (t₁.val : ZMod p))) (t₁.val : ZMod p)
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₁, hc₁, hq1⟩
          rcases pgCoord_pgNorm p 1 (-(b * (t₂.val : ZMod p))) (t₂.val : ZMod p)
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₂, hc₂, hq2⟩
          rw [heq] at hq1
          have hq := hq1.symm.trans hq2
          have hce : c₁ = c₂ := by simpa only [mul_one] using congrArg Prod.fst hq
          have hte : c₁ * (t₁.val : ZMod p) = c₂ * (t₂.val : ZMod p) := congrArg (fun q => q.2.2) hq
          rw [hce] at hte
          have hz := mul_left_cancel₀ hc₂ hte
          rw [← ZMod.val_natCast_of_lt ht1, ← ZMod.val_natCast_of_lt ht2, hz]
        · rw [if_pos ht1, if_neg ht2] at heq
          rcases pgCoord_pgNorm p 1 (-(b * (t₁.val : ZMod p))) (t₁.val : ZMod p)
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₁, hc₁, hq1⟩
          rcases pgCoord_pgNorm p 0 (-b) 1
              (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c₂, _, hq2⟩
          rw [heq] at hq1
          have hq := congrArg Prod.fst (hq1.symm.trans hq2)
          simp only [mul_one, mul_zero] at hq
          exact absurd hq hc₁
        · rw [if_neg ht1, if_pos ht2] at heq
          rcases pgCoord_pgNorm p 0 (-b) 1
              (fun h => one_ne_zero (congrArg (fun q => q.2.2) h)) with ⟨c₁, _, hq1⟩
          rcases pgCoord_pgNorm p 1 (-(b * (t₂.val : ZMod p))) (t₂.val : ZMod p)
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₂, hc₂, hq2⟩
          rw [heq] at hq1
          have hq := congrArg Prod.fst (hq1.symm.trans hq2)
          simp only [mul_one, mul_zero] at hq
          exact absurd hq.symm hc₂
        · have h1' := t₁.isLt
          have h2' := t₂.isLt
          omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hdot : (pgCoord p j).2.1 + b * (pgCoord p j).2.2 = 0 := by
          have := hj.2
          unfold pgInc at this
          rw [hci] at this
          simpa only [pgDot, zero_mul, one_mul, zero_add] using this
        set x := (pgCoord p j).1
        set y := (pgCoord p j).2.1
        set z := (pgCoord p j).2.2
        by_cases hx : x ≠ 0
        · let t : Fin (p + 1) := ⟨(z / x).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
          refine ⟨t, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          rw [if_pos (ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hy : x⁻¹ * y = -(b * (z / x)) := by
            have hmul : x⁻¹ * (y + b * z) = 0 := by rw [hdot, mul_zero]
            rw [mul_add, mul_comm x⁻¹ (b * z), mul_assoc, ← div_eq_mul_inv] at hmul
            exact eq_neg_of_add_eq_zero_left hmul
          have hnorm := pgNorm_smul_pgCoord p j x⁻¹ (inv_ne_zero hx)
          have h1' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
          have h2' : x⁻¹ * z = z / x := by rw [div_eq_inv_mul]
          rw [← h1', ← hy, ← h2']
          exact hnorm
        · have hx0 : x = 0 := not_not.mp hx
          have hz : z ≠ 0 := by
            intro hz0
            have hy0 : y = 0 := by simpa only [hz0, mul_zero, add_zero] using hdot
            exact pgCoord_ne_zero p j (Prod.ext hx0 (Prod.ext hy0 hz0))
          refine ⟨⟨p, Nat.lt_succ_self p⟩, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          rw [if_neg (Nat.lt_irrefl p)]
          have hy : z⁻¹ * y = -b := by
            have hmul : z⁻¹ * (y + b * z) = 0 := by rw [hdot, mul_zero]
            rw [mul_add, mul_comm z⁻¹ (b * z), mul_assoc, mul_inv_cancel₀ hz, mul_one] at hmul
            exact eq_neg_of_add_eq_zero_left hmul
          have hnorm := pgNorm_smul_pgCoord p j z⁻¹ (inv_ne_zero hz)
          have h1' : z⁻¹ * x = 0 := by rw [hx0, mul_zero]
          have h2' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
          rw [← h1', ← hy, ← h2']
          exact hnorm
    · have hci : pgCoord p i = (0, 0, 1) := by unfold pgCoord; rw [if_neg h1, if_neg h2]
      let f : Fin (p + 1) → Fin (p ^ 2 + p + 1) := fun t =>
        if t.val < p then pgNorm p 1 (t.val : ZMod p) 0
        else pgNorm p 0 1 0
      refine (Finset.card_bij (fun t _ => f t) ?_ ?_ ?_).symm
      · intro t _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold pgInc
        rw [hci]
        dsimp only [f]
        split_ifs
        · rcases pgCoord_pgNorm p 1 (t.val : ZMod p) 0
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c, _, hc⟩
          rw [hc, pgDot_smul_right]
          simp only [pgDot, zero_mul, mul_zero, add_zero]
        · rcases pgCoord_pgNorm p 0 1 0
              (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c, _, hc⟩
          rw [hc, pgDot_smul_right]
          simp only [pgDot, zero_mul, mul_zero, add_zero]
      · intro t₁ _ t₂ _ heq
        apply Fin.ext
        dsimp only [f] at heq
        by_cases ht1 : t₁.val < p <;> by_cases ht2 : t₂.val < p
        · rw [if_pos ht1, if_pos ht2] at heq
          rcases pgCoord_pgNorm p 1 (t₁.val : ZMod p) 0
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₁, hc₁, hq1⟩
          rcases pgCoord_pgNorm p 1 (t₂.val : ZMod p) 0
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₂, hc₂, hq2⟩
          rw [heq] at hq1
          have hq := hq1.symm.trans hq2
          have hce : c₁ = c₂ := by simpa only [mul_one] using congrArg Prod.fst hq
          have hte : c₁ * (t₁.val : ZMod p) = c₂ * (t₂.val : ZMod p) := congrArg (fun q => q.2.1) hq
          rw [hce] at hte
          have hz := mul_left_cancel₀ hc₂ hte
          rw [← ZMod.val_natCast_of_lt ht1, ← ZMod.val_natCast_of_lt ht2, hz]
        · rw [if_pos ht1, if_neg ht2] at heq
          rcases pgCoord_pgNorm p 1 (t₁.val : ZMod p) 0
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₁, hc₁, hq1⟩
          rcases pgCoord_pgNorm p 0 1 0
              (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₂, _, hq2⟩
          rw [heq] at hq1
          have hq := congrArg Prod.fst (hq1.symm.trans hq2)
          simp only [mul_one, mul_zero] at hq
          exact absurd hq hc₁
        · rw [if_neg ht1, if_pos ht2] at heq
          rcases pgCoord_pgNorm p 0 1 0
              (fun h => one_ne_zero (congrArg (fun q => q.2.1) h)) with ⟨c₁, _, hq1⟩
          rcases pgCoord_pgNorm p 1 (t₂.val : ZMod p) 0
              (fun h => one_ne_zero (congrArg Prod.fst h)) with ⟨c₂, hc₂, hq2⟩
          rw [heq] at hq1
          have hq := congrArg Prod.fst (hq1.symm.trans hq2)
          simp only [mul_one, mul_zero] at hq
          exact absurd hq.symm hc₂
        · have h1' := t₁.isLt
          have h2' := t₂.isLt
          omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hz0 : (pgCoord p j).2.2 = 0 := by
          have := hj.2
          unfold pgInc at this
          rw [hci] at this
          simpa only [pgDot, zero_mul, one_mul, zero_add] using this
        set x := (pgCoord p j).1
        set y := (pgCoord p j).2.1
        by_cases hx : x ≠ 0
        · let t : Fin (p + 1) := ⟨(y / x).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
          refine ⟨t, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          rw [if_pos (ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hnorm := pgNorm_smul_pgCoord p j x⁻¹ (inv_ne_zero hx)
          have h1' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
          have h2' : x⁻¹ * y = y / x := by rw [div_eq_inv_mul]
          have h3' : x⁻¹ * (pgCoord p j).2.2 = 0 := by rw [hz0, mul_zero]
          rw [← h1', ← h2', ← h3']
          exact hnorm
        · have hx0 : x = 0 := not_not.mp hx
          have hy : y ≠ 0 := by
            intro hy0
            exact pgCoord_ne_zero p j (Prod.ext hx0 (Prod.ext hy0 hz0))
          refine ⟨⟨p, Nat.lt_succ_self p⟩, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          rw [if_neg (Nat.lt_irrefl p)]
          have hnorm := pgNorm_smul_pgCoord p j y⁻¹ (inv_ne_zero hy)
          have h1' : y⁻¹ * (pgCoord p j).1 = 0 := by change y⁻¹ * x = 0; rw [hx0, mul_zero]
          have h2' : y⁻¹ * (pgCoord p j).2.1 = 1 := inv_mul_cancel₀ hy
          have h3' : y⁻¹ * (pgCoord p j).2.2 = 0 := by rw [hz0, mul_zero]
          simpa only [h1', h2', h3'] using hnorm

/-! ### Bipartite Levi graph of `PG(2, p)` and spectral proof via `B B^T = p I + J` -/

private def leviGraph (p : ℕ) : SimpleGraph (Fin (2 * (p ^ 2 + p + 1))) where
  Adj x y :=
    let N := p ^ 2 + p + 1
    (∃ (hx : x.val < N) (hy : N ≤ y.val),
      pgInc p ⟨x.val, hx⟩ ⟨y.val - N, by have := y.isLt; omega⟩) ∨
    (∃ (hx : N ≤ x.val) (hy : y.val < N),
      pgInc p ⟨y.val, hy⟩ ⟨x.val - N, by have := x.isLt; omega⟩)
  symm := ⟨fun _ _ h =>
    h.elim (fun ⟨hx, hy, hi⟩ => Or.inr ⟨hy, hx, hi⟩)
           (fun ⟨hx, hy, hi⟩ => Or.inl ⟨hy, hx, hi⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hx, hx', _⟩ | ⟨hx', hx, _⟩ <;> omega⟩

private lemma leviGraph_regular (p : ℕ) [Fact p.Prime] :
    IsKRegular (leviGraph p) (p + 1) := by
  classical
  intro x
  let N := p ^ 2 + p + 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : x.val < N
  · have hdeg := card_inc_eq p ⟨x.val, hx⟩
    rw [← hdeg]
    refine Finset.card_bij
      (fun y _ => (⟨y.val - N, by have := y.isLt; omega⟩ : Fin N)) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      dsimp only [leviGraph] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with ⟨_, _, hinc⟩ | ⟨hx', _, _⟩
      · exact hinc
      · omega
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      dsimp only [leviGraph] at hy₁ hy₂
      have hge1 : N ≤ y₁.val := by rcases hy₁ with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega
      have hge2 : N ≤ y₂.val := by rcases hy₂ with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega
      have hval : y₁.val - N = y₂.val - N := congrArg Fin.val heq
      apply Fin.ext
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨⟨N + j.val, by have := j.isLt; omega⟩, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        dsimp only [leviGraph]
        refine Or.inl ⟨hx, Nat.le_add_right N j.val, ?_⟩
        simpa only [N, Nat.add_sub_cancel_left] using hj.2
      · apply Fin.ext
        exact Nat.add_sub_cancel_left N j.val
  · have hxge : N ≤ x.val := Nat.le_of_not_lt hx
    have hxsub : x.val - N < N := by have := x.isLt; omega
    have hdeg := card_inc_eq p ⟨x.val - N, hxsub⟩
    rw [← hdeg]
    refine Finset.card_bij
      (fun y hy => (⟨y.val, by
        rw [SimpleGraph.mem_neighborFinset] at hy
        dsimp only [leviGraph] at hy
        rcases hy with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega⟩ : Fin N)) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      dsimp only [leviGraph] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with ⟨hx', _, _⟩ | ⟨_, _, hinc⟩
      · omega
      · exact (pgInc_symm p _ _).mp hinc
    · intro y₁ _ y₂ _ heq
      have hv : y₁.val = y₂.val := congrArg (Fin.val : Fin N → ℕ) heq
      exact Fin.ext hv
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [leviGraph]
      exact Or.inr ⟨hxge, i.isLt, (pgInc_symm p _ _).mp hi.2⟩

private lemma sum_fin_two_mul {N : ℕ} (f : Fin (2 * N) → ℝ) :
    ∑ y : Fin (2 * N), f y =
      (∑ j : Fin N, f ⟨j.val, by have := j.isLt; omega⟩) +
      (∑ j : Fin N, f ⟨N + j.val, by have := j.isLt; omega⟩) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (2 * N))) =
      Finset.univ.filter (fun y : Fin (2 * N) => y.val < N) ∪
      Finset.univ.filter (fun y : Fin (2 * N) => ¬ y.val < N) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
  have hdisj : Disjoint
      (Finset.univ.filter (fun y : Fin (2 * N) => y.val < N))
      (Finset.univ.filter (fun y : Fin (2 * N) => ¬ y.val < N)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1
  rw [huniv, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij
      (fun y hy => (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h
      have hv : y₁.val = y₂.val := congrArg (Fin.val : Fin N → ℕ) h
      exact Fin.ext hv
    · intro j _
      exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro _ _; rfl
  · refine Finset.sum_bij
      (fun y hy => (⟨y.val - N, by have := y.isLt; have := (Finset.mem_filter.mp hy).2; omega⟩ : Fin N))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ h
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      have hv : y₁.val - N = y₂.val - N := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨N + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      exact Fin.ext (Nat.add_sub_cancel_left N j.val)
    · intro y hy
      have h1 := (Finset.mem_filter.mp hy).2
      congr 1
      exact Fin.ext (by dsimp only; omega)

private lemma leviGraph_mulVec_lower (p : ℕ) (v : Fin (2 * (p ^ 2 + p + 1)) → ℝ)
    (i : Fin (p ^ 2 + p + 1)) :
    letI := Classical.decRel (leviGraph p).Adj
    letI := Classical.decPred (pgInc p i)
    ((leviGraph p).adjMatrix ℝ).mulVec v ⟨i.val, by have := i.isLt; omega⟩ =
      ∑ j : Fin (p ^ 2 + p + 1),
        if pgInc p i j then v ⟨(p ^ 2 + p + 1) + j.val, by have := j.isLt; omega⟩ else 0 := by
  classical
  let N := p ^ 2 + p + 1
  change ∑ y : Fin (2 * N),
      (if (leviGraph p).Adj ⟨i.val, by have := i.isLt; omega⟩ y then (1 : ℝ) else 0) * v y = _
  rw [sum_fin_two_mul]
  have hfirst : ∑ j : Fin N,
      (if (leviGraph p).Adj ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩
        then (1 : ℝ) else 0) * v ⟨j.val, by have := j.isLt; omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (leviGraph p).Adj ⟨i.val, by have := i.isLt; omega⟩
        ⟨j.val, by have := j.isLt; omega⟩ := by
      intro hadj
      dsimp only [leviGraph] at hadj
      rcases hadj with ⟨_, h, _⟩ | ⟨h, _, _⟩
      · exact Nat.not_le_of_lt j.isLt h
      · exact Nat.not_le_of_lt i.isLt h
    rw [if_neg hnot, zero_mul]
  rw [hfirst, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hadj : (leviGraph p).Adj ⟨i.val, by have := i.isLt; omega⟩
      ⟨N + j.val, by have := j.isLt; omega⟩ ↔ pgInc p i j := by
    constructor
    · intro h
      dsimp only [leviGraph] at h
      rcases h with ⟨_, _, hinc⟩ | ⟨h', _, _⟩
      · simpa only [N, Nat.add_sub_cancel_left] using hinc
      · exact absurd i.isLt (Nat.not_lt_of_ge h')
    · intro hinc
      dsimp only [leviGraph]
      refine Or.inl ⟨i.isLt, Nat.le_add_right N j.val, ?_⟩
      simpa only [N, Nat.add_sub_cancel_left] using hinc
  by_cases h : pgInc p i j
  · rw [if_pos (hadj.mpr h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (hadj.mp h')), if_neg h, zero_mul]

private lemma leviGraph_mulVec_upper (p : ℕ) (v : Fin (2 * (p ^ 2 + p + 1)) → ℝ)
    (j : Fin (p ^ 2 + p + 1)) :
    letI := Classical.decRel (leviGraph p).Adj
    letI := Classical.decPred (fun i => pgInc p i j)
    ((leviGraph p).adjMatrix ℝ).mulVec v ⟨(p ^ 2 + p + 1) + j.val, by have := j.isLt; omega⟩ =
      ∑ i : Fin (p ^ 2 + p + 1),
        if pgInc p i j then v ⟨i.val, by have := i.isLt; omega⟩ else 0 := by
  classical
  let N := p ^ 2 + p + 1
  change ∑ y : Fin (2 * N),
      (if (leviGraph p).Adj ⟨N + j.val, by have := j.isLt; omega⟩ y then (1 : ℝ) else 0) * v y = _
  rw [sum_fin_two_mul]
  have hsecond : ∑ i : Fin N,
      (if (leviGraph p).Adj ⟨N + j.val, by have := j.isLt; omega⟩
          ⟨N + i.val, by have := i.isLt; omega⟩
        then (1 : ℝ) else 0) * v ⟨N + i.val, by have := i.isLt; omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (leviGraph p).Adj ⟨N + j.val, by have := j.isLt; omega⟩
        ⟨N + i.val, by have := i.isLt; omega⟩ := by
      intro hadj
      dsimp only [leviGraph] at hadj
      rcases hadj with ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega
    rw [if_neg hnot, zero_mul]
  rw [hsecond, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hadj : (leviGraph p).Adj ⟨N + j.val, by have := j.isLt; omega⟩
      ⟨i.val, by have := i.isLt; omega⟩ ↔ pgInc p i j := by
    constructor
    · intro h
      dsimp only [leviGraph] at h
      rcases h with ⟨h', _, _⟩ | ⟨_, _, hinc⟩
      · omega
      · simpa only [N, Nat.add_sub_cancel_left] using hinc
    · intro hinc
      dsimp only [leviGraph]
      refine Or.inr ⟨Nat.le_add_right N j.val, i.isLt, ?_⟩
      simpa only [N, Nat.add_sub_cancel_left] using hinc
  by_cases h : pgInc p i j
  · rw [if_pos (hadj.mpr h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (hadj.mp h')), if_neg h, zero_mul]

private lemma leviGraph_neg_eigenvalue (p : ℕ) [Fact p.Prime] :
    IsAdjEigenvalue (leviGraph p) (-((p + 1 : ℕ) : ℝ)) := by
  classical
  let N := p ^ 2 + p + 1
  let v : Fin (2 * N) → ℝ := fun x => if x.val < N then (1 : ℝ) else -1
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have h0 := congrFun hv ⟨0, by omega⟩
    simp only [v, Pi.zero_apply] at h0
    have hlt : 0 < N := by omega
    rw [if_pos hlt] at h0
    exact one_ne_zero h0
  · funext x
    by_cases hx : x.val < N
    · have hx_eq : x = ⟨x.val, by omega⟩ := rfl
      rw [hx_eq, leviGraph_mulVec_lower p v ⟨x.val, hx⟩]
      simp only [v, Pi.smul_apply, smul_eq_mul]
      rw [if_pos hx, mul_one]
      have hsum : (∑ j : Fin N, if pgInc p ⟨x.val, hx⟩ j then
          (if N + j.val < N then (1 : ℝ) else -1) else 0) =
          -(∑ j : Fin N, if pgInc p ⟨x.val, hx⟩ j then (1 : ℝ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (N + j.val < N) := by omega
        rw [if_neg hnot]
        split_ifs <;> simp
      rw [hsum, Finset.sum_boole, card_inc_eq p ⟨x.val, hx⟩]
    · have hxge : N ≤ x.val := Nat.le_of_not_lt hx
      have hxsub : x.val - N < N := by have := x.isLt; omega
      have hx_eq : x = ⟨N + (x.val - N), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hx_eq, leviGraph_mulVec_upper p v ⟨x.val - N, hxsub⟩]
      simp only [v, Pi.smul_apply, smul_eq_mul]
      rw [if_neg (by omega : ¬ (N + (x.val - N) < N)), mul_neg_one, neg_neg]
      have hsum : (∑ i : Fin N, if pgInc p i ⟨x.val - N, hxsub⟩ then
          (if i.val < N then (1 : ℝ) else -1) else 0) =
          ∑ i : Fin N, if pgInc p ⟨x.val - N, hxsub⟩ i then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_pos i.isLt, pgInc_symm]
      rw [hsum, Finset.sum_boole, card_inc_eq p ⟨x.val - N, hxsub⟩]

private lemma leviGraph_nontrivial_sq (p : ℕ) [Fact p.Prime] {μ : ℝ}
    (heig : IsAdjEigenvalue (leviGraph p) μ)
    (hne_pos : μ ≠ ((p + 1 : ℕ) : ℝ))
    (hne_neg : μ ≠ -((p + 1 : ℕ) : ℝ)) :
    μ * μ = (p : ℝ) := by
  classical
  let N := p ^ 2 + p + 1
  rcases heig with ⟨v, hv_ne, hv_eq⟩
  let u : Fin N → ℝ := fun i => v ⟨i.val, by have := i.isLt; omega⟩
  let w : Fin N → ℝ := fun j => v ⟨N + j.val, by have := j.isLt; omega⟩
  have hu_eq : ∀ i : Fin N, (∑ j : Fin N, if pgInc p i j then w j else 0) = μ * u i := by
    intro i
    have h := congrFun hv_eq ⟨i.val, by have := i.isLt; omega⟩
    rw [leviGraph_mulVec_lower] at h
    exact h
  have hw_eq : ∀ j : Fin N, (∑ i : Fin N, if pgInc p i j then u i else 0) = μ * w j := by
    intro j
    have h := congrFun hv_eq ⟨N + j.val, by have := j.isLt; omega⟩
    rw [leviGraph_mulVec_upper] at h
    exact h
  have hsum_u : ((p + 1 : ℕ) : ℝ) * (∑ j : Fin N, w j) = μ * (∑ i : Fin N, u i) := by
    calc
      ((p + 1 : ℕ) : ℝ) * (∑ j : Fin N, w j)
          = ∑ j : Fin N, ((p + 1 : ℕ) : ℝ) * w j := Finset.mul_sum _ _ _
      _ = ∑ j : Fin N, (∑ i : Fin N, if pgInc p i j then (1 : ℝ) else 0) * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcard : (∑ i : Fin N, if pgInc p i j then (1 : ℝ) else 0) = ((p + 1 : ℕ) : ℝ) := by
            have hsym : (∑ i : Fin N, if pgInc p i j then (1 : ℝ) else 0) =
                ∑ i : Fin N, if pgInc p j i then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun i _ => by rw [pgInc_symm]
            rw [hsym, Finset.sum_boole, card_inc_eq p j]
          rw [hcard]
      _ = ∑ j : Fin N, ∑ i : Fin N, if pgInc p i j then w j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      _ = ∑ i : Fin N, ∑ j : Fin N, if pgInc p i j then w j else 0 := Finset.sum_comm
      _ = ∑ i : Fin N, μ * u i := Finset.sum_congr rfl fun i _ => hu_eq i
      _ = μ * (∑ i : Fin N, u i) := (Finset.mul_sum _ _ _).symm
  have hsum_w : ((p + 1 : ℕ) : ℝ) * (∑ i : Fin N, u i) = μ * (∑ j : Fin N, w j) := by
    calc
      ((p + 1 : ℕ) : ℝ) * (∑ i : Fin N, u i)
          = ∑ i : Fin N, ((p + 1 : ℕ) : ℝ) * u i := Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, (∑ j : Fin N, if pgInc p i j then (1 : ℝ) else 0) * u i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_boole, card_inc_eq p i]
      _ = ∑ i : Fin N, ∑ j : Fin N, if pgInc p i j then u i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = ∑ j : Fin N, ∑ i : Fin N, if pgInc p i j then u i else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, μ * w j := Finset.sum_congr rfl fun j _ => hw_eq j
      _ = μ * (∑ j : Fin N, w j) := (Finset.mul_sum _ _ _).symm
  have hmu_sq_ne : μ * μ - ((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) ≠ 0 := by
    have hfac : μ * μ - ((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) =
        (μ - ((p + 1 : ℕ) : ℝ)) * (μ + ((p + 1 : ℕ) : ℝ)) := by
      rw [mul_add, sub_mul, sub_mul, mul_comm ((p + 1 : ℕ) : ℝ) μ, sub_add_sub_cancel]
    rw [hfac]
    refine mul_ne_zero (sub_ne_zero.mpr hne_pos) ?_
    intro hadd
    exact hne_neg (eq_neg_of_add_eq_zero_left hadd)
  have hSu0 : ∑ i : Fin N, u i = 0 := by
    have hmul : (μ * μ - ((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ)) * (∑ i : Fin N, u i) = 0 := by
      rw [sub_mul, mul_assoc, ← hsum_u, mul_left_comm, ← hsum_w, ← mul_assoc, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hmu_sq_ne
  have hSw0 : ∑ j : Fin N, w j = 0 := by
    have hmul : (μ * μ - ((p + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ)) * (∑ j : Fin N, w j) = 0 := by
      rw [sub_mul, mul_assoc, ← hsum_w, mul_left_comm, ← hsum_u, ← mul_assoc, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hmu_sq_ne
  have hBBt : ∀ i : Fin N, μ * (μ * u i) = (p : ℝ) * u i := by
    intro i
    have h1 : μ * (μ * u i) =
        ∑ i' : Fin N, (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) * u i' := by
      calc
        μ * (μ * u i) = μ * (∑ j : Fin N, if pgInc p i j then w j else 0) := by rw [hu_eq i]
        _ = ∑ j : Fin N, if pgInc p i j then μ * w j else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        _ = ∑ j : Fin N, if pgInc p i j then
              (∑ i' : Fin N, if pgInc p i' j then u i' else 0) else 0 := by
            refine Finset.sum_congr rfl fun j _ => by rw [hw_eq j]
        _ = ∑ j : Fin N, ∑ i' : Fin N, if pgInc p i j ∧ pgInc p i' j then u i' else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : pgInc p i j
            · rw [if_pos h]
              refine Finset.sum_congr rfl fun i' _ => by simp [h]
            · rw [if_neg h]
              symm
              refine Finset.sum_eq_zero fun i' _ => by simp [h]
        _ = ∑ i' : Fin N, ∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then u i' else 0 :=
            Finset.sum_comm
        _ = ∑ i' : Fin N, (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) * u i' := by
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have h2 : ∑ i' : Fin N, (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) * u i' =
        (p : ℝ) * u i + ∑ i' : Fin N, u i' := by
      have hterm : ∀ i' : Fin N,
          (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) * u i' =
            (if i' = i then (p : ℝ) * u i else 0) + u i' := by
        intro i'
        by_cases heq : i' = i
        · subst heq
          rw [if_pos rfl]
          have hcard : (∑ j : Fin N, if pgInc p i' j ∧ pgInc p i' j then (1 : ℝ) else 0) =
              ((p + 1 : ℕ) : ℝ) := by
            have hsimp : (∑ j : Fin N, if pgInc p i' j ∧ pgInc p i' j then (1 : ℝ) else 0) =
                ∑ j : Fin N, if pgInc p i' j then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j _ => by simp
            rw [hsimp, Finset.sum_boole, card_inc_eq p i']
          rw [hcard, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        · rw [if_neg heq, zero_add]
          rcases existsUnique_common_inc p (Ne.symm heq) with ⟨j₀, hj₀, huniq⟩
          have hcard : (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single j₀]
            · exact if_pos hj₀
            · intro j _ hjne
              exact if_neg (fun h => hjne (huniq j h))
            · intro hnot
              exact absurd (Finset.mem_univ j₀) hnot
          rw [hcard, one_mul]
      calc
        ∑ i' : Fin N, (∑ j : Fin N, if pgInc p i j ∧ pgInc p i' j then (1 : ℝ) else 0) * u i'
            = ∑ i' : Fin N, ((if i' = i then (p : ℝ) * u i else 0) + u i') :=
              Finset.sum_congr rfl fun i' _ => hterm i'
        _ = (∑ i' : Fin N, if i' = i then (p : ℝ) * u i else 0) + ∑ i' : Fin N, u i' :=
              Finset.sum_add_distrib
        _ = (p : ℝ) * u i + ∑ i' : Fin N, u i' := by
              rw [Finset.sum_ite_eq' Finset.univ i (fun _ => (p : ℝ) * u i),
                if_pos (Finset.mem_univ i)]
    rw [h1, h2, hSu0, add_zero]
  have hBtB : ∀ j : Fin N, μ * (μ * w j) = (p : ℝ) * w j := by
    intro j
    have h1 : μ * (μ * w j) =
        ∑ j' : Fin N, (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) * w j' := by
      calc
        μ * (μ * w j) = μ * (∑ i : Fin N, if pgInc p i j then u i else 0) := by rw [hw_eq j]
        _ = ∑ i : Fin N, if pgInc p i j then μ * u i else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        _ = ∑ i : Fin N, if pgInc p i j then
              (∑ j' : Fin N, if pgInc p i j' then w j' else 0) else 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [hu_eq i]
        _ = ∑ i : Fin N, ∑ j' : Fin N, if pgInc p j i ∧ pgInc p j' i then w j' else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : pgInc p i j
            · rw [if_pos h]
              refine Finset.sum_congr rfl fun j' _ => by
                rw [pgInc_symm p j i, pgInc_symm p j' i]
                simp [h]
            · rw [if_neg h]
              symm
              refine Finset.sum_eq_zero fun j' _ => by
                rw [pgInc_symm p j i]
                simp [h]
        _ = ∑ j' : Fin N, ∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then w j' else 0 :=
            Finset.sum_comm
        _ = ∑ j' : Fin N, (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) * w j' := by
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have h2 : ∑ j' : Fin N, (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) * w j' =
        (p : ℝ) * w j + ∑ j' : Fin N, w j' := by
      have hterm : ∀ j' : Fin N,
          (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) * w j' =
            (if j' = j then (p : ℝ) * w j else 0) + w j' := by
        intro j'
        by_cases heq : j' = j
        · subst heq
          rw [if_pos rfl]
          have hcard : (∑ i : Fin N, if pgInc p j' i ∧ pgInc p j' i then (1 : ℝ) else 0) =
              ((p + 1 : ℕ) : ℝ) := by
            have hsimp : (∑ i : Fin N, if pgInc p j' i ∧ pgInc p j' i then (1 : ℝ) else 0) =
                ∑ i : Fin N, if pgInc p j' i then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun i _ => by simp
            rw [hsimp, Finset.sum_boole, card_inc_eq p j']
          rw [hcard, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        · rw [if_neg heq, zero_add]
          rcases existsUnique_common_inc p (Ne.symm heq) with ⟨i₀, hi₀, huniq⟩
          have hcard : (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · exact if_pos hi₀
            · intro i _ hine
              exact if_neg (fun h => hine (huniq i h))
            · intro hnot
              exact absurd (Finset.mem_univ i₀) hnot
          rw [hcard, one_mul]
      calc
        ∑ j' : Fin N, (∑ i : Fin N, if pgInc p j i ∧ pgInc p j' i then (1 : ℝ) else 0) * w j'
            = ∑ j' : Fin N, ((if j' = j then (p : ℝ) * w j else 0) + w j') :=
              Finset.sum_congr rfl fun j' _ => hterm j'
        _ = (∑ j' : Fin N, if j' = j then (p : ℝ) * w j else 0) + ∑ j' : Fin N, w j' :=
              Finset.sum_add_distrib
        _ = (p : ℝ) * w j + ∑ j' : Fin N, w j' := by
              rw [Finset.sum_ite_eq' Finset.univ j (fun _ => (p : ℝ) * w j),
                if_pos (Finset.mem_univ j)]
    rw [h1, h2, hSw0, add_zero]
  have hex : ∃ x : Fin (2 * N), v x ≠ 0 := by
    by_contra hall
    apply hv_ne
    funext x
    by_contra hx
    exact hall ⟨x, hx⟩
  rcases hex with ⟨x, hx⟩
  by_cases hlt : x.val < N
  · have hu0 : u ⟨x.val, hlt⟩ ≠ 0 := hx
    have hmul := hBBt ⟨x.val, hlt⟩
    rw [← mul_assoc] at hmul
    exact mul_right_cancel₀ hu0 hmul
  · have hxsub : x.val - N < N := by have := x.isLt; omega
    have hw0 : w ⟨x.val - N, hxsub⟩ ≠ 0 := by
      dsimp only [w]
      have hx_eq : (⟨N + (x.val - N), by omega⟩ : Fin (2 * N)) = x := Fin.ext (by dsimp only; omega)
      rw [hx_eq]
      exact hx
    have hmul := hBtB ⟨x.val - N, hxsub⟩
    rw [← mul_assoc] at hmul
    exact mul_right_cancel₀ hw0 hmul

/-- Desarguesian projective plane incidence (Levi) graphs `PG(2, p)` form an explicit infinite
family of `(p + 1)`-regular bipartite Ramanujan graphs on `2 * (p ^ 2 + p + 1)` vertices. -/
theorem projective_plane_ramanujan_family :
    ∀ p : ℕ, Nat.Prime p →
      ∃ G : SimpleGraph (Fin (2 * (p ^ 2 + p + 1))),
        IsRamanujan (p + 1) G ∧ IsAdjEigenvalue G (-((p + 1 : ℕ) : ℝ)) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨leviGraph p, ⟨leviGraph_regular p, ?_⟩, leviGraph_neg_eigenvalue p⟩
  intro μ heig hne_pos hne_neg
  have hsq : μ * μ = (p : ℝ) := leviGraph_nontrivial_sq p heig hne_pos hne_neg
  have habs : |μ| = Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, sq, hsq]
  have hsub : ((p + 1 : ℕ) : ℝ) - 1 = (p : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [habs, hsub]
  have hnonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg (p : ℝ)
  have hle : (1 : ℝ) * Real.sqrt (p : ℝ) ≤ (2 : ℝ) * Real.sqrt (p : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) hnonneg
  simpa only [one_mul] using hle

end OMA.S_mo_438200.Part5

/-!
# Flagship `mo-438200` — Part 6: Bilu–Linial 2-Lift Spectral Decomposition & Ramanujan Lifting

This standalone module proves `bilu_linial_two_lift_ramanujan`: for any symmetric `±1` edge
signing `s` of a `k`-regular Ramanujan graph `G` on `Fin n`, if every non-trivial real
eigenvalue of the signed adjacency matrix `signedAdjMatrix G s` lies in
`[-2√(k - 1), 2√(k - 1)]`, then the 2-lift `twoLift G s hsym` is also a `k`-regular
Ramanujan graph.
-/

namespace OMA.S_mo_438200.Part6

open OMA.S_mo_438200

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ y : Fin (2 * n), f y =
      (∑ v : Fin n, f ⟨v.val, by omega⟩) + (∑ v : Fin n, f ⟨n + v.val, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin (2 * n) => y.val < n)]
  congr 1
  · refine Finset.sum_bij (fun y hy => ⟨y.val, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := n)) h)
    · intro v _
      exact ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩
    · intro y _; rfl
  · refine Finset.sum_bij (fun y hy => ⟨y.val - n, by
        have h1 : ¬ y.val < n := (Finset.mem_filter.mp hy).2
        have h2 := y.isLt
        omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ h
      have h1 : ¬ y₁.val < n := (Finset.mem_filter.mp hy₁).2
      have h2 : ¬ y₂.val < n := (Finset.mem_filter.mp hy₂).2
      have hv : y₁.val - n = y₂.val - n := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro v _
      refine ⟨⟨n + v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by dsimp; omega)
    · intro y hy
      have h1 : ¬ y.val < n := (Finset.mem_filter.mp hy).2
      congr 1
      exact Fin.ext (by dsimp; omega)

private lemma twoLift_adj_lift0_lift0 {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) (hsym : ∀ u v, s u v = s v u) (u v : Fin n) :
    (twoLift G s hsym).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ G.Adj u v ∧ s u v = 1 := by
  have hu_mod : u.val % n = u.val := Nat.mod_eq_of_lt u.isLt
  have hv_mod : v.val % n = v.val := Nat.mod_eq_of_lt v.isLt
  have hu_div : u.val / n = 0 := Nat.div_eq_of_lt u.isLt
  have hv_div : v.val / n = 0 := Nat.div_eq_of_lt v.isLt
  have hu_fin : (⟨u.val % n, Nat.mod_lt u.val (by have := u.isLt; omega)⟩ : Fin n) = u :=
    Fin.ext hu_mod
  have hv_fin : (⟨v.val % n, Nat.mod_lt v.val (by have := v.isLt; omega)⟩ : Fin n) = v :=
    Fin.ext hv_mod
  change G.Adj ⟨u.val % n, _⟩ ⟨v.val % n, _⟩ ∧
      ((u.val / n = v.val / n ∧ s ⟨u.val % n, _⟩ ⟨v.val % n, _⟩ = 1) ∨
       (u.val / n ≠ v.val / n ∧ s ⟨u.val % n, _⟩ ⟨v.val % n, _⟩ = -1)) ↔ _
  rw [hu_fin, hv_fin, hu_div, hv_div]
  simp

private lemma twoLift_adj_lift0_lift1 {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) (hsym : ∀ u v, s u v = s v u) (u v : Fin n) :
    (twoLift G s hsym).Adj ⟨u.val, by omega⟩ ⟨n + v.val, by omega⟩ ↔ G.Adj u v ∧ s u v = -1 := by
  have hn : 0 < n := by have := u.isLt; omega
  have hu_mod : u.val % n = u.val := Nat.mod_eq_of_lt u.isLt
  have hv_mod : (n + v.val) % n = v.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
  have hu_div : u.val / n = 0 := Nat.div_eq_of_lt u.isLt
  have hv_div : (n + v.val) / n = 1 := by
    rw [Nat.add_div_left _ hn, Nat.div_eq_of_lt v.isLt]
  have hu_fin : (⟨u.val % n, Nat.mod_lt u.val (by omega)⟩ : Fin n) = u := Fin.ext hu_mod
  have hv_fin : (⟨(n + v.val) % n, Nat.mod_lt (n + v.val) (by omega)⟩ : Fin n) = v :=
    Fin.ext hv_mod
  change G.Adj ⟨u.val % n, _⟩ ⟨(n + v.val) % n, _⟩ ∧
      ((u.val / n = (n + v.val) / n ∧ s ⟨u.val % n, _⟩ ⟨(n + v.val) % n, _⟩ = 1) ∨
       (u.val / n ≠ (n + v.val) / n ∧ s ⟨u.val % n, _⟩ ⟨(n + v.val) % n, _⟩ = -1)) ↔ _
  rw [hu_fin, hv_fin, hu_div, hv_div]
  simp

private lemma twoLift_adj_lift1_lift0 {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) (hsym : ∀ u v, s u v = s v u) (u v : Fin n) :
    (twoLift G s hsym).Adj ⟨n + u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ G.Adj u v ∧ s u v = -1 := by
  have hn : 0 < n := by have := u.isLt; omega
  have hu_mod : (n + u.val) % n = u.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]
  have hv_mod : v.val % n = v.val := Nat.mod_eq_of_lt v.isLt
  have hu_div : (n + u.val) / n = 1 := by
    rw [Nat.add_div_left _ hn, Nat.div_eq_of_lt u.isLt]
  have hv_div : v.val / n = 0 := Nat.div_eq_of_lt v.isLt
  have hu_fin : (⟨(n + u.val) % n, Nat.mod_lt (n + u.val) (by omega)⟩ : Fin n) = u :=
    Fin.ext hu_mod
  have hv_fin : (⟨v.val % n, Nat.mod_lt v.val (by omega)⟩ : Fin n) = v := Fin.ext hv_mod
  change G.Adj ⟨(n + u.val) % n, _⟩ ⟨v.val % n, _⟩ ∧
      (((n + u.val) / n = v.val / n ∧ s ⟨(n + u.val) % n, _⟩ ⟨v.val % n, _⟩ = 1) ∨
       ((n + u.val) / n ≠ v.val / n ∧ s ⟨(n + u.val) % n, _⟩ ⟨v.val % n, _⟩ = -1)) ↔ _
  rw [hu_fin, hv_fin, hu_div, hv_div]
  simp

private lemma twoLift_adj_lift1_lift1 {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) (hsym : ∀ u v, s u v = s v u) (u v : Fin n) :
    (twoLift G s hsym).Adj ⟨n + u.val, by omega⟩ ⟨n + v.val, by omega⟩ ↔ G.Adj u v ∧ s u v = 1 := by
  have hn : 0 < n := by have := u.isLt; omega
  have hu_mod : (n + u.val) % n = u.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]
  have hv_mod : (n + v.val) % n = v.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
  have hu_div : (n + u.val) / n = 1 := by
    rw [Nat.add_div_left _ hn, Nat.div_eq_of_lt u.isLt]
  have hv_div : (n + v.val) / n = 1 := by
    rw [Nat.add_div_left _ hn, Nat.div_eq_of_lt v.isLt]
  have hu_fin : (⟨(n + u.val) % n, Nat.mod_lt (n + u.val) (by omega)⟩ : Fin n) = u :=
    Fin.ext hu_mod
  have hv_fin : (⟨(n + v.val) % n, Nat.mod_lt (n + v.val) (by omega)⟩ : Fin n) = v :=
    Fin.ext hv_mod
  change G.Adj ⟨(n + u.val) % n, _⟩ ⟨(n + v.val) % n, _⟩ ∧
      (((n + u.val) / n = (n + v.val) / n ∧ s ⟨(n + u.val) % n, _⟩ ⟨(n + v.val) % n, _⟩ = 1) ∨
       ((n + u.val) / n ≠ (n + v.val) / n ∧ s ⟨(n + u.val) % n, _⟩ ⟨(n + v.val) % n, _⟩ = -1)) ↔ _
  rw [hu_fin, hv_fin, hu_div, hv_div]
  simp

private lemma twoLift_isKRegular {n k : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin n → Fin n → ℤ) (hsym : ∀ u v, s u v = s v u)
    (hs : ∀ u v, s u v = 1 ∨ s u v = -1) (hreg : IsKRegular G k) :
    IsKRegular (twoLift G s hsym) k := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (twoLift G s hsym).Adj := Classical.decRel (twoLift G s hsym).Adj
  intro x
  have hn : 0 < n := by have := x.isLt; omega
  let u : Fin n := ⟨x.val % n, Nat.mod_lt x.val hn⟩
  have hdeg : G.degree u = k := hreg u
  rw [← (twoLift G s hsym).card_neighborFinset_eq_degree, ← hdeg, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => (⟨y.val % n, Nat.mod_lt y.val hn⟩ : Fin n)) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy.1
  · intro y₁ hy₁ y₂ hy₂ hmod
    rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
    have hmod_val : y₁.val % n = y₂.val % n := congrArg Fin.val hmod
    have hxq : x.val / n < 2 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
    have hy₁q : y₁.val / n < 2 := Nat.div_lt_of_lt_mul (by have := y₁.isLt; omega)
    have hy₂q : y₂.val / n < 2 := Nat.div_lt_of_lt_mul (by have := y₂.isLt; omega)
    have hs_eq : s u ⟨y₁.val % n, Nat.mod_lt y₁.val hn⟩ =
        s u ⟨y₂.val % n, Nat.mod_lt y₂.val hn⟩ := congrArg (s u) hmod
    have hlt2 : ∀ m : ℕ, m < 2 → m = 0 ∨ m = 1 := fun m hm => by omega
    have hdiv_eq : y₁.val / n = y₂.val / n := by
      rcases hy₁.2 with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rcases hy₂.2 with ⟨h2, hs2⟩ | ⟨h2, hs2⟩
      · exact h1.symm.trans h2
      · exfalso; dsimp only [u] at hs_eq; rw [hs1, hs2] at hs_eq; omega
      · exfalso; dsimp only [u] at hs_eq; rw [hs1, hs2] at hs_eq; omega
      · rcases hlt2 _ hxq with hx0 | hx1 <;>
        rcases hlt2 _ hy₁q with hy10 | hy11 <;>
        rcases hlt2 _ hy₂q with hy20 | hy21 <;> omega
    apply Fin.ext
    rw [← Nat.div_add_mod y₁.val n, ← Nat.div_add_mod y₂.val n, hdiv_eq, hmod_val]
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hxq : x.val / n < 2 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
    let q : ℕ := if s u v = 1 then x.val / n else 1 - x.val / n
    have hq_lt : q < 2 := by
      dsimp only [q]
      split_ifs
      · exact hxq
      · exact Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by omega)
    have hy_lt : q * n + v.val < 2 * n := by
      have hv_lt := v.isLt
      have hmul : q * n ≤ 1 * n := Nat.mul_le_mul_right n (by omega)
      omega
    refine ⟨⟨q * n + v.val, hy_lt⟩, ?_, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      have hy_mod : (q * n + v.val) % n = v.val := by
        rw [Nat.mul_add_mod_of_lt v.isLt]
      have hy_div : (q * n + v.val) / n = q := by
        rw [Nat.mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hv_fin : (⟨(q * n + v.val) % n, Nat.mod_lt (q * n + v.val) hn⟩ : Fin n) = v :=
        Fin.ext hy_mod
      change G.Adj u ⟨(q * n + v.val) % n, _⟩ ∧
        ((x.val / n = (q * n + v.val) / n ∧ s u ⟨(q * n + v.val) % n, _⟩ = 1) ∨
         (x.val / n ≠ (q * n + v.val) / n ∧ s u ⟨(q * n + v.val) % n, _⟩ = -1))
      rw [hv_fin, hy_div]
      refine ⟨hv, ?_⟩
      rcases hs u v with hs1 | hsm1
      · left
        refine ⟨?_, hs1⟩
        dsimp only [q]
        rw [if_pos hs1]
      · right
        refine ⟨?_, hsm1⟩
        dsimp only [q]
        rw [if_neg (by omega)]
        omega
    · exact Fin.ext (Nat.mul_add_mod_of_lt v.isLt)

theorem bilu_linial_two_lift_ramanujan :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (s : Fin n → Fin n → ℤ)
      (hsym : ∀ u v, s u v = s v u),
      (∀ u v, s u v = 1 ∨ s u v = -1) →
      IsRamanujan k G →
      (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 →
        (signedAdjMatrix G s).mulVec v = μ • v →
        μ ≠ (k : ℝ) → μ ≠ -(k : ℝ) → |μ| ≤ 2 * Real.sqrt ((k : ℝ) - 1)) →
      IsRamanujan k (twoLift G s hsym) := by
  intro n k G s hsym hs hRamG hsigned
  refine ⟨twoLift_isKRegular G s hsym hs hRamG.1, ?_⟩
  intro μ hμ hμk hμnk
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (twoLift G s hsym).Adj := Classical.decRel (twoLift G s hsym).Adj
  rcases hμ with ⟨w, hw_ne, hw_eig⟩
  let w₀ : Fin n → ℝ := fun u => w ⟨u.val, by omega⟩
  let w₁ : Fin n → ℝ := fun u => w ⟨n + u.val, by omega⟩
  let vp : Fin n → ℝ := fun u => w₀ u + w₁ u
  let vm : Fin n → ℝ := fun u => w₀ u - w₁ u
  have heq0 : ∀ u : Fin n,
      (∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₀ v) +
      (∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₁ v) = μ * w₀ u := by
    intro u
    have h := congrFun hw_eig ⟨u.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [sum_fin_two_mul] at h
    convert h using 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_congr (twoLift_adj_lift0_lift0 G s hsym u v).symm rfl rfl]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_congr (twoLift_adj_lift0_lift1 G s hsym u v).symm rfl rfl]
  have heq1 : ∀ u : Fin n,
      (∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₀ v) +
      (∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₁ v) = μ * w₁ u := by
    intro u
    have h := congrFun hw_eig ⟨n + u.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [sum_fin_two_mul] at h
    convert h using 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_congr (twoLift_adj_lift1_lift0 G s hsym u v).symm rfl rfl]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_congr (twoLift_adj_lift1_lift1 G s hsym u v).symm rfl rfl]
  have heigp : (G.adjMatrix ℝ).mulVec vp = μ • vp := by
    funext u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
      smul_eq_mul, vp]
    have hsum := congrArg₂ (· + ·) (heq0 u) (heq1 u)
    have hterm : ∑ v : Fin n, (if G.Adj u v then (1 : ℝ) else 0) * (w₀ v + w₁ v) =
        ((∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₀ v) +
         (∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₁ v)) +
        ((∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₀ v) +
         (∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₁ v)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj u v
      · rcases hs u v with hs1 | hsm1
        · simp [hadj, hs1]
        · simp [hadj, hsm1, add_comm]
      · simp [hadj]
    rw [hterm, hsum, mul_add]
  have heigm : (signedAdjMatrix G s).mulVec vm = μ • vm := by
    funext u
    simp only [Matrix.mulVec, dotProduct, signedAdjMatrix, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, vm]
    have hdiff := congrArg₂ (· - ·) (heq0 u) (heq1 u)
    have hterm : ∑ v : Fin n, (if G.Adj u v then (s u v : ℝ) else 0) * (w₀ v - w₁ v) =
        ((∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₀ v) +
         (∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₁ v)) -
        ((∑ v : Fin n, (if G.Adj u v ∧ s u v = -1 then (1 : ℝ) else 0) * w₀ v) +
         (∑ v : Fin n, (if G.Adj u v ∧ s u v = 1 then (1 : ℝ) else 0) * w₁ v)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj u v
      · rcases hs u v with hs1 | hsm1
        · simp [hadj, hs1]
        · simp [hadj, hsm1]
      · simp [hadj]
    rw [hterm, hdiff, mul_sub]
  by_cases hvp : vp ≠ 0
  · exact hRamG.2 μ ⟨vp, hvp, heigp⟩ hμk hμnk
  · have hvm : vm ≠ 0 := by
      intro hvm0
      have hvp0 : vp = 0 := Classical.not_not.mp hvp
      apply hw_ne
      funext y
      by_cases hy : y.val < n
      · let u : Fin n := ⟨y.val, hy⟩
        have h1 : w₀ u + w₁ u = 0 := congrFun hvp0 u
        have h2 : w₀ u - w₁ u = 0 := congrFun hvm0 u
        have h0 : w₀ u = 0 := by linarith
        exact h0
      · let u : Fin n := ⟨y.val - n, by have := y.isLt; omega⟩
        have h1 : w₀ u + w₁ u = 0 := congrFun hvp0 u
        have h2 : w₀ u - w₁ u = 0 := congrFun hvm0 u
        have h0 : w₁ u = 0 := by linarith
        have hy_eq : (⟨n + u.val, by omega⟩ : Fin (2 * n)) = y :=
          Fin.ext (by dsimp only [u]; omega)
        rw [← hy_eq]
        exact h0
    exact hsigned μ vm hvm heigm hμk hμnk

end OMA.S_mo_438200.Part6

namespace OMA.S_mo_438200.Part7

/-!
## Part 7: The 3-Regular Non-Bipartite Petersen Graph and Hypercube Dichotomy
-/

/-! ### Section 1: Petersen Graph -/

private def petersenAdj (x y : Fin 10) : Bool :=
  let a := x.val
  let b := y.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && (((a - 5) + 2) % 5 == b - 5 || ((b - 5) + 2) % 5 == a - 5)) ||
  (a < 5 && b == a + 5) ||
  (b < 5 && a == b + 5)

private def petersenGraph : SimpleGraph (Fin 10) where
  Adj x y := petersenAdj x y = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private lemma petersen_deg_nat (v : Fin 10) :
    (Finset.univ.filter (fun u : Fin 10 => petersenAdj v u = true)).card = 3 := by
  revert v
  decide

private lemma petersen_col_sum_nat (j : Fin 10) :
    (∑ i : Fin 10, if petersenAdj i j = true then (1 : ℕ) else 0) = 3 := by
  revert j
  decide

private lemma petersen_srg_nat (i j : Fin 10) :
    (∑ k : Fin 10,
      (if petersenAdj i k = true then (1 : ℕ) else 0) *
      (if petersenAdj k j = true then (1 : ℕ) else 0)) +
    (if petersenAdj i j = true then (1 : ℕ) else 0) =
    (if i = j then (2 : ℕ) else 0) + 1 := by
  revert i j
  decide

private lemma petersen_isKRegular : IsKRegular petersenGraph 3 := by
  let _ := Classical.decRel petersenGraph.Adj
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : petersenGraph.neighborFinset v =
      Finset.univ.filter (fun u : Fin 10 => petersenAdj v u = true) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [petersenGraph]
  rw [hEq]
  exact petersen_deg_nat v

private lemma petersen_adjMatrix_entry (i j : Fin 10) :
    (letI := Classical.decRel petersenGraph.Adj; (petersenGraph.adjMatrix ℝ) i j) =
      ((if petersenAdj i j = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
  let _ := Classical.decRel petersenGraph.Adj
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : petersenAdj i j = true
  · have hadj : petersenGraph.Adj i j := h
    simp [hadj, h]
  · have hnadj : ¬ petersenGraph.Adj i j := h
    simp [hnadj, h]

private lemma petersen_col_sum_real (j : Fin 10) :
    (letI := Classical.decRel petersenGraph.Adj;
      ∑ i : Fin 10, (petersenGraph.adjMatrix ℝ) i j) = 3 := by
  let _ := Classical.decRel petersenGraph.Adj
  have hcast : ((∑ i : Fin 10, if petersenAdj i j = true then (1 : ℕ) else 0 : ℕ) : ℝ) = 3 := by
    rw [petersen_col_sum_nat j]
    norm_num
  rw [Nat.cast_sum] at hcast
  convert hcast using 1
  apply Finset.sum_congr rfl
  intro i _
  exact petersen_adjMatrix_entry i j

private lemma petersen_srg_real (i j : Fin 10) :
    (letI := Classical.decRel petersenGraph.Adj;
      (∑ k : Fin 10, (petersenGraph.adjMatrix ℝ) i k * (petersenGraph.adjMatrix ℝ) k j) +
      (petersenGraph.adjMatrix ℝ) i j) =
    (if i = j then (2 : ℝ) else 0) + 1 := by
  let _ := Classical.decRel petersenGraph.Adj
  have hcast :
      (((∑ k : Fin 10,
        (if petersenAdj i k = true then (1 : ℕ) else 0) *
        (if petersenAdj k j = true then (1 : ℕ) else 0)) +
      (if petersenAdj i j = true then (1 : ℕ) else 0) : ℕ) : ℝ) =
      (((if i = j then (2 : ℕ) else 0) + 1 : ℕ) : ℝ) :=
    congrArg (fun n : ℕ => (n : ℝ)) (petersen_srg_nat i j)
  push_cast at hcast
  rw [← hcast]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [petersen_adjMatrix_entry i k, petersen_adjMatrix_entry k j]
    split_ifs <;> norm_num
  · rw [petersen_adjMatrix_entry i j]
    split_ifs <;> norm_num

private lemma petersen_eigen_eqs {μ : ℝ} {v : Fin 10 → ℝ}
    (hv : (letI := Classical.decRel petersenGraph.Adj;
      (petersenGraph.adjMatrix ℝ).mulVec v = μ • v)) :
    (μ - 3) * (∑ j : Fin 10, v j) = 0 ∧
    ∀ i : Fin 10, (μ ^ 2 + μ - 2) * v i = ∑ j : Fin 10, v j := by
  let _ := Classical.decRel petersenGraph.Adj
  set A := petersenGraph.adjMatrix ℝ
  have hmul : ∀ i : Fin 10, ∑ j : Fin 10, A i j * v j = μ * v i := by
    intro i
    have h := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
  have hsum : (μ - 3) * (∑ j : Fin 10, v j) = 0 := by
    have h1 : ∑ i : Fin 10, ∑ j : Fin 10, A i j * v j = μ * ∑ i : Fin 10, v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hmul i)
    have h2 : ∑ i : Fin 10, ∑ j : Fin 10, A i j * v j = 3 * ∑ j : Fin 10, v j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, petersen_col_sum_real j]
    linarith
  refine ⟨hsum, ?_⟩
  intro i
  have hA2 : μ ^ 2 * v i = ∑ j : Fin 10, (∑ k : Fin 10, A i k * A k j) * v j := by
    calc μ ^ 2 * v i = μ * (μ * v i) := by ring
      _ = μ * ∑ k : Fin 10, A i k * v k := by rw [hmul i]
      _ = ∑ k : Fin 10, A i k * (μ * v k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = ∑ k : Fin 10, A i k * ∑ j : Fin 10, A k j * v j := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hmul k]
      _ = ∑ k : Fin 10, ∑ j : Fin 10, (A i k * A k j) * v j := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin 10, (∑ k : Fin 10, A i k * A k j) * v j := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
  have hadd : (μ ^ 2 + μ) * v i =
      ∑ j : Fin 10, ((if i = j then (2 : ℝ) else 0) + 1) * v j := by
    calc (μ ^ 2 + μ) * v i = μ ^ 2 * v i + μ * v i := by ring
      _ = (∑ j : Fin 10, (∑ k : Fin 10, A i k * A k j) * v j) +
          ∑ j : Fin 10, A i j * v j := by rw [hA2, hmul i]
      _ = ∑ j : Fin 10, ((∑ k : Fin 10, A i k * A k j) + A i j) * v j := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin 10, ((if i = j then (2 : ℝ) else 0) + 1) * v j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [petersen_srg_real i j]
  have hrhs : ∑ j : Fin 10, ((if i = j then (2 : ℝ) else 0) + 1) * v j =
      2 * v i + ∑ j : Fin 10, v j := by
    have hsplit : ∑ j : Fin 10, ((if i = j then (2 : ℝ) else 0) + 1) * v j =
        (∑ j : Fin 10, (if i = j then (2 : ℝ) * v j else 0)) + ∑ j : Fin 10, v j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [hsplit]
    simp
  linarith

theorem petersen_ramanujan_nonbipartite :
    ∃ G : SimpleGraph (Fin 10), IsRamanujan 3 G ∧ ¬ IsAdjEigenvalue G (-3 : ℝ) := by
  refine ⟨petersenGraph, ⟨petersen_isKRegular, ?_⟩, ?_⟩
  · intro μ ⟨v, hv_ne, hv_eq⟩ hne3 _hneneg3
    have ⟨hsum, hquad⟩ := petersen_eigen_eqs hv_eq
    have hS0 : ∑ j : Fin 10, v j = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd (sub_eq_zero.mp h) (by simpa using hne3)
      · exact h
    have hex : ∃ i : Fin 10, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨i, hvi⟩ := hex
    have hq := hquad i
    rw [hS0] at hq
    have hμ : μ ^ 2 + μ - 2 = 0 := by
      rcases mul_eq_zero.mp hq with h | h
      · exact h
      · exact absurd h hvi
    have hfac : (μ - 1) * (μ + 2) = 0 := by linarith
    have habs : |μ| ≤ 2 := by
      rcases mul_eq_zero.mp hfac with h | h
      · have h1 : μ = 1 := by linarith
        rw [h1]
        norm_num
      · have h2 : μ = -2 := by linarith
        rw [h2]
        norm_num
    have hsqrt : (1 : ℝ) ≤ Real.sqrt ((3 : ℝ) - 1) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    simp only [Nat.cast_ofNat]
    linarith
  · rintro ⟨v, hv_ne, hv_eq⟩
    have ⟨hsum, hquad⟩ := petersen_eigen_eqs hv_eq
    have hS0 : ∑ j : Fin 10, v j = 0 := by linarith
    apply hv_ne
    ext i
    simp only [Pi.zero_apply]
    have hq := hquad i
    rw [hS0] at hq
    linarith

/-! ### Section 2: Hypercube Graph Dichotomy -/

private lemma flipBit_lt {d : ℕ} (x : Fin (2 ^ d)) (i : Fin d) :
    x.val ^^^ (1 <<< i.val) < 2 ^ d := by
  apply Nat.xor_lt_two_pow x.isLt
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega) i.isLt

private def flipBit {d : ℕ} (x : Fin (2 ^ d)) (i : Fin d) : Fin (2 ^ d) :=
  ⟨x.val ^^^ (1 <<< i.val), flipBit_lt x i⟩

private lemma flipBit_involutive {d : ℕ} (i : Fin d) :
    Function.Involutive (fun x : Fin (2 ^ d) => flipBit x i) := by
  intro x
  ext
  simp [flipBit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma flipBit_injective {d : ℕ} (x : Fin (2 ^ d)) :
    Function.Injective (flipBit x) := by
  intro i j hij
  have hval : x.val ^^^ (1 <<< i.val) = x.val ^^^ (1 <<< j.val) := congrArg Fin.val hij
  have h2 : (1 <<< i.val) = (1 <<< j.val) := by
    have h3 := congrArg (fun n => x.val ^^^ n) hval
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using h3
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul] at h2
  exact Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) h2)

private lemma flipBit_testBit {d : ℕ} (x : Fin (2 ^ d)) (i j : Fin d) :
    (flipBit x i).val.testBit j.val =
      if i = j then !(x.val.testBit j.val) else x.val.testBit j.val := by
  simp only [flipBit, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h
    simp
  · have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq)
    simp [h, hne]

private lemma hypercube_adj_iff {d : ℕ} (x y : Fin (2 ^ d)) :
    (hypercubeGraph d).Adj x y ↔ ∃ i : Fin d, y = flipBit x i := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, Fin.ext ?_⟩
    simp only [flipBit]
    rw [hi, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    simp only [flipBit]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma hypercube_neighborFinset {d : ℕ} [DecidableRel (hypercubeGraph d).Adj]
    (x : Fin (2 ^ d)) :
    (hypercubeGraph d).neighborFinset x = Finset.univ.image (flipBit x) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, hypercube_adj_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

private lemma hypercube_isKRegular (d : ℕ) : IsKRegular (hypercubeGraph d) d := by
  let _ := Classical.decRel (hypercubeGraph d).Adj
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hypercube_neighborFinset,
    Finset.card_image_of_injective _ (flipBit_injective x), Finset.card_univ, Fintype.card_fin]

private def walshBit {d : ℕ} (S x : Fin (2 ^ d)) (i : Fin d) : ℝ :=
  if S.val.testBit i.val ∧ x.val.testBit i.val then (-1 : ℝ) else 1

private def walsh {d : ℕ} (S x : Fin (2 ^ d)) : ℝ :=
  ∏ i : Fin d, walshBit S x i

private def hammingWeight {d : ℕ} (S : Fin (2 ^ d)) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => S.val.testBit i.val)).card

private lemma walsh_comm {d : ℕ} (S x : Fin (2 ^ d)) : walsh S x = walsh x S := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [walshBit, and_comm]

private lemma walsh_mul_self {d : ℕ} (S x : Fin (2 ^ d)) : walsh S x * walsh S x = 1 := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  simp only [walshBit]
  split_ifs <;> norm_num

private lemma walsh_flipBit {d : ℕ} (S x : Fin (2 ^ d)) (i : Fin d) :
    walsh S (flipBit x i) =
      (if S.val.testBit i.val then (-1 : ℝ) else 1) * walsh S x := by
  simp only [walsh]
  rw [← Finset.mul_prod_erase Finset.univ (walshBit S (flipBit x i)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (walshBit S x) (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, walshBit S (flipBit x i) j =
      ∏ j ∈ Finset.univ.erase i, walshBit S x j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [walshBit, flipBit_testBit, hij, ↓reduceIte]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [walshBit, flipBit_testBit, ↓reduceIte]
  cases S.val.testBit i.val <;> cases x.val.testBit i.val <;> norm_num

private lemma walsh_mulVec {d : ℕ} (S : Fin (2 ^ d)) :
    (letI := Classical.decRel (hypercubeGraph d).Adj;
      ((hypercubeGraph d).adjMatrix ℝ).mulVec (walsh S) =
        ((d : ℝ) - 2 * (hammingWeight S : ℝ)) • walsh S) := by
  let _ := Classical.decRel (hypercubeGraph d).Adj
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsum_nbr :
      ∑ y : Fin (2 ^ d), ((hypercubeGraph d).adjMatrix ℝ) x y * walsh S y =
      ∑ y ∈ (hypercubeGraph d).neighborFinset x, walsh S y := by
    have hfilt : (Finset.univ.filter (fun y : Fin (2 ^ d) => (hypercubeGraph d).Adj x y)) =
        (hypercubeGraph d).neighborFinset x := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [← hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [hsum_nbr, hypercube_neighborFinset, Finset.sum_image (fun a _ b _ h => flipBit_injective x h)]
  have hstep : ∑ i : Fin d, walsh S (flipBit x i) =
      (∑ i : Fin d, if S.val.testBit i.val then (-1 : ℝ) else 1) * walsh S x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact walsh_flipBit S x i
  rw [hstep]
  congr 1
  have hterm : ∑ i : Fin d, (if S.val.testBit i.val then (-1 : ℝ) else 1) =
      ∑ i : Fin d, ((1 : ℝ) - 2 * (if S.val.testBit i.val then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  simp only [hammingWeight, Finset.sum_boole]

private lemma exists_diff_bit {d : ℕ} {S T : Fin (2 ^ d)} (hne : S ≠ T) :
    ∃ i : Fin d, S.val.testBit i.val ≠ T.val.testBit i.val := by
  by_contra hall
  push Not at hall
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact hall ⟨k, hk⟩
  · have hle : d ≤ k := Nat.le_of_not_lt hk
    have hS : S.val < 2 ^ k := lt_of_lt_of_le S.isLt (Nat.pow_le_pow_right (by omega) hle)
    have hT : T.val < 2 ^ k := lt_of_lt_of_le T.isLt (Nat.pow_le_pow_right (by omega) hle)
    rw [Nat.testBit_lt_two_pow hS, Nat.testBit_lt_two_pow hT]

private lemma walsh_ortho {d : ℕ} (S T : Fin (2 ^ d)) :
    ∑ x : Fin (2 ^ d), walsh S x * walsh T x = if S = T then (2 ^ d : ℝ) else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have h1 : ∑ x : Fin (2 ^ d), walsh S x * walsh S x = ∑ _x : Fin (2 ^ d), (1 : ℝ) :=
      Finset.sum_congr rfl (fun x _ => walsh_mul_self S x)
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · simp only [hST, ↓reduceIte]
    obtain ⟨i, hi⟩ := exists_diff_bit hST
    let e : Fin (2 ^ d) ≃ Fin (2 ^ d) := (flipBit_involutive i).toPerm (fun x => flipBit x i)
    have hsum_eq : ∑ x : Fin (2 ^ d), walsh S (flipBit x i) * walsh T (flipBit x i) =
        ∑ x : Fin (2 ^ d), walsh S x * walsh T x :=
      Fintype.sum_equiv e (fun x => walsh S (flipBit x i) * walsh T (flipBit x i))
        (fun x => walsh S x * walsh T x) (fun _ => rfl)
    have hneg : ∑ x : Fin (2 ^ d), walsh S (flipBit x i) * walsh T (flipBit x i) =
        -(∑ x : Fin (2 ^ d), walsh S x * walsh T x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [walsh_flipBit S x i, walsh_flipBit T x i]
      cases hS : S.val.testBit i.val <;> cases hT : T.val.testBit i.val
      · exact absurd (hS.trans hT.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · exact absurd (hS.trans hT.symm) hi
    linarith

private lemma hypercube_eigenvalue_form {d : ℕ} {μ : ℝ}
    (hμ : IsAdjEigenvalue (hypercubeGraph d) μ) :
    ∃ S : Fin (2 ^ d), μ = (d : ℝ) - 2 * (hammingWeight S : ℝ) := by
  let _ := Classical.decRel (hypercubeGraph d).Adj
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  have hparseval :
      ∑ S : Fin (2 ^ d), (∑ x : Fin (2 ^ d), walsh S x * v x) ^ 2 =
      (2 ^ d : ℝ) * ∑ x : Fin (2 ^ d), (v x) ^ 2 := by
    have h1 : ∀ S : Fin (2 ^ d),
        (∑ x : Fin (2 ^ d), walsh S x * v x) ^ 2 =
        ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d), (v x * v y) * (walsh x S * walsh y S) := by
      intro S
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [walsh_comm S x, walsh_comm S y]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ x : Fin (2 ^ d), ∑ S : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
        (v x * v y) * (walsh x S * walsh y S) =
        ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d),
          (v x * v y) * ∑ S : Fin (2 ^ d), walsh x S * walsh y S := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [walsh_ortho]
    have h3 : ∑ y : Fin (2 ^ d), v x * v y * (if x = y then (2 ^ d : ℝ) else 0) =
        ∑ y : Fin (2 ^ d), if y = x then (2 ^ d : ℝ) * (v x) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : x = y
      · subst hxy
        simp [sq, mul_comm]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    rw [h3]
    simp
  have hpos : 0 < ∑ x : Fin (2 ^ d), (v x) ^ 2 := by
    have hex : ∃ x₀ : Fin (2 ^ d), v x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hsq_pos : 0 < (v x₀) ^ 2 := sq_pos_of_ne_zero hx₀
    have hle : (v x₀) ^ 2 ≤ ∑ x : Fin (2 ^ d), (v x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (v x)) (Finset.mem_univ x₀)
    linarith
  have hsum_pos : 0 < ∑ S : Fin (2 ^ d), (∑ x : Fin (2 ^ d), walsh S x * v x) ^ 2 := by
    rw [hparseval]
    exact mul_pos (by positivity) hpos
  have hexS : ∃ S : Fin (2 ^ d), ∑ x : Fin (2 ^ d), walsh S x * v x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ S : Fin (2 ^ d), (∑ x : Fin (2 ^ d), walsh S x * v x) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro S _
      rw [hall S]
      norm_num
    linarith
  obtain ⟨S, hS_ne⟩ := hexS
  refine ⟨S, ?_⟩
  set A := (hypercubeGraph d).adjMatrix ℝ
  have hsym : ∀ x y : Fin (2 ^ d), A x y = A y x := by
    intro x y
    change (if (hypercubeGraph d).Adj x y then (1 : ℝ) else 0) =
      if (hypercubeGraph d).Adj y x then (1 : ℝ) else 0
    simp [SimpleGraph.adj_comm]
  have hinner_rhs : ∑ x : Fin (2 ^ d), walsh S x * (A.mulVec v) x =
      μ * ∑ x : Fin (2 ^ d), walsh S x * v x := by
    rw [hv_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hinner_lhs : ∑ x : Fin (2 ^ d), walsh S x * (A.mulVec v) x =
      ((d : ℝ) - 2 * (hammingWeight S : ℝ)) * ∑ y : Fin (2 ^ d), walsh S y * v y := by
    have hsw : ∑ x : Fin (2 ^ d), walsh S x * (A.mulVec v) x =
        ∑ y : Fin (2 ^ d), (A.mulVec (walsh S)) y * v y := by
      calc ∑ x : Fin (2 ^ d), walsh S x * ∑ y : Fin (2 ^ d), A x y * v y
          = ∑ x : Fin (2 ^ d), ∑ y : Fin (2 ^ d), walsh S x * (A x y * v y) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
        _ = ∑ y : Fin (2 ^ d), ∑ x : Fin (2 ^ d), (A y x * walsh S x) * v y := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro y _
              apply Finset.sum_congr rfl
              intro x _
              rw [hsym x y]
              ring
        _ = ∑ y : Fin (2 ^ d), (∑ x : Fin (2 ^ d), A y x * walsh S x) * v y := by
              apply Finset.sum_congr rfl
              intro y _
              rw [Finset.sum_mul]
    rw [hsw, walsh_mulVec S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have heq : (μ - ((d : ℝ) - 2 * (hammingWeight S : ℝ))) *
      ∑ x : Fin (2 ^ d), walsh S x * v x = 0 := by
    linarith
  rcases mul_eq_zero.mp heq with h | h
  · linarith
  · exact absurd h hS_ne

private lemma walsh_ne_zero {d : ℕ} (S : Fin (2 ^ d)) : walsh S ≠ 0 := by
  intro h
  have h0 : walsh S ⟨0, Nat.two_pow_pos d⟩ = 0 := congrFun h ⟨0, Nat.two_pow_pos d⟩
  have h1 : walsh S ⟨0, Nat.two_pow_pos d⟩ = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [walshBit]
  linarith

theorem hypercube_ramanujan_iff :
    ∀ d : ℕ, 1 ≤ d → (IsRamanujan d (hypercubeGraph d) ↔ d ≤ 6) := by
  intro d hd
  constructor
  · intro hRam
    by_contra hgt
    have hd7 : 7 ≤ d := by omega
    have h1lt : 1 < 2 ^ d := by
      have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
    let S : Fin (2 ^ d) := ⟨1, h1lt⟩
    have hwt : hammingWeight S = 1 := by
      have hfilt : Finset.univ.filter (fun i : Fin d => (1 : ℕ).testBit i.val) =
          {⟨0, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hbit
          have h0 : i.val = 0 := by
            by_contra hne
            have hge : 1 ≤ i.val := Nat.pos_of_ne_zero hne
            have hlt : 1 < 2 ^ i.val := by
              have h2 : 2 ^ 1 ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) hge
              omega
            rw [Nat.testBit_lt_two_pow hlt] at hbit
            exact Bool.false_ne_true hbit
          exact Fin.ext h0
        · rintro rfl
          simp
      simp only [hammingWeight, S, hfilt, Finset.card_singleton]
    have heig : IsAdjEigenvalue (hypercubeGraph d) ((d : ℝ) - 2) := by
      refine ⟨walsh S, walsh_ne_zero S, ?_⟩
      have hmv := walsh_mulVec S
      rw [hwt] at hmv
      simpa using hmv
    have hd_real : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd7
    have hbd := hRam.2 ((d : ℝ) - 2) heig (by linarith) (by linarith)
    have habs : |(d : ℝ) - 2| = (d : ℝ) - 2 := abs_of_nonneg (by linarith)
    rw [habs] at hbd
    have hsq : ((d : ℝ) - 2) ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
    have hsqrt_sq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 = 4 * ((d : ℝ) - 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hsqrt_sq] at hsq
    nlinarith
  · intro hd6
    refine ⟨hypercube_isKRegular d, ?_⟩
    intro μ hμ hne hneneg
    obtain ⟨S, rfl⟩ := hypercube_eigenvalue_form hμ
    have hm_le : hammingWeight S ≤ d := by
      calc hammingWeight S ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := by simp
    have hm_pos : 1 ≤ hammingWeight S := by
      by_contra h0
      have hm0 : hammingWeight S = 0 := by omega
      apply hne
      simp [hm0]
    have hm_lt : hammingWeight S ≤ d - 1 := by
      by_contra hge
      have hmd : hammingWeight S = d := by omega
      apply hneneg
      rw [hmd]
      ring
    have hd2 : 2 ≤ d := by omega
    have hm_real_lo : (1 : ℝ) ≤ (hammingWeight S : ℝ) := by exact_mod_cast hm_pos
    have hm_real_hi : (hammingWeight S : ℝ) ≤ (d : ℝ) - 1 := by
      have h1 : hammingWeight S + 1 ≤ d := by omega
      have h2 : (hammingWeight S : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
      linarith
    have habs : |(d : ℝ) - 2 * (hammingWeight S : ℝ)| ≤ (d : ℝ) - 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hd2_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hd6_real : (d : ℝ) ≤ (6 : ℝ) := by exact_mod_cast hd6
    have hsq : ((d : ℝ) - 2) ^ 2 ≤ 4 * ((d : ℝ) - 1) := by
      have hprod : ((d : ℝ) - 2) * ((d : ℝ) - 6) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hstep : (d : ℝ) - 2 ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
      have hle_sqrt : (d : ℝ) - 2 ≤ Real.sqrt (4 * ((d : ℝ) - 1)) := by
        rw [Real.le_sqrt (by linarith) (by linarith)]
        exact hsq
      have h4 : Real.sqrt (4 * ((d : ℝ) - 1)) = 2 * Real.sqrt ((d : ℝ) - 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq4]
      linarith
    linarith

end OMA.S_mo_438200.Part7

theorem OMA.solution : type_of% @OMA.S_mo_438200.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_438200.Part1.regular_spectral_fundamentals
  · exact OMA.S_mo_438200.Part2.alon_boppana_nilli
  · exact OMA.S_mo_438200.Part3.complete_graph_ramanujan
  · exact OMA.S_mo_438200.Part3.complete_bipartite_ramanujan
  · exact OMA.S_mo_438200.Part3.cycle_graph_ramanujan
  · exact OMA.S_mo_438200.Part4.paley_ramanujan_family
  · exact OMA.S_mo_438200.Part5.projective_plane_ramanujan_family
  · exact OMA.S_mo_438200.Part6.bilu_linial_two_lift_ramanujan
  · exact ⟨OMA.S_mo_438200.Part7.petersen_ramanujan_nonbipartite,
      OMA.S_mo_438200.Part7.hypercube_ramanujan_iff⟩
