import OMAStatements.S_randic_energy_trees_sun
import Mathlib

/-!
Reduction to the trees of large rank and large Randic index.

Let r be the rank of the Randic matrix of a tree T on n vertices and t the trace of its square
(twice the sum of 1/(d_u d_v) over the edges). Since 1 and -1 are eigenvalues, Cauchy-Schwarz on the
other r - 2 nonzero eigenvalues gives RE(T) <= 2 + sqrt((r - 2)(t - 2)).
The sun on 2p + 1 vertices has 1/sqrt2 and -1/sqrt2 with multiplicity at least p - 1, and the balanced
double sun on n >= 6 vertices has them with multiplicity at least n/2 - 3. So
RE(sun) >= 2 + sqrt2 (p - 1) and RE(double sun) >= 2 + sqrt2 (n/2 - 3).
Hence the conjecture holds for every tree with (r - 2)(t - 2) <= 2 (p - 1)^2 (n odd), respectively
<= (n - 6)^2 / 2 (n even). H1 and H2 are what remains: odd and even trees beyond these bounds.

The Cauchy-Schwarz bound is known (Allem, Molina, Pastine, arXiv 1811.08776, Corollary 3.4).
-/

namespace OMA.R_randic_energy_trees_sun_R1

open Matrix

open Classical in
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∀ T : SimpleGraph (Fin n), T.IsTree →
    2 * ((((n - 1) / 2 : ℕ) : ℝ) - 1) ^ 2 <
      (((Matrix.of fun i j : Fin n =>
          if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0).rank : ℝ) - 2) *
      ((∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j then 1 / ((T.degree i : ℝ) * T.degree j) else 0) - 2) →
    OMA.S_randic_energy_trees_sun.randicEnergy T ≤
      OMA.S_randic_energy_trees_sun.randicEnergy (OMA.S_randic_energy_trees_sun.sun n ((n - 1) / 2))

open Classical in
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n → ∀ T : SimpleGraph (Fin n), T.IsTree →
    (n < 6 ∨ ((n : ℝ) - 6) ^ 2 <
      2 * ((((Matrix.of fun i j : Fin n =>
          if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0).rank : ℝ) - 2) *
      ((∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j then 1 / ((T.degree i : ℝ) * T.degree j) else 0) - 2))) →
    OMA.S_randic_energy_trees_sun.randicEnergy T ≤ OMA.S_randic_energy_trees_sun.randicEnergy
      (OMA.S_randic_energy_trees_sun.doubleSun n ((n - 2 + 3) / 4) ((n - 2) / 4))

section spectral

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)

include hM

lemma energy_eq : (M.charpoly.roots.map fun x => |x|).sum = ∑ i, |hM.eigenvalues i| := by
  rw [hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

lemma sum_sq_eig : ∑ i, hM.eigenvalues i ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  have h2 : (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : M j i = M i j := by
      have := hM.apply i j
      simpa using this
    rw [hs, sq]
  have h1 : (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
    have hsp := hM.spectral_theorem
    have e : M * M = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ hM.eigenvalues) * diagonal (RCLike.ofReal ∘ hM.eigenvalues)) := by
      rw [map_mul, ← hsp]
    rw [e, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, diagonal_mul_diagonal, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [← h1, h2]

lemma exists_eig {v : Fin n → ℝ} {c : ℝ} (hv : v ≠ 0) (h : M *ᵥ v = c • v) :
    ∃ i, hM.eigenvalues i = c := by
  have hc : c ∈ spectrum ℝ M := by
    rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, h]
  rw [hM.spectrum_real_eq_range_eigenvalues] at hc
  exact hc

lemma card_eig {k : ℕ} (v : Fin k → Fin n → ℝ) (c : ℝ) (hli : LinearIndependent ℝ v)
    (h : ∀ i, M *ᵥ v i = c • v i) :
    k ≤ (Finset.univ.filter fun i => hM.eigenvalues i = c).card := by
  have hrank : (M - c • 1).rank = Fintype.card {i // hM.eigenvalues i - c ≠ 0} := by
    have e : M - c • 1 = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (diagonal fun i => hM.eigenvalues i - c) := by
      have d : (diagonal fun i => hM.eigenvalues i - c)
          = diagonal (RCLike.ofReal ∘ hM.eigenvalues) - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [d, map_sub, map_smul, map_one, ← hM.spectral_theorem]
    rw [e, Unitary.conjStarAlgAut_apply]
    have hU : IsUnit (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).det :=
      Matrix.UnitaryGroup.det_isUnit _
    have hU' : IsUnit (star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).det := by
      rw [star_eq_conjTranspose, det_conjTranspose]
      exact hU.star
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU',
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal]
  have hker : k ≤ Module.finrank ℝ (LinearMap.ker (M - c • 1).mulVecLin) := by
    have hmem : ∀ i, v i ∈ LinearMap.ker (M - c • 1).mulVecLin := by
      intro i
      simp [h i]
    have hli' : LinearIndependent ℝ
        (fun i => (⟨v i, hmem i⟩ : LinearMap.ker (M - c • 1).mulVecLin)) :=
      LinearIndependent.of_comp (LinearMap.ker (M - c • 1).mulVecLin).subtype hli
    simpa using hli'.fintype_card_le_finrank
  have hsum := LinearMap.finrank_range_add_finrank_ker (M - c • 1).mulVecLin
  have hr : Module.finrank ℝ (LinearMap.range (M - c • 1).mulVecLin) = (M - c • 1).rank := rfl
  rw [hr, hrank, Module.finrank_fin_fun] at hsum
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => hM.eigenvalues i = c)
  have hc : Fintype.card {i // hM.eigenvalues i - c ≠ 0}
      = (Finset.univ.filter fun i => ¬ hM.eigenvalues i = c).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp [sub_eq_zero]
  rw [hc] at hsum
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- Cauchy-Schwarz once the eigenvalues 1 and -1 are set aside. -/
lemma energy_upper {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h1 : M *ᵥ v = (1 : ℝ) • v)
    (h2 : M *ᵥ w = (-1 : ℝ) • w) (B : ℝ) (hB : 0 ≤ B)
    (hcrit : ((M.rank : ℝ) - 2) * ((∑ i, ∑ j, M i j ^ 2) - 2) ≤ B ^ 2) :
    ∑ i, |hM.eigenvalues i| ≤ 2 + B := by
  obtain ⟨a, ha⟩ := exists_eig hM hv h1
  obtain ⟨b, hb⟩ := exists_eig hM hw h2
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    norm_num at ha
  set S := Finset.univ.filter fun i => hM.eigenvalues i ≠ 0 with hS
  have haS : a ∈ S := by simp [hS, ha]
  have hbS : b ∈ S.erase a := by
    rw [Finset.mem_erase]
    exact ⟨hab.symm, by simp [hS, hb]⟩
  have hcard : M.rank = S.card := by
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsplit : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ i, f (hM.eigenvalues i)
        = f 1 + f (-1) + ∑ i ∈ (S.erase a).erase b, f (hM.eigenvalues i) := by
    intro f f0
    have e : ∑ i, f (hM.eigenvalues i) = ∑ i ∈ S, f (hM.eigenvalues i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have : hM.eigenvalues i = 0 := by simpa [hS] using hi
      rw [this, f0]
    rw [e, ← Finset.add_sum_erase _ _ haS, ← Finset.add_sum_erase _ _ hbS, ha, hb, add_assoc]
  have e1 := hsplit (fun x => |x|) abs_zero
  have e2 := hsplit (fun x => x ^ 2) (by norm_num)
  set R := (S.erase a).erase b with hR
  have hRc : ((R.card : ℝ)) = (M.rank : ℝ) - 2 := by
    have h3 : R.card + 2 = S.card := by
      have x := Finset.card_erase_add_one hbS
      have y := Finset.card_erase_add_one haS
      rw [hR]
      omega
    have h4 : (R.card : ℝ) + 2 = (S.card : ℝ) := by exact_mod_cast h3
    rw [hcard]
    linarith
  have hsq : ∑ i ∈ R, hM.eigenvalues i ^ 2 = (∑ i, ∑ j, M i j ^ 2) - 2 := by
    rw [← sum_sq_eig hM, e2]
    ring
  have cs := sq_sum_le_card_mul_sum_sq (s := R) (f := fun i => |hM.eigenvalues i|)
  simp only [sq_abs] at cs
  rw [hsq, hRc] at cs
  have hle : ∑ i ∈ R, |hM.eigenvalues i| ≤ B :=
    le_of_sq_le_sq (cs.trans hcrit) hB
  rw [e1]
  norm_num
  linarith

/-- Lower bound from the eigenvalues 1, -1 and two families of eigenvectors for c and -c. -/
lemma energy_lower {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (h1 : M *ᵥ v = (1 : ℝ) • v)
    (h2 : M *ᵥ w = (-1 : ℝ) • w) {k : ℕ} (x y : Fin k → Fin n → ℝ) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c < 1) (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hxe : ∀ i, M *ᵥ x i = c • x i) (hye : ∀ i, M *ᵥ y i = (-c) • y i) :
    2 + 2 * c * k ≤ ∑ i, |hM.eigenvalues i| := by
  obtain ⟨a, ha⟩ := exists_eig hM hv h1
  obtain ⟨b, hb⟩ := exists_eig hM hw h2
  have cx := card_eig hM x c hx hxe
  have cy := card_eig hM y (-c) hy hye
  set P := Finset.univ.filter fun i => hM.eigenvalues i = c with hP
  set Q := Finset.univ.filter fun i => hM.eigenvalues i = -c with hQ
  have haP : a ∉ P := by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, ha]
    exact hc1.ne'
  have haQ : a ∉ Q := by
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, ha]
    intro h; linarith
  have hbP : b ∉ P := by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hb]
    intro h; linarith
  have hbQ : b ∉ Q := by
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and, hb]
    intro h; linarith
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    norm_num at ha
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [hP, hQ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    linarith
  have hsub : insert a (insert b (P ∪ Q)) ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |hM.eigenvalues i|) hsub
    (fun i _ _ => abs_nonneg _)
  have h3 : a ∉ insert b (P ∪ Q) := by simp [hab, haP, haQ]
  have h4 : b ∉ P ∪ Q := by simp [hbP, hbQ]
  rw [Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_union hPQ, ha, hb] at hle
  have sP : ∑ i ∈ P, |hM.eigenvalues i| = P.card * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c), Finset.sum_const, nsmul_eq_mul]
    intro i hi
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi, abs_of_pos hc0]
  have sQ : ∑ i ∈ Q, |hM.eigenvalues i| = Q.card * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c), Finset.sum_const, nsmul_eq_mul]
    intro i hi
    simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi, abs_neg, abs_of_pos hc0]
  rw [sP, sQ] at hle
  norm_num at hle
  have kx : (k : ℝ) * c ≤ P.card * c := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cx) hc0.le
  have ky : (k : ℝ) * c ≤ Q.card * c := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cy) hc0.le
  linarith

end spectral

section graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma rm_herm : ((Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply, star_trivial, G.adj_comm j i, mul_comm (G.degree j : ℝ)]

lemma rm_sq : ∑ i, ∑ j, (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) i j ^ 2
    = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then 1 / ((G.degree i : ℝ) * G.degree j) else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply]
  split
  · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  · simp

/-- The vector with entries s i * sqrt(d i) is an eigenvector for e when s alternates by e. -/
lemma perron (hd : ∀ i, 0 < G.degree i) (s : Fin n → ℝ) (e : ℝ)
    (hs : ∀ i j, G.Adj i j → s j = e * s i) :
    (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) *ᵥ (fun i => s i * Real.sqrt (G.degree i)) = e • fun i => s i * Real.sqrt (G.degree i) := by
  funext i
  have hi : (0 : ℝ) < G.degree i := by exact_mod_cast hd i
  have si : 0 < Real.sqrt (G.degree i) := Real.sqrt_pos.2 hi
  have key : ∀ j, (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) i j * (s j * Real.sqrt (G.degree j))
      = if G.Adj i j then e * s i / Real.sqrt (G.degree i) else 0 := by
    intro j
    simp only [Matrix.of_apply]
    split
    · rename_i h
      have hj : (0 : ℝ) < G.degree j := by exact_mod_cast hd j
      have sj : 0 < Real.sqrt (G.degree j) := Real.sqrt_pos.2 hj
      rw [hs i j h, Real.sqrt_mul hi.le]
      field_simp
    · simp
  simp only [Matrix.mulVec, dotProduct, key, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hsq := Real.sq_sqrt hi.le
  field_simp
  rw [hsq]
  ring

/-- Eigenvectors 1 and -1 of a graph with a 2-colouring and no isolated vertex. -/
lemma pm_one (hn : 0 < n) (hd : ∀ i, 0 < G.degree i) (col : G.Coloring (Fin 2)) :
    ∃ v w : Fin n → ℝ, v ≠ 0 ∧ w ≠ 0 ∧ (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) *ᵥ v = (1 : ℝ) • v ∧ (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) *ᵥ w = (-1 : ℝ) • w := by
  let s : Fin n → ℝ := fun i => if col i = 0 then 1 else -1
  have hs : ∀ i j, G.Adj i j → s j = (-1) * s i := by
    intro i j h
    have hne := col.valid h
    have two : ∀ a b : Fin 2, a ≠ b →
        (if b = 0 then (1 : ℝ) else -1) = (-1) * (if a = 0 then 1 else -1) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    exact two _ _ hne
  have nz : ∀ t : Fin n → ℝ, (∀ i, t i ≠ 0) →
      (fun i => t i * Real.sqrt (G.degree i)) ≠ 0 := by
    intro t ht h
    have h0 := congrFun h ⟨0, hn⟩
    have : (0 : ℝ) < G.degree ⟨0, hn⟩ := by exact_mod_cast hd _
    exact mul_ne_zero (ht _) (Real.sqrt_pos.2 this).ne' h0
  refine ⟨_, _, nz (fun _ => 1) (fun _ => one_ne_zero), nz s (fun i => ?_),
    perron G hd _ 1 (fun _ _ _ => by ring), perron G hd s (-1) hs⟩
  simp only [s]
  split <;> norm_num

lemma branch_col {h m l : Fin n} (b : (h ≠ l ∧
      (∀ j, G.Adj m j ↔ j = h ∨ j = l) ∧
      (∀ j, G.Adj l j ↔ j = m))) (j : Fin n) :
    (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) j m = (if j = h then 1 / Real.sqrt ((G.degree h : ℝ) * 2) else 0)
        + (if j = l then 1 / Real.sqrt 2 else 0) ∧
    (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) j l = (if j = m then 1 / Real.sqrt 2 else 0) := by
  obtain ⟨hne, hm, hl⟩ := b
  have dm : G.degree m = 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    have : G.neighborFinset m = {h, l} := by
      ext j
      simp [hm]
    rw [this, Finset.card_pair hne]
  have dl : G.degree l = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have : G.neighborFinset l = {m} := by
      ext j
      simp [hl]
    rw [this, Finset.card_singleton]
  constructor
  · simp only [Matrix.of_apply, G.adj_comm j m, hm, dm]
    by_cases h1 : j = h
    · subst h1
      simp [hne]
    · by_cases h2 : j = l
      · subst h2
        simp [h1, dl]
      · simp [h1, h2]
  · simp only [Matrix.of_apply, G.adj_comm j l, hl, dl]
    by_cases h1 : j = m
    · subst h1
      simp [dm]
    · simp [h1]

lemma branch_vec {h m l m' l' : Fin n} (b : (h ≠ l ∧
      (∀ j, G.Adj m j ↔ j = h ∨ j = l) ∧
      (∀ j, G.Adj l j ↔ j = m))) (b' : (h ≠ l' ∧
      (∀ j, G.Adj m' j ↔ j = h ∨ j = l') ∧
      (∀ j, G.Adj l' j ↔ j = m'))) (s : ℝ)
    (hs : s * s = 1) :
    (Matrix.of fun i j : Fin n =>
        if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0) *ᵥ (Pi.single m 1 + Pi.single l s - Pi.single m' 1 - Pi.single l' s)
      = (s * (1 / Real.sqrt 2)) •
        (Pi.single m 1 + Pi.single l s - Pi.single m' 1 - Pi.single l' s) := by
  funext j
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_single, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, op_smul_eq_smul]
  rw [(branch_col G b j).1, (branch_col G b j).2, (branch_col G b' j).1, (branch_col G b' j).2]
  simp only [Pi.single_apply]
  generalize 1 / Real.sqrt ((G.degree h : ℝ) * 2) = α
  generalize 1 / Real.sqrt 2 = β
  have e : ∀ x y z w : ℝ,
      s * β * (x + s * y - z - s * w) = β * y + s * β * x - β * w - s * β * z := by
    intro x y z w
    linear_combination (β * y - β * w) * hs
  have f : ∀ (p : Prop) [Decidable p], (if p then s else 0) = s * (if p then 1 else 0) := by
    intro p _
    split <;> simp
  have g : ∀ (p : Prop) [Decidable p], (if p then β else 0) = β * (if p then 1 else 0) := by
    intro p _
    split <;> simp
  simp only [f (j = l), f (j = l'), g (j = l), g (j = l'), g (j = m), g (j = m')]
  rw [e]
  ring

/-- Lower bound for a graph with k independent differences of pendant paths. -/
lemma sun_lower (hn : 0 < n) (hd : ∀ i, 0 < G.degree i) (col : G.Coloring (Fin 2))
    {k : ℕ} (h m l m' l' : Fin k → Fin n) (b : ∀ i, ((h i) ≠ (l i) ∧
      (∀ j, G.Adj (m i) j ↔ j = (h i) ∨ j = (l i)) ∧
      (∀ j, G.Adj (l i) j ↔ j = (m i))))
    (b' : ∀ i, ((h i) ≠ (l' i) ∧
      (∀ j, G.Adj (m' i) j ↔ j = (h i) ∨ j = (l' i)) ∧
      (∀ j, G.Adj (l' i) j ↔ j = (m' i)))) (hinj : Function.Injective m)
    (h1 : ∀ i j, m i ≠ l j) (h2 : ∀ i j, m i ≠ m' j) (h3 : ∀ i j, m i ≠ l' j) :
    2 + Real.sqrt 2 * k ≤ ∑ i, |(rm_herm G).eigenvalues i| := by
  obtain ⟨v, w, hv, hw, e1, e2⟩ := pm_one G hn hd col
  let x : ℝ → Fin k → Fin n → ℝ := fun s i =>
    Pi.single (m i) 1 + Pi.single (l i) s - Pi.single (m' i) 1 - Pi.single (l' i) s
  have li : ∀ s, LinearIndependent ℝ (x s) := by
    intro s
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrFun hg (m i)
    simp only [x, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul, Pi.zero_apply] at this
    rw [Finset.sum_eq_single i] at this
    · simpa [Pi.single_apply, h1 i i, h2 i i, h3 i i] using this
    · intro j _ hj
      have : m i ≠ m j := fun e => hj (hinj e).symm
      simp [this, h1 i j, h2 i j, h3 i j]
    · simp
  have s2 : 0 < Real.sqrt 2 := by positivity
  have sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one s2]
    nlinarith
  have := energy_lower (rm_herm G) hv hw e1 e2 (x 1) (x (-1)) (1 / Real.sqrt 2)
    (by positivity) c1 (li 1) (li (-1))
    (fun i => by
      have := branch_vec G (b i) (b' i) 1 (by norm_num)
      rwa [one_mul] at this)
    (fun i => by
      have := branch_vec G (b i) (b' i) (-1) (by norm_num)
      rwa [neg_one_mul] at this)
  have e : 2 * (1 / Real.sqrt 2) * (k : ℝ) = Real.sqrt 2 * k := by
    have : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      field_simp
      linarith
    rw [this]
  rw [e] at this
  exact this

end graph

lemma tree_col {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) :
    Nonempty (G.Coloring (Fin 2)) :=
  hG.isAcyclic.colorable_two

lemma conn_deg {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.Connected) (i : Fin n) : 0 < G.degree i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact hG.preconnected.degree_pos_of_nontrivial i

/-- The upper bound for trees, in the form used twice below. -/
lemma tree_upper {n : ℕ} (hn : 2 ≤ n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (B : ℝ) (hB : 0 ≤ B)
    (hcrit : ((((Matrix.of fun i j : Fin n =>
        if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0)).rank : ℝ) - 2) *
      ((∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j then 1 / ((T.degree i : ℝ) * T.degree j) else 0) - 2) ≤ B ^ 2) :
    ∑ i, |(rm_herm T).eigenvalues i| ≤ 2 + B := by
  obtain ⟨col⟩ := tree_col hT
  obtain ⟨v, w, hv, hw, e1, e2⟩ := pm_one T (by omega) (conn_deg hn hT.connected) col
  rw [← rm_sq] at hcrit
  exact energy_upper (rm_herm T) hv hw e1 e2 B hB hcrit

open Classical in
lemma sun_bound (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    2 + Real.sqrt 2 * (((n - 1) / 2 - 1 : ℕ) : ℝ) ≤
      (((Matrix.of fun i j : Fin n =>
        if (OMA.S_randic_energy_trees_sun.sun n ((n - 1) / 2)).Adj i j then 1 / Real.sqrt (((OMA.S_randic_energy_trees_sun.sun n ((n - 1) / 2)).degree i : ℝ) * (OMA.S_randic_energy_trees_sun.sun n ((n - 1) / 2)).degree j) else 0)).charpoly.roots.map
        fun x => |x|).sum := by
  set p := (n - 1) / 2 with hp
  have hnp : n = 2 * p + 1 := by
    obtain ⟨t, ht⟩ := ho
    omega
  set G := OMA.S_randic_energy_trees_sun.sun n p with hG
  have adj : ∀ a b : Fin n, G.Adj a b ↔ a.val ≠ b.val ∧
      (((a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ p) ∨ (1 ≤ a.val ∧ a.val ≤ p ∧ b.val = a.val + p)) ∨
       ((b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ p) ∨ (1 ≤ b.val ∧ b.val ≤ p ∧ a.val = b.val + p))) := by
    intro a b
    simp only [hG, OMA.S_randic_energy_trees_sun.sun, OMA.S_randic_energy_trees_sun.sunRel,
      SimpleGraph.fromRel_adj, Fin.val_ne_iff, zero_add]
  rw [energy_eq (rm_herm G)]
  have hd : ∀ i : Fin n, 0 < G.degree i := by
    intro i
    rw [G.degree_pos_iff_exists_adj]
    have : ∃ j : ℕ, j < n ∧ i.val ≠ j ∧
        (((i.val = 0 ∧ 1 ≤ j ∧ j ≤ p) ∨ (1 ≤ i.val ∧ i.val ≤ p ∧ j = i.val + p)) ∨
         ((j = 0 ∧ 1 ≤ i.val ∧ i.val ≤ p) ∨ (1 ≤ j ∧ j ≤ p ∧ i.val = j + p))) := by
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · exact ⟨1, by omega, by omega, by omega⟩
      by_cases h1 : i.val ≤ p
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨i.val - p, by omega, by omega, by omega⟩
    obtain ⟨j, hj, h⟩ := this
    exact ⟨⟨j, hj⟩, (adj i ⟨j, hj⟩).2 h⟩
  have col : G.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk
      (fun a => if a.val = 0 ∨ p < a.val then 0 else 1) (by
        intro a b h
        rw [adj] at h
        by_cases ha : a.val = 0 ∨ p < a.val
        · have hb : ¬ (b.val = 0 ∨ p < b.val) := by omega
          simp [ha, hb]
        · have hb : b.val = 0 ∨ p < b.val := by omega
          simp [ha, hb])
  have br : ∀ t : ℕ, (ht : t < p) →
      ((⟨0, by omega⟩ : Fin n) ≠ ⟨p + t + 1, by omega⟩ ∧
      (∀ j, G.Adj ⟨t + 1, by omega⟩ j ↔ j = ⟨0, by omega⟩ ∨ j = ⟨p + t + 1, by omega⟩) ∧
      (∀ j, G.Adj ⟨p + t + 1, by omega⟩ j ↔ j = ⟨t + 1, by omega⟩)) := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
  refine sun_lower G (by omega) hd col (k := p - 1) (fun _ => ⟨0, by omega⟩)
    (fun i => ⟨i.val + 1 + 1, by omega⟩) (fun i => ⟨p + (i.val + 1) + 1, by omega⟩)
    (fun _ => ⟨0 + 1, by omega⟩) (fun _ => ⟨p + 0 + 1, by omega⟩)
    (fun i => br (i.val + 1) (by omega)) (fun _ => br 0 (by omega)) ?_ ?_ ?_ ?_
  · intro i j h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro i j
    simp only [ne_eq, Fin.mk.injEq]
    omega
  · intro i j
    simp only [ne_eq, Fin.mk.injEq]
    omega
  · intro i j
    simp only [ne_eq, Fin.mk.injEq]
    omega

open Classical in
lemma double_bound (n : ℕ) (hn : 6 ≤ n) (he : Even n) :
    2 + Real.sqrt 2 * ((((n - 2 + 3) / 4 - 1) + ((n - 2) / 4 - 1) : ℕ) : ℝ) ≤
      (((Matrix.of fun i j : Fin n =>
        if (OMA.S_randic_energy_trees_sun.doubleSun n ((n - 2 + 3) / 4) ((n - 2) / 4)).Adj i j then 1 / Real.sqrt (((OMA.S_randic_energy_trees_sun.doubleSun n ((n - 2 + 3) / 4) ((n - 2) / 4)).degree i : ℝ) * (OMA.S_randic_energy_trees_sun.doubleSun n ((n - 2 + 3) / 4) ((n - 2) / 4)).degree j) else 0)).charpoly.roots.map
        fun x => |x|).sum := by
  set p := (n - 2 + 3) / 4 with hp
  set q := (n - 2) / 4 with hq
  have hnp : n = 2 * p + 2 * q + 2 := by
    obtain ⟨t, ht⟩ := he
    omega
  have p1 : 1 ≤ p := by omega
  have q1 : 1 ≤ q := by omega
  set G := OMA.S_randic_energy_trees_sun.doubleSun n p q with hG
  have adj : ∀ a b : Fin n, G.Adj a b ↔ a.val ≠ b.val ∧
      ((((a.val = 0 ∧ 1 ≤ b.val ∧ b.val ≤ p) ∨ (1 ≤ a.val ∧ a.val ≤ p ∧ b.val = a.val + p)) ∨
        ((a.val = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ b.val ∧ b.val ≤ 2 * p + 1 + q) ∨
          (2 * p + 1 + 1 ≤ a.val ∧ a.val ≤ 2 * p + 1 + q ∧ b.val = a.val + q)) ∨
        (a.val = 0 ∧ b.val = 2 * p + 1)) ∨
       (((b.val = 0 ∧ 1 ≤ a.val ∧ a.val ≤ p) ∨ (1 ≤ b.val ∧ b.val ≤ p ∧ a.val = b.val + p)) ∨
        ((b.val = 2 * p + 1 ∧ 2 * p + 1 + 1 ≤ a.val ∧ a.val ≤ 2 * p + 1 + q) ∨
          (2 * p + 1 + 1 ≤ b.val ∧ b.val ≤ 2 * p + 1 + q ∧ a.val = b.val + q)) ∨
        (b.val = 0 ∧ a.val = 2 * p + 1))) := by
    intro a b
    simp only [hG, OMA.S_randic_energy_trees_sun.doubleSun, OMA.S_randic_energy_trees_sun.sunRel,
      SimpleGraph.fromRel_adj, Fin.val_ne_iff, zero_add]
  rw [energy_eq (rm_herm G)]
  have hd : ∀ i : Fin n, 0 < G.degree i := by
    intro i
    rw [G.degree_pos_iff_exists_adj]
    have hi := i.isLt
    have mk : ∀ j : ℕ, (hj : j < n) → G.Adj i ⟨j, hj⟩ → ∃ w, G.Adj i w :=
      fun j hj h => ⟨⟨j, hj⟩, h⟩
    by_cases h0 : i.val = 0
    · exact mk 1 (by omega) ((adj _ _).2 (by dsimp only; omega))
    by_cases h1 : i.val ≤ p
    · exact mk 0 (by omega) ((adj _ _).2 (by dsimp only; omega))
    by_cases h2 : i.val ≤ 2 * p
    · exact mk (i.val - p) (by omega) ((adj _ _).2 (by dsimp only; omega))
    by_cases h3 : i.val = 2 * p + 1
    · exact mk 0 (by omega) ((adj _ _).2 (by dsimp only; omega))
    by_cases h4 : i.val ≤ 2 * p + 1 + q
    · exact mk (2 * p + 1) (by omega) ((adj _ _).2 (by dsimp only; omega))
    · exact mk (i.val - q) (by omega) ((adj _ _).2 (by dsimp only; omega))
  have col : G.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk
      (fun a => if a.val = 0 ∨ (p < a.val ∧ a.val ≤ 2 * p) ∨
          (2 * p + 1 < a.val ∧ a.val ≤ 2 * p + 1 + q) then 0 else 1) (by
        intro a b h
        rw [adj] at h
        have hb' := b.isLt
        have ha' := a.isLt
        by_cases ha : a.val = 0 ∨ (p < a.val ∧ a.val ≤ 2 * p) ∨
            (2 * p + 1 < a.val ∧ a.val ≤ 2 * p + 1 + q)
        · have hb : ¬ (b.val = 0 ∨ (p < b.val ∧ b.val ≤ 2 * p) ∨
              (2 * p + 1 < b.val ∧ b.val ≤ 2 * p + 1 + q)) := by omega
          simp only [if_pos ha, if_neg hb]
          decide
        · have hb : b.val = 0 ∨ (p < b.val ∧ b.val ≤ 2 * p) ∨
              (2 * p + 1 < b.val ∧ b.val ≤ 2 * p + 1 + q) := by omega
          simp only [if_neg ha, if_pos hb]
          decide)
  have brp : ∀ t : ℕ, (ht : t < p) →
      ((⟨0, by omega⟩ : Fin n) ≠ ⟨p + t + 1, by omega⟩ ∧
      (∀ j, G.Adj ⟨t + 1, by omega⟩ j ↔ j = ⟨0, by omega⟩ ∨ j = ⟨p + t + 1, by omega⟩) ∧
      (∀ j, G.Adj ⟨p + t + 1, by omega⟩ j ↔ j = ⟨t + 1, by omega⟩)) := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
  have brq : ∀ t : ℕ, (ht : t < q) →
      ((⟨2 * p + 1, by omega⟩ : Fin n) ≠ ⟨2 * p + 1 + q + t + 1, by omega⟩ ∧
      (∀ j, G.Adj ⟨2 * p + 1 + t + 1, by omega⟩ j ↔ j = ⟨2 * p + 1, by omega⟩ ∨ j = ⟨2 * p + 1 + q + t + 1, by omega⟩) ∧
      (∀ j, G.Adj ⟨2 * p + 1 + q + t + 1, by omega⟩ j ↔ j = ⟨2 * p + 1 + t + 1, by omega⟩)) := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
    · intro j
      have := j.isLt
      simp only [adj, Fin.ext_iff]
      omega
  let e : Fin ((p - 1) + (q - 1)) ≃ Fin (p - 1) ⊕ Fin (q - 1) := finSumFinEquiv.symm
  let h : Fin (p - 1) ⊕ Fin (q - 1) → Fin n :=
    Sum.elim (fun _ => ⟨0, by omega⟩) (fun _ => ⟨2 * p + 1, by omega⟩)
  let m : Fin (p - 1) ⊕ Fin (q - 1) → Fin n :=
    Sum.elim (fun i => ⟨i.val + 1 + 1, by omega⟩) (fun i => ⟨2 * p + 1 + (i.val + 1) + 1, by omega⟩)
  let l : Fin (p - 1) ⊕ Fin (q - 1) → Fin n :=
    Sum.elim (fun i => ⟨p + (i.val + 1) + 1, by omega⟩)
      (fun i => ⟨2 * p + 1 + q + (i.val + 1) + 1, by omega⟩)
  let m' : Fin (p - 1) ⊕ Fin (q - 1) → Fin n :=
    Sum.elim (fun _ => ⟨0 + 1, by omega⟩) (fun _ => ⟨2 * p + 1 + 0 + 1, by omega⟩)
  let l' : Fin (p - 1) ⊕ Fin (q - 1) → Fin n :=
    Sum.elim (fun _ => ⟨p + 0 + 1, by omega⟩) (fun _ => ⟨2 * p + 1 + q + 0 + 1, by omega⟩)
  have b : ∀ s, ((h s) ≠ (l s) ∧
      (∀ j, G.Adj (m s) j ↔ j = (h s) ∨ j = (l s)) ∧
      (∀ j, G.Adj (l s) j ↔ j = (m s))) := by
    rintro (i | i)
    · exact brp (i.val + 1) (by omega)
    · exact brq (i.val + 1) (by omega)
  have b' : ∀ s, ((h s) ≠ (l' s) ∧
      (∀ j, G.Adj (m' s) j ↔ j = (h s) ∨ j = (l' s)) ∧
      (∀ j, G.Adj (l' s) j ↔ j = (m' s))) := by
    rintro (i | i)
    · exact brp 0 (by omega)
    · exact brq 0 (by omega)
  have inj : Function.Injective m := by
    rintro (i | i) (j | j) hij <;> simp only [m, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hij
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have n1 : ∀ s u, m s ≠ l u := by
    rintro (i | i) (j | j) <;>
      simp only [m, l, Sum.elim_inl, Sum.elim_inr, ne_eq, Fin.mk.injEq] <;> omega
  have n2 : ∀ s u, m s ≠ m' u := by
    rintro (i | i) (j | j) <;>
      simp only [m, m', Sum.elim_inl, Sum.elim_inr, ne_eq, Fin.mk.injEq] <;> omega
  have n3 : ∀ s u, m s ≠ l' u := by
    rintro (i | i) (j | j) <;>
      simp only [m, l', Sum.elim_inl, Sum.elim_inr, ne_eq, Fin.mk.injEq] <;> omega
  exact sun_lower G (by omega) hd col (k := (p - 1) + (q - 1)) (h ∘ e) (m ∘ e) (l ∘ e) (m' ∘ e)
    (l' ∘ e) (fun i => b (e i)) (fun i => b' (e i)) (inj.comp e.injective)
    (fun i j => n1 _ _) (fun i j => n2 _ _) (fun i j => n3 _ _)

theorem main : H1 → H2 → type_of% @OMA.S_randic_energy_trees_sun.main := by
  classical
  intro h1 h2 n hn T hT
  have hE : OMA.S_randic_energy_trees_sun.randicEnergy T
      = (((Matrix.of fun i j : Fin n =>
        if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0)).charpoly.roots.map fun x => |x|).sum := by
    unfold OMA.S_randic_energy_trees_sun.randicEnergy
    congr!
  constructor
  · intro ho
    set p := (n - 1) / 2 with hp
    have p1 : 1 ≤ p := by omega
    have hS : OMA.S_randic_energy_trees_sun.randicEnergy (OMA.S_randic_energy_trees_sun.sun n p)
        = (((Matrix.of fun i j : Fin n =>
        if (OMA.S_randic_energy_trees_sun.sun n p).Adj i j then 1 / Real.sqrt (((OMA.S_randic_energy_trees_sun.sun n p).degree i : ℝ) * (OMA.S_randic_energy_trees_sun.sun n p).degree j) else 0)).charpoly.roots.map fun x => |x|).sum := by
      unfold OMA.S_randic_energy_trees_sun.randicEnergy
      congr!
    by_cases hc : 2 * ((p : ℝ) - 1) ^ 2 <
        ((((Matrix.of fun i j : Fin n =>
        if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0)).rank : ℝ) - 2) * ((∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j then 1 / ((T.degree i : ℝ) * T.degree j) else 0) - 2)
    · exact h1 n hn ho T hT (by convert hc using 6)
    · push Not at hc
      have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have cast : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub p1, Nat.cast_one]
      have low := sun_bound n hn ho
      rw [← hp, cast] at low
      have up := tree_upper (by omega) T hT (Real.sqrt 2 * ((p : ℝ) - 1))
        (mul_nonneg (Real.sqrt_nonneg _) (by
          have : (1 : ℝ) ≤ p := by exact_mod_cast p1
          linarith))
        (by
          rw [mul_pow, sq (Real.sqrt 2), s2]
          exact hc)
      rw [← energy_eq] at up
      rw [hE, hS]
      exact up.trans low
  · intro he
    set p := (n - 2 + 3) / 4 with hp
    set q := (n - 2) / 4 with hq
    by_cases hc : n < 6 ∨ ((n : ℝ) - 6) ^ 2 <
        2 * (((((Matrix.of fun i j : Fin n =>
        if T.Adj i j then 1 / Real.sqrt ((T.degree i : ℝ) * T.degree j) else 0)).rank : ℝ) - 2) * ((∑ i : Fin n, ∑ j : Fin n,
          if T.Adj i j then 1 / ((T.degree i : ℝ) * T.degree j) else 0) - 2))
    · exact h2 n hn he T hT (by convert hc using 8)
    · push Not at hc
      obtain ⟨h6, hc⟩ := hc
      have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hk : (p - 1) + (q - 1) + 3 = n / 2 := by
        obtain ⟨t, ht⟩ := he
        omega
      have cast : ((((p - 1) + (q - 1) : ℕ)) : ℝ) = ((n : ℝ) - 6) / 2 := by
        have h2n : 2 * ((p - 1) + (q - 1)) + 6 = n := by
          obtain ⟨t, ht⟩ := he
          omega
        have : (2 : ℝ) * (((p - 1) + (q - 1) : ℕ) : ℝ) + 6 = n := by exact_mod_cast h2n
        linarith
      have low := double_bound n h6 he
      rw [← hp, ← hq, cast] at low
      have h6r : (6 : ℝ) ≤ n := by exact_mod_cast h6
      have up := tree_upper (by omega) T hT (Real.sqrt 2 * (((n : ℝ) - 6) / 2))
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
        (by
          rw [mul_pow, sq (Real.sqrt 2), s2]
          nlinarith)
      rw [← energy_eq] at up
      rw [hE]
      unfold OMA.S_randic_energy_trees_sun.randicEnergy
      refine up.trans (low.trans (le_of_eq ?_))
      congr!

end OMA.R_randic_energy_trees_sun_R1
