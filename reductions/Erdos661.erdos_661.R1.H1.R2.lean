import OMAReductions.R_Erdos661_erdos_661_R1
import Mathlib

/- A compact moment formulation of the bipartite distance problem.
Each label has two coordinates and one fractional cover cost. The weight
of an edge is the positive part of one minus its endpoint costs. H1
extracts a palette from a singular moment matrix. H2 asks for arbitrarily
small determinant using rational data at fixed n and fixed separation.
The compactness argument allows all coordinates and costs to vary with
precision. No palette or exceptional graph is prescribed in H2. -/

namespace OMA.R_Erdos661_erdos_661_R1_H1_R2
open Filter Finset

private theorem matching_cost {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hf : Set.InjOn Prod.fst (M : Set (I × I))) (hs : Set.InjOn Prod.snd (M : Set (I × I)))
    (bad : ∀ e ∈ M, 1 ≤ u e.1 + v e.2) :
    (M.card : ℝ) ≤ (∑ i, u i) + ∑ j, v j := by
  calc
    (M.card : ℝ) = ∑ _e ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ M, (u e.1 + v e.2) := sum_le_sum bad
    _ = (∑ i ∈ M.image Prod.fst, u i) + ∑ j ∈ M.image Prod.snd, v j := by
      rw [sum_add_distrib, sum_image hf, sum_image hs]
    _ ≤ _ := add_le_add
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hu i))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hv j))

private theorem realize {J : Type} [Fintype J] (x y : J → ℝ) :
    ∃ G : Matrix J J ℝ, G.PosSemidef ∧ G.rank ≤ 2 ∧
      ∀ i j, G i i + G j j - 2*G i j = (x i - x j)^2 + (y i - y j)^2 := by
  let A : Matrix (Fin 2) J ℝ := Matrix.of fun i j => if i = 0 then x j else y j
  refine ⟨A.conjTranspose * A, Matrix.posSemidef_conjTranspose_mul_self A, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_right _ A).trans (by simpa using A.rank_le_card_height)
  · intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    ring

private theorem compact_zero {T : Type} [TopologicalSpace T] (K : Set T) (hk : IsCompact K)
    (f : T → ℝ) (hf : Continuous f)
    (approx : ∀ t : ℝ, 0 < t → ∃ z ∈ K, |f z| ≤ t) :
    ∃ z ∈ K, f z = 0 := by
  obtain ⟨z, hz, _⟩ := approx 1 one_pos
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn ⟨z, hz⟩ hf.abs.continuousOn
  refine ⟨x, hx, ?_⟩
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨y, hy, he⟩ := approx (|f x| / 2) (by positivity)
  have hlo : |f x| ≤ |f y| := hmin hy
  linarith

/-- Finite weighted moments. A null vector supplies a polynomial vanishing
at every point with strictly positive weight. -/
def H1 : Prop :=
  ∀ (E : Type) [Fintype E] (d : ℕ) (r w : E → ℝ), (∀ e, 0 ≤ w e) →
    (Matrix.of fun i j : Fin (d+1) =>
      ∑ e, w e * r e ^ (i.val + j.val)).det = 0 →
    ∃ D : Finset ℝ, D.card ≤ d ∧ ∀ e, 0 < w e → r e ∈ D

/-- Rational near-singularity. The separation and degree are uniform in
precision, but depend on the target size. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2*n)
    ∃ (d : ℕ) (δ : ℝ), 0 < δ ∧
      (d : ℝ) ≤ ε * ((n : ℝ) / (Real.log n).sqrt) ∧
      ∀ t : ℝ, 0 < t → ∃ z : (I ⊕ I) → Fin 3 → ℝ,
        z ∈ Set.Icc 0 1 ∧ (∀ i j, ∃ a : ℚ, z i j = (a : ℝ)) ∧
        (∀ i j, i ≠ j → δ ≤ (z i 0 - z j 0)^2 + (z i 1 - z j 1)^2) ∧
        (∑ i, z (.inl i) 2) + (∑ j, z (.inr j) 2) ≤ (n : ℝ) ∧
        let r (e : I × I) := (z (.inl e.1) 0 - z (.inr e.2) 0)^2 +
          (z (.inl e.1) 1 - z (.inr e.2) 1)^2
        let w (e : I × I) := max 0 (1 - (z (.inl e.1) 2 + z (.inr e.2) 2))
        |(Matrix.of fun i j : Fin (d+1) =>
          ∑ e, w e * r e ^ (i.val + j.val)).det| ≤ t

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R1.H1 := by
  intro finite near ε he
  filter_upwards [near ε he] with n hn
  obtain ⟨d, δ, hd, hsize, approx⟩ := hn
  let I := Fin (2*n)
  let T := (I ⊕ I) → Fin 3 → ℝ
  let q (z : T) (i j : I ⊕ I) := (z i 0 - z j 0)^2 + (z i 1 - z j 1)^2
  let r (z : T) (e : I × I) := q z (.inl e.1) (.inr e.2)
  let w (z : T) (e : I × I) := max 0 (1 - (z (.inl e.1) 2 + z (.inr e.2) 2))
  let C (z : T) := (∑ i, z (.inl i) 2) + (∑ j, z (.inr j) 2)
  let K : Set T := Set.Icc 0 1 ∩ {z | ∀ i j, i ≠ j → δ ≤ q z i j} ∩ {z | C z ≤ (n : ℝ)}
  have hK : IsCompact K := by
    refine IsCompact.inter_right (IsCompact.inter_right isCompact_Icc ?_) ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by unfold q; fun_prop)
    · exact isClosed_le (by unfold C; fun_prop) continuous_const
  let H (z : T) := Matrix.of fun i j : Fin (d+1) =>
    ∑ e, w z e * r z e ^ (i.val + j.val)
  have cont : Continuous H := by
    apply continuous_matrix
    intro i j
    simp only [H, Matrix.of_apply, w, r, q]
    fun_prop
  obtain ⟨z, ⟨⟨box,sep⟩,cost⟩, sing⟩ :=
    compact_zero K hK (fun z => (H z).det) cont.matrix_det (by
      intro t ht
      obtain ⟨z, box, _, sep, budget, det⟩ := approx t ht
      exact ⟨z, ⟨⟨box, sep⟩, budget⟩, det⟩)
  obtain ⟨D, bound, hit⟩ := finite (I × I) d (r z) (w z) (fun _ => le_max_left _ _) sing
  obtain ⟨G, psd, rank, eq⟩ := realize (fun i => z i 0) (fun i => z i 1)
  refine ⟨G, D, psd, rank, le_trans (by exact_mod_cast bound : (D.card : ℝ) ≤ d) hsize, ?_, ?_⟩
  · intro i j hij
    change 0 < G i i + G j j - 2 * G i j
    rw [eq i j]
    exact hd.trans_le (sep i j hij)
  · intro M hf hs bad
    have budget : C z ≤ (n : ℝ) := cost
    have low : (M.card : ℝ) ≤ C z := by
      apply matching_cost M (fun i => z (.inl i) 2) (fun i => z (.inr i) 2)
        (fun i => box.1 (.inl i) 2) (fun i => box.1 (.inr i) 2) hf hs
      intro e heM
      by_contra! h
      apply bad e heM
      change G (.inl e.1) (.inl e.1) + G (.inr e.2) (.inr e.2) - 2 * G (.inl e.1) (.inr e.2) ∈ D
      rw [eq (.inl e.1) (.inr e.2)]
      exact hit e (lt_max_of_lt_right (sub_pos.mpr h))
    exact_mod_cast low.trans budget

end OMA.R_Erdos661_erdos_661_R1_H1_R2

