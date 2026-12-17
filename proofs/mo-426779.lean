import OMAStatements.S_mo_426779

/-!
Perelman indicates after Proposition 2.2 that the inequality follows
from nonnegativity of the self-pairing. Here we derive that nonnegativity
by Euclidean cone comparison and apply it to a positively weighted
concatenation of the presentations of `f` and `g`.
-/

open scoped BigOperators NNReal

namespace OMA.S_mo_426779

/-- The Lang–Schroeder–Sturm inequality obtained by comparison at the cone vertex. -/
private theorem angular_nonneg {X : Type} [MetricSpace X]
    (comparison : ConeComparison X) (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, ∑ j, w i * w j * Real.cos (dist (x i) (x j)) := by
  by_cases hn : n = 0
  · subst n
    simp
  let z : Fin n → ℝ≥0 × X := fun i => (1, x i)
  obtain ⟨y, hnorm, hdist⟩ := comparison n (0, x ⟨0, Nat.pos_of_ne_zero hn⟩) z
  have hunit (i : Fin n) : (∑ k, y i k ^ 2) = 1 := by
    simpa [euclideanSq, coneSq, z] using hnorm i
  have hdot (i j : Fin n) : (∑ k, y i k * y j k) ≤ Real.cos (dist (x i) (x j)) := by
    have hexpand : euclideanSq (y i) (y j) =
        (∑ k, y i k ^ 2) + (∑ k, y j k ^ 2) - 2 * ∑ k, y i k * y j k := by
      unfold euclideanSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h := hdist i j
    rw [hexpand, hunit i, hunit j] at h
    simp [coneSq, z] at h
    linarith
  calc
    0 ≤ ∑ k : Fin n, (∑ i, w i * y i k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    _ = ∑ i, ∑ j, w i * w j * (∑ k, y i k * y j k) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ i, ∑ j, w i * w j * Real.cos (dist (x i) (x j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hdot i j) (mul_nonneg (hw i) (hw j))

private theorem distances_comm {X : Type} [MetricSpace X] (A B : Set X) :
    distances A B = distances B A := by
  ext r
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;>
    exact ⟨y, hy, x, hx, h.trans (dist_comm x y)⟩

private theorem distances_bddBelow {X : Type} [MetricSpace X] (A B : Set X) :
    BddBelow (distances A B) := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, hx, y, hy, rfl⟩
  exact dist_nonneg

private theorem cosine_compare {X : Type} [MetricSpace X] (A B : Set X)
    {x y : X} (hx : x ∈ A) (hy : y ∈ B) (hπ : dist x y ≤ Real.pi) :
    Real.cos (dist x y) ≤ Real.cos (sInf (distances A B)) := by
  have hm : dist x y ∈ distances A B := ⟨x, hx, y, hy, rfl⟩
  have h₀ : 0 ≤ sInf (distances A B) :=
    le_csInf ⟨_, hm⟩ (by rintro r ⟨p, hp, q, hq, rfl⟩; exact dist_nonneg)
  exact Real.cos_le_cos_of_nonneg_of_le_pi h₀ hπ (csInf_le (distances_bddBelow A B) hm)

private theorem pairing_comm {X : Type} [MetricSpace X] (f g : DER X) :
    pairing f g = pairing g f := by
  unfold pairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [distances_comm (f.support i) (g.support j), mul_comm (f.weight i) (g.weight j)]

private theorem pairing_le_one {X : Type} [MetricSpace X] (g : DER X) :
    pairing g g ≤ 1 := by
  calc
    pairing g g ≤ ∑ i, ∑ j, g.weight i * g.weight j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_of_le_one_right (mul_nonneg (g.weight_nonneg _) (g.weight_nonneg _))
        (Real.cos_le_one _)
    _ = (∑ i, g.weight i) * (∑ j, g.weight j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 1 := by
      have h : 0 ≤ ∑ i, g.weight i := Finset.sum_nonneg (fun i _ => g.weight_nonneg i)
      simpa using mul_le_mul g.sum_le_one g.sum_le_one h zero_le_one

private theorem quadratic {X : Type} [MetricSpace X]
    (angular : ∀ x y : X, dist x y ≤ Real.pi)
    (comparison : ConeComparison X)
    (f g : DER X) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ pairing f f + 2 * t * pairing f g + t ^ 2 * pairing g g := by
  classical
  let I := Fin f.n ⊕ Fin g.n
  let A : I → Set X := Sum.elim f.support g.support
  let w : I → ℝ := Sum.elim f.weight (fun i => t * g.weight i)
  have hn (i : I) : (A i).Nonempty := by
    cases i with
    | inl i => exact f.nonempty i
    | inr i => exact g.nonempty i
  choose x hx using hn
  have hw (i : I) : 0 ≤ w i := by
    cases i with
    | inl i => exact f.weight_nonneg i
    | inr i => exact mul_nonneg ht (g.weight_nonneg i)
  let e := Fintype.equivFin I
  have hc : 0 ≤ ∑ i : I, ∑ j : I, w i * w j * Real.cos (dist (x i) (x j)) := by
    have h := angular_nonneg comparison _ (x ∘ e.symm) (w ∘ e.symm) (fun i => hw (e.symm i))
    let K (i j : I) := w i * w j * Real.cos (dist (x i) (x j))
    change 0 ≤ ∑ i : Fin (Fintype.card I), ∑ j : Fin (Fintype.card I),
      K (e.symm i) (e.symm j) at h
    change 0 ≤ ∑ i : I, ∑ j : I, K i j
    have hrow (i : I) : (∑ j : Fin (Fintype.card I), K i (e.symm j)) =
        ∑ j : I, K i j := e.symm.sum_comp (K i)
    simp_rw [hrow] at h
    rw [e.symm.sum_comp (fun i : I => ∑ j : I, K i j)] at h
    exact h
  have hsum : 0 ≤ ∑ i : I, ∑ j : I, w i * w j *
      Real.cos (sInf (distances (A i) (A j))) :=
    hc.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (cosine_compare _ _ (hx i) (hx j) (angular _ _))
        (mul_nonneg (hw i) (hw j)))
  have heq : (∑ i : I, ∑ j : I, w i * w j *
      Real.cos (sInf (distances (A i) (A j)))) =
      pairing f f + t * pairing f g + t * pairing g f + t ^ 2 * pairing g g := by
    let K (i j : I) := w i * w j * Real.cos (sInf (distances (A i) (A j)))
    change (∑ i : Fin f.n ⊕ Fin g.n, ∑ j : Fin f.n ⊕ Fin g.n, K i j) = _
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hfg : (∑ i, ∑ j, K (.inl i) (.inr j)) = t * pairing f g := by
      simp only [pairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [K, w, A]
      ring
    have hgf : (∑ i, ∑ j, K (.inr i) (.inl j)) = t * pairing g f := by
      simp only [pairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [K, w, A]
      ring
    have hgg : (∑ i, ∑ j, K (.inr i) (.inr j)) = t ^ 2 * pairing g g := by
      simp only [pairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [K, w, A]
      ring
    have hff : (∑ i, ∑ j, K (.inl i) (.inl j)) = pairing f f := rfl
    rw [hff, hfg, hgf, hgg]
    ring
  rw [heq, pairing_comm g f] at hsum
  linarith

private def zeroDER (X : Type) [MetricSpace X] : DER X where
  n := 0
  support := Fin.elim0
  compact := fun i => Fin.elim0 i
  nonempty := fun i => Fin.elim0 i
  weight := Fin.elim0
  weight_nonneg := fun i => Fin.elim0 i
  sum_le_one := by simp

theorem result : type_of% @OMA.S_mo_426779.main := by
  intro X _ angular comparison f
  have hf : 0 ≤ pairing f f := by
    simpa using quadratic angular comparison f f 0 le_rfl
  have hbound (g : DER X) : -Real.sqrt (pairing f f) ≤ pairing f g := by
    by_contra! h
    have hg : pairing f g < 0 := h.trans_le (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hq := quadratic angular comparison f g (-pairing f g) (neg_nonneg.mpr hg.le)
    have hp := mul_le_mul_of_nonneg_left (pairing_le_one g) (sq_nonneg (-pairing f g))
    have hsq := Real.sq_sqrt hf
    nlinarith [mul_pos (show 0 < -pairing f g - Real.sqrt (pairing f f) by linarith)
      (show 0 < -pairing f g + Real.sqrt (pairing f f) by
        linarith [Real.sqrt_nonneg (pairing f f)])]
  have h0 : (0 : ℝ) ∈ Set.range (pairing f) := by
    refine ⟨zeroDER X, ?_⟩
    unfold pairing
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact Fin.elim0 j
  have hb : ∀ x ∈ Set.range (pairing f), -Real.sqrt (pairing f f) ≤ x := by
    rintro x ⟨g, rfl⟩
    exact hbound g
  have hl := le_csInf ⟨0, h0⟩ hb
  have hu := csInf_le ⟨_, hb⟩ h0
  nlinarith [Real.sq_sqrt hf, Real.sqrt_nonneg (pairing f f),
    mul_nonneg (show 0 ≤ Real.sqrt (pairing f f) + sInf (Set.range (pairing f)) by linarith)
      (show 0 ≤ Real.sqrt (pairing f f) - sInf (Set.range (pairing f)) by
        linarith [Real.sqrt_nonneg (pairing f f)])]

end OMA.S_mo_426779

theorem OMA.solution : type_of% @OMA.S_mo_426779.main := OMA.S_mo_426779.result
