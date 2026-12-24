import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-
Real Bott generation on S^(8c+3), from a theorem that is uniform in the dimension of the sphere.

1. Section Lin: Stone-Weierstrass and Higman linearization change an invertible matrix function into M + c y,
   with M constant and c an orthogonal linear Clifford map.
2. Section Lat: a finite lattice version of the Atiyah rotation. It moves one coordinate at a time, makes the
   constant part anticommute with the linear part, and extends the result over the ball.
3. The final step changes the index type and the association of the blocks.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

section
open Matrix
open scoped BigOperators ContinuousMap
/-- Uniform real Bott generation: in each dimension m, an invertible real matrix function on the sphere S^m
extends to an invertible matrix function on the ball, after a direct sum with an orthogonal linear Clifford
map and an identity block. -/
def HU : Prop :=
  ∀ m N : ℕ,
    let S := {a : Fin (m + 1) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix (Fin N) (Fin N) ℝ), (∀ a, IsUnit (w a).det) →
      ∃ (d t : ℕ) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : C(B, Matrix ((Fin N ⊕ Fin d) ⊕ Fin t) ((Fin N ⊕ Fin d) ⊕ Fin t) ℝ)),
        (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1

end

namespace Lin

open scoped BigOperators ContinuousMap Kronecker
open Matrix

/-- Real Bott generation for the matrix functions M + c y on S^0, the base case: M is a constant matrix, c is an orthogonal linear
Clifford map, and M + c y is invertible on the unit sphere. After a direct sum with an orthogonal linear
Clifford map and an identity block, the function extends to an invertible matrix function on the ball. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : (Fin 1 → ℝ) →ₗ[ℝ] Matrix ι ι ℝ),
    let S := {a : Fin 1 → ℝ // dotProduct a a = 1}
    let B := {x : Fin 1 → ℝ // dotProduct x x ≤ 1}
    (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) →
    (∀ a : S, IsUnit (M + c a.val).det) →
      ∃ (d t : ℕ) (e : (Fin 1 → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : B → Matrix ((ι ⊕ Fin d) ⊕ Fin t) ((ι ⊕ Fin d) ⊕ Fin t) ℝ),
        (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
        Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (M + c a.val) 0 0 (e a.val)) 0 0 1


/-- Real Bott generation for the matrix functions M + c y on S^m, m at least 1: M is a constant matrix, c is an orthogonal linear
Clifford map, and M + c y is invertible on the unit sphere. After a direct sum with an orthogonal linear
Clifford map and an identity block, the function extends to an invertible matrix function on the ball. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix ι ι ℝ),
    let S := {a : Fin (m + 1) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}
    (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) →
    (∀ a : S, IsUnit (M + c a.val).det) →
      ∃ (d t : ℕ) (e : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : B → Matrix ((ι ⊕ Fin d) ⊕ Fin t) ((ι ⊕ Fin d) ⊕ Fin t) ℝ),
        (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
        Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (M + c a.val) 0 0 (e a.val)) 0 0 1


section
variable {n : ℕ}

lemma dp_cont : Continuous fun x : Fin n → ℝ => x ⬝ᵥ x := by
  simp only [dotProduct]; fun_prop

lemma cpt : IsCompact {x : Fin n → ℝ | x ⬝ᵥ x ≤ 1} := by
  refine (isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_le dp_cont continuous_const) ?_
  intro a ha i _
  have h1 : a i * a i ≤ 1 := by
    refine le_trans ?_ ha
    exact Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one)

lemma cptS : CompactSpace {a : Fin n → ℝ // dotProduct a a = 1} := by
  refine isCompact_iff_compactSpace.1 (cpt.of_isClosed_subset
    (isClosed_eq dp_cont continuous_const) fun x hx => ?_)
  exact le_of_eq hx

lemma cev (φ : MvPolynomial (Fin n) ℝ) : Continuous fun x : Fin n → ℝ => MvPolynomial.eval x φ :=
  MvPolynomial.continuous_eval φ

/-- Stone-Weierstrass on the sphere -/
lemma dense (f : C({a : Fin n → ℝ // dotProduct a a = 1}, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : MvPolynomial (Fin n) ℝ, ∀ a : {a : Fin n → ℝ // dotProduct a a = 1}, |MvPolynomial.eval a.val φ - f a| < ε := by
  haveI := cptS (n := n)
  let co : Fin n → C({a : Fin n → ℝ // dotProduct a a = 1}, ℝ) := fun i =>
    ⟨fun a => a.val i, (continuous_apply i).comp continuous_subtype_val⟩
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (MvPolynomial.aeval (R := ℝ) co).range (by
      intro a b hab
      obtain ⟨i, hi⟩ : ∃ i, a.val i ≠ b.val i := by
        by_contra h
        push Not at h
        exact hab (Subtype.ext (funext h))
      exact ⟨_, ⟨co i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, hi⟩)
  have h1 : f ∈ (MvPolynomial.aeval (R := ℝ) co).range.topologicalClosure := by rw [hA]; trivial
  have h2 : f ∈ closure ((MvPolynomial.aeval (R := ℝ) co).range : Set C({a : Fin n → ℝ // dotProduct a a = 1}, ℝ)) := h1
  obtain ⟨g, ⟨φ, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 h2 ε hε
  refine ⟨φ, fun a => ?_⟩
  have h3 : ∀ φ : MvPolynomial (Fin n) ℝ, (MvPolynomial.aeval (R := ℝ) co φ) a = MvPolynomial.eval a.val φ := by
    intro φ
    induction φ using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => rw [map_add, ContinuousMap.add_apply, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X]; rfl
  have h4 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist a) hg
  rw [dist_comm, Real.dist_eq] at h4
  rw [← h3]
  exact h4

lemma split (φ : MvPolynomial (Fin n) ℝ) (k : ℕ) (h : φ.totalDegree ≤ k + 1) :
    ∃ (c : ℝ) (q : Fin n → MvPolynomial (Fin n) ℝ), (∀ j, (q j).totalDegree ≤ k) ∧
      φ = MvPolynomial.C c + ∑ j, MvPolynomial.X j * q j := by
  classical
  have h1 : ∀ s ∈ φ.support, ∃ (c : ℝ) (q : Fin n → MvPolynomial (Fin n) ℝ), (∀ j, (q j).totalDegree ≤ k) ∧
      MvPolynomial.monomial s (φ.coeff s) = MvPolynomial.C c + ∑ j, MvPolynomial.X j * q j := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      exact ⟨φ.coeff 0, fun _ => 0, by simp, by simp⟩
    · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra hh; push Not at hh; exact h0 (Finsupp.ext hh)
      have e : s = Finsupp.single i 1 + (s - Finsupp.single i 1) := by
        ext j
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [Finsupp.single_apply, hj]
      refine ⟨0, Pi.single i (MvPolynomial.monomial (s - Finsupp.single i 1) (φ.coeff s)), fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same]
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          have h2 := (MvPolynomial.le_totalDegree hs).trans h
          have h3 : (s.sum fun _ e => e) = 1 + ((s - Finsupp.single j 1).sum fun _ e => e) := by
            conv_lhs => rw [e]
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          have h4 : ((s - Finsupp.single j 1).sum fun _ e => e) ≤ k := by omega
          simpa [Finsupp.degree, Finsupp.sum] using h4
        · rw [Pi.single_eq_of_ne hj]; simp
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp), Pi.single_eq_same,
          map_zero, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← e]
  choose! c q hq he using h1
  refine ⟨∑ s ∈ φ.support, c s, fun j => ∑ s ∈ φ.support, q s j, fun j =>
    MvPolynomial.totalDegree_finsetSum_le fun s hs => hq s hs j, ?_⟩
  conv_lhs => rw [φ.as_sum]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, map_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Higman linearization -/
lemma linz (Q : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ({a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ) → Prop)
    (hA : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (w w' : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ)
      (l r : (Fin n → ℝ) → Matrix κ κ ℝ), Continuous l → Continuous r → (∀ x, IsUnit (l x).det) → (∀ x, IsUnit (r x).det) →
      (∀ a, w a = l a.val * w' a * r a.val) → Q κ w' → Q κ w)
    (hB : ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
      (w : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ),
      Q (κ ⊕ κ') (fun a => fromBlocks (w a) 0 0 1) → Q κ w)
    (hL : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℝ) (C : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ),
      (∀ a : {a : Fin n → ℝ // dotProduct a a = 1}, IsUnit (K + C a.val).det) → Q κ (fun a => K + C a.val)) (k : ℕ) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : κ → κ → MvPolynomial (Fin n) ℝ),
      (∀ i j, (φ i j).totalDegree ≤ k + 1) →
      (∀ a : {a : Fin n → ℝ // dotProduct a a = 1}, IsUnit (Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)).det) →
      Q κ (fun a => Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)) := by
  induction k with
  | zero =>
    intro κ _ _ φ hd hu
    choose c q hq he using fun i j => split (φ i j) 0 (hd i j)
    have hq' : ∀ i j l, q i j l = MvPolynomial.C ((q i j l).coeff 0) := fun i j l =>
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hq i j l))
    let C : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ :=
      { toFun := fun x => Matrix.of fun i j => ∑ l, x l * (q i j l).coeff 0
        map_add' := fun x y => by ext i j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r x => by ext i j; simp [Finset.mul_sum, mul_assoc] }
    have e : ∀ a : {a : Fin n → ℝ // dotProduct a a = 1},
        (Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)) = Matrix.of c + C a.val := by
      intro a
      ext i j
      change MvPolynomial.eval a.val (φ i j) = c i j + ∑ l, a.val l * (q i j l).coeff 0
      rw [he i j, map_add, MvPolynomial.eval_C, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, MvPolynomial.eval_X]
      congr 1
      conv_lhs => rw [hq' i j l, MvPolynomial.eval_C]
    have h1 := hL κ (Matrix.of c) C fun a => by rw [← e]; exact hu a
    have h2 : (fun a : {a : Fin n → ℝ // dotProduct a a = 1} => Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)) =
      fun a => Matrix.of c + C a.val := funext e
    rw [h2]; exact h1
  | succ k ih =>
    intro κ _ _ φ hd hu
    choose c q hq he using fun i j => split (φ i j) (k + 1) (hd i j)
    let X : (Fin n → ℝ) → Matrix κ (Fin n × κ) ℝ := fun x i p => if i = p.2 then x p.1 else 0
    let R : (Fin n → ℝ) → Matrix (Fin n × κ) κ ℝ := fun x p j => MvPolynomial.eval x (q p.2 j p.1)
    let ψ : (κ ⊕ (Fin n × κ)) → (κ ⊕ (Fin n × κ)) → MvPolynomial (Fin n) ℝ := fun i j =>
      match i, j with
      | Sum.inl i, Sum.inl j => MvPolynomial.C (c i j)
      | Sum.inl i, Sum.inr p => if i = p.2 then -MvPolynomial.X p.1 else 0
      | Sum.inr p, Sum.inl j => q p.2 j p.1
      | Sum.inr p, Sum.inr p' => if p = p' then 1 else 0
    have eψ : ∀ x, (Matrix.of fun i j => MvPolynomial.eval x (ψ i j)) = fromBlocks (Matrix.of c) (-X x) (R x) 1 := by
      intro x
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [ψ]
      · change MvPolynomial.eval x (if i = j.2 then -MvPolynomial.X j.1 else 0) = -(if i = j.2 then x j.1 else 0)
        split_ifs <;> simp
      · rfl
      · simp only [ψ, Matrix.of_apply, fromBlocks_apply₂₂, Matrix.one_apply]
        split_ifs <;> simp
    have eφ : ∀ x, (Matrix.of fun i j => MvPolynomial.eval x (φ i j)) = Matrix.of c + X x * R x := by
      intro x
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.of_apply, he i j, map_add,
        MvPolynomial.eval_C, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [X, R]
    have cX : Continuous X := continuous_matrix fun i p => by
      simp only [X]; split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have cR : Continuous R := continuous_matrix fun p j => cev _
    let l : (Fin n → ℝ) → Matrix (κ ⊕ (Fin n × κ)) (κ ⊕ (Fin n × κ)) ℝ := fun x => fromBlocks 1 (X x) 0 1
    let r : (Fin n → ℝ) → Matrix (κ ⊕ (Fin n × κ)) (κ ⊕ (Fin n × κ)) ℝ := fun x => fromBlocks 1 0 (-R x) 1
    have hl : ∀ x, IsUnit (l x).det := fun x => by simp [l]
    have hr : ∀ x, IsUnit (r x).det := fun x => by simp [r]
    have key : ∀ x, fromBlocks (Matrix.of fun i j => MvPolynomial.eval x (φ i j)) 0 0 1 =
        l x * (Matrix.of fun i j => MvPolynomial.eval x (ψ i j)) * r x := by
      intro x
      rw [eψ, eφ]
      simp only [l, r, fromBlocks_multiply]
      congr 1 <;> simp
    refine hB κ (Fin n × κ) _ (hA _ _ _ l r
      (continuous_const.matrix_fromBlocks cX continuous_const continuous_const)
      (continuous_const.matrix_fromBlocks continuous_const cR.neg continuous_const) hl hr (fun a => key a.val)
      (ih _ ψ ?_ fun a => ?_))
    · intro i j
      rcases i with i | i <;> rcases j with j | j
      · simp [ψ]
      · simp only [ψ]; split_ifs <;> simp [MvPolynomial.totalDegree_neg]
      · exact hq _ _ _
      · simp only [ψ]; split_ifs <;> simp
    · have h1 := congrArg det (key a.val)
      rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one] at h1
      have h2 := hu a
      rw [h1] at h2
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h2)
end

section
variable {n : ℕ}

/-- a small matrix function on the sphere extends to a small matrix function on the ball -/
lemma tiet {κ : Type} [Fintype κ] [DecidableEq κ] :
    ∃ η : ℝ, 0 < η ∧ ∀ h : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ, Continuous h → (∀ a i j, |h a i j| < η) →
      ∃ H : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix κ κ ℝ, Continuous H ∧ (∀ x, IsUnit (H x).det) ∧
        ∀ a x, x.val = a.val → H x = 1 + h a := by
  have c1 : Continuous fun E : κ → κ → ℝ => (1 + Matrix.of E : Matrix κ κ ℝ).det :=
    (continuous_const.add (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))).matrix_det
  have h0 : {E : κ → κ → ℝ | (1 + Matrix.of E : Matrix κ κ ℝ).det ≠ 0} ∈ nhds (0 : κ → κ → ℝ) := by
    refine c1.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds ?_)
    change (1 + Matrix.of (0 : κ → κ → ℝ) : Matrix κ κ ℝ).det ≠ 0
    rw [of_zero, add_zero, det_one]; exact one_ne_zero
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨η / 2, by positivity, fun h ch hh => ?_⟩
  let ι : {a : Fin n → ℝ // dotProduct a a = 1} → {x : Fin n → ℝ // dotProduct x x ≤ 1} := fun a => ⟨a.val, a.property.le⟩
  haveI := cptS (n := n)
  have hι : Topology.IsClosedEmbedding ι := by
    refine Continuous.isClosedEmbedding (continuous_subtype_val.subtype_mk _) fun a b hab => ?_
    exact Subtype.ext (congrArg (fun x : {x : Fin n → ℝ // dotProduct x x ≤ 1} => x.val) hab)
  have ex : ∀ i j, ∃ g : C({x : Fin n → ℝ // dotProduct x x ≤ 1}, ℝ), ∀ a, g (ι a) = h a i j := fun i j => by
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension hι ⟨fun a => h a i j, ch.matrix_elem i j⟩
    exact ⟨g, fun a => congrArg (fun f : C({a : Fin n → ℝ // dotProduct a a = 1}, ℝ) => f a) hg⟩
  choose g hg using ex
  let E : {x : Fin n → ℝ // dotProduct x x ≤ 1} → κ → κ → ℝ := fun x i j => max (-(η / 2)) (min (η / 2) (g i j x))
  have cE : ∀ i j, Continuous fun x => E x i j := fun i j =>
    continuous_const.max (continuous_const.min (g i j).continuous)
  refine ⟨fun x => 1 + Matrix.of (E x), continuous_const.add (continuous_matrix cE), fun x => ?_, fun a x hx => ?_⟩
  · refine isUnit_iff_ne_zero.2 (hb (Metric.mem_ball.2 ?_))
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ η / 2)).2 fun i =>
      (dist_pi_le_iff (by positivity)).2 fun j => ?_) (by linarith : η / 2 < η)
    rw [Real.dist_eq]
    simp only [Pi.zero_apply, sub_zero, E]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · obtain rfl : x = ι a := Subtype.ext hx
    have h2 : Matrix.of (E (ι a)) = h a := by
      ext i j
      have h1 := abs_lt.1 (hh a i j)
      change max (-(η / 2)) (min (η / 2) (g i j (ι a))) = h a i j
      rw [hg i j a, min_eq_right h1.2.le, max_eq_right h1.1.le]
    rw [← h2]

/-- a function near an invertible one is that one times a function that extends -/
lemma near {κ : Type} [Fintype κ] [DecidableEq κ] (w : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ)
    (cw : Continuous w) (hw : ∀ a, IsUnit (w a).det) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ, Continuous P →
      (∀ i j a, |P a i j - w a i j| < ε) → (∀ a, IsUnit (P a).det) ∧
      ∃ H : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix κ κ ℝ, Continuous H ∧ (∀ x, IsUnit (H x).det) ∧
        ∀ (a : {a : Fin n → ℝ // dotProduct a a = 1}) (x : {x : Fin n → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
          w a = P a * H x := by
  haveI := cptS (n := n)
  obtain ⟨η, hη, ht⟩ := tiet (n := n) (κ := κ)
  have cv : Continuous fun a => (w a)⁻¹ := by
    have h1 : ∀ a, (w a)⁻¹ = ((w a).det)⁻¹ • (w a).adjugate := fun a => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [h1]
    exact (cw.matrix_det.inv₀ fun a => (hw a).ne_zero).smul cw.matrix_adjugate
  have bd : ∃ M : ℝ, 0 < M ∧ ∀ a i j, |(w a)⁻¹ i j| ≤ M := by
    have h1 : ∀ i j, ∃ M : ℝ, ∀ a, |(w a)⁻¹ i j| ≤ M := fun i j => by
      obtain ⟨M, hM⟩ := (isCompact_range (cv.matrix_elem i j).abs).bddAbove
      exact ⟨M, fun a => hM ⟨a, rfl⟩⟩
    choose M hM using h1
    refine ⟨1 + ∑ i, ∑ j, |M i j|, by positivity, fun a i j => ?_⟩
    have h2 : |M i j| ≤ ∑ j, |M i j| := Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j, |M i j| ≤ ∑ i, ∑ j, |M i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |M i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hM i j a, le_abs_self (M i j)]
  obtain ⟨M, hM0, hM⟩ := bd
  let ε : ℝ := η / (M * (Fintype.card κ + 1))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun P cP hφ => ?_⟩
  obtain ⟨H, cH, uH, hH⟩ := ht (fun a => (w a)⁻¹ * (P a - w a)) (cv.matrix_mul (cP.sub cw)) (fun a i j => by
    rw [Matrix.mul_apply]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∀ k ∈ Finset.univ, |(w a)⁻¹ i k * (P a - w a) k j| ≤ M * ε := fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hM a i k) (hφ k j a).le (abs_nonneg _) hM0.le
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ h1) ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    have h2 : M * ε * (Fintype.card κ + 1) = η := by simp only [ε]; field_simp
    nlinarith [mul_pos hM0 hε])
  have hP : ∀ a x, x.val = a.val → P a = w a * H x := fun a x hx => by
    rw [hH a x hx, mul_add, mul_one, ← mul_assoc, mul_nonsing_inv _ (hw a), one_mul]; abel
  have cHi : Continuous fun x => (H x)⁻¹ := by
    have h1 : ∀ x, (H x)⁻¹ = ((H x).det)⁻¹ • (H x).adjugate := fun a => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [h1]
    exact (cH.matrix_det.inv₀ fun a => (uH a).ne_zero).smul cH.matrix_adjugate
  refine ⟨fun a => ?_, fun x => (H x)⁻¹, cHi, fun x => ?_, fun a x hx => ?_⟩
  · rw [hP a ⟨a.val, a.property.le⟩ rfl, det_mul]
    exact (hw a).mul (uH _)
  · exact (Matrix.isUnit_nonsing_inv_det_iff).2 (uH x)
  · rw [hP a x hx, mul_assoc, mul_nonsing_inv _ (uH x), mul_one]

/-- an invertible function on the sphere is a polynomial one times a function that extends -/
lemma polyn {κ : Type} [Fintype κ] [DecidableEq κ] (w : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ)
    (cw : Continuous w) (hw : ∀ a, IsUnit (w a).det) :
    ∃ φ : κ → κ → MvPolynomial (Fin n) ℝ,
      (∀ a : {a : Fin n → ℝ // dotProduct a a = 1}, IsUnit (Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)).det) ∧
      ∃ H : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix κ κ ℝ, Continuous H ∧ (∀ x, IsUnit (H x).det) ∧
        ∀ (a : {a : Fin n → ℝ // dotProduct a a = 1}) (x : {x : Fin n → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
          w a = (Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)) * H x := by
  obtain ⟨ε, hε, h⟩ := near w cw hw
  choose φ hφ using fun i j => dense (n := n) ⟨fun a => w a i j, cw.matrix_elem i j⟩ ε hε
  exact ⟨φ, h _ (continuous_matrix fun i j => (cev (φ i j)).comp continuous_subtype_val) hφ⟩
end

section
variable {n : ℕ}

/-- orthogonal Clifford maps exist in each dimension -/
lemma exc (n : ℕ) : ∃ (d : ℕ) (c : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
    ∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1 := by
  induction n with
  | zero => exact ⟨0, 0, fun a => by simp⟩
  | succ n ih =>
    obtain ⟨d, c, hc⟩ := ih
    let e : Fin (2 * d + 1 + 1) ≃ Fin (d + 1) ⊕ Fin (d + 1) := (finCongr (by ring)).trans finSumFinEquiv.symm
    let tl : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ Fin.succ
    let f : (Fin (n + 1) → ℝ) → Matrix (Fin (d + 1) ⊕ Fin (d + 1)) (Fin (d + 1) ⊕ Fin (d + 1)) ℝ := fun a =>
      fromBlocks (c (tl a)) (-(a 0 • 1)) (a 0 • 1) (c (tl a))ᵀ
    let F : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (2 * d + 1 + 1)) (Fin (2 * d + 1 + 1)) ℝ :=
      { toFun := fun a => (f a).submatrix e e
        map_add' := fun a b => by
          have : f (a + b) = f a + f b := by
            simp only [f, map_add, Pi.add_apply, transpose_add, fromBlocks_add, add_smul, neg_add]
          rw [this]; rfl
        map_smul' := fun r a => by
          have : f (r • a) = r • f a := by
            simp only [f, map_smul, Pi.smul_apply, transpose_smul, fromBlocks_smul, smul_eq_mul, mul_smul, smul_neg]
          rw [this]; rfl }
    have hd : ∀ a : Fin (n + 1) → ℝ, a ⬝ᵥ a = a 0 * a 0 + tl a ⬝ᵥ tl a := fun a => by
      simp only [dotProduct, Fin.sum_univ_succ]; rfl
    have h1 : ∀ a, f a * (f a)ᵀ = (a ⬝ᵥ a) • 1 := fun a => by
      simp only [f, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, (hc _).1, (hc _).2, transpose_neg,
        transpose_smul, transpose_one, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      rw [← fromBlocks_one, fromBlocks_smul, hd]
      congr 1 <;> (try simp) <;> module
    have h2 : ∀ a, (f a)ᵀ * f a = (a ⬝ᵥ a) • 1 := fun a => by
      simp only [f, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, (hc _).1, (hc _).2, transpose_neg,
        transpose_smul, transpose_one, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      rw [← fromBlocks_one, fromBlocks_smul, hd]
      congr 1 <;> (try simp) <;> module
    refine ⟨2 * d + 1, F, fun a => ⟨?_, ?_⟩⟩
    · change (f a).submatrix e e * ((f a).submatrix e e)ᵀ = _
      rw [transpose_submatrix, submatrix_mul_equiv, h1]
      ext i j; simp [Matrix.one_apply]
    · change ((f a).submatrix e e)ᵀ * (f a).submatrix e e = _
      rw [transpose_submatrix, submatrix_mul_equiv, h2]
      ext i j; simp [Matrix.one_apply]

/-- each linear matrix function factors through an orthogonal Clifford map -/
lemma fac {κ : Type} [Fintype κ] [DecidableEq κ] (C : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (c : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℝ) (a : Matrix κ ι ℝ) (b : Matrix ι κ ℝ),
      (∀ x, c x * (c x)ᵀ = (dotProduct x x) • 1 ∧ (c x)ᵀ * c x = (dotProduct x x) • 1) ∧ ∀ x, C x = a * c x * b := by
  obtain ⟨d, c, hc⟩ := exc n
  let D := Fin (d + 1)
  have pol : ∀ x y, c x * (c y)ᵀ + c y * (c x)ᵀ = (2 * dotProduct x y) • 1 := by
    intro a b
    have h1 := (hc (a + b)).1
    rw [map_add, transpose_add, add_mul, mul_add, mul_add, (hc a).1, (hc b).1, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm b a] at h1
    have h2 : c a * (c b)ᵀ + c b * (c a)ᵀ = (dotProduct a a • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) + c a * (c b)ᵀ +
      (c b * (c a)ᵀ + dotProduct b b • 1)) - dotProduct a a • 1 - dotProduct b b • 1 := by abel
    rw [h2, h1]; module
  have p0 : ∀ x y, (c x * (c y)ᵀ) 0 0 = dotProduct x y := fun x y => by
    have h1 := congrFun (congrFun (pol x y) 0) 0
    have h2 : (c y * (c x)ᵀ) 0 0 = (c x * (c y)ᵀ) 0 0 := by
      rw [← transpose_apply (c y * (c x)ᵀ), transpose_mul, transpose_transpose]
    rw [Matrix.add_apply, h2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    linarith
  let k : (Fin n → ℝ) →ₗ[ℝ] Matrix (D × κ) (D × κ) ℝ :=
    { toFun := fun x => c x ⊗ₖ (1 : Matrix κ κ ℝ)
      map_add' := fun x y => by rw [map_add, add_kronecker]
      map_smul' := fun r x => by rw [map_smul, smul_kronecker, RingHom.id_apply] }
  have kt : ∀ x, (k x)ᵀ = (c x)ᵀ ⊗ₖ (1 : Matrix κ κ ℝ) := fun x => by
    change (c x ⊗ₖ (1 : Matrix κ κ ℝ))ᵀ = _
    rw [← kroneckerMap_transpose, transpose_one]
  have hk : ∀ x, k x * (k x)ᵀ = (dotProduct x x) • 1 ∧ (k x)ᵀ * k x = (dotProduct x x) • 1 := by
    intro x
    rw [kt]
    change (c x ⊗ₖ (1 : Matrix κ κ ℝ)) * _ = _ ∧ _ * (c x ⊗ₖ (1 : Matrix κ κ ℝ)) = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, (hc x).1, (hc x).2, one_mul, smul_kronecker, one_kronecker_one]
    exact ⟨rfl, rfl⟩
  let u : Fin n → Fin n → ℝ := fun j => Pi.single j 1
  refine ⟨D × κ, inferInstance, inferInstance, k, Matrix.of fun i p => if i = p.2 then (if p.1 = 0 then 1 else 0) else 0,
    Matrix.of fun p l => ∑ j, c (u j) 0 p.1 * C (u j) p.2 l, hk, fun x => ?_⟩
  have hx : C x = ∑ j, x j • C (u j) := by
    conv_lhs => rw [show x = ∑ j, x j • u j from by
      ext i; simp [u, Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  have e1 : ∀ i (p : D × κ), ((Matrix.of fun i p => if i = p.2 then (if p.1 = 0 then 1 else 0) else 0 : Matrix κ (D × κ) ℝ) * k x) i p =
      if i = p.2 then c x 0 p.1 else 0 := by
    intro i p
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have : ∀ q r, k x (q, r) p = c x q p.1 * (1 : Matrix κ κ ℝ) r p.2 := fun q r => rfl
    simp only [this, Matrix.of_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_one, mul_zero]
    simp
  ext i l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [e1, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hx, Matrix.sum_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 := p0 x (u j)
  rw [Matrix.mul_apply] at h3
  simp only [transpose_apply] at h3
  have h4 : dotProduct x (u j) = x j := by simp [u]
  rw [Matrix.smul_apply, smul_eq_mul, ← h4, ← h3, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring
end

section
variable {n : ℕ}

lemma corealg {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (K : Matrix κ κ ℝ) (hK : IsUnit K.det)
    (c c' : Matrix ι ι ℝ) (hc : c' * c = 1) (a : Matrix κ ι ℝ) (b : Matrix ι κ ℝ) :
    (fromBlocks 1 (a * c) 0 1 * fromBlocks 1 0 (b * K⁻¹) 1 * fromBlocks K 0 0 (b * K⁻¹ * a + c') *
      fromBlocks 1 (-(K⁻¹ * a)) 0 1 * fromBlocks 1 0 0 c * fromBlocks 1 0 (-b) 1 : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) =
      fromBlocks (K + a * c * b) 0 0 1 := by
  have h1 : (fromBlocks 1 0 (b * K⁻¹) 1 * fromBlocks K 0 0 (b * K⁻¹ * a + c') * fromBlocks 1 (-(K⁻¹ * a)) 0 1 *
      fromBlocks 1 0 0 c : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) = fromBlocks K (-(a * c)) b 1 := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.mul_assoc b, nonsing_inv_mul _ hK, ← Matrix.mul_assoc K, mul_nonsing_inv _ hK, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc b, ← add_assoc, neg_add_cancel, zero_add, hc]
  calc _ = fromBlocks 1 (a * c) 0 1 * (fromBlocks 1 0 (b * K⁻¹) 1 * fromBlocks K 0 0 (b * K⁻¹ * a + c') * fromBlocks 1 (-(K⁻¹ * a)) 0 1 *
      fromBlocks 1 0 0 c) * fromBlocks 1 0 (-b) 1 := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h1]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_neg]
      congr 1 <;> simp

lemma core {κ ι σ : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (K : Matrix κ κ ℝ) (hK : IsUnit K.det) (c : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hc : ∀ x, c x * (c x)ᵀ = (dotProduct x x) • 1 ∧ (c x)ᵀ * c x = (dotProduct x x) • 1)
    (a : Matrix κ ι ℝ) (b : Matrix ι κ ℝ) (E : {a : Fin n → ℝ // dotProduct a a = 1} → Matrix σ σ ℝ)
    (W : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix (ι ⊕ σ) (ι ⊕ σ) ℝ) (cW : Continuous W) (uW : ∀ x, IsUnit (W x).det)
    (bW : ∀ (y : {a : Fin n → ℝ // dotProduct a a = 1}) (x : {x : Fin n → ℝ // dotProduct x x ≤ 1}), x.val = y.val →
      W x = fromBlocks (b * K⁻¹ * a + (c y.val)ᵀ) 0 0 (E y)) :
    ∃ V : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ, Continuous V ∧
      (∀ x, IsUnit (V x).det) ∧ ∀ (y : {a : Fin n → ℝ // dotProduct a a = 1}) (x : {x : Fin n → ℝ // dotProduct x x ≤ 1}), x.val = y.val →
        V x = fromBlocks (fromBlocks (K + a * c y.val * b) 0 0 1) 0 0 (fromBlocks (c y.val)ᵀ 0 0 (E y)) := by
  have cc : Continuous fun x : {x : Fin n → ℝ // dotProduct x x ≤ 1} => c x.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  let f : (κ ⊕ ι) ⊕ (ι ⊕ σ) ≃ (κ ⊕ ι) ⊕ (ι ⊕ σ) :=
    { toFun := fun i => match i with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
        | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
      invFun := fun i => match i with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
        | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
      left_inv := by rintro ((i | i) | (i | i)) <;> rfl
      right_inv := by rintro ((i | i) | (i | i)) <;> rfl }
  let s : {x : Fin n → ℝ // dotProduct x x ≤ 1} → ℝ := fun x => Real.sqrt (1 - dotProduct x.val x.val)
  have cs : Continuous s := Real.continuous_sqrt.comp (continuous_const.sub (dp_cont.comp continuous_subtype_val))
  have hs : ∀ x, s x * s x = 1 - dotProduct x.val x.val := fun x => Real.mul_self_sqrt (by linarith [x.property])
  let G0 : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ := fun x =>
    (fromBlocks (fromBlocks K 0 0 1) 0 0 (W x)).submatrix f f
  let L : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ := fun x =>
    fromBlocks (fromBlocks 1 (a * c x.val) 0 1 * fromBlocks 1 0 (b * K⁻¹) 1) 0 0 1
  let R1 : Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ := fromBlocks (fromBlocks 1 (-(K⁻¹ * a)) 0 1) 0 0 1
  let R3 : Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ := fromBlocks (fromBlocks 1 0 (-b) 1) 0 0 1
  let R2 : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ((κ ⊕ ι) ⊕ (ι ⊕ σ)) ℝ := fun x =>
    fromBlocks (fromBlocks 1 0 0 (c x.val)) (fromBlocks 0 0 (-(s x • 1)) 0) (fromBlocks 0 (s x • 1) 0 0) (fromBlocks (c x.val)ᵀ 0 0 1)
  have uR2 : ∀ x, IsUnit (R2 x).det := by
    intro x
    have h1 : R2 x * (R2 x)ᵀ = 1 := by
      simp only [R2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_transpose, (hc _).1, (hc _).2, transpose_neg,
        transpose_smul, transpose_one, transpose_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, smul_smul, add_zero, zero_add, hs, smul_zero, neg_zero]
      have h2 : (x.val ⬝ᵥ x.val) • (1 : Matrix ι ι ℝ) + -(s x • -(s x • 1)) = 1 := by
        rw [smul_neg, neg_neg, smul_smul, hs]; module
      have h3 : (1 - x.val ⬝ᵥ x.val) • (1 : Matrix ι ι ℝ) + (x.val ⬝ᵥ x.val) • 1 = 1 := by module
      rw [h2, h3]
      simp
    have h2 := congrArg det h1
    rw [det_mul, det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  have cR2 : Continuous R2 := by
    refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_
    · exact continuous_const.matrix_fromBlocks continuous_const continuous_const cc
    · exact continuous_const.matrix_fromBlocks continuous_const (cs.smul continuous_const).neg continuous_const
    · exact continuous_const.matrix_fromBlocks (cs.smul continuous_const) continuous_const continuous_const
    · exact cc.matrix_transpose.matrix_fromBlocks continuous_const continuous_const continuous_const
  have cL : Continuous L := ((continuous_const.matrix_fromBlocks (continuous_const.matrix_mul cc) continuous_const continuous_const).matrix_mul
    continuous_const).matrix_fromBlocks continuous_const continuous_const continuous_const
  have cG : Continuous G0 := (continuous_const.matrix_fromBlocks continuous_const continuous_const cW).matrix_submatrix _ _
  refine ⟨fun x => L x * G0 x * R1 * R2 x * R3, (((cL.matrix_mul cG).matrix_mul continuous_const).matrix_mul cR2).matrix_mul continuous_const,
    fun x => ?_, fun y x hx => ?_⟩
  · have u1 : IsUnit (L x).det := by simp [L]
    have u2 : IsUnit (G0 x).det := by
      simp only [G0, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]
      exact hK.mul (uW x)
    have u3 : IsUnit R1.det := by simp [R1]
    have u4 : IsUnit R3.det := by simp [R3]
    rw [det_mul, det_mul, det_mul, det_mul]
    exact (((u1.mul u2).mul u3).mul (uR2 x)).mul u4
  · have e1 : G0 x = fromBlocks (fromBlocks K 0 0 (b * K⁻¹ * a + (c y.val)ᵀ)) 0 0 (fromBlocks 1 0 0 (E y)) := by
      simp only [G0, bW y x hx]
      ext i j
      rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [f]
    have e2 : R2 x = fromBlocks (fromBlocks 1 0 0 (c y.val)) 0 0 (fromBlocks (c y.val)ᵀ 0 0 1) := by
      have : s x = 0 := by simp only [s, hx, y.property, sub_self, Real.sqrt_zero]
      simp only [R2, this, hx, zero_smul, neg_zero, fromBlocks_zero]
    have h3 := corealg K hK (c y.val) (c y.val)ᵀ (by rw [(hc _).2, y.property, one_smul]) a b
    beta_reduce
    rw [e1, e2, ← h3]
    simp only [L, R1, R3, hx]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    congr 1
    rw [fromBlocks_multiply]; simp
end

lemma split_dim (h1 : H1) (h2 : H2) (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hc : ∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1)
    (hu : ∀ a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}, IsUnit (M + c a.val).det) :
      ∃ (d t : ℕ) (e : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} → Matrix ((ι ⊕ Fin d) ⊕ Fin t) ((ι ⊕ Fin d) ⊕ Fin t) ℝ),
        (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
        Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
        ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}), x.val = a.val → W x = fromBlocks (fromBlocks (M + c a.val) 0 0 (e a.val)) 0 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · exact h1 ι M c hc hu
  · exact h2 m h ι M c hc hu

/-- the constant term is invertible -/
lemma linK (p1 : H1) (p2 : H2) (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℝ) (hK : IsUnit K.det)
    (C : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix κ κ ℝ)
    (h : ∀ a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}, IsUnit (K + C a.val).det) :
    ∃ (d t : ℕ) (e : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (W : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} → Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℝ),
      (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
      Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
      ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
        W x = fromBlocks (fromBlocks (K + C a.val) 0 0 (e a.val)) 0 0 1 := by
  obtain ⟨ι, _, _, c, a, b, hc, hC⟩ := fac C
  let c' : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun x => (c x)ᵀ
      map_add' := fun x y => by rw [map_add, transpose_add]
      map_smul' := fun r x => by rw [map_smul, transpose_smul, RingHom.id_apply] }
  obtain ⟨d, t, e, W, he, cW, uW, bW⟩ := split_dim p1 p2 m ι (b * K⁻¹ * a) c' (fun x => by
      change (c x)ᵀ * (c x)ᵀᵀ = _ ∧ (c x)ᵀᵀ * (c x)ᵀ = _
      rw [transpose_transpose]; exact ⟨(hc x).2, (hc x).1⟩) (fun y => by
      change IsUnit (b * K⁻¹ * a + (c y.val)ᵀ).det
      have h1 := congrArg det (corealg K hK (c y.val) (c y.val)ᵀ (by rw [(hc _).2, y.property, one_smul]) a b)
      rw [← hC, det_mul, det_mul, det_mul, det_mul, det_mul] at h1
      simp only [det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, one_mul] at h1
      have h2 := h y
      rw [← h1] at h2
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h2))
  let g1 : ι ⊕ (Fin d ⊕ Fin t) ≃ (ι ⊕ Fin d) ⊕ Fin t := (Equiv.sumAssoc _ _ _).symm
  obtain ⟨V, cV, uV, bV⟩ := core K hK c hc a b (fun y => fromBlocks (e y.val) 0 0 (1 : Matrix (Fin t) (Fin t) ℝ))
    (fun x => (W x).submatrix g1 g1) (cW.matrix_submatrix _ _) (fun x => by rw [det_submatrix_equiv_self]; exact uW x)
    (fun y x hx => by
      beta_reduce
      rw [bW y x hx]
      ext i j
      rcases i with i | i | i <;> rcases j with j | j | j <;> simp [g1, c', Matrix.one_apply])
  let p := Fintype.card ι
  let e1 : Fin (p + d) ≃ ι ⊕ Fin d := finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr (Equiv.refl _))
  let e2 : Fin (p + t) ≃ ι ⊕ Fin t := finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr (Equiv.refl _))
  let f : (κ ⊕ (ι ⊕ Fin d)) ⊕ (ι ⊕ Fin t) ≃ (κ ⊕ ι) ⊕ (ι ⊕ (Fin d ⊕ Fin t)) :=
    { toFun := fun i => match i with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl i)
        | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inl i))
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
        | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr i))
      invFun := fun i => match i with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr (Sum.inl i))
        | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inl (Sum.inr (Sum.inr i))
        | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr i)
      left_inv := by rintro ((i | i | i) | (i | i)) <;> rfl
      right_inv := by rintro ((i | i) | (i | i | i)) <;> rfl }
  let h1 : (κ ⊕ Fin (p + d)) ⊕ Fin (p + t) ≃ (κ ⊕ (ι ⊕ Fin d)) ⊕ (ι ⊕ Fin t) := ((Equiv.refl κ).sumCongr e1).sumCongr e2
  let E : (Fin (m + 1) → ℝ) → Matrix (ι ⊕ Fin d) (ι ⊕ Fin d) ℝ := fun x => fromBlocks (c x)ᵀ 0 0 (e x)
  let F : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (p + d)) (Fin (p + d)) ℝ :=
    { toFun := fun x => (E x).submatrix e1 e1
      map_add' := fun x y => by
        have : E (x + y) = E x + E y := by simp only [E, map_add, transpose_add, fromBlocks_add, add_zero]
        rw [this]; rfl
      map_smul' := fun r x => by
        have : E (r • x) = r • E x := by simp only [E, map_smul, transpose_smul, fromBlocks_smul, smul_zero]
        rw [this]; rfl }
  have hE : ∀ x, E x * (E x)ᵀ = (dotProduct x x) • 1 ∧ (E x)ᵀ * E x = (dotProduct x x) • 1 := fun x => by
    simp only [E, fromBlocks_transpose, fromBlocks_multiply, transpose_transpose, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, (hc _).1, (hc _).2, (he _).1, (he _).2]
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨p + d, p + t, F, fun x => ((V x).submatrix f f).submatrix h1 h1, fun x => ⟨?_, ?_⟩,
    (cV.matrix_submatrix _ _).matrix_submatrix _ _, fun x => ?_, fun y x hx => ?_⟩
  · change (E x).submatrix e1 e1 * ((E x).submatrix e1 e1)ᵀ = _
    rw [transpose_submatrix, submatrix_mul_equiv, (hE x).1]
    ext i j; simp [Matrix.one_apply]
  · change ((E x).submatrix e1 e1)ᵀ * (E x).submatrix e1 e1 = _
    rw [transpose_submatrix, submatrix_mul_equiv, (hE x).2]
    ext i j; simp [Matrix.one_apply]
  · rw [det_submatrix_equiv_self, det_submatrix_equiv_self]; exact uV x
  · beta_reduce
    rw [bV y x hx, ← hC]
    have q1 : (fromBlocks (fromBlocks (K + C y.val) 0 0 1) 0 0 (fromBlocks (c y.val)ᵀ 0 0 (fromBlocks (e y.val) 0 0 1)) :
        Matrix ((κ ⊕ ι) ⊕ (ι ⊕ (Fin d ⊕ Fin t))) ((κ ⊕ ι) ⊕ (ι ⊕ (Fin d ⊕ Fin t))) ℝ).submatrix f f =
        fromBlocks (fromBlocks (K + C y.val) 0 0 (E y.val)) 0 0 1 := by
      ext i j
      rcases i with (i | i | i) | (i | i) <;> rcases j with (j | j | j) | (j | j) <;> simp [f, E, Matrix.one_apply]
    rw [q1]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [h1, F, Matrix.one_apply]

/-- a small multiple of the identity makes a matrix invertible -/
lemma shift {κ : Type} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ IsUnit (K + r • 1).det := by
  obtain ⟨r, hr, hn⟩ := (Set.Ioo_infinite hε).exists_notMem_finset (charpoly (-K)).roots.toFinset
  refine ⟨r, hr.1, hr.2, isUnit_iff_ne_zero.2 fun h => hn ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← h]
  congr 1
  rw [sub_neg_eq_add, add_comm]
  congr 1
  ext i j
  simp [diagonal_apply, Matrix.one_apply]

theorem main : H1 → H2 → HU := by
  intro p1 p2 m N S B w hw
  let Q : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (S → Matrix κ κ ℝ) → Prop := fun κ _ _ w =>
    ∃ (d t : ℕ) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (W : B → Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℝ),
      (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
      Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
      ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1
  have hA : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (w w' : S → Matrix κ κ ℝ) (l r : B → Matrix κ κ ℝ), Continuous l →
      Continuous r → (∀ x, IsUnit (l x).det) → (∀ x, IsUnit (r x).det) →
      (∀ (a : S) (x : B), x.val = a.val → w a = l x * w' a * r x) → Q κ w' → Q κ w := by
    intro κ _ _ w w' l r cl cr ul ur e ⟨d, t, c, W, hc, cW, uW, bW⟩
    have ub : ∀ M : Matrix κ κ ℝ, IsUnit M.det →
        IsUnit (fromBlocks (fromBlocks M 0 0 1) 0 0 1 : Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℝ).det := fun M h => by
      rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one]; exact h
    have cb : ∀ M : B → Matrix κ κ ℝ, Continuous M → Continuous fun x =>
        (fromBlocks (fromBlocks (M x) 0 0 1) 0 0 1 : Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℝ) := fun M h =>
      (h.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_fromBlocks continuous_const
        continuous_const continuous_const
    refine ⟨d, t, c, fun x => fromBlocks (fromBlocks (l x) 0 0 1) 0 0 1 * W x * fromBlocks (fromBlocks (r x) 0 0 1) 0 0 1, hc,
      ((cb l cl).matrix_mul cW).matrix_mul (cb r cr), fun x => ?_, fun a x hx => ?_⟩
    · rw [det_mul, det_mul]
      exact ((ub _ (ul x)).mul (uW x)).mul (ub _ (ur x))
    · beta_reduce
      rw [bW a x hx, e a x hx]
      simp [fromBlocks_multiply]
  have hB : ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (w : S → Matrix κ κ ℝ),
      Q (κ ⊕ κ') (fun a => fromBlocks (w a) 0 0 1) → Q κ w := by
    intro κ κ' _ _ _ _ w ⟨d, t, c, W, hc, cW, uW, bW⟩
    let ψ : κ' ⊕ Fin t ≃ Fin (Fintype.card κ' + t) := ((Fintype.equivFin κ').sumCongr (Equiv.refl _)).trans finSumFinEquiv
    let f : (κ ⊕ Fin d) ⊕ (κ' ⊕ Fin t) ≃ ((κ ⊕ κ') ⊕ Fin d) ⊕ Fin t :=
      { toFun := fun i => match i with
          | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
          | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr i)
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl (Sum.inr i))
          | Sum.inr (Sum.inr i) => Sum.inr i
        invFun := fun i => match i with
          | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i)
          | Sum.inl (Sum.inr i) => Sum.inl (Sum.inr i)
          | Sum.inl (Sum.inl (Sum.inr i)) => Sum.inr (Sum.inl i)
          | Sum.inr i => Sum.inr (Sum.inr i)
        left_inv := by rintro ((i | i) | (i | i)) <;> rfl
        right_inv := by rintro (((i | i) | i) | i) <;> rfl }
    let g := ((Equiv.refl (κ ⊕ Fin d)).sumCongr ψ.symm).trans f
    refine ⟨d, Fintype.card κ' + t, c, fun x => (W x).submatrix g g, hc, cW.matrix_submatrix _ _, fun x => ?_, fun a x hx => ?_⟩
    · rw [det_submatrix_equiv_self]; exact uW x
    · beta_reduce
      rw [bW a x hx]
      have h1 : (fromBlocks (fromBlocks (fromBlocks (w a) 0 0 (1 : Matrix κ' κ' ℝ)) 0 0 (c a.val)) 0 0 (1 : Matrix (Fin t) (Fin t) ℝ)).submatrix f f =
          fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1 := by
        ext i j
        rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [f, Matrix.one_apply]
      have h2 : ∀ M : Matrix (κ ⊕ Fin d) (κ ⊕ Fin d) ℝ, (fromBlocks M 0 0 1 : Matrix ((κ ⊕ Fin d) ⊕ (κ' ⊕ Fin t)) ((κ ⊕ Fin d) ⊕ (κ' ⊕ Fin t)) ℝ).submatrix
          ((Equiv.refl (κ ⊕ Fin d)).sumCongr ψ.symm) ((Equiv.refl (κ ⊕ Fin d)).sumCongr ψ.symm) = fromBlocks M 0 0 1 := by
        intro M
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
      rw [← h2, ← h1]
      rfl
  have hL : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℝ) (C : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix κ κ ℝ),
      (∀ a : S, IsUnit (K + C a.val).det) → Q κ (fun a => K + C a.val) := by
    intro κ _ _ K C h
    have cC : Continuous fun a : S => K + C a.val :=
      continuous_const.add ((LinearMap.continuous_of_finiteDimensional C).comp continuous_subtype_val)
    obtain ⟨ε, hε, hn⟩ := near (fun a : S => K + C a.val) cC h
    obtain ⟨r, r0, r1, hr⟩ := shift K ε hε
    obtain ⟨uP, H, cH, uH, hH⟩ := hn (fun a => K + r • 1 + C a.val)
      (continuous_const.add ((LinearMap.continuous_of_finiteDimensional C).comp continuous_subtype_val)) (fun i j a => by
        have e : (K + r • 1 + C a.val) i j - (K + C a.val) i j = r * (1 : Matrix κ κ ℝ) i j := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [e, Matrix.one_apply]
        split_ifs
        · rw [mul_one, abs_of_pos r0]; exact r1
        · rw [mul_zero, abs_zero]; exact hε)
    exact hA κ _ (fun a => K + r • 1 + C a.val) (fun _ => 1) H continuous_const cH (fun _ => by simp) uH
      (fun a x hx => by rw [one_mul]; exact hH a x hx) (linK p1 p2 m κ (K + r • 1) hr C uP)
  obtain ⟨φ, hφ, H, cH, uH, hH⟩ := polyn (fun a : S => w a) w.continuous hw
  have hP : Q (Fin N) (fun a : S => Matrix.of fun i j => MvPolynomial.eval a.val (φ i j)) := by
    refine linz (n := m + 1) Q (fun κ _ _ w w' l r cl cr ul ur e h => ?_) hB hL
      (∑ i, ∑ j, (φ i j).totalDegree) (Fin N) φ (fun i j => ?_) hφ
    · exact hA κ w w' (fun x => l x.val) (fun x => r x.val) (cl.comp continuous_subtype_val) (cr.comp continuous_subtype_val)
        (fun x => ul _) (fun x => ur _) (fun a x hx => by beta_reduce; rw [hx]; exact e a) h
    · have h2 : (φ i j).totalDegree ≤ ∑ j, (φ i j).totalDegree :=
        Finset.single_le_sum (f := fun j => (φ i j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h3 : ∑ j, (φ i j).totalDegree ≤ ∑ i, ∑ j, (φ i j).totalDegree :=
        Finset.single_le_sum (f := fun i => ∑ j, (φ i j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  obtain ⟨d, t, c, W, hc, cW, uW, bW⟩ := hA (Fin N) (fun a => w a) _ (fun _ => 1) H continuous_const cH (fun _ => by simp) uH
    (fun a x hx => by rw [one_mul]; exact hH a x hx) hP
  exact ⟨d, t, c, ⟨W, cW⟩, hc, uW, bW⟩


end Lin

namespace Lat
section PartA1
namespace Ov
open Matrix

def Cl {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (e : (Fin n → ℝ) →ₗ[ℝ] Matrix δ δ ℝ) : Prop :=
  ∀ a, e a * (e a)ᵀ = (a ⬝ᵥ a) • 1 ∧ (e a)ᵀ * e a = (a ⬝ᵥ a) • 1

abbrev dd {κ δ τ : Type} [DecidableEq τ] (f : Matrix κ κ ℝ) (e : Matrix δ δ ℝ) : Matrix ((κ ⊕ δ) ⊕ τ) ((κ ⊕ δ) ⊕ τ) ℝ :=
  fromBlocks (fromBlocks f 0 0 e) 0 0 1

def Good (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] (f : (Fin n → ℝ) → Matrix κ κ ℝ) : Prop :=
  ∃ (δ τ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (_ : Fintype τ) (_ : DecidableEq τ)
    (e : (Fin n → ℝ) →ₗ[ℝ] Matrix δ δ ℝ) (W : (Fin n → ℝ) → Matrix ((κ ⊕ δ) ⊕ τ) ((κ ⊕ δ) ⊕ τ) ℝ),
    Cl e ∧ Continuous W ∧ (∀ x, IsUnit (W x).det) ∧ ∀ a, a ⬝ᵥ a = 1 → W a = dd (f a) (e a)

section
variable {n : ℕ} {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

lemma dd_det {δ τ : Type} [Fintype δ] [DecidableEq δ] [Fintype τ] [DecidableEq τ] (f : Matrix κ κ ℝ) (e : Matrix δ δ ℝ) :
    (dd (τ := τ) f e).det = f.det * e.det := by
  rw [dd, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one]

lemma dd_mul {δ τ : Type} [Fintype δ] [DecidableEq δ] [Fintype τ] [DecidableEq τ] (f g : Matrix κ κ ℝ) (e e' : Matrix δ δ ℝ) :
    (dd (τ := τ) f e) * dd g e' = dd (f * g) (e * e') := by
  simp [dd, fromBlocks_multiply]

lemma dd_cont {δ τ : Type} [Fintype δ] [DecidableEq δ] [Fintype τ] [DecidableEq τ] {X : Type} [TopologicalSpace X]
    {f : X → Matrix κ κ ℝ} {e : X → Matrix δ δ ℝ} (hf : Continuous f) (he : Continuous e) :
    Continuous fun x => dd (τ := τ) (f x) (e x) :=
  (hf.matrix_fromBlocks continuous_const continuous_const he).matrix_fromBlocks continuous_const continuous_const continuous_const

lemma nn {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma dp_cont : Continuous fun x : Fin n → ℝ => x ⬝ᵥ x := by
  simp only [dotProduct]; fun_prop

lemma lin_cont {δ : Type} [Fintype δ] [DecidableEq δ] (e : (Fin n → ℝ) →ₗ[ℝ] Matrix δ δ ℝ) : Continuous e :=
  LinearMap.continuous_of_finiteDimensional e

lemma inj_unit {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (h : ∀ v, A *ᵥ v = 0 → v = 0) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  exact hv (h v h1)

lemma good_mul {f g : (Fin n → ℝ) → Matrix κ κ ℝ} (P Q : (Fin n → ℝ) → Matrix κ κ ℝ) (cP : Continuous P) (cQ : Continuous Q)
    (uP : ∀ x, IsUnit (P x).det) (uQ : ∀ x, IsUnit (Q x).det) (h : ∀ a, a ⬝ᵥ a = 1 → f a = P a * g a * Q a) (hg : Good n g) : Good n f := by
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := hg
  refine ⟨δ, τ, ‹_›, ‹_›, ‹_›, ‹_›, e, fun x => dd (P x) 1 * W x * dd (Q x) 1, he, ?_, fun x => ?_, fun a ha => ?_⟩
  · exact ((dd_cont cP continuous_const).matrix_mul cW).matrix_mul (dd_cont cQ continuous_const)
  · rw [det_mul, det_mul, dd_det, dd_det, det_one, mul_one, mul_one]
    exact ((uP x).mul (uW x)).mul (uQ x)
  · beta_reduce
    rw [hW a ha, dd_mul, dd_mul, one_mul, mul_one, h a ha]

lemma good_congr {f g : (Fin n → ℝ) → Matrix κ κ ℝ} (h : ∀ a, a ⬝ᵥ a = 1 → f a = g a) (hg : Good n g) : Good n f :=
  good_mul (fun _ => 1) (fun _ => 1) continuous_const continuous_const (by simp) (by simp) (fun a ha => by rw [h a ha]; simp) hg

lemma good_re {f : (Fin n → ℝ) → Matrix κ κ ℝ} {g : (Fin n → ℝ) → Matrix κ' κ' ℝ} (σ : κ ≃ κ')
    (h : ∀ a, a ⬝ᵥ a = 1 → f a = (g a).submatrix σ σ) (hg : Good n g) : Good n f := by
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := hg
  let s : (κ ⊕ δ) ⊕ τ ≃ (κ' ⊕ δ) ⊕ τ := (σ.sumCongr (Equiv.refl _)).sumCongr (Equiv.refl _)
  refine ⟨δ, τ, ‹_›, ‹_›, ‹_›, ‹_›, e, fun x => (W x).submatrix s s, he, ?_, fun x => ?_, fun a ha => ?_⟩
  · exact cW.matrix_submatrix s s
  · rw [det_submatrix_equiv_self]; exact uW x
  · beta_reduce
    rw [hW a ha, h a ha]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [s, one_apply]

lemma good_sum {f : (Fin n → ℝ) → Matrix κ κ ℝ} (g : (Fin n → ℝ) → Matrix κ' κ' ℝ) (cg : Continuous g) (ug : ∀ x, IsUnit (g x).det)
    (hg : Good n fun x => fromBlocks (f x) 0 0 (g x)) : Good n f := by
  have h1 : Good n fun x => fromBlocks (f x) 0 0 (1 : Matrix κ' κ' ℝ) := by
    refine good_mul (fun _ => 1) (fun x => fromBlocks 1 0 0 (g x)⁻¹) continuous_const ?_ (by simp) (fun x => ?_) (fun a _ => ?_) hg
    · refine Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const ?_
      have : (fun x => (g x)⁻¹) = fun x => ((g x).det)⁻¹ • (g x).adjugate := by
        funext x; rw [inv_def, Ring.inverse_eq_inv']
      rw [this]
      exact (cg.matrix_det.inv₀ fun x => (ug x).ne_zero).smul cg.matrix_adjugate
    · rw [det_fromBlocks_zero₂₁, det_one, one_mul]
      exact isUnit_nonsing_inv_det _ (ug x)
    · simp [fromBlocks_multiply, mul_nonsing_inv _ (ug a)]
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := h1
  let s : (κ ⊕ δ) ⊕ (κ' ⊕ τ) ≃ ((κ ⊕ κ') ⊕ δ) ⊕ τ :=
    { toFun := fun i => match i with
        | .inl (.inl a) => .inl (.inl (.inl a))
        | .inl (.inr a) => .inl (.inr a)
        | .inr (.inl a) => .inl (.inl (.inr a))
        | .inr (.inr a) => .inr a
      invFun := fun i => match i with
        | .inl (.inl (.inl a)) => .inl (.inl a)
        | .inl (.inr a) => .inl (.inr a)
        | .inl (.inl (.inr a)) => .inr (.inl a)
        | .inr a => .inr (.inr a)
      left_inv := by rintro ((a | a) | (a | a)) <;> rfl
      right_inv := by rintro (((a | a) | a) | a) <;> rfl }
  refine ⟨δ, κ' ⊕ τ, ‹_›, ‹_›, inferInstance, inferInstance, e, fun x => (W x).submatrix s s, he, cW.matrix_submatrix s s, fun x => ?_, fun a ha => ?_⟩
  · rw [det_submatrix_equiv_self]; exact uW x
  · beta_reduce
    rw [hW a ha]
    ext i j
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [s, one_apply]

lemma good_hom (H : ℝ → (Fin n → ℝ) → Matrix κ κ ℝ) (cH : Continuous fun p : ℝ × (Fin n → ℝ) => H p.1 p.2)
    (uH : ∀ t, 0 ≤ t → t ≤ 1 → ∀ a, a ⬝ᵥ a = 1 → IsUnit (H t a).det) (hg : Good n (H 1)) : Good n (H 0) := by
  classical
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := hg
  let ρ : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
  have cρ : Continuous ρ := Real.continuous_sqrt.comp dp_cont
  let c : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (max (ρ x) (1 / 2))⁻¹ • x
  have hm : ∀ x, 0 < max (ρ x) (1 / 2) := fun x => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have cc : Continuous c := ((cρ.max continuous_const).inv₀ fun x => (hm x).ne').smul continuous_id
  let s : (Fin n → ℝ) → ℝ := fun x => max 0 (2 - 2 * ρ x)
  have cs : Continuous s := continuous_const.max (continuous_const.sub (continuous_const.mul cρ))
  have hρ : ∀ x, ρ x * ρ x = x ⬝ᵥ x := fun x => Real.mul_self_sqrt (nn x)
  have hc : ∀ x, 1 / 2 ≤ ρ x → c x ⬝ᵥ c x = 1 := fun x hx => by
    have h0 : ρ x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
    have h1 : c x ⬝ᵥ c x = (ρ x)⁻¹ * ((ρ x)⁻¹ * (x ⬝ᵥ x)) := by
      simp only [c, max_eq_left hx, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [h1, ← hρ, ← mul_assoc, mul_assoc, inv_mul_cancel_left₀ h0, inv_mul_cancel₀ h0]
  refine ⟨δ, τ, ‹_›, ‹_›, ‹_›, ‹_›, e, fun x => if ρ x ≤ 1 / 2 then W ((2 : ℝ) • x) else dd (H (s x) (c x)) (e (c x)), he, ?_, fun x => ?_, fun a ha => ?_⟩
  · refine Continuous.if_le (cW.comp (continuous_const_smul (2:ℝ))) (dd_cont (cH.comp (cs.prodMk cc)) ((lin_cont e).comp cc)) cρ continuous_const fun x hx => ?_
    have h1 : c x = (2 : ℝ) • x := by simp [c, hx]
    have h2 : s x = 1 := by simp only [s, hx]; norm_num
    have h3 := hc x hx.ge
    rw [h1] at h3 ⊢
    rw [hW _ h3, h2]
  · beta_reduce
    split_ifs with h
    · exact uW _
    · rw [dd_det]
      push Not at h
      have h3 := hc x h.le
      refine (uH _ (le_max_left _ _) (max_le zero_le_one (by linarith)) _ h3).mul ?_
      have h4 := congrArg det (he (c x)).1
      rw [h3, one_smul, det_one, det_mul] at h4
      exact IsUnit.of_mul_eq_one _ h4
  · have h1 : ρ a = 1 := by simp [ρ, ha]
    have h2 : c a = a := by simp only [c, h1]; norm_num
    have h3 : s a = 0 := by simp only [s, h1]; norm_num
    beta_reduce
    rw [if_neg (by rw [h1]; norm_num), h2, h3]

lemma good_cl (e : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (he : Cl e) : Good n fun x => e x := by
  let s : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (1 - x ⬝ᵥ x)
  have cs : Continuous s := Real.continuous_sqrt.comp (continuous_const.sub dp_cont)
  let e' : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ := (transposeLinearEquiv κ κ ℝ ℝ).toLinearMap ∘ₗ e
  have h' : ∀ x, e' x = (e x)ᵀ := fun x => rfl
  refine ⟨κ, Empty, inferInstance, inferInstance, inferInstance, inferInstance, e', fun x => fromBlocks (fromBlocks (e x) (-(s x) • 1) (s x • 1) (e x)ᵀ) 0 0 1, fun a => ?_, ?_, fun x => ?_, fun a ha => ?_⟩
  · rw [h', transpose_transpose]; exact ⟨(he a).2, (he a).1⟩
  · refine Continuous.matrix_fromBlocks (Continuous.matrix_fromBlocks (lin_cont e) ?_ ?_ (lin_cont e).matrix_transpose) continuous_const continuous_const continuous_const
    · exact cs.neg.smul continuous_const
    · exact cs.smul continuous_const
  · rw [det_fromBlocks_zero₂₁, det_one, mul_one]
    have h1 : fromBlocks (e x) (-(s x) • 1) (s x • 1) (e x)ᵀ * fromBlocks (e x)ᵀ (s x • 1) (-(s x) • 1) (e x) = (x ⬝ᵥ x + s x * s x) • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) := by
      rw [fromBlocks_multiply, (he x).1, (he x).2, ← fromBlocks_one, fromBlocks_smul]
      congr 1 <;> simp [add_smul, smul_smul, mul_comm, add_comm]
    have h2 : 0 < x ⬝ᵥ x + s x * s x := by
      have h3 := nn x
      rcases h3.eq_or_lt with h | h
      · simp [s, ← h]
      · exact add_pos_of_pos_of_nonneg h (mul_self_nonneg _)
    have h4 := congrArg det h1
    rw [det_mul, det_smul, det_one, mul_one] at h4
    exact isUnit_of_mul_isUnit_left (h4 ▸ isUnit_iff_ne_zero.2 (pow_ne_zero _ h2.ne'))
  · have : s a = 0 := by simp [s, ha]
    beta_reduce
    rw [this, h']; simp
end
end Ov
end PartA1

section PartA2
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def sh (g : ℕ → κ → ℝ) : ℕ → κ → ℝ
  | 0 => 0
  | e + 1 => g e

def ac (ω : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | e + 1 => ω ^ 2 - ω * r e

def bc (N : ℕ) (ω : ℝ) (r : ℕ → ℝ) (e : ℕ) : ℝ :=
  (if e < N then ω ^ 2 - ω * r (e + 1) else 0) + if e = 0 then 0 else -(ω * r e)


lemma two_dp (x y : κ → ℝ) : 2 * (x ⬝ᵥ y) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have := nn (x - y)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at this
  linarith

lemma est1 (N : ℕ) (f g : ℕ → κ → ℝ) (F G : ℕ → Matrix κ κ ℝ) (r : ℕ → ℝ) (ω η : ℝ) (hω : 0 ≤ ω) (hf : f (N + 1) = 0)
    (hr : ∀ e ≤ N, r e = 0 ∨ G e = (F e)ᵀ)
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ ((G e - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2) (hη : 0 ≤ η) :
    ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + (G e *ᵥ g e) ⬝ᵥ (G e *ᵥ g e))
      + ∑ e ∈ range (N + 1), (ω • sh g e - r e • g e) ⬝ᵥ (ω • sh g e - r e • g e)
      + ∑ e ∈ range (N + 1), (ω • f (e + 1) - r e • f e) ⬝ᵥ (ω • f (e + 1) - r e • f e)
      - ω * η * ∑ e ∈ range (N + 1), (f e ⬝ᵥ f e + g e ⬝ᵥ g e)
    ≤ ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - r e • g e)) ⬝ᵥ (F e *ᵥ f e - (ω • sh g e - r e • g e))
      + (ω • f (e + 1) - r e • f e + G e *ᵥ g e) ⬝ᵥ (ω • f (e + 1) - r e • f e + G e *ᵥ g e)) := by
  let p : ℕ → ℝ := fun e => f e ⬝ᵥ ((F e)ᵀ *ᵥ sh g e)
  let q : ℕ → ℝ := fun e => f (e + 1) ⬝ᵥ (G e *ᵥ g e)
  have h1 : ∀ e ∈ range (N + 1), (F e *ᵥ f e - (ω • sh g e - r e • g e)) ⬝ᵥ (F e *ᵥ f e - (ω • sh g e - r e • g e))
      + (ω • f (e + 1) - r e • f e + G e *ᵥ g e) ⬝ᵥ (ω • f (e + 1) - r e • f e + G e *ᵥ g e)
      = ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + (G e *ᵥ g e) ⬝ᵥ (G e *ᵥ g e)) + (ω • sh g e - r e • g e) ⬝ᵥ (ω • sh g e - r e • g e)
        + (ω • f (e + 1) - r e • f e) ⬝ᵥ (ω • f (e + 1) - r e • f e) + 2 * ω * (q e - p e) := by
    intro e he
    have h2 : (F e *ᵥ f e) ⬝ᵥ sh g e = p e := by
      simp only [p]; rw [dotProduct_mulVec, vecMul_transpose]
    have h3 : r e * ((F e *ᵥ f e) ⬝ᵥ g e) = r e * (f e ⬝ᵥ (G e *ᵥ g e)) := by
      rcases hr e (by simpa [Nat.lt_succ_iff] using he) with h | h
      · rw [h]; simp
      · rw [h, dotProduct_mulVec, vecMul_transpose]
    have h4 : (F e *ᵥ f e - (ω • sh g e - r e • g e)) ⬝ᵥ (F e *ᵥ f e - (ω • sh g e - r e • g e)) =
        (F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + (ω • sh g e - r e • g e) ⬝ᵥ (ω • sh g e - r e • g e) - 2 * (ω * ((F e *ᵥ f e) ⬝ᵥ sh g e) - r e * ((F e *ᵥ f e) ⬝ᵥ g e)) := by
      generalize F e *ᵥ f e = A
      have : ω * (A ⬝ᵥ sh g e) - r e * (A ⬝ᵥ g e) = A ⬝ᵥ (ω • sh g e - r e • g e) := by
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]; rfl
      rw [this]
      generalize (ω • sh g e - r e • g e) = B
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm B A]; ring
    have h5 : (ω • f (e + 1) - r e • f e + G e *ᵥ g e) ⬝ᵥ (ω • f (e + 1) - r e • f e + G e *ᵥ g e) =
        (G e *ᵥ g e) ⬝ᵥ (G e *ᵥ g e) + (ω • f (e + 1) - r e • f e) ⬝ᵥ (ω • f (e + 1) - r e • f e) + 2 * (ω * q e - r e * (f e ⬝ᵥ (G e *ᵥ g e))) := by
      simp only [q]
      generalize G e *ᵥ g e = A
      have : ω * (f (e + 1) ⬝ᵥ A) - r e * (f e ⬝ᵥ A) = (ω • f (e + 1) - r e • f e) ⬝ᵥ A := by
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
      rw [this]
      generalize (ω • f (e + 1) - r e • f e) = B
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm A B]; ring
    rw [h4, h5, h2, h3]; ring
  rw [Finset.sum_congr rfl h1]
  have h6 : ∑ e ∈ range (N + 1), (q e - p e) = ∑ e ∈ range N, (q e - p (e + 1)) := by
    rw [sum_sub_distrib, sum_range_succ, sum_range_succ' p, sum_sub_distrib]
    have : q N = 0 := by simp [q, hf]
    have h7 : p 0 = 0 := by simp [p, sh]
    rw [this, h7]; ring
  have h8 : -(η * ∑ e ∈ range (N + 1), (f e ⬝ᵥ f e + g e ⬝ᵥ g e)) / 2 ≤ ∑ e ∈ range (N + 1), (q e - p e) := by
    rw [h6]
    have h9 : ∑ e ∈ range N, (f (e + 1) ⬝ᵥ f (e + 1) + g e ⬝ᵥ g e) ≤ ∑ e ∈ range (N + 1), (f e ⬝ᵥ f e + g e ⬝ᵥ g e) := by
      rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun e => f e ⬝ᵥ f e), sum_range_succ (fun e => g e ⬝ᵥ g e)]
      linarith [nn (f 0), nn (g N)]
    have h10 : ∑ e ∈ range N, -(η * (f (e + 1) ⬝ᵥ f (e + 1) + g e ⬝ᵥ g e) / 2) ≤ ∑ e ∈ range N, (q e - p (e + 1)) := by
      refine sum_le_sum fun e he => ?_
      have := (abs_le.1 (hc e (mem_range.1 he) (f (e + 1)) (g e))).1
      rw [sub_mulVec, dotProduct_sub] at this
      exact this
    rw [sum_neg_distrib, ← sum_div, ← mul_sum] at h10
    nlinarith [mul_le_mul_of_nonneg_left h9 hη]
  simp only [sum_add_distrib, ← mul_sum] at h8 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h8 hω]

lemma sqb (ω r : ℝ) (hω : 0 ≤ ω) (hr : 0 ≤ r) (x y : κ → ℝ) :
    (ω ^ 2 - ω * r) * (x ⬝ᵥ x) + (r ^ 2 - ω * r) * (y ⬝ᵥ y) ≤ (ω • x - r • y) ⬝ᵥ (ω • x - r • y) := by
  have h := mul_le_mul_of_nonneg_left (two_dp x y) (mul_nonneg hω hr)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_comm y x, smul_eq_mul]
  nlinarith

lemma est2f (N : ℕ) (f : ℕ → κ → ℝ) (r : ℕ → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (hr : ∀ e ≤ N, 0 ≤ r e) (hf : f (N + 1) = 0) :
    ∑ e ∈ range (N + 1), (ac ω r e + (r e ^ 2 - ω * r e)) * (f e ⬝ᵥ f e) ≤
      ∑ e ∈ range (N + 1), (ω • f (e + 1) - r e • f e) ⬝ᵥ (ω • f (e + 1) - r e • f e) := by
  have h1 := sum_le_sum fun e (he : e ∈ range (N + 1)) => sqb ω (r e) hω (hr e (by simpa [Nat.lt_succ_iff] using he)) (f (e + 1)) (f e)
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∑ e ∈ range (N + 1), ac ω r e * (f e ⬝ᵥ f e) = ∑ e ∈ range (N + 1), (ω ^ 2 - ω * r e) * (f (e + 1) ⬝ᵥ f (e + 1)) := by
    have h3 := sum_range_succ (fun e => ac ω r e * (f e ⬝ᵥ f e)) (N + 1)
    rw [sum_range_succ' (fun e => ac ω r e * (f e ⬝ᵥ f e)) (N + 1)] at h3
    simp only [hf, dotProduct_zero, mul_zero, add_zero, ac, zero_mul] at h3
    exact h3.symm
  simp only [add_mul, sum_add_distrib]
  rw [h2]

lemma est2g (N : ℕ) (g : ℕ → κ → ℝ) (r : ℕ → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (hr : ∀ e ≤ N, 0 ≤ r e) :
    ∑ e ∈ range (N + 1), (bc N ω r e + r e ^ 2) * (g e ⬝ᵥ g e) ≤
      ∑ e ∈ range (N + 1), (ω • sh g e - r e • g e) ⬝ᵥ (ω • sh g e - r e • g e) := by
  rw [sum_range_succ' (fun e => (ω • sh g e - r e • g e) ⬝ᵥ (ω • sh g e - r e • g e))]
  have h1 := sum_le_sum fun e (he : e ∈ range N) => sqb ω (r (e + 1)) hω (hr (e + 1) (mem_range.1 he)) (g e) (g (e + 1))
  have h0 : (ω • sh g 0 - r 0 • g 0) ⬝ᵥ (ω • sh g 0 - r 0 • g 0) = r 0 ^ 2 * (g 0 ⬝ᵥ g 0) := by
    simp [sh, pow_two, mul_assoc]
  rw [h0]
  refine le_trans (le_of_eq ?_) (add_le_add_left h1 _)
  simp only [add_mul, sum_add_distrib, bc]
  have h2 : ∑ e ∈ range (N + 1), (if e < N then ω ^ 2 - ω * r (e + 1) else 0) * (g e ⬝ᵥ g e) = ∑ e ∈ range N, (ω ^ 2 - ω * r (e + 1)) * (g e ⬝ᵥ g e) := by
    rw [sum_range_succ]
    simp only [lt_irrefl, if_false, zero_mul, add_zero]
    exact sum_congr rfl fun e he => by rw [if_pos (mem_range.1 he)]
  have h3 : ∑ e ∈ range (N + 1), (if e = 0 then 0 else -(ω * r e)) * (g e ⬝ᵥ g e) = ∑ e ∈ range N, -(ω * r (e + 1)) * (g (e + 1) ⬝ᵥ g (e + 1)) := by
    rw [sum_range_succ']; simp
  rw [h2, h3, sum_range_succ' (fun e => r e ^ 2 * (g e ⬝ᵥ g e))]
  simp only [sub_eq_add_neg, add_mul, sum_add_distrib]
  ring

lemma est (N : ℕ) (f g : ℕ → κ → ℝ) (F G : ℕ → Matrix κ κ ℝ) (r : ℕ → ℝ) (ω η q : ℝ) (hω : 0 ≤ ω) (hf : f (N + 1) = 0)
    (hr : ∀ e ≤ N, r e = 0 ∨ G e = (F e)ᵀ)
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ ((G e - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2) (hη : 0 ≤ η)
    (h0 : ∀ e ≤ N, 0 ≤ r e)
    (hα : ∀ e ≤ N, ∀ a : κ → ℝ, q * (a ⬝ᵥ a) ≤ (ac ω r e + (r e ^ 2 - ω * r e)) * (a ⬝ᵥ a) + (F e *ᵥ a) ⬝ᵥ (F e *ᵥ a))
    (hβ : ∀ e ≤ N, ∀ a : κ → ℝ, q * (a ⬝ᵥ a) ≤ (bc N ω r e + r e ^ 2) * (a ⬝ᵥ a) + (G e *ᵥ a) ⬝ᵥ (G e *ᵥ a)) :
    (q - ω * η) * ∑ e ∈ range (N + 1), (f e ⬝ᵥ f e + g e ⬝ᵥ g e)
    ≤ ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - r e • g e)) ⬝ᵥ (F e *ᵥ f e - (ω • sh g e - r e • g e))
      + (ω • f (e + 1) - r e • f e + G e *ᵥ g e) ⬝ᵥ (ω • f (e + 1) - r e • f e + G e *ᵥ g e)) := by
  refine le_trans ?_ (est1 N f g F G r ω η hω hf hr hc hη)
  have h1 := est2f N f r ω hω h0 hf
  have h2 := est2g N g r ω hω h0
  have h3 := sum_le_sum fun e (he : e ∈ range (N + 1)) => add_le_add (hα e (by simpa [Nat.lt_succ_iff] using he) (f e)) (hβ e (by simpa [Nat.lt_succ_iff] using he) (g e))
  simp only [← mul_add, ← mul_sum] at h3
  have h4 : ∑ e ∈ range (N + 1), ((ac ω r e + (r e ^ 2 - ω * r e)) * (f e ⬝ᵥ f e) + (F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((bc N ω r e + r e ^ 2) * (g e ⬝ᵥ g e) + (G e *ᵥ g e) ⬝ᵥ (G e *ᵥ g e)))
     = ∑ e ∈ range (N + 1), (ac ω r e + (r e ^ 2 - ω * r e)) * (f e ⬝ᵥ f e) + ∑ e ∈ range (N + 1), (bc N ω r e + r e ^ 2) * (g e ⬝ᵥ g e)
      + ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + (G e *ᵥ g e) ⬝ᵥ (G e *ᵥ g e)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [h4] at h3
  rw [sub_mul]; linarith
end
end Ov
end PartA2

section PartA3
namespace Ov
open Matrix
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma cs (x y : κ → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [dotProduct, pow_two] using this

lemma mv_cont {X : Type} [TopologicalSpace X] {f : X → Matrix κ κ ℝ} {v : X → κ → ℝ} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x => f x *ᵥ v x := hf.matrix_mulVec hv

/-- lower bound on a compact set -/
lemma lowb {X : Type} [TopologicalSpace X] (Z : Set X) (hZ : IsCompact Z) (F : X → Matrix κ κ ℝ) (cF : Continuous F)
    (uF : ∀ u ∈ Z, IsUnit (F u).det) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ Z, ∀ a : κ → ℝ, δ * (a ⬝ᵥ a) ≤ (F u *ᵥ a) ⬝ᵥ (F u *ᵥ a) := by
  have hc : ContinuousOn (fun u => ∑ i, ∑ j, (F u)⁻¹ i j ^ 2) Z := by
    have h1 : ContinuousOn (fun u => (F u)⁻¹) Z := by
      have : (fun x => (F x)⁻¹) = fun x => ((F x).det)⁻¹ • (F x).adjugate := by
        funext x; rw [inv_def, Ring.inverse_eq_inv']
      rw [this]
      exact (cF.matrix_det.continuousOn.inv₀ fun x hx => (uF x hx).ne_zero).smul cF.matrix_adjugate.continuousOn
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ContinuousOn.pow ?_ 2
    exact (continuous_apply_apply i j).comp_continuousOn h1
  obtain ⟨C, hC⟩ := hZ.bddAbove_image hc
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(max C 1)⁻¹, inv_pos.2 hC1, inv_le_one_of_one_le₀ (le_max_right _ _), fun u hu a => ?_⟩
  rw [inv_mul_le_iff₀ hC1]
  have h2 : a = (F u)⁻¹ *ᵥ (F u *ᵥ a) := by rw [mulVec_mulVec, nonsing_inv_mul _ (uF u hu), one_mulVec]
  have h3 : a ⬝ᵥ a ≤ (∑ i, ∑ j, (F u)⁻¹ i j ^ 2) * ((F u *ᵥ a) ⬝ᵥ (F u *ᵥ a)) := by
    generalize F u *ᵥ a = b at h2 ⊢
    rw [h2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := cs ((F u)⁻¹ i) b
    simp only [mulVec, ← pow_two]
    refine this.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j _ => (pow_two _).symm
  refine h3.trans (mul_le_mul_of_nonneg_right ((hC ⟨u, hu, rfl⟩).trans (le_max_left _ _)) (nn _))

lemma ucb {n : ℕ} (Z : Set (Fin n → ℝ)) (hZ : IsCompact Z) (F : (Fin n → ℝ) → Matrix κ κ ℝ) (cF : Continuous F) (η : ℝ) (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∀ u ∈ Z, ∀ v ∈ Z, dist u v < h → ∀ a b : κ → ℝ, |a ⬝ᵥ ((F u - F v) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2 := by
  let F' : (Fin n → ℝ) → (κ → κ → ℝ) := fun u i j => F u i j
  have h1 : Continuous F' := cF
  have h2 := hZ.uniformContinuousOn_of_continuous h1.continuousOn
  have hd : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  obtain ⟨h, hh, H⟩ := Metric.uniformContinuousOn_iff.1 h2 (η / (Fintype.card κ + 1)) (div_pos hη hd)
  refine ⟨h, hh, fun u hu v hv huv a b => ?_⟩
  have h3 := H u hu v hv huv
  have h4 : ∀ i j, |F u i j - F v i j| ≤ η / (Fintype.card κ + 1) := fun i j => by
    have h5 := (dist_le_pi_dist (F' u i) (F' v i) j).trans ((dist_le_pi_dist (F' u) (F' v) i).trans h3.le)
    rwa [Real.dist_eq] at h5
  have h6 : a ⬝ᵥ ((F u - F v) *ᵥ b) = ∑ i, ∑ j, a i * ((F u i j - F v i j) * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply]
  rw [h6]
  set c := η / (Fintype.card κ + 1) with hc
  have hc0 : 0 < c := div_pos hη hd
  calc _ ≤ ∑ i, ∑ j, c * ((a i * a i + b j * b j) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul]
        have h7 : |a i| * |b j| ≤ (a i * a i + b j * b j) / 2 := by
          nlinarith [sq_nonneg (|a i| - |b j|), abs_mul_abs_self (a i), abs_mul_abs_self (b j)]
        calc _ = |F u i j - F v i j| * (|a i| * |b j|) := by ring
          _ ≤ c * ((a i * a i + b j * b j) / 2) := mul_le_mul (h4 i j) h7 (by positivity) hc0.le
    _ = c * Fintype.card κ * (a ⬝ᵥ a + b ⬝ᵥ b) / 2 := by
        have h9 : ∀ i, ∑ j, c * ((a i * a i + b j * b j) / 2) = c / 2 * Fintype.card κ * (a i * a i) + c / 2 * (b ⬝ᵥ b) := fun i => by
          rw [dotProduct, Finset.mul_sum, show c / 2 * Fintype.card κ * (a i * a i) = ∑ _j : κ, c / 2 * (a i * a i) by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl fun i _ => h9 i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [dotProduct]; ring
    _ ≤ _ := by
        have h8 : c * Fintype.card κ ≤ η := by
          rw [hc, div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith
        have := mul_le_mul_of_nonneg_right h8 (add_nonneg (nn a) (nn b))
        linarith

def Q (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-2) 2

lemma Qc (n : ℕ) : IsCompact (Q n) := isCompact_univ_pi fun _ => isCompact_Icc

/-- the invertibility region is a neighbourhood -/
lemma nbhd {n : ℕ} (F : (Fin n → ℝ) → Matrix κ κ ℝ) (cF : Continuous F) (uF : ∀ u ∈ Q n, 1 ≤ u ⬝ᵥ u → IsUnit (F u).det) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ u ∈ Q n, 1 - η ≤ u ⬝ᵥ u → IsUnit (F u).det := by
  let Z := Q n ∩ {u | (F u).det = 0}
  have hZ : IsCompact Z := (Qc n).inter_right (isClosed_eq cF.matrix_det continuous_const)
  rcases Z.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun u hu _ => ?_⟩
    rw [isUnit_iff_ne_zero]
    intro h0
    have : u ∈ Z := ⟨hu, h0⟩
    rw [h] at this; exact this
  · obtain ⟨w, hw, hm⟩ := hZ.exists_isMaxOn h (dp_cont (n := n)).continuousOn
    have h1 : w ⬝ᵥ w < 1 := by
      by_contra h2
      exact (uF w hw.1 (not_lt.1 h2)).ne_zero hw.2
    have h3 := nn w
    refine ⟨(1 - w ⬝ᵥ w) / 2, by linarith, by linarith, fun u hu h4 => ?_⟩
    rw [isUnit_iff_ne_zero]
    intro h0
    have h5 : u ⬝ᵥ u ≤ w ⬝ᵥ w := hm (show u ∈ Z from ⟨hu, h0⟩)
    linarith
end
end Ov
end PartA3

section PartB1
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def Am (N : ℕ) (ω : ℝ) (r : ℕ → ℝ) (i j : Fin (N + 1)) : ℝ := (if j.val = i.val + 1 then ω else 0) - (if j = i then r i.val else 0)

def TT (N : ℕ) (F G : ℕ → Matrix κ κ ℝ) (ω : ℝ) (r : ℕ → ℝ) : Matrix ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ℝ :=
  fromBlocks (blockDiagonal fun e : Fin (N + 1) => F e.val) (of fun p q => if p.1 = q.1 then -(Am N ω r q.2 p.2) else 0)
    (of fun p q => if p.1 = q.1 then Am N ω r p.2 q.2 else 0) (blockDiagonal fun e : Fin (N + 1) => G e.val)

def ex {N : ℕ} (v : κ × Fin (N + 1) → ℝ) : ℕ → κ → ℝ := fun e k => if h : e < N + 1 then v (k, ⟨e, h⟩) else 0

variable {N : ℕ}

lemma ex_val (v : κ × Fin (N + 1) → ℝ) (k : κ) (e : Fin (N + 1)) : ex v e.val k = v (k, e) := by
  simp [ex, e.isLt]

lemma ex_top (v : κ × Fin (N + 1) → ℝ) : ex v (N + 1) = 0 := by funext k; simp [ex]

lemma bd_mul (F : ℕ → Matrix κ κ ℝ) (v : κ × Fin (N + 1) → ℝ) (k : κ) (e : Fin (N + 1)) :
    ((blockDiagonal fun e : Fin (N + 1) => F e.val) *ᵥ v) (k, e) = (F e.val *ᵥ ex v e.val) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ex_val, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma Am_f (ω : ℝ) (r : ℕ → ℝ) (v : κ × Fin (N + 1) → ℝ) (k : κ) (e : Fin (N + 1)) :
    ((of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then Am N ω r p.2 q.2 else 0) *ᵥ v) (k, e) = (ω • ex v (e.val + 1) - r e.val • ex v e.val) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Am, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ex_val]
  congr 1
  by_cases h : e.val + 1 < N + 1
  · rw [Finset.sum_eq_single ⟨e.val + 1, h⟩]
    · simp [ex, h]
    · intro b _ hb
      rw [if_neg]; intro h1; exact hb (Fin.ext h1)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [ex]; intro h1; omega
    · intro b _
      rw [if_neg]; have := b.isLt; omega

lemma Am_g (ω : ℝ) (r : ℕ → ℝ) (v : κ × Fin (N + 1) → ℝ) (k : κ) (e : Fin (N + 1)) :
    ((of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then -(Am N ω r q.2 p.2) else 0) *ᵥ v) (k, e) = -(ω • sh (ex v) e.val - r e.val • ex v e.val) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Am, sub_mul, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ex_val, Pi.neg_apply]
  congr 2
  obtain ⟨e, he⟩ := e
  cases e with
  | zero => simp [sh]
  | succ e =>
    rw [Finset.sum_eq_single ⟨e, by omega⟩]
    · simp [sh, ex, show e < N + 1 by omega]
    · intro b _ hb
      rw [if_neg]; intro h1; exact hb (Fin.ext (by simp at h1 ⊢; omega))
    · simp

lemma TT_top (F G : ℕ → Matrix κ κ ℝ) (ω : ℝ) (r : ℕ → ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) (k : κ) (e : Fin (N + 1)) :
    (TT N F G ω r *ᵥ v) (.inl (k, e)) = (F e.val *ᵥ ex (v ∘ Sum.inl) e.val - (ω • sh (ex (v ∘ Sum.inr)) e.val - r e.val • ex (v ∘ Sum.inr) e.val)) k := by
  rw [TT, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, bd_mul, Am_g]; simp [sub_eq_add_neg]

lemma TT_bot (F G : ℕ → Matrix κ κ ℝ) (ω : ℝ) (r : ℕ → ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) (k : κ) (e : Fin (N + 1)) :
    (TT N F G ω r *ᵥ v) (.inr (k, e)) = (ω • ex (v ∘ Sum.inl) (e.val + 1) - r e.val • ex (v ∘ Sum.inl) e.val + G e.val *ᵥ ex (v ∘ Sum.inr) e.val) k := by
  rw [TT, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, bd_mul, Am_f]; rfl

lemma nrm (v w : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) (X Y X' Y' : ℕ → κ → ℝ) (h1 : ∀ k e, v (.inl (k, e)) = X e.val k) (h2 : ∀ k e, v (.inr (k, e)) = Y e.val k)
    (h1' : ∀ k e, w (.inl (k, e)) = X' e.val k) (h2' : ∀ k e, w (.inr (k, e)) = Y' e.val k) :
    v ⬝ᵥ w = ∑ e ∈ range (N + 1), (X e ⬝ᵥ X' e + Y e ⬝ᵥ Y' e) := by
  rw [Finset.sum_range, Finset.sum_add_distrib]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right, h1, h2, h1', h2']

lemma nrm_v (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    v ⬝ᵥ v = ∑ e ∈ range (N + 1), (ex (v ∘ Sum.inl) e ⬝ᵥ ex (v ∘ Sum.inl) e + ex (v ∘ Sum.inr) e ⬝ᵥ ex (v ∘ Sum.inr) e) :=
  nrm v v _ _ _ _ (fun k e => (ex_val (v ∘ Sum.inl) k e).symm) (fun k e => (ex_val (v ∘ Sum.inr) k e).symm) (fun k e => (ex_val (v ∘ Sum.inl) k e).symm) (fun k e => (ex_val (v ∘ Sum.inr) k e).symm)

lemma nrm_T (F G : ℕ → Matrix κ κ ℝ) (ω : ℝ) (r : ℕ → ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (TT N F G ω r *ᵥ v) ⬝ᵥ (TT N F G ω r *ᵥ v) = ∑ e ∈ range (N + 1),
      ((F e *ᵥ ex (v ∘ Sum.inl) e - (ω • sh (ex (v ∘ Sum.inr)) e - r e • ex (v ∘ Sum.inr) e)) ⬝ᵥ (F e *ᵥ ex (v ∘ Sum.inl) e - (ω • sh (ex (v ∘ Sum.inr)) e - r e • ex (v ∘ Sum.inr) e))
      + (ω • ex (v ∘ Sum.inl) (e + 1) - r e • ex (v ∘ Sum.inl) e + G e *ᵥ ex (v ∘ Sum.inr) e) ⬝ᵥ (ω • ex (v ∘ Sum.inl) (e + 1) - r e • ex (v ∘ Sum.inl) e + G e *ᵥ ex (v ∘ Sum.inr) e)) :=
  nrm _ _ (fun e => F e *ᵥ ex (v ∘ Sum.inl) e - (ω • sh (ex (v ∘ Sum.inr)) e - r e • ex (v ∘ Sum.inr) e))
    (fun e => ω • ex (v ∘ Sum.inl) (e + 1) - r e • ex (v ∘ Sum.inl) e + G e *ᵥ ex (v ∘ Sum.inr) e) _ _ (TT_top F G ω r v) (TT_bot F G ω r v) (TT_top F G ω r v) (TT_bot F G ω r v)

/-- quadratic lower bound -/
lemma TT_low (F G : ℕ → Matrix κ κ ℝ) (r : ℕ → ℝ) (ω η q : ℝ) (hω : 0 ≤ ω)
    (hr : ∀ e ≤ N, r e = 0 ∨ G e = (F e)ᵀ)
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ ((G e - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2) (hη : 0 ≤ η)
    (h0 : ∀ e ≤ N, 0 ≤ r e)
    (hα : ∀ e ≤ N, ∀ a : κ → ℝ, q * (a ⬝ᵥ a) ≤ (ac ω r e + (r e ^ 2 - ω * r e)) * (a ⬝ᵥ a) + (F e *ᵥ a) ⬝ᵥ (F e *ᵥ a))
    (hβ : ∀ e ≤ N, ∀ a : κ → ℝ, q * (a ⬝ᵥ a) ≤ (bc N ω r e + r e ^ 2) * (a ⬝ᵥ a) + (G e *ᵥ a) ⬝ᵥ (G e *ᵥ a))
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (q - ω * η) * (v ⬝ᵥ v) ≤ (TT N F G ω r *ᵥ v) ⬝ᵥ (TT N F G ω r *ᵥ v) := by
  rw [nrm_v, nrm_T]
  exact est N _ _ F G r ω η q hω (ex_top _) hr hc hη h0 hα hβ

lemma TT_low1 (F G : ℕ → Matrix κ κ ℝ) (r : ℕ → ℝ) (ω η : ℝ) (hω : 0 ≤ ω)
    (hr : ∀ e ≤ N, r e = 0 ∨ G e = (F e)ᵀ)
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ ((G e - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2) (hη : 0 ≤ η)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    ∑ e ∈ range (N + 1), ((F e *ᵥ ex (v ∘ Sum.inl) e) ⬝ᵥ (F e *ᵥ ex (v ∘ Sum.inl) e) + (G e *ᵥ ex (v ∘ Sum.inr) e) ⬝ᵥ (G e *ᵥ ex (v ∘ Sum.inr) e))
      - ω * η * (v ⬝ᵥ v) ≤ (TT N F G ω r *ᵥ v) ⬝ᵥ (TT N F G ω r *ᵥ v) := by
  rw [nrm_v, nrm_T]
  refine le_trans ?_ (est1 N _ _ F G r ω η hω (ex_top _) hr hc hη)
  have h1 := Finset.sum_nonneg fun e (_ : e ∈ range (N + 1)) => nn (ω • sh (ex (v ∘ Sum.inr)) e - r e • ex (v ∘ Sum.inr) e)
  have h2 := Finset.sum_nonneg fun e (_ : e ∈ range (N + 1)) => nn (ω • ex (v ∘ Sum.inl) (e + 1) - r e • ex (v ∘ Sum.inl) e)
  linarith

lemma unit_of_low {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q) (h : ∀ v, q * (v ⬝ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) : IsUnit A.det := by
  refine inj_unit fun v hv => ?_
  have h1 := h v
  rw [hv, dotProduct_zero] at h1
  have h2 : v ⬝ᵥ v ≤ 0 := by by_contra h3; push Not at h3; exact absurd h1 (not_le.2 (mul_pos hq h3))
  exact dotProduct_self_eq_zero.1 (le_antisymm h2 (nn v))

def J (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ := Sum.elim (v ∘ Sum.inl) (-(v ∘ Sum.inr))

lemma J_dp (v w : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : J v ⬝ᵥ J w = v ⬝ᵥ w := by
  simp [J, dotProduct, Fintype.sum_sum_type]

lemma TT_tr (F G : ℕ → Matrix κ κ ℝ) (ω : ℝ) (r : ℕ → ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (TT N F G ω r)ᵀ *ᵥ v = J (TT N (fun e => (F e)ᵀ) (fun e => (G e)ᵀ) ω r *ᵥ J v) := by
  rw [TT, TT, fromBlocks_transpose, blockDiagonal_transpose, blockDiagonal_transpose, fromBlocks_mulVec, fromBlocks_mulVec]
  have h1 : (of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then Am N ω r p.2 q.2 else 0)ᵀ = -(of fun p q => if p.1 = q.1 then -(Am N ω r q.2 p.2) else 0) := by
    ext p q; simp only [transpose_apply, of_apply, Matrix.neg_apply]
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm, neg_neg]
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero]
  have h2 : (of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then -(Am N ω r q.2 p.2) else 0)ᵀ = -(of fun p q => if p.1 = q.1 then (Am N ω r p.2 q.2) else 0) := by
    ext p q; simp only [transpose_apply, of_apply, Matrix.neg_apply]
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero]
  rw [h1, h2]
  have e1 : J v ∘ Sum.inl = v ∘ Sum.inl := rfl
  have e2 : J v ∘ Sum.inr = -(v ∘ Sum.inr) := rfl
  rw [e1, e2]
  generalize (of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then -(Am N ω r q.2 p.2) else 0) = P1
  generalize (of fun p q : κ × Fin (N + 1) => if p.1 = q.1 then (Am N ω r p.2 q.2) else 0) = P2
  ext (i | i) <;> simp [J, mulVec_neg, neg_mulVec, add_comm]
end
end Ov
end PartB1

section PartB2
namespace Ov

noncomputable def xx (N : ℕ) (e : ℕ) : ℝ := -2 + 4 * e / N
noncomputable def rr (N : ℕ) (ω γ τ : ℝ) (e : ℕ) : ℝ := if e < N then ω - γ * xx N e - τ else (1 - γ) * (ω - τ)

lemma xx_bd {N : ℕ} (hN : 8 ≤ N) {e : ℕ} (he : e ≤ N) : -2 ≤ xx N e ∧ xx N e ≤ 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (e : ℝ) ≤ N := by exact_mod_cast he
  have h2 : (0 : ℝ) ≤ e := by positivity
  unfold xx
  constructor
  · have : (0 : ℝ) ≤ 4 * e / N := by positivity
    linarith
  · have : 4 * (e : ℝ) / N ≤ 4 := by rw [div_le_iff₀ h0]; linarith
    linarith

lemma xx_succ (N e : ℕ) : xx N (e + 1) = xx N e + 4 / N := by unfold xx; push_cast; ring

lemma xx_zero (N : ℕ) : xx N 0 = -2 := by simp [xx]

lemma xx_top {N : ℕ} (hN : 8 ≤ N) : xx N N = 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold xx; field_simp; norm_num

lemma h_small {N : ℕ} (hN : 8 ≤ N) : (0 : ℝ) < 4 / N ∧ (4 : ℝ) / N ≤ 1 / 2 := by
  have h0 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]; linarith

lemma rr_bd {N : ℕ} (hN : 8 ≤ N) {ω γ τ : ℝ} (hω : 5 ≤ ω) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hτ : |τ| ≤ 2) {e : ℕ} (he : e ≤ N) :
    0 ≤ rr N ω γ τ e ∧ rr N ω γ τ e ≤ ω + 4 := by
  obtain ⟨a, b⟩ := xx_bd hN he
  obtain ⟨c, d⟩ := abs_le.1 hτ
  unfold rr
  split_ifs
  · constructor <;> nlinarith
  · constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith

lemma coef3 {N : ℕ} (hN : 8 ≤ N) {ω γ τ : ℝ} (hω : 5 ≤ ω) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hτ : |τ| ≤ 2) {e : ℕ} (he : e ≤ N) :
    (3 / 2 ≤ |xx N e| ∧ -(2 * ω * (ω + 4)) ≤ ac ω (rr N ω γ τ) e + (rr N ω γ τ e ^ 2 - ω * rr N ω γ τ e)
        ∧ -(2 * ω * (ω + 4)) ≤ bc N ω (rr N ω γ τ) e + rr N ω γ τ e ^ 2) ∨
    ((γ * xx N e + τ) ^ 2 - ω * (4 / N) ≤ ac ω (rr N ω γ τ) e + (rr N ω γ τ e ^ 2 - ω * rr N ω γ τ e)
        ∧ (γ * xx N e + τ) ^ 2 - ω * (4 / N) ≤ bc N ω (rr N ω γ τ) e + rr N ω γ τ e ^ 2) := by
  obtain ⟨hp, hh⟩ := h_small hN
  have hw : 0 ≤ ω := by linarith
  have B : ∀ e ≤ N, 0 ≤ rr N ω γ τ e ∧ rr N ω γ τ e ≤ ω + 4 := fun e he => rr_bd hN hω h0 h1 hτ he
  by_cases hi : 1 ≤ e ∧ e + 2 ≤ N
  · right
    obtain ⟨e, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have r1 : rr N ω γ τ e = ω - γ * xx N e - τ := if_pos (by omega)
    have r2 : rr N ω γ τ (e + 1) = ω - γ * xx N (e + 1) - τ := if_pos (by omega)
    have r3 : rr N ω γ τ (e + 1 + 1) = ω - γ * xx N (e + 1 + 1) - τ := if_pos (by omega)
    have x3 := xx_succ N (e + 1)
    have x2 := xx_succ N e
    have h5 : γ * (4 / N) ≤ 4 / N := mul_le_of_le_one_left hp.le h1
    have h6 : 0 ≤ γ * (4 / N) := mul_nonneg h0 hp.le
    have h7 := mul_le_mul_of_nonneg_left h5 hw
    have h8 := mul_nonneg hw h6
    have h9 := mul_nonneg hw hp.le
    constructor
    · simp only [ac]
      rw [r1, r2]
      have : xx N e = xx N (e + 1) - 4 / N := by linarith
      rw [this]
      nlinarith
    · simp only [bc, if_pos (show e + 1 < N by omega), if_neg (show ¬ (e + 1 = 0) by omega)]
      rw [r3, r2, x3]
      nlinarith
  · left
    have hx : 3 / 2 ≤ |xx N e| := by
      have hc : e = 0 ∨ e + 1 = N ∨ e = N := by omega
      rcases hc with h | h | h
      · rw [h, xx_zero]; norm_num
      · have := xx_succ N e
        rw [h, xx_top hN] at this
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [h, xx_top hN]; norm_num
    refine ⟨hx, ?_, ?_⟩
    · obtain ⟨b0, b1⟩ := B e he
      have k1 : -(ω * (ω + 4)) ≤ rr N ω γ τ e ^ 2 - ω * rr N ω γ τ e := by nlinarith [mul_le_mul_of_nonneg_left b1 hw, sq_nonneg (rr N ω γ τ e)]
      have k2 : -(ω * (ω + 4)) ≤ ac ω (rr N ω γ τ) e := by
        cases e with
        | zero => simp only [ac]; nlinarith
        | succ e =>
          have := (B e (by omega)).2
          simp only [ac]; nlinarith [mul_le_mul_of_nonneg_left this hw, sq_nonneg ω]
      linarith
    · obtain ⟨b0, b1⟩ := B e he
      have k1 : -(ω * (ω + 4)) ≤ if e < N then ω ^ 2 - ω * rr N ω γ τ (e + 1) else 0 := by
        split_ifs with h
        · have := (B (e + 1) h).2
          nlinarith [mul_le_mul_of_nonneg_left this hw, sq_nonneg ω]
        · nlinarith
      have k2 : -(ω * (ω + 4)) ≤ if e = 0 then 0 else -(ω * rr N ω γ τ e) := by
        split_ifs with h
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left b1 hw]
      have := sq_nonneg (rr N ω γ τ e)
      unfold bc; linarith

lemma coef2 {N : ℕ} (hN : 8 ≤ N) {ω τ : ℝ} (hω : 5 ≤ ω) (hτ : |τ| ≤ 1) {e : ℕ} (he : e ≤ N) :
    (xx N e + τ) ^ 2 - ω * (4 / N) ≤ ac ω (rr N ω 1 τ) e + (rr N ω 1 τ e ^ 2 - ω * rr N ω 1 τ e) ∧
    (e < N → (xx N e + τ) ^ 2 - ω * (4 / N) ≤ bc N ω (rr N ω 1 τ) e + rr N ω 1 τ e ^ 2) ∧ (e = N → 0 ≤ bc N ω (rr N ω 1 τ) e + rr N ω 1 τ e ^ 2) := by
  obtain ⟨hp, hh⟩ := h_small hN
  have hw : 0 ≤ ω := by linarith
  have h9 := mul_nonneg hw hp.le
  obtain ⟨c, d⟩ := abs_le.1 hτ
  have rN : rr N ω 1 τ N = 0 := by unfold rr; rw [if_neg (lt_irrefl _)]; ring
  refine ⟨?_, fun hlt => ?_, fun h => ?_⟩
  · cases e with
    | zero =>
      have r0 : rr N ω 1 τ 0 = ω - 1 * xx N 0 - τ := if_pos (by omega)
      simp only [ac]; rw [r0, xx_zero]; nlinarith
    | succ e =>
      have r1 : rr N ω 1 τ e = ω - 1 * xx N e - τ := if_pos (by omega)
      have x2 : xx N e = xx N (e + 1) - 4 / N := by linarith [xx_succ N e]
      simp only [ac]
      by_cases h : e + 1 < N
      · have r2 : rr N ω 1 τ (e + 1) = ω - 1 * xx N (e + 1) - τ := if_pos h
        rw [r1, r2, x2]; nlinarith
      · have h' : e + 1 = N := by omega
        rw [r1, x2, h', rN, xx_top hN]; nlinarith
  · have r1 : rr N ω 1 τ e = ω - 1 * xx N e - τ := if_pos hlt
    obtain ⟨a, b⟩ := xx_bd hN he
    have k2 : -(ω * rr N ω 1 τ e) ≤ if e = 0 then 0 else -(ω * rr N ω 1 τ e) := by
      split_ifs with h
      · rw [r1]; nlinarith
      · exact le_rfl
    unfold bc
    rw [if_pos hlt]
    have k3 : ω ^ 2 - ω * rr N ω 1 τ (e + 1) ≥ ω ^ 2 - ω * rr N ω 1 τ e := by
      have : rr N ω 1 τ (e + 1) ≤ rr N ω 1 τ e := by
        by_cases h : e + 1 < N
        · have r2 : rr N ω 1 τ (e + 1) = ω - 1 * xx N (e + 1) - τ := if_pos h
          rw [r1, r2, xx_succ]; linarith
        · rw [show e + 1 = N by omega, rN, r1]; linarith
      nlinarith
    have : (ω - rr N ω 1 τ e) ^ 2 = (xx N e + τ) ^ 2 := by rw [r1]; ring
    nlinarith
  · subst h
    unfold bc
    rw [rN]; simp

lemma geo {D τ w η : ℝ} (h1 : 1 ≤ D + τ ^ 2) (h2 : D + w ^ 2 < 1 - η) (hη : 0 < η) (hτ : |τ| ≤ 2) (hw : |w| ≤ 2) :
    (η / 4) ^ 2 ≤ (|τ| - |w|) ^ 2 ∧ |w| ≤ |τ| := by
  have h3 : η ≤ |τ| ^ 2 - |w| ^ 2 := by rw [sq_abs, sq_abs]; linarith
  have h4 := abs_nonneg τ
  have h5 := abs_nonneg w
  have h6 : |w| ≤ |τ| := by nlinarith
  refine ⟨?_, h6⟩
  have h7 : η ≤ 4 * (|τ| - |w|) := by nlinarith
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma geo3 {D τ x η γ : ℝ} (h1 : 1 ≤ D + τ ^ 2) (h2 : D + x ^ 2 < 1 - η) (hη : 0 < η) (hτ : |τ| ≤ 2) (hx : |x| ≤ 2) (h0 : 0 ≤ γ) (h01 : γ ≤ 1) :
    (η / 4) ^ 2 ≤ (γ * x + τ) ^ 2 := by
  obtain ⟨a, b⟩ := geo h1 h2 hη hτ hx
  refine a.trans ?_
  rw [← sq_abs (γ * x + τ)]
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  have h3 : |γ * x| ≤ |x| := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h01
  have h4 := abs_sub_abs_le_abs_sub τ (-(γ * x))
  rw [abs_neg, sub_neg_eq_add, add_comm τ] at h4
  linarith

lemma geo2 {D τ x η β : ℝ} (h1 : 1 ≤ D + τ ^ 2) (h2 : D + ((1 - β) * τ - β * x) ^ 2 < 1 - η) (hη : 0 < η) (hτ : |τ| ≤ 2)
    (hx : |(1 - β) * τ - β * x| ≤ 2) (h0 : 0 ≤ β) (h01 : β ≤ 1) :
    (η / 4) ^ 2 ≤ (x + τ) ^ 2 := by
  obtain ⟨a, b⟩ := geo h1 h2 hη hτ hx
  refine a.trans ?_
  rw [← sq_abs (x + τ)]
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  have h4 := abs_sub_abs_le_abs_sub τ ((1 - β) * τ - β * x)
  rw [show τ - ((1 - β) * τ - β * x) = β * (x + τ) by ring, abs_mul, abs_of_nonneg h0] at h4
  exact h4.trans (mul_le_of_le_one_left (abs_nonneg _) h01)
end Ov
end PartB2

section PartC0
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n : ℕ}

lemma TT_cont {X : Type} [TopologicalSpace X] {F G : X → ℕ → Matrix κ κ ℝ} {ω : ℝ} {r : X → ℕ → ℝ} (hF : ∀ e, Continuous fun x => F x e)
    (hG : ∀ e, Continuous fun x => G x e) (hr : ∀ e, Continuous fun x => r x e) : Continuous fun x => TT N (F x) (G x) ω (r x) := by
  have hA : ∀ i j : Fin (N + 1), Continuous fun x => Am N ω (r x) i j := fun i j => by
    unfold Am
    refine continuous_const.sub ?_
    split_ifs
    · exact hr _
    · exact continuous_const
  refine Continuous.matrix_fromBlocks (Continuous.matrix_blockDiagonal (continuous_pi fun e => hF _)) ?_ ?_ (Continuous.matrix_blockDiagonal (continuous_pi fun e => hG _))
  · refine continuous_matrix fun p q => ?_
    simp only [of_apply]
    split_ifs
    · exact (hA _ _).neg
    · exact continuous_const
  · refine continuous_matrix fun p q => ?_
    simp only [of_apply]
    split_ifs
    · exact hA _ _
    · exact continuous_const

def bm (κ : Type) (N : ℕ) : κ ⊕ (((κ × Fin N) ⊕ (κ × Fin N)) ⊕ κ) → (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))
  | .inl k => .inl (k, 0)
  | .inr (.inl (.inl (k, e))) => .inl (k, e.succ)
  | .inr (.inl (.inr (k, e))) => .inr (k, e.castSucc)
  | .inr (.inr k) => .inr (k, Fin.last N)

lemma bm_bij : Function.Bijective (bm κ N) := by
  constructor
  · rintro (k | ((⟨k, e⟩ | ⟨k, e⟩) | k)) (k' | ((⟨k', e'⟩ | ⟨k', e'⟩) | k')) h <;> simp [bm, Fin.ext_iff] at h ⊢ <;> try (first | exact h | (have := e.isLt; omega) | (have := e'.isLt; omega))
  · rintro (⟨k, e⟩ | ⟨k, e⟩)
    · refine Fin.cases ⟨.inl k, rfl⟩ (fun e => ⟨.inr (.inl (.inl (k, e))), rfl⟩) e
    · refine Fin.lastCases ⟨.inr (.inr k), rfl⟩ (fun e => ⟨.inr (.inl (.inr (k, e))), rfl⟩) e

lemma base {F g : (Fin n → ℝ) → Matrix κ κ ℝ} (cF : Continuous F) (cg : Continuous g) (ug : ∀ x, IsUnit (g x).det) (ω : ℝ) (hω : 0 < ω)
    (h : Good n fun x => TT N (fun _ => F x) (fun e => if e < N then (F x)ᵀ else g x) ω (fun _ => 0)) : Good n F := by
  let R : (Fin n → ℝ) → Matrix ((κ × Fin N) ⊕ (κ × Fin N)) ((κ × Fin N) ⊕ (κ × Fin N)) ℝ := fun x =>
    fromBlocks (blockDiagonal fun _ => F x) (-ω • 1) (ω • 1) (blockDiagonal fun _ => F x)ᵀ
  have cB : Continuous fun x => (blockDiagonal fun _ : Fin N => F x) := Continuous.matrix_blockDiagonal (continuous_pi fun _ => cF)
  have cR : Continuous R := Continuous.matrix_fromBlocks cB continuous_const continuous_const cB.matrix_transpose
  have uR : ∀ x, IsUnit (R x).det := fun x => by
    refine inj_unit fun v hv => ?_
    simp only [R] at hv
    generalize (blockDiagonal fun _ : Fin N => F x) = A at hv
    rw [fromBlocks_mulVec] at hv
    have h1 : A *ᵥ (v ∘ Sum.inl) = ω • (v ∘ Sum.inr) := by
      funext i; have := congrFun hv (.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    have h2 : ω • (v ∘ Sum.inl) + Aᵀ *ᵥ (v ∘ Sum.inr) = 0 := by
      funext i; have := congrFun hv (.inr i)
      simp only [Sum.elim_inr, Pi.add_apply, smul_mulVec, one_mulVec] at this
      exact this
    have h3 := congrArg (fun z => (v ∘ Sum.inl) ⬝ᵥ z) h2
    beta_reduce at h3
    rw [dotProduct_add, dotProduct_mulVec _ Aᵀ, vecMul_transpose, h1, dotProduct_smul, smul_dotProduct, dotProduct_zero, smul_eq_mul, smul_eq_mul, ← mul_add] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hω.ne'
    have h5 : v ∘ Sum.inl = 0 := dotProduct_self_eq_zero.1 (by linarith [nn (v ∘ Sum.inl), nn (v ∘ Sum.inr)])
    have h6 : v ∘ Sum.inr = 0 := dotProduct_self_eq_zero.1 (by linarith [nn (v ∘ Sum.inl), nn (v ∘ Sum.inr)])
    funext i
    rcases i with i | i
    · exact congrFun h5 i
    · exact congrFun h6 i
  refine good_sum (fun x => fromBlocks (R x) 0 0 (g x)) (cR.matrix_fromBlocks continuous_const continuous_const cg) (fun x => ?_) ?_
  · rw [det_fromBlocks_zero₂₁]; exact (uR x).mul (ug x)
  refine good_re (Equiv.ofBijective _ (bm_bij (κ := κ) (N := N))) (fun a _ => ?_) h
  have l1 : ∀ e : Fin N, (Fin.last N : Fin (N + 1)).val ≠ e.val := fun e => by have := e.isLt; simp; omega
  ext i j
  rcases i with (k | ((⟨k, e⟩ | ⟨k, e⟩) | k)) <;> rcases j with (k' | ((⟨k', e'⟩ | ⟨k', e'⟩) | k')) <;>
    simp [bm, TT, Am, R, blockDiagonal_apply, one_apply, Fin.ext_iff, Prod.ext_iff, ite_and, eq_comm] <;> try (first | done | (intros; omega) | (split_ifs <;> first | rfl | omega | simp_all))
end
end Ov
end PartC0

section PartC1
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n k : ℕ}

lemma tdq (M : Matrix κ κ ℝ) (a b : κ → ℝ) : a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]

structure St (n k : ℕ) (ε Γ : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] (F : (Fin n → ℝ) → Matrix κ κ ℝ) (E : Fin n → Matrix κ κ ℝ) : Prop where
  cont : Continuous F
  inv : ∀ u ∈ Q n, 1 ≤ u ⬝ᵥ u → IsUnit (F u).det
  aff : ∀ j : Fin n, j.val < k → ∀ u, F u = F (Function.update u j 0) + u j • E j
  r1 : ∀ i j : Fin n, i.val < k → j.val < k → (E i)ᵀ * E j + (E j)ᵀ * E i = if i = j then (2 : ℝ) • 1 else 0
  r2 : ∀ i j : Fin n, i.val < k → j.val < k → E i * (E j)ᵀ + E j * (E i)ᵀ = if i = j then (2 : ℝ) • 1 else 0
  s1 : ∀ u ∈ Q n, (∀ j : Fin n, j.val < k → u j = 0) → ∀ j : Fin n, j.val < k → ∀ v, |(F u *ᵥ v) ⬝ᵥ (E j *ᵥ v)| ≤ ε * (v ⬝ᵥ v + (F u *ᵥ v) ⬝ᵥ (F u *ᵥ v))
  s2 : ∀ u ∈ Q n, (∀ j : Fin n, j.val < k → u j = 0) → ∀ j : Fin n, j.val < k → ∀ v, |((F u)ᵀ *ᵥ v) ⬝ᵥ ((E j)ᵀ *ᵥ v)| ≤ ε * (v ⬝ᵥ v + ((F u)ᵀ *ᵥ v) ⬝ᵥ ((F u)ᵀ *ᵥ v))
  b1 : ∀ u ∈ Q n, (∃ j : Fin n, k ≤ j.val ∧ 3 / 2 ≤ |u j|) → ∀ v, Γ * (v ⬝ᵥ v) ≤ (F u *ᵥ v) ⬝ᵥ (F u *ᵥ v)
  b2 : ∀ u ∈ Q n, (∃ j : Fin n, k ≤ j.val ∧ 3 / 2 ≤ |u j|) → ∀ v, Γ * (v ⬝ᵥ v) ≤ ((F u)ᵀ *ᵥ v) ⬝ᵥ ((F u)ᵀ *ᵥ v)

lemma St.tr {ε Γ : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} (h : St n k ε Γ F E) :
    St n k ε Γ (fun u => (F u)ᵀ) (fun j => (E j)ᵀ) where
  cont := h.cont.matrix_transpose
  inv u hu h1 := by rw [det_transpose]; exact h.inv u hu h1
  aff j hj u := by
    have := congrArg transpose (h.aff j hj u)
    rwa [transpose_add, transpose_smul] at this
  r1 i j hi hj := by simp only [transpose_transpose]; exact h.r2 i j hi hj
  r2 i j hi hj := by simp only [transpose_transpose]; exact h.r1 i j hi hj
  s1 := h.s2
  s2 := by simp only [transpose_transpose]; exact h.s1
  b1 := h.b2
  b2 := by simp only [transpose_transpose]; exact h.b1

lemma upd_dp (u : Fin n → ℝ) (i : Fin n) (w : ℝ) : Function.update u i w ⬝ᵥ Function.update u i w = (u ⬝ᵥ u - u i ^ 2) + w ^ 2 := by
  simp only [dotProduct]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase univ (fun j => u j * u j) (mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  simp only [Function.update_self]; ring

lemma upd_Q {u : Fin n → ℝ} (hu : u ∈ Q n) (i : Fin n) {w : ℝ} (hw : |w| ≤ 2) : Function.update u i w ∈ Q n := fun j _ => by
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact ⟨(abs_le.1 hw).1, (abs_le.1 hw).2⟩
  · rw [Function.update_of_ne h]; exact hu j trivial

lemma upd_dist (u : Fin n → ℝ) (i : Fin n) (a b : ℝ) : dist (Function.update u i a) (Function.update u i b) ≤ |a - b| := by
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun j => ?_
  by_cases h : j = i
  · subst h; rw [Function.update_self, Function.update_self, Real.dist_eq]
  · rw [Function.update_of_ne h, Function.update_of_ne h, dist_self]; exact abs_nonneg _

lemma Q_abs {u : Fin n → ℝ} (hu : u ∈ Q n) (i : Fin n) : |u i| ≤ 2 := abs_le.2 ⟨(hu i trivial).1, (hu i trivial).2⟩

lemma xabs (hN : 8 ≤ N) {e : ℕ} (he : e ≤ N) : |xx N e| ≤ 2 := abs_le.2 (xx_bd hN he)

lemma cmT {A B : Matrix κ κ ℝ} {η : ℝ} (h : ∀ a b : κ → ℝ, |a ⬝ᵥ ((A - B) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2) (a b : κ → ℝ) :
    |a ⬝ᵥ ((Aᵀ - Bᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2 := by
  rw [← transpose_sub, tdq, dotProduct_comm, add_comm]; exact h b a

/-- constants of a step -/
structure Ct (n k : ℕ) (F : (Fin n → ℝ) → Matrix κ κ ℝ) (i : Fin n) (Γ ω η δ η0 q0 : ℝ) (N : ℕ) : Prop where
  hN : 8 ≤ N
  hi : i.val = k
  hω : 5 ≤ ω
  hΓ : 2 * ω * (ω + 4) + 2 ≤ Γ
  hη : 0 ≤ η
  hη0 : 0 < η0
  q1 : q0 ≤ δ
  q2 : q0 ≤ (η0 / 4) ^ 2
  q3 : q0 ≤ 1
  hδ : ∀ u ∈ Q n, 1 - η0 ≤ u ⬝ᵥ u → ∀ a : κ → ℝ, δ * (a ⬝ᵥ a) ≤ (F u *ᵥ a) ⬝ᵥ (F u *ᵥ a)
  hδ' : ∀ u ∈ Q n, 1 - η0 ≤ u ⬝ᵥ u → ∀ a : κ → ℝ, δ * (a ⬝ᵥ a) ≤ ((F u)ᵀ *ᵥ a) ⬝ᵥ ((F u)ᵀ *ᵥ a)
  cm : ∀ u ∈ Q n, ∀ v ∈ Q n, dist u v ≤ 4 / N → ∀ a b : κ → ℝ, |a ⬝ᵥ ((F u - F v) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2
  qp : 0 < q0 - ω * (4 / N) - ω * η
  hs : ω * η ≤ 1

variable {ε Γ ω η δ η0 q0 : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} {i : Fin n}

lemma cmL (hC : Ct n k F i Γ ω η δ η0 q0 N) {u : Fin n → ℝ} (hu : u ∈ Q n) {e : ℕ} (he : e < N) (a b : κ → ℝ) :
    |a ⬝ᵥ (((F (Function.update u i (-xx N e)))ᵀ - (F (Function.update u i (-xx N (e + 1))))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2 := by
  refine cmT (hC.cm _ (upd_Q hu i ?_) _ (upd_Q hu i ?_) ((upd_dist _ _ _ _).trans ?_)) a b
  · rw [abs_neg]; exact xabs hC.hN he.le
  · rw [abs_neg]; exact xabs hC.hN he
  · rw [xx_succ, show -xx N e - -(xx N e + 4 / N) = 4 / N by ring, abs_of_pos (h_small hC.hN).1]

lemma low3 (hS : St n k ε Γ F E) (hC : Ct n k F i Γ ω η δ η0 q0 N) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {u : Fin n → ℝ} (hu : u ∈ Q n) (hu1 : 1 ≤ u ⬝ᵥ u)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (q0 - ω * (4 / N) - ω * η) * (v ⬝ᵥ v) ≤
      (TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (rr N ω γ (u i)) *ᵥ v) ⬝ᵥ
      (TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (rr N ω γ (u i)) *ᵥ v) := by
  have hw : 0 ≤ ω := by linarith [hC.hω]
  have hp := (h_small hC.hN).1
  have hh := mul_nonneg hw hp.le
  have key : ∀ (e : ℕ), e ≤ N → ∀ (A : Matrix κ κ ℝ) (α : ℝ) (a : κ → ℝ),
      (1 - η0 ≤ Function.update u i (-xx N e) ⬝ᵥ Function.update u i (-xx N e) → δ * (a ⬝ᵥ a) ≤ (A *ᵥ a) ⬝ᵥ (A *ᵥ a)) →
      (3 / 2 ≤ |xx N e| → Γ * (a ⬝ᵥ a) ≤ (A *ᵥ a) ⬝ᵥ (A *ᵥ a)) →
      ((3 / 2 ≤ |xx N e| ∧ -(2 * ω * (ω + 4)) ≤ α) ∨ (γ * xx N e + u i) ^ 2 - ω * (4 / N) ≤ α) →
      (q0 - ω * (4 / N)) * (a ⬝ᵥ a) ≤ α * (a ⬝ᵥ a) + (A *ᵥ a) ⬝ᵥ (A *ᵥ a) := by
    intro e he A α a k1 k2 k3
    have ha := nn a
    have hA := nn (A *ᵥ a)
    rcases k3 with ⟨k3, k4⟩ | k3
    · have k5 := k2 k3
      have k6 := mul_le_mul_of_nonneg_right k4 ha
      have k7 := mul_le_mul_of_nonneg_right hC.hΓ ha
      have k8 := mul_le_mul_of_nonneg_right hC.q3 ha
      have k9 := mul_nonneg hh ha
      nlinarith
    · have k6 := mul_le_mul_of_nonneg_right k3 ha
      by_cases h : 1 - η0 ≤ Function.update u i (-xx N e) ⬝ᵥ Function.update u i (-xx N e)
      · have k5 := k1 h
        have k8 := mul_le_mul_of_nonneg_right hC.q1 ha
        have k9 := mul_nonneg (sq_nonneg (γ * xx N e + u i)) ha
        nlinarith
      · push Not at h
        rw [upd_dp, neg_sq] at h
        have k7 := geo3 (D := u ⬝ᵥ u - u i ^ 2) (τ := u i) (x := xx N e) (γ := γ) (by linarith) h hC.hη0 (Q_abs hu i) (xabs hC.hN he) h0 h1
        have k8 := mul_le_mul_of_nonneg_right (hC.q2.trans k7) ha
        nlinarith
  refine TT_low _ _ _ ω η _ hw (fun e _ => Or.inr rfl) (fun e he a b => cmL hC hu he a b) hC.hη (fun e he => (rr_bd hC.hN hC.hω h0 h1 (Q_abs hu i) he).1)
    (fun e he a => ?_) (fun e he a => ?_) v
  · have hq : Function.update u i (-xx N e) ∈ Q n := upd_Q hu i (by rw [abs_neg]; exact xabs hC.hN he)
    refine key e he _ _ a (fun h => hC.hδ _ hq h a) (fun h => hS.b1 _ hq ⟨i, hC.hi.ge, by rw [Function.update_self, abs_neg]; exact h⟩ a) ?_
    rcases coef3 hC.hN hC.hω h0 h1 (Q_abs hu i) he with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h.1
  · have hq : Function.update u i (-xx N e) ∈ Q n := upd_Q hu i (by rw [abs_neg]; exact xabs hC.hN he)
    refine key e he _ _ a (fun h => hC.hδ' _ hq h a) (fun h => hS.b2 _ hq ⟨i, hC.hi.ge, by rw [Function.update_self, abs_neg]; exact h⟩ a) ?_
    rcases coef3 hC.hN hC.hω h0 h1 (Q_abs hu i) he with h | h
    · exact Or.inl ⟨h.1, h.2.2⟩
    · exact Or.inr h.2

lemma S_abs {a : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (j : Fin n) : |a j| ≤ 1 := by
  have h1 : a j * a j ≤ 1 := by
    rw [← ha]; exact Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one

lemma S_Q {a : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) : a ∈ Q n := fun j _ => by
  have := abs_le.1 (S_abs ha j)
  exact ⟨by linarith, by linarith⟩

lemma low2 (hS : St n k ε Γ F E) (hC : Ct n k F i Γ ω η δ η0 q0 N) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {u : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (q0 - ω * (4 / N) - ω * η) * (v ⬝ᵥ v) ≤
      (TT N (fun e => F (Function.update u i ((1 - β) * u i - β * xx N e))) (fun e => if e < N then (F (Function.update u i ((1 - β) * u i - β * xx N e)))ᵀ else (F (Function.update u i (-2)))ᵀ) ω (rr N ω 1 (u i)) *ᵥ v) ⬝ᵥ
      (TT N (fun e => F (Function.update u i ((1 - β) * u i - β * xx N e))) (fun e => if e < N then (F (Function.update u i ((1 - β) * u i - β * xx N e)))ᵀ else (F (Function.update u i (-2)))ᵀ) ω (rr N ω 1 (u i)) *ᵥ v) := by
  have hu := S_Q hu1
  have hw : 0 ≤ ω := by linarith [hC.hω]
  have hp := (h_small hC.hN).1
  have hh := mul_nonneg hw hp.le
  have hab : ∀ e ≤ N, |(1 - β) * u i - β * xx N e| ≤ 2 := fun e he => by
    obtain ⟨a1, a2⟩ := abs_le.1 (Q_abs hu i)
    obtain ⟨a3, a4⟩ := abs_le.1 (xabs hC.hN he)
    rw [abs_le]; constructor <;> nlinarith
  have key : ∀ (e : ℕ), e ≤ N → ∀ (A : Matrix κ κ ℝ) (α : ℝ) (a : κ → ℝ),
      (1 - η0 ≤ Function.update u i ((1 - β) * u i - β * xx N e) ⬝ᵥ Function.update u i ((1 - β) * u i - β * xx N e) → δ * (a ⬝ᵥ a) ≤ (A *ᵥ a) ⬝ᵥ (A *ᵥ a)) →
      (xx N e + u i) ^ 2 - ω * (4 / N) ≤ α →
      (q0 - ω * (4 / N)) * (a ⬝ᵥ a) ≤ α * (a ⬝ᵥ a) + (A *ᵥ a) ⬝ᵥ (A *ᵥ a) := by
    intro e he A α a k1 k3
    have ha := nn a
    have hA := nn (A *ᵥ a)
    have k6 := mul_le_mul_of_nonneg_right k3 ha
    by_cases h : 1 - η0 ≤ Function.update u i ((1 - β) * u i - β * xx N e) ⬝ᵥ Function.update u i ((1 - β) * u i - β * xx N e)
    · have k5 := k1 h
      have k8 := mul_le_mul_of_nonneg_right hC.q1 ha
      have k9 := mul_nonneg (sq_nonneg (xx N e + u i)) ha
      nlinarith
    · push Not at h
      rw [upd_dp] at h
      have k7 := geo2 (D := u ⬝ᵥ u - u i ^ 2) (τ := u i) (x := xx N e) (β := β) (by linarith) h hC.hη0 (Q_abs hu i) (hab e he) h0 h1
      have k8 := mul_le_mul_of_nonneg_right (hC.q2.trans k7) ha
      nlinarith
  refine TT_low _ _ _ ω η _ hw (fun e he => ?_) (fun e he a b => ?_) hC.hη (fun e he => (rr_bd hC.hN hC.hω zero_le_one le_rfl (Q_abs hu i) he).1)
    (fun e he a => ?_) (fun e he a => ?_) v
  · by_cases h : e < N
    · right; rw [if_pos h]
    · left; unfold rr; rw [if_neg h]; ring
  · rw [if_pos he]
    refine cmT (hC.cm _ (upd_Q hu i (hab e he.le)) _ (upd_Q hu i (hab (e + 1) he)) ((upd_dist _ _ _ _).trans ?_)) a b
    rw [xx_succ, show (1 - β) * u i - β * xx N e - ((1 - β) * u i - β * (xx N e + 4 / N)) = β * (4 / N) by ring, abs_of_nonneg (mul_nonneg h0 hp.le)]
    exact mul_le_of_le_one_left hp.le h1
  · exact key e he _ _ a (fun h => hC.hδ _ (upd_Q hu i (hab e he)) h a) (coef2 hC.hN hC.hω (S_abs hu1 i) he).1
  · by_cases h : e < N
    · rw [if_pos h]
      exact key e he _ _ a (fun h => hC.hδ' _ (upd_Q hu i (hab e he)) h a) ((coef2 hC.hN hC.hω (S_abs hu1 i) he).2.1 h)
    · rw [if_neg h]
      have k1 := hS.b2 (Function.update u i (-2)) (upd_Q hu i (by norm_num)) ⟨i, hC.hi.ge, by rw [Function.update_self]; norm_num⟩ a
      have k2 := (coef2 hC.hN hC.hω (S_abs hu1 i) he).2.2 (by omega)
      have ha := nn a
      have k3 := mul_nonneg k2 ha
      have k4 := mul_le_mul_of_nonneg_right hC.hΓ ha
      have k5 := mul_le_mul_of_nonneg_right hC.q3 ha
      have k6 := mul_nonneg hh ha
      have k7 : 0 ≤ 2 * ω * (ω + 4) * (a ⬝ᵥ a) := by positivity
      nlinarith

lemma smj {F : ℕ → Matrix κ κ ℝ} {E0 : Matrix κ κ ℝ} (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hs : ω * η ≤ 1)
    (hF : ∀ e ≤ N, ∀ a, |(F e *ᵥ a) ⬝ᵥ (E0 *ᵥ a)| ≤ ε * (a ⬝ᵥ a + (F e *ᵥ a) ⬝ᵥ (F e *ᵥ a)))
    (hG : ∀ e ≤ N, ∀ a, |((F e)ᵀ *ᵥ a) ⬝ᵥ (E0ᵀ *ᵥ a)| ≤ ε * (a ⬝ᵥ a + ((F e)ᵀ *ᵥ a) ⬝ᵥ ((F e)ᵀ *ᵥ a)))
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ (((F e)ᵀ - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    |(TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (fromBlocks (blockDiagonal fun _ : Fin (N + 1) => E0) 0 0 (blockDiagonal fun _ : Fin (N + 1) => E0ᵀ) *ᵥ v)|
      ≤ 2 * ε * (v ⬝ᵥ v + (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v)) := by
  have low := TT_low1 (N := N) F (fun e => (F e)ᵀ) (fun _ => ω) ω η hω (fun e _ => Or.inr rfl) hc hη v
  set f := ex (v ∘ Sum.inl) with hf
  set g := ex (v ∘ Sum.inr) with hg
  have h1 : (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (fromBlocks (blockDiagonal fun _ : Fin (N + 1) => E0) 0 0 (blockDiagonal fun _ : Fin (N + 1) => E0ᵀ) *ᵥ v)
      = ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - ω • g e)) ⬝ᵥ (E0 *ᵥ f e) + (ω • f (e + 1) - ω • f e + (F e)ᵀ *ᵥ g e) ⬝ᵥ (E0ᵀ *ᵥ g e)) := by
    refine nrm _ _ _ _ (fun e => E0 *ᵥ f e) (fun e => E0ᵀ *ᵥ g e) (TT_top F _ ω _ v) (TT_bot F _ ω _ v) (fun k e => ?_) (fun k e => ?_)
    · rw [fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero]; exact bd_mul (fun _ => E0) _ k e
    · rw [fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add]; exact bd_mul (fun _ => E0ᵀ) _ k e
  let p : ℕ → ℝ := fun e => sh g e ⬝ᵥ (E0 *ᵥ f e)
  have h2 : ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - ω • g e)) ⬝ᵥ (E0 *ᵥ f e) + (ω • f (e + 1) - ω • f e + (F e)ᵀ *ᵥ g e) ⬝ᵥ (E0ᵀ *ᵥ g e))
      = ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (E0 *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ (E0ᵀ *ᵥ g e)) := by
    have h3 : ∑ e ∈ range (N + 1), (p (e + 1) - p e) = 0 := by
      rw [Finset.sum_range_sub]; simp [p, sh, hf, ex_top]
    have h4 : ∑ e ∈ range (N + 1), ω * (p (e + 1) - p e) = 0 := by rw [← mul_sum, h3, mul_zero]
    rw [← add_zero (∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (E0 *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ (E0ᵀ *ᵥ g e))), ← h4, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have k1 : f (e + 1) ⬝ᵥ (E0ᵀ *ᵥ g e) = p (e + 1) := by rw [tdq, dotProduct_comm]; rfl
    have k2 : f e ⬝ᵥ (E0ᵀ *ᵥ g e) = g e ⬝ᵥ (E0 *ᵥ f e) := by rw [tdq, dotProduct_comm]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, k1, k2, smul_eq_mul, p]; ring
  have h5 : |∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (E0 *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ (E0ᵀ *ᵥ g e))| ≤ ε * (v ⬝ᵥ v +
      ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [nrm_v, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun e he => (abs_add_le _ _).trans ?_
    have he' : e ≤ N := by simpa [Nat.lt_succ_iff] using he
    have := add_le_add (hF e he' (f e)) (hG e he' (g e))
    refine this.trans (le_of_eq ?_); ring
  rw [h1, h2]
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_right hs (nn v)
  have h7 : v ⬝ᵥ v + ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e)) ≤
     2 * (v ⬝ᵥ v + (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v)) := by
    have := nn (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v)
    linarith
  have := mul_le_mul_of_nonneg_left h7 hε
  linarith

lemma smi {F : ℕ → Matrix κ κ ℝ} (hω : 0 < ω) (hη : 0 ≤ η) (hs : ω * η ≤ 1) (hε : 1 / ω ≤ ε)
    (hF : ∀ a, ω ^ 2 * (a ⬝ᵥ a) ≤ (F 0 *ᵥ a) ⬝ᵥ (F 0 *ᵥ a)) (hG : ∀ a, ω ^ 2 * (a ⬝ᵥ a) ≤ ((F N)ᵀ *ᵥ a) ⬝ᵥ ((F N)ᵀ *ᵥ a))
    (hc : ∀ e < N, ∀ a b : κ → ℝ, |a ⬝ᵥ (((F e)ᵀ - (F (e + 1))ᵀ) *ᵥ b)| ≤ η * (a ⬝ᵥ a + b ⬝ᵥ b) / 2)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    |(TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (fromBlocks 0 (-1) 1 0 *ᵥ v)|
      ≤ ε * (v ⬝ᵥ v + (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v)) := by
  have low := est1 N (ex (v ∘ Sum.inl)) (ex (v ∘ Sum.inr)) F (fun e => (F e)ᵀ) (fun _ => ω) ω η hω.le (ex_top _) (fun e _ => Or.inr rfl) hc hη
  rw [← nrm_v, ← nrm_T] at low
  set f := ex (v ∘ Sum.inl) with hf
  set g := ex (v ∘ Sum.inr) with hg
  set W := (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) with hW
  have h1 : (TT N F (fun e => (F e)ᵀ) ω (fun _ => ω) *ᵥ v) ⬝ᵥ (fromBlocks 0 (-1) 1 0 *ᵥ v)
      = ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - ω • g e)) ⬝ᵥ (-g e) + (ω • f (e + 1) - ω • f e + (F e)ᵀ *ᵥ g e) ⬝ᵥ (f e)) := by
    refine nrm _ _ _ _ (fun e => -g e) (fun e => f e) (TT_top F _ ω _ v) (TT_bot F _ ω _ v) (fun k e => ?_) (fun k e => ?_)
    · rw [fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, zero_add, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.neg_apply, hg, ex_val]
    · rw [fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, add_zero, one_mulVec, hf, ex_val]
  let p : ℕ → ℝ := fun e => f e ⬝ᵥ f e
  let q : ℕ → ℝ := fun e => sh g e ⬝ᵥ sh g e
  have h2 : 2 * ω * ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - ω • g e)) ⬝ᵥ (-g e) + (ω • f (e + 1) - ω • f e + (F e)ᵀ *ᵥ g e) ⬝ᵥ (f e))
      = ω ^ 2 * (-(f 0 ⬝ᵥ f 0) - g N ⬝ᵥ g N) - ∑ e ∈ range (N + 1), (ω • sh g e - ω • g e) ⬝ᵥ (ω • sh g e - ω • g e)
        - ∑ e ∈ range (N + 1), (ω • f (e + 1) - ω • f e) ⬝ᵥ (ω • f (e + 1) - ω • f e) := by
    have h3 : ∑ e ∈ range (N + 1), (p (e + 1) - p e) = -(f 0 ⬝ᵥ f 0) := by
      rw [Finset.sum_range_sub]; simp [p, hf, ex_top]
    have h4 : ∑ e ∈ range (N + 1), (q (e + 1) - q e) = g N ⬝ᵥ g N := by
      rw [Finset.sum_range_sub]; simp [q, sh]
    rw [sub_eq_add_neg (-(f 0 ⬝ᵥ f 0)), ← h3, ← h4, ← sum_neg_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have k1 : (F e *ᵥ f e) ⬝ᵥ g e = ((F e)ᵀ *ᵥ g e) ⬝ᵥ f e := by rw [← tdq, dotProduct_comm]
    have k2 : q (e + 1) = g e ⬝ᵥ g e := rfl
    have k3 : p (e + 1) = f (e + 1) ⬝ᵥ f (e + 1) := rfl
    have k4 : p e = f e ⬝ᵥ f e := rfl
    have k5 : q e = sh g e ⬝ᵥ sh g e := rfl
    rw [k2, k3, k4, k5]
    simp only [dotProduct_neg, sub_dotProduct, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, k1, smul_eq_mul, dotProduct_comm (g e) (sh g e), dotProduct_comm (f e) (f (e + 1))]
    ring
  have a1 : ω ^ 2 * (f 0 ⬝ᵥ f 0) ≤ ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e)) :=
    ((hF (f 0)).trans (le_add_of_nonneg_right (nn _))).trans (Finset.single_le_sum (f := fun e => (F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e)) (fun e _ => add_nonneg (nn _) (nn _)) (mem_range.2 (Nat.succ_pos N)))
  have a2 : ω ^ 2 * (g N ⬝ᵥ g N) ≤ ∑ e ∈ range (N + 1), ((F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e)) :=
    ((hG (g N)).trans (le_add_of_nonneg_left (nn _))).trans (Finset.single_le_sum (f := fun e => (F e *ᵥ f e) ⬝ᵥ (F e *ᵥ f e) + ((F e)ᵀ *ᵥ g e) ⬝ᵥ ((F e)ᵀ *ᵥ g e)) (fun e _ => add_nonneg (nn _) (nn _)) (mem_range.2 (Nat.lt_succ_self N)))
  have b1 := Finset.sum_nonneg fun e (_ : e ∈ range (N + 1)) => nn (ω • sh g e - ω • g e)
  have b2 := Finset.sum_nonneg fun e (_ : e ∈ range (N + 1)) => nn (ω • f (e + 1) - ω • f e)
  have b3 := mul_nonneg (sq_nonneg ω) (nn (f 0))
  have b4 := mul_nonneg (sq_nonneg ω) (nn (g N))
  have b5 := mul_le_mul_of_nonneg_right hs (nn v)
  rw [h1]
  generalize ∑ e ∈ range (N + 1), ((F e *ᵥ f e - (ω • sh g e - ω • g e)) ⬝ᵥ (-g e) + (ω • f (e + 1) - ω • f e + (F e)ᵀ *ᵥ g e) ⬝ᵥ (f e)) = X at h2 ⊢
  have c1 : |2 * ω * X| ≤ 2 * (v ⬝ᵥ v + W) := by
    rw [h2, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ω)] at c1
  have c2 : |X| ≤ 1 / ω * (v ⬝ᵥ v + W) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hω]; linarith
  exact c2.trans (mul_le_mul_of_nonneg_right hε (add_nonneg (nn v) (nn _)))
end
end Ov
end PartC1

section PartD1
namespace Ov
open Matrix
section
variable {n : ℕ} {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

lemma good_add {f : (Fin n → ℝ) → Matrix κ κ ℝ} (h : Good n f) : Good n fun x => fromBlocks (f x) 0 0 (1 : Matrix κ' κ' ℝ) := by
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := h
  let s : ((κ ⊕ κ') ⊕ δ) ⊕ τ ≃ ((κ ⊕ δ) ⊕ τ) ⊕ κ' :=
    { toFun := fun i => match i with
        | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
        | .inl (.inr a) => .inl (.inl (.inr a))
        | .inl (.inl (.inr a)) => .inr a
        | .inr a => .inl (.inr a)
      invFun := fun i => match i with
        | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
        | .inl (.inl (.inr a)) => .inl (.inr a)
        | .inr a => .inl (.inl (.inr a))
        | .inl (.inr a) => .inr a
      left_inv := by rintro (((a | a) | a) | a) <;> rfl
      right_inv := by rintro (((a | a) | a) | a) <;> rfl }
  refine ⟨δ, τ, ‹_›, ‹_›, ‹_›, ‹_›, e, fun x => (fromBlocks (W x) 0 0 (1 : Matrix κ' κ' ℝ)).submatrix s s, he,
    (cW.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix s s, fun x => ?_, fun a ha => ?_⟩
  · rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]; exact uW x
  · beta_reduce
    rw [hW a ha]
    ext i j
    rcases i with ((i | i) | i) | i <;> rcases j with ((j | j) | j) | j <;> simp [s, one_apply]

lemma tdp (M : Matrix κ κ' ℝ) (a : κ' → ℝ) (b : κ → ℝ) : a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- exact case -/
lemma exact0 (e : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (he : Cl e) (y0 : Fin n → ℝ) (hy0 : y0 ⬝ᵥ y0 = 1) (Φ Ψ : Matrix κ κ ℝ) (μ : κ → ℝ)
    (h1 : Φᵀ * Φ = diagonal μ) (h2 : Ψᵀ * Ψ = 1 - diagonal μ) (h3 : ∀ y, Φᵀ * e y * Ψ = -(Ψᵀ * (e y)ᵀ * Φ)) :
    Good n fun y => Φ + e y * Ψ := by
  classical
  let D : Matrix κ κ ℝ := diagonal fun i => if μ i = 0 then 1 else 0
  have DD : D * D = D := by simp [D, diagonal_mul_diagonal]
  have Dt : Dᵀ = D := diagonal_transpose _
  have Φc : ∀ b : κ → ℝ, (Φ *ᵥ b) ⬝ᵥ (Φ *ᵥ b) = ∑ i, μ i * (b i * b i) := fun b => by
    rw [dotProduct_mulVec, vecMul_mulVec, h1, ← dotProduct_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have μ0 : ∀ i, 0 ≤ μ i := fun i => by
    have := congrFun (congrFun h1 i) i
    rw [diagonal_apply_eq] at this
    rw [← this]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have ΦD : Φ * D = 0 := by
    have h4 : (Φ * D)ᵀ * (Φ * D) = 0 := by
      rw [transpose_mul, mul_assoc, ← mul_assoc Φᵀ, h1, Dt]
      simp only [D, diagonal_mul_diagonal]
      rw [← diagonal_zero]; congr 1; funext i; split_ifs with h <;> simp [h]
    ext i j
    have h5 := congrFun (congrFun h4 j) j
    rw [mul_apply] at h5
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg ((Φ * D) i j))).1 h5 i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 h6
  have DP : D * (Ψᵀ * Ψ) * D = D := by
    rw [h2]; simp only [D, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
    congr 1; funext i; split_ifs with h <;> simp [h]
  let H : ℝ → (Fin n → ℝ) → Matrix κ κ ℝ := fun t y => Φ + e y * (Ψ * (D + (1 - t) • (1 - D)))
  have uH : ∀ t y, y ⬝ᵥ y = 1 → IsUnit (H t y).det := by
    intro t y hy
    refine inj_unit fun b hb => ?_
    set w := (D + (1 - t) • (1 - D)) *ᵥ b with hw
    have e1 : Φ *ᵥ b + e y *ᵥ (Ψ *ᵥ w) = 0 := by
      rw [hw, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, mul_assoc]; exact hb
    have e2 : ∀ a c : κ → ℝ, (Φ *ᵥ a) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ c)) = -((Φ *ᵥ c) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ a))) := fun a c => by
      have := congrArg (fun M => a ⬝ᵥ (M *ᵥ c)) (h3 y)
      simp only [neg_mulVec, dotProduct_neg, ← mulVec_mulVec] at this
      rw [tdp, tdp, tdp] at this
      rw [this, dotProduct_comm]
    have e3 : (Φ *ᵥ b) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ w)) = 0 := by
      have k1 : w = t • (D *ᵥ b) + (1 - t) • b := by
        rw [hw, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec]; ext i; simp; ring
      have k2 : Φ *ᵥ (D *ᵥ b) = 0 := by rw [mulVec_mulVec, ΦD, zero_mulVec]
      have k3 := e2 b b
      have k4 := e2 b (D *ᵥ b)
      rw [k2, zero_dotProduct, neg_zero] at k4
      rw [k1]; simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, k4]
      have : (Φ *ᵥ b) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ b)) = 0 := by linarith
      rw [this]; simp
    have e4 : (Φ *ᵥ b) ⬝ᵥ (Φ *ᵥ b) = 0 := by
      have := congrArg (fun z => (Φ *ᵥ b) ⬝ᵥ z) e1
      beta_reduce at this
      rwa [dotProduct_add, e3, add_zero, dotProduct_zero] at this
    have e5 : Φ *ᵥ b = 0 := dotProduct_self_eq_zero.1 e4
    have e6 : ∀ i, μ i ≠ 0 → b i = 0 := fun i hi => by
      rw [Φc] at e4
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (μ0 i) (mul_self_nonneg (b i)))).1 e4 i (Finset.mem_univ i)
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hi)
    have e7 : D *ᵥ b = b := by
      ext i; simp only [D, mulVec_diagonal]
      split_ifs with h
      · simp
      · rw [e6 i h]; simp
    have e8 : w = b := by rw [hw, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, e7]; simp
    rw [e5, zero_add, e8] at e1
    have e9 : Ψ *ᵥ b = 0 := by
      have := congrArg (fun z => (e y)ᵀ *ᵥ z) e1
      simpa [mulVec_mulVec, (he y).2, hy, ← mul_assoc] using this
    have e10 : (Φᵀ * Φ + Ψᵀ * Ψ) *ᵥ b = 0 := by rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e5, e9]; simp
    rw [h1, h2] at e10
    simpa using e10
  have h0 : (fun y => Φ + e y * Ψ) = H 0 := by funext y; simp [H]
  rw [h0]
  refine good_hom H ?_ (fun t _ _ => uH t) ?_
  · refine continuous_const.add (((lin_cont e).comp continuous_snd).matrix_mul (continuous_const.matrix_mul (continuous_const.add ?_)))
    exact (continuous_const.sub continuous_fst).smul continuous_const
  let O := H 1 y0
  have uO : IsUnit O.det := uH 1 y0 hy0
  have H1 : ∀ y, H 1 y = Φ + e y * Ψ * D := fun y => by simp [H, mul_assoc]
  have ZZ : ∀ y, e y0 * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D = e y * Ψ * D := fun y => by
    have k0 : ∀ y, Φᵀ * (e y * Ψ * D) = 0 := fun y => by
      rw [← mul_assoc, ← mul_assoc, h3, neg_mul, mul_assoc, ΦD, mul_zero, neg_zero]
    have k1 : Oᵀ * (e y0 * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D - e y * Ψ * D) = 0 := by
      have k2 : Oᵀ = Φᵀ + D * Ψᵀ * (e y0)ᵀ := by simp only [O, H1, transpose_add, transpose_mul, Dt, mul_assoc]
      have k3 : (D * Ψᵀ * (e y0)ᵀ) * (e y0 * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D) = D * Ψᵀ * (e y0)ᵀ * (e y * Ψ * D) := by
        calc _ = D * Ψᵀ * ((e y0)ᵀ * e y0) * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D := by simp only [mul_assoc]
          _ = (D * (Ψᵀ * Ψ) * D) * Ψᵀ * (e y0)ᵀ * e y * Ψ * D := by rw [(he y0).2, hy0, one_smul, mul_one]; simp only [mul_assoc]
          _ = _ := by rw [DP]; simp only [mul_assoc]
      have k4 : Φᵀ * (e y0 * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D) = 0 := by
        calc _ = (Φᵀ * (e y0 * Ψ * D)) * (Ψᵀ * (e y0)ᵀ * e y * Ψ * D) := by simp only [mul_assoc]
          _ = 0 := by rw [k0, zero_mul]
      rw [k2, mul_sub, add_mul, add_mul, k3, k4, k0]; simp
    have uOt : IsUnit (Oᵀ).det := by rwa [det_transpose]
    have k5 := congrArg (fun Z => (Oᵀ)⁻¹ * Z) k1
    simp only [mul_zero] at k5
    rw [← mul_assoc, nonsing_inv_mul _ uOt, one_mul] at k5
    exact sub_eq_zero.1 k5
  let K := {i // μ i = 0}
  let c : (Fin n → ℝ) →ₗ[ℝ] Matrix K K ℝ :=
    { toFun := fun y => (Ψᵀ * (e y0)ᵀ * e y * Ψ).submatrix Subtype.val Subtype.val
      map_add' := fun a b => by ext i j; simp [mul_add, add_mul]
      map_smul' := fun a b => by ext i j; simp }
  have hsub : ∀ (A B : Matrix κ κ ℝ), (A * D * B).submatrix (Subtype.val : K → κ) (Subtype.val : K → κ) = A.submatrix Subtype.val Subtype.val * B.submatrix Subtype.val Subtype.val := fun A B => by
    ext i j
    have hh : ∀ k, (A * D) i.val k = if μ k = 0 then A i.val k else 0 := fun k => by simp [D, mul_diagonal]
    rw [submatrix_apply, mul_apply, mul_apply]
    simp only [hh, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => μ i = 0) (by simp) (fun x => A i.val x * B x j.val))
  have hDK : ∀ A : Matrix κ κ ℝ, (D * A * D).submatrix (Subtype.val : K → κ) (Subtype.val : K → κ) = A.submatrix Subtype.val Subtype.val := fun A => by
    ext i j
    simp [D, mul_diagonal, diagonal_mul, i.2, j.2]
  have c2 : ∀ y, (c y)ᵀ * c y = (y ⬝ᵥ y) • 1 := fun y => by
    have k1 : (c y)ᵀ = (Ψᵀ * (e y)ᵀ * e y0 * Ψ).submatrix Subtype.val Subtype.val := by
      show ((Ψᵀ * (e y0)ᵀ * e y * Ψ).submatrix Subtype.val Subtype.val)ᵀ = _
      rw [transpose_submatrix]; simp only [transpose_mul, transpose_transpose, mul_assoc]
    rw [k1]
    show _ * (Ψᵀ * (e y0)ᵀ * e y * Ψ).submatrix Subtype.val Subtype.val = _
    rw [← hsub, ← hDK]
    have k2 : D * (Ψᵀ * (e y)ᵀ * e y0 * Ψ * D * (Ψᵀ * (e y0)ᵀ * e y * Ψ)) * D = (y ⬝ᵥ y) • D := by
      calc _ = D * Ψᵀ * (e y)ᵀ * (e y0 * Ψ * D * Ψᵀ * (e y0)ᵀ * e y * Ψ * D) := by simp only [mul_assoc]
        _ = D * Ψᵀ * ((e y)ᵀ * e y) * Ψ * D := by rw [ZZ]; simp only [mul_assoc]
        _ = (y ⬝ᵥ y) • (D * (Ψᵀ * Ψ) * D) := by rw [(he y).2]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
        _ = _ := by rw [DP]
    rw [k2]
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, D, diagonal_apply, one_apply, Subtype.ext_iff, i.2, if_true]
  have hc : Cl c := fun y => by
    refine ⟨?_, c2 y⟩
    by_cases h : y ⬝ᵥ y = 0
    · have : y = 0 := dotProduct_self_eq_zero.1 h
      subst this; simp
    · have k1 : ((y ⬝ᵥ y)⁻¹ • (c y)ᵀ) * c y = 1 := by rw [smul_mul_assoc, c2, smul_smul, inv_mul_cancel₀ h, one_smul]
      have k2 := mul_eq_one_comm.1 k1
      rw [mul_smul_comm] at k2
      rw [← k2, smul_smul, mul_inv_cancel₀ h, one_smul]
  have gX : Good n fun y => D * (Ψᵀ * (e y0)ᵀ * e y * Ψ) * D + (1 - D) := by
    refine good_re (g := fun y => fromBlocks (c y) 0 0 (1 : Matrix {i // ¬ μ i = 0} {i // ¬ μ i = 0} ℝ)) (Equiv.sumCompl fun i => μ i = 0).symm (fun a _ => ?_) (good_add (good_cl c hc))
    have hs : (D * (Ψᵀ * (e y0)ᵀ * e a * Ψ) * D + (1 - D)).submatrix (Equiv.sumCompl fun i => μ i = 0) (Equiv.sumCompl fun i => μ i = 0) =
        fromBlocks (c a) 0 0 (1 : Matrix {i // ¬ μ i = 0} {i // ¬ μ i = 0} ℝ) := by
      ext (i | i) (j | j)
      · simp [c, D, mul_diagonal, diagonal_mul, one_apply, diagonal_apply, i.2, j.2, Subtype.ext_iff]
      · have h : i.val ≠ j.val := fun h => j.2 (h ▸ i.2)
        simp [c, D, mul_diagonal, diagonal_mul, one_apply, diagonal_apply, i.2, j.2, h]
      · have h : i.val ≠ j.val := fun h => i.2 (h ▸ j.2)
        simp [c, D, mul_diagonal, diagonal_mul, one_apply, diagonal_apply, i.2, j.2, h]
      · simp [c, D, mul_diagonal, diagonal_mul, one_apply, diagonal_apply, i.2, j.2, Subtype.ext_iff]
    rw [← hs, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  refine good_mul (fun _ => O) (fun _ => 1) continuous_const continuous_const (fun _ => uO) (by simp) (fun y _ => ?_) gX
  rw [mul_one, H1]
  have : O = Φ + e y0 * Ψ * D := H1 y0
  rw [this]
  symm
  calc _ = Φ * D * (Ψᵀ * (e y0)ᵀ * e y * Ψ) * D + (Φ - Φ * D) + (e y0 * Ψ * (D * D) * Ψᵀ * (e y0)ᵀ * e y * Ψ * D) + e y0 * Ψ * (D - D * D) := by
        simp only [mul_add, add_mul, mul_sub, mul_one, mul_assoc]; abel
    _ = _ := by rw [ΦD, DD, ZZ]; simp
end
end Ov
end PartD1

section PartD2
namespace Ov
open Matrix
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mdp (M : Matrix ι ι ℝ) (h : Mᵀ = M) (a b : ι → ℝ) : a ⬝ᵥ (M *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  conv_lhs => rw [← h]
  exact tdp M a b

lemma nadd (a b : ι → ℝ) : (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm b a]; ring
lemma nsub (a b : ι → ℝ) : (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b a]; ring

/-- averaging over anticommuting reflections -/
lemma avg {n : ℕ} (F : Fin n → Matrix ι ι ℝ) (Ft : ∀ j, (F j)ᵀ = F j) (F2 : ∀ j, F j * F j = 1) (Fa : ∀ i j, i ≠ j → F i * F j = -(F j * F i))
    (G0 : Matrix ι ι ℝ) (hG0 : G0ᵀ = G0) (ε : ℝ) (hF : ∀ j v, |(G0 *ᵥ v) ⬝ᵥ (F j *ᵥ v)| ≤ 2 * ε * (v ⬝ᵥ v)) (s : Finset (Fin n)) :
    ∃ G : Matrix ι ι ℝ, Gᵀ = G ∧ (∀ j ∈ s, F j * G = -(G * F j)) ∧ (∀ j v, |(G *ᵥ v) ⬝ᵥ (F j *ᵥ v)| ≤ 2 * ε * (v ⬝ᵥ v)) ∧
      ∀ v, |((G - G0) *ᵥ v) ⬝ᵥ v| ≤ 2 * s.card * ε * (v ⬝ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G0, hG0, by simp, hF, by simp⟩
  | insert i s hi ih =>
    obtain ⟨G, h1, h2, h3, h4⟩ := ih
    have Fn : ∀ j v, (F j *ᵥ v) ⬝ᵥ (F j *ᵥ v) = v ⬝ᵥ v := fun j v => by
      rw [← mdp _ (Ft j), mulVec_mulVec, F2, one_mulVec]
    have FF : ∀ j v, F j *ᵥ (F j *ᵥ v) = v := fun j v => by rw [mulVec_mulVec, F2, one_mulVec]
    have G'v : ∀ v, ((1 / 2 : ℝ) • (G - F i * G * F i)) *ᵥ v = (1 / 2 : ℝ) • (G *ᵥ v - F i *ᵥ (G *ᵥ (F i *ᵥ v))) := fun v => by
      rw [smul_mulVec, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    refine ⟨(1 / 2 : ℝ) • (G - F i * G * F i), ?_, ?_, ?_, ?_⟩
    · simp only [transpose_smul, transpose_sub, transpose_mul, h1, Ft, mul_assoc]
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul]
        congr 1
        rw [mul_assoc (F j * G) (F j) (F j), F2, mul_one, ← mul_assoc, ← mul_assoc, F2, one_mul, neg_sub]
      · have hne : j ≠ i := fun h => hi (h ▸ hj)
        rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul]
        congr 1
        have k1 : F j * (F i * G * F i) = -(F i * G * F i * F j) := by
          calc _ = (F j * F i) * G * F i := by simp only [mul_assoc]
            _ = -(F i * (F j * G) * F i) := by rw [Fa j i hne]; simp only [neg_mul, mul_assoc]
            _ = F i * G * (F j * F i) := by rw [h2 j hj]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
            _ = _ := by rw [Fa j i hne]; simp only [mul_neg, mul_assoc]
        rw [k1, h2 j hj]; abel
    · intro j v
      have k1 : (F i *ᵥ (G *ᵥ (F i *ᵥ v))) ⬝ᵥ (F j *ᵥ v) = (if i = j then 1 else -1) * ((G *ᵥ (F i *ᵥ v)) ⬝ᵥ (F j *ᵥ (F i *ᵥ v))) := by
        rw [← mdp _ (Ft i)]
        split_ifs with h
        · subst h; rw [one_mul]
        · have k9 : F i *ᵥ (F j *ᵥ v) = -(F j *ᵥ (F i *ᵥ v)) := by rw [mulVec_mulVec, Fa i j h, neg_mulVec, ← mulVec_mulVec]
          rw [k9, dotProduct_neg]; ring
      have k2 := h3 j v
      have k3 := h3 j (F i *ᵥ v)
      rw [Fn] at k3
      rw [G'v, smul_dotProduct, sub_dotProduct, k1, smul_eq_mul]
      rw [abs_le] at k2 k3 ⊢
      split_ifs <;> constructor <;> linarith
    · intro v
      have k0 : (((1 / 2 : ℝ) • (G - F i * G * F i) - G0) *ᵥ v) ⬝ᵥ v = ((G - G0) *ᵥ v) ⬝ᵥ v - 1 / 2 * ((G *ᵥ v) ⬝ᵥ v + (G *ᵥ (F i *ᵥ v)) ⬝ᵥ (F i *ᵥ v)) := by
        rw [sub_mulVec, sub_mulVec, G'v, mdp _ (Ft i) (G *ᵥ (F i *ᵥ v)) v]
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have k1 := h3 i (v + F i *ᵥ v)
      have k2 := h3 i (v - F i *ᵥ v)
      rw [mulVec_add, mulVec_add, FF, nadd, Fn] at k1
      rw [mulVec_sub, mulVec_sub, FF, nsub, Fn] at k2
      simp only [add_dotProduct, dotProduct_add] at k1
      simp only [sub_dotProduct, dotProduct_sub] at k2
      have k4 := h4 v
      rw [k0, Finset.card_insert_of_notMem hi]
      push_cast
      rw [abs_le] at k1 k2 k4 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k4.1, k4.2]

lemma normb (D : Matrix ι ι ℝ) (hD : Dᵀ = D) (c : ℝ) (hc : 0 < c) (h : ∀ v, |(D *ᵥ v) ⬝ᵥ v| ≤ c * (v ⬝ᵥ v)) (a : ι → ℝ) :
    (D *ᵥ a) ⬝ᵥ (D *ᵥ a) ≤ c ^ 2 * (a ⬝ᵥ a) := by
  set b := c⁻¹ • (D *ᵥ a) with hb
  have hb' : D *ᵥ a = c • b := by rw [hb, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have h1 := (abs_le.1 (h (a + b))).2
  have h2 := (abs_le.1 (h (a - b))).1
  rw [nadd] at h1
  rw [nsub] at h2
  have h3 : (D *ᵥ b) ⬝ᵥ a = (D *ᵥ a) ⬝ᵥ b := by rw [← mdp _ hD, dotProduct_comm]
  rw [mulVec_add] at h1
  rw [mulVec_sub] at h2
  simp only [add_dotProduct, dotProduct_add, h3] at h1
  simp only [sub_dotProduct, dotProduct_sub, h3] at h2
  have h4 : (D *ᵥ a) ⬝ᵥ b = c * (b ⬝ᵥ b) := by rw [hb', smul_dotProduct]; rfl
  have h5 : b ⬝ᵥ b ≤ a ⬝ᵥ a := by
    have : c * (b ⬝ᵥ b) ≤ c * (a ⬝ᵥ a) := by linarith
    exact le_of_mul_le_mul_left this hc
  rw [hb']
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg c)]

/-- spectral data of an almost involution -/
lemma spec (G G0 : Matrix ι ι ℝ) (hG : Gᵀ = G) (hG0 : G0ᵀ = G0) (h2 : G0 * G0 = 1) (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (h : ∀ v, |((G - G0) *ᵥ v) ⬝ᵥ v| ≤ c * (v ⬝ᵥ v)) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (B : Matrix ι P ℝ), Bᵀ * B = 1 ∧
      (∀ F : Matrix ι ι ℝ, F * G = -(G * F) → Bᵀ * F * B = 0) ∧ (∀ a : P → ℝ, (1 - 2 * c) * (a ⬝ᵥ a) ≤ (G0 *ᵥ (B *ᵥ a)) ⬝ᵥ (B *ᵥ a)) ∧
      (∀ ξ : ι → ℝ, G0 *ᵥ ξ = ξ → Bᵀ *ᵥ ξ = 0 → ξ = 0) := by
  have hH : G.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hG]
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let L := hH.eigenvalues
  have U1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have U2 : U * Uᵀ = 1 := mul_eq_one_comm.1 U1
  have GU : ∀ i, G *ᵥ (U.col i) = L i • U.col i := fun i => hH.mulVec_eigenvectorBasis i
  have GU' : G * U = U * diagonal L := by
    ext i j
    have := congrFun (GU j) i
    rw [mul_diagonal]
    simpa [mulVec, dotProduct, mul_apply, mul_comm] using this
  have Un : ∀ i, U.col i ⬝ᵥ U.col i = 1 := fun i => by
    have := congrFun (congrFun U1 i) i
    rw [one_apply_eq] at this
    exact this
  have L1 : ∀ i, 0 < L i → 1 - c ≤ L i := by
    intro i hi
    have k1 := normb (G - G0) (by rw [transpose_sub, hG, hG0]) c hc h (U.col i)
    have k2 := h (U.col i)
    have k3 : G0 *ᵥ U.col i = L i • U.col i - (G - G0) *ᵥ U.col i := by rw [sub_mulVec, GU]; abel
    have k4 : (G0 *ᵥ U.col i) ⬝ᵥ (G0 *ᵥ U.col i) = 1 := by rw [← mdp _ hG0, mulVec_mulVec, h2, one_mulVec, Un]
    rw [k3, nsub] at k4
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, Un, mul_one] at k4 k1 k2
    rw [dotProduct_comm] at k2
    have k5 := (abs_le.1 k2).1
    by_contra k6
    push Not at k6
    nlinarith [mul_le_mul_of_nonneg_left k5 hi.le]
  let P := {i // 0 < L i}
  let B : Matrix ι P ℝ := U.submatrix id Subtype.val
  have BB : Bᵀ * B = 1 := by
    ext i j
    rw [show (Bᵀ * B) i j = (Uᵀ * U) i.val j.val from rfl, U1]
    rcases eq_or_ne i j with h' | h'
    · subst h'; simp
    · rw [one_apply_ne h', one_apply_ne fun h9 => h' (Subtype.ext h9)]
  have GB : G * B = B * diagonal (fun i : P => L i.val) := by
    ext i j
    have := congrFun (congrFun GU' i) j.val
    rw [mul_diagonal] at this ⊢
    exact this
  refine ⟨P, inferInstance, inferInstance, B, BB, fun F hF => ?_, fun a => ?_, fun ξ h3 h4 => ?_⟩
  · have k1 : (Bᵀ * F * B) * diagonal (fun i : P => L i.val) = -(diagonal (fun i : P => L i.val) * (Bᵀ * F * B)) := by
      have k2 : Bᵀ * G = diagonal (fun i : P => L i.val) * Bᵀ := by
        have := congrArg transpose GB
        rwa [transpose_mul, transpose_mul, hG, diagonal_transpose] at this
      calc _ = Bᵀ * F * (B * diagonal (fun i : P => L i.val)) := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * (F * G) * B := by rw [← GB]; simp only [Matrix.mul_assoc]
        _ = -(Bᵀ * G * F * B) := by rw [hF]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = _ := by rw [k2]; simp only [Matrix.mul_assoc]
    ext i j
    have k3 := congrFun (congrFun k1 i) j
    rw [mul_diagonal, Matrix.neg_apply, diagonal_mul] at k3
    have k4 : (L j.val + L i.val) * (Bᵀ * F * B) i j = 0 := by linarith
    exact (mul_eq_zero.1 k4).resolve_left (add_pos j.2 i.2).ne'
  · have k1 : (B *ᵥ a) ⬝ᵥ (B *ᵥ a) = a ⬝ᵥ a := by rw [← tdp, mulVec_mulVec, BB, one_mulVec]
    have k2 : (G *ᵥ (B *ᵥ a)) ⬝ᵥ (B *ᵥ a) = ∑ i : P, L i.val * (a i * a i) := by
      rw [mulVec_mulVec, GB, dotProduct_comm, ← mulVec_mulVec, ← tdp, mulVec_mulVec, BB, one_mulVec]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have k3 : (1 - c) * (a ⬝ᵥ a) ≤ (G *ᵥ (B *ᵥ a)) ⬝ᵥ (B *ᵥ a) := by
      rw [k2, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (L1 i.val i.2) (mul_self_nonneg _)
    have k4 := (abs_le.1 (h (B *ᵥ a))).2
    rw [sub_mulVec, sub_dotProduct, k1] at k4
    linarith
  · set b := Uᵀ *ᵥ ξ with hb
    have k1 : ξ = U *ᵥ b := by rw [hb, mulVec_mulVec, U2, one_mulVec]
    have k2 : ∀ i, 0 < L i → b i = 0 := fun i hi => congrFun h4 ⟨i, hi⟩
    have k3 : (G *ᵥ ξ) ⬝ᵥ ξ = ∑ i, L i * (b i * b i) := by
      rw [k1, mulVec_mulVec, GU', dotProduct_comm, ← mulVec_mulVec, ← tdp, mulVec_mulVec, U1, one_mulVec]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have k4 : (G *ᵥ ξ) ⬝ᵥ ξ ≤ 0 := by
      rw [k3]
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < L i
      · rw [k2 i hi]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (mul_self_nonneg _)
    have k5 := (abs_le.1 (h ξ)).1
    rw [sub_mulVec, sub_dotProduct, h3] at k5
    have k6 : ξ ⬝ᵥ ξ ≤ 0 := by nlinarith [nn ξ]
    exact dotProduct_self_eq_zero.1 (le_antisymm k6 (nn ξ))
end
end Ov
end PartD2

section PartD3
namespace Ov
open Matrix
section
variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

lemma clify (E : Fin n → Matrix κ κ ℝ) (r1 : ∀ i j, (E i)ᵀ * E j + (E j)ᵀ * E i = if i = j then (2 : ℝ) • 1 else 0)
    (r2 : ∀ i j, E i * (E j)ᵀ + E j * (E i)ᵀ = if i = j then (2 : ℝ) • 1 else 0) :
    ∃ e : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ, (∀ y, e y = ∑ j, y j • E j) ∧ Cl e := by
  let e : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ :=
    { toFun := fun y => ∑ j, y j • E j
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [mul_smul, Finset.smul_sum] }
  have he : ∀ y, e y = ∑ j, y j • E j := fun y => rfl
  have key : ∀ (A B : Fin n → Matrix κ κ ℝ), (∀ i j, A i * B j + A j * B i = if i = j then (2 : ℝ) • 1 else 0) → ∀ y : Fin n → ℝ,
      (∑ j, y j • A j) * (∑ j, y j • B j) = (y ⬝ᵥ y) • 1 := by
    intro A B h y
    have h1 : (∑ j, y j • A j) * (∑ j, y j • B j) = ∑ i, ∑ j, (y i * y j) • (A i * B j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm]
    have h2 : ∑ i, ∑ j, (y i * y j) • (A i * B j) = ∑ i, ∑ j, (y i * y j) • (A j * B i) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (y j)]
    have h3 : (2 : ℝ) • ((∑ j, y j • A j) * (∑ j, y j • B j)) = (2 : ℝ) • ((y ⬝ᵥ y) • 1) := by
      rw [two_smul]; nth_rewrite 2 [h1]; rw [h2, h1]
      simp only [← Finset.sum_add_distrib, ← smul_add, h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_smul, smul_smul, smul_smul, mul_comm (2 : ℝ)]; rfl
    exact smul_right_injective _ (two_ne_zero) h3
  refine ⟨e, he, fun y => ⟨?_, ?_⟩⟩
  · rw [he, transpose_sum]; simp only [transpose_smul]
    exact key E (fun j => (E j)ᵀ) r2 y
  · rw [he, transpose_sum]; simp only [transpose_smul]
    exact key (fun j => (E j)ᵀ) E r1 y

lemma sdp {α β : Type} [Fintype α] [Fintype β] (v w : α ⊕ β → ℝ) : v ⬝ᵥ w = (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) + (v ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma two_dp' {ι : Type} [Fintype ι] (x y : ι → ℝ) : 2 * (x ⬝ᵥ y) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have := nn (x - y)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at this
  linarith

/-- diagonalise -/
lemma exact1 (e : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (he : Cl e) (y0 : Fin n → ℝ) (hy0 : y0 ⬝ᵥ y0 = 1) (Φ Ψ : Matrix κ κ ℝ)
    (h2 : Φᵀ * Φ + Ψᵀ * Ψ = 1) (h3 : ∀ y, Φᵀ * e y * Ψ = -(Ψᵀ * (e y)ᵀ * Φ)) : Good n fun y => Φ + e y * Ψ := by
  have hH : (Φᵀ * Φ).IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  let U : Matrix κ κ ℝ := hH.eigenvectorUnitary
  let L := hH.eigenvalues
  have U1 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have U2 : U * Uᵀ = 1 := mul_eq_one_comm.1 U1
  have GU : ∀ i, (Φᵀ * Φ) *ᵥ (U.col i) = L i • U.col i := fun i => hH.mulVec_eigenvectorBasis i
  have GU' : (Φᵀ * Φ) * U = U * diagonal L := by
    ext i j
    have := congrFun (GU j) i
    rw [mul_diagonal]
    simpa [mulVec, dotProduct, mul_apply, mul_comm] using this
  have a1 : (Φ * U)ᵀ * (Φ * U) = diagonal L := by
    calc _ = Uᵀ * ((Φᵀ * Φ) * U) := by rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [GU', ← mul_assoc, U1, one_mul]
  have a2 : (Ψ * U)ᵀ * (Ψ * U) = 1 - diagonal L := by
    calc _ = Uᵀ * (Ψᵀ * Ψ) * U := by rw [transpose_mul]; simp only [mul_assoc]
      _ = Uᵀ * U - (Φ * U)ᵀ * (Φ * U) := by rw [eq_sub_of_add_eq' h2, transpose_mul]; simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = _ := by rw [a1, U1]
  have g := exact0 e he y0 hy0 (Φ * U) (Ψ * U) L a1 a2 fun y => by
    have := congrArg (fun Z => Uᵀ * Z * U) (h3 y)
    simp only [mul_neg, neg_mul] at this
    rw [transpose_mul, transpose_mul]
    simp only [mul_assoc] at this ⊢
    exact this
  have uU : IsUnit (Uᵀ).det := by
    have := congrArg det U1
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  refine good_mul (fun _ => 1) (fun _ => Uᵀ) continuous_const continuous_const (by simp) (fun _ => uU) (fun y _ => ?_) g
  rw [one_mul, ← mul_assoc, ← add_mul, mul_assoc, U2, mul_one]

theorem almost (y0 : Fin n → ℝ) (hy0 : y0 ⬝ᵥ y0 = 1) (M : Matrix κ κ ℝ) (E : Fin n → Matrix κ κ ℝ)
    (r1 : ∀ i j, (E i)ᵀ * E j + (E j)ᵀ * E i = if i = j then (2 : ℝ) • 1 else 0)
    (r2 : ∀ i j, E i * (E j)ᵀ + E j * (E i)ᵀ = if i = j then (2 : ℝ) • 1 else 0) (ε : ℝ) (hε : 0 < ε) (hε' : 8 * (n + 1) * ε < 1)
    (s1 : ∀ j v, |(M *ᵥ v) ⬝ᵥ (E j *ᵥ v)| ≤ ε * (v ⬝ᵥ v + (M *ᵥ v) ⬝ᵥ (M *ᵥ v)))
    (s2 : ∀ j v, |(Mᵀ *ᵥ v) ⬝ᵥ ((E j)ᵀ *ᵥ v)| ≤ ε * (v ⬝ᵥ v + (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v))) :
    Good n fun y => M + ∑ j, y j • E j := by
  classical
  obtain ⟨e, he, hC⟩ := clify E r1 r2
  let F : Fin n → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fun j => fromBlocks 0 (E j)ᵀ (E j) 0
  have Ft : ∀ j, (F j)ᵀ = F j := fun j => by simp [F, fromBlocks_transpose]
  have half : ∀ {A : Matrix κ κ ℝ}, A + A = (2 : ℝ) • 1 → A = 1 := fun {A} h => by
    rw [← two_smul ℝ A] at h; exact smul_right_injective _ two_ne_zero h
  have F2 : ∀ j, F j * F j = 1 := fun j => by
    have k1 := r1 j j; have k2 := r2 j j
    rw [if_pos rfl] at k1 k2
    simp only [F, fromBlocks_multiply, half k1, half k2]; simp
  have Fa : ∀ i j, i ≠ j → F i * F j = -(F j * F i) := fun i j h => by
    have k1 := r1 i j; have k2 := r2 i j
    rw [if_neg h] at k1 k2
    simp only [F, fromBlocks_multiply, fromBlocks_neg]
    rw [eq_neg_of_add_eq_zero_left k1, eq_neg_of_add_eq_zero_left k2]; simp
  let S : Matrix κ κ ℝ := 1 + Mᵀ * M
  have St : Sᵀ = S := by simp [S, transpose_mul]
  have uS : IsUnit S.det := by
    refine inj_unit fun v hv => ?_
    have h1 : v ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ v + (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, tdp]
    rw [hv, dotProduct_zero] at h1
    exact dotProduct_self_eq_zero.1 (by linarith [nn v, nn (M *ᵥ v)])
  let R := S⁻¹
  have RS : R * S = 1 := nonsing_inv_mul _ uS
  have SR : S * R = 1 := mul_nonsing_inv _ uS
  have Rt : Rᵀ = R := by simp only [R, transpose_nonsing_inv, St]
  let C : Matrix (κ ⊕ κ) κ ℝ := fromRows 1 M
  have CC : Cᵀ * C = S := by simp [C, transpose_fromRows, fromCols_mul_fromRows, S]
  let p0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := C * R * Cᵀ
  have pt : p0ᵀ = p0 := by simp only [p0, transpose_mul, transpose_transpose, Rt, Matrix.mul_assoc]
  have pC : p0 * C = C := by
    calc _ = C * (R * (Cᵀ * C)) := by simp only [p0, Matrix.mul_assoc]
      _ = C := by rw [CC, RS, Matrix.mul_one]
  have pp : p0 * p0 = p0 := by
    calc _ = (p0 * C) * R * Cᵀ := by simp only [p0, Matrix.mul_assoc]
      _ = p0 := by rw [pC]
  let G0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := (2 : ℝ) • p0 - 1
  have G0t : G0ᵀ = G0 := by simp only [G0, transpose_sub, transpose_smul, pt, transpose_one]
  have G02 : G0 * G0 = 1 := by
    simp only [G0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pp, mul_one, one_mul, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have G0v : ∀ v, G0 *ᵥ v = (2 : ℝ) • (p0 *ᵥ v) - v := fun v => by simp only [G0, sub_mulVec, smul_mulVec, one_mulVec]
  have Cv : ∀ a, C *ᵥ a = Sum.elim a (M *ᵥ a) := fun a => by simp [C, fromRows_mulVec]
  have Fv : ∀ j v, F j *ᵥ v = Sum.elim ((E j)ᵀ *ᵥ (v ∘ Sum.inr)) (E j *ᵥ (v ∘ Sum.inl)) := fun j v => by simp [F, fromBlocks_mulVec]
  have hF : ∀ j v, |(G0 *ᵥ v) ⬝ᵥ (F j *ᵥ v)| ≤ 2 * ε * (v ⬝ᵥ v) := by
    intro j v
    set a := (R * Cᵀ) *ᵥ v with ha
    have k1 : p0 *ᵥ v = C *ᵥ a := by rw [ha, mulVec_mulVec, ← Matrix.mul_assoc]
    set ξ := C *ᵥ a with hξ
    set z := v - ξ with hz
    have hv : v = ξ + z := by rw [hz]; abel
    have k2 : Cᵀ *ᵥ z = 0 := by
      rw [hz, mulVec_sub, hξ, ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, CC, SR, Matrix.one_mul, sub_self]
    have k3 : z ∘ Sum.inl = -(Mᵀ *ᵥ (z ∘ Sum.inr)) := by
      have : Cᵀ *ᵥ z = z ∘ Sum.inl + Mᵀ *ᵥ (z ∘ Sum.inr) := by simp [C, transpose_fromRows, fromCols_mulVec]
      rw [this] at k2; exact eq_neg_of_add_eq_zero_left k2
    have k4 : ξ ⬝ᵥ z = 0 := by rw [hξ, ← tdp, k2, dotProduct_zero]
    have k5 : G0 *ᵥ v = ξ - z := by rw [G0v, k1, hz, two_smul]; abel
    have k6 : v ⬝ᵥ v = ξ ⬝ᵥ ξ + z ⬝ᵥ z := by rw [hv, nadd, k4]; ring
    have k7 : (G0 *ᵥ v) ⬝ᵥ (F j *ᵥ v) = ξ ⬝ᵥ (F j *ᵥ ξ) - z ⬝ᵥ (F j *ᵥ z) := by
      rw [k5]; nth_rewrite 1 [hv]
      have := mdp _ (Ft j) ξ z
      rw [dotProduct_comm] at this
      rw [mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add]
      have h9 := mdp _ (Ft j) ξ z
      rw [dotProduct_comm (F j *ᵥ ξ)] at h9
      linarith
    have k8 : ξ ⬝ᵥ (F j *ᵥ ξ) = 2 * ((M *ᵥ a) ⬝ᵥ (E j *ᵥ a)) := by
      rw [Fv, sdp, hξ, Cv]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [tdp, dotProduct_comm]; ring
    have k9 : ξ ⬝ᵥ ξ = a ⬝ᵥ a + (M *ᵥ a) ⬝ᵥ (M *ᵥ a) := by rw [hξ, Cv, sdp]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have k10 : z ⬝ᵥ (F j *ᵥ z) = -2 * ((Mᵀ *ᵥ (z ∘ Sum.inr)) ⬝ᵥ ((E j)ᵀ *ᵥ (z ∘ Sum.inr))) := by
      rw [Fv, sdp]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [dotProduct_comm (z ∘ Sum.inr), ← tdp, k3, neg_dotProduct]; ring
    have k11 : z ⬝ᵥ z = (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) + (Mᵀ *ᵥ (z ∘ Sum.inr)) ⬝ᵥ (Mᵀ *ᵥ (z ∘ Sum.inr)) := by
      rw [sdp z z, k3, neg_dotProduct, dotProduct_neg]; ring
    have t1 := abs_le.1 (s1 j a)
    have t2 := abs_le.1 (s2 j (z ∘ Sum.inr))
    rw [← k9] at t1
    rw [← k11] at t2
    rw [k7, k8, k10, k6, abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  obtain ⟨G, g1, g2, -, g4⟩ := avg F Ft F2 Fa G0 G0t ε hF Finset.univ
  set c := 2 * ((n : ℝ) + 1) * ε with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / 4 := by linarith
  have g4' : ∀ v, |((G - G0) *ᵥ v) ⬝ᵥ v| ≤ c * (v ⬝ᵥ v) := fun v => (g4 v).trans (mul_le_mul_of_nonneg_right (by rw [Finset.card_univ, Fintype.card_fin, hc]; nlinarith) (nn v))
  obtain ⟨P, _, _, B, BB, b1, b2, b3⟩ := spec G G0 g1 G0t G02 c hc0 (by linarith) g4'
  let Φ : Matrix κ P ℝ := B.submatrix Sum.inr id
  let Ψ : Matrix κ P ℝ := B.submatrix Sum.inl id
  have Bv : ∀ a, B *ᵥ a = Sum.elim (Ψ *ᵥ a) (Φ *ᵥ a) := fun a => by ext (i | i) <;> rfl
  have Bn : ∀ a, (B *ᵥ a) ⬝ᵥ (B *ᵥ a) = a ⬝ᵥ a := fun a => by rw [← tdp, mulVec_mulVec, BB, one_mulVec]
  have x0 : ∀ y a b, (Φ *ᵥ a) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ b)) = -((Φ *ᵥ b) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ a))) := by
    intro y a b
    have k1 : ∀ j, (Φ *ᵥ a) ⬝ᵥ (E j *ᵥ (Ψ *ᵥ b)) = -((Φ *ᵥ b) ⬝ᵥ (E j *ᵥ (Ψ *ᵥ a))) := fun j => by
      have k2 := congrArg (fun Z => a ⬝ᵥ (Z *ᵥ b)) (b1 (F j) (g2 j (Finset.mem_univ j)))
      simp only [zero_mulVec, dotProduct_zero, ← mulVec_mulVec] at k2
      rw [tdp, Fv, sdp, Bv, Bv] at k2
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at k2
      rw [tdp, dotProduct_comm (E j *ᵥ _)] at k2
      linarith
    rw [he]
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, k1, smul_neg, Finset.sum_neg_distrib]
  have nPj : ∀ y, y ⬝ᵥ y = 1 → ∀ a, (Φ *ᵥ a + e y *ᵥ (Ψ *ᵥ a)) ⬝ᵥ (Φ *ᵥ a + e y *ᵥ (Ψ *ᵥ a)) = a ⬝ᵥ a := by
    intro y hy a
    have k1 := x0 y a a
    have k2 : (e y *ᵥ (Ψ *ᵥ a)) ⬝ᵥ (e y *ᵥ (Ψ *ᵥ a)) = (Ψ *ᵥ a) ⬝ᵥ (Ψ *ᵥ a) := by rw [← tdp, mulVec_mulVec, (hC y).2, hy, one_smul, one_mulVec]
    have k3 := Bn a
    rw [Bv, sdp] at k3
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at k3
    rw [nadd, k2]; linarith
  have card1 : Fintype.card P ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (Φ + e y0 * Ψ).mulVecLin) (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec] at ha
      have := nPj y0 hy0 a
      rw [ha, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.1 this.symm)
    simpa using this
  have card2 : Fintype.card κ ≤ Fintype.card P := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (Bᵀ * C).mulVecLin) (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      rw [mulVecLin_apply, ← mulVec_mulVec] at ha
      have := b3 (C *ᵥ a) (by rw [G0v, mulVec_mulVec, pC, two_smul]; abel) ha
      rw [Cv] at this
      funext i; exact congrFun this (.inl i))
    simpa using this
  let ψ : κ ≃ P := Fintype.equivOfCardEq (le_antisymm card2 card1)
  let B' : Matrix (κ ⊕ κ) κ ℝ := B.submatrix id ψ
  let Φ' : Matrix κ κ ℝ := Φ.submatrix id ψ
  let Ψ' : Matrix κ κ ℝ := Ψ.submatrix id ψ
  have sv : ∀ {α : Type} [Fintype α] (A : Matrix α P ℝ) (a : κ → ℝ), (A.submatrix id ψ) *ᵥ a = A *ᵥ (a ∘ ψ.symm) := fun A a => by
    ext i; simp only [mulVec, dotProduct, submatrix_apply, id, Function.comp]
    exact Fintype.sum_equiv ψ _ _ (by simp)
  have sn : ∀ a : κ → ℝ, (a ∘ ψ.symm) ⬝ᵥ (a ∘ ψ.symm) = a ⬝ᵥ a := fun a => by
    simp only [dotProduct, Function.comp]; exact Fintype.sum_equiv ψ.symm _ _ (by simp)
  have mext : ∀ {A B : Matrix κ κ ℝ}, (∀ a b, a ⬝ᵥ (A *ᵥ b) = a ⬝ᵥ (B *ᵥ b)) → A = B := fun {A B} h => by
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa using this
  have g1' : Good n fun y => Φ' + e y * Ψ' := by
    refine exact1 e hC y0 hy0 Φ' Ψ' ?_ fun y => ?_
    · have : Φ'ᵀ * Φ' + Ψ'ᵀ * Ψ' = (Bᵀ * B).submatrix ψ ψ := by
        ext i j; simp [mul_apply, Φ', Ψ', Φ, Ψ, Fintype.sum_sum_type, add_comm]
      rw [this, BB]; simp
    · refine mext fun a b => ?_
      have k1 := x0 y (a ∘ ψ.symm) (b ∘ ψ.symm)
      simp only [neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
      rw [tdp, tdp, tdp, sv, sv, sv, sv, k1, dotProduct_comm (e y *ᵥ _)]
  let Pj : (Fin n → ℝ) → Matrix κ (κ ⊕ κ) ℝ := fun y => fromCols (e y) 1
  have cPj : Continuous Pj := by
    refine continuous_matrix fun i j => ?_
    rcases j with j | j
    · exact (continuous_apply_apply i j).comp (lin_cont e)
    · exact continuous_const
  have Pjv : ∀ y z, Pj y *ᵥ z = e y *ᵥ (z ∘ Sum.inl) + z ∘ Sum.inr := fun y z => by simp [Pj, fromCols_mulVec]
  let H : ℝ → (Fin n → ℝ) → Matrix κ κ ℝ := fun t y => Pj y * (B' - (1 - t) • ((1 - p0) * B'))
  have g2' : Good n (H 0) := by
    refine good_hom H ?_ (fun t h0 h1 y hy => ?_) ?_
    · exact (cPj.comp continuous_snd).matrix_mul (continuous_const.sub ((continuous_const.sub continuous_fst).smul continuous_const))
    · refine inj_unit fun b hb => ?_
      set a := b ∘ ψ.symm with ha
      set ξ := B *ᵥ a with hξ
      set z := (1 - p0) *ᵥ ξ with hz
      have k1 : Pj y *ᵥ ξ = (1 - t) • (Pj y *ᵥ z) := by
        have : H t y *ᵥ b = Pj y *ᵥ ξ - (1 - t) • (Pj y *ᵥ z) := by
          simp only [H]
          rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, sv, mulVec_sub, mulVec_smul]
        rw [this] at hb; exact sub_eq_zero.1 hb
      have k2 : (Pj y *ᵥ ξ) ⬝ᵥ (Pj y *ᵥ ξ) = a ⬝ᵥ a := by
        rw [← nPj y hy a, Pjv, hξ, Bv]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_comm]
      have k3 : (Pj y *ᵥ z) ⬝ᵥ (Pj y *ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
        have k4 : (e y *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (e y *ᵥ (z ∘ Sum.inl)) = (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) := by rw [← tdp, mulVec_mulVec, (hC y).2, hy, one_smul, one_mulVec]
        have k5 := two_dp' (e y *ᵥ (z ∘ Sum.inl)) (z ∘ Sum.inr)
        rw [Pjv, nadd, sdp z z]; linarith
      have k6 : z ⬝ᵥ z = ξ ⬝ᵥ ξ - (p0 *ᵥ ξ) ⬝ᵥ ξ := by
        have : (p0 *ᵥ ξ) ⬝ᵥ (p0 *ᵥ ξ) = (p0 *ᵥ ξ) ⬝ᵥ ξ := by rw [← mdp _ pt, mulVec_mulVec, pp, dotProduct_comm]
        rw [hz, sub_mulVec, one_mulVec, nsub, this, dotProduct_comm ξ (p0 *ᵥ ξ)]; ring
      have k7 := b2 a
      rw [← hξ, G0v, sub_dotProduct, smul_dotProduct, smul_eq_mul, Bn] at k7
      rw [Bn] at k6
      have k8 : z ⬝ᵥ z ≤ c * (a ⬝ᵥ a) := by linarith
      have k9 : a ⬝ᵥ a = (1 - t) ^ 2 * ((Pj y *ᵥ z) ⬝ᵥ (Pj y *ᵥ z)) := by
        rw [← k2, k1]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have k10 : (1 - t) ^ 2 ≤ 1 := by nlinarith
      have k11 : a ⬝ᵥ a ≤ 1 * ((Pj y *ᵥ z) ⬝ᵥ (Pj y *ᵥ z)) := by
        rw [k9]; exact mul_le_mul_of_nonneg_right k10 (nn _)
      have k12 : a ⬝ᵥ a ≤ 0 := by
        have k13 := nn a
        nlinarith
      rw [sn] at k12
      exact dotProduct_self_eq_zero.1 (le_antisymm k12 (nn b))
    · refine good_congr (fun y _ => ?_) g1'
      simp only [H, sub_self, zero_smul, sub_zero]
      have : B' = fromRows Ψ' Φ' := by ext (i | i) j <;> rfl
      rw [this, fromCols_mul_fromRows, one_mul, add_comm]
  let Q0 : Matrix κ κ ℝ := R * Cᵀ * B'
  have H0 : ∀ y, H 0 y = (M + ∑ j, y j • E j) * Q0 := fun y => by
    have k1 : Pj y * C = M + ∑ j, y j • E j := by simp [Pj, C, fromCols_mul_fromRows, he, add_comm]
    rw [← k1]
    have k2 : B' - (1 - 0 : ℝ) • ((1 - p0) * B') = p0 * B' := by rw [sub_zero, one_smul, Matrix.sub_mul, Matrix.one_mul]; abel
    simp only [H]; rw [k2]; simp only [p0, Q0, Matrix.mul_assoc]
  have uQ : IsUnit Q0.det := by
    have k1 : IsUnit (H 0 y0).det := by
      obtain ⟨_, _, _, _, _, _, e', W, _, _, uW, hW⟩ := g2'
      have := uW y0
      rw [hW y0 hy0, dd_det] at this
      exact isUnit_of_mul_isUnit_left this
    rw [H0, det_mul] at k1
    exact isUnit_of_mul_isUnit_right k1
  refine good_mul (fun _ => 1) (fun _ => Q0⁻¹) continuous_const continuous_const (by simp) (fun _ => isUnit_nonsing_inv_det _ uQ) (fun y _ => ?_) g2'
  rw [one_mul, H0, mul_assoc, mul_nonsing_inv _ uQ, mul_one]
end
end Ov
end PartD3

section PartS1
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n k : ℕ}
variable {ε Γ ω η δ η0 q0 : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} {i : Fin n}

lemma Ct.tr (h : Ct n k F i Γ ω η δ η0 q0 N) : Ct n k (fun u => (F u)ᵀ) i Γ ω η δ η0 q0 N where
  hN := h.hN
  hi := h.hi
  hω := h.hω
  hΓ := h.hΓ
  hη := h.hη
  hη0 := h.hη0
  q1 := h.q1
  q2 := h.q2
  q3 := h.q3
  hδ := h.hδ'
  hδ' := by simp only [transpose_transpose]; exact h.hδ
  cm u hu v hv d := cmT (h.cm u hu v hv d)
  qp := h.qp
  hs := h.hs

lemma TT_congr {F F' G G' : ℕ → Matrix κ κ ℝ} {r r' : ℕ → ℝ} (hF : ∀ e ≤ N, F e = F' e) (hG : ∀ e ≤ N, G e = G' e) (hr : ∀ e ≤ N, r e = r' e) :
    TT N F G ω r = TT N F' G' ω r' := by
  have h : ∀ e : Fin (N + 1), e.val ≤ N := fun e => Nat.lt_succ_iff.1 e.isLt
  have hA : Am N ω r = Am N ω r' := by funext a b; simp only [Am, hr _ (h a)]
  unfold TT
  rw [hA]
  simp only [hF _ (h _), hG _ (h _)]

lemma consts (hS : St n k ε Γ F E) (hi : i.val = k) (hω : 5 ≤ ω) (hΓ : 2 * ω * (ω + 4) + 2 ≤ Γ) :
    ∃ (η δ η0 q0 : ℝ) (N : ℕ), Ct n k F i Γ ω η δ η0 q0 N := by
  have hw : 0 < ω := by linarith
  obtain ⟨η0, a1, a2, a3⟩ := nbhd F hS.cont hS.inv
  have hZ : IsCompact (Q n ∩ {u | 1 - η0 ≤ u ⬝ᵥ u}) := (Qc n).inter_right (isClosed_le continuous_const dp_cont)
  obtain ⟨δ1, b1, b2, b3⟩ := lowb _ hZ F hS.cont fun u hu => a3 u hu.1 hu.2
  obtain ⟨δ2, c1, c2, c3⟩ := lowb _ hZ (fun u => (F u)ᵀ) hS.cont.matrix_transpose fun u hu => by rw [det_transpose]; exact a3 u hu.1 hu.2
  set δ := min δ1 δ2 with hδ
  set q0 := min δ ((η0 / 4) ^ 2) with hq
  have q0p : 0 < q0 := lt_min (lt_min b1 c1) (by positivity)
  have q1 : q0 ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans b2)
  have ηp : 0 < q0 / (4 * ω) := by positivity
  obtain ⟨h0, d1, d2⟩ := ucb (Q n) (Qc n) F hS.cont _ ηp
  have mp : 0 < min h0 (q0 / (4 * ω)) := lt_min d1 ηp
  obtain ⟨N, hN⟩ := exists_nat_gt (max 8 (4 / min h0 (q0 / (4 * ω))))
  have hN8 : (8 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN2 : 4 / (N : ℝ) < min h0 (q0 / (4 * ω)) := by
    have := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ mp] at this
    rw [div_lt_iff₀ (by linarith)]; linarith
  have e1 : ω * (q0 / (4 * ω)) = q0 / 4 := by field_simp
  have e2 : ω * (4 / N) < q0 / 4 := by rw [← e1]; exact mul_lt_mul_of_pos_left (hN2.trans_le (min_le_right _ _)) hw
  refine ⟨q0 / (4 * ω), δ, η0, q0, N, ?_⟩
  exact
    { hN := by exact_mod_cast hN8.le
      hi := hi
      hω := hω
      hΓ := hΓ
      hη := ηp.le
      hη0 := a1
      q1 := min_le_left _ _
      q2 := min_le_right _ _
      q3 := q1
      hδ := fun u hu h a => (mul_le_mul_of_nonneg_right (min_le_left _ _) (nn a)).trans (b3 u ⟨hu, h⟩ a)
      hδ' := fun u hu h a => (mul_le_mul_of_nonneg_right (min_le_right _ _) (nn a)).trans (c3 u ⟨hu, h⟩ a)
      cm := fun u hu v hv h => d2 u hu v hv (h.trans_lt (hN2.trans_le (min_le_left _ _)))
      qp := by rw [e1]; linarith
      hs := by rw [e1]; linarith }

lemma rr0 (τ : ℝ) : rr N ω 0 τ = fun _ => ω - τ := by
  funext e; unfold rr; split_ifs <;> ring

lemma rr_cont {X : Type} [TopologicalSpace X] {γ τ : X → ℝ} (hγ : Continuous γ) (hτ : Continuous τ) (e : ℕ) : Continuous fun x => rr N ω (γ x) (τ x) e := by
  unfold rr
  split_ifs
  · exact (continuous_const.sub (hγ.mul continuous_const)).sub hτ
  · exact (continuous_const.sub hγ).mul (continuous_const.sub hτ)

def clip (x : Fin n → ℝ) : Fin n → ℝ := fun j => max (-1) (min 1 (x j))

lemma clip_cont : Continuous (clip (n := n)) := continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))

lemma clip_Q (x : Fin n → ℝ) : clip x ∈ Q n := fun j _ => ⟨by have := le_max_left (-1) (min 1 (x j)); unfold clip; linarith,
  max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩

lemma clip_S {a : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) : clip a = a := by
  funext j
  obtain ⟨h1, h2⟩ := abs_le.1 (S_abs ha j)
  simp [clip, h1, h2]

lemma goodstep (hS : St n k ε Γ F E) (hC : Ct n k F i Γ ω η δ η0 q0 N)
    (h : Good n fun u => TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (fun _ => ω - u i)) : Good n F := by
  have cF := hS.cont
  have hw : 0 < ω := by linarith [hC.hω]
  have cu : ∀ c : ℝ, Continuous fun p : ℝ × (Fin n → ℝ) => F (Function.update p.2 i c) := fun c => cF.comp (continuous_snd.update i continuous_const)
  have ci : Continuous fun p : ℝ × (Fin n → ℝ) => p.2 i := (continuous_apply i).comp continuous_snd
  have g3 : Good n fun u => TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (rr N ω 1 (u i)) := by
    have := good_hom (fun t u => TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (rr N ω (1 - t) (u i)))
      (TT_cont (fun e => cu _) (fun e => (cu _).matrix_transpose) (fun e => rr_cont (continuous_const.sub continuous_fst) ci e))
      (fun t h0 h1 a ha => unit_of_low hC.qp (low3 hS hC (by linarith) (by linarith) (S_Q ha) ha.ge)) (by
        simp only [sub_self, rr0]; exact h)
    simpa only [sub_zero] using this
  have g2 : Good n fun u => TT N (fun _ => F u) (fun e => if e < N then (F u)ᵀ else (F (Function.update u i (-2)))ᵀ) ω (rr N ω 1 (u i)) := by
    have := good_hom (fun t u => TT N (fun e => F (Function.update u i ((1 - t) * u i - t * xx N e))) (fun e => if e < N then (F (Function.update u i ((1 - t) * u i - t * xx N e)))ᵀ else (F (Function.update u i (-2)))ᵀ) ω (rr N ω 1 (u i)))
      (by
        have c1 : ∀ e, Continuous fun p : ℝ × (Fin n → ℝ) => F (Function.update p.2 i ((1 - p.1) * p.2 i - p.1 * xx N e)) := fun e =>
          cF.comp (continuous_snd.update i (((continuous_const.sub continuous_fst).mul ci).sub (continuous_fst.mul continuous_const)))
        refine TT_cont c1 (fun e => ?_) (fun e => rr_cont continuous_const ci e)
        split_ifs
        · exact (c1 e).matrix_transpose
        · exact (cu _).matrix_transpose)
      (fun t h0 h1 a ha => unit_of_low hC.qp (low2 hS hC h0 h1 ha)) (by
        refine good_congr (fun a _ => ?_) g3
        refine TT_congr (fun e _ => ?_) (fun e he => ?_) (fun e _ => rfl)
        · rw [show (1 - 1) * a i - 1 * xx N e = -xx N e by ring]
        · split_ifs with h
          · rw [show (1 - 1) * a i - 1 * xx N e = -xx N e by ring]
          · rw [show e = N by omega, xx_top hC.hN])
    refine good_congr (fun a _ => ?_) this
    refine TT_congr (fun e _ => ?_) (fun e he => ?_) (fun e _ => rfl)
    · rw [show (1 - 0) * a i - 0 * xx N e = a i by ring, Function.update_eq_self]
    · rw [show (1 - 0) * a i - 0 * xx N e = a i by ring, Function.update_eq_self]
  have g1 : Good n fun u => TT N (fun _ => F u) (fun e => if e < N then (F u)ᵀ else (F (Function.update u i (-2)))ᵀ) ω (fun _ => 0) := by
    have := good_hom (fun t u => TT N (fun _ => F u) (fun e => if e < N then (F u)ᵀ else (F (Function.update u i (-2)))ᵀ) ω (fun e => t * rr N ω 1 (u i) e))
      (by
        refine TT_cont (fun e => cF.comp continuous_snd) (fun e => ?_) (fun e => continuous_fst.mul (rr_cont continuous_const ci e))
        split_ifs
        · exact (cF.comp continuous_snd).matrix_transpose
        · exact (cu _).matrix_transpose)
      (fun t h0 h1 a ha => by
        have qp : 0 < q0 := by
          have := hC.qp
          have h5 := mul_nonneg hw.le (h_small hC.hN).1.le
          have h6 := mul_nonneg hw.le hC.hη
          linarith
        refine unit_of_low qp fun v => ?_
        have low := TT_low1 (N := N) (fun _ => F a) (fun e => if e < N then (F a)ᵀ else (F (Function.update a i (-2)))ᵀ) (fun e => t * rr N ω 1 (a i) e) ω 0 hw.le
          (fun e he => by
            by_cases h : e < N
            · right; simp only [if_pos h]
            · left; unfold rr; rw [if_neg h]; ring)
          (fun e he a b => by simp only [if_pos he, sub_self, zero_mulVec, dotProduct_zero, abs_zero, zero_mul, zero_div]; exact le_rfl) le_rfl v
        rw [mul_zero, zero_mul, sub_zero] at low
        refine le_trans ?_ low
        rw [nrm_v, mul_sum]
        refine sum_le_sum fun e he => ?_
        rw [mul_add]
        have ha1 : 1 - η0 ≤ a ⬝ᵥ a := by rw [ha]; linarith [hC.hη0]
        refine add_le_add ((mul_le_mul_of_nonneg_right hC.q1 (nn _)).trans (hC.hδ a (S_Q ha) ha1 _)) ?_
        by_cases h : e < N
        · simp only [if_pos h]
          exact (mul_le_mul_of_nonneg_right hC.q1 (nn _)).trans (hC.hδ' a (S_Q ha) ha1 _)
        · simp only [if_neg h]
          have k1 := hS.b2 (Function.update a i (-2)) (upd_Q (S_Q ha) i (by norm_num)) ⟨i, hC.hi.ge, by rw [Function.update_self]; norm_num⟩ (ex (v ∘ Sum.inr) e)
          refine (mul_le_mul_of_nonneg_right ?_ (nn _)).trans k1
          have := hC.hΓ
          have := hC.q3
          have : 0 ≤ 2 * ω * (ω + 4) := by positivity
          linarith) (by
        simp only [one_mul]; exact g2)
    simpa only [zero_mul] using this
  refine base (N := N) cF (g := fun x => (F (Function.update (clip x) i (-2)))ᵀ) ?_ (fun x => ?_) ω hw (good_congr (fun a ha => ?_) g1)
  · exact (cF.comp (clip_cont.update i continuous_const)).matrix_transpose
  · rw [det_transpose]
    refine hS.inv _ (upd_Q (clip_Q x) i (by norm_num)) ?_
    have : (-2 : ℝ) * (-2) ≤ Function.update (clip x) i (-2) ⬝ᵥ Function.update (clip x) i (-2) := by
      have := Finset.single_le_sum (f := fun j => Function.update (clip x) i (-2) j * Function.update (clip x) i (-2) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simp only [Function.update_self] at this
      exact this
    linarith
  · simp only [clip_S ha]
end
end Ov
end PartS1

section PartS2
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n k : ℕ}
variable {ε Γ ω η δ η0 q0 : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} {i : Fin n}

abbrev bdl (N : ℕ) (A : Matrix κ κ ℝ) : Matrix (κ × Fin (N + 1)) (κ × Fin (N + 1)) ℝ := blockDiagonal fun _ : Fin (N + 1) => A

def E1 (N : ℕ) (A : Matrix κ κ ℝ) : Matrix ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ℝ :=
  fromBlocks (bdl N A) 0 0 (bdl N Aᵀ)

def E2 (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ) : Matrix ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ℝ :=
  fromBlocks 0 (-1) 1 0

lemma bdl_mul (A B : Matrix κ κ ℝ) : bdl N A * bdl N B = bdl N (A * B) := (blockDiagonal_mul _ _).symm
lemma bdl_add (A B : Matrix κ κ ℝ) : bdl N A + bdl N B = bdl N (A + B) := (blockDiagonal_add _ _).symm
lemma bdl_smul (c : ℝ) (A : Matrix κ κ ℝ) : c • bdl N A = bdl N (c • A) := (blockDiagonal_smul c _).symm
lemma bdl_tr (A : Matrix κ κ ℝ) : (bdl N A)ᵀ = bdl N Aᵀ := blockDiagonal_transpose _
lemma bdl_one : bdl N (1 : Matrix κ κ ℝ) = 1 := blockDiagonal_one
lemma bdl_zero : bdl N (0 : Matrix κ κ ℝ) = 0 := blockDiagonal_zero

lemma E1_tr (A : Matrix κ κ ℝ) : (E1 N A)ᵀ = E1 N Aᵀ := by
  simp only [E1, fromBlocks_transpose, bdl_tr, transpose_zero]

lemma E11 (A B : Matrix κ κ ℝ) (p : Prop) [Decidable p] (h1 : Aᵀ * B + Bᵀ * A = if p then (2 : ℝ) • 1 else 0)
    (h2 : A * Bᵀ + B * Aᵀ = if p then (2 : ℝ) • 1 else 0) : (E1 N A)ᵀ * E1 N B + (E1 N B)ᵀ * E1 N A = if p then (2 : ℝ) • 1 else 0 := by
  rw [E1_tr, E1_tr]
  simp only [E1, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, bdl_mul, transpose_transpose, fromBlocks_add, bdl_add, h1, h2]
  split_ifs
  · rw [← bdl_smul, bdl_one, ← fromBlocks_one, fromBlocks_smul]; simp
  · rw [bdl_zero, fromBlocks_zero]

lemma E22 : (E2 κ N)ᵀ * E2 κ N = 1 := by
  simp [E2, fromBlocks_transpose, fromBlocks_multiply]

lemma E12 (A : Matrix κ κ ℝ) : (E1 N A)ᵀ * E2 κ N + (E2 κ N)ᵀ * E1 N A = 0 := by
  rw [E1_tr]
  simp only [E1, E2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_transpose]
  rw [← fromBlocks_zero]; congr 1 <;> simp

lemma E2_J (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : (E2 κ N)ᵀ *ᵥ v = J (E2 κ N *ᵥ J v) := by
  simp only [E2, fromBlocks_transpose, fromBlocks_mulVec, J]
  ext (j | j) <;> simp [neg_mulVec, mulVec_neg]

lemma E1_J (A : Matrix κ κ ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : (E1 N A)ᵀ *ᵥ v = J (E1 N Aᵀ *ᵥ J v) := by
  rw [E1_tr]
  simp only [E1, fromBlocks_mulVec, J]
  ext (j | j) <;> simp [neg_mulVec, mulVec_neg]

def Es (N : ℕ) (E : Fin n → Matrix κ κ ℝ) (i j : Fin n) : Matrix ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ℝ :=
  if j = i then E2 κ N else E1 N (E j)

lemma J_J (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : J (J v) = v := by
  ext (j | j) <;> simp [J]

lemma Es_r1 (hi : i.val = k) (h1 : ∀ i j : Fin n, i.val < k → j.val < k → (E i)ᵀ * E j + (E j)ᵀ * E i = if i = j then (2 : ℝ) • 1 else 0)
    (h2 : ∀ i j : Fin n, i.val < k → j.val < k → E i * (E j)ᵀ + E j * (E i)ᵀ = if i = j then (2 : ℝ) • 1 else 0) (a b : Fin n) (ha : a.val < k + 1) (hb : b.val < k + 1) :
    (Es N E i a)ᵀ * Es N E i b + (Es N E i b)ᵀ * Es N E i a = if a = b then (2 : ℝ) • 1 else 0 := by
  have lt : ∀ a : Fin n, a.val < k + 1 → a ≠ i → a.val < k := fun a ha h => by
    have : a.val ≠ i.val := fun h' => h (Fin.ext h')
    omega
  unfold Es
  by_cases h3 : a = i <;> by_cases h4 : b = i
  · rw [if_pos h3, if_pos h4, if_pos (h3.trans h4.symm), E22, two_smul]
  · rw [if_pos h3, if_neg h4, if_neg (fun h : a = b => h4 (h.symm.trans h3))]; exact (add_comm _ _).trans (E12 _)
  · rw [if_neg h3, if_pos h4, if_neg (fun h : a = b => h3 (h.trans h4)), E12]
  · rw [if_neg h3, if_neg h4]
    exact E11 _ _ _ (h1 a b (lt a ha h3) (lt b hb h4)) (h2 a b (lt a ha h3) (lt b hb h4))

lemma swap_rel {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (h : Aᵀ * B + Bᵀ * A = 0) : A * Bᵀ + B * Aᵀ = 0 := by
  have hA' := mul_eq_one_comm.1 hA
  have hB' := mul_eq_one_comm.1 hB
  have h1 : A * (Aᵀ * B + Bᵀ * A) * Bᵀ = 0 := by rw [h]; simp
  have h2 : A * (Aᵀ * B + Bᵀ * A) * Bᵀ = (A * Aᵀ) * (B * Bᵀ) + (A * Bᵀ) * (A * Bᵀ) := by
    simp only [mul_add, add_mul, mul_assoc]
  rw [h2, hA', hB', one_mul] at h1
  have h3 : (A * Bᵀ) * (A * Bᵀ) = -1 := eq_neg_of_add_eq_zero_right h1
  have h4 : (B * Aᵀ) * (A * Bᵀ) = 1 := by
    calc _ = B * (Aᵀ * A) * Bᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [hA, mul_one, hB']
  have h5 : (A * Bᵀ + B * Aᵀ) * (A * Bᵀ) = 0 := by rw [add_mul, h3, h4]; simp
  have h6 : (A * Bᵀ) * (B * Aᵀ) = 1 := mul_eq_one_comm.1 h4
  calc _ = (A * Bᵀ + B * Aᵀ) * ((A * Bᵀ) * (B * Aᵀ)) := by rw [h6, mul_one]
    _ = 0 := by rw [← mul_assoc, h5, zero_mul]

lemma Es_r2 (hi : i.val = k) (h1 : ∀ i j : Fin n, i.val < k → j.val < k → (E i)ᵀ * E j + (E j)ᵀ * E i = if i = j then (2 : ℝ) • 1 else 0)
    (h2 : ∀ i j : Fin n, i.val < k → j.val < k → E i * (E j)ᵀ + E j * (E i)ᵀ = if i = j then (2 : ℝ) • 1 else 0) (a b : Fin n) (ha : a.val < k + 1) (hb : b.val < k + 1) :
    Es N E i a * (Es N E i b)ᵀ + Es N E i b * (Es N E i a)ᵀ = if a = b then (2 : ℝ) • 1 else 0 := by
  have sq : ∀ a : Fin n, a.val < k + 1 → (Es N E i a)ᵀ * Es N E i a = 1 := fun a ha => by
    have := Es_r1 (N := N) hi h1 h2 a a ha ha
    rw [if_pos rfl, ← two_smul ℝ] at this
    exact smul_right_injective _ two_ne_zero this
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, mul_eq_one_comm.1 (sq a ha), two_smul]
  · rw [if_neg h]
    have := Es_r1 (N := N) hi h1 h2 a b ha hb
    rw [if_neg h] at this
    exact swap_rel _ _ (sq a ha) (sq b hb) this

lemma TT_aff (F0 : ℕ → Matrix κ κ ℝ) (A : Matrix κ κ ℝ) (c : ℝ) (r : ℕ → ℝ) :
    TT N (fun e => F0 e + c • A) (fun e => (F0 e + c • A)ᵀ) ω r = TT N F0 (fun e => (F0 e)ᵀ) ω r + c • E1 N A := by
  unfold TT E1
  rw [fromBlocks_smul, fromBlocks_add, bdl_smul, bdl_smul]
  congr 1
  · exact blockDiagonal_add _ _
  · simp
  · simp
  · simp only [transpose_add, transpose_smul]; exact blockDiagonal_add _ _

lemma TT_affr (F0 G0 : ℕ → Matrix κ κ ℝ) (c : ℝ) :
    TT N F0 G0 ω (fun _ => ω - c) = TT N F0 G0 ω (fun _ => ω) + c • E2 κ N := by
  unfold TT E2
  rw [fromBlocks_smul, fromBlocks_add]
  congr 1
  · simp
  · ext p q
    simp only [of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, one_apply, Am, Prod.ext_iff, smul_eq_mul]
    by_cases h : p.1 = q.1 <;> by_cases h' : p.2 = q.2 <;> simp [h, h'] <;> ring
  · ext p q
    simp only [of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, Am, Prod.ext_iff, smul_eq_mul]
    by_cases h : p.1 = q.1 <;> by_cases h' : p.2 = q.2 <;> simp [h, h', eq_comm] <;> ring
  · simp
end
end Ov
end PartS2

section PartS3
namespace Ov
open Matrix Finset
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n k : ℕ}
variable {ε Γ ω η δ η0 q0 : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} {i : Fin n}

noncomputable abbrev Fn (N : ℕ) (F : (Fin n → ℝ) → Matrix κ κ ℝ) (i : Fin n) (ω : ℝ) (u : Fin n → ℝ) : Matrix ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ((κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1))) ℝ :=
  TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (fun _ => ω - u i)

lemma Fn_tr (u : Fin n → ℝ) (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    (Fn N F i ω u)ᵀ *ᵥ v = J (Fn N (fun u => (F u)ᵀ) i ω u *ᵥ J v) := TT_tr _ _ _ _ _

lemma xQ (hC : Ct n k F i Γ ω η δ η0 q0 N) {u : Fin n → ℝ} (hu : u ∈ Q n) {e : ℕ} (he : e ≤ N) : Function.update u i (-xx N e) ∈ Q n :=
  upd_Q hu i (by rw [abs_neg]; exact xabs hC.hN he)

lemma bigF (hS : St n k ε Γ F E) (hC : Ct n k F i Γ ω η δ η0 q0 N) {u : Fin n → ℝ} (hu : u ∈ Q n) (h : ∃ j : Fin n, k + 1 ≤ j.val ∧ 3 / 2 ≤ |u j|)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) : (Γ - 1) * (v ⬝ᵥ v) ≤ (Fn N F i ω u *ᵥ v) ⬝ᵥ (Fn N F i ω u *ᵥ v) := by
  obtain ⟨j, hj, hj'⟩ := h
  have hji : j ≠ i := fun h => by have := hC.hi; rw [h] at hj; omega
  have low := TT_low1 (N := N) (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) (fun _ => ω - u i) ω η
    (by linarith [hC.hω]) (fun e _ => Or.inr rfl) (fun e he a b => cmL hC hu he a b) hC.hη v
  have hb : ∀ e ≤ N, ∃ j : Fin n, k ≤ j.val ∧ 3 / 2 ≤ |Function.update u i (-xx N e) j| := fun e _ => ⟨j, by omega, by rw [Function.update_of_ne hji]; exact hj'⟩
  have h1 : Γ * (v ⬝ᵥ v) ≤ ∑ e ∈ range (N + 1), ((F (Function.update u i (-xx N e)) *ᵥ ex (v ∘ Sum.inl) e) ⬝ᵥ (F (Function.update u i (-xx N e)) *ᵥ ex (v ∘ Sum.inl) e)
      + ((F (Function.update u i (-xx N e)))ᵀ *ᵥ ex (v ∘ Sum.inr) e) ⬝ᵥ ((F (Function.update u i (-xx N e)))ᵀ *ᵥ ex (v ∘ Sum.inr) e)) := by
    rw [nrm_v, mul_sum]
    refine sum_le_sum fun e he => ?_
    have he' : e ≤ N := by simpa [Nat.lt_succ_iff] using he
    rw [mul_add]
    exact add_le_add (hS.b1 _ (xQ hC hu he') (hb e he') _) (hS.b2 _ (xQ hC hu he') (hb e he') _)
  have h2 := mul_le_mul_of_nonneg_right hC.hs (nn v)
  linarith

lemma smF (hε : 0 < ε) (h1ω : 1 / ω ≤ 2 * ε) (hS : St n k ε Γ F E) (hC : Ct n k F i Γ ω η δ η0 q0 N) {u : Fin n → ℝ} (hu : u ∈ Q n)
    (h : ∀ j : Fin n, j.val < k + 1 → u j = 0) (j : Fin n) (hj : j.val < k + 1)
    (v : (κ × Fin (N + 1)) ⊕ (κ × Fin (N + 1)) → ℝ) :
    |(Fn N F i ω u *ᵥ v) ⬝ᵥ (Es N E i j *ᵥ v)| ≤ 2 * ε * (v ⬝ᵥ v + (Fn N F i ω u *ᵥ v) ⬝ᵥ (Fn N F i ω u *ᵥ v)) := by
  have hw : 0 < ω := by linarith [hC.hω]
  have ui : u i = 0 := h i (by have := hC.hi; omega)
  have e1 : Fn N F i ω u = TT N (fun e => F (Function.update u i (-xx N e))) (fun e => (F (Function.update u i (-xx N e)))ᵀ) ω (fun _ => ω) := by
    unfold Fn; rw [ui, sub_zero]
  have hz : ∀ e, ∀ j : Fin n, j.val < k → Function.update u i (-xx N e) j = 0 := fun e j hj => by
    rw [Function.update_of_ne (fun h => by have := hC.hi; rw [h] at hj; omega)]; exact h j (by omega)
  rw [e1]
  unfold Es
  split_ifs with hji
  · have hΓ : ω ^ 2 ≤ Γ := by nlinarith [hC.hΓ]
    have hx : ∀ e, e = 0 ∨ e = N → ∃ j : Fin n, k ≤ j.val ∧ 3 / 2 ≤ |Function.update u i (-xx N e) j| := fun e he => ⟨i, hC.hi.ge, by
      rw [Function.update_self, abs_neg]
      rcases he with he | he
      · rw [he, xx_zero]; norm_num
      · rw [he, xx_top hC.hN]; norm_num⟩
    exact smi (F := fun e => F (Function.update u i (-xx N e))) hw hC.hη hC.hs h1ω
      (fun a => (mul_le_mul_of_nonneg_right hΓ (nn a)).trans (hS.b1 _ (xQ hC hu (Nat.zero_le _)) (hx 0 (Or.inl rfl)) a))
      (fun a => (mul_le_mul_of_nonneg_right hΓ (nn a)).trans (hS.b2 _ (xQ hC hu le_rfl) (hx N (Or.inr rfl)) a))
      (fun e he a b => cmL hC hu he a b) v
  · have hjk : j.val < k := by
      have : j.val ≠ i.val := fun h' => hji (Fin.ext h')
      have := hC.hi; omega
    exact smj (F := fun e => F (Function.update u i (-xx N e))) hw.le hε.le hC.hη hC.hs
      (fun e he a => hS.s1 _ (xQ hC hu he) (hz e) j hjk a) (fun e he a => hS.s2 _ (xQ hC hu he) (hz e) j hjk a)
      (fun e he a b => cmL hC hu he a b) v

theorem step (hε : 0 < ε) (hS : St n k ε Γ F E) (i : Fin n) (hi : i.val = k) (hω : 5 ≤ ω) (h1ω : 1 / ω ≤ 2 * ε) (hΓ : 2 * ω * (ω + 4) + 2 ≤ Γ) :
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (F' : (Fin n → ℝ) → Matrix κ' κ' ℝ) (E' : Fin n → Matrix κ' κ' ℝ),
      St n (k + 1) (2 * ε) (Γ - 1) F' E' ∧ (Good n F' → Good n F) := by
  obtain ⟨η, δ, η0, q0, N, hC⟩ := consts (i := i) hS hi hω hΓ
  have JD := fun v w => J_dp (κ := κ) (N := N) v w
  have Est : ∀ j, ∀ v, (Es N E i j)ᵀ *ᵥ v = J (Es N (fun j => (E j)ᵀ) i j *ᵥ J v) := fun j v => by
    unfold Es; split_ifs
    · exact E2_J v
    · exact E1_J _ v
  refine ⟨_, inferInstance, inferInstance, Fn N F i ω, Es N E i, ?_, goodstep hS hC⟩
  exact
    { cont := TT_cont (fun e => hS.cont.comp (continuous_id.update i continuous_const)) (fun e => (hS.cont.comp (continuous_id.update i continuous_const)).matrix_transpose)
        (fun e => continuous_const.sub (continuous_apply i))
      inv := fun u hu h => unit_of_low hC.qp fun v => by
        have := low3 hS hC le_rfl zero_le_one hu h v
        rw [rr0] at this; exact this
      aff := fun j hj u => by
        by_cases hji : j = i
        · subst hji
          have k1 := TT_affr (N := N) (ω := ω) (fun e => F (Function.update u j (-xx N e))) (fun e => (F (Function.update u j (-xx N e)))ᵀ) (u j)
          unfold Fn Es
          rw [if_pos rfl, k1, Function.update_self, sub_zero]
          simp only [Function.update_idem]
        · have hjk : j.val < k := by
            have : j.val ≠ i.val := fun h' => hji (Fin.ext h')
            omega
          unfold Fn Es
          rw [if_neg hji, Function.update_of_ne (Ne.symm hji), ← TT_aff]
          have k1 : ∀ e, F (Function.update u i (-xx N e)) = F (Function.update (Function.update u j 0) i (-xx N e)) + u j • E j := fun e => by
            rw [hS.aff j hjk (Function.update u i (-xx N e)), Function.update_of_ne hji, Function.update_comm hji]
          simp only [k1]
      r1 := Es_r1 hi hS.r1 hS.r2
      r2 := Es_r2 hi hS.r1 hS.r2
      s1 := fun u hu h j hj v => smF hε h1ω hS hC hu h j hj v
      s2 := fun u hu h j hj v => by
        have := smF hε h1ω hS.tr hC.tr hu h j hj (J v)
        rw [Fn_tr, Est, JD, JD, ← JD v v]; exact this
      b1 := fun u hu h v => bigF hS hC hu h v
      b2 := fun u hu h v => by
        have := bigF hS.tr hC.tr hu h (J v)
        rw [Fn_tr, JD, ← JD v v]; exact this }
end
end Ov
end PartS3

section PartZ0
namespace Ov
open Matrix
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

lemma aff_sum {ε Γ : ℝ} {F : (Fin n → ℝ) → Matrix κ κ ℝ} {E : Fin n → Matrix κ κ ℝ} (hS : St n n ε Γ F E) (u : Fin n → ℝ) :
    F u = F 0 + ∑ j, u j • E j := by
  classical
  have h : ∀ s : Finset (Fin n), F u = F (fun j => if j ∈ s then 0 else u j) + ∑ j ∈ s, u j • E j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [ih, hS.aff i i.isLt, Finset.sum_insert hi, if_neg hi, ← add_assoc]
      congr 3
      funext j
      by_cases h : j = i
      · subst h; simp
      · rw [Function.update_of_ne h]; simp [h]
  have := h Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

/-- the extension of M + c y -/
lemma start (M : Matrix κ κ ℝ) (c : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (hu : ∀ a, a ⬝ᵥ a = 1 → IsUnit (M + c a).det) (ε Γ : ℝ) (hΓ : 1 ≤ Γ) :
    ∃ F : (Fin n → ℝ) → Matrix κ κ ℝ, St n 0 ε Γ F (fun _ => 0) ∧ ∀ a, a ⬝ᵥ a = 1 → M + c a = F a := by
  have hZ : IsCompact {a : Fin n → ℝ | a ⬝ᵥ a = 1} := (Qc n).of_isClosed_subset (isClosed_eq dp_cont continuous_const) fun a ha => S_Q ha
  have cM : Continuous fun a => M + c a := continuous_const.add (lin_cont c)
  obtain ⟨δ1, b1, b2, b3⟩ := lowb _ hZ _ cM hu
  obtain ⟨δ2, c1, c2, c3⟩ := lowb _ hZ (fun a => (M + c a)ᵀ) cM.matrix_transpose fun a ha => by rw [det_transpose]; exact hu a ha
  set δ := min δ1 δ2 with hδ
  have δp : 0 < δ := lt_min b1 c1
  have δ1' : δ ≤ 1 := (min_le_left _ _).trans b2
  let K := 2 * Γ / δ
  let ρ : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
  have cρ : Continuous ρ := Real.continuous_sqrt.comp dp_cont
  have hρ : ∀ x, ρ x * ρ x = x ⬝ᵥ x := fun x => Real.mul_self_sqrt (nn x)
  let s : (Fin n → ℝ) → ℝ := fun u => 1 + K * max 0 (ρ u - 1)
  have cs' : Continuous s := continuous_const.add (continuous_const.mul (continuous_const.max (cρ.sub continuous_const)))
  have Kp : 0 < K := by positivity
  have s1 : ∀ u, 1 ≤ s u := fun u => by
    have := mul_nonneg Kp.le (le_max_left 0 (ρ u - 1))
    show 1 ≤ 1 + K * max 0 (ρ u - 1); linarith
  let F : (Fin n → ℝ) → Matrix κ κ ℝ := fun u => s u • (max 1 (ρ u) • M + c u)
  have hF : ∀ u, 1 ≤ ρ u → F u = (s u * ρ u) • (M + c ((ρ u)⁻¹ • u)) := fun u h => by
    have h0 : ρ u ≠ 0 := by linarith
    simp only [F, max_eq_right h]
    rw [mul_smul, smul_add (ρ u), ← map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hS1 : ∀ u, 1 ≤ ρ u → ((ρ u)⁻¹ • u) ⬝ᵥ ((ρ u)⁻¹ • u) = 1 := fun u h => by
    have h0 : ρ u ≠ 0 := by linarith
    rw [smul_dotProduct, dotProduct_smul, ← hρ, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ h0, inv_mul_cancel₀ h0]
  have low : ∀ u, 1 ≤ ρ u → ∀ v, (s u ^ 2 * δ) * (v ⬝ᵥ v) ≤ (F u *ᵥ v) ⬝ᵥ (F u *ᵥ v) ∧ (s u ^ 2 * δ) * (v ⬝ᵥ v) ≤ ((F u)ᵀ *ᵥ v) ⬝ᵥ ((F u)ᵀ *ᵥ v) := by
    intro u h v
    have k1 : s u ^ 2 ≤ (s u * ρ u) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith [s1 u]) ?_ 2
      exact le_mul_of_one_le_right (by linarith [s1 u]) h
    have k2 := nn v
    have gen : ∀ A : Matrix κ κ ℝ, δ * (v ⬝ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) → (s u ^ 2 * δ) * (v ⬝ᵥ v) ≤ (((s u * ρ u) • A) *ᵥ v) ⬝ᵥ (((s u * ρ u) • A) *ᵥ v) := fun A hA => by
      rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, mul_assoc]
      exact mul_le_mul k1 hA (mul_nonneg δp.le k2) (sq_nonneg _)
    rw [hF u h, transpose_smul]
    exact ⟨gen _ ((mul_le_mul_of_nonneg_right (min_le_left _ _) k2).trans (b3 _ (hS1 u h) v)), gen _ ((mul_le_mul_of_nonneg_right (min_le_right _ _) k2).trans (c3 _ (hS1 u h) v))⟩
  have one_ρ : ∀ u : Fin n → ℝ, 1 ≤ u ⬝ᵥ u → 1 ≤ ρ u := fun u h => Real.one_le_sqrt.2 h
  have big : ∀ u : Fin n → ℝ, (∃ j : Fin n, 0 ≤ j.val ∧ 3 / 2 ≤ |u j|) → 1 ≤ ρ u ∧ Γ ≤ s u ^ 2 * δ := by
    rintro u ⟨j, -, hj⟩
    have h1 : |u j| ≤ ρ u := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, pow_two]
      exact Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
    refine ⟨by linarith, ?_⟩
    have h2 : Γ / δ ≤ s u := by
      have h3 : 1 / 2 ≤ max 0 (ρ u - 1) := le_trans (by linarith) (le_max_right _ _)
      have h4 := mul_le_mul_of_nonneg_left h3 Kp.le
      have h5 : K * (1 / 2) = Γ / δ := by simp only [K]; ring
      show Γ / δ ≤ 1 + K * max 0 (ρ u - 1); linarith
    have h6 : Γ ≤ s u * δ := by rwa [div_le_iff₀ δp] at h2
    calc Γ ≤ s u * δ := h6
      _ ≤ s u * (s u * δ) := by
        have : 0 ≤ s u * δ := by linarith
        exact (le_mul_of_one_le_left this (s1 u)).trans (le_of_eq (by ring))
      _ = _ := by ring
  refine ⟨F, ?_, fun a ha => ?_⟩
  · exact
      { cont := cs'.smul (((continuous_const.max cρ).smul continuous_const).add (lin_cont c))
        inv := fun u _ h => unit_of_low (mul_pos (pow_pos (by linarith [s1 u]) 2) δp) fun v => (low u (one_ρ u h) v).1
        aff := fun j hj => absurd hj (Nat.not_lt_zero _)
        r1 := fun i j hi => absurd hi (Nat.not_lt_zero _)
        r2 := fun i j hi => absurd hi (Nat.not_lt_zero _)
        s1 := fun u _ _ j hj => absurd hj (Nat.not_lt_zero _)
        s2 := fun u _ _ j hj => absurd hj (Nat.not_lt_zero _)
        b1 := fun u _ h v => (mul_le_mul_of_nonneg_right (big u h).2 (nn v)).trans (low u (big u h).1 v).1
        b2 := fun u _ h v => (mul_le_mul_of_nonneg_right (big u h).2 (nn v)).trans (low u (big u h).1 v).2 }
  · have h1 : ρ a = 1 := by simp [ρ, ha]
    simp [F, s, h1]
end
end Ov
end PartZ0

section PartZ1
namespace Ov
open Matrix
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem good_all (y0 : Fin n → ℝ) (hy0 : y0 ⬝ᵥ y0 = 1) (M : Matrix κ κ ℝ) (c : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ)
    (hu : ∀ a, a ⬝ᵥ a = 1 → IsUnit (M + c a).det) : Good n fun a => M + c a := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set εf : ℝ := 1 / (16 * (n + 1)) with hεf
  have fp : 0 < εf := by positivity
  set ε0 : ℝ := εf / 2 ^ n with hε0
  have ep : 0 < ε0 := by positivity
  set ω : ℝ := max 5 (1 / ε0) with hω
  have w5 : 5 ≤ ω := le_max_left _ _
  have w1 : 1 / ω ≤ ε0 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / ε0 ≤ ω := le_max_right _ _
    rw [div_le_iff₀ ep] at h1; linarith
  set Γ : ℝ := 2 * ω * (ω + 4) + 2 with hΓ
  have Γ1 : 1 ≤ Γ := by
    have : 0 ≤ 2 * ω * (ω + 4) := by positivity
    linarith
  obtain ⟨F, hF, eF⟩ := start M c hu ε0 (Γ + n) (by have : (0 : ℝ) ≤ n := by positivity
                                                    linarith)
  refine good_congr eF ?_
  have chain : ∀ k ≤ n, ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (F' : (Fin n → ℝ) → Matrix κ' κ' ℝ) (E' : Fin n → Matrix κ' κ' ℝ),
      St n k (2 ^ k * ε0) (Γ + (n - k)) F' E' ∧ (Good n F' → Good n F) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨κ, _, _, F, _, by simpa using hF, id⟩
    | succ k ih =>
      intro hk
      obtain ⟨κ1, _, _, F1, E1', h1, h2⟩ := ih (by omega)
      have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have p2 : ε0 ≤ 2 ^ k * ε0 := le_mul_of_one_le_left ep.le p1
      have p3 : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      obtain ⟨κ2, i1, i2, F2, E2', h3, h4⟩ := step (by positivity) h1 ⟨k, by omega⟩ rfl w5 (by linarith) (by linarith)
      refine ⟨κ2, i1, i2, F2, E2', ?_, fun h => h2 (h4 h)⟩
      have e1 : (2 : ℝ) ^ (k + 1) * ε0 = 2 * (2 ^ k * ε0) := by ring
      have e2 : Γ + ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) = Γ + (n - k) - 1 := by push_cast; ring
      rw [e1, e2]; exact h3
  obtain ⟨κ1, _, _, F1, E, h1, h2⟩ := chain n le_rfl
  refine h2 ?_
  have e1 : (2 : ℝ) ^ n * ε0 = εf := by rw [hε0]; field_simp
  rw [e1] at h1
  have e2 : F1 = fun y => F1 0 + ∑ j, y j • E j := by funext y; exact aff_sum h1 y
  have h0 : (0 : Fin n → ℝ) ∈ Q n := fun j _ => ⟨by norm_num, by norm_num⟩
  rw [e2]
  exact almost y0 hy0 (F1 0) E (fun i j => h1.r1 i j i.isLt j.isLt) (fun i j => h1.r2 i j i.isLt j.isLt) εf fp
    (by rw [hεf]; field_simp; norm_num) (fun j v => h1.s1 0 h0 (fun _ _ => rfl) j j.isLt v) (fun j v => h1.s2 0 h0 (fun _ _ => rfl) j j.isLt v)

theorem final (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hu : ∀ a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}, IsUnit (M + c a.val).det) :
      ∃ (d t : ℕ) (e : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
        (W : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} → Matrix ((ι ⊕ Fin d) ⊕ Fin t) ((ι ⊕ Fin d) ⊕ Fin t) ℝ),
        (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
        Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
        ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
          W x = fromBlocks (fromBlocks (M + c a.val) 0 0 (e a.val)) 0 0 1 := by
  obtain ⟨δ, τ, _, _, _, _, e, W, he, cW, uW, hW⟩ := good_all (n := m + 1) (Pi.single 0 1) (by simp) M c fun a ha => hu ⟨a, ha⟩
  let σ : Fin (Fintype.card δ) ≃ δ := (Fintype.equivFin δ).symm
  let ν : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let e' : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (Fintype.card δ)) (Fin (Fintype.card δ)) ℝ :=
    { toFun := fun y => (e y).submatrix σ σ
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a b => by rw [map_smul]; rfl }
  have he' : ∀ y, e' y = (e y).submatrix σ σ := fun y => rfl
  let s : (ι ⊕ Fin (Fintype.card δ)) ⊕ Fin (Fintype.card τ) ≃ (ι ⊕ δ) ⊕ τ := ((Equiv.refl ι).sumCongr σ).sumCongr ν
  refine ⟨Fintype.card δ, Fintype.card τ, e', fun x => (W x.val).submatrix s s, fun a => ?_, ?_, fun x => ?_, fun a x hx => ?_⟩
  · have h1 : ((a ⬝ᵥ a) • (1 : Matrix δ δ ℝ)).submatrix σ σ = (a ⬝ᵥ a) • 1 := by
      rw [submatrix_smul]; simp
    rw [he', transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, (he a).1, (he a).2, h1]
    exact ⟨rfl, rfl⟩
  · exact (cW.comp continuous_subtype_val).matrix_submatrix s s
  · rw [det_submatrix_equiv_self]; exact uW _
  · beta_reduce
    rw [hx, hW a.val a.2, he']
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [s, one_apply]
end
end Ov
end PartZ1


end Lat

open Matrix
open scoped BigOperators ContinuousMap

theorem uni : HU := by
  refine Lin.main ?_ ?_
  · intro ι _ _ M c S B _ hu
    exact Lat.Ov.final 0 ι M c hu
  · intro m _ ι _ _ M c S B _ hu
    exact Lat.Ov.final m ι M c hu

theorem fin (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
    (w : C({a : Fin (n + 1) → ℝ // dotProduct a a = 1}, Matrix κ κ ℝ)) (hw : ∀ a, IsUnit (w a).det) :
      ∃ (m t : ℕ) (l : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
        (W : C({x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}, Matrix (κ ⊕ (Fin m ⊕ Fin t)) (κ ⊕ (Fin m ⊕ Fin t)) ℝ)),
        (∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) ∧
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}),
          x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (l a.val) 0 0 1) := by
  let σ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨d, t, c, W, hc, hW, hb⟩ := uni n (Fintype.card κ)
    ⟨fun a => (w a).submatrix σ.symm σ.symm, w.continuous.matrix_submatrix _ _⟩
    (fun a => by
      change IsUnit ((w a).submatrix σ.symm σ.symm).det
      rw [det_submatrix_equiv_self]; exact hw a)
  let s : κ ⊕ (Fin d ⊕ Fin t) ≃ (Fin (Fintype.card κ) ⊕ Fin d) ⊕ Fin t :=
    (Equiv.sumAssoc κ (Fin d) (Fin t)).symm.trans ((σ.sumCongr (Equiv.refl _)).sumCongr (Equiv.refl _))
  refine ⟨d, t, c, ⟨fun x => (W x).submatrix s s, W.continuous.matrix_submatrix _ _⟩, hc, fun x => ?_, fun a x hx => ?_⟩
  · change IsUnit ((W x).submatrix s s).det
    rw [det_submatrix_equiv_self]; exact hW x
  · change (W x).submatrix s s = _
    rw [hb a x hx]
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [s, one_apply]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.Dbl
open Matrix
open scoped BigOperators ContinuousMap Kronecker

namespace Cx
lemma factor {α : Type} [Fintype α] [DecidableEq α] (e : Matrix α α ℂ) (he : e * e = e) :
    ∃ (n : ℕ) (u : Matrix α (Fin n) ℂ) (v : Matrix (Fin n) α ℂ), u * v = e ∧ v * u = 1 := by
  let f := toLin' e
  have hf : ∀ x, f (f x) = f x := fun x => by
    change toLin' e (toLin' e x) = toLin' e x
    rw [← LinearMap.comp_apply, ← toLin'_mul, he]
  let W := LinearMap.range f
  let φ : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
  refine ⟨_, LinearMap.toMatrix' (W.subtype ∘ₗ φ.symm.toLinearMap),
    LinearMap.toMatrix' (φ.toLinearMap ∘ₗ f.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (W.subtype ∘ₗ φ.symm.toLinearMap) ∘ₗ φ.toLinearMap ∘ₗ f.rangeRestrict = f := by
      ext x
      simp
    rw [this]
    exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have h : f.rangeRestrict (φ.symm x : W) = φ.symm x := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (φ.symm x).property
      change f (φ.symm x : W) = _
      rw [← hy, hf]
    simp [h]

lemma tr_blk {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    trace (fromBlocks A 0 0 B) = trace A + trace B := by
  simp [trace, Fintype.sum_sum_type]

/-- Clifford relations for a finite family of matrices. -/
def Cl {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Prop :=
  (∀ i, g i * g i = 1) ∧ ∀ i j, i ≠ j → g i * g j = -(g j * g i)

/-- Index type of the standard Clifford module. -/
def DT : ℕ → Type
  | 0 => Unit
  | N + 1 => DT N ⊕ DT N

def dtF : ∀ N, Fintype (DT N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeSum _ _ (dtF N) (dtF N)

def dtD : ∀ N, DecidableEq (DT N)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | N + 1 => @instDecidableEqSum _ _ (dtD N) (dtD N)

instance (N : ℕ) : Fintype (DT N) := dtF N
instance (N : ℕ) : DecidableEq (DT N) := dtD N

/-- The standard Clifford module. -/
def dl : ∀ N, Fin (2 * N + 1) → Matrix (DT N) (DT N) ℂ
  | 0 => fun _ => 1
  | N + 1 => Fin.cons (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
      (Fin.cons (fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
        (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)))

lemma col_act {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (g : Matrix ν ν ℂ)
    (A B : Matrix ν μ ℂ) (z : ℂ) (p q r s : Matrix μ μ ℂ) (h1 : g * A = z • (A * p + B * r))
    (h2 : g * B = z • (A * q + B * s)) :
    g * fromCols A B = z • (fromCols A B * fromBlocks p q r s) := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, h1, h2]
  ext x (y | y) <;> simp [mul_add]

/-- Every Clifford family is a sum of copies of the standard one and its opposite. -/
lemma classify : ∀ (N : ℕ) {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ),
    Cl g → ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (ε : K → ℂ)
      (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ),
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ (∀ k l, v k * u l = if k = l then 1 else 0) ∧
      ∑ k, u k * v k = 1 ∧ ∀ i k, g i * u k = ε k • (u k * dl N i) := by
  intro N
  induction N with
  | zero =>
    intro ν _ _ g hg
    have : Unique (DT 0) := inferInstanceAs (Unique Unit)
    have h0 := hg.1 0
    have i1 : ((1 / 2 : ℂ) • (1 + g 0)) * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h0, one_mul, one_mul, mul_one]; module
    have i2 : ((1 / 2 : ℂ) • (1 - g 0)) * ((1 / 2 : ℂ) • (1 - g 0)) = (1 / 2 : ℂ) • (1 - g 0) := by
      rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h0, one_mul, one_mul, mul_one]; module
    obtain ⟨a, U, V, UV, VU⟩ := factor _ i1
    obtain ⟨b, U', V', UV', VU'⟩ := factor _ i2
    have gU : g 0 * U = U := by
      have : U = (1 / 2 : ℂ) • (1 + g 0) * U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
        rw [mul_smul_comm, mul_add, h0, mul_one, add_comm]
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, ← this]
    have gU' : g 0 * U' = -U' := by
      have : U' = (1 / 2 : ℂ) • (1 - g 0) * U' := by rw [← UV', Matrix.mul_assoc, VU', Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 - g 0)) = -((1 / 2 : ℂ) • (1 - g 0)) := by
        rw [mul_smul_comm, mul_sub, h0, mul_one]; module
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, Matrix.neg_mul, ← this]
    have c1 : V * U' = 0 := by
      have h : V * (g 0 * U') = V * U' := by
        have : V * g 0 = V := by
          have : V = V * ((1 / 2 : ℂ) • (1 + g 0)) := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 + g 0)) * g 0 = (1 / 2 : ℂ) • (1 + g 0) := by
            rw [smul_mul_assoc, add_mul, h0, one_mul, add_comm]
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, ← this]
        rw [← Matrix.mul_assoc, this]
      rw [gU', Matrix.mul_neg] at h
      have h2 : (2 : ℂ) • (V * U') = 0 := by rw [two_smul]; nth_rw 1 [← h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have c2 : V' * U = 0 := by
      have h : V' * (g 0 * U) = -(V' * U) := by
        have : V' * g 0 = -V' := by
          have : V' = V' * ((1 / 2 : ℂ) • (1 - g 0)) := by rw [← UV', ← Matrix.mul_assoc, VU', Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 - g 0)) * g 0 = -((1 / 2 : ℂ) • (1 - g 0)) := by
            rw [smul_mul_assoc, sub_mul, h0, one_mul]; module
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← this]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul]
      rw [gU] at h
      have h2 : (2 : ℂ) • (V' * U) = 0 := by rw [two_smul]; nth_rw 1 [h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    refine ⟨Fin a ⊕ Fin b, inferInstance, inferInstance, Sum.elim (fun _ => 1) (fun _ => -1),
      Sum.elim (fun k => U.submatrix id fun _ => k) (fun k => U'.submatrix id fun _ => k),
      Sum.elim (fun k => V.submatrix (fun _ => k) id) (fun k => V'.submatrix (fun _ => k) id), ?_, ?_, ?_, ?_⟩
    · rintro (k | k) <;> simp
    · rintro (k | k) (l | l)
      · ext i j
        have := congrFun (congrFun VU k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
      · ext i j
        have := congrFun (congrFun c1 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U' x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun c2 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun VU' k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U' x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
    · have h : U * V + U' * V' = 1 := by rw [UV, UV']; module
      rw [← h, Fintype.sum_sum_type]
      refine congrArg₂ _ ?_ ?_
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
    · intro i k
      obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp at this ⊢)
      have hd : dl 0 0 = 1 := rfl
      rw [hd, Matrix.mul_one]
      rcases k with k | k
      · ext x j
        have := congrFun (congrFun gU x) k
        simpa [Matrix.mul_apply] using this
      · ext x j
        have := congrFun (congrFun gU' x) k
        simpa [Matrix.mul_apply] using this
  | succ N ih =>
    intro ν _ _ g hg
    let a : Matrix ν ν ℂ := g 0
    let b : Matrix ν ν ℂ := g 1
    let r : Fin (2 * N + 1) → Matrix ν ν ℂ := fun i => g i.succ.succ
    have aa : a * a = 1 := hg.1 0
    have bb : b * b = 1 := hg.1 1
    have ab : a * b = -(b * a) := hg.2 0 1 (by simp [Fin.ext_iff])
    have ar : ∀ i, a * r i = -(r i * a) := fun i => hg.2 0 _ (Fin.succ_ne_zero _).symm
    have br : ∀ i, b * r i = -(r i * b) := fun i => hg.2 1 _ (by
      intro h; have := congrArg Fin.val h; simp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    have rr : Cl r := ⟨fun i => hg.1 _, fun i j h => hg.2 _ _ (by
      intro h'; exact h (Fin.succ_injective _ (Fin.succ_injective _ h')))⟩
    let J : Matrix ν ν ℂ := Complex.I • (a * b)
    have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have JJ : J * J = 1 := by
      simp only [J, smul_mul_smul_comm, I2]
      have : a * b * (a * b) = -1 := by
        calc a * b * (a * b) = a * (b * a) * b := by simp only [Matrix.mul_assoc]
          _ = -(a * a * (b * b)) := by
            have : b * a = -(a * b) := by rw [ab, neg_neg]
            rw [this]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
          _ = -1 := by rw [aa, bb, Matrix.one_mul]
      rw [this]; module
    have aJ : a * J = Complex.I • b := by
      simp only [J, mul_smul_comm, ← Matrix.mul_assoc, aa, Matrix.one_mul]
    have Ja : J * a = -(Complex.I • b) := by
      simp only [J, smul_mul_assoc, ab, Matrix.neg_mul, Matrix.mul_assoc, aa, Matrix.mul_one, smul_neg]
    have rJ : ∀ i, r i * J = J * r i := by
      intro i
      simp only [J, smul_mul_assoc, mul_smul_comm]
      congr 1
      calc r i * (a * b) = (r i * a) * b := by rw [Matrix.mul_assoc]
        _ = -(a * (r i * b)) := by rw [← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc]
        _ = a * b * r i := by rw [← neg_neg (r i * b), ← br, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    let E : Matrix ν ν ℂ := (1 / 2 : ℂ) • (1 + J)
    have EE : E * E = E := by
      simp only [E]
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, JJ, one_mul, one_mul, mul_one]; module
    have rE : ∀ i, r i * E = E * r i := by
      intro i; simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, rJ, mul_one, one_mul]
    have JE : J * E = E := by
      simp only [E, mul_smul_comm, mul_add, JJ, mul_one, add_comm]
    have aE : a * E * a = 1 - E := by
      simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, aJ, aa]
      have : b * a = -(a * b) := by rw [ab, neg_neg]
      rw [this]; simp only [J]; module
    have EaE : E * a * E = 0 := by
      have h1 : a * (E * a * E) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aE, sub_mul, one_mul, EE, sub_self]
      have h2 : a * (a * (E * a * E)) = E * a * E := by rw [← Matrix.mul_assoc, aa, Matrix.one_mul]
      rw [← h2, h1, Matrix.mul_zero]
    obtain ⟨m, U, V, UV, VU⟩ := factor E EE
    have EU : E * U = U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
    have VE : V * E = V := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
    have JU : J * U = U := by rw [← EU, ← Matrix.mul_assoc, JE]
    have UVr : ∀ i, U * (V * r i * U) = r i * U := by
      intro i
      calc U * (V * r i * U) = U * V * r i * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [UV, ← rE, Matrix.mul_assoc, EU]
    have VaU : V * a * U = 0 := by
      calc V * a * U = V * E * a * (E * U) := by rw [VE, EU]
        _ = V * (E * a * E) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [EaE, Matrix.mul_zero, Matrix.zero_mul]
    have rho : Cl fun i => V * r i * U := by
      have key : ∀ i j, V * r i * U * (V * r j * U) = V * (r i * r j) * U := by
        intro i j
        rw [Matrix.mul_assoc (V * r i), UVr]; simp only [Matrix.mul_assoc]
      refine ⟨fun i => ?_, fun i j h => ?_⟩
      · beta_reduce; rw [key, rr.1, Matrix.mul_one, VU]
      · beta_reduce; rw [key, key, rr.2 i j h, Matrix.mul_neg, Matrix.neg_mul]
    obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := ih _ rho
    have ee : ∀ k, ε k * ε k = 1 := by intro k; rcases hε k with h | h <;> rw [h] <;> norm_num
    refine ⟨K, inferInstance, inferInstance, ε,
      fun k => (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ),
      fun k => (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ), hε, ?_, ?_, ?_⟩
    · intro k l
      have z1 : v k * V * (U * u l) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, VU, Matrix.one_mul, vu]
      have z2 : v k * V * (a * (U * u l)) = 0 := by
        calc _ = v k * (V * a * U) * u l := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [VaU, Matrix.mul_zero, Matrix.zero_mul]
      have z3 : v k * V * a * (U * u l) = 0 := by rw [Matrix.mul_assoc, z2]
      have z4 : v k * V * a * (a * (U * u l)) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, aa, Matrix.one_mul, z1]
      refine (fromRows_mul_fromCols _ _ _ _).trans ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, z1, z2, z3, z4, smul_zero, smul_smul]
      by_cases h : k = l
      · subst h; simp only [if_true, ee, one_smul]; exact fromBlocks_one
      · simp only [h, if_false, smul_zero]; exact fromBlocks_zero
    · have hs : ∑ k, U * u k * (v k * V) = E := by
        have : ∀ k, U * u k * (v k * V) = U * (u k * v k) * V := fun k => by simp only [Matrix.mul_assoc]
        simp only [this]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, uv, Matrix.mul_one, UV]
      have h1 : ∀ k, (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ) *
          (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ) =
          U * u k * (v k * V) + a * (U * u k * (v k * V)) * a := by
        intro k
        refine (fromCols_mul_fromRows _ _ _ _).trans ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ee, one_smul, Matrix.mul_assoc]
      refine (Finset.sum_congr rfl fun k _ => h1 k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, aE]; abel
    · intro i k
      have bA : ∀ A : Matrix ν (DT N) ℂ, J * A = A → b * A = -(Complex.I • (a * A)) ∧
          b * (a * A) = Complex.I • A := by
        intro A hA
        have e1 : a * A = Complex.I • (b * A) := by
          conv_lhs => rw [← hA, ← Matrix.mul_assoc, aJ, Matrix.smul_mul]
        have e2 : b * A = -(Complex.I • (a * A)) := by rw [e1, smul_smul, I2]; module
        refine ⟨e2, ?_⟩
        have : b * a = -(a * b) := by rw [ab, neg_neg]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.mul_assoc, e2, Matrix.mul_neg, neg_neg,
          Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      have JA : J * (U * u k) = U * u k := by rw [← Matrix.mul_assoc, JU]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · refine col_act a _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, Matrix.mul_one, zero_add, smul_smul, ee, one_smul]
        · rw [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      · refine col_act b _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, zero_add, (bA _ JA).1, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_neg,
            smul_comm, smul_smul (ε k), ee, one_smul]
        · rw [Matrix.mul_zero, add_zero, Matrix.mul_smul, (bA _ JA).2, Matrix.mul_smul, Matrix.mul_one]
      · have h1 : r i * (U * u k) = ε k • (U * u k * dl N i) := by
          rw [← Matrix.mul_assoc, ← UVr, Matrix.mul_assoc, hu, Matrix.mul_smul, Matrix.mul_assoc]
        have h2 : r i * (a * (U * u k)) = -(ε k • (a * (U * u k) * dl N i)) := by
          rw [← Matrix.mul_assoc, ← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_smul,
            Matrix.mul_assoc a]
        refine col_act (r i) _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, add_zero, h1]
        · rw [Matrix.mul_zero, zero_add, Matrix.mul_smul, h2, Matrix.mul_neg, Matrix.smul_mul]

/-- The volume element. -/
def vol {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (List.ofFn g).prod

lemma vol_int {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (z : ℂ) (u : Matrix ν μ ℂ) :
    ∀ (m : ℕ) (g : Fin m → Matrix ν ν ℂ) (d : Fin m → Matrix μ μ ℂ),
    (∀ i, g i * u = z • (u * d i)) → vol g * u = z ^ m • (u * vol d) := by
  intro m
  induction m with
  | zero => intro g d _; simp [vol]
  | succ m ih =>
    intro g d h
    have h1 := ih (fun i => g i.succ) (fun i => d i.succ) fun i => h _
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul, pow_succ,
      Matrix.mul_assoc]

lemma vol_diag {μ : Type} [Fintype μ] [DecidableEq μ] : ∀ (m : ℕ) (d : Fin m → Matrix μ μ ℂ),
    vol (fun i => (fromBlocks (d i) 0 0 (-(d i)) : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ)) =
      fromBlocks (vol d) 0 0 ((-1 : ℂ) ^ m • vol d) := by
  intro m
  induction m with
  | zero => intro d; simp [vol, fromBlocks_one]
  | succ m ih =>
    intro d
    have h1 := ih (fun i => d i.succ)
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [h1, fromBlocks_multiply]
    simp [pow_succ]

lemma tau_ne : ∀ N : ℕ, trace (vol (dl N)) ≠ 0 := by
  intro N
  induction N with
  | zero =>
    have : trace (1 : Matrix Unit Unit ℂ) = 1 := by simp
    have h : vol (dl 0) = (1 : Matrix Unit Unit ℂ) := by simp [vol, dl]; rfl
    rw [h]
    intro h2
    exact one_ne_zero (this.symm.trans h2)
  | succ N ih =>
    have h : vol (dl (N + 1)) = (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        ((fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        vol (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ))) := by
      change (List.ofFn (n := 2 * N + 1 + 1 + 1) _).prod = _
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      rfl
    rw [h, vol_diag, fromBlocks_multiply, fromBlocks_multiply]
    intro h2
    have h4 : (-1 : ℂ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [h4, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, one_smul, smul_neg] at h2
    have h3 := (tr_blk _ _).symm.trans h2
    simp only [trace_neg, trace_smul, smul_eq_mul] at h3
    apply ih
    have h5 : (-2 * Complex.I) * trace (vol (dl N)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left (by simp)

lemma tr_class {N : ℕ} {ν K : Type} [Fintype ν] [DecidableEq ν] [Fintype K] [DecidableEq K]
    (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (ε : K → ℂ)
    (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (vu : ∀ k l, v k * u l = if k = l then 1 else 0) (uv : ∑ k, u k * v k = 1)
    (hu : ∀ i k, g i * u k = ε k • (u k * dl N i)) :
    trace (vol g) = (∑ k, ε k) * trace (vol (dl N)) := by
  have h1 : vol g = ∑ k, ε k • (u k * vol (dl N) * v k) := by
    rw [← Matrix.mul_one (vol g), ← uv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, vol_int (ε k) (u k) _ g (dl N) fun i => hu i k, Matrix.smul_mul]
    congr 1
    rcases hε k with h | h <;> rw [h]
    · simp
    · rw [pow_succ, pow_mul]; norm_num
  rw [h1, trace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_smul, trace_mul_comm, ← Matrix.mul_assoc, vu, if_pos rfl, Matrix.one_mul, smul_eq_mul]

lemma dt_card (N : ℕ) : 0 < Fintype.card (DT N) := by
  induction N with
  | zero => exact Fintype.card_pos_iff.2 ⟨()⟩
  | succ N ih =>
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 ih
    exact Fintype.card_pos_iff.2 ⟨Sum.inl x⟩

/-- Two Clifford families of the same size with the same trace of the volume element are conjugate. -/
lemma conj {N : ℕ} {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (g' : Fin (2 * N + 1) → Matrix μ μ ℂ) (hg : Cl g) (hg' : Cl g')
    (hc : Fintype.card ν = Fintype.card μ) (ht : trace (vol g) = trace (vol g')) :
    ∃ (P : Matrix ν μ ℂ) (Q : Matrix μ ν ℂ), P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, g i * P = P * g' i := by
  classical
  obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := classify N g hg
  obtain ⟨K', _, _, ε', u', v', hε', vu', uv', hu'⟩ := classify N g' hg'
  have t1 := tr_class g ε u v hε vu uv hu
  have t2 := tr_class g' ε' u' v' hε' vu' uv' hu'
  have s1 : ∑ k, ε k = ∑ k, ε' k := by
    rw [t1, t2] at ht
    exact mul_right_cancel₀ (tau_ne N) ht
  have card1 : ∀ {ν K : Type} [Fintype ν] [DecidableEq ν] [Fintype K] [DecidableEq K] (u : K → Matrix ν (DT N) ℂ)
      (v : K → Matrix (DT N) ν ℂ), (∀ k l, v k * u l = if k = l then 1 else 0) → ∑ k, u k * v k = 1 →
      (Fintype.card ν : ℂ) = Fintype.card K * Fintype.card (DT N) := by
    intro ν K _ _ _ _ u v h1 h2
    have h3 : trace (∑ k, u k * v k) = Fintype.card ν := by rw [h2, trace_one]
    rw [← h3, trace_sum]
    have h4 : ∀ k, trace (u k * v k) = Fintype.card (DT N) := fun k => by rw [trace_mul_comm, h1, if_pos rfl, trace_one]
    rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c1 : (Fintype.card K : ℂ) = Fintype.card K' := by
    have h1 := card1 u v vu uv
    have h2 := card1 u' v' vu' uv'
    rw [hc, h2] at h1
    exact (mul_right_cancel₀ (Nat.cast_ne_zero.2 (dt_card N).ne') h1).symm
  have cnt : ∀ {K : Type} [Fintype K] [DecidableEq K] (ε : K → ℂ), (∀ k, ε k = 1 ∨ ε k = -1) →
      2 * (Fintype.card {k // ε k = 1} : ℂ) = ∑ k, ε k + Fintype.card K := by
    intro K _ _ ε h
    have h1 : ∀ k, ε k = 2 * (if ε k = 1 then 1 else 0) - 1 := by
      intro k; rcases h k with h | h
      · rw [h, if_pos rfl]; norm_num
      · rw [h, if_neg (by norm_num)]; norm_num
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Fintype.card_subtype, Finset.sum_const, Finset.card_univ]
    simp
  have c2 : Fintype.card {k // ε k = 1} = Fintype.card {k // ε' k = 1} := by
    have h1 := cnt ε hε
    have h2 := cnt ε' hε'
    rw [s1, c1, ← h2] at h1
    exact_mod_cast mul_left_cancel₀ two_ne_zero h1
  have c3 : Fintype.card {k // ¬ ε k = 1} = Fintype.card {k // ¬ ε' k = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c2, (by exact_mod_cast c1 : Fintype.card K = Fintype.card K')]
  let e1 := Fintype.equivOfCardEq c2
  let e2 := Fintype.equivOfCardEq c3
  let σ : K ≃ K' := (Equiv.sumCompl fun k => ε k = 1).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl fun k => ε' k = 1))
  have hσ : ∀ k, ε' (σ k) = ε k := by
    intro k
    obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun k => ε k = 1).surjective k
    rcases x with x | x
    · have : σ ((Equiv.sumCompl fun k => ε k = 1) (Sum.inl x)) = (e1 x).val := by simp [σ]
      rw [this, (e1 x).property]; exact x.property.symm
    · have : σ ((Equiv.sumCompl fun k => ε k = 1) (Sum.inr x)) = (e2 x).val := by simp [σ]
      rw [this, (hε' _).resolve_left (e2 x).property]; exact ((hε _).resolve_left x.property).symm
  have hv' : ∀ i l, v' l * g' i = ε' l • (dl N i * v' l) := by
    intro i l
    calc v' l * g' i = v' l * g' i * ∑ k, u' k * v' k := by rw [uv', Matrix.mul_one]
      _ = ∑ k, ε' k • (v' l * u' k * dl N i * v' k) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_assoc (v' l), ← Matrix.mul_assoc (g' i), hu', Matrix.smul_mul, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l), vu', if_pos rfl, Matrix.one_mul]
        intro k _ hk
        rw [vu', if_neg hk.symm, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  refine ⟨∑ k, u k * v' (σ k), ∑ k, u' (σ k) * v k, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.sum_mul, ← uv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v' _), vu', if_pos rfl, Matrix.one_mul]
    · intro l _ hl
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v' _), vu', if_neg (fun h => hl (σ.injective h).symm), Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.sum_mul, ← uv', ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v _), vu, if_pos rfl, Matrix.one_mul]
    · intro l _ hl
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v _), vu, if_neg (fun h => hl h.symm), Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, hu, Matrix.mul_assoc (u k), hv', hσ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
end Cx

/-- Real families that are conjugate over the complex numbers are conjugate over the reals. -/
lemma real_conj {M : ℕ} {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    (g : Fin M → Matrix ν ν ℝ) (g' : Fin M → Matrix μ μ ℝ) (hc : Fintype.card ν = Fintype.card μ)
    (P : Matrix ν μ ℂ) (Q : Matrix μ ν ℂ) (h1 : P * Q = 1)
    (hg : ∀ i, (g i).map (fun x : ℝ => (x : ℂ)) * P = P * (g' i).map (fun x : ℝ => (x : ℂ))) :
    ∃ (A : Matrix ν μ ℝ) (B : Matrix μ ν ℝ), A * B = 1 ∧ B * A = 1 ∧ ∀ i, g i * A = A * g' i := by
  let e := Fintype.equivOfCardEq hc
  let X : Matrix ν μ ℝ := P.map Complex.re
  let Y : Matrix ν μ ℝ := P.map Complex.im
  have hX : ∀ i, g i * X = X * g' i := by
    intro i; ext a b
    have := congrArg Complex.re (congrFun (congrFun (hg i) a) b)
    simpa [Matrix.mul_apply, Complex.re_sum, X] using this
  have hY : ∀ i, g i * Y = Y * g' i := by
    intro i; ext a b
    have := congrArg Complex.im (congrFun (congrFun (hg i) a) b)
    simpa [Matrix.mul_apply, Complex.im_sum, Y] using this
  let Z : Matrix ν ν (Polynomial ℝ) := Matrix.of fun a b => Polynomial.C (X a (e b)) + Polynomial.X * Polynomial.C (Y a (e b))
  have ev : ∀ t : ℝ, Z.det.eval t = ((X + t • Y).submatrix id e).det := by
    intro t
    have := RingHom.map_det (Polynomial.evalRingHom t) Z
    refine this.trans (congrArg _ ?_)
    ext a b; simp only [Z, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id, Polynomial.eval_add, Polynomial.eval_mul]
  have h2 : Polynomial.aeval Complex.I Z.det = (P.submatrix id e).det := by
    have := RingHom.map_det (Polynomial.aeval (R := ℝ) Complex.I).toRingHom Z
    refine this.trans (congrArg _ ?_)
    ext a b
    have : (((P a (e b)).re : ℝ) : ℂ) + Complex.I * (((P a (e b)).im : ℝ) : ℂ) = P a (e b) := by
      rw [mul_comm]; exact Complex.re_add_im _
    simpa [Z, X, Y] using this
  have h3 : (P.submatrix id e).det ≠ 0 := by
    have : P.submatrix id e * Q.submatrix e id = 1 := by rw [submatrix_mul_equiv, h1, submatrix_id_id]
    exact ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ this)).ne_zero
  have h4 : ∃ t : ℝ, Z.det.eval t ≠ 0 := by
    by_contra h
    have h5 : Z.det = 0 := Polynomial.funext fun t => by
      by_contra h6; exact h ⟨t, by simpa using h6⟩
    rw [h5, map_zero] at h2
    exact h3 h2.symm
  obtain ⟨t, ht⟩ := h4
  rw [ev] at ht
  let A := X + t • Y
  let A' := A.submatrix id e
  have hA : A = A'.submatrix id e.symm := by ext a b; simp [A']
  have h5 : A * (A'⁻¹).submatrix e.symm id = 1 := by
    rw [hA, submatrix_mul_equiv, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht), submatrix_id_id]
  refine ⟨A, (A'⁻¹).submatrix e.symm id, h5, (mul_eq_one_comm_of_equiv e).1 h5, fun i => ?_⟩
  change g i * (X + t • Y) = (X + t • Y) * g' i
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hX, hY]


section
variable {d : ℕ}
variable {m : ℕ} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} (hs : ∀ i < m, (J i)ᵀ = -J i) (hq : ∀ i < m, J i * J i = -1)
  (ha : ∀ i < m, ∀ j < m, i ≠ j → J i * J j = -(J j * J i))

noncomputable def P (J : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | k + 1 => P J k * J k

include ha in
lemma P_hi (k : ℕ) (hk : k ≤ m) (j : ℕ) (hj : j < m) (hkj : k ≤ j) : J j * P J k = (-1 : ℝ) ^ k • (P J k * J j) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, ← mul_assoc, ih (by omega) (by omega), smul_mul_assoc, mul_assoc, ha j hj k (by omega) (by omega), pow_succ]
    simp [mul_assoc]

include ha in
lemma P_lo (k : ℕ) (hk : k ≤ m) (j : ℕ) (hkj : j < k) : J j * P J k = (-1 : ℝ) ^ (k + 1) • (P J k * J j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with h | rfl
    · rw [P, ← mul_assoc, ih (by omega) h, smul_mul_assoc, mul_assoc, ha j (by omega) k (by omega) (by omega), pow_succ (-1 : ℝ) (k + 1)]
      simp [mul_assoc]
    · rw [P, ← mul_assoc, P_hi ha j (by omega) j (by omega) le_rfl, smul_mul_assoc, pow_succ, pow_succ]
      simp

include hs hq in
lemma P_orth (k : ℕ) (hk : k ≤ m) : (P J k)ᵀ * P J k = 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, transpose_mul, hs k (by omega), mul_assoc, ← mul_assoc _ (P J k), ih (by omega), one_mul, neg_mul, hq k (by omega), neg_neg]

include hq ha in
lemma P_sq (k : ℕ) (hk : k ≤ m) : P J k * P J k = (-1 : ℝ) ^ (k * (k + 1) / 2) • 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have e : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [P, mul_assoc, ← mul_assoc (J k), P_hi ha k (by omega) k (by omega) le_rfl, smul_mul_assoc, mul_assoc (P J k) (J k),
      hq k (by omega), mul_smul_comm, ← mul_assoc, ih (by omega), e, pow_add, pow_succ (-1 : ℝ) k]
    simp [smul_smul, mul_comm]


lemma vol_P (J : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : (List.ofFn fun i : Fin k => J i.val).prod = P J k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, P, ← ih]
    rfl

include hs hq ha in
lemma tr_P (c : ℕ) (hm : m = 8 * c + 1) : trace (P J m) = 0 := by
  have o1 : Odd (m * (m + 1) / 2) := by
    subst hm
    rw [show (8 * c + 1) * (8 * c + 1 + 1) = ((8 * c + 1) * (4 * c + 1)) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
    exact Odd.mul ⟨4 * c, by ring⟩ ⟨2 * c, by ring⟩
  have e1 := P_sq hq ha m le_rfl
  rw [o1.neg_one_pow, neg_smul, one_smul] at e1
  have e2 := P_orth hs hq m le_rfl
  have e3 : (P J m)ᵀ = -P J m := by
    calc (P J m)ᵀ = -((P J m)ᵀ * (P J m * P J m)) := by rw [e1]; simp
      _ = _ := by rw [← mul_assoc, e2, one_mul]
  have e4 := congrArg trace e3
  rw [trace_transpose, trace_neg] at e4
  linarith

include hs hq ha in
/-- For m = 1 mod 8 a real Clifford family J and its negative are conjugate. -/
lemma flipJ (c : ℕ) (hm : m = 8 * c + 1) :
    ∃ A B : Matrix (Fin d) (Fin d) ℝ, A * B = 1 ∧ B * A = 1 ∧ ∀ i < m, J i * A = -(A * J i) := by
  let C : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ := Complex.ofRealHom.mapMatrix
  let g : ℂ → Fin (2 * (4 * c) + 1) → Matrix (Fin d) (Fin d) ℂ := fun z i => z • C (J i.val)
  have lt : ∀ i : Fin (2 * (4 * c) + 1), i.val < m := fun i => by have := i.isLt; omega
  have hg : ∀ z : ℂ, z * z = -1 → Cx.Cl (g z) := by
    intro z hz
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [g]
      rw [smul_mul_smul_comm, hz, ← map_mul, hq _ (lt i), map_neg, map_one]; simp
    · simp only [g]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul,
        ha _ (lt i) _ (lt j) (fun h => hij (Fin.ext h)), map_neg, smul_neg]
  have hv : ∀ z : ℂ, trace (Cx.vol (g z)) = 0 := by
    intro z
    have h1 := Cx.vol_int z (1 : Matrix (Fin d) (Fin d) ℂ) _ (g z) (fun i => C (J i.val)) (fun i => by
      rw [Matrix.mul_one, Matrix.one_mul])
    rw [Matrix.mul_one, Matrix.one_mul] at h1
    have h2 : Cx.vol (fun i : Fin (2 * (4 * c) + 1) => C (J i.val)) = C (P J m) := by
      have e : m = 2 * (4 * c) + 1 := by omega
      rw [e, ← vol_P, map_list_prod, List.map_ofFn]; rfl
    have h3 : trace (C (P J m)) = 0 := by
      have h4 : trace (C (P J m)) = Complex.ofRealHom (trace (P J m)) := by
        simp [C, trace]
      rw [h4, tr_P hs hq ha c hm, map_zero]
    rw [h1, h2, trace_smul, h3, smul_zero]
  obtain ⟨Q1, Q2, q1, _, q3⟩ := Cx.conj (N := 4 * c) (g Complex.I) (g (-Complex.I)) (hg _ Complex.I_mul_I)
    (hg _ (by rw [neg_mul_neg, Complex.I_mul_I])) rfl (by rw [hv, hv])
  obtain ⟨A, B, h1, h2, h3⟩ := real_conj (fun i : Fin (2 * (4 * c) + 1) => J i.val) (fun i => -J i.val) rfl Q1 Q2 q1 (by
    intro i
    have h4 := q3 i
    simp only [g] at h4
    rw [neg_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, ← smul_neg] at h4
    have h5 := smul_right_injective _ Complex.I_ne_zero h4
    have h6 : (-J i.val).map (fun x : ℝ => (x : ℂ)) = -C (J i.val) := by
      ext a b; simp [C]
    rw [h6, Matrix.mul_neg]
    exact h5)
  refine ⟨A, B, h1, h2, fun i hi => ?_⟩
  have := h3 ⟨i, by omega⟩
  rwa [Matrix.mul_neg] at this
end

section
variable {d : ℕ} {m : ℕ}
theorem flip_c (k0 : ℕ) (hm : m = 8 * k0 + 1) (c : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) :
    ∃ c0 A B : Matrix (Fin d) (Fin d) ℝ, c0 * c0ᵀ = 1 ∧ c0ᵀ * c0 = 1 ∧ A * B = 1 ∧ B * A = 1 ∧
      (∀ a, c a * A * c0ᵀ = c0 * A * (c a)ᵀ) ∧ ∀ a, c a * B * c0ᵀ = c0 * B * (c a)ᵀ := by
  have pol : ∀ a b, (c a)ᵀ * c b + (c b)ᵀ * c a = (2 * dotProduct a b) • 1 := by
    intro a b
    have h1 := (hc (a + b)).2
    rw [map_add, transpose_add, add_mul, mul_add, mul_add, (hc a).2, (hc b).2, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm b a] at h1
    have h2 : (c a)ᵀ * c b + (c b)ᵀ * c a = (dotProduct a a • (1 : Matrix (Fin d) (Fin d) ℝ) + (c a)ᵀ * c b +
      ((c b)ᵀ * c a + dotProduct b b • 1)) - dotProduct a a • 1 - dotProduct b b • 1 := by abel
    rw [h2, h1]; module
  let u : ℕ → Fin (m + 1) → ℝ := fun i => if h : i < m then Pi.single (Fin.succ ⟨i, h⟩) 1 else 0
  let z : Fin (m + 1) → ℝ := Pi.single 0 1
  have uz : ∀ i < m, dotProduct z (u i) = 0 := fun i hi => by simp [u, z, hi]
  have uu : ∀ i < m, dotProduct (u i) (u i) = 1 := fun i hi => by simp [u, hi]
  have uv : ∀ i < m, ∀ j < m, i ≠ j → dotProduct (u i) (u j) = 0 := fun i hi j hj hij => by simp [u, hi, hj, hij, Pi.single_apply]
  have zz : dotProduct z z = 1 := by simp [z]
  have c0 : (c z)ᵀ * c z = 1 := by rw [(hc z).2, zz, one_smul]
  have c0' : c z * (c z)ᵀ = 1 := by rw [(hc z).1, zz, one_smul]
  let J : ℕ → Matrix (Fin d) (Fin d) ℝ := fun i => (c z)ᵀ * c (u i)
  have hs : ∀ i < m, (J i)ᵀ = -J i := fun i hi => by
    have := pol z (u i)
    rw [uz i hi, mul_zero, zero_smul] at this
    simp only [J, transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right this
  have key : ∀ i < m, ∀ j, J i * J j = -((c (u i))ᵀ * c (u j)) := fun i hi j => by
    have h1 : J i = -(J i)ᵀ := by rw [hs i hi, neg_neg]
    rw [h1]
    simp only [J, transpose_mul, transpose_transpose, neg_mul]
    rw [show (c (u i))ᵀ * c z * ((c z)ᵀ * c (u j)) = (c (u i))ᵀ * (c z * (c z)ᵀ) * c (u j) by simp only [mul_assoc], c0', mul_one]
  have hq : ∀ i < m, J i * J i = -1 := fun i hi => by rw [key i hi, (hc _).2, uu i hi, one_smul]
  have ha : ∀ i < m, ∀ j < m, i ≠ j → J i * J j = -(J j * J i) := fun i hi j hj hij => by
    rw [key i hi, key j hj, neg_neg]
    have := pol (u i) (u j)
    rw [uv i hi j hj hij, mul_zero, zero_smul] at this
    exact neg_eq_of_add_eq_zero_right this
  obtain ⟨A, B, AB, BA, h1⟩ := flipJ hs hq ha k0 hm
  have h2 : ∀ i < m, J i * B = -(B * J i) := fun i hi => by
    calc J i * B = B * A * J i * B := by rw [BA, one_mul]
      _ = -(B * (-(A * J i)) * B) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(B * (J i * A) * B) := by rw [h1 i hi]
      _ = -(B * J i * (A * B)) := by simp only [mul_assoc]
      _ = _ := by rw [AB, mul_one]
  have gen : ∀ D : Matrix (Fin d) (Fin d) ℝ, (∀ i < m, J i * D = -(D * J i)) →
      ∀ a, c a * D * (c z)ᵀ = c z * D * (c a)ᵀ := by
    intro D hD a
    let F : (Fin (m + 1) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun a => c a * D * (c z)ᵀ - c z * D * (c a)ᵀ
        map_add' := fun a b => by simp only [map_add, transpose_add, mul_add, add_mul]; abel
        map_smul' := fun r a => by simp only [map_smul, transpose_smul, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
    have hF : F = 0 := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · have : F z = 0 := sub_self _
        simpa using this
      · have hi := i.isLt
        have e1 : c (u i.val) = c z * J i.val := by simp only [J]; rw [← mul_assoc, c0', one_mul]
        have e2 : F (u i.val) = 0 := by
          change c (u i.val) * D * (c z)ᵀ - c z * D * (c (u i.val))ᵀ = 0
          rw [e1, transpose_mul, hs _ hi, mul_assoc (c z), hD _ hi]
          simp only [mul_neg, neg_mul, mul_assoc, sub_self]
        rw [show u i.val = Pi.single (Fin.succ i) 1 from dif_pos i.isLt] at e2
        simpa using e2
    exact sub_eq_zero.1 (LinearMap.congr_fun hF a)
  exact ⟨c z, A, B, c0', c0, AB, BA, gen A h1, gen B h2⟩

end

theorem dbl (n c0 : ℕ) (hn : n = 8 * c0 + 1) (κ : Type) [Fintype κ] [DecidableEq κ]
    (hfin : ∀ (w : C({a : Fin (n + 1) → ℝ // dotProduct a a = 1}, Matrix κ κ ℝ)), (∀ a, IsUnit (w a).det) →
      ∃ (m t : ℕ) (l : (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
        (W : C({x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}, Matrix (κ ⊕ (Fin m ⊕ Fin t)) (κ ⊕ (Fin m ⊕ Fin t)) ℝ)),
        (∀ a, l a * (l a)ᵀ = (dotProduct a a) • 1 ∧ (l a)ᵀ * l a = (dotProduct a a) • 1) ∧
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}),
          x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (l a.val) 0 0 1))
    (w : C({a : Fin (n + 1) → ℝ // dotProduct a a = 1}, Matrix κ κ ℝ)) (hw : ∀ a, IsUnit (w a).det) :
      ∃ (t : ℕ) (W : C({x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}, Matrix ((κ ⊕ κ) ⊕ Fin t) ((κ ⊕ κ) ⊕ Fin t) ℝ)),
        (∀ x, IsUnit (W x).det) ∧
        ∀ (a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}),
          x.val = a.val → W x = fromBlocks (fromBlocks (w a) 0 0 (w a)) 0 0 1 := by
  obtain ⟨d, t, c, W, hc, hW, hb⟩ := hfin w hw
  obtain ⟨c0, A, B, c1, c2, AB, BA, k1, k2⟩ := flip_c c0 hn c hc
  have cc : Continuous fun a : Fin (n + 1) → ℝ => c a := LinearMap.continuous_of_finiteDimensional c
  let s : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1} → ℝ := fun x => Real.sqrt (1 - dotProduct x.val x.val)
  have cs : Continuous s := Real.continuous_sqrt.comp (continuous_const.sub
    (continuous_subtype_val.dotProduct continuous_subtype_val))
  let V : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1} → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := fun x =>
    fromBlocks (c x.val) (-(s x • (c0 * A))) (s x • (c0 * B)) (c x.val)
  let U : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1} → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := fun x =>
    fromBlocks (c x.val)ᵀ (s x • (A * c0ᵀ)) (-(s x • (B * c0ᵀ))) (c x.val)ᵀ
  have cU : Continuous U := by
    have h1 : Continuous fun x : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1} => (c x.val)ᵀ :=
      (cc.comp continuous_subtype_val).matrix_transpose
    exact h1.matrix_fromBlocks (cs.smul continuous_const) (cs.smul continuous_const).neg h1
  have VU : ∀ x, V x * U x = 1 := by
    intro x
    have ss : s x * s x = 1 - dotProduct x.val x.val := Real.mul_self_sqrt (by linarith [x.property])
    have e1 : c0 * A * (B * c0ᵀ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul, c1]
    have e2 : c0 * B * (A * c0ᵀ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, BA, Matrix.one_mul, c1]
    have sc : ∀ r : ℝ, r • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 - r) • 1 = 1 := fun r => by rw [← add_smul]; simp
    simp only [V, U]
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · rw [neg_mul_neg, smul_mul_smul_comm, e1, ss, (hc _).1, sc]
    · rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, k1]; simp
    · rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (c x.val), k2]; simp
    · rw [smul_mul_smul_comm, e2, ss, (hc _).1, add_comm, sc]
  have dU : ∀ x, IsUnit (U x).det := fun x =>
    (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 (VU x)))
  let ψ : (κ ⊕ κ) ⊕ ((Fin d ⊕ Fin d) ⊕ (Fin t ⊕ Fin t)) ≃ (κ ⊕ (Fin d ⊕ Fin t)) ⊕ (κ ⊕ (Fin d ⊕ Fin t)) :=
    { toFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr i) => .inr (.inl i)
        | .inr (.inl (.inl i)) => .inl (.inr (.inl i))
        | .inr (.inl (.inr i)) => .inr (.inr (.inl i))
        | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
        | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
      invFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inr (.inl i) => .inl (.inr i)
        | .inl (.inr (.inl i)) => .inr (.inl (.inl i))
        | .inr (.inr (.inl i)) => .inr (.inl (.inr i))
        | .inl (.inr (.inr i)) => .inr (.inr (.inl i))
        | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
      left_inv := by rintro ((i | i) | ((i | i) | (i | i))) <;> rfl
      right_inv := by rintro ((i | (i | i)) | (i | (i | i))) <;> rfl }
  let F : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1} →
      Matrix ((κ ⊕ κ) ⊕ ((Fin d ⊕ Fin d) ⊕ (Fin t ⊕ Fin t))) ((κ ⊕ κ) ⊕ ((Fin d ⊕ Fin d) ⊕ (Fin t ⊕ Fin t))) ℝ := fun x =>
    (fromBlocks (W x) 0 0 (W x)).submatrix ψ ψ * fromBlocks 1 0 0 (fromBlocks (U x) 0 0 1)
  have cF : Continuous F :=
    ((W.continuous.matrix_fromBlocks continuous_const continuous_const W.continuous).matrix_submatrix _ _).matrix_mul
      (continuous_const.matrix_fromBlocks continuous_const continuous_const
        (cU.matrix_fromBlocks continuous_const continuous_const continuous_const))
  have dF : ∀ x, IsUnit (F x).det := by
    intro x
    simp only [F]
    rw [det_mul, det_submatrix_equiv_self]
    simp only [det_fromBlocks_zero₂₁, det_one, one_mul, mul_one]
    exact ((hW x).mul (hW x)).mul (dU x)
  have bF : ∀ (a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (n + 1) → ℝ // dotProduct x x ≤ 1}),
      x.val = a.val → F x = fromBlocks (fromBlocks (w a) 0 0 (w a)) 0 0 1 := by
    intro a x hx
    have s0 : s x = 0 := by simp only [s, hx, a.property, sub_self, Real.sqrt_zero]
    have e1 : (fromBlocks (W x) 0 0 (W x)).submatrix ψ ψ =
        fromBlocks (fromBlocks (w a) 0 0 (w a)) 0 0 (fromBlocks (fromBlocks (c a.val) 0 0 (c a.val)) 0 0 1) := by
      rw [hb a x hx]
      ext i j
      rcases i with ((i | i) | ((i | i) | (i | i))) <;> rcases j with ((j | j) | ((j | j) | (j | j))) <;>
        simp [ψ, Matrix.one_apply]
    have e2 : U x = fromBlocks (c a.val)ᵀ 0 0 (c a.val)ᵀ := by simp only [U, s0, hx, zero_smul, neg_zero]
    simp only [F]
    rw [e1, e2, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, (hc _).1, a.property]
    simp
  let e := Fintype.equivFin ((Fin d ⊕ Fin d) ⊕ (Fin t ⊕ Fin t))
  let r := (Equiv.refl (κ ⊕ κ)).sumCongr e.symm
  refine ⟨_, ⟨fun x => (F x).submatrix r r, cF.matrix_submatrix _ _⟩, fun x => ?_, fun a x hx => ?_⟩
  · change IsUnit ((F x).submatrix r r).det
    rw [det_submatrix_equiv_self]; exact dF x
  · change (F x).submatrix r r = _
    rw [bF a x hx]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [r, Matrix.one_apply]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.Dbl

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro c κ _ _ S B w hw
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.Dbl.dbl (8 * c + 1) c rfl κ
    (fun w hw => OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.fin (8 * c + 1) κ w hw) w hw
