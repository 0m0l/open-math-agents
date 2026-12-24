import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-
Uniform real Bott generation, reduced to explicit matrix functions M + c y, where M is one constant matrix
and c is an orthogonal linear Clifford map.

1. Stone-Weierstrass: an invertible matrix function on the sphere is a polynomial one times a function that
   extends over the ball.
2. Higman linearization: after an identity block is added, a polynomial function becomes K + C y with C linear.
3. A small multiple of the identity makes K invertible.
4. C y = a (k y) b for an orthogonal Clifford map k and constant matrices a, b. Block operations change
   (K + a (k y) b) + 1 + (transpose of k y) into K + (b K^-1 a + transpose of k y) + 1.
Remaining hypotheses:
* H1: the functions M + c y on S^0 (two points).
* H2: the functions M + c y on S^m, m >= 1.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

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

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
