import OMAStatements.S_mo_295876
import Mathlib.Tactic

open OMA.S_mo_295876

theorem W15h_add_zero {A : Type} (R : RingData A) (a : A) : R.add a R.zero = a :=
  (R.add_comm a R.zero).trans (R.zero_add a)

theorem W15h_zero_mul {A : Type} (R : RingData A) (a : A) : R.mul R.zero a = R.zero := by
  have h : R.mul R.zero a = R.add (R.mul R.zero a) (R.mul R.zero a) := by
    rw [← R.right_distrib, R.zero_add]
  calc R.mul R.zero a = R.add (R.mul R.zero a) R.zero := (W15h_add_zero R _).symm
    _ = R.add (R.mul R.zero a) (R.add (R.mul R.zero a) (R.neg (R.mul R.zero a))) := by
      rw [R.add_neg]
    _ = R.add (R.add (R.mul R.zero a) (R.mul R.zero a)) (R.neg (R.mul R.zero a)) := by
      rw [R.add_assoc]
    _ = R.add (R.mul R.zero a) (R.neg (R.mul R.zero a)) := by rw [← h]
    _ = R.zero := R.add_neg _

theorem W15h_mul_zero {A : Type} (R : RingData A) (a : A) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (W15h_add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
      rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := by
      rw [R.add_assoc]
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [← h]
    _ = R.zero := R.add_neg _

def W15h_ring {A : Type} (R : RingData A) : Ring A :=
  { zero := R.zero, one := R.one, add := R.add, neg := R.neg, mul := R.mul,
    add_assoc := R.add_assoc, zero_add := R.zero_add,
    add_zero := W15h_add_zero R,
    add_comm := R.add_comm,
    neg_add_cancel := fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a),
    mul_assoc := R.mul_assoc, one_mul := R.one_mul, mul_one := R.mul_one,
    left_distrib := R.left_distrib, right_distrib := R.right_distrib,
    zero_mul := W15h_zero_mul R, mul_zero := W15h_mul_zero R,
    nsmul := fun n a => @nsmulRec A ⟨R.zero⟩ ⟨R.add⟩ n a,
    nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
    zsmul := fun n a => @zsmulRec A ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec A ⟨R.zero⟩ ⟨R.add⟩) n a,
    zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }

theorem W15h_p1 {A : Type} (R : RingData A) :
    (∀ {n m : Nat} (U : Fin n → Fin m → A) (V : Fin m → Fin n → A),
        CommEq R (matTrace R (matMul R U V)) (matTrace R (matMul R V U))) ∧
      (∀ a : A, matTrace R (rankOneMat a) = a) := by
  let _ := W15h_ring R
  have hfin : ∀ {n : Nat} (f : Fin n → A), finSum R f = ∑ i, f i := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [finSum, Fin.sum_univ_succ, ih]
      rfl
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → A), (∀ i, InCommSubspace R (g i)) →
      InCommSubspace R (∑ i ∈ s, g i) := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => exact InCommSubspace.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact InCommSubspace.add (hg a) ih
  refine ⟨fun {n m} U V => ?_, fun a => ?_⟩
  · unfold CommEq matTrace matMul
    simp only [hfin]
    have e : R.add (∑ i, ∑ j, R.mul (U i j) (V j i)) (R.neg (∑ i, ∑ j, R.mul (V i j) (U j i))) =
        ∑ i, ∑ j, R.add (R.mul (U i j) (V j i)) (R.neg (R.mul (V j i) (U i j))) := by
      show (∑ i, ∑ j, U i j * V j i) + -(∑ i, ∑ j, V i j * U j i) =
        ∑ i, ∑ j, (U i j * V j i + -(V j i * U i j))
      rw [Finset.sum_comm (f := fun i j => V i j * U j i)]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [e]
    exact hsum _ _ (fun i => hsum _ _ (fun j => InCommSubspace.comm _ _))
  · unfold matTrace rankOneMat
    rw [hfin]
    simp

theorem W15h_p2 {K A : Type} (alg : AugAlg K A) :
    TrivialModSplitProj alg ↔ ∃ t : A, IsNormalizedIntegral alg t := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s alg.Kring.one, fun a => ?_, h3 _⟩
    rw [h2, alg.Kring.mul_one, h1]
  · rintro ⟨t, h1, h2⟩
    refine ⟨fun c => alg.smul c t, fun c => ?_, fun a c => ?_, fun c => ?_⟩
    · show alg.smul c t = alg.smul c (alg.smul alg.Kring.one t)
      rw [alg.smul_one]
    · show alg.Aring.mul a (alg.smul c t) = alg.smul (alg.Kring.mul (alg.eps a) c) t
      rw [alg.smul_mul_right, h1, ← alg.smul_smul, alg.Kring_comm]
    · show alg.eps (alg.smul c t) = c
      rw [alg.eps_smul, h2, alg.Kring.mul_one]

theorem W15h_p3 {K A : Type} (H : HopfAlg K A) :
      (∀ a x : A,
        InCommSubspace H.Aring (H.Aring.add (hopfAd H a x) (H.Aring.neg (H.smul (H.eps a) x)))) ∧
      (∀ a x : A,
        InAdCoinv H (H.Aring.add (H.Aring.mul a x) (H.Aring.neg (H.Aring.mul x a)))) := by
  let _ := W15h_ring H.Aring
  have hls : ∀ l : List A, listSum H.Aring l = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [listSum, ih, List.sum_cons]
      rfl
  have hsmul1 : ∀ (c : K) (y : A), y * H.smul c 1 = H.smul c y := by
    intro c y
    have := H.smul_mul_right c y H.Aring.one
    rw [H.Aring.mul_one] at this
    exact this
  refine ⟨fun a x => ?_, fun a x => ?_⟩
  · -- ad(a)(x) - ε(a) x is a sum of commutators
    have hanti := H.antipode_left a
    rw [hls] at hanti
    have e1 : H.smul (H.eps a) x =
        ((H.delta a).map fun p => x * (H.S p.1 * p.2)).sum := by
      rw [← hsmul1, show H.smul (H.eps a) 1 = H.smul (H.eps a) H.Aring.one from rfl, ← hanti,
        ← List.sum_map_mul_left]
      rfl
    show InCommSubspace H.Aring (hopfAd H a x + -(H.smul (H.eps a) x))
    unfold hopfAd
    rw [hls, e1]
    show InCommSubspace H.Aring (((H.delta a).map fun p => p.2 * (x * H.S p.1)).sum +
      -((H.delta a).map fun p => x * (H.S p.1 * p.2)).sum)
    generalize H.delta a = L
    induction L with
    | nil => exact (show (0 : A) + -0 = H.Aring.zero by simp; rfl) ▸ InCommSubspace.zero
    | cons p L ih =>
      have e2 : ((p :: L).map fun p => p.2 * (x * H.S p.1)).sum +
          -((p :: L).map fun p => x * (H.S p.1 * p.2)).sum =
          (p.2 * (x * H.S p.1) + -((x * H.S p.1) * p.2)) +
          ((L.map fun p => p.2 * (x * H.S p.1)).sum + -(L.map fun p => x * (H.S p.1 * p.2)).sum) := by
        simp only [List.map_cons, List.sum_cons, mul_assoc]
        abel
      rw [e2]
      exact InCommSubspace.add (InCommSubspace.comm _ _) ih
  · -- a x - x a is a sum of adjoint generators
    have hS : ∀ u v : A, H.S (u + v) = H.S u + H.S v := H.S_add
    have hco := H.coassoc_trilin (fun u v w => w * ((x * u) * H.S v))
      (fun u1 u2 v w => by
        show w * ((x * (u1 + u2)) * H.S v) = w * ((x * u1) * H.S v) + w * ((x * u2) * H.S v)
        noncomm_ring)
      (fun u v1 v2 w => by
        show w * ((x * u) * H.S (v1 + v2)) = w * ((x * u) * H.S v1) + w * ((x * u) * H.S v2)
        rw [hS]; noncomm_ring)
      (fun u v w1 w2 => by
        show (w1 + w2) * ((x * u) * H.S v) = w1 * ((x * u) * H.S v) + w2 * ((x * u) * H.S v)
        noncomm_ring) a
    simp only [hls] at hco
    -- RHS of hco equals a * x
    have hR : ((H.delta a).map fun p =>
        ((H.delta p.1).map fun q => p.2 * ((x * q.1) * H.S q.2)).sum).sum = a * x := by
      have hin : ∀ p : A × A, ((H.delta p.1).map fun q => p.2 * ((x * q.1) * H.S q.2)).sum =
          H.smul (H.eps p.1) p.2 * x := by
        intro p
        have h1 : ((H.delta p.1).map fun q => p.2 * ((x * q.1) * H.S q.2)).sum =
            p.2 * (x * ((H.delta p.1).map fun q => q.1 * H.S q.2).sum) := by
          rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro q _
          show p.2 * ((x * q.1) * H.S q.2) = _
          noncomm_ring
        have hanti : ((H.delta p.1).map fun q => q.1 * H.S q.2).sum =
            H.smul (H.eps p.1) 1 := by
          have := H.antipode_right p.1
          rw [hls] at this
          exact this
        rw [h1, hanti]
        show p.2 * (x * H.smul (H.eps p.1) 1) = H.smul (H.eps p.1) p.2 * x
        rw [hsmul1]
        show H.Aring.mul p.2 (H.smul (H.eps p.1) x) = H.Aring.mul (H.smul (H.eps p.1) p.2) x
        rw [H.smul_mul_right, H.smul_mul_left]
      have hcl := H.counit_left a
      rw [hls] at hcl
      rw [List.map_congr_left (fun p _ => hin p), List.sum_map_mul_right, hcl]
    have hxa : x * a = ((H.delta a).map fun p => H.smul (H.eps p.2) (x * p.1)).sum := by
      have hcr := H.counit_right a
      rw [hls] at hcr
      conv_lhs => rw [← hcr]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro p _
      exact H.smul_mul_right _ _ _
    have hL : ((H.delta a).map fun p => hopfAd H p.2 (x * p.1)).sum = a * x := by
      rw [← hR, ← hco]
      congr 1
      apply List.map_congr_left
      intro p _
      unfold hopfAd
      rw [hls]
      rfl
    show InAdCoinv H (a * x + -(x * a))
    rw [← hL, hxa]
    generalize H.delta a = L
    induction L with
    | nil => exact (show (0 : A) + -0 = H.Aring.zero by simp; rfl) ▸ InAdCoinv.zero
    | cons p L ih =>
      have e2 : ((p :: L).map fun p => hopfAd H p.2 (x * p.1)).sum +
          -((p :: L).map fun p => H.smul (H.eps p.2) (x * p.1)).sum =
          (hopfAd H p.2 (x * p.1) + -(H.smul (H.eps p.2) (x * p.1))) +
          (((L.map fun p => hopfAd H p.2 (x * p.1)).sum +
            -(L.map fun p => H.smul (H.eps p.2) (x * p.1)).sum)) := by
        simp only [List.map_cons, List.sum_cons]
        abel
      rw [e2]
      exact InAdCoinv.add (InAdCoinv.gen _ _) ih

theorem W15h_p4 : TrivialModSplitProj f3Z2Alg ∧ ¬ TrivialModSplitProj f2DualAlg := by
  constructor
  · rw [W15h_p2]
    refine ⟨⟨2, 2⟩, ?_, by decide⟩
    rintro ⟨a0, a1⟩
    revert a0 a1
    decide
  · rw [W15h_p2]
    rintro ⟨⟨t0, t1⟩, h1, h2⟩
    have h3 := h1 ⟨false, true⟩
    clear h1
    revert h2 h3
    revert t0 t1
    decide

theorem OMA.solution : type_of% @OMA.S_mo_295876.main :=
  ⟨fun R => W15h_p1 R, fun alg => W15h_p2 alg, fun H => W15h_p3 H, W15h_p4⟩
