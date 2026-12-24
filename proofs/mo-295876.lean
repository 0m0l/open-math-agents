import OMAStatements.S_mo_295876
import Mathlib

open OMA.S_mo_295876
open scoped BigOperators

namespace OMA.P_mo_295876

abbrev asRing {A : Type} (R : RingData A) : Ring A :=
  letI : Add A := ⟨R.add⟩
  letI : Neg A := ⟨R.neg⟩
  letI : Zero A := ⟨R.zero⟩
  letI : One A := ⟨R.one⟩
  letI : Mul A := ⟨R.mul⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
    R.one_mul R.mul_one R.left_distrib R.right_distrib

lemma finSum_eq {A : Type} (R : RingData A) {n : Nat} (f : Fin n → A) :
    letI := asRing R
    finSum R f = ∑ i, f i := by
  letI := asRing R
  induction n with
  | zero => change R.zero = ∑ i, f i; simp; rfl
  | succ n ih =>
    rw [finSum, Fin.sum_univ_succ]
    exact congrArg (R.add (f 0)) (ih fun i => f i.succ)

lemma trace_comm {A : Type} (R : RingData A) {n m : Nat}
    (U : Fin n → Fin m → A) (V : Fin m → Fin n → A) :
    CommEq R (matTrace R (matMul R U V)) (matTrace R (matMul R V U)) := by
  letI := asRing R
  let C : AddSubmonoid A := ⟨⟨InCommSubspace R, fun hx hy => .add hx hy⟩, .zero⟩
  unfold CommEq matTrace matMul
  simp only [finSum_eq]
  change (∑ i, ∑ j, U i j * V j i) - (∑ j, ∑ i, V j i * U i j) ∈ C
  rw [Finset.sum_comm (f := fun j i => V j i * U i j)]
  simp only [← Finset.sum_sub_distrib]
  exact C.sum_mem fun i _ => C.sum_mem fun j _ => InCommSubspace.comm _ _

lemma split_iff {K A : Type} (B : AugAlg K A) :
    TrivialModSplitProj B ↔ ∃ t, IsNormalizedIntegral B t := by
  constructor
  · rintro ⟨s, hs, hm, he⟩
    refine ⟨s B.Kring.one, fun a => ?_, he _⟩
    rw [hm, B.Kring.mul_one, hs (B.eps a)]
  · rintro ⟨t, ht, he⟩
    refine ⟨fun c => B.smul c t, ?_, ?_, ?_⟩
    · intro c
      exact congrArg (B.smul c) (B.smul_one t).symm
    · intro a c
      change B.Aring.mul a (B.smul c t) = B.smul (B.Kring.mul (B.eps a) c) t
      rw [B.smul_mul_right, ht, ← B.smul_smul, B.Kring_comm]
    · intro c
      change B.eps (B.smul c t) = c
      rw [B.eps_smul, he, B.Kring.mul_one]

lemma listSum_eq {A : Type} (R : RingData A) (l : List A) :
    letI := asRing R
    listSum R l = l.sum := by
  letI := asRing R
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (R.add a) ih

lemma list_diff {A T : Type} [Ring A] (P : A → Prop) (hz : P 0)
    (ha : ∀ {a b}, P a → P b → P (a + b)) (l : List T) (f g : T → A)
    (h : ∀ t, P (f t - g t)) : P ((l.map f).sum - (l.map g).sum) := by
  induction l with
  | nil => simpa using hz
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm]
    exact ha (h a) ih

lemma adjoint_comm {K A : Type} (H : HopfAlg K A) (a x : A) :
    InCommSubspace H.Aring (H.Aring.add (hopfAd H a x) (H.Aring.neg (H.smul (H.eps a) x))) := by
  letI := asRing H.Aring
  have h := list_diff (InCommSubspace H.Aring) InCommSubspace.zero InCommSubspace.add
    (H.delta a) (fun p => p.2 * (x * H.S p.1)) (fun p => (x * H.S p.1) * p.2)
    (fun p => InCommSubspace.comm p.2 (x * H.S p.1))
  have hap : ((H.delta a).map fun p => H.S p.1 * p.2).sum = H.smul (H.eps a) (1 : A) :=
    (listSum_eq H.Aring _).symm.trans (H.antipode_left a)
  rw [show ((H.delta a).map fun p => (x * H.S p.1) * p.2).sum = H.smul (H.eps a) x by
    simp_rw [mul_assoc, List.sum_map_mul_left, hap]
    exact (H.smul_mul_right _ _ _).trans (congrArg (H.smul (H.eps a)) (mul_one x))] at h
  unfold hopfAd
  rw [listSum_eq]
  exact h

lemma comm_adjoint {K A : Type} (H : HopfAlg K A) (a x : A) :
    InAdCoinv H (H.Aring.add (H.Aring.mul a x) (H.Aring.neg (H.Aring.mul x a))) := by
  letI := asRing H.Aring
  let F : A → A → A → A := fun u v w => w * (x * (u * H.S v))
  have co := H.coassoc_trilin F
    (fun u v w z => by
      change F (u + v) w z = F u w z + F v w z
      simp [F, add_mul, mul_add])
    (fun u v w z => by
      change z * (x * (u * H.S (v + w))) = F u v z + F u w z
      rw [show H.S (v + w) = H.S v + H.S w from H.S_add v w]
      simp [F, mul_add])
    (fun u v w z => by
      change F u v (w + z) = F u v w + F u v z
      simp [F, add_mul]) a
  simp only [listSum_eq] at co
  have hleft : ((H.delta a).map fun p => hopfAd H p.2 (x * p.1)).sum = a * x := by
    calc
      _ = ((H.delta a).map fun p => ((H.delta p.2).map fun q => F p.1 q.1 q.2).sum).sum := by
        simp only [hopfAd, listSum_eq]
        congr 1
        apply List.map_congr_left
        intro p _
        congr 1
        apply List.map_congr_left
        intro q _
        change q.2 * ((x * p.1) * H.S q.1) = F p.1 q.1 q.2
        exact congrArg (fun y => q.2 * y) (mul_assoc x p.1 (H.S q.1))
      _ = ((H.delta a).map fun p => ((H.delta p.1).map fun q => F q.1 q.2 p.2).sum).sum := co
      _ = ((H.delta a).map fun p => H.smul (H.eps p.1) p.2 * x).sum := by
        congr 1
        apply List.map_congr_left
        intro p _
        have h : ((H.delta p.1).map fun q => q.1 * H.S q.2).sum = H.smul (H.eps p.1) (1 : A) :=
          (listSum_eq H.Aring _).symm.trans (H.antipode_right p.1)
        simp only [F, List.sum_map_mul_left, h]
        rw [show x * H.smul (H.eps p.1) (1 : A) = H.smul (H.eps p.1) x by
          exact (H.smul_mul_right _ _ _).trans (congrArg (H.smul (H.eps p.1)) (mul_one x))]
        exact (H.smul_mul_right _ _ _).trans (H.smul_mul_left _ _ _).symm
      _ = a * x := by
        rw [List.sum_map_mul_right]
        exact congrArg (fun y => y * x) ((listSum_eq H.Aring _).symm.trans (H.counit_left a))
  have hright : ((H.delta a).map fun p => H.smul (H.eps p.2) (x * p.1)).sum = x * a := by
    have hs (p : A × A) : H.smul (H.eps p.2) (x * p.1) = x * H.smul (H.eps p.2) p.1 :=
      (H.smul_mul_right _ _ _).symm
    simp_rw [hs]
    rw [List.sum_map_mul_left]
    exact congrArg (fun y => x * y) ((listSum_eq H.Aring _).symm.trans (H.counit_right a))
  have h := list_diff (InAdCoinv H) InAdCoinv.zero InAdCoinv.add (H.delta a)
    (fun p => hopfAd H p.2 (x * p.1)) (fun p => H.smul (H.eps p.2) (x * p.1))
    (fun p => InAdCoinv.gen p.2 (x * p.1))
  rw [hleft, hright] at h
  exact h

end OMA.P_mo_295876

open OMA.P_mo_295876

theorem OMA.solution : type_of% @OMA.S_mo_295876.main := by
  refine ⟨fun R => ⟨trace_comm R, fun a => ?_⟩, split_iff, fun H => ⟨adjoint_comm H, comm_adjoint H⟩, ?_, ?_⟩
  · change R.add a R.zero = a
    rw [R.add_comm, R.zero_add]
  · apply (split_iff f3Z2Alg).mpr
    refine ⟨⟨2, 2⟩, ?_, by decide⟩
    rintro ⟨a, b⟩
    revert a b
    decide
  · intro h
    obtain ⟨⟨a, b⟩, hm, he⟩ := (split_iff f2DualAlg).mp h
    have hh := congrArg F2Dual.c1 (hm ⟨false, true⟩)
    cases a <;> cases b <;> first | exact Bool.noConfusion he | exact Bool.noConfusion hh
