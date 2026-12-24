import OMAStatements.S_mo_72990
import Mathlib

open OMA.S_mo_72990 hiding refl
open scoped BigOperators

namespace OMA.P_mo_72990

lemma sum_convert {n : Nat} (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

def dot {n : Nat} (x y : Fin n → Int) : Int := ∑ i, x i * y i

lemma form {p q : Nat} (x y : LatVec p q) :
    bilin x y = dot x.1 y.1 - dot x.2 y.2 := by simp [bilin, dot, sum_convert]

lemma flip {p q : Nat} (x y : LatVec p q) : bilin x y = bilin y x := by
  simp only [form, dot, mul_comm]

lemma sub_left {p q : Nat} (x y z : LatVec p q) (c : Int) :
    bilin (vecSub x (vecSmul c y)) z = bilin x z - c * bilin y z := by
  simp only [form, dot, vecSub, vecSmul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

lemma sub_right {p q : Nat} (x y z : LatVec p q) (c : Int) :
    bilin z (vecSub x (vecSmul c y)) = bilin z x - c * bilin z y := by
  rw [flip z _, sub_left, flip x z, flip y z]

lemma refl_properties {p q : Nat} (r u v : LatVec p q) (hr : isUnitRoot r) :
    OMA.S_mo_72990.refl r (OMA.S_mo_72990.refl r v) = v ∧ bilin (OMA.S_mo_72990.refl r u) (OMA.S_mo_72990.refl r v) = bilin u v ∧
    quad (OMA.S_mo_72990.refl r v) = quad v ∧ OMA.S_mo_72990.refl r r = vecNeg r ∧
    (OMA.S_mo_72990.refl r v = v ↔ bilin v r = 0) := by
  have hs : ∀ x, bilin (OMA.S_mo_72990.refl r x) r = -bilin x r := by
    intro x
    rw [OMA.S_mo_72990.refl, sub_left, ← quad]
    rcases hr with h | h <;> rw [h] <;> ring
  have hi : ∀ x y, bilin (OMA.S_mo_72990.refl r x) (OMA.S_mo_72990.refl r y) = bilin x y := by
    intro x y
    simp only [OMA.S_mo_72990.refl, sub_left, sub_right]
    rw [flip r y, ← quad]
    rcases hr with h | h <;> rw [h] <;> ring
  refine ⟨?_, hi u v, hi v v, ?_, ?_⟩
  · change vecSub (OMA.S_mo_72990.refl r v)
      (vecSmul (2 * quad r * bilin (OMA.S_mo_72990.refl r v) r) r) = v
    rw [hs]
    apply Prod.ext <;> funext i <;>
      simp only [OMA.S_mo_72990.refl, vecSub, vecSmul] <;> ring
  · change vecSub r (vecSmul (2 * quad r * quad r) r) = vecNeg r
    rcases hr with h | h <;> rw [h] <;> apply Prod.ext <;> funext i <;>
      simp only [vecSub, vecSmul, vecNeg] <;> ring
  · constructor
    · intro h
      have hv := hs v
      rw [h] at hv
      omega
    · intro h
      apply Prod.ext <;> funext i <;> simp [OMA.S_mo_72990.refl, vecSub, vecSmul, h]

@[simp] lemma dot_zero {n : Nat} (y : Fin n → Int) : dot 0 y = 0 := by simp [dot]
@[simp] lemma dot_zero_right {n : Nat} (x : Fin n → Int) : dot x 0 = 0 := by simp [dot]
@[simp] lemma dot_cons {n : Nat} (a b : Int) (x y : Fin n → Int) :
    dot (Fin.cons a x) (Fin.cons b y) = a * b + dot x y := by
  simp [dot, Fin.sum_univ_succ]

lemma pick {n : Nat} (x : Fin n → Int) (k : Fin n) :
    dot x (fun i => if i.val = k.val then 1 else 0) = x k := by
  simp [dot, Fin.val_inj, mul_ite]

@[simp] lemma pos_right {p q : Nat} (x : LatVec p q) (k : Fin p) :
    bilin x (posBasis k) = x.1 k := by
  simp only [form, posBasis, Prod.fst, Prod.snd, pick]
  rw [show (fun _ : Fin q => (0 : Int)) = 0 from rfl, dot_zero_right, sub_zero]
@[simp] lemma neg_right {p q : Nat} (x : LatVec p q) (k : Fin q) :
    bilin x (negBasis k) = -x.2 k := by
  simp only [form, negBasis, Prod.fst, Prod.snd, pick]
  rw [show (fun _ : Fin p => (0 : Int)) = 0 from rfl, dot_zero_right, zero_sub]
@[simp] lemma pos_left {p q : Nat} (x : LatVec p q) (k : Fin p) :
    bilin (posBasis k) x = x.1 k := by rw [flip, pos_right]
@[simp] lemma neg_left {p q : Nat} (x : LatVec p q) (k : Fin q) :
    bilin (negBasis k) x = -x.2 k := by rw [flip, neg_right]
@[simp] lemma pos_norm {p q : Nat} (k : Fin p) : quad (posBasis (q := q) k) = 1 := by
  rw [quad, pos_right]
  simp [posBasis]
@[simp] lemma neg_norm {p q : Nat} (k : Fin q) : quad (negBasis (p := p) k) = -1 := by
  rw [quad, neg_right]
  simp [negBasis]

lemma separate (m n : Nat) (h : 2 * (m : Int) * m + 1 = 2 * (n : Int) * n + 1) :
    m = n := by
  have hsq : (m : Int) ^ 2 = (n : Int) ^ 2 := by linarith only [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e <;> omega

lemma one_root {p q : Nat} (a b : LatVec p q) (coord : LatVec p q → Int)
    (r : Nat → LatVec p q) (hr : ∀ n, isUnitRoot (r n))
    (ha : ∀ n, bilin a (r n) = 0)
    (hb : ∀ n, coord (OMA.S_mo_72990.refl (r n) b) = 2 * (n : Int) * n + 1) :
    ∃ w : Nat → List (LatVec p q),
      (∀ n, isReflWord (w n) ∧ applyReflWord (w n) a = a ∧
        quad (applyReflWord (w n) b) = quad b ∧
        coord (applyReflWord (w n) b) = 2 * (n : Int) * n + 1) ∧
      (∀ m n, applyReflWord (w m) b = applyReflWord (w n) b → m = n) := by
  refine ⟨fun n => [r n], fun n => ⟨⟨hr n, trivial⟩, ?_, ?_, hb n⟩, ?_⟩
  · exact (refl_properties (r n) a a (hr n)).2.2.2.2.mpr (ha n)
  · exact (refl_properties (r n) b b (hr n)).2.2.1
  · intro m n h
    apply separate m n
    exact (hb m).symm.trans ((congrArg coord h).trans (hb n))

lemma dot_nonneg {n : Nat} (x : Fin n → Int) : 0 ≤ dot x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma dot_eq_zero {n : Nat} (x : Fin n → Int) : dot x x = 0 ↔ x = 0 := by
  rw [dot, Finset.sum_mul_self_eq_zero_iff]
  simp [funext_iff]

lemma dot_bounds {n : Nat} (x : Fin n → Int) (h : dot x x ≤ 1) (i : Fin n) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  apply abs_le.mp
  apply abs_le_one_iff_mul_self_le_one.mpr
  exact (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)).trans h

lemma zero_one (x : Fin 1 → Int) (h : x 0 = 0) : x = 0 := by
  funext i
  change x i = 0
  rwa [Subsingleton.elim i (0 : Fin 1)]

end OMA.P_mo_72990

open OMA.P_mo_72990

theorem OMA.solution : type_of% @OMA.S_mo_72990.main := by
  refine ⟨fun _ _ => refl_properties, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    dsimp only
    let r (n : Nat) : LatVec (p + 2) (q + 2) :=
      (Fin.cons 0 (Fin.cons n 0), Fin.cons 1 (Fin.cons n 0))
    have hr (n : Nat) : quad (r n) = -1 := by
      simp only [quad, form, r, dot_cons, dot_zero]
      ring
    refine ⟨pos_norm _, pos_norm _, ?_⟩
    simpa only [pos_norm] using one_root (posBasis ⟨0, by omega⟩)
      (posBasis ⟨1, by omega⟩) (fun v => v.1 ⟨1, by omega⟩) r (fun n => Or.inr (hr n))
      (fun n => by change bilin (posBasis (0 : Fin (p + 2))) (r n) = 0; simp [r])
      (fun n => by
        change (OMA.S_mo_72990.refl (r n) (posBasis (1 : Fin (p + 2)))).1 1 = _
        rw [OMA.S_mo_72990.refl, hr, pos_left]
        change 1 - (2 * (-1) * (r n).1 (Fin.succ 0)) * (r n).1 (Fin.succ 0) = _
        simp only [r, Fin.cons_succ, Fin.cons_zero]
        ring)
  · intro p q hp hq
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    dsimp only
    let r (n : Nat) : LatVec (p + 2) (q + 2) :=
      (Fin.cons 1 (Fin.cons n 0), Fin.cons 0 (Fin.cons n 0))
    have hr (n : Nat) : quad (r n) = 1 := by
      simp only [quad, form, r, dot_cons, dot_zero]
      ring
    refine ⟨neg_norm _, neg_norm _, ?_⟩
    simpa only [neg_norm] using one_root (negBasis ⟨0, by omega⟩)
      (negBasis ⟨1, by omega⟩) (fun v => v.2 ⟨1, by omega⟩) r (fun n => Or.inl (hr n))
      (fun n => by change bilin (negBasis (0 : Fin (q + 2))) (r n) = 0; simp [r])
      (fun n => by
        change (OMA.S_mo_72990.refl (r n) (negBasis (1 : Fin (q + 2)))).2 1 = _
        rw [OMA.S_mo_72990.refl, hr, neg_left]
        change 1 - (2 * 1 * (-(r n).2 (Fin.succ 0))) * (r n).2 (Fin.succ 0) = _
        simp only [r, Fin.cons_succ, Fin.cons_zero]
        ring)
  · intro q v hv
    have hz : v.1 = 0 := zero_one _ (by simpa using hv)
    have hq : quad v = -dot v.2 v.2 := by simp [quad, form, hz]
    refine ⟨by linarith [dot_nonneg v.2], ?_, ?_⟩
    · rw [hq, neg_eq_zero, dot_eq_zero]
      exact ⟨fun h => Prod.ext hz h, congrArg Prod.snd⟩
    · intro hu
      exact dot_bounds _ (by rcases hu with h | h <;> linarith)
  · intro p v hv
    have hz : v.2 = 0 := zero_one _ (by simpa using hv)
    have hq : quad v = dot v.1 v.1 := by simp [quad, form, hz]
    refine ⟨by rw [hq]; exact dot_nonneg _, ?_, ?_⟩
    · rw [hq, dot_eq_zero]
      exact ⟨fun h => Prod.ext h hz, congrArg Prod.fst⟩
    · intro hu
      exact dot_bounds _ (by rcases hu with h | h <;> linarith)
  · intro p hp
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    dsimp only
    let r (n : Nat) : LatVec (p + 3) 1 :=
      (Fin.cons 0 (Fin.cons 1 (Fin.cons n 0)), Fin.cons n 0)
    have hr (n : Nat) : quad (r n) = 1 := by
      simp only [quad, form, r, dot_cons, dot_zero]
      ring
    refine ⟨pos_norm _, ?_⟩
    obtain ⟨w, hw, hj⟩ := one_root (posBasis (0 : Fin (p + 3))) (negBasis (0 : Fin 1))
      (fun v => v.2 0) r (fun n => Or.inl (hr n))
      (fun n => by simp [r])
      (fun n => by
        rw [OMA.S_mo_72990.refl, hr, neg_left]
        change 1 - (2 * 1 * (-(r n).2 0)) * (r n).2 0 = _
        simp only [r, Fin.cons_zero]
        ring)
    exact ⟨w, fun n => ⟨(hw n).1, (hw n).2.1, (hw n).2.2.2⟩, hj⟩
