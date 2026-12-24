import OMAStatements.S_mo_369217
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharZero.Defs

open OMA.S_mo_369217

namespace Harmonic

variable {G k : Type} [Group G]

lemma combine {f g : G → k} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (op : k → k → k) : IsLocallyConstant (fun x => op (f x) (g x)) := by
  obtain ⟨N, hn, fn, a⟩ := hf
  obtain ⟨M, hm, fm, b⟩ := hg
  have := N.finiteIndex_of_finite_quotient
  have := M.finiteIndex_of_finite_quotient
  refine ⟨N ⊓ M, inferInstance, inferInstance, fun x y hy => ?_⟩
  simp only [a x y hy.1, b x y hy.2]

lemma constLC (c : k) : IsLocallyConstant (fun _ : G => c) :=
  ⟨⊤, inferInstance, inferInstance, fun _ _ _ => rfl⟩

def smooth (G k : Type) [Group G] [Field k] : Subalgebra k (G → k) where
  carrier := {f | IsLocallyConstant f}
  add_mem' := fun a b => combine a b (· + ·)
  mul_mem' := fun a b => combine a b (· * ·)
  zero_mem' := constLC 0
  one_mem' := constLC 1
  algebraMap_mem' := fun c => constLC c

variable [Field k] {Q R : Type} [Group Q] [Fintype Q] [Group R] [Fintype R]

omit [Group Q] in
lemma avgPerm (e : Q ≃ Q) (f : Q → k) :
    haarAvg (fun x => f (e x)) = haarAvg f := by
  unfold haarAvg
  rw [Equiv.sum_comp]

lemma avgConst [CharZero k] (c : k) : haarAvg (fun _ : Q => c) = c := by
  have h : (Fintype.card Q : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [haarAvg, nsmul_eq_mul, h]

omit [Group Q] [Group R] in
lemma avgSwap (f : Q → R → k) :
    haarAvg (fun x => haarAvg (f x)) =
    haarAvg (fun y => haarAvg (fun x => f x y)) := by
  unfold haarAvg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

lemma inflate [CharZero k] (p : R →* Q) (hp : Function.Surjective p) (f : Q → k) :
    haarAvg (f ∘ p) = haarAvg f := by
  have a (x : Q) : haarAvg (fun y => f (x * p y)) = haarAvg (f ∘ p) := by
    obtain ⟨z, rfl⟩ := hp x
    simpa [Function.comp_def] using avgPerm (Equiv.mulLeft z) (f ∘ p)
  have b (y : R) : haarAvg (fun x => f (x * p y)) = haarAvg f :=
    avgPerm (Equiv.mulRight (p y)) f
  simpa only [a, b, avgConst] using avgSwap (fun (x : Q) (y : R) => f (x * p y))

omit [Group Q] in
lemma avgMul (c : k) (f : Q → k) :
    haarAvg (fun x => c * f x) = c * haarAvg f := by
  unfold haarAvg
  rw [← Finset.mul_sum, mul_left_comm]

omit [Group Q] in
lemma mulAvg (c : k) (f : Q → k) :
    haarAvg (fun x => f x * c) = haarAvg f * c := by
  unfold haarAvg
  rw [← Finset.sum_mul, mul_assoc]

lemma conv (f g : Q → k) (x : Q) :
    groupConv f g x = haarAvg (fun y => f y * g (y⁻¹ * x)) := rfl

lemma assoc (f g u : Q → k) :
    groupConv (groupConv f g) u = groupConv f (groupConv g u) := by
  funext x
  simp only [conv, ← mulAvg, ← avgMul, mul_assoc]
  refine (avgSwap (fun y z => f z * (g (z⁻¹ * y) * u (y⁻¹ * x)))).trans ?_
  apply congrArg haarAvg
  funext z
  simpa [mul_assoc] using avgPerm (Equiv.mulLeft z⁻¹)
    (fun t => f z * (g t * u (t⁻¹ * (z⁻¹ * x))))

lemma left (h : Q) (f g : Q → k) :
    leftReg h (groupConv f g) = groupConv (leftReg h f) g := by
  funext x
  simpa [leftReg, conv, mul_assoc] using
    (avgPerm (Equiv.mulLeft h⁻¹) (fun y => f y * g (y⁻¹ * (h⁻¹ * x)))).symm

lemma right (h : Q) (f g : Q → k) :
    rightReg h (groupConv f g) = groupConv f (rightReg h g) := by
  funext x
  simp [rightReg, conv, mul_assoc]

lemma central {f : Q → k} (hf : IsClassFn f) (g : Q → k) :
    groupConv f g = groupConv g f := by
  funext x
  rw [conv, conv]
  refine (avgPerm ((Equiv.inv Q).trans (Equiv.mulLeft x))
    (fun y => f y * g (y⁻¹ * x))).symm.trans ?_
  apply congrArg haarAvg
  funext y
  have a : f (x * y⁻¹) = f (y⁻¹ * x) := by
    simpa [mul_assoc] using hf y (y⁻¹ * x)
  simp [mul_assoc, a, mul_comm (g y)]

lemma unitL [DecidableEq Q] [CharZero k] (f : Q → k) :
    groupConv convUnit f = f := by
  funext x
  have h : (Fintype.card Q : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [groupConv, convUnit, ite_mul, h]

lemma scale (d e : k) (f g : Q → k) (x : Q) :
    groupConv (plancherelIdem d f) (plancherelIdem e g) x =
    d * (e * groupConv f g x) := by
  simp only [conv, plancherelIdem, ← avgMul]
  apply congrArg haarAvg
  funext y
  ac_rfl

omit [Group Q] in
lemma avgSum {ι : Type} [Fintype ι] (f : ι → Q → k) :
    haarAvg (fun x => ∑ i, f i x) = ∑ i, haarAvg (f i) := by
  unfold haarAvg
  rw [Finset.sum_comm, Finset.mul_sum]

end Harmonic

open Harmonic

theorem OMA.solution : type_of% @OMA.S_mo_369217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G k _ _
    refine ⟨⟨smooth G k, fun _ => Iff.rfl⟩, ?_, ?_⟩
    · rintro h f ⟨N, hn, fn, a⟩
      refine ⟨⟨N, hn, fn, ?_⟩, ⟨N, hn, fn, ?_⟩⟩
      · intro x n en
        simpa [leftReg, mul_assoc] using a (h⁻¹ * x) n en
      · intro x n en
        simpa [rightReg, mul_assoc] using a (x * h) _ (hn.conj_mem' n en h)
    · intro x y f
      refine ⟨?_, ?_, ?_⟩ <;> funext z <;> simp [leftReg, rightReg, mul_assoc]
  · intro Q R k _ _ _ _ _ _ p hp
    exact inflate p hp
  · intro Q k _ _ _ _ h f
    exact ⟨avgConst 1, avgPerm (Equiv.mulLeft h⁻¹) f,
      avgPerm (Equiv.mulRight h) f, avgPerm (Equiv.inv Q) f⟩
  · intro Q k _ _ _ _ _ h f g u
    refine ⟨assoc f g u, unitL f, ?_, left h f g, right h f g, fun hf => central hf g⟩
    have hc : IsClassFn (convUnit : Q → k) := by
      intro a x
      simp [convUnit, mul_inv_eq_one, mul_eq_left]
    exact (central hc f).symm.trans (unitL f)
  · intro Q k _ _ _ d χ hd hc hs
    have cen (f : Q → k) : groupConv (plancherelIdem d χ) f =
        groupConv f (plancherelIdem d χ) :=
      central (f := plancherelIdem d χ) (fun h x => congrArg (d * ·) (hc h x)) f
    refine ⟨?_, cen, ?_, ?_⟩
    · funext x
      rw [scale, hs]
      simp [plancherelIdem, hd]
    · intro h f
      refine ⟨?_, right h _ _⟩
      rw [cen f, left, cen (leftReg h f)]
    · intro e ψ hz
      funext x
      rw [scale, hz]
      simp
  · intro Q k ι _ _ _ _ _ _ d χ he
    constructor
    · intro f
      calc
        f 1 = groupConv convUnit f 1 := congrFun (unitL f).symm 1
        _ = haarAvg (fun y => ∑ i, d i * (χ i y * f y⁻¹)) := by
          rw [← he, conv]
          simp only [Finset.sum_apply, Finset.sum_mul, plancherelIdem, mul_one, mul_assoc]
        _ = _ := by
          rw [avgSum (fun i y => d i * (χ i y * f y⁻¹))]
          simp only [avgMul]
    · intro h
      simpa [Finset.sum_apply, plancherelIdem, h, convUnit] using congrFun he 1
  · intro Q R k _ _ _ _ _ _ p hp
    have pull (f g : Q → k) :
        groupConv (f ∘ p) (g ∘ p) = (groupConv f g) ∘ p := by
      funext x
      simpa [conv, Function.comp_def] using inflate p hp (fun y => f y * g (y⁻¹ * p x))
    refine ⟨pull, ?_⟩
    intro d χ hi
    exact ⟨(pull (plancherelIdem d χ) (plancherelIdem d χ)).trans
      (congrArg (fun f => f ∘ p) hi), by simp⟩
