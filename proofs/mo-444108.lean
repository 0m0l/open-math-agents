import OMAStatements.S_mo_444108
import Mathlib

open OMA.S_mo_444108
open Finset
open scoped BigOperators

namespace OMA.P_mo_444108

lemma fs {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

lemma kernel (X : Simp2) (f g : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X f g x = ∑ a, ∑ b, f a * g b * mult X a b x := by
  unfold conv mult
  simp_rw [fs, Finset.mul_sum]
  calc
    _ = ∑ t : Fin X.n2, ∑ a : Fin X.n1, ∑ b : Fin X.n1,
      f a * g b * (delta (X.d1 t) x * (delta a (X.d0 t) * delta b (X.d2 t))) := by
        apply Finset.sum_congr rfl
        intro t _
        symm
        calc
          _ = ∑ a, delta a (X.d0 t) * (∑ b, delta b (X.d2 t) *
            (delta (X.d1 t) x * (f a * g b))) := by
              simp_rw [Finset.mul_sum]
              congr 1
              funext a
              congr 1
              funext b
              ring
          _ = _ := by simp [delta, ite_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]

lemma expandL (X : Simp2) (f g h : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X (conv X f g) h x =
      ∑ a, ∑ b, ∑ c, (f a * g b * h c) *
        (∑ u, mult X a b u * mult X u c x) := by
  rw [kernel]
  simp_rw [kernel X f g, Finset.sum_mul]
  calc
    _ = ∑ u, ∑ a, ∑ b, ∑ c,
           f a * g b * mult X a b u * h c * mult X u c x := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ u, ∑ c,
           f a * g b * mult X a b u * h c * mult X u c x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      congr 1
      funext c
      congr 1
      funext u
      ring

lemma expandR (X : Simp2) (f g h : Fin X.n1 → Int) (x : Fin X.n1) :
    conv X f (conv X g h) x =
      ∑ a, ∑ b, ∑ c, (f a * g b * h c) *
        (∑ v, mult X a v x * mult X b c v) := by
  rw [kernel]
  simp_rw [kernel X g h, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  congr 1
  funext c
  congr 1
  funext v
  ring

lemma assoc_iff (X : Simp2) :
    (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h)) ↔
      IsTwoSegalCount X := by
  constructor
  · intro H a b c x
    have Hx := congrFun (H (delta a) (delta b) (delta c)) x
    rw [expandL, expandR] at Hx
    simpa [fs, delta, ite_mul, mul_ite] using Hx
  · intro H f g h
    funext x
    rw [expandL, expandR]
    unfold IsTwoSegalCount at H
    simp_rw [← fs, H]

lemma repr_iff (X : Simp2) :
    (∀ f g : Fin X.n1 → Int, leftMul X (conv X f g) = fun h => leftMul X f (leftMul X g h)) ↔
      (∀ f g h : Fin X.n1 → Int, conv X (conv X f g) h = conv X f (conv X g h)) := by
  constructor
  · intro H f g h
    exact congrFun (H f g) h
  · intro H f g
    funext h
    exact H f g h

lemma nerve_formula (M : FinMonoid) (f g : Fin M.n → Int) (x : Fin M.n) :
    conv (nerveSimp2 M) f g x = ∑ a, ∑ b, delta (M.mul a b) x * (f a * g b) := by
  change finSum (fun t : Fin (M.n * M.n) =>
    delta (M.mul (finFst t) (finSnd t)) x * (f (finFst t) * g (finSnd t))) = _
  rw [fs]
  calc
    _ = ∑ p : Fin M.n × Fin M.n, delta (M.mul p.1 p.2) x * (f p.1 * g p.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun t => rfl)
    _ = _ := Fintype.sum_prod_type _

lemma nerve_mult (M : FinMonoid) (a b x : Fin M.n) :
    mult (nerveSimp2 M) a b x = delta (M.mul a b) x := by
  change conv (nerveSimp2 M) (delta a) (delta b) x = _
  exact (nerve_formula M (delta a) (delta b) x).trans (by
    simp [delta, ite_mul, mul_ite])

lemma nerve_count (M : FinMonoid) (a b c x : Fin M.n) :
    finSum (fun u : Fin M.n => mult (nerveSimp2 M) a b u * mult (nerveSimp2 M) u c x) =
    finSum (fun v : Fin M.n => mult (nerveSimp2 M) a v x * mult (nerveSimp2 M) b c v) := by
  calc
    _ = ∑ u : Fin M.n, delta (M.mul a b) u * delta (M.mul u c) x := by
      rw [fs]
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg₂ (· * ·) (nerve_mult M a b u) (nerve_mult M u c x)
    _ = delta (M.mul (M.mul a b) c) x := by
      simp only [delta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    _ = ∑ v : Fin M.n, delta (M.mul a v) x * delta (M.mul b c) v := by
      rw [M.mul_assoc]
      simp [delta, ite_mul, mul_ite]
    _ = _ := by
      rw [fs]
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg₂ (· * ·) (nerve_mult M a v x).symm (nerve_mult M b c v).symm

lemma nerve_assoc (M : FinMonoid) : IsTwoSegalCount (nerveSimp2 M) :=
  fun a b c x => nerve_count M a b c x

lemma nerve_unitL (M : FinMonoid) (f : Fin M.n → Int) (x : Fin M.n) :
    conv (nerveSimp2 M) (delta M.e) f x = f x :=
  (nerve_formula M (delta M.e) f x).trans (by
    simp [delta, ite_mul, mul_ite, M.one_mul])

lemma nerve_unitR (M : FinMonoid) (f : Fin M.n → Int) (x : Fin M.n) :
    conv (nerveSimp2 M) f (delta M.e) x = f x :=
  (nerve_formula M f (delta M.e) x).trans (by
    simp [delta, ite_mul, mul_ite, M.mul_one])

lemma nerve_unit (M : FinMonoid) (f : Fin M.n → Int) :
    conv (nerveSimp2 M) (delta M.e) f = f ∧
    conv (nerveSimp2 M) f (delta M.e) = f :=
  ⟨funext (nerve_unitL M f), funext (nerve_unitR M f)⟩

end OMA.P_mo_444108

open OMA.P_mo_444108

theorem OMA.solution : type_of% @OMA.S_mo_444108.main := by
  refine ⟨?_, assoc_iff, repr_iff, ?_, by decide, ?_⟩
  · intro X f1 f2 g1 g2 c
    refine ⟨?_, ?_, ?_, ?_, fun a b x => rfl⟩ <;>
      funext x <;> simp only [conv, fnAdd, fnSmul, fs, ← Finset.sum_add_distrib,
        Finset.mul_sum, add_mul, mul_add] <;>
      congr 1 <;> funext t <;> ring
  · intro M
    exact ⟨(assoc_iff _).mpr (nerve_assoc M), nerve_unit M⟩
  · have hn : ¬ (∀ f g h : Fin nonAssocSimp2.n1 → Int,
          conv nonAssocSimp2 (conv nonAssocSimp2 f g) h =
          conv nonAssocSimp2 f (conv nonAssocSimp2 g h)) := by
      intro H
      let a : Fin nonAssocSimp2.n1 := ⟨0, by decide⟩
      let b : Fin nonAssocSimp2.n1 := ⟨2, by decide⟩
      have he := congrFun (H (delta a) (delta a) (delta a)) b
      exact (by decide : conv nonAssocSimp2 (conv nonAssocSimp2 (delta a) (delta a)) (delta a) b ≠
        conv nonAssocSimp2 (delta a) (conv nonAssocSimp2 (delta a) (delta a)) b) he
    exact ⟨hn, fun H => hn ((repr_iff _).mp H)⟩
