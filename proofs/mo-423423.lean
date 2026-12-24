import OMAStatements.S_mo_423423
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_423423

theorem sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_succ]
    rfl

theorem mul_apply' (f g : Series) (n : Nat) :
    Series.mul f g n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  rw [Series.mul, sumFin_eq, Fin.sum_univ_eq_sum_range (fun i => f i * g (n - i))]

theorem shift_mul (f g : Series) (n : Nat) :
    Series.shift (Series.mul f g) n =
      g 0 * Series.shift f n + Series.mul f (Series.shift g) n := by
  simp only [Series.shift, mul_apply']
  rw [Finset.sum_range_succ]
  have h : ∑ i ∈ Finset.range (n + 1), f i * g (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1), f i * g (n - i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have : n + 1 - i = n - i + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [this]
  rw [h, Nat.sub_self]
  ring

theorem rosen_ext (ω η : RosenlichtForm) (h1 : ω.res1 = η.res1) (h2 : ω.reg1 = η.reg1)
    (h3 : ω.res2 = η.res2) (h4 : ω.reg2 = η.reg2) : ω = η := by
  cases ω
  cases η
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem nodal_ext (a b : NodalRing) (h1 : a.p = b.p) (h2 : a.q = b.q) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1 h2
  rfl

theorem cons_shift (f : Series) : Series.cons (f 0) (Series.shift f) = f := by
  funext n
  cases n <;> rfl

theorem zero_mul' (f : Series) (n : Nat) : Series.mul (fun _ => 0) f n = 0 := by
  rw [mul_apply']
  simp

theorem mul_zero' (f : Series) (n : Nat) : Series.mul f (fun _ => 0) n = 0 := by
  rw [mul_apply']
  simp

end OMA.S_mo_423423

open OMA.S_mo_423423 in
theorem OMA.solution : type_of% @OMA.S_mo_423423.main := by
  refine ⟨⟨fun n => ?_, fun n => ?_⟩, fun x y => ?_, fun a b => ⟨?_, ?_⟩,
    ⟨rfl, rfl, fun n => rfl, fun n => ?_⟩, ⟨fun a => ?_, fun ω => ?_⟩,
    ⟨fun α1 β1 α2 β2 h => ?_, fun ω => ⟨fun h => ?_, ?_⟩, fun r => ?_, fun a => ⟨?_, ?_⟩⟩⟩
  · exact mul_zero' _ n
  · exact zero_mul' _ n
  · simp [wedge2]
  · apply rosen_ext
    · rfl
    · rfl
    · simp [poincareRes, NodalRing.add, Series.add, RosenlichtForm.add]
      ring
    · funext n
      simp [poincareRes, NodalRing.add, Series.add, Series.neg, Series.shift, RosenlichtForm.add]
      ring
  · apply rosen_ext
    · simp [poincareRes, NodalRing.mul, RosenlichtForm.smul, mul_apply']
    · funext n
      simp only [poincareRes, NodalRing.mul, RosenlichtForm.smul, Series.add, Series.smul]
      rw [shift_mul]
    · simp [poincareRes, NodalRing.mul, RosenlichtForm.smul, mul_apply']
    · funext n
      simp only [poincareRes, NodalRing.mul, RosenlichtForm.smul, Series.add, Series.smul,
        Series.neg]
      rw [shift_mul, mul_apply', mul_apply']
      simp only [Series.shift, Series.neg, mul_neg, Finset.sum_neg_distrib]
      ring
  · show -(-(0 : Int)) = 0
    simp
  · apply nodal_ext
    · exact cons_shift a.p
    · simp only [poincareResInv, poincareRes, neg_neg]
      funext n
      cases n
      · rfl
      · simp [Series.cons, Series.neg, Series.shift]
  · apply rosen_ext
    · rfl
    · rfl
    · simp [poincareRes, poincareResInv, Series.cons]
    · funext n
      simp [poincareRes, poincareResInv, Series.cons, Series.neg, Series.shift]
  · simp only [regularForm, RosenlichtForm.mk.injEq] at h
    exact ⟨h.2.1, h.2.2.2⟩
  · refine ⟨ω.reg1, ω.reg2, rosen_ext _ _ h rfl ?_ rfl⟩
    have := ω.res_sum
    show ω.res2 = 0
    omega
  · rintro ⟨α, β, rfl⟩
    rfl
  · exact ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩
  · intro h
    refine ⟨Series.shift a.p, Series.neg (Series.shift a.q), rosen_ext _ _ h rfl ?_ rfl⟩
    show -a.q 0 = 0
    rw [← a.glue, h]
    rfl
  · rintro ⟨α, β, h⟩
    have := congrArg RosenlichtForm.res1 h
    exact this
