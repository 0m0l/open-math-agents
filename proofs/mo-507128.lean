import OMAStatements.S_mo_507128
import Mathlib

open OMA.S_mo_507128
open Polynomial TrivSqZeroExt

namespace OMA.P_mo_507128

abbrev Z := {z : ℂ // z ≠ 2}
abbrev D := TrivSqZeroExt ℂ ℂ
abbrev T := ℂ[X] × (Z → D)

noncomputable def p : T →+* ℂ[X] := RingHom.fst _ _
noncomputable def e (z : ℂ) : T →+* ℂ := (evalRingHom z).comp p
def q (z : Z) : T →+* ℂ where
  toFun x := (x.2 z).fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def R : Subring T where
  carrier := {x | e 1 x = e 0 x ∧ ∀ z : Z, q z x = e z x}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    exact ⟨by simp [ha.1, hb.1], fun z => by simp [ha.2 z, hb.2 z]⟩
  mul_mem' {a b} ha hb := by
    exact ⟨by simp [ha.1, hb.1], fun z => by simp [ha.2 z, hb.2 z]⟩
  neg_mem' {a} ha := ⟨by simp [ha.1], fun z => by simp [ha.2 z]⟩

noncomputable instance : Algebra R T := R.subtype.toAlgebra
instance : FaithfulSMul R T where
  eq_of_smul_eq_smul {a b} h := by
    apply Subtype.ext
    have h' := h (1 : T)
    change (a : T) * 1 = (b : T) * 1 at h'
    simpa only [mul_one] using h' 

noncomputable def liftP : ℂ[X] →+* T where
  toFun f := (f, fun z => inl (f.eval (z : ℂ)))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_mul' f g := by ext <;> simp

@[simp] theorem e_lift (z : ℂ) (f : ℂ[X]) : e z (liftP f) = f.eval (z : ℂ) := rfl
@[simp] theorem q_lift (z : Z) (f : ℂ[X]) : q z (liftP f) = f.eval (z : ℂ) := rfl

def W (c : ℂ) : Submodule R T where
  carrier := {x | e 1 x = c * e 0 x ∧ ∀ z : Z, q z x = e z x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [map_add, ha.1, hb.1, mul_add],
    fun z => by simp [ha.2 z, hb.2 z]⟩
  smul_mem' r x hx := by
    change e 1 x = c * e 0 x ∧ _ at hx
    change e 1 ((r : T) * x) = c * e 0 ((r : T) * x) ∧ _
    exact ⟨by rw [map_mul, map_mul, r.property.1, hx.1]; ring,
      fun z => by change q z ((r : T) * x) = e z ((r : T) * x)
                  rw [map_mul, map_mul, r.property.2 z, hx.2 z]⟩

theorem winv : W 2 * W (1/2) = 1 := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    apply Submodule.mem_one.mpr
    refine ⟨⟨x*y, ?_⟩, rfl⟩
    exact ⟨by rw [map_mul, map_mul, hx.1, hy.1]; ring,
      fun z => by rw [map_mul, map_mul, hx.2 z, hy.2 z]⟩
  · rw [Submodule.one_le]
    let a : ℂ[X] := 1 + X
    let b : ℂ[X] := X * (X - 1)
    let c : ℂ[X] := C (1/6) * (6 - 3 * X + b)
    let d : ℂ[X] := C (1/6) * (2 - X)
    have ha : liftP a ∈ W 2 := ⟨by norm_num [a], by simp⟩
    have hb : liftP b ∈ W 2 := ⟨by norm_num [b], by simp⟩
    have hc : liftP c ∈ W (1/2) := ⟨by norm_num [c,b], by simp⟩
    have hd : liftP d ∈ W (1/2) := ⟨by norm_num [d], by simp⟩
    have h : a*c+b*d = 1 := by
      dsimp [a,b,c,d]
      calc
        _ = C (1/6 : ℂ) * 6 := by ring
        _ = 1 := by rw [← map_ofNat C, ← map_mul, ← map_one C]; norm_num
    have hh := Submodule.add_mem _ (Submodule.mul_mem_mul ha hc) (Submodule.mul_mem_mul hb hd)
    rwa [← map_mul, ← map_mul, ← map_add, h, map_one] at hh

theorem root_or_const (f : ℂ[X]) (hf : f.eval 1 = f.eval 0) :
    (∃ z : Z, f.eval (z : ℂ) = 0) ∨ ∃ k : ℂ, k ≠ 0 ∧ f = C k := by
  classical
  by_cases hz : ∃ z : Z, f.eval (z : ℂ) = 0
  · exact Or.inl hz
  right
  have hne : f ≠ 0 := fun h => hz ⟨⟨0, by norm_num⟩, by simp [h]⟩
  have hr : ∀ a ∈ f.roots, a = 2 := by
    intro a ha
    by_contra h
    exact hz ⟨⟨a,h⟩, isRoot_of_mem_roots ha⟩
  have hpow : f = C f.leadingCoeff * (X - C 2) ^ f.roots.card := by
    nth_rw 1 [(IsAlgClosed.splits f).eq_prod_roots]
    rw [Multiset.eq_replicate_card.mpr hr, Multiset.map_replicate, Multiset.prod_replicate, Multiset.card_replicate]
  have hh : f.leadingCoeff * (-1 : ℂ)^f.roots.card =
      f.leadingCoeff * (-2 : ℂ)^f.roots.card := by
    calc
      _ = f.eval 1 := by simpa [show (1:ℂ)-2 = -1 by norm_num] using (congrArg (eval (1 : ℂ)) hpow).symm
      _ = f.eval 0 := hf
      _ = _ := by simpa using congrArg (eval (0 : ℂ)) hpow
  have he := mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hne) hh
  have hn := congrArg norm he
  simp only [norm_pow, norm_neg, norm_one, one_pow, Complex.norm_two] at hn
  have hn0 : f.roots.card = 0 := by
    by_contra hc
    have := one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) hc
    linarith
  exact ⟨_, leadingCoeff_ne_zero.mpr hne, by simpa [hn0] using hpow⟩

theorem total (r : R) : IsUnit r ∨ ∃ s : R, s ≠ 0 ∧ r*s = 0 := by
  classical
  rcases root_or_const (p r) r.property.1 with ⟨z,hz⟩ | ⟨k,hk,hp⟩
  · right
    let s : R := ⟨(0, fun w => if w = z then inr 1 else 0),
      ⟨by simp [e,p], fun w => by
        change (if w = z then (inr 1 : D) else 0).fst = eval (w : ℂ) (0 : ℂ[X])
        by_cases h : w = z <;> simp [h]⟩⟩
    refine ⟨s, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun x : R => ((x : T).2 z).snd) h
      simpa [s] using h'
    · apply Subtype.ext
      apply Prod.ext
      · simp [s]
      · funext w
        by_cases h : w = z
        · subst w
          have hq : q z r = 0 := (r.property.2 z).trans hz
          apply TrivSqZeroExt.ext <;> simp [s, q] at hq ⊢
          exact hq
        · simp [s,h]
  · left
    have hu (w : Z) : IsUnit ((r : T).2 w) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      change IsUnit (q w r)
      rw [r.property.2 w]
      change IsUnit (eval (w : ℂ) (p r))
      rw [hp, eval_C]
      exact hk.isUnit
    let t : T := (C k⁻¹, fun w => ↑((hu w).unit⁻¹))
    have ht (w : Z) : q w t = k⁻¹ := by
      have h := congrArg TrivSqZeroExt.fst ((hu w).unit.mul_inv)
      change q w r * q w t = 1 at h
      rw [r.property.2 w] at h
      change eval (w : ℂ) (p r) * q w t = 1 at h
      rw [hp, eval_C] at h
      exact eq_inv_of_mul_eq_one_right h
    have htm : t ∈ R := ⟨by simp [e,p,t], fun w => by rw [ht]; change k⁻¹ = eval (w:ℂ) (C k⁻¹); simp⟩
    refine IsUnit.of_mul_eq_one ⟨t,htm⟩ ?_
    apply Subtype.ext
    apply Prod.ext
    · change p r * C k⁻¹ = 1
      rw [hp, ← map_mul, mul_inv_cancel₀ hk, map_one]
    · funext w
      exact (hu w).unit.mul_inv

noncomputable def t : T := liftP (X - C 2)

theorem t_inj : Function.Injective (fun x : T => x*t) := by
  intro x y h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    exact mul_right_cancel₀ (X_sub_C_ne_zero 2) h'
  · funext z
    have hu : IsUnit (t.2 z) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      change IsUnit (eval (z : ℂ) (X - C 2))
      simpa using (sub_ne_zero.mpr z.property).isUnit
    exact hu.mul_right_cancel (congrArg (fun a : T => a.2 z) h)

noncomputable def mapW : W 2 →ₗ[R] R where
  toFun x := ⟨x.1*t, ⟨by rw [map_mul, map_mul, x.property.1]; norm_num [t]; ring,
    fun z => by rw [map_mul, map_mul, x.property.2 z, t, q_lift, e_lift]⟩⟩
  map_add' x y := Subtype.ext (by change (x.1+y.1)*t = x.1*t+y.1*t; ring)
  map_smul' r x := Subtype.ext (by change ((r:T)*x.1)*t = (r:T)*(x.1*t); ring)

end OMA.P_mo_507128

open OMA.P_mo_507128

set_option synthInstance.maxHeartbeats 300000 in
theorem OMA.solution : type_of% @OMA.S_mo_507128.main := by
  classical
  refine ⟨R, inferInstance, total, ?_⟩
  let I : Ideal R := LinearMap.range mapW
  have hI : I ≠ ⊤ := by
    intro h
    have hh : (1:R) ∈ I := h ▸ trivial
    obtain ⟨x,hx⟩ := hh
    have he := congrArg (fun r : R => e 2 r) hx
    simp [mapW, t] at he
  let u : (Submodule R T)ˣ := ⟨W 2, W (1/2), winv, (Submodule.mul_comm _ _).trans winv⟩
  have hi : Module.Invertible R u := Module.Invertible.left (Submodule.tensorInvEquiv (R := ↥R) (A := T) u)
  have hW : Module.Invertible R (W 2) := hi
  letI := hW
  exact ⟨I,hI, Module.Invertible.congr (LinearEquiv.ofInjective mapW (fun x y h => Subtype.ext (t_inj (congrArg Subtype.val h))))⟩
