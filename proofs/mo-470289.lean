import OMAStatements.S_mo_470289
import Mathlib

open OMA.S_mo_470289

namespace OMA.P_mo_470289

def grp {X : Type} (R : GroupData X) : Group X where
  mul := R.mul
  one := R.one
  inv := R.inv
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  inv_mul_cancel := R.mul_left_inv

def cgrp {X : Type} (R : AbGroupData X) : CommGroup X :=
  { grp R.toGroupData with mul_comm := R.mul_comm }

def hom {X Y : Type} [Group X] [Group Y] (f : X → Y)
    (h : ∀ x y, f (x*y) = f x * f y) : X →* Y where
  toFun := f
  map_mul' := h
  map_one' := by
    have e := h 1 1
    rw [one_mul] at e
    apply mul_left_cancel (a := f 1)
    simpa only [mul_one] using e.symm

theorem part1 {G A D : Type} (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M) :
    IsCocycle3 M TD.t ∧
    (∀ (c : G → G → A) (t' : G → G → G → A),
        (∀ g h k,
          RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
                 (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
          RD.mul (RD.mul (TD.iota (t' g h k))
                         (RD.mul (TD.iota (c g h)) (TD.u g h)))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) →
        ∀ g h k, t' g h k = RA.mul (TD.t g h k) (d2 M c g h k)) ∧
    (Cohomologous3 M TD.t (fun _ _ _ => RA.one) ↔
        ∃ c : G → G → A, ∀ g h k,
          RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
                 (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
          RD.mul (RD.mul (TD.iota (c g h)) (TD.u g h))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) := by
  letI : Group G := grp RG
  letI : CommGroup A := cgrp RA
  letI : Group D := grp RD
  let I : A →* D := hom TD.iota TD.iota_mul
  let P (g : G) : D →* D := hom (TD.phi g) (TD.phi_mul g)
  let F (g : G) : A →* A := hom (M.act g) (M.act_prod g)
  let U := TD.u
  let t := TD.t
  have central (a : A) (x : D) : I a * x = x * I a := TD.iota_central a x
  have move (x : D) (a : A) (y : D) : x * (I a * y) = I a * (x * y) := by
    rw [← mul_assoc, ← central, mul_assoc]
  have pi (g : G) (a : A) : P g (I a) = I (F g a) := TD.phi_iota g a
  have pc (g h : G) (x : D) : P g (P h x) = U g h * P (g*h) x * (U g h)⁻¹ := TD.phi_comp g h x
  have s (g h k : G) : P g (U h k) * U g (h*k) = I (t g h k) * (U g h * U (g*h) k) := by
    change RD.mul (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k)) = _
    exact (TD.t_spec g h k).trans (RD.mul_assoc _ _ _)
  have cob (c : G → G → A) (g h k : G) :
      d2 M c g h k = (F g (c h k) * c g (h*k)) * (c g h * c (g*h) k)⁻¹ := by
    change (F g (c h k) * (c (g*h) k)⁻¹) * (c g (h*k) * (c g h)⁻¹) = _
    rw [mul_inv_rev]
    ac_rfl
  have rescale (c : G → G → A) (v : A) (g h k : G) :
      P g (I (c h k) * U h k) * (I (c g (h*k)) * U g (h*k)) =
      (I v * (I (c g h) * U g h)) * (I (c (g*h) k) * U (g*h) k) ↔
      v = t g h k * d2 M c g h k := by
    rw [map_mul, pi]
    simp only [mul_assoc]
    rw [move (P g (U h k)), s g h k, move (U g h)]
    simp only [← mul_assoc, ← map_mul]
    have aa : t g h k * d2 M c g h k * c g h * c (g*h) k =
          F g (c h k) * c g (h*k) * t g h k := by
      rw [cob]
      calc
        _ = (t g h k * (F g (c h k) * c g (h*k))) * ((c g h * c (g*h) k)⁻¹ * (c g h * c (g*h) k)) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel, mul_one]; ac_rfl
    constructor
    · intro e
      have e' := TD.iota_inj _ _ (mul_right_cancel (mul_right_cancel e))
      rw [← aa] at e'
      exact (mul_right_cancel (mul_right_cancel e')).symm
    · intro e
      rw [e, aa]
  refine ⟨?_, ?_, ?_⟩
  · intro g h k l
    let X := P g (P h (U k l) * U h (k*l)) * U g (h*(k*l))
    have e1 : X = I (F g (t h k l)) * (I (t g (h*k) l) * (I (t g h k) * (U g h * (U (g*h) k * U ((g*h)*k) l)))) := by
      dsimp only [X]
      rw [s h k l, map_mul, map_mul, pi]
      simp only [mul_assoc]
      rw [← mul_assoc h k l, s g (h*k) l, move (P g (U h k))]
      rw [← mul_assoc (P g (U h k)), s g h k]
      simp only [mul_assoc]
    have e2 : X = I (t g h (k*l)) * (I (t (g*h) k l) * (U g h * (U (g*h) k * U ((g*h)*k) l))) := by
      dsimp only [X]
      rw [map_mul, pc]
      simp only [mul_assoc]
      rw [s g h (k*l)]
      rw [move (U g h)⁻¹, inv_mul_cancel_left, move (P (g*h) (U k l)), move (U g h)]
      rw [s (g*h) k l, move (U g h)]
      simp only [mul_assoc]
    have e := e1.symm.trans e2
    simp only [← mul_assoc, ← map_mul] at e
    have a := TD.iota_inj _ _ (mul_right_cancel (mul_right_cancel (mul_right_cancel e)))
    change (F g (t h k l) * (t (g*h) k l)⁻¹) * (t g (h*k) l * (t g h (k*l))⁻¹) * t g h k = 1
    calc
      _ = (F g (t h k l) * t g (h*k) l * t g h k) * (t g h (k*l) * t (g*h) k l)⁻¹ := by rw [mul_inv_rev]; ac_rfl
      _ = 1 := by rw [a, mul_inv_cancel]
  · intro c v hv g h k
    exact (rescale c (v g h k) g h k).mp (hv g h k)
  · have invc (c : G → G → A) (g h k : G) : d2 M (fun g h => (c g h)⁻¹) g h k = (d2 M c g h k)⁻¹ := by
      rw [cob, cob]
      simp only [map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm, mul_comm]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun g h => (c g h)⁻¹, fun g h k => ?_⟩
      have e : t g h k = d2 M c g h k := by simpa only [RA.one_mul] using hc g h k
      have r := (rescale (fun g h => (c g h)⁻¹) (1 : A) g h k).mpr (by rw [invc, e, mul_inv_cancel])
      simp only [map_one, one_mul] at r
      exact r
    · rintro ⟨c, hc⟩
      refine ⟨fun g h => (c g h)⁻¹, fun g h k => ?_⟩
      have r := (rescale c (1 : A) g h k).mp (by rw [map_one, one_mul]; exact hc g h k)
      change t g h k = 1 * d2 M (fun g h => (c g h)⁻¹) g h k
      rw [one_mul, invc]
      exact eq_inv_of_mul_eq_one_left r.symm

end OMA.P_mo_470289

theorem OMA.solution : type_of% @OMA.S_mo_470289.main := by
  refine ⟨@OMA.P_mo_470289.part1, ?_, ?_⟩
  · intro G Q A RG RQ RA pi M
    constructor
    · intro f hf g h k l
      simpa only [d3, pullbackMod, inf3, pi.map_mul] using hf (pi.toFun g) (pi.toFun h) (pi.toFun k) (pi.toFun l)
    · rintro f1 f2 ⟨c, hc⟩
      refine ⟨fun g h => c (pi.toFun g) (pi.toFun h), fun g h k => ?_⟩
      simpa only [d2, pullbackMod, inf3, pi.map_mul] using hc (pi.toFun g) (pi.toFun h) (pi.toFun k)
  · refine ⟨?_, ?_, ?_⟩
    · change ∀ g h k l : Bool, d3 trivialZ2Mod z2GenCocycle3 g h k l = z2Group.one
      decide
    · change ¬ ∃ c : Bool → Bool → Bool, ∀ g h k, z2GenCocycle3 g h k = z2Group.mul z2Group.one (d2 trivialZ2Mod c g h k)
      decide
    · refine ⟨fun a b => (a.val % 2 == 1) && (b.val / 2 == 1), ?_⟩
      decide
