import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Second Bianchi identity for the chart formulas, by the matrix form of the curvature.

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

variable {n : ℕ}

lemma cd_curv {f g : Model n → ℝ} {p q r s : Fin n → Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : ∀ b, DifferentiableAt ℝ (p b) x) (hq : ∀ b, DifferentiableAt ℝ (q b) x)
    (hr : ∀ b, DifferentiableAt ℝ (r b) x) (hs : ∀ b, DifferentiableAt ℝ (s b) x) (l : Fin n) :
    coordinateDerivative l (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x =
      coordinateDerivative l f x - coordinateDerivative l g x +
        ∑ b, ((p b x * coordinateDerivative l (q b) x + coordinateDerivative l (p b) x * q b x) -
          (r b x * coordinateDerivative l (s b) x + coordinateDerivative l (r b) x * s b x)) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x = _ :=
    ((hf.hasFDerivAt.sub hg.hasFDerivAt).add (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => ((hp b).hasFDerivAt.mul (hq b).hasFDerivAt).sub
        ((hr b).hasFDerivAt.mul (hs b).hasFDerivAt)))).fderiv
  rw [h', add_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

theorem main : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro n U G hU hG hs hp x hx a l i j k
  have h := And.intro hU (And.intro hG (And.intro hs hp))
  have sm := fun a i j => loc_chr_smooth h a i j
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff hU (sm a b c) hx
  have dD : ∀ l a b c, DifferentiableAt ℝ
      (fun y => coordinateDerivative l (fun z => christoffel G z a b c) y) x :=
    fun l a b c => cd_diff hU (cd_smooth hU (sm a b c) l) hx
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ i a b, g i a b =
    christoffel G x a i b := ⟨fun i a b => christoffel G x a i b, fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i a b, d l i a b =
    coordinateDerivative l (fun y => christoffel G y a i b) x :=
      ⟨fun l i a b => coordinateDerivative l (fun y => christoffel G y a i b) x, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i j a b, e l i j a b =
    coordinateDerivative l (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x :=
      ⟨fun l i j a b => coordinateDerivative l
        (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x,
        fun _ _ _ _ _ => rfl⟩
  have es : ∀ l i j, e l i j = e i l j := by
    intro l i j
    ext a b
    rw [he, he]
    exact cd_comm hU (sm a j b) hx i l
  have hO : ∀ i j a b, curvature G x a i j b = (d i j - d j i + (g i * g j - g j * g i)) a b := by
    intro i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, curvature,
      Finset.sum_sub_distrib]
  have hdO : ∀ l i j a b, coordinateDerivative l (fun y => curvature G y a i j b) x =
      (e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) a b := by
    intro l i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, he,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact cd_curv (dD i a j b) (dD j a i b) (fun c => dC a i c) (fun c => dC c j b)
      (fun c => dC a j c) (fun c => dC c i b) l
  have hc : ∀ l i j, covariantCurvature G x a l i j k =
      ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) a k -
        ∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k) := by
    intro l i j
    unfold covariantCurvature
    have key : ∀ X Y Z : Matrix (Fin n) (Fin n) ℝ, (X + (Y * Z - Z * Y)) a k =
        X a k + ∑ b, (Y a b * Z b k - Z a b * Y b k) := by
      intro X Y Z
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    rw [hdO, key]
    refine Eq.trans (congrArg _ ?_) (add_sub_assoc _ _ _).symm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hO, ← hO, hg, hg]
    ring
  have hz : (∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k)) +
      (∑ b, (christoffel G x b i j * curvature G x a b l k +
          christoffel G x b i l * curvature G x a j b k)) +
      (∑ b, (christoffel G x b j l * curvature G x a b i k +
          christoffel G x b j i * curvature G x a l b k)) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [loc_chr_symm h hx b i l, loc_chr_symm h hx b j l, loc_chr_symm h hx b j i,
      curv_anti x a j b k, curv_anti x a i b k, curv_anti x a l b k]
    ring
  have hm : ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) +
      ((e i j l - e i l j + (g j * d i l + d i j * g l - (g l * d i j + d i l * g j))) +
        (g i * (d j l - d l j + (g j * g l - g l * g j)) -
          (d j l - d l j + (g j * g l - g l * g j)) * g i)) +
      ((e j l i - e j i l + (g l * d j i + d j l * g i - (g i * d j l + d j i * g l))) +
        (g j * (d l i - d i l + (g l * g i - g i * g l)) -
          (d l i - d i l + (g l * g i - g i * g l)) * g j)) = 0 := by
    rw [es l i j, es l j i, es i j l]
    noncomm_ring
  have hm' := congrFun (congrFun hm a) k
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply] at hm'
  rw [hc, hc, hc]
  linarith

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1_H1.main
