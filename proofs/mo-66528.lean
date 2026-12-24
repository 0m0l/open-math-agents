import OMAStatements.S_mo_66528
import Mathlib

namespace OMA.P_mo_66528

open OMA.S_mo_66528

private def icoFu (p : ℂ × ℂ) : ℂ :=
  11 * p.1 ^ 10 * p.2 + 66 * p.1 ^ 5 * p.2 ^ 6 - p.2 ^ 11

private def icoFv (p : ℂ × ℂ) : ℂ :=
  p.1 ^ 11 + 66 * p.1 ^ 6 * p.2 ^ 5 - 11 * p.1 * p.2 ^ 10

private def icoFuu (p : ℂ × ℂ) : ℂ :=
  110 * p.1 ^ 9 * p.2 + 330 * p.1 ^ 4 * p.2 ^ 6

private def icoFuv (p : ℂ × ℂ) : ℂ :=
  11 * p.1 ^ 10 + 396 * p.1 ^ 5 * p.2 ^ 5 - 11 * p.2 ^ 10

private def icoFvv (p : ℂ × ℂ) : ℂ :=
  330 * p.1 ^ 6 * p.2 ^ 4 - 110 * p.1 * p.2 ^ 9

private def icoHu (p : ℂ × ℂ) : ℂ :=
  -20 * p.1 ^ 19 + 228 * (15 * p.1 ^ 14 * p.2 ^ 5 - 5 * p.1 ^ 4 * p.2 ^ 15) -
    4940 * p.1 ^ 9 * p.2 ^ 10

private def icoHv (p : ℂ × ℂ) : ℂ :=
  -20 * p.2 ^ 19 + 228 * (5 * p.1 ^ 15 * p.2 ^ 4 - 15 * p.1 ^ 5 * p.2 ^ 14) -
    4940 * p.1 ^ 10 * p.2 ^ 9

private lemma hasDerivAt_icoF_u (u v : ℂ) :
    HasDerivAt (fun x : ℂ => icoF (x, v)) (icoFu (u, v)) u := by
  have : (fun x : ℂ => icoF (x, v)) = fun x => x ^ 11 * v + 11 * x ^ 6 * v ^ 6 - x * v ^ 11 := by
    ext x; simp [icoF]; ring
  rw [this]
  have hd := (((hasDerivAt_pow 11 u).mul_const v).add
    (((hasDerivAt_pow 6 u).const_mul 11).mul_const (v ^ 6))).sub
    ((hasDerivAt_id u).mul_const (v ^ 11))
  exact hd.congr_deriv (by dsimp only [icoFu]; ring)

private lemma hasDerivAt_icoF_v (u v : ℂ) :
    HasDerivAt (fun y : ℂ => icoF (u, y)) (icoFv (u, v)) v := by
  have : (fun y : ℂ => icoF (u, y)) = fun y => u ^ 11 * y + 11 * u ^ 6 * y ^ 6 - u * y ^ 11 := by
    ext y; simp [icoF]; ring
  rw [this]
  have hd := (((hasDerivAt_id v).const_mul (u ^ 11)).add
    ((hasDerivAt_pow 6 v).const_mul (11 * u ^ 6))).sub
    ((hasDerivAt_pow 11 v).const_mul u)
  exact hd.congr_deriv (by dsimp only [icoFv]; ring)

private lemma hasDerivAt_icoFu_u (u v : ℂ) :
    HasDerivAt (fun x : ℂ => icoFu (x, v)) (icoFuu (u, v)) u := by
  have hd := (((hasDerivAt_pow 10 u).const_mul 11).mul_const v |>.add
    (((hasDerivAt_pow 5 u).const_mul 66).mul_const (v ^ 6))).sub_const (v ^ 11)
  exact hd.congr_deriv (by dsimp only [icoFuu]; ring)

private lemma hasDerivAt_icoFu_v (u v : ℂ) :
    HasDerivAt (fun y : ℂ => icoFu (u, y)) (icoFuv (u, v)) v := by
  have hd := (((hasDerivAt_id v).const_mul (11 * u ^ 10)).add
    ((hasDerivAt_pow 6 v).const_mul (66 * u ^ 5))).sub (hasDerivAt_pow 11 v)
  exact hd.congr_deriv (by dsimp only [icoFuv]; ring)

private lemma hasDerivAt_icoFv_u (u v : ℂ) :
    HasDerivAt (fun x : ℂ => icoFv (x, v)) (icoFuv (u, v)) u := by
  have hfun : (fun x : ℂ => icoFv (x, v)) = fun x => x ^ 11 + 66 * x ^ 6 * v ^ 5 - 11 * v ^ 10 * x := by
    ext x; dsimp only [icoFv]; ring
  rw [hfun]
  have hd := ((hasDerivAt_pow 11 u).add
    (((hasDerivAt_pow 6 u).const_mul 66).mul_const (v ^ 5))).sub
    ((hasDerivAt_id u).const_mul (11 * v ^ 10))
  exact hd.congr_deriv (by dsimp only [icoFuv]; ring)

private lemma hasDerivAt_icoFv_v (u v : ℂ) :
    HasDerivAt (fun y : ℂ => icoFv (u, y)) (icoFvv (u, v)) v := by
  have hfun : (fun y : ℂ => icoFv (u, y)) = fun y => u ^ 11 + (66 * u ^ 6 * y ^ 5 - 11 * u * y ^ 10) := by
    ext y; dsimp only [icoFv]; ring
  rw [hfun]
  have hd := (((hasDerivAt_pow 5 v).const_mul (66 * u ^ 6)).sub
    ((hasDerivAt_pow 10 v).const_mul (11 * u))).const_add (u ^ 11)
  exact hd.congr_deriv (by dsimp only [icoFvv]; ring)

private lemma hasDerivAt_icoH_u (u v : ℂ) :
    HasDerivAt (fun x : ℂ => icoH (x, v)) (icoHu (u, v)) u := by
  have : (fun x : ℂ => icoH (x, v)) =
      fun x => -x ^ 20 - v ^ 20 + 228 * x ^ 15 * v ^ 5 - 228 * x ^ 5 * v ^ 15 - 494 * x ^ 10 * v ^ 10 := by
    ext x; simp [icoH]; ring
  rw [this]
  have hd := (((((hasDerivAt_pow 20 u).neg.sub_const (v ^ 20)).add
    (((hasDerivAt_pow 15 u).const_mul 228).mul_const (v ^ 5))).sub
    (((hasDerivAt_pow 5 u).const_mul 228).mul_const (v ^ 15))).sub
    (((hasDerivAt_pow 10 u).const_mul 494).mul_const (v ^ 10)))
  exact hd.congr_deriv (by dsimp only [icoHu]; ring)

private lemma hasDerivAt_icoH_v (u v : ℂ) :
    HasDerivAt (fun y : ℂ => icoH (u, y)) (icoHv (u, v)) v := by
  have : (fun y : ℂ => icoH (u, y)) =
      fun y => -u ^ 20 - y ^ 20 + 228 * u ^ 15 * y ^ 5 - 228 * u ^ 5 * y ^ 15 - 494 * u ^ 10 * y ^ 10 := by
    ext y; simp [icoH]; ring
  rw [this]
  have hd := (((((hasDerivAt_pow 20 v).neg.const_add (-u ^ 20)).add
    ((hasDerivAt_pow 5 v).const_mul (228 * u ^ 15))).sub
    ((hasDerivAt_pow 15 v).const_mul (228 * u ^ 5))).sub
    ((hasDerivAt_pow 10 v).const_mul (494 * u ^ 10)))
  exact hd.congr_deriv (by dsimp only [icoHv]; ring)

private lemma hess_eq_icoH (p : ℂ × ℂ) :
    icoFuu p * icoFvv p - icoFuv p ^ 2 = 121 * icoH p := by
  simp only [icoFuu, icoFvv, icoFuv, icoH]; ring

private lemma jac_eq_icoT (p : ℂ × ℂ) :
    icoFu p * icoHv p - icoFv p * icoHu p = 20 * icoT p := by
  simp only [icoFu, icoFv, icoHu, icoHv, icoT]; ring

private lemma hasDerivAt_comp2 {F : ℂ × ℂ → ℂ} {Fu Fv : ℂ × ℂ → ℂ}
    (hF : ∀ x y : ℂ, DifferentiableAt ℂ F (x, y) ∧
      HasDerivAt (fun s => F (s, y)) (Fu (x, y)) x ∧
      HasDerivAt (fun t => F (x, t)) (Fv (x, y)) y)
    (α β : ℂ) (x y : ℂ) (g1 g2 : ℂ → ℂ) (hg1 : HasDerivAt g1 α 0) (hg2 : HasDerivAt g2 β 0)
    (hg10 : g1 0 = x) (hg20 : g2 0 = y) :
    HasDerivAt (fun t => F (g1 t, g2 t)) (Fu (x, y) * α + Fv (x, y) * β) 0 := by
  have hd := (hF x y).1.hasFDerivAt
  have h1 : HasDerivAt (fun t => (g1 t, g2 t)) (α, β) 0 := hg1.prodMk hg2
  have hd' : HasFDerivAt F (fderiv ℂ F (x, y)) (g1 0, g2 0) := by rwa [hg10, hg20]
  have hcomp := hd'.comp_hasDerivAt (0 : ℂ) h1
  have heq1 : (fderiv ℂ F (x, y)) (1, 0) = Fu (x, y) := by
    have ht : HasDerivAt (fun s => F (s, y)) ((fderiv ℂ F (x, y)) (1, 0)) x :=
      hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    exact ht.unique (hF x y).2.1
  have heq2 : (fderiv ℂ F (x, y)) (0, 1) = Fv (x, y) := by
    have ht : HasDerivAt (fun t => F (x, t)) ((fderiv ℂ F (x, y)) (0, 1)) y :=
      hd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    exact ht.unique (hF x y).2.2
  have hlin : (fderiv ℂ F (x, y)) (α, β) = Fu (x, y) * α + Fv (x, y) * β := by
    have hsplit : (α, β) = α • ((1 : ℂ), (0 : ℂ)) + β • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [hsplit, map_add, map_smul, map_smul, heq1, heq2, smul_eq_mul, smul_eq_mul]; ring
  exact hcomp.congr_deriv hlin

private lemma covar_icoH_icoT {A B C D : ℂ} (hdet : A * D - B * C = 1)
    (hF_inv : ∀ p : ℂ × ℂ, icoF (act2 A B C D p) = icoF p) :
    (∀ p : ℂ × ℂ, icoH (act2 A B C D p) = icoH p) ∧
    (∀ p : ℂ × ℂ, icoT (act2 A B C D p) = icoT p) := by
  have hdiffF : ∀ x y : ℂ, DifferentiableAt ℂ icoF (x, y) ∧
      HasDerivAt (fun s => icoF (s, y)) (icoFu (x, y)) x ∧
      HasDerivAt (fun t => icoF (x, t)) (icoFv (x, y)) y := by
    intro x y
    refine ⟨?_, hasDerivAt_icoF_u x y, hasDerivAt_icoF_v x y⟩
    unfold icoF; fun_prop
  have hdiffFu : ∀ x y : ℂ, DifferentiableAt ℂ icoFu (x, y) ∧
      HasDerivAt (fun s => icoFu (s, y)) (icoFuu (x, y)) x ∧
      HasDerivAt (fun t => icoFu (x, t)) (icoFuv (x, y)) y := by
    intro x y
    refine ⟨?_, hasDerivAt_icoFu_u x y, hasDerivAt_icoFu_v x y⟩
    unfold icoFu; fun_prop
  have hdiffFv : ∀ x y : ℂ, DifferentiableAt ℂ icoFv (x, y) ∧
      HasDerivAt (fun s => icoFv (s, y)) (icoFuv (x, y)) x ∧
      HasDerivAt (fun t => icoFv (x, t)) (icoFvv (x, y)) y := by
    intro x y
    refine ⟨?_, hasDerivAt_icoFv_u x y, hasDerivAt_icoFv_v x y⟩
    unfold icoFv; fun_prop
  have hdiffH : ∀ x y : ℂ, DifferentiableAt ℂ icoH (x, y) ∧
      HasDerivAt (fun s => icoH (s, y)) (icoHu (x, y)) x ∧
      HasDerivAt (fun t => icoH (x, t)) (icoHv (x, y)) y := by
    intro x y
    refine ⟨?_, hasDerivAt_icoH_u x y, hasDerivAt_icoH_v x y⟩
    unfold icoH; fun_prop
  have hgradF_u : ∀ u v : ℂ,
      icoFu (act2 A B C D (u, v)) * A + icoFv (act2 A B C D (u, v)) * C = icoFu (u, v) := by
    intro u v
    have hL := hasDerivAt_comp2 hdiffF A C (A * u + B * v) (C * u + D * v)
      (fun t => A * (u + t) + B * v) (fun t => C * (u + t) + D * v)
      (by simpa using ((hasDerivAt_id 0).const_add u).const_mul A |>.add_const (B * v))
      (by simpa using ((hasDerivAt_id 0).const_add u).const_mul C |>.add_const (D * v))
      (by ring) (by ring)
    have hfeq : (fun t => icoF (A * (u + t) + B * v, C * (u + t) + D * v)) =
        (fun t => icoF (u + t, v)) := by
      ext t; exact hF_inv (u + t, v)
    rw [hfeq] at hL
    have hR : HasDerivAt (fun t => icoF (u + t, v)) (icoFu (u, v)) 0 :=
      (hasDerivAt_comp2 hdiffF 1 0 u v (fun t => u + t) (fun _ => v)
        (by simpa using (hasDerivAt_id (0 : ℂ)).const_add u) (hasDerivAt_const (0 : ℂ) v)
        (add_zero u) rfl).congr_deriv (by ring)
    exact hL.unique hR
  have hgradF_v : ∀ u v : ℂ,
      icoFu (act2 A B C D (u, v)) * B + icoFv (act2 A B C D (u, v)) * D = icoFv (u, v) := by
    intro u v
    have hL := hasDerivAt_comp2 hdiffF B D (A * u + B * v) (C * u + D * v)
      (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
      (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
      (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
      (by ring) (by ring)
    have hfeq : (fun t => icoF (A * u + B * (v + t), C * u + D * (v + t))) =
        (fun t => icoF (u, v + t)) := by
      ext t; exact hF_inv (u, v + t)
    rw [hfeq] at hL
    have hR : HasDerivAt (fun t => icoF (u, v + t)) (icoFv (u, v)) 0 :=
      (hasDerivAt_comp2 hdiffF 0 1 u v (fun _ => u) (fun t => v + t)
        (hasDerivAt_const (0 : ℂ) u) (by simpa using (hasDerivAt_id (0 : ℂ)).const_add v)
        rfl (add_zero v)).congr_deriv (by ring)
    exact hL.unique hR
  have hH_inv : ∀ p : ℂ × ℂ, icoH (act2 A B C D p) = icoH p := by
    rintro ⟨u, v⟩
    set q := act2 A B C D (u, v)
    have h11 : (icoFuu q * A + icoFuv q * C) * A + (icoFuv q * A + icoFvv q * C) * C = icoFuu (u, v) := by
      have hL1 := hasDerivAt_comp2 hdiffFu A C q.1 q.2
        (fun t => A * (u + t) + B * v) (fun t => C * (u + t) + D * v)
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul A |>.add_const (B * v))
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul C |>.add_const (D * v))
        (by simp [q, act2]) (by simp [q, act2])
      have hL2 := hasDerivAt_comp2 hdiffFv A C q.1 q.2
        (fun t => A * (u + t) + B * v) (fun t => C * (u + t) + D * v)
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul A |>.add_const (B * v))
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul C |>.add_const (D * v))
        (by simp [q, act2]) (by simp [q, act2])
      have hL := (hL1.mul_const A).add (hL2.mul_const C)
      have hfeq : (fun t => icoFu (A * (u + t) + B * v, C * (u + t) + D * v) * A +
          icoFv (A * (u + t) + B * v, C * (u + t) + D * v) * C) = (fun t => icoFu (u + t, v)) := by
        ext t; exact hgradF_u (u + t) v
      replace hL := hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (congrFun hfeq t).symm)
      have hR : HasDerivAt (fun t => icoFu (u + t, v)) (icoFuu (u, v)) 0 :=
        (hasDerivAt_comp2 hdiffFu 1 0 u v (fun t => u + t) (fun _ => v)
          (by simpa using (hasDerivAt_id (0 : ℂ)).const_add u) (hasDerivAt_const (0 : ℂ) v)
          (add_zero u) rfl).congr_deriv (by ring)
      exact hL.unique hR
    have h12 : (icoFuu q * B + icoFuv q * D) * A + (icoFuv q * B + icoFvv q * D) * C = icoFuv (u, v) := by
      have hL1 := hasDerivAt_comp2 hdiffFu B D q.1 q.2
        (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
        (by simp [q, act2]) (by simp [q, act2])
      have hL2 := hasDerivAt_comp2 hdiffFv B D q.1 q.2
        (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
        (by simp [q, act2]) (by simp [q, act2])
      have hL := (hL1.mul_const A).add (hL2.mul_const C)
      have hfeq : (fun t => icoFu (A * u + B * (v + t), C * u + D * (v + t)) * A +
          icoFv (A * u + B * (v + t), C * u + D * (v + t)) * C) = (fun t => icoFu (u, v + t)) := by
        ext t; exact hgradF_u u (v + t)
      replace hL := hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (congrFun hfeq t).symm)
      have hR : HasDerivAt (fun t => icoFu (u, v + t)) (icoFuv (u, v)) 0 :=
        (hasDerivAt_comp2 hdiffFu 0 1 u v (fun _ => u) (fun t => v + t)
          (hasDerivAt_const (0 : ℂ) u) (by simpa using (hasDerivAt_id (0 : ℂ)).const_add v)
          rfl (add_zero v)).congr_deriv (by ring)
      exact hL.unique hR
    have h22 : (icoFuu q * B + icoFuv q * D) * B + (icoFuv q * B + icoFvv q * D) * D = icoFvv (u, v) := by
      have hL1 := hasDerivAt_comp2 hdiffFu B D q.1 q.2
        (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
        (by simp [q, act2]) (by simp [q, act2])
      have hL2 := hasDerivAt_comp2 hdiffFv B D q.1 q.2
        (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
        (by simp [q, act2]) (by simp [q, act2])
      have hL := (hL1.mul_const B).add (hL2.mul_const D)
      have hfeq : (fun t => icoFu (A * u + B * (v + t), C * u + D * (v + t)) * B +
          icoFv (A * u + B * (v + t), C * u + D * (v + t)) * D) = (fun t => icoFv (u, v + t)) := by
        ext t; exact hgradF_v u (v + t)
      replace hL := hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (congrFun hfeq t).symm)
      have hR : HasDerivAt (fun t => icoFv (u, v + t)) (icoFvv (u, v)) 0 :=
        (hasDerivAt_comp2 hdiffFv 0 1 u v (fun _ => u) (fun t => v + t)
          (hasDerivAt_const (0 : ℂ) u) (by simpa using (hasDerivAt_id (0 : ℂ)).const_add v)
          rfl (add_zero v)).congr_deriv (by ring)
      exact hL.unique hR
    have hdetH : icoFuu (u, v) * icoFvv (u, v) - icoFuv (u, v) ^ 2 =
        (A * D - B * C) ^ 2 * (icoFuu q * icoFvv q - icoFuv q ^ 2) := by
      rw [← h11, ← h12, ← h22]; ring
    rw [hdet, one_pow, one_mul, hess_eq_icoH, hess_eq_icoH] at hdetH
    linear_combination (-1 / 121 : ℂ) * hdetH
  have hT_inv : ∀ p : ℂ × ℂ, icoT (act2 A B C D p) = icoT p := by
    rintro ⟨u, v⟩
    set q := act2 A B C D (u, v)
    have hgradH_u : icoHu q * A + icoHv q * C = icoHu (u, v) := by
      have hL := hasDerivAt_comp2 hdiffH A C q.1 q.2
        (fun t => A * (u + t) + B * v) (fun t => C * (u + t) + D * v)
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul A |>.add_const (B * v))
        (by simpa using ((hasDerivAt_id 0).const_add u).const_mul C |>.add_const (D * v))
        (by simp [q, act2]) (by simp [q, act2])
      have hfeq : (fun t => icoH (A * (u + t) + B * v, C * (u + t) + D * v)) =
          (fun t => icoH (u + t, v)) := by
        ext t; exact hH_inv (u + t, v)
      rw [hfeq] at hL
      have hR : HasDerivAt (fun t => icoH (u + t, v)) (icoHu (u, v)) 0 :=
        (hasDerivAt_comp2 hdiffH 1 0 u v (fun t => u + t) (fun _ => v)
          (by simpa using (hasDerivAt_id (0 : ℂ)).const_add u) (hasDerivAt_const (0 : ℂ) v)
          (add_zero u) rfl).congr_deriv (by ring)
      exact hL.unique hR
    have hgradH_v : icoHu q * B + icoHv q * D = icoHv (u, v) := by
      have hL := hasDerivAt_comp2 hdiffH B D q.1 q.2
        (fun t => A * u + B * (v + t)) (fun t => C * u + D * (v + t))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul B).const_add (A * u))
        (by simpa using (((hasDerivAt_id 0).const_add v).const_mul D).const_add (C * u))
        (by simp [q, act2]) (by simp [q, act2])
      have hfeq : (fun t => icoH (A * u + B * (v + t), C * u + D * (v + t))) =
          (fun t => icoH (u, v + t)) := by
        ext t; exact hH_inv (u, v + t)
      rw [hfeq] at hL
      have hR : HasDerivAt (fun t => icoH (u, v + t)) (icoHv (u, v)) 0 :=
        (hasDerivAt_comp2 hdiffH 0 1 u v (fun _ => u) (fun t => v + t)
          (hasDerivAt_const (0 : ℂ) u) (by simpa using (hasDerivAt_id (0 : ℂ)).const_add v)
          rfl (add_zero v)).congr_deriv (by ring)
      exact hL.unique hR
    have hdetJ : icoFu (u, v) * icoHv (u, v) - icoFv (u, v) * icoHu (u, v) =
        (A * D - B * C) * (icoFu q * icoHv q - icoFv q * icoHu q) := by
      rw [← hgradF_u u v, ← hgradF_v u v, ← hgradH_u, ← hgradH_v]; ring
    rw [hdet, one_mul, jac_eq_icoT, jac_eq_icoT] at hdetJ
    linear_combination (-1 / 20 : ℂ) * hdetJ
  exact ⟨hH_inv, hT_inv⟩

private lemma poly6_mul (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 u v : ℂ) :
    (a0 * u ^ 5 + a1 * u ^ 4 * v + a2 * u ^ 3 * v ^ 2 + a3 * u ^ 2 * v ^ 3 + a4 * u * v ^ 4 + a5 * v ^ 5) *
    (b0 * u ^ 5 + b1 * u ^ 4 * v + b2 * u ^ 3 * v ^ 2 + b3 * u ^ 2 * v ^ 3 + b4 * u * v ^ 4 + b5 * v ^ 5) =
    (a0 * b0) * u ^ 10 +
    (a0 * b1 + a1 * b0) * u ^ 9 * v +
    (a0 * b2 + a1 * b1 + a2 * b0) * u ^ 8 * v ^ 2 +
    (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * u ^ 7 * v ^ 3 +
    (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * u ^ 6 * v ^ 4 +
    (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0) * u ^ 5 * v ^ 5 +
    (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1) * u ^ 4 * v ^ 6 +
    (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2) * u ^ 3 * v ^ 7 +
    (a3 * b5 + a4 * b4 + a5 * b3) * u ^ 2 * v ^ 8 +
    (a4 * b5 + a5 * b4) * u * v ^ 9 +
    (a5 * b5) * v ^ 10 := by ring

private lemma poly11_comb (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 u v : ℂ) :
    (a0 * u ^ 10 + a1 * u ^ 9 * v + a2 * u ^ 8 * v ^ 2 + a3 * u ^ 7 * v ^ 3 + a4 * u ^ 6 * v ^ 4 + a5 * u ^ 5 * v ^ 5 + a6 * u ^ 4 * v ^ 6 + a7 * u ^ 3 * v ^ 7 + a8 * u ^ 2 * v ^ 8 + a9 * u * v ^ 9 + a10 * v ^ 10) +
    11 * (b0 * u ^ 10 + b1 * u ^ 9 * v + b2 * u ^ 8 * v ^ 2 + b3 * u ^ 7 * v ^ 3 + b4 * u ^ 6 * v ^ 4 + b5 * u ^ 5 * v ^ 5 + b6 * u ^ 4 * v ^ 6 + b7 * u ^ 3 * v ^ 7 + b8 * u ^ 2 * v ^ 8 + b9 * u * v ^ 9 + b10 * v ^ 10) -
    (c0 * u ^ 10 + c1 * u ^ 9 * v + c2 * u ^ 8 * v ^ 2 + c3 * u ^ 7 * v ^ 3 + c4 * u ^ 6 * v ^ 4 + c5 * u ^ 5 * v ^ 5 + c6 * u ^ 4 * v ^ 6 + c7 * u ^ 3 * v ^ 7 + c8 * u ^ 2 * v ^ 8 + c9 * u * v ^ 9 + c10 * v ^ 10) =
    (a0 + 11 * b0 - c0) * u ^ 10 +
    (a1 + 11 * b1 - c1) * u ^ 9 * v +
    (a2 + 11 * b2 - c2) * u ^ 8 * v ^ 2 +
    (a3 + 11 * b3 - c3) * u ^ 7 * v ^ 3 +
    (a4 + 11 * b4 - c4) * u ^ 6 * v ^ 4 +
    (a5 + 11 * b5 - c5) * u ^ 5 * v ^ 5 +
    (a6 + 11 * b6 - c6) * u ^ 4 * v ^ 6 +
    (a7 + 11 * b7 - c7) * u ^ 3 * v ^ 7 +
    (a8 + 11 * b8 - c8) * u ^ 2 * v ^ 8 +
    (a9 + 11 * b9 - c9) * u * v ^ 9 +
    (a10 + 11 * b10 - c10) * v ^ 10 := by ring

private lemma ico_Q1 (ε u v : ℂ) (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) :
    ((-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 2) * u ^ 4 * v + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (-5 - 10 * ε - 10 * ε ^ 3) * u * v ^ 4 + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * v ^ 5) * ((-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 2) * u ^ 4 * v + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (-5 - 10 * ε - 10 * ε ^ 3) * u * v ^ 4 + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * v ^ 5) = (-7 + 11 * ε ^ 2 + 11 * ε ^ 3) * u ^ 10 + (40 - 70 * ε ^ 2 - 70 * ε ^ 3) * u ^ 9 * v + (-135 + 180 * ε ^ 2 + 180 * ε ^ 3) * u ^ 8 * v ^ 2 + (120 - 360 * ε ^ 2 - 360 * ε ^ 3) * u ^ 7 * v ^ 3 + (-420 + 210 * ε ^ 2 + 210 * ε ^ 3) * u ^ 6 * v ^ 4 + (-252 - 504 * ε ^ 2 - 504 * ε ^ 3) * u ^ 5 * v ^ 5 + (-630 - 210 * ε ^ 2 - 210 * ε ^ 3) * u ^ 4 * v ^ 6 + (-480 - 360 * ε ^ 2 - 360 * ε ^ 3) * u ^ 3 * v ^ 7 + (-315 - 180 * ε ^ 2 - 180 * ε ^ 3) * u ^ 2 * v ^ 8 + (-110 - 70 * ε ^ 2 - 70 * ε ^ 3) * u * v ^ 9 + (-18 - 11 * ε ^ 2 - 11 * ε ^ 3) * v ^ 10 := by
  have hε4 : ε ^ 4 = -1 - ε - ε ^ 2 - ε ^ 3 := by linear_combination hε
  have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
  have hε6 : ε ^ 6 = ε := by linear_combination (ε ^ 2 - ε) * hε
  rw [poly6_mul]
  have c_10_0 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = -7 + 11 * ε ^ 2 + 11 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_9_1 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (5 + 10 * ε + 10 * ε ^ 2) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = 40 - 70 * ε ^ 2 - 70 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_8_2 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (5 + 10 * ε + 10 * ε ^ 2) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = -135 + 180 * ε ^ 2 + 180 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_7_3 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (10 * ε ^ 2 - 10 * ε ^ 3) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = 120 - 360 * ε ^ 2 - 360 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_6_4 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (-5 - 10 * ε - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (-5 - 10 * ε - 10 * ε ^ 3) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = -420 + 210 * ε ^ 2 + 210 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_5_5 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (-5 - 10 * ε - 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) = -252 - 504 * ε ^ 2 - 504 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_4_6 : (5 + 10 * ε + 10 * ε ^ 2) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (-5 - 10 * ε - 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) = -630 - 210 * ε ^ 2 - 210 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_3_7 : (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (-5 - 10 * ε - 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) = -480 - 360 * ε ^ 2 - 360 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_2_8 : (10 * ε ^ 2 - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (-5 - 10 * ε - 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) = -315 - 180 * ε ^ 2 - 180 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_1_9 : (-5 - 10 * ε - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-5 - 10 * ε - 10 * ε ^ 3) = -110 - 70 * ε ^ 2 - 70 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_0_10 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -18 - 11 * ε ^ 2 - 11 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  rw [c_10_0, c_9_1, c_8_2, c_7_3, c_6_4, c_5_5, c_4_6, c_3_7, c_2_8, c_1_9, c_0_10]

private lemma ico_Q2 (ε u v : ℂ) (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) :
    ((-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 2) * u ^ 4 * v + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (-5 - 10 * ε - 10 * ε ^ 3) * u * v ^ 4 + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * v ^ 5) * ((-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 3) * u ^ 4 * v + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (5 + 10 * ε + 10 * ε ^ 2) * u * v ^ 4 + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * v ^ 5) = (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) * u ^ 10 + (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 9 * v + (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 8 * v ^ 2 + (10 + 20 * ε ^ 2 + 20 * ε ^ 3) * u ^ 7 * v ^ 3 + (15 + 30 * ε ^ 2 + 30 * ε ^ 3) * u ^ 6 * v ^ 4 + (-11 - 22 * ε ^ 2 - 22 * ε ^ 3) * u ^ 5 * v ^ 5 + (-15 - 30 * ε ^ 2 - 30 * ε ^ 3) * u ^ 4 * v ^ 6 + (10 + 20 * ε ^ 2 + 20 * ε ^ 3) * u ^ 3 * v ^ 7 + (5 + 10 * ε ^ 2 + 10 * ε ^ 3) * u ^ 2 * v ^ 8 + (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) * u * v ^ 9 + (1 + 2 * ε ^ 2 + 2 * ε ^ 3) * v ^ 10 := by
  have hε4 : ε ^ 4 = -1 - ε - ε ^ 2 - ε ^ 3 := by linear_combination hε
  have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
  have hε6 : ε ^ 6 = ε := by linear_combination (ε ^ 2 - ε) * hε
  rw [poly6_mul]
  have c_10_0 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -1 - 2 * ε ^ 2 - 2 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_9_1 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -5 - 10 * ε ^ 2 - 10 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_8_2 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (5 + 10 * ε + 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -5 - 10 * ε ^ 2 - 10 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_7_3 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = 10 + 20 * ε ^ 2 + 20 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_6_4 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (5 + 10 * ε + 10 * ε ^ 2) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = 15 + 30 * ε ^ 2 + 30 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_5_5 : (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (5 + 10 * ε + 10 * ε ^ 2) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -11 - 22 * ε ^ 2 - 22 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_4_6 : (5 + 10 * ε + 10 * ε ^ 2) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (10 * ε ^ 2 - 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) = -15 - 30 * ε ^ 2 - 30 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_3_7 : (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (-5 - 10 * ε - 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) = 10 + 20 * ε ^ 2 + 20 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_2_8 : (10 * ε ^ 2 - 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (-5 - 10 * ε - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) = 5 + 10 * ε ^ 2 + 10 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_1_9 : (-5 - 10 * ε - 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) = -5 - 10 * ε ^ 2 - 10 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_0_10 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) = 1 + 2 * ε ^ 2 + 2 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  rw [c_10_0, c_9_1, c_8_2, c_7_3, c_6_4, c_5_5, c_4_6, c_3_7, c_2_8, c_1_9, c_0_10]

private lemma ico_Q3 (ε u v : ℂ) (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) :
    ((-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 3) * u ^ 4 * v + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (5 + 10 * ε + 10 * ε ^ 2) * u * v ^ 4 + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * v ^ 5) * ((-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 3) * u ^ 4 * v + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (5 + 10 * ε + 10 * ε ^ 2) * u * v ^ 4 + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * v ^ 5) = (-18 - 11 * ε ^ 2 - 11 * ε ^ 3) * u ^ 10 + (110 + 70 * ε ^ 2 + 70 * ε ^ 3) * u ^ 9 * v + (-315 - 180 * ε ^ 2 - 180 * ε ^ 3) * u ^ 8 * v ^ 2 + (480 + 360 * ε ^ 2 + 360 * ε ^ 3) * u ^ 7 * v ^ 3 + (-630 - 210 * ε ^ 2 - 210 * ε ^ 3) * u ^ 6 * v ^ 4 + (252 + 504 * ε ^ 2 + 504 * ε ^ 3) * u ^ 5 * v ^ 5 + (-420 + 210 * ε ^ 2 + 210 * ε ^ 3) * u ^ 4 * v ^ 6 + (-120 + 360 * ε ^ 2 + 360 * ε ^ 3) * u ^ 3 * v ^ 7 + (-135 + 180 * ε ^ 2 + 180 * ε ^ 3) * u ^ 2 * v ^ 8 + (-40 + 70 * ε ^ 2 + 70 * ε ^ 3) * u * v ^ 9 + (-7 + 11 * ε ^ 2 + 11 * ε ^ 3) * v ^ 10 := by
  have hε4 : ε ^ 4 = -1 - ε - ε ^ 2 - ε ^ 3 := by linear_combination hε
  have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
  have hε6 : ε ^ 6 = ε := by linear_combination (ε ^ 2 - ε) * hε
  rw [poly6_mul]
  have c_10_0 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -18 - 11 * ε ^ 2 - 11 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_9_1 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = 110 + 70 * ε ^ 2 + 70 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_8_2 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -315 - 180 * ε ^ 2 - 180 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_7_3 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = 480 + 360 * ε ^ 2 + 360 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_6_4 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (5 + 10 * ε + 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = -630 - 210 * ε ^ 2 - 210 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_5_5 : (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (10 * ε ^ 2 - 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (5 + 10 * ε + 10 * ε ^ 3) + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) = 252 + 504 * ε ^ 2 + 504 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_4_6 : (5 + 10 * ε + 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (10 * ε ^ 2 - 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (10 * ε ^ 2 - 10 * ε ^ 3) + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 3) = -420 + 210 * ε ^ 2 + 210 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_3_7 : (10 * ε ^ 2 - 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) + (5 + 10 * ε + 10 * ε ^ 2) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (10 * ε ^ 2 - 10 * ε ^ 3) = -120 + 360 * ε ^ 2 + 360 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_2_8 : (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (5 + 10 * ε + 10 * ε ^ 2) * (5 + 10 * ε + 10 * ε ^ 2) + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) = -135 + 180 * ε ^ 2 + 180 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_1_9 : (5 + 10 * ε + 10 * ε ^ 2) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (5 + 10 * ε + 10 * ε ^ 2) = -40 + 70 * ε ^ 2 + 70 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  have c_0_10 : (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) = -7 + 11 * ε ^ 2 + 11 * ε ^ 3 := by
    ring_nf; simp only [hε6, hε5, hε4]; ring
  rw [c_10_0, c_9_1, c_8_2, c_7_3, c_6_4, c_5_5, c_4_6, c_3_7, c_2_8, c_1_9, c_0_10]

private lemma icoF_U_int (ε : ℂ) (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (u v : ℂ) :
    let α := ε ^ 4 - ε
    let β := ε ^ 2 - ε ^ 3
    icoF (α * u + β * v, β * u - α * v) = 15625 * icoF (u, v) := by
  have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
  have hε4 : ε ^ 4 = -(ε ^ 3 + ε ^ 2 + ε + 1) := by linear_combination hε
  let α : ℂ := ε ^ 4 - ε
  let β : ℂ := ε ^ 2 - ε ^ 3
  let X : ℂ := α * u + β * v
  let Y : ℂ := β * u - α * v
  let ts : ℂ := -1 - 2 * ε ^ 2 - 2 * ε ^ 3
  have hα : α = -1 - 2 * ε - ε ^ 2 - ε ^ 3 := by dsimp only [α]; linear_combination hε
  have hβ : β = ε ^ 2 - ε ^ 3 := rfl
  have hts_sq : ts ^ 2 = 5 := by
    dsimp only [ts]; linear_combination (-4 + 4 * ε + 4 * ε ^ 2) * hε
  have hXeq : X = (-1 - 2 * ε - ε ^ 2 - ε ^ 3) * u + (ε ^ 2 - ε ^ 3) * v := by dsimp only [X]; rw [hα, hβ]
  have hYeq : Y = (ε ^ 2 - ε ^ 3) * u + (1 + 2 * ε + ε ^ 2 + ε ^ 3) * v := by dsimp only [Y]; rw [hα, hβ]; ring
  have hXY : X * Y = ts * (u ^ 2 + u * v - v ^ 2) := by
    rw [hXeq, hYeq]; dsimp only [ts]
    have hxy_2_0 : (-1 - 2 * ε - ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = -1 - 2 * ε ^ 2 - 2 * ε ^ 3 := by linear_combination (1 - ε + ε ^ 2) * hε
    have hxy_1_1 : (-1 - 2 * ε - ε ^ 2 - ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) + (ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = -1 - 2 * ε ^ 2 - 2 * ε ^ 3 := by linear_combination (-4 * ε) * hε
    have hxy_0_2 : (ε ^ 2 - ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) = 1 + 2 * ε ^ 2 + 2 * ε ^ 3 := by linear_combination (-1 + ε - ε ^ 2) * hε
    linear_combination (u ^ 2) * hxy_2_0 + (u * v) * hxy_1_1 + (v ^ 2) * hxy_0_2
  let X5d : ℂ := (-2 - 4 * ε - 3 * ε ^ 2 - ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 2) * u ^ 4 * v + (-10 - 20 * ε - 10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (-5 - 10 * ε - 10 * ε ^ 3) * u * v ^ 4 + (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * v ^ 5
  let Y5d : ℂ := (-1 - 2 * ε + ε ^ 2 - 3 * ε ^ 3) * u ^ 5 + (5 + 10 * ε + 10 * ε ^ 3) * u ^ 4 * v + (10 * ε ^ 2 - 10 * ε ^ 3) * u ^ 3 * v ^ 2 + (10 + 20 * ε + 10 * ε ^ 2 + 10 * ε ^ 3) * u ^ 2 * v ^ 3 + (5 + 10 * ε + 10 * ε ^ 2) * u * v ^ 4 + (2 + 4 * ε + 3 * ε ^ 2 + ε ^ 3) * v ^ 5
  have hX2 : ((-1 - 2 * ε - ε ^ 2 - ε ^ 3) * u + (ε ^ 2 - ε ^ 3) * v) * ((-1 - 2 * ε - ε ^ 2 - ε ^ 3) * u + (ε ^ 2 - ε ^ 3) * v) = (-2 + ε ^ 2 + ε ^ 3) * u ^ 2 + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * u * v + (-3 - ε ^ 2 - ε ^ 3) * v ^ 2 := by
    have c_2_0 : (-1 - 2 * ε - ε ^ 2 - ε ^ 3) * (-1 - 2 * ε - ε ^ 2 - ε ^ 3) = -2 + ε ^ 2 + ε ^ 3 := by linear_combination (3 + ε + ε ^ 2) * hε
    have c_1_1 : (-1 - 2 * ε - ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) + (ε ^ 2 - ε ^ 3) * (-1 - 2 * ε - ε ^ 2 - ε ^ 3) = -2 - 4 * ε ^ 2 - 4 * ε ^ 3 := by linear_combination (2 - 2 * ε + 2 * ε ^ 2) * hε
    have c_0_2 : (ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = -3 - ε ^ 2 - ε ^ 3 := by linear_combination (3 - 3 * ε + ε ^ 2) * hε
    linear_combination (u ^ 2) * c_2_0 + (u * v) * c_1_1 + (v ^ 2) * c_0_2
  have hX3 : ((-2 + ε ^ 2 + ε ^ 3) * u ^ 2 + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * u * v + (-3 - ε ^ 2 - ε ^ 3) * v ^ 2) * ((-1 - 2 * ε - ε ^ 2 - ε ^ 3) * u + (ε ^ 2 - ε ^ 3) * v) = (3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3) * u ^ 3 + (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) * u ^ 2 * v + (6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3) * u * v ^ 2 + (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) * v ^ 3 := by
    have c_3_0 : (-2 + ε ^ 2 + ε ^ 3) * (-1 - 2 * ε - ε ^ 2 - ε ^ 3) = 3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3 := by linear_combination (-1 - ε - ε ^ 2) * hε
    have c_2_1 : (-2 + ε ^ 2 + ε ^ 3) * (ε ^ 2 - ε ^ 3) + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (-1 - 2 * ε - ε ^ 2 - ε ^ 3) = -3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3 := by linear_combination (5 + 5 * ε + 3 * ε ^ 2) * hε
    have c_1_2 : (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (ε ^ 2 - ε ^ 3) + (-3 - ε ^ 2 - ε ^ 3) * (-1 - 2 * ε - ε ^ 2 - ε ^ 3) = 6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3 := by linear_combination (-3 - 3 * ε + 5 * ε ^ 2) * hε
    have c_0_3 : (-3 - ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = 1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3 := by linear_combination (-1 - ε + ε ^ 2) * hε
    linear_combination (u ^ 3) * c_3_0 + (u ^ 2 * v) * c_2_1 + (u * v ^ 2) * c_1_2 + (v ^ 3) * c_0_3
  have hX5_raw : ((-2 + ε ^ 2 + ε ^ 3) * u ^ 2 + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * u * v + (-3 - ε ^ 2 - ε ^ 3) * v ^ 2) * ((3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3) * u ^ 3 + (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) * u ^ 2 * v + (6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3) * u * v ^ 2 + (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) * v ^ 3) = (-10 - 20 * ε - 15 * ε ^ 2 - 5 * ε ^ 3) * u ^ 5 + (25 + 50 * ε + 50 * ε ^ 2) * u ^ 4 * v + (-50 - 100 * ε - 50 * ε ^ 2 - 50 * ε ^ 3) * u ^ 3 * v ^ 2 + (50 * ε ^ 2 - 50 * ε ^ 3) * u ^ 2 * v ^ 3 + (-25 - 50 * ε - 50 * ε ^ 3) * u * v ^ 4 + (-5 - 10 * ε + 5 * ε ^ 2 - 15 * ε ^ 3) * v ^ 5 := by
    have c_5_0 : (-2 + ε ^ 2 + ε ^ 3) * (3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3) = -10 - 20 * ε - 15 * ε ^ 2 - 5 * ε ^ 3 := by linear_combination (4 + 4 * ε + 2 * ε ^ 2) * hε
    have c_4_1 : (-2 + ε ^ 2 + ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3) = 25 + 50 * ε + 50 * ε ^ 2 := by linear_combination (-25 - 25 * ε - 5 * ε ^ 2) * hε
    have c_3_2 : (-2 + ε ^ 2 + ε ^ 3) * (6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3) + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) + (-3 - ε ^ 2 - ε ^ 3) * (3 + 6 * ε + 4 * ε ^ 2 + 2 * ε ^ 3) = -50 - 100 * ε - 50 * ε ^ 2 - 50 * ε ^ 3 := by linear_combination (35 + 35 * ε - 5 * ε ^ 2) * hε
    have c_2_3 : (-2 + ε ^ 2 + ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) + (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3) + (-3 - ε ^ 2 - ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) = 50 * ε ^ 2 - 50 * ε ^ 3 := by linear_combination (-5 - 5 * ε - 35 * ε ^ 2) * hε
    have c_1_4 : (-2 - 4 * ε ^ 2 - 4 * ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) + (-3 - ε ^ 2 - ε ^ 3) * (6 + 12 * ε + 3 * ε ^ 2 + 9 * ε ^ 3) = -25 - 50 * ε - 50 * ε ^ 3 := by linear_combination (5 + 5 * ε - 25 * ε ^ 2) * hε
    have c_0_5 : (-3 - ε ^ 2 - ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) = -5 - 10 * ε + 5 * ε ^ 2 - 15 * ε ^ 3 := by linear_combination (2 + 2 * ε - 4 * ε ^ 2) * hε
    linear_combination (u ^ 5) * c_5_0 + (u ^ 4 * v) * c_4_1 + (u ^ 3 * v ^ 2) * c_3_2 + (u ^ 2 * v ^ 3) * c_2_3 + (u * v ^ 4) * c_1_4 + (v ^ 5) * c_0_5
  have hX5 : X ^ 5 = 5 * X5d := by
    have hsplit : X ^ 5 = (X * X) * ((X * X) * X) := by ring
    rw [hsplit, hXeq, hX2, hX3, hX5_raw]; dsimp only [X5d]; ring
  have hY2 : ((ε ^ 2 - ε ^ 3) * u + (1 + 2 * ε + ε ^ 2 + ε ^ 3) * v) * ((ε ^ 2 - ε ^ 3) * u + (1 + 2 * ε + ε ^ 2 + ε ^ 3) * v) = (-3 - ε ^ 2 - ε ^ 3) * u ^ 2 + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * u * v + (-2 + ε ^ 2 + ε ^ 3) * v ^ 2 := by
    have c_2_0 : (ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = -3 - ε ^ 2 - ε ^ 3 := by linear_combination (3 - 3 * ε + ε ^ 2) * hε
    have c_1_1 : (ε ^ 2 - ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) + (1 + 2 * ε + ε ^ 2 + ε ^ 3) * (ε ^ 2 - ε ^ 3) = 2 + 4 * ε ^ 2 + 4 * ε ^ 3 := by linear_combination (-2 + 2 * ε - 2 * ε ^ 2) * hε
    have c_0_2 : (1 + 2 * ε + ε ^ 2 + ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) = -2 + ε ^ 2 + ε ^ 3 := by linear_combination (3 + ε + ε ^ 2) * hε
    linear_combination (u ^ 2) * c_2_0 + (u * v) * c_1_1 + (v ^ 2) * c_0_2
  have hY3 : ((-3 - ε ^ 2 - ε ^ 3) * u ^ 2 + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * u * v + (-2 + ε ^ 2 + ε ^ 3) * v ^ 2) * ((ε ^ 2 - ε ^ 3) * u + (1 + 2 * ε + ε ^ 2 + ε ^ 3) * v) = (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) * u ^ 3 + (-6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3) * u ^ 2 * v + (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) * u * v ^ 2 + (-3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3) * v ^ 3 := by
    have c_3_0 : (-3 - ε ^ 2 - ε ^ 3) * (ε ^ 2 - ε ^ 3) = 1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3 := by linear_combination (-1 - ε + ε ^ 2) * hε
    have c_2_1 : (-3 - ε ^ 2 - ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (ε ^ 2 - ε ^ 3) = -6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3 := by linear_combination (3 + 3 * ε - 5 * ε ^ 2) * hε
    have c_1_2 : (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) + (-2 + ε ^ 2 + ε ^ 3) * (ε ^ 2 - ε ^ 3) = -3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3 := by linear_combination (5 + 5 * ε + 3 * ε ^ 2) * hε
    have c_0_3 : (-2 + ε ^ 2 + ε ^ 3) * (1 + 2 * ε + ε ^ 2 + ε ^ 3) = -3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3 := by linear_combination (1 + ε + ε ^ 2) * hε
    linear_combination (u ^ 3) * c_3_0 + (u ^ 2 * v) * c_2_1 + (u * v ^ 2) * c_1_2 + (v ^ 3) * c_0_3
  have hY5_raw : ((-3 - ε ^ 2 - ε ^ 3) * u ^ 2 + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * u * v + (-2 + ε ^ 2 + ε ^ 3) * v ^ 2) * ((1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) * u ^ 3 + (-6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3) * u ^ 2 * v + (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) * u * v ^ 2 + (-3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3) * v ^ 3) = (-5 - 10 * ε + 5 * ε ^ 2 - 15 * ε ^ 3) * u ^ 5 + (25 + 50 * ε + 50 * ε ^ 3) * u ^ 4 * v + (50 * ε ^ 2 - 50 * ε ^ 3) * u ^ 3 * v ^ 2 + (50 + 100 * ε + 50 * ε ^ 2 + 50 * ε ^ 3) * u ^ 2 * v ^ 3 + (25 + 50 * ε + 50 * ε ^ 2) * u * v ^ 4 + (10 + 20 * ε + 15 * ε ^ 2 + 5 * ε ^ 3) * v ^ 5 := by
    have c_5_0 : (-3 - ε ^ 2 - ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) = -5 - 10 * ε + 5 * ε ^ 2 - 15 * ε ^ 3 := by linear_combination (2 + 2 * ε - 4 * ε ^ 2) * hε
    have c_4_1 : (-3 - ε ^ 2 - ε ^ 3) * (-6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3) + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) = 25 + 50 * ε + 50 * ε ^ 3 := by linear_combination (-5 - 5 * ε + 25 * ε ^ 2) * hε
    have c_3_2 : (-3 - ε ^ 2 - ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (-6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3) + (-2 + ε ^ 2 + ε ^ 3) * (1 + 2 * ε - 2 * ε ^ 2 + 4 * ε ^ 3) = 50 * ε ^ 2 - 50 * ε ^ 3 := by linear_combination (-5 - 5 * ε - 35 * ε ^ 2) * hε
    have c_2_3 : (-3 - ε ^ 2 - ε ^ 3) * (-3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3) + (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) + (-2 + ε ^ 2 + ε ^ 3) * (-6 - 12 * ε - 3 * ε ^ 2 - 9 * ε ^ 3) = 50 + 100 * ε + 50 * ε ^ 2 + 50 * ε ^ 3 := by linear_combination (-35 - 35 * ε + 5 * ε ^ 2) * hε
    have c_1_4 : (2 + 4 * ε ^ 2 + 4 * ε ^ 3) * (-3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3) + (-2 + ε ^ 2 + ε ^ 3) * (-3 - 6 * ε - 9 * ε ^ 2 + 3 * ε ^ 3) = 25 + 50 * ε + 50 * ε ^ 2 := by linear_combination (-25 - 25 * ε - 5 * ε ^ 2) * hε
    have c_0_5 : (-2 + ε ^ 2 + ε ^ 3) * (-3 - 6 * ε - 4 * ε ^ 2 - 2 * ε ^ 3) = 10 + 20 * ε + 15 * ε ^ 2 + 5 * ε ^ 3 := by linear_combination (-4 - 4 * ε - 2 * ε ^ 2) * hε
    linear_combination (u ^ 5) * c_5_0 + (u ^ 4 * v) * c_4_1 + (u ^ 3 * v ^ 2) * c_3_2 + (u ^ 2 * v ^ 3) * c_2_3 + (u * v ^ 4) * c_1_4 + (v ^ 5) * c_0_5
  have hY5 : Y ^ 5 = 5 * Y5d := by
    have hsplit : Y ^ 5 = (Y * Y) * ((Y * Y) * Y) := by ring
    rw [hsplit, hYeq, hY2, hY3, hY5_raw]; dsimp only [Y5d]; ring
  have hQ : X5d ^ 2 + 11 * X5d * Y5d - Y5d ^ 2 =
      125 * ts * (u * v * (u ^ 8 - u ^ 7 * v + 2 * u ^ 6 * v ^ 2 - 3 * u ^ 5 * v ^ 3 +
        5 * u ^ 4 * v ^ 4 + 3 * u ^ 3 * v ^ 5 + 2 * u ^ 2 * v ^ 6 + u * v ^ 7 + v ^ 8)) := by
    have hsq1 : X5d ^ 2 = X5d * X5d := sq X5d
    have hsq3 : Y5d ^ 2 = Y5d * Y5d := sq Y5d
    rw [hsq1, hsq3, mul_assoc (11 : ℂ)]; dsimp only [X5d, Y5d, ts]
    rw [ico_Q1 ε u v hε, ico_Q2 ε u v hε, ico_Q3 ε u v hε]
    have q_10_0 : (-7 + 11 * ε ^ 2 + 11 * ε ^ 3) + 11 * (-1 - 2 * ε ^ 2 - 2 * ε ^ 3) - (-18 - 11 * ε ^ 2 - 11 * ε ^ 3) = (0) := by ring
    have q_9_1 : (40 - 70 * ε ^ 2 - 70 * ε ^ 3) + 11 * (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) - (110 + 70 * ε ^ 2 + 70 * ε ^ 3) = (-125 - 250 * ε ^ 2 - 250 * ε ^ 3) := by ring
    have q_8_2 : (-135 + 180 * ε ^ 2 + 180 * ε ^ 3) + 11 * (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) - (-315 - 180 * ε ^ 2 - 180 * ε ^ 3) = (125 + 250 * ε ^ 2 + 250 * ε ^ 3) := by ring
    have q_7_3 : (120 - 360 * ε ^ 2 - 360 * ε ^ 3) + 11 * (10 + 20 * ε ^ 2 + 20 * ε ^ 3) - (480 + 360 * ε ^ 2 + 360 * ε ^ 3) = (-250 - 500 * ε ^ 2 - 500 * ε ^ 3) := by ring
    have q_6_4 : (-420 + 210 * ε ^ 2 + 210 * ε ^ 3) + 11 * (15 + 30 * ε ^ 2 + 30 * ε ^ 3) - (-630 - 210 * ε ^ 2 - 210 * ε ^ 3) = (375 + 750 * ε ^ 2 + 750 * ε ^ 3) := by ring
    have q_5_5 : (-252 - 504 * ε ^ 2 - 504 * ε ^ 3) + 11 * (-11 - 22 * ε ^ 2 - 22 * ε ^ 3) - (252 + 504 * ε ^ 2 + 504 * ε ^ 3) = (-625 - 1250 * ε ^ 2 - 1250 * ε ^ 3) := by ring
    have q_4_6 : (-630 - 210 * ε ^ 2 - 210 * ε ^ 3) + 11 * (-15 - 30 * ε ^ 2 - 30 * ε ^ 3) - (-420 + 210 * ε ^ 2 + 210 * ε ^ 3) = (-375 - 750 * ε ^ 2 - 750 * ε ^ 3) := by ring
    have q_3_7 : (-480 - 360 * ε ^ 2 - 360 * ε ^ 3) + 11 * (10 + 20 * ε ^ 2 + 20 * ε ^ 3) - (-120 + 360 * ε ^ 2 + 360 * ε ^ 3) = (-250 - 500 * ε ^ 2 - 500 * ε ^ 3) := by ring
    have q_2_8 : (-315 - 180 * ε ^ 2 - 180 * ε ^ 3) + 11 * (5 + 10 * ε ^ 2 + 10 * ε ^ 3) - (-135 + 180 * ε ^ 2 + 180 * ε ^ 3) = (-125 - 250 * ε ^ 2 - 250 * ε ^ 3) := by ring
    have q_1_9 : (-110 - 70 * ε ^ 2 - 70 * ε ^ 3) + 11 * (-5 - 10 * ε ^ 2 - 10 * ε ^ 3) - (-40 + 70 * ε ^ 2 + 70 * ε ^ 3) = (-125 - 250 * ε ^ 2 - 250 * ε ^ 3) := by ring
    have q_0_10 : (-18 - 11 * ε ^ 2 - 11 * ε ^ 3) + 11 * (1 + 2 * ε ^ 2 + 2 * ε ^ 3) - (-7 + 11 * ε ^ 2 + 11 * ε ^ 3) = (0) := by ring
    rw [poly11_comb, q_10_0, q_9_1, q_8_2, q_7_3, q_6_4, q_5_5, q_4_6, q_3_7, q_2_8, q_1_9, q_0_10]; ring
  change X * Y * (X ^ 10 + 11 * X ^ 5 * Y ^ 5 - Y ^ 10) = 15625 * (u * v * (u ^ 10 + 11 * u ^ 5 * v ^ 5 - v ^ 10))
  rw [show X ^ 10 + 11 * X ^ 5 * Y ^ 5 - Y ^ 10 = (X ^ 5) ^ 2 + 11 * X ^ 5 * Y ^ 5 - (Y ^ 5) ^ 2 by ring,
    hX5, hY5,
    show (5 * X5d) ^ 2 + 11 * (5 * X5d) * (5 * Y5d) - (5 * Y5d) ^ 2 =
      25 * (X5d ^ 2 + 11 * X5d * Y5d - Y5d ^ 2) by ring,
    hQ, hXY]
  linear_combination (3125 * u * v * (u ^ 10 + 11 * u ^ 5 * v ^ 5 - v ^ 10)) * hts_sq

end OMA.P_mo_66528

open OMA.S_mo_66528 in
/-- Solution to `OMA.S_mo_66528.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_66528.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n k ε t s p
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s1Act]
    · simp [s1Act, mul_pow, mul_assoc]
    · intro hV
      unfold inV at hV ⊢
      dsimp only [s1Act]
      simp only [mul_pow, ← pow_mul]
      have he1 : n * k * m = m * n * k := by ring
      have he2 : m * k * n = m * n * k := by ring
      rw [he1, he2]
      linear_combination t ^ (m * n * k) * hV
    · intro ht hS
      unfold onSphere at hS ⊢
      dsimp only [s1Act]
      simp only [norm_mul, norm_pow, ht, one_pow, one_mul]
      exact hS
  · intro k hk ζ p q
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [inV, ckMap]
      ring_nf; rw [Complex.I_sq]; ring
    · intro hζ
      unfold ckMap act2
      have hz1 : ζ ^ k = 1 := hζ
      have hz2 : (ζ ^ (k - 1)) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      have hz12 : ζ * ζ ^ (k - 1) = 1 := by
        rw [← pow_succ', show k - 1 + 1 = k by omega, hζ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [mul_pow, hz1, hz2]
      · simp [mul_pow, hz1, hz2]
      · calc (ζ * p.1 + 0 * p.2) * (0 * p.1 + ζ ^ (k - 1) * p.2)
            = (ζ * ζ ^ (k - 1)) * (p.1 * p.2) := by ring
          _ = p.1 * p.2 := by rw [hz12, one_mul]
    · intro heq
      have h1 : (p.1 ^ k - p.2 ^ k) / 2 = (q.1 ^ k - q.2 ^ k) / 2 := congrArg Prod.fst heq
      have h2 : Complex.I * (p.1 ^ k + p.2 ^ k) / 2 = Complex.I * (q.1 ^ k + q.2 ^ k) / 2 :=
        congrArg (fun X => X.2.1) heq
      have h3 : p.1 * p.2 = q.1 * q.2 := congrArg (fun X => X.2.2) heq
      have hsub : p.1 ^ k - p.2 ^ k = q.1 ^ k - q.2 ^ k := by linear_combination 2 * h1
      have hadd : p.1 ^ k + p.2 ^ k = q.1 ^ k + q.2 ^ k := by
        have h2' := congrArg (· * (-2 * Complex.I)) h2
        simp only [show ∀ x : ℂ, Complex.I * x / 2 * (-2 * Complex.I) = x from fun x => by
          have : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
          linear_combination x * this] at h2'
        exact h2'
      have hpk1 : q.1 ^ k = p.1 ^ k := by linear_combination -(hadd + hsub) / 2
      have hpk2 : q.2 ^ k = p.2 ^ k := by linear_combination -(hadd - hsub) / 2
      by_cases hp1 : p.1 = 0
      · have hq1 : q.1 = 0 := eq_zero_of_pow_eq_zero (by rw [hpk1, hp1, zero_pow hk.ne'])
        by_cases hp2 : p.2 = 0
        · have hq2 : q.2 = 0 := eq_zero_of_pow_eq_zero (by rw [hpk2, hp2, zero_pow hk.ne'])
          exact ⟨1, one_pow k, Prod.ext (by simp [hp1, hq1]) (by simp [hp2, hq2])⟩
        · let v : ℂ := q.2 / p.2
          have hv : v ^ k = 1 := by rw [div_pow, hpk2, div_self (pow_ne_zero k hp2)]
          let w : ℂ := v ^ (k - 1)
          have hw : w ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hv, one_pow]
          have hwv : w ^ (k - 1) = v := by
            dsimp only [w]; rw [← pow_mul]
            cases k with
            | zero => omega
            | succ m =>
              cases m with
              | zero => simp only [Nat.reduceAdd, pow_one, Nat.sub_self] at hv ⊢; exact hv.symm
              | succ m' =>
                have hexp : (m' + 1 + 1 - 1) * (m' + 1 + 1 - 1) = (m' + 1 + 1) * (m' + 1 + 1 - 2) + 1 := by
                  simp; ring
                rw [hexp, pow_add, pow_mul, hv, one_pow, one_mul, pow_one]
          refine ⟨w, hw, Prod.ext (by simp [hp1, hq1]) ?_⟩
          rw [hwv]; dsimp only [v]; field_simp [hp2]
      · let w : ℂ := q.1 / p.1
        have hw : w ^ k = 1 := by rw [div_pow, hpk1, div_self (pow_ne_zero k hp1)]
        have hq1 : q.1 = w * p.1 := by dsimp only [w]; field_simp [hp1]
        have hq1_ne : q.1 ≠ 0 := by
          intro h0; rw [h0, zero_pow hk.ne'] at hpk1; exact hp1 (eq_zero_of_pow_eq_zero hpk1.symm)
        have hw_ne : w ≠ 0 := fun h0 => by rw [h0, zero_pow hk.ne'] at hw; exact zero_ne_one hw
        have hw_inv : w ^ (k - 1) = w⁻¹ := by
          apply mul_left_cancel₀ hw_ne
          rw [← pow_succ', show k - 1 + 1 = k by omega, hw, mul_inv_cancel₀ hw_ne]
        refine ⟨w, hw, Prod.ext hq1 ?_⟩
        rw [hw_inv]; dsimp only [w]; field_simp [hp1, hq1_ne]; linear_combination -h3
  · intro s c hs hc p
    rcases p with ⟨u, v⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [inV, q8Map]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      set A := u ^ 4 + v ^ 4
      set B := 2 * Complex.I * s * u ^ 2 * v ^ 2
      have hB2 : B ^ 2 = -12 * u ^ 4 * v ^ 4 := by
        dsimp only [B]; linear_combination (4 * s ^ 2 * u ^ 4 * v ^ 4) * hI2 - (4 * u ^ 4 * v ^ 4) * hs
      have hcube : (B + A) ^ 3 + (B - A) ^ 3 = 2 * B * (B ^ 2 + 3 * A ^ 2) := by ring
      calc (c * u * v * (u ^ 4 - v ^ 4)) ^ 2 + (B + A) ^ 3 + (B - A) ^ 3
          = (c * u * v * (u ^ 4 - v ^ 4)) ^ 2 + ((B + A) ^ 3 + (B - A) ^ 3) := by ring
        _ = c ^ 2 * (u ^ 2 * v ^ 2 * (u ^ 4 - v ^ 4) ^ 2) + 2 * B * (B ^ 2 + 3 * A ^ 2) := by
              rw [hcube]; ring
        _ = (-12 * Complex.I * s) * (u ^ 2 * v ^ 2 * (u ^ 4 - v ^ 4) ^ 2) +
              2 * B * (-12 * u ^ 4 * v ^ 4 + 3 * A ^ 2) := by rw [hc, hB2]
        _ = 0 := by dsimp only [A, B]; ring
    · unfold q8Map act2
      simp only [zero_mul, add_zero, zero_add]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
      have hI5 : Complex.I ^ 5 = Complex.I := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hI4, one_mul, pow_one]
      have hI6 : Complex.I ^ 6 = -1 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hI4, hI2, one_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ring_nf; simp only [hI6, hI5, hI4]; ring)
    · unfold q8Map act2
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  · intro s y0 z0 hs hy hz p
    rcases p with ⟨u, v⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold inV tMap
      simp only
      have hfg : ((u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) ^ 3 +
          (u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) ^ 3) ^ 2 -
          4 * ((u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) *
            (u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4)) ^ 3 =
          -432 * (u * v * (u ^ 4 - v ^ 4)) ^ 4 := by
        have hs2 : s ^ 2 = 3 := hs
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        set A := u ^ 4 + v ^ 4
        set B := 2 * Complex.I * s * u ^ 2 * v ^ 2
        have hB2 : B ^ 2 = -12 * u ^ 4 * v ^ 4 := by
          dsimp only [B]; linear_combination (4 * s ^ 2 * u ^ 4 * v ^ 4) * hI2 - (4 * u ^ 4 * v ^ 4) * hs2
        have hstep : ((A + B) ^ 3 + (A - B) ^ 3) ^ 2 - 4 * ((A + B) * (A - B)) ^ 3 =
            4 * B ^ 2 * (3 * A ^ 2 + B ^ 2) ^ 2 := by ring
        rw [show u ^ 4 + B + v ^ 4 = A + B by dsimp only [A]; ring,
          show u ^ 4 - B + v ^ 4 = A - B by dsimp only [A]; ring]
        calc ((A + B) ^ 3 + (A - B) ^ 3) ^ 2 - 4 * ((A + B) * (A - B)) ^ 3
            = 4 * B ^ 2 * (3 * A ^ 2 + B ^ 2) ^ 2 := hstep
          _ = 4 * (-12 * u ^ 4 * v ^ 4) * (3 * A ^ 2 + (-12 * u ^ 4 * v ^ 4)) ^ 2 := by rw [hB2]
          _ = -432 * (u * v * (u ^ 4 - v ^ 4)) ^ 4 := by dsimp only [A]; ring
      linear_combination hfg +
        ((u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) *
          (u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4)) ^ 3 * hy +
        (u * v * (u ^ 4 - v ^ 4)) ^ 4 * hz
    · unfold tMap act2
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
      have hI6 : Complex.I ^ 6 = -1 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hI4, hI2, one_mul]
      have hI8 : Complex.I ^ 8 = 1 := by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hI4, mul_one]
      have hI10 : Complex.I ^ 10 = -1 := by rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, hI8, hI2, one_mul]
      have hI12 : Complex.I ^ 12 = 1 := by rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add, hI8, hI4, one_mul]
      have hI14 : Complex.I ^ 14 = -1 := by rw [show (14 : ℕ) = 12 + 2 by rfl, pow_add, hI12, hI2, one_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ring_nf; simp only [hI14, hI12, hI10, hI8, hI6, hI2]; ring)
    · unfold tMap act2
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
    · unfold tMap act2
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hwf : ((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) ^ 4 +
          2 * Complex.I * s * ((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) ^ 2 *
            ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) ^ 2 +
          ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) ^ 4 =
          ((-1 + Complex.I * s) / 2) * (u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) := by
        have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
        have hI5 : Complex.I ^ 5 = Complex.I := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, Complex.I_pow_four, one_mul, pow_one]
        ring_nf; simp only [hI5, Complex.I_pow_four, hI3, hI2]; rw [hs]; ring
      have hwg : ((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) ^ 4 -
          2 * Complex.I * s * ((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) ^ 2 *
            ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) ^ 2 +
          ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) ^ 4 =
          ((-1 - Complex.I * s) / 2) * (u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) := by
        have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
        have hI5 : Complex.I ^ 5 = Complex.I := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, Complex.I_pow_four, one_mul, pow_one]
        ring_nf; simp only [hI5, Complex.I_pow_four, hI3, hI2]; rw [hs]; ring
      have hw1 : ((-1 + Complex.I * s) / 2) ^ 3 = 1 := by
        have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
        ring_nf; simp only [hI3, hI2]; linear_combination ((3 - Complex.I * s) / 8) * hs
      have hw2 : ((-1 - Complex.I * s) / 2) ^ 3 = 1 := by
        have hI3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
        ring_nf; simp only [hI3, hI2]; linear_combination ((3 + Complex.I * s) / 8) * hs
      have hw12 : ((-1 + Complex.I * s) / 2) * ((-1 - Complex.I * s) / 2) = 1 := by
        ring_nf; simp [hI2]; linear_combination hs / 4
      have hwt : ((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) *
          ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) *
          (((1 + Complex.I) / 2 * u + (1 + Complex.I) / 2 * v) ^ 4 -
            ((-1 + Complex.I) / 2 * u + (1 - Complex.I) / 2 * v) ^ 4) =
          u * v * (u ^ 4 - v ^ 4) := by
        ring_nf; simp [hI2, Complex.I_pow_four]; ring
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hwf, hwg, mul_pow, hw1, hw2, one_mul]
      · simp only [hwf, hwg]; linear_combination y0 * (u ^ 4 + 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) *
          (u ^ 4 - 2 * Complex.I * s * u ^ 2 * v ^ 2 + v ^ 4) * hw12
      · simp only [hwt]
  · intro ε r z0 hε hr hz p
    have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
    have hr_ne : r ≠ 0 := fun h0 => by rw [h0] at hr; norm_num at hr
    have hsyz : icoT p ^ 2 + icoH p ^ 3 = 1728 * icoF p ^ 5 := by
      simp only [icoT, icoH, icoF]; ring
    refine ⟨hsyz, ?_, ?_⟩
    · unfold inV; simp only [mul_pow]; linear_combination hsyz + icoF p ^ 5 * hz
    · dsimp only
      set a := (ε - ε ^ 4) / r
      set b := (ε ^ 2 - ε ^ 3) / r
      have hdetU : (-a) * a - b * b = 1 := by
        dsimp only [a, b]
        have hsum : -((ε - ε ^ 4) ^ 2 + (ε ^ 2 - ε ^ 3) ^ 2) = 5 := by
          linear_combination (-5 + 5 * ε - ε ^ 2 + ε ^ 3 - ε ^ 4) * hε
        rw [show -((ε - ε ^ 4) / r) * ((ε - ε ^ 4) / r) - ((ε ^ 2 - ε ^ 3) / r) * ((ε ^ 2 - ε ^ 3) / r) =
          -((ε - ε ^ 4) ^ 2 + (ε ^ 2 - ε ^ 3) ^ 2) / r ^ 2 by ring]
        rw [hsum, hr]; norm_num
      have hF_J : ∀ q : ℂ × ℂ, icoF (act2 0 1 (-1) 0 q) = icoF q := by
        rintro ⟨u, v⟩; simp [icoF, act2]; ring
      have hHT_J := OMA.P_mo_66528.covar_icoH_icoT (by norm_num : (0 : ℂ) * 0 - 1 * (-1) = 1) hF_J
      have hF_R : ∀ q : ℂ × ℂ, icoF (act2 ε 0 0 (ε ^ 4) q) = icoF q := by
        rintro ⟨u, v⟩
        simp only [icoF, act2, zero_mul, add_zero, zero_add]
        have h1 : (ε ^ 4) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hε5, one_pow]
        have h2 : ε * ε ^ 4 = 1 := by rw [← pow_succ', hε5]
        have h3 : (ε ^ 4) ^ 10 = 1 := by rw [show (ε ^ 4) ^ 10 = ((ε ^ 4) ^ 5) ^ 2 by ring, h1, one_pow]
        have h4 : ε ^ 10 = 1 := by rw [show ε ^ 10 = (ε ^ 5) ^ 2 by ring, hε5, one_pow]
        calc ε * u * (ε ^ 4 * v) * ((ε * u) ^ 10 + 11 * (ε * u) ^ 5 * (ε ^ 4 * v) ^ 5 - (ε ^ 4 * v) ^ 10)
            = (ε * ε ^ 4) * u * v * (ε ^ 10 * u ^ 10 + 11 * ε ^ 5 * (ε ^ 4) ^ 5 * u ^ 5 * v ^ 5 - (ε ^ 4) ^ 10 * v ^ 10) := by ring
          _ = u * v * (u ^ 10 + 11 * u ^ 5 * v ^ 5 - v ^ 10) := by rw [h2, h4, hε5, h1, h3]; ring
      have hHT_R := OMA.P_mo_66528.covar_icoH_icoT (by rw [mul_zero, sub_zero, ← pow_succ', hε5]) hF_R
      have hF_U : ∀ q : ℂ × ℂ, icoF (act2 (-a) b b a q) = icoF q := by
        rintro ⟨u, v⟩
        let α : ℂ := ε ^ 4 - ε
        let β : ℂ := ε ^ 2 - ε ^ 3
        have ha_eq : -a = α / r := by dsimp only [a, α]; ring
        have hb_eq : b = β / r := rfl
        have hna_eq : a = -α / r := by dsimp only [a, α]; ring
        have hr12 : r ^ 12 = 15625 := by rw [show r ^ 12 = (r ^ 2) ^ 6 by ring, hr]; norm_num
        have hscale : icoF (act2 (-a) b b a (u, v)) = icoF (α * u + β * v, β * u - α * v) / r ^ 12 := by
          simp only [act2, hb_eq, hna_eq, icoF]
          field_simp [hr_ne]; ring
        rw [hscale, OMA.P_mo_66528.icoF_U_int ε hε u v, hr12]; ring
      have hHT_U := OMA.P_mo_66528.covar_icoH_icoT hdetU hF_U
      exact ⟨hdetU, hF_J p, hHT_J.1 p, hHT_J.2 p, hF_R p, hHT_R.1 p, hHT_R.2 p,
        hF_U p, hHT_U.1 p, hHT_U.2 p⟩
