import OMAStatements.S_arxiv_1902_02282
import Mathlib

open OMA.S_arxiv_1902_02282

section Helpers

variable (C : TestCalculus)

private lemma act_smul (f : C.F) (X : C.V) (g : C.F) :
    C.act (f • X) g = f * C.act X g := by
  unfold TestCalculus.act
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma act_add_left (X Y : C.V) (f : C.F) :
    C.act (X + Y) f = C.act X f + C.act Y f := by
  unfold TestCalculus.act
  rw [map_add, LinearMap.add_apply]

private lemma act_sub_left (X Y : C.V) (f : C.F) :
    C.act (X - Y) f = C.act X f - C.act Y f := by
  unfold TestCalculus.act
  rw [map_sub, LinearMap.sub_apply]

private lemma act_mul (X : C.V) (f g : C.F) :
    C.act X (f * g) = f * C.act X g + g * C.act X f := by
  unfold TestCalculus.act
  rw [C.grad_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma act_bracket (X Y : C.V) (f : C.F) :
    C.act (C.bracket X Y) f = C.act X (C.act Y f) - C.act Y (C.act X f) := by
  have h1 := C.metric_compat X Y (C.grad f)
  have h2 := C.metric_compat Y X (C.grad f)
  have hs := C.hess_symm f X Y
  have hsy1 : C.ip Y (C.cov X (C.grad f)) = C.ip (C.cov X (C.grad f)) Y := C.ip_symm _ _
  have hsy2 : C.ip X (C.cov Y (C.grad f)) = C.ip (C.cov Y (C.grad f)) X := C.ip_symm _ _
  unfold TestCalculus.act TestCalculus.bracket
  rw [map_sub, LinearMap.sub_apply]
  change C.ip (C.cov X Y) (C.grad f) - C.ip (C.cov Y X) (C.grad f) =
    C.ip X (C.grad (C.ip Y (C.grad f))) - C.ip Y (C.grad (C.ip X (C.grad f)))
  rw [h1, h2, hsy1, hsy2, hs]
  ring

private lemma bnabla_consistent (X Y W : C.V) :
    C.bnabla X Y W = C.int (C.ip (C.cov X Y) W) := by
  unfold TestCalculus.bnabla TestCalculus.bnablaExt
  have hmc := C.metric_compat X Y W
  have hibp := C.ibp (C.ip Y W) X
  rw [C.int.map_sub, hibp, sub_neg_eq_add, ← C.int.map_add]
  congr 1
  rw [hmc, C.ip_symm (C.cov X W) Y]
  ring

private lemma divBr_ibp (h f : C.F) (X Y : C.V) :
    C.int (f * C.divBr h X Y) = - C.int (h * C.act (C.bracket X Y) f) := by
  unfold TestCalculus.divBr
  rw [C.ibp f _]
  change - C.int (C.act (C.div (h • Y) • X - C.div (h • X) • Y) f) = _
  rw [act_sub_left, act_smul, act_smul]
  have h1 : C.int (C.div (h • Y) * C.act X f) = - C.int (h * C.act Y (C.act X f)) := by
    rw [mul_comm, C.ibp (C.act X f) (h • Y)]
    congr 1
    change C.int (C.act (h • Y) (C.act X f)) = _
    rw [act_smul]
  have h2 : C.int (C.div (h • X) * C.act Y f) = - C.int (h * C.act X (C.act Y f)) := by
    rw [mul_comm, C.ibp (C.act Y f) (h • X)]
    congr 1
    change C.int (C.act (h • X) (C.act Y f)) = _
    rw [act_smul]
  rw [C.int.map_sub, h1, h2, act_bracket,
    show h * (C.act X (C.act Y f) - C.act Y (C.act X f)) =
      h * C.act X (C.act Y f) - h * C.act Y (C.act X f) by ring, C.int.map_sub]
  ring

private lemma distrlieExt_grad_smul (X : C.V) (dX : C.F) (Y : C.V) (f g : C.F) :
    C.distrlieExt X dX Y (g • C.grad f) =
      C.int (- C.act X g * C.act Y f - g * C.act Y f * dX +
        C.act Y g * C.act X f + g * C.act X f * C.div Y) := by
  unfold TestCalculus.distrlieExt TestCalculus.bnabla TestCalculus.bnablaExt
  rw [← C.int.map_sub]
  congr 1
  rw [C.cov_smul_right, C.cov_smul_right]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.hess_symm f X Y]
  unfold TestCalculus.act
  rw [C.ip_symm Y (C.grad f), C.ip_symm X (C.grad f), C.ip_symm (C.grad f) Y, C.ip_symm (C.grad f) X]
  ring

private lemma distrlieExt_add_right (X : C.V) (dX : C.F) (Y W₁ W₂ : C.V) :
    C.distrlieExt X dX Y (W₁ + W₂) = C.distrlieExt X dX Y W₁ + C.distrlieExt X dX Y W₂ := by
  unfold TestCalculus.distrlieExt TestCalculus.bnabla TestCalculus.bnablaExt
  rw [map_add, map_add, map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  rw [← C.int.map_sub, ← C.int.map_sub, ← C.int.map_sub, ← C.int.map_add]
  congr 1; ring

private lemma jacobi_term (X Y Z : C.V) (f g : C.F) :
    C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z (g • C.grad f) =
      C.int (- C.act Z f * (C.act X (C.act Y g) - C.act Y (C.act X g))
        - C.div X * (C.act Y g * C.act Z f + g * C.act Y (C.act Z f))
        + C.div Y * (C.act X g * C.act Z f + g * C.act X (C.act Z f))
        + C.act Z g * (C.act X (C.act Y f) - C.act Y (C.act X f))
        + g * C.div Z * (C.act X (C.act Y f) - C.act Y (C.act X f))) := by
  rw [distrlieExt_grad_smul]
  have hd : C.int (-(g * C.act Z f * C.divBr 1 X Y)) =
      C.int (C.div Y * (C.act X g * C.act Z f + g * C.act X (C.act Z f))
        - C.div X * (C.act Y g * C.act Z f + g * C.act Y (C.act Z f))) := by
    rw [C.int.map_neg]
    unfold TestCalculus.divBr
    rw [C.ibp (g * C.act Z f) _, neg_neg]
    change C.int (C.act (C.div (1 • Y) • X - C.div (1 • X) • Y) (g * C.act Z f)) = _
    rw [one_smul, one_smul, act_sub_left, act_smul, act_smul, act_mul, act_mul]
    congr 1; ring
  have hsplit : - C.act (C.bracket X Y) g * C.act Z f - g * C.act Z f * C.divBr 1 X Y +
      C.act Z g * C.act (C.bracket X Y) f + g * C.act (C.bracket X Y) f * C.div Z =
      (-(g * C.act Z f * C.divBr 1 X Y)) +
      (- C.act (C.bracket X Y) g * C.act Z f + C.act Z g * C.act (C.bracket X Y) f +
        g * C.act (C.bracket X Y) f * C.div Z) := by ring
  rw [hsplit, C.int.map_add, hd, ← C.int.map_add, act_bracket C X Y g, act_bracket C X Y f]
  congr 1; ring

private lemma div_pair_ibp (X Y Z : C.V) (f g : C.F) :
    C.int (C.div Z * (C.act Y g * C.act X f - C.act X g * C.act Y f)) =
      C.int (- C.act Z (C.act Y g) * C.act X f - C.act Y g * C.act Z (C.act X f)
        + C.act Z (C.act X g) * C.act Y f + C.act X g * C.act Z (C.act Y f)) := by
  rw [mul_comm, C.ibp (C.act Y g * C.act X f - C.act X g * C.act Y f) Z, ← C.int.map_neg]
  congr 1
  change - C.act Z (C.act Y g * C.act X f - C.act X g * C.act Y f) = _
  rw [show C.act Y g * C.act X f - C.act X g * C.act Y f =
      C.act Y g * C.act X f + (-1 : C.F) * (C.act X g * C.act Y f) by ring]
  have hadd : ∀ a b : C.F, C.act Z (a + b) = C.act Z a + C.act Z b := fun a b => by
    unfold TestCalculus.act; rw [map_add, map_add]
  have h1 : C.act Z (-1 : C.F) = 0 := by
    have h0 : C.act Z (1 : C.F) = 0 := by
      have h11 := act_mul C Z 1 1; rw [one_mul, one_mul] at h11
      linear_combination -h11
    unfold TestCalculus.act at h0 ⊢
    rw [map_neg, map_neg, h0, neg_zero]
  rw [hadd, act_mul, act_mul, act_mul, h1]
  ring

private lemma jacobi_grad_smul (X Y Z : C.V) (f g : C.F) :
    C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z (g • C.grad f) +
      C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X (g • C.grad f) +
      C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y (g • C.grad f) = 0 := by
  rw [jacobi_term, jacobi_term, jacobi_term, ← C.int.map_add, ← C.int.map_add]
  have hrewrite :
      (- C.act Z f * (C.act X (C.act Y g) - C.act Y (C.act X g))
        - C.div X * (C.act Y g * C.act Z f + g * C.act Y (C.act Z f))
        + C.div Y * (C.act X g * C.act Z f + g * C.act X (C.act Z f))
        + C.act Z g * (C.act X (C.act Y f) - C.act Y (C.act X f))
        + g * C.div Z * (C.act X (C.act Y f) - C.act Y (C.act X f))) +
      (- C.act X f * (C.act Y (C.act Z g) - C.act Z (C.act Y g))
        - C.div Y * (C.act Z g * C.act X f + g * C.act Z (C.act X f))
        + C.div Z * (C.act Y g * C.act X f + g * C.act Y (C.act X f))
        + C.act X g * (C.act Y (C.act Z f) - C.act Z (C.act Y f))
        + g * C.div X * (C.act Y (C.act Z f) - C.act Z (C.act Y f))) +
      (- C.act Y f * (C.act Z (C.act X g) - C.act X (C.act Z g))
        - C.div Z * (C.act X g * C.act Y f + g * C.act X (C.act Y f))
        + C.div X * (C.act Z g * C.act Y f + g * C.act Z (C.act Y f))
        + C.act Y g * (C.act Z (C.act X f) - C.act X (C.act Z f))
        + g * C.div Y * (C.act Z (C.act X f) - C.act X (C.act Z f))) =
      C.div Z * (C.act Y g * C.act X f - C.act X g * C.act Y f) +
      C.div X * (C.act Z g * C.act Y f - C.act Y g * C.act Z f) +
      C.div Y * (C.act X g * C.act Z f - C.act Z g * C.act X f) +
      (- C.act Z f * (C.act X (C.act Y g) - C.act Y (C.act X g))
        - C.act X f * (C.act Y (C.act Z g) - C.act Z (C.act Y g))
        - C.act Y f * (C.act Z (C.act X g) - C.act X (C.act Z g))
        + C.act Z g * (C.act X (C.act Y f) - C.act Y (C.act X f))
        + C.act X g * (C.act Y (C.act Z f) - C.act Z (C.act Y f))
        + C.act Y g * (C.act Z (C.act X f) - C.act X (C.act Z f))) := by ring
  rw [hrewrite, C.int.map_add, C.int.map_add, C.int.map_add,
    div_pair_ibp C X Y Z f g, div_pair_ibp C Y Z X f g, div_pair_ibp C Z X Y f g,
    ← C.int.map_add, ← C.int.map_add, ← C.int.map_add]
  convert C.int.map_zero using 2; ring

private lemma jacobi_all (X Y Z W : C.V) :
    C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z W +
      C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X W +
      C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y W = 0 := by
  have hgen : ∀ U ∈ Submodule.span C.F (Set.range C.grad), ∀ g : C.F,
      C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z (g • U) +
        C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X (g • U) +
        C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y (g • U) = 0 := fun U hU => by
    refine Submodule.span_induction (p := fun U _ => ∀ g : C.F,
      C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z (g • U) +
        C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X (g • U) +
        C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y (g • U) = 0) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨f, rfl⟩ g
      exact jacobi_grad_smul C X Y Z f g
    · intro g; unfold TestCalculus.distrlieExt TestCalculus.bnabla TestCalculus.bnablaExt; simp
    · intro U₁ U₂ _ _ h1 h2 g
      simp only [smul_add, distrlieExt_add_right]
      linarith [h1 g, h2 g]
    · intro a U _ hU g
      rw [smul_smul]; exact hU (g * a)
  simpa [one_smul] using hgen W (C.span_grad W) 1

private lemma R_up_skew_XY (X Y Z W : C.V) :
    C.R_up X Y Z W = - C.R_up Y X Z W := by
  unfold TestCalculus.R_up TestCalculus.bnabla TestCalculus.bnablaExt
  have hbr : C.bracket Y X = - C.bracket X Y := by unfold TestCalculus.bracket; abel
  have hdb : C.divBr 1 Y X = - C.divBr 1 X Y := by
    unfold TestCalculus.divBr
    rw [← map_neg]
    congr 1; abel
  rw [hbr, hdb, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
    show - - C.ip (C.cov (C.bracket X Y) W) Z - C.ip Z W * - C.divBr 1 X Y =
      - (- C.ip (C.cov (C.bracket X Y) W) Z - C.ip Z W * C.divBr 1 X Y) by ring,
    C.int.map_neg]
  ring

private lemma R_up_bianchi (X Y Z W : C.V) :
    C.R_up X Y Z W + C.R_up Y Z X W + C.R_up Z X Y W = 0 := by
  have hj := jacobi_all C X Y Z W
  have heq : C.R_up X Y Z W + C.R_up Y Z X W + C.R_up Z X Y W =
      -(C.distrlieExt (C.bracket X Y) (C.divBr 1 X Y) Z W +
        C.distrlieExt (C.bracket Y Z) (C.divBr 1 Y Z) X W +
        C.distrlieExt (C.bracket Z X) (C.divBr 1 Z X) Y W) := by
    unfold TestCalculus.R_up TestCalculus.distrlieExt TestCalculus.bnabla TestCalculus.bnablaExt
      TestCalculus.bracket
    simp only [map_sub, LinearMap.sub_apply]
    simp only [← C.int.map_sub, ← C.int.map_add, ← C.int.map_neg]
    congr 1; ring
  rw [heq, hj, neg_zero]

private lemma R_down_skew_ZW (X Y Z W : C.V) (f : C.F) :
    C.R_down X Y Z W f = - C.R_down X Y W Z f := by
  have hcov_br : ∀ A B : C.V, C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) A (f • B) =
      C.int (f * C.ip (C.cov (C.bracket X Y) A) B) := fun A B => by
    unfold TestCalculus.bnablaExt
    have hmc := C.metric_compat (C.bracket X Y) A (f • B)
    have h1 := divBr_ibp C 1 (C.ip A (f • B)) X Y
    rw [one_mul] at h1
    rw [C.int.map_sub, h1, sub_neg_eq_add, ← C.int.map_add]
    congr 1
    change - C.ip (C.cov (C.bracket X Y) (f • B)) A +
        C.ip (C.bracket X Y) (C.grad (C.ip A (f • B))) = f * C.ip (C.cov (C.bracket X Y) A) B
    rw [hmc, C.ip_symm (C.cov (C.bracket X Y) (f • B)) A, C.cov_smul_right]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hA : C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) Z (f • W) +
      C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) W (f • Z) =
      C.int (f * C.act (C.bracket X Y) (C.ip Z W)) := by
    rw [hcov_br Z W, hcov_br W Z, ← C.int.map_add]
    congr 1
    unfold TestCalculus.act
    rw [C.metric_compat (C.bracket X Y) Z W, C.ip_symm Z (C.cov (C.bracket X Y) W)]
    ring
  have hB : (C.bnabla X (C.cov Y Z) (f • W) - C.bnabla Y (C.cov X Z) (f • W)) +
      (C.bnabla X (C.cov Y W) (f • Z) - C.bnabla Y (C.cov X W) (f • Z)) =
      C.int (f * C.act (C.bracket X Y) (C.ip Z W)) := by
    unfold TestCalculus.bnabla TestCalculus.bnablaExt
    rw [← C.int.map_sub, ← C.int.map_sub, ← C.int.map_add]
    have hstep : C.int
        ((- C.ip (C.cov X (f • W)) (C.cov Y Z) - C.ip (C.cov Y Z) (f • W) * C.div X -
            (- C.ip (C.cov Y (f • W)) (C.cov X Z) - C.ip (C.cov X Z) (f • W) * C.div Y)) +
          (- C.ip (C.cov X (f • Z)) (C.cov Y W) - C.ip (C.cov Y W) (f • Z) * C.div X -
            (- C.ip (C.cov Y (f • Z)) (C.cov X W) - C.ip (C.cov X W) (f • Z) * C.div Y))) =
        C.int (-(C.act Y (C.ip Z W) * C.div (f • X)) + C.act X (C.ip Z W) * C.div (f • Y)) := by
      congr 1
      simp only [C.cov_smul_right, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, C.div_smul f X, C.div_smul f Y]
      have hm1 := C.metric_compat Y Z W
      have hm2 := C.metric_compat X Z W
      unfold TestCalculus.act
      rw [C.ip_symm W (C.cov Y Z), C.ip_symm W (C.cov X Z), C.ip_symm (C.cov Y W) Z, C.ip_symm (C.cov X W) Z,
        C.ip_symm (C.cov X W) (C.cov Y Z), C.ip_symm (C.cov Y W) (C.cov X Z), hm1, hm2]
      ring
    rw [hstep, C.int.map_add, C.int.map_neg, C.ibp (C.act Y (C.ip Z W)) (f • X),
      C.ibp (C.act X (C.ip Z W)) (f • Y), neg_neg, ← C.int.map_neg, ← C.int.map_add]
    congr 1
    change C.act (f • X) (C.act Y (C.ip Z W)) + (- C.act (f • Y) (C.act X (C.ip Z W))) =
      f * C.act (C.bracket X Y) (C.ip Z W)
    rw [act_smul, act_smul, act_bracket]
    ring
  have hsum : C.R_down X Y Z W f + C.R_down X Y W Z f = 0 := by
    calc C.R_down X Y Z W f + C.R_down X Y W Z f
        = (C.bnabla X (C.cov Y Z) (f • W) - C.bnabla Y (C.cov X Z) (f • W) +
            (C.bnabla X (C.cov Y W) (f • Z) - C.bnabla Y (C.cov X W) (f • Z))) -
          (C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) Z (f • W) +
            C.bnablaExt (C.bracket X Y) (C.divBr 1 X Y) W (f • Z)) := by
              unfold TestCalculus.R_down TestCalculus.R_up; ring
      _ = 0 := by rw [hB, hA, sub_self]
  linarith

private lemma R_down_pair_symm (X Y Z W : C.V) (f : C.F) :
    C.R_down X Y Z W f = C.R_down Z W X Y f := by
  have h1 : ∀ A B C' D : C.V, C.R_down A B C' D f = - C.R_down B A C' D f :=
    fun A B C' D => R_up_skew_XY C A B C' (f • D)
  have h2 : ∀ A B C' D : C.V, C.R_down A B C' D f = - C.R_down A B D C' f :=
    fun A B C' D => R_down_skew_ZW C A B C' D f
  have h3 : ∀ A B C' D : C.V, C.R_down A B C' D f + C.R_down B C' A D f + C.R_down C' A B D f = 0 :=
    fun A B C' D => R_up_bianchi C A B C' (f • D)
  have s1 : C.R_down X Y Z W f = - C.R_down Z X Y W f - C.R_down Y Z X W f := by
    linarith [h3 X Y Z W]
  have s2 : C.R_down X Y Z W f = C.R_down Z X W Y f + C.R_down Y Z W X f := by
    linarith [s1, h2 Z X Y W, h2 Y Z X W]
  have s3 : C.R_down X Y Z W f =
      - C.R_down X W Z Y f - C.R_down W Z X Y f - C.R_down Z W Y X f - C.R_down W Y Z X f := by
    linarith [s2, h3 Z X W Y, h3 Y Z W X]
  have s4 : C.R_down X Y Z W f =
      2 * C.R_down Z W X Y f + C.R_down X W Y Z f + C.R_down W Y X Z f := by
    linarith [s3, h1 W Z X Y, h2 Z W Y X, h2 X W Z Y, h2 W Y Z X]
  have s5 : C.R_down X W Y Z f + C.R_down W Y X Z f = - C.R_down Y X W Z f := by
    linarith [h3 X W Y Z]
  linarith [s4, s5, h1 Y X W Z, h2 X Y W Z]

private lemma R_down_mul_W (X Y Z W : C.V) (f g : C.F) :
    C.R_down X Y Z W (f * g) = C.R_down X Y Z (f • W) g := by
  unfold TestCalculus.R_down
  rw [smul_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_02282.main := by
  intro C
  refine ⟨bnabla_consistent C, divBr_ibp C, ?_, jacobi_all C, ?_⟩
  · intro X dX Y f g _
    exact distrlieExt_grad_smul C X dX Y f g
  · intro X Y Z W f g
    have hxy := R_up_skew_XY C X Y Z (f • W)
    have hzw := R_down_skew_ZW C X Y Z W f
    have hpair := R_down_pair_symm C X Y Z W f
    have hbi := R_up_bianchi C X Y Z W
    have hmW := R_down_mul_W C X Y Z W f g
    have hmZ : C.R_down X Y Z W (f * g) = C.R_down X Y (f • Z) W g := by
      rw [R_down_skew_ZW C X Y Z W (f * g), R_down_mul_W, ← R_down_skew_ZW]
    have hmX : C.R_down X Y Z W (f * g) = C.R_down (f • X) Y Z W g := by
      rw [R_down_pair_symm C X Y Z W (f * g), R_down_skew_ZW C Z W X Y (f * g), R_down_mul_W,
        ← R_down_skew_ZW, ← R_down_pair_symm]
    have hmY : C.R_down X Y Z W (f * g) = C.R_down X (f • Y) Z W g := by
      rw [R_down_pair_symm C X Y Z W (f * g), R_down_mul_W, ← R_down_pair_symm]
    exact ⟨hxy, hzw, hpair, hbi, hmX, hmY, hmZ, hmW⟩

end Helpers
