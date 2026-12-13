import OMAStatements.S_mo_309522

open OMA.S_mo_309522

namespace OMA.P_mo_309522

theorem pd_mul {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (a b : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    pd k (fun y => a y * b y) x = a x * pd k b x + b x * pd k a x := by
  unfold pd
  rw [fderiv_fun_mul ha hb]
  simp [smul_eq_mul]

end OMA.P_mo_309522

open OMA.P_mo_309522

theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d W hW k f hf x
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ i, (W y i) ^ 2
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ i, pd i (fun z => W z i) y
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun y => A y - B y
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y => W y k
  change V x * (w x * pd k f x + pd k (fun y => w y * f y) x)
    - (w x * pd k (fun y => V y * f y) x +
      pd k (fun y => w y * (V y * f y)) x)
    = -2 * w x * (pd k A x - ∑ i, pd k (fun y => pd i (fun z => W z i) y) x) * f x
  have hcoord (i : Fin d) : ContDiff ℝ 2 (fun y => W y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW
  have hcoord1 (i : Fin d) : ContDiff ℝ 1 (fun y => W y i) :=
    (hcoord i).of_le (by norm_num)
  have hpart (i : Fin d) : ContDiff ℝ 1 (fun y => pd i (fun z => W z i) y) := by
    unfold pd
    exact ((hcoord i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hA : ContDiff ℝ 1 A := by
    exact ContDiff.sum (fun i _ => (hcoord1 i).pow 2)
  have hB : ContDiff ℝ 1 B := by
    exact ContDiff.sum (fun i _ => hpart i)
  have hV : ContDiff ℝ 1 V := hA.sub hB
  have hw : DifferentiableAt ℝ w x := (hcoord1 k).differentiable_one x
  have hfx : DifferentiableAt ℝ f x := hf.differentiable_one x
  have hVx : DifferentiableAt ℝ V x := hV.differentiable_one x
  have hpdB : pd k B x = ∑ i, pd k (fun y => pd i (fun z => W z i) y) x := by
    change fderiv ℝ (fun y => ∑ i, pd i (fun z => W z i) y) x (EuclideanSpace.single k 1) =
      ∑ i, fderiv ℝ (fun y => pd i (fun z => W z i) y) x (EuclideanSpace.single k 1)
    rw [fderiv_fun_sum (fun i _ => (hpart i).differentiable_one x)]
    simp only [sum_apply]
  have hpdV : pd k V x = pd k A x - pd k B x := by
    unfold V pd
    rw [fderiv_fun_sub (hA.differentiable_one x) (hB.differentiable_one x)]
    simp
  rw [pd_mul k x w f hw hfx,
      pd_mul k x w (fun y => V y * f y) hw (hVx.mul hfx),
      pd_mul k x V f hVx hfx, hpdV, hpdB]
  ring
