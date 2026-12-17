import OMAStatements.S_mo_275978
namespace OMA.TripleFamily
open OMA.S_mo_275978 Set Filter Metric Real
open scoped Topology
noncomputable section

theorem patch (a b : ℂ → ℂ → ℂ)
    (ha : ∀ w ≠ 0, Differentiable ℂ (a w))
    (hb : ContinuousOn b.uncurry {x : ℂ × ℂ | x.2 ≠ 0})
    (hab : ∀ w ≠ 0, ∀ z ≠ 0, a w z / w = b w z / z)
    (hs : ∀ w ≠ 0, a (-w) 0 = a w 0) :
    ∃ h : ℂ → ℂ, Continuous h ∧ h 0 = 0 ∧ ∀ w ≠ 0, h w = a w 0 / w := by
  let h (w : ℂ) := circleAverage (fun z => b w z / z) 0 1
  have hc : Continuous h := by
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ _ _).const_smul
    change Continuous fun x : ℂ × ℝ => b x.1 (circleMap 0 1 x.2) / circleMap 0 1 x.2
    have hn (x : ℂ × ℝ) : circleMap 0 1 x.2 ≠ 0 := circleMap_ne_center (by norm_num)
    have hf : Continuous fun x : ℂ × ℝ => (x.1,circleMap 0 1 x.2) := by fun_prop
    exact (hb.comp_continuous hf (fun x => hn x)).div (by fun_prop) hn
  have he (w : ℂ) (hw : w ≠ 0) : h w = a w 0 / w := by
    have hd : Differentiable ℂ (fun z => a w z / w) := (ha w hw).div_const w
    refine (circleAverage_congr_sphere (f₂ := fun z => a w z / w) ?_).trans hd.diffContOnCl.circleAverage
    intro z hz
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    exact (hab w hw z hn).symm
  have ho : Set.EqOn (fun w => h (-w)) (fun w => -h w) ({0}ᶜ : Set ℂ) := by
    intro w hw
    change w ≠ 0 at hw
    simp [he _ hw, he _ (neg_ne_zero.mpr hw), hs w hw, div_neg]
  have h0 := ho.closure (hc.comp continuous_neg) hc.neg ((dense_compl_singleton (0 : ℂ)) 0)
  change h (-(0 : ℂ)) = -h 0 at h0
  rw [neg_zero] at h0
  exact ⟨h,hc,by linear_combination (norm := ring) h0 / 2,he⟩

def weight {n : ℕ} (i : Fin n) : ℂ := (i.val : ℂ) - (i.rev.val : ℂ)

theorem weight_rev {n : ℕ} (i : Fin n) : weight i.rev = -weight i := by
  simp [weight]

theorem weight_inj {n : ℕ} : Function.Injective (@weight n) := by
  intro i j h
  have h' : (i.val : ℂ) + j.rev.val = j.val + i.rev.val := by
    unfold weight at h; linear_combination h
  have hn : i.val + j.rev.val = j.val + i.rev.val := by exact_mod_cast h'
  apply Fin.ext
  simp only [Fin.val_rev] at hn
  omega

theorem weight_sum (n : ℕ) : ∑ i : Fin n, weight i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n)) (@weight n)
  change (∑ i : Fin n, weight i.rev) = _ at h
  simp only [weight_rev, Finset.sum_neg_distrib] at h
  linear_combination (norm := ring) -h / 2

def coord (w z : ℂ) (d : Fin 3) := if d = 0 then w else if d = 1 then z else 0
def cloud (n : ℕ) (w z : ℂ) : Config n := fun i d => coord w z d * weight i

theorem cloud_valid (n : ℕ) (w z : ℂ) (hn : w ≠ 0 ∨ z ≠ 0) : cloud n w z ∈ regular n := by
  constructor
  · intro i j he
    apply weight_inj
    rcases hn with hw|hz
    · exact mul_left_cancel₀ hw (by simpa [cloud,coord] using congrFun he 0)
    · exact mul_left_cancel₀ hz (by simpa [cloud,coord] using congrFun he 1)
  · ext d
    simp [cloud, Finset.sum_apply, ← Finset.mul_sum, weight_sum]

theorem cloud_neg (n : ℕ) (w z : ℂ) :
    cloud n (-w) (-z) = cloud n w z ∘ Fin.revPerm := by
  funext i d
  change coord (-w) (-z) d * weight i = coord w z d * weight i.rev
  rw [weight_rev]; fin_cases d <;> simp [coord]

theorem cloud_diff (n : ℕ) : Differentiable ℂ (fun x : ℂ × ℂ => cloud n x.1 x.2) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro d
  fin_cases d <;> simp [cloud, coord]

theorem cloud_diag {n : ℕ} (w z : ℂ) (d : Fin 3) (U : (Mat n)ˣ) :
    (U : Mat n) * Matrix.diagonal (fun i => cloud n w z i d) * (↑U⁻¹ : Mat n) =
      coord w z d • ((U : Mat n) * Matrix.diagonal weight * (↑U⁻¹ : Mat n)) := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

theorem no_family (n : ℕ) : ¬ HasFamily (n+2) := by
  classical
  let N := n+2
  rintro ⟨F,hd,hs,horb⟩
  let a (i j : Fin N) (w z : ℂ) := F (cloud N w z) 0 i j
  let b (i j : Fin N) (w z : ℂ) := F (cloud N w z) 1 i j
  have hp (i j : Fin N) : ∃ h : ℂ → ℂ, Continuous h ∧ h 0 = 0 ∧
      ∀ w ≠ 0, h w = a i j w 0 / w := by
    apply patch (a i j) (b i j)
    · intro w hw
      apply differentiableOn_univ.mp
      exact (hd 0 i j).comp ((cloud_diff N).comp (show Differentiable ℂ (fun z : ℂ => (w,z)) by fun_prop)).differentiableOn
        (fun z _ => cloud_valid N w z (Or.inl hw))
    · exact (hd 1 i j).continuousOn.comp (cloud_diff N).continuous.continuousOn
        (fun x hx => cloud_valid N x.1 x.2 (Or.inr hx))
    · intro w hw z hz
      obtain ⟨U,hU⟩ := horb _ (cloud_valid N w z (Or.inl hw))
      have hu d := (hU d).trans (cloud_diag w z d U)
      unfold a b
      rw [hu 0,hu 1]
      simp [coord,hw,hz,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀]
    · intro w hw
      have e := hs _ (cloud_valid N w 0 (Or.inl hw)) Fin.revPerm
      have e' := cloud_neg N w 0
      simp only [neg_zero] at e'
      exact congrArg (fun G : Fin 3 → Mat N => G 0 i j) (e' ▸ e)
  choose h hc h0 he using hp
  let H (w : ℂ) : Mat N := fun i j => h i j w
  have hH : Continuous H := continuous_pi fun i => continuous_pi fun j => hc i j
  have hH0 : H 0 = 0 := by ext i j; exact h0 i j
  let c := weight (0 : Fin (n+2))
  have hcn : c ≠ 0 := by
    intro hz
    have hw : weight (0 : Fin (n+2)) = 0 := hz
    have hh : weight (0 : Fin (n+2)).rev = weight (0 : Fin (n+2)) := by rw [weight_rev,hw,neg_zero]
    have hv := congrArg Fin.val (weight_inj hh)
    simp [Fin.val_rev] at hv
  let D : Mat N := Matrix.diagonal weight
  let K : Mat N := c • (1 : Mat N)
  have hdK : (D-K).det = 0 := by
    have hK : K = Matrix.diagonal (fun _ : Fin N => c) := by
      rw [show K = c • Matrix.diagonal (fun _ : Fin N => (1 : ℂ)) by simp [K,Matrix.diagonal_one],
        ← Matrix.diagonal_smul]
      congr 1; funext i; simp
    rw [hK, show D = Matrix.diagonal weight from rfl, Matrix.diagonal_sub, Matrix.det_diagonal]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n+2)))
    exact sub_self c
  have hdet : Set.EqOn (fun w => (H w - K).det) (fun _ => 0) ({0}ᶜ : Set ℂ) := by
    intro w hw
    change w ≠ 0 at hw
    obtain ⟨U,hU⟩ := horb _ (cloud_valid N w 0 (Or.inl hw))
    have heq : H w = (U : Mat N) * D * (↑U⁻¹ : Mat N) := by
      ext i j
      change h i j w = _
      rw [he i j w hw]
      unfold a
      rw [(hU 0).trans (cloud_diag w 0 0 U)]
      simp [coord,D,Matrix.smul_apply,smul_eq_mul,hw,mul_div_cancel_left₀]
    have hfix : (U : Mat N) * K * (↑U⁻¹ : Mat N) = K := by
      simp [K,Matrix.mul_smul,Matrix.smul_mul]
    calc
      (H w - K).det = ((U : Mat N) * (D-K) * (↑U⁻¹ : Mat N)).det := by
        rw [mul_sub,sub_mul,hfix,heq]
      _ = 0 := (Matrix.det_units_conj U _).trans hdK
  have e := hdet.closure (hH.sub continuous_const).matrix_det continuous_const
    ((dense_compl_singleton (0 : ℂ)) 0)
  change (H 0 - K).det = 0 at e
  simp [hH0,K,Matrix.det_neg,Matrix.det_smul,hcn] at e

end
end OMA.TripleFamily

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275978.main) := by
  intro h
  exact OMA.TripleFamily.no_family 2 (h 2)
