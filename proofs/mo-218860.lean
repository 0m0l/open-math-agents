import OMAStatements.S_mo_218860

/-!
The generic two-variable calculation in loup blanc's MathOverflow answer
(https://mathoverflow.net/a/219043) gives a cubic relation. Here it is shown
necessary and sufficient for an arbitrary kernel vector with nonzero linear
part, including the exceptional coordinate charts. For general Veronese
coordinates, a nonzero linear entry of the difference of two vectors
determines the sum of the corresponding coordinates, and the mixed quadratic
entries then determine the sums in every coordinate. These data recover both
points and give a kernel criterion for arbitrary numbers of variables,
degrees, and rows.
-/

namespace OMA.S_mo_218860

private lemma kernel_difference {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (x y : ι → ℝ) :
    A.mulVec (x-y) = 0 ↔ A.mulVec x = A.mulVec y := by rw [Matrix.mulVec_sub,sub_eq_zero]

private lemma midpoint_of_cubic (a b c d e : ℝ) (h : b^2*c-2*a*b*d+a^2*e=0)
    (hn : ¬(a=0 ∧ b=0)) : ∃ u w : ℝ, a*u=c ∧ a*w+b*u=2*d ∧ b*w=e := by
  by_cases ha : a=0
  · subst a
    have hb : b≠0 := fun h => hn ⟨rfl,h⟩
    have hc : c=0 := by
      have eq : b^2*c=0 := by linear_combination h
      exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hb)
    refine ⟨2*d/b,e/b,by simp [hc],?_,?_⟩ <;> field_simp
    ring
  · refine ⟨c/a,(2*a*d-b*c)/a^2,?_,?_,?_⟩ <;> field_simp
    · ring
    · linear_combination -h

private theorem quadratic_test (m : ℕ) (A : Matrix (Fin m) (Fin 5) ℝ) :
    Function.Injective (fun x : ℝ × ℝ => A.mulVec (quadratic x)) ↔
      ∀ v, A.mulVec v = 0 → (v 1)^2*v 2 - 2*v 0*v 1*v 3 + (v 0)^2*v 4 = 0 → v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro inj v hv hc
    by_contra hn
    obtain ⟨u,w,hu,hm,hw⟩ := midpoint_of_cubic _ _ _ _ _ hc hn
    let x : ℝ × ℝ := ((u+v 0)/2,(w+v 1)/2)
    let y : ℝ × ℝ := ((u-v 0)/2,(w-v 1)/2)
    have hd : quadratic x - quadratic y = v := by
      funext i; fin_cases i <;> simp [quadratic,x,y] <;> nlinarith
    have eq := inj ((kernel_difference A _ _).mp (hd ▸ hv))
    have h₁ : (u+v 0)/2=(u-v 0)/2 := congrArg Prod.fst eq
    have h₂ : (w+v 1)/2=(w-v 1)/2 := congrArg Prod.snd eq
    exact hn ⟨by linarith,by linarith⟩
  · intro h x y eq
    let v := quadratic x - quadratic y
    have hc : (v 1)^2*v 2-2*v 0*v 1*v 3+(v 0)^2*v 4=0 := by simp [v,quadratic];ring
    obtain ⟨h₁,h₂⟩ := h v ((kernel_difference A _ _).mpr eq) hc
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

private lemma recovered_difference {d p : ℕ} (hp : 2 ≤ p) (x y : Fin d → ℝ)
    (j : Fin d) (hj : x j-y j ≠ 0) :
    reconstructed hp (veronese x - veronese y) j 1 = x ∧
    reconstructed hp (veronese x - veronese y) j (-1) = y := by
  have hm (i : Fin d) : midpointSum hp (veronese x - veronese y) j i = x i+y i := by
    simp [midpointSum,linIdx,quadIdx,veronese]; field_simp; ring
  constructor <;> funext i <;> rw [reconstructed,hm] <;> simp [linIdx,veronese]; ring

private theorem general_test (d m p : ℕ) (hp : 2 ≤ p) (A : Matrix (Fin m) (Mono d p) ℝ) :
    Function.Injective (fun x : Fin d → ℝ => A.mulVec (veronese x)) ↔
      ∀ v, A.mulVec v = 0 → ∀ j, v (linIdx hp j) ≠ 0 →
        ∃ s, v s ≠ veronese (reconstructed hp v j 1) s - veronese (reconstructed hp v j (-1)) s := by
  classical
  constructor
  · intro hinj v hv j hj
    by_contra! hall
    have he : veronese (reconstructed hp v j 1) - veronese (reconstructed hp v j (-1)) = v :=
      funext fun s => (hall s).symm
    have eq := hinj ((kernel_difference A _ _).mp (he ▸ hv))
    have h := congrFun eq j
    unfold reconstructed at h
    exact hj (by linarith)
  · intro h x y heq
    by_contra hxy
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp hxy
    have hv := (kernel_difference A _ _).mpr heq
    have hdiff : (veronese x-veronese y : Mono d p → ℝ) (linIdx hp j) ≠ 0 := by
      simpa [veronese,linIdx] using sub_ne_zero.mpr hj
    obtain ⟨s,hs⟩ := h _ hv j hdiff
    obtain ⟨e₁,e₂⟩ := recovered_difference hp x y j (sub_ne_zero.mpr hj)
    simp [e₁,e₂] at hs

end OMA.S_mo_218860

theorem OMA.solution : type_of% @OMA.S_mo_218860.main := by
  refine ⟨OMA.S_mo_218860.quadratic_test,OMA.S_mo_218860.general_test,?_⟩
  intro d m A
  constructor
  · intro h v hv
    exact h (by simpa using hv)
  · intro h v w he
    exact sub_eq_zero.mp (h (v-w) ((OMA.S_mo_218860.kernel_difference A _ _).mpr he))
