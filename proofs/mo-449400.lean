import OMAStatements.S_mo_449400

open OMA.S_mo_449400

namespace OMA.P_mo_449400

open Set ContinuousLinearMap

lemma sep {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (y : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hs : ∀ x, Solves F x (fun t => y t x))
    (hu : ∀ x u, Solves F x u → ∀ t ≥ 0, u t = y t x)
    (hF : ∀ i x z, x i = z i → F x i = F z i)
    (t : ℝ) (ht : t ≥ 0) (i : Fin n) (x z : Fin n → ℝ) (hxz : x i = z i) :
    y t x i = y t z i := by
  classical
  let u : ℝ → (Fin n → ℝ) := fun s j => if j = i then y s x j else y s z j
  have hsol : Solves F z u := by
    refine ⟨?_, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst hj
        simp only [u, if_pos rfl]
        exact (congrFun (hs x).1 _).trans hxz
      · simp only [u, if_neg hj]
        exact congrFun (hs z).1 j
    · intro s hs0
      rw [hasDerivWithinAt_pi]
      intro j
      have hx := hasDerivWithinAt_pi.mp ((hs x).2 s hs0) j
      have hz := hasDerivWithinAt_pi.mp ((hs z).2 s hs0) j
      by_cases hj : j = i
      · subst hj
        simp only [u, if_pos rfl]
        convert hx using 1
        apply hF
        simp
      · simp only [u, if_neg hj]
        convert hz using 1
        apply hF
        simp [hj]
  have := congrFun (hu z u hsol t ht) i
  simp only [u, if_pos rfl] at this
  exact this

end OMA.P_mo_449400

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F y hs hu hc hF t ht
  let g : Fin n → ℝ → ℝ := fun i s => y t (fun _ => s) i
  have hg : ∀ i, Continuous (g i) := by
    intro i
    exact (continuous_apply i).comp ((hc t ht).comp (continuous_pi (fun _ => continuous_id)))
  refine ⟨fun x => ∑ i, ∫ s in (0:ℝ)..(x i), g i s, fun x => ?_⟩
  have key : ∀ i, HasFDerivAt (fun x : Fin n → ℝ => ∫ s in (0:ℝ)..(x i), g i s)
      (y t x i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    intro i
    have h1 := ((hg i).integral_hasStrictDerivAt 0 (x i)).hasDerivAt
    have h2 := h1.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
    have he : g i (x i) = y t x i :=
      OMA.P_mo_449400.sep F y hs hu hF t ht i (fun _ => x i) x rfl
    rw [he] at h2
    exact h2
  exact HasFDerivAt.fun_sum (fun i _ => key i)
