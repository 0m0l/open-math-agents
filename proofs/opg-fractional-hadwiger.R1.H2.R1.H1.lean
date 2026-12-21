import OMAReductions.R_opg_fractional_hadwiger_R1_H2_R1

open Finset
noncomputable section
private def incidence {V J : Type} [Fintype J] (sets : J → Finset V) :
    (V → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, ∑ v ∈ sets j, (LinearMap.proj v).smulRight (LinearMap.proj j)

theorem game_cover {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [Nonempty V] [Nonempty J]
    (sets : J → Finset V) :
    ∃ x ∈ stdSimplex ℝ V, ∃ y ∈ stdSimplex ℝ J, ∃ t : ℝ,
      (∀ j, ∑ v ∈ sets j, x v ≤ t) ∧ (∀ v, t ≤ ∑ j, if v ∈ sets j then y j else 0) := by
  classical
  let A := incidence sets
  let f := fun x y => A x y
  obtain ⟨x,hx,y,hy,h⟩ := Sion.exists_isSaddlePointOn' (f := f)
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary V)⟩ (isCompact_stdSimplex ℝ V)
    (fun y _ => (A.flip y).continuous_on_pi.continuousOn.lowerSemicontinuousOn)
    (fun y _ => ((A.flip y).convexOn (convex_stdSimplex ℝ V)).quasiconvexOn)
    (convex_stdSimplex ℝ J) (isCompact_stdSimplex ℝ J)
    (fun x _ => (A x).continuous_on_pi.continuousOn.upperSemicontinuousOn)
    (fun x _ => ((A x).concaveOn (convex_stdSimplex ℝ J)).quasiconcaveOn)
    (convex_stdSimplex ℝ V) ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  refine ⟨x,hx,y,hy,f x y,?_,?_⟩
  · intro j
    have hh := h x hx _ (single_mem_stdSimplex ℝ j)
    simpa [f,A,incidence,LinearMap.smulRight_apply,Finset.sum_mul,Pi.single_apply,
      mul_ite,Finset.sum_ite_irrel] using hh
  · intro v
    have hh := h _ (single_mem_stdSimplex ℝ v) y hy
    simpa [f,A,incidence,LinearMap.smulRight_apply,Pi.single_apply,ite_mul] using hh



open OMA.S_opg_fractional_hadwiger
theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1_H2_R1.H1 := by
  classical
  intro V _ _ G b upper
  have hb : 0 ≤ b := by simpa using upper (fun _ => 0) (by simp) (by simp)
  have lower : BddBelow {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) ∧ s = ∑ I, w I} :=
    ⟨0,by rintro _ ⟨w,hw,_,_,rfl⟩; exact sum_nonneg (fun I _ => hw I)⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · apply le_trans (csInf_le lower (a := (0:ℝ)) ?_) hb
    exact ⟨fun _ => 0,by simp,by simp,fun v => isEmptyElim v,by simp⟩
  let sets := fun I : Finset V => if G.IsIndepSet (I : Set V) then I else ∅
  obtain ⟨x,hx,y,hy,t,hcols,hrows⟩ := game_cover sets
  have single (v : V) : x v ≤ t := by
    have hi : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
    simpa [sets,hi] using hcols {v}
  have ht : 0 < t := by
    by_contra! bad
    have z := sum_nonpos (s := (univ : Finset V)) (fun v _ => (single v).trans bad)
    rw [hx.2] at z
    norm_num at z
  have bound := upper (fun v => x v / t) (fun v => div_nonneg (hx.1 v) ht.le) (by
    intro I hi
    rw [← sum_div,div_le_one ht]
    simpa [sets,hi] using hcols I)
  rw [← sum_div,hx.2] at bound
  let w := fun I : Finset V => if G.IsIndepSet (I : Set V) then y I / t else 0
  have hw (I) : 0 ≤ w I := by dsimp [w]; split <;> simp_all [div_nonneg (hy.1 I) ht.le]
  have cover (v : V) : 1 ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I := by
    rw [sum_filter]
    have eq : (∑ I : Finset V, if v ∈ I then w I else 0) =
        (∑ I : Finset V, if v ∈ sets I then y I else 0)/t := by
      rw [sum_div]
      apply sum_congr rfl
      intro I _
      by_cases hi : G.IsIndepSet (I : Set V) <;> by_cases hv : v ∈ I <;> simp [sets,w,hi,hv]
    rw [eq,le_div_iff₀ ht,one_mul]
    exact hrows v
  have total : (∑ I, w I) ≤ 1/t := calc
    _ ≤ ∑ I, y I/t := sum_le_sum (by intro I _; dsimp [w]; split <;> simp_all [div_nonneg (hy.1 I) ht.le])
    _ = _ := by rw [← sum_div,hy.2]
  apply le_trans (csInf_le lower ?_) (total.trans bound)
  refine ⟨w,hw,?_,cover,rfl⟩
  intro I hn
  by_contra hi
  exact hn (by simp [w,hi])

