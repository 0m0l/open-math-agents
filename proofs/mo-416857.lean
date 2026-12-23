import OMAStatements.S_mo_416857

open Finset

lemma OMA.inj_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : {a : Finset ι // a.Nonempty} → ℝ)
    (hv : ∀ S : Finset ι, (∑ a with ¬ Disjoint a.val S, v a) = 0) : v = 0 := by
  have hD : ∀ T : Finset ι, (∑ a with Disjoint a.val T, v a) = 0 := by
    intro T
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun a : {a : Finset ι // a.Nonempty} => Disjoint a.val T) v
    have h2 : (∑ a, v a) = 0 := by
      have := hv Finset.univ
      rw [← this]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_univ, mem_filter, true_and]
      constructor
      · intro _ h
        obtain ⟨x, hx⟩ := a.2
        exact Finset.disjoint_left.mp h hx (mem_univ x)
      · intro _; trivial
    rw [hv T, h2] at h1
    linarith
  have key : ∀ n, ∀ b : {a : Finset ι // a.Nonempty}, b.val.card = n → v b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb
      have := hD b.valᶜ
      rw [Finset.sum_eq_single b] at this
      · exact this
      · intro a ha hab
        simp only [mem_filter, mem_univ, true_and] at ha
        have hsub : a.val ⊆ b.val := by
          rw [← compl_compl b.val]
          exact Finset.subset_compl_iff_disjoint_right.mpr ha
        have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        exact ih a.val.card (hb ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)) a rfl
      · intro h
        exfalso; apply h
        simp only [mem_filter, mem_univ, true_and]
        exact disjoint_compl_right
  funext b
  exact key _ b rfl

theorem OMA.solution : type_of% @OMA.S_mo_416857.main := by
  intro ι _ _ H hH
  let N := {a : Finset ι // a.Nonempty}
  let L : (N → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun w S => ∑ a with ¬ Disjoint a.val S.val, w a
      map_add' := by
        intro x y; funext S; simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x; funext S; simp [Finset.mul_sum] }
  have hinj : Function.Injective L := by
    intro x y hxy
    have h := OMA.inj_aux (x - y) (by
      intro S
      by_cases hS : S.Nonempty
      · have := congrFun hxy ⟨S, hS⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at this
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        convert this using 2
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        simp)
    exact sub_eq_zero.mp h
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj (fun S => H S.val)
  have hsol : ∀ S : Finset ι, (∑ a with ¬ Disjoint a.val S, w a) = H S := by
    intro S
    by_cases hS : S.Nonempty
    · exact congrFun hw ⟨S, hS⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp [hH]
  refine ⟨w, hsol, ?_⟩
  intro y hy
  have h := OMA.inj_aux (y - w) (by
    intro S
    rw [← sub_eq_zero.mpr ((hy S).trans (hsol S).symm), ← Finset.sum_sub_distrib]
    rfl)
  exact sub_eq_zero.mp h
