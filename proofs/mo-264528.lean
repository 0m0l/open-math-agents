import OMAStatements.S_mo_264528

namespace OMA.S_mo_264528

open scoped InnerProductSpace
open Set
open Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq E]

omit [DecidableEq E] in
private theorem chamber_mono {S T : Finset E} (h : S ⊆ T) :
    chamber T ⊆ chamber S := fun _ hx _ hv => hx _ (h hv)

private theorem exists_reduced (S : Finset E) : ∃ T, Reduced S T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v ∈ S, chamber (S.erase v) ≠ chamber S
    · exact ⟨S, Subset.rfl, rfl, h⟩
    · push Not at h
      obtain ⟨v, hv, he⟩ := h
      obtain ⟨T, ht, hc, hm⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      exact ⟨T, ht.trans (Finset.erase_subset _ _), hc.trans he, hm⟩

private theorem chamber_open (S : Finset E) : IsOpen (chamber S) := by
  induction S using Finset.induction_on with
  | empty =>
    convert isOpen_univ using 1
    ext x
    simp [chamber]
  | @insert v S hv ih =>
    have he : chamber (insert v S) = {x : E | 0 < ⟪v, x⟫_ℝ} ∩ chamber S := by
      ext x
      simp [chamber]
    rw [he]
    exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter ih

private theorem wall_witness {T : Finset E} {v : E} (hv : v ∈ T)
    (hn : (chamber T).Nonempty) (hm : chamber (T.erase v) ≠ chamber T) :
    ∃ p ∈ chamber (T.erase v), ⟪v, p⟫_ℝ = 0 := by
  obtain ⟨x, hx⟩ := hn
  have hy : ∃ y ∈ chamber (T.erase v), y ∉ chamber T := by
    by_contra! hy
    exact hm (Subset.antisymm hy (chamber_mono (Finset.erase_subset _ _)))
  obtain ⟨y, hy, hny⟩ := hy
  have hvy : ⟪v, y⟫_ℝ ≤ 0 := by
    by_contra! hp
    apply hny
    intro w hw
    by_cases h : w = v
    · simpa [h] using hp
    · exact hy w (Finset.mem_erase.mpr ⟨h, hw⟩)
  have hvx := hx v hv
  let p := (-⟪v, y⟫_ℝ) • x + ⟪v, x⟫_ℝ • y
  have hp : p ∈ chamber (T.erase v) := by
    intro w hw
    have h₁ := hx w (Finset.erase_subset _ _ hw)
    have h₂ := hy w hw
    dsimp [p]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_nonneg.mpr hvy) h₁.le) (mul_pos hvx h₂)
  refine ⟨p, hp, ?_⟩
  dsimp [p]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

private theorem map_wall_mem {T U : Finset E} {q : ℝ}
    (e : E ≃ₗᵢ[ℝ] E) (he : ∀ x, x ∈ chamber T ↔ e x ∈ chamber U)
    (ht : ∀ v ∈ T, ⟪v, v⟫_ℝ = q) (hu : ∀ w ∈ U, ⟪w, w⟫_ℝ = q)
    (hn : (chamber T).Nonempty)
    (hm : ∀ v ∈ T, chamber (T.erase v) ≠ chamber T)
    {v : E} (hv : v ∈ T) : e v ∈ U := by
  obtain ⟨p, hp, hpv⟩ := wall_witness hv hn (hm v hv)
  have hpnot : e p ∉ chamber U := fun h => (lt_irrefl 0) (hpv ▸ (he p).mpr h v hv)
  change ¬ (∀ w ∈ U, 0 < ⟪w, e p⟫_ℝ) at hpnot
  push Not at hpnot
  obtain ⟨w, hw, hpw⟩ := hpnot
  by_contra hnot
  let w' := e.symm w
  have hne : v ≠ w' := by
    intro h
    apply hnot
    simpa [h, w'] using hw
  have hww : ⟪w', w'⟫_ℝ = q := (e.symm.inner_map_map w w).trans (hu w hw)
  have hw' : e w' = w := e.apply_symm_apply w
  have hwp : ⟪w', p⟫_ℝ ≤ 0 := by
    rwa [← e.inner_map_map w' p, hw']
  have hd : 0 < ⟪v - w', v - w'⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  rw [real_inner_sub_sub_self, real_inner_comm w' v, ht v hv, hww] at hd
  have hdv : 0 < ⟪v, v - w'⟫_ℝ := by
    rw [inner_sub_right, ht v hv, real_inner_comm w' v]
    linarith
  have hdw : ⟪w', v - w'⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, hww]
    linarith
  let path : ℝ → E := fun t => p + t • (v - w')
  have hopen : IsOpen (path ⁻¹' chamber (T.erase v)) :=
    (chamber_open _).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hzero : (0 : ℝ) ∈ path ⁻¹' chamber (T.erase v) := by
    simpa [path] using hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have htr : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith
  have hothers : path (r / 2) ∈ chamber (T.erase v) := hball htr
  have hvpos : 0 < ⟪v, path (r / 2)⟫_ℝ := by
    dsimp [path]
    rw [inner_add_right, hpv, real_inner_smul_right, zero_add]
    exact mul_pos (half_pos hr) hdv
  have hfull : path (r / 2) ∈ chamber T := by
    intro a ha
    by_cases h : a = v
    · simpa [h] using hvpos
    · exact hothers a (Finset.mem_erase.mpr ⟨h, ha⟩)
  have hwpos := (he _).mp hfull w hw
  have hwnonpos : ⟪w', path (r / 2)⟫_ℝ ≤ 0 := by
    dsimp [path]
    rw [inner_add_right, real_inner_smul_right]
    exact add_nonpos hwp (mul_nonpos_of_nonneg_of_nonpos (half_pos hr).le hdw)
  have hmap := e.inner_map_map w' (path (r / 2))
  rw [hw'] at hmap
  linarith

omit [DecidableEq E] in
private theorem gram_isometry [FiniteDimensional ℝ E] {ι : Type} [DecidableEq ι]
    (I : Finset ι) (a b : ι → E)
    (h : ∀ i ∈ I, ∀ j ∈ I, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ i ∈ I, e (a i) = b i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert k I hk ih =>
    obtain ⟨e, he⟩ := ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj))
    have hn : ‖e (a k)‖ = ‖b k‖ := by
      have hi := (e.inner_map_map (a k) (a k)).trans
        (h k (Finset.mem_insert_self _ _) k (Finset.mem_insert_self _ _))
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
      nlinarith [norm_nonneg (e (a k)), norm_nonneg (b k)]
    let r := (ℝ ∙ (e (a k) - b k))ᗮ.reflection
    refine ⟨e.trans r, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with (rfl | hi)
    · exact Submodule.reflection_sub hn
    · change r (e (a i)) = b i
      rw [he i hi]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
      have hij := (e.inner_map_map (a i) (a k)).trans
        (h i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self _ _))
      rw [he i hi] at hij
      exact sub_eq_zero.mpr hij

theorem solution : type_of% @main := by
  intro E _ _ _ _ S R q hS hR hSnonempty hRnonempty
  refine ⟨exists_reduced S, exists_reduced R, ?_⟩
  intro T U hT hU
  rcases hT with ⟨hTS, hTc, hTm⟩
  rcases hU with ⟨hUR, hUc, hUm⟩
  have hTn : (chamber T).Nonempty := hTc ▸ hSnonempty
  have hUn : (chamber U).Nonempty := hUc ▸ hRnonempty
  rw [← hTc, ← hUc]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := gram_isometry (Finset.univ : Finset ↥T)
      (fun v : ↥T => (v : E)) (fun v => (f v : E)) (fun v _ w _ => hf v w)
    have hm (v : ↥T) : e (v : E) = (f v : E) := he v (Finset.mem_univ _)
    refine ⟨e, fun x => ⟨?_, ?_⟩⟩
    · intro hx w hw
      obtain ⟨v, hv⟩ := f.surjective ⟨w, hw⟩
      have hev : e (v : E) = w := (hm v).trans (congrArg Subtype.val hv)
      rw [← hev, e.inner_map_map]
      exact hx v v.property
    · intro hx v hv
      have hev := hm ⟨v, hv⟩
      rw [← e.inner_map_map v x, hev]
      exact hx _ (f ⟨v, hv⟩).property
  · rintro ⟨e, he⟩
    have hTl : ∀ v ∈ T, ⟪v, v⟫_ℝ = q := fun v hv => hS v (hTS hv)
    have hUl : ∀ w ∈ U, ⟪w, w⟫_ℝ = q := fun w hw => hR w (hUR hw)
    have hf : ∀ v ∈ T, e v ∈ U := fun _ hv => map_wall_mem e he hTl hUl hTn hTm hv
    have hsymm (x : E) : x ∈ chamber U ↔ e.symm x ∈ chamber T := by
      simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
    have hg : ∀ w ∈ U, e.symm w ∈ T :=
      fun _ hw => map_wall_mem e.symm hsymm hUl hTl hUn hUm hw
    refine ⟨{
      toFun := fun v => ⟨e v, hf v v.property⟩
      invFun := fun w => ⟨e.symm w, hg w w.property⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w)
    }, fun v w => (e.inner_map_map v w).symm⟩

end OMA.S_mo_264528

theorem OMA.solution : type_of% @OMA.S_mo_264528.main :=
  @OMA.S_mo_264528.solution
