import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R2
import Mathlib

-- Step OpenQuantumProblem35.ame_10_10_open.R2.H2
-- Credit: @mjkang-estrella
/-
The minimal-support construction of Goyeneche, Alsina, Latorre, Riera and
Życzkowski, Phys. Rev. A 92, 032316 (2015), as outlined in the R2 reduction.
The distance condition makes the support a permutation matrix across each cut.
-/

open OpenQuantumProblem35 OMA.R_OpenQuantumProblem35_ame_10_10_open_R2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 := by
  intro C size dist π
  have card : Fintype.card (Config 5 10) = 10 ^ 5 := by
    simp [Config]
  -- Agreement on five coordinates leaves at most five possible differences.
  have project (e : Fin 5 → Fin 10) (he : Function.Injective e) :
      Function.Bijective (fun c : ↥C => fun i => c.val (e i)) := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, (Fintype.card_coe C).trans (size.trans card.symm)⟩
    intro a b h
    apply Subtype.ext
    by_contra ne
    have sub : (Finset.univ.filter fun i => a.val i ≠ b.val i) ⊆
        (Finset.univ.image e)ᶜ := by
      intro i hi
      apply Finset.mem_compl.mpr
      rintro hi'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
      exact (Finset.mem_filter.mp hi).2 (congrFun h j)
    have bad := (dist _ a.property _ b.property ne).trans (Finset.card_le_card sub)
    rw [Finset.card_compl, Finset.card_image_of_injective _ he, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at bad
    omega
  let hm : 5 ≤ 10 := by decide
  let L : Fin 5 → Fin 10 := fun i => π.symm (leftIndex hm i)
  let R : Fin 5 → Fin 10 := fun i => π.symm (rightIndex hm i)
  have left := project L (π.symm.injective.comp (show Function.Injective (leftIndex hm) from
    fun _ _ h => Fin.ext (congrArg (Fin.val (n := 10)) h)))
  have right := project R (π.symm.injective.comp (show Function.Injective (rightIndex hm) from
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val (n := 10)) h))))
  let word (x z : Config 5 10) := permuteConfig π (combineFirst 5 hm x z)
  have fst (x z : Config 5 10) (i : Fin 5) : word x z (L i) = x i := by
    simp [word, L, permuteConfig]
  have snd (x z : Config 5 10) (i : Fin 5) : word x z (R i) = z i := by
    simp [word, R, permuteConfig]
  unfold HasMaximallyMixedFirstReduction
  apply Matrix.ext
  intro x y
  obtain ⟨c, hc⟩ := left.surjective x
  let z : Config 5 10 := fun i => c.val (R i)
  have hz : word x z ∈ C := by
    suffices word x z = c.val by exact this.symm ▸ c.property
    funext i
    unfold word permuteConfig combineFirst
    split
    · rename_i hi
      rw [← hc]
      simp [L, leftIndex]
    · rename_i hi
      have eq : rightIndex hm ⟨(π i).val - 5, by omega⟩ = π i := by
        apply Fin.ext
        simp only [rightIndex]
        omega
      simp only [z, R, eq, Equiv.symm_apply_apply]
  have unique (w : Config 5 10) (hw : word x w ∈ C) : w = z := by
    have eq : (⟨word x w, hw⟩ : ↥C) = ⟨word x z, hz⟩ :=
      left.injective (funext fun i => (fst x w i).trans (fst x z i).symm)
    funext i
    exact (snd x w i).symm.trans ((congrArg (fun a : ↥C => a.val (R i)) eq).trans (snd x z i))
  simp only [reducedDensityFirst, permuteState_apply,
    maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let amp (u v : Config 5 10) : ℂ := if word u v ∈ C then ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) else 0
  change (∑ w : Config 5 10, amp x w * star (amp y w)) = _
  unfold amp
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · by_cases h : x = y
    · subst y
      simp only [if_pos hz, if_true, mul_one, sqrt_amp_mul_star, card, Nat.cast_pow,
        Nat.cast_ofNat]
    · have hy : word y z ∉ C := by
        intro hy
        have eq : (⟨word x z, hz⟩ : ↥C) = ⟨word y z, hy⟩ :=
          right.injective (funext fun i => (snd x z i).trans (snd y z i).symm)
        apply h
        funext i
        exact (fst x z i).symm.trans ((congrArg (fun a : ↥C => a.val (L i)) eq).trans (fst y z i))
      simp only [if_neg hy, if_neg h, star_zero, mul_zero]
  · intro w _ hw
    have hn : word x w ∉ C := fun h => hw (unique w h)
    simp only [if_neg hn, zero_mul]
