import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R2

/-
# Proof of `Green100.green_100.variants.higman_isSofic.R2.H2`

Proves Hamming-distance amplification on finite symmetric groups: for all `n k : ℕ`, there exist
`m : ℕ` and a group homomorphism `P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)` such that
  `hammingDistNorm (P σ) (P τ) = 1 - (1 - hammingDistNorm σ τ) ^ k`
for all `σ τ : Equiv.Perm (Fin n)`.

For `n = 0`, the trivial homomorphism to `Equiv.Perm (Fin 0)` satisfies both sides equal `0`.
For `n > 0`, we take `m = n ^ k` and let `Equiv.Perm (Fin n)` act diagonally on
`(Fin k → Fin n) ≃ Fin (n ^ k)`. The agreement set of `P σ` and `P τ` is `S ^ k` where
`S = {x : Fin n | σ x = τ x}` has cardinality `n - hammingDist σ τ`, giving
`hammingDist (P σ) (P τ) = n ^ k - (n - hammingDist σ τ) ^ k`.
-/

namespace OMA.P_Green100_green_100_variants_higman_isSofic_R2_H2

open Green100

private def diagAction (n k : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin k → Fin n) where
  toFun := fun f i => σ (f i)
  invFun := fun f i => σ.symm (f i)
  left_inv := fun f => funext fun i => σ.symm_apply_apply (f i)
  right_inv := fun f => funext fun i => σ.apply_symm_apply (f i)

private lemma card_filter_add_card_filter_not' {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_univ (α := α)
    ext x
    simp [em]
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h2 h1

theorem main : OMA.R_Green100_green_100_variants_higman_isSofic_R2.H2 := by
  intro n k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, fun σ τ => ?_⟩
    simp [hammingDistNorm]
  · let m : ℕ := n ^ k
    have hcard : Fintype.card (Fin k → Fin n) = m := by
      simp [m]
    let e : (Fin k → Fin n) ≃ Fin m := Fintype.equivFinOfCardEq hcard
    let P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m) :=
      { toFun := fun σ => e.permCongr (diagAction n k σ)
        map_one' := by
          ext y
          simp [diagAction, Equiv.permCongr_apply]
        map_mul' := fun σ τ => by
          ext y
          simp [diagAction, Equiv.permCongr_apply] }
    refine ⟨m, P, fun σ τ => ?_⟩
    -- Count agreements `S = {x : Fin n | σ x = τ x}`
    let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => σ x = τ x)
    have hS_add : S.card + hammingDist (⇑σ) (⇑τ) = n := by
      rw [hammingDist]
      simpa [S] using card_filter_add_card_filter_not' (fun x : Fin n => σ x = τ x)
    -- Count agreements of `P σ` and `P τ` on `Fin m` via bijection `e` with `Fintype.piFinset (fun _ => S)`
    let Sm : Finset (Fin m) := Finset.univ.filter (fun y : Fin m => P σ y = P τ y)
    have hSm_add : Sm.card + hammingDist (⇑(P σ)) (⇑(P τ)) = m := by
      rw [hammingDist]
      simpa [Sm] using card_filter_add_card_filter_not' (fun y : Fin m => P σ y = P τ y)
    have hSm_card : Sm.card = S.card ^ k := by
      let Sf : Finset (Fin k → Fin n) := Fintype.piFinset (fun _ : Fin k => S)
      have hSf_card : Sf.card = S.card ^ k := by
        simp [Sf]
      rw [← hSf_card]
      refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
      · intro y hy
        simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Sf, Fintype.mem_piFinset, S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have h1 : diagAction n k σ (e.symm y) = diagAction n k τ (e.symm y) := by
          apply e.injective
          simpa [P, Equiv.permCongr_apply] using hy
        exact congrFun h1 i
      · intro y₁ _ y₂ _ h
        exact e.symm.injective h
      · intro f hf
        refine ⟨e f, ?_, e.symm_apply_apply f⟩
        simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Sf, Fintype.mem_piFinset, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        change e (diagAction n k σ (e.symm (e f))) = e (diagAction n k τ (e.symm (e f)))
        rw [e.symm_apply_apply]
        congr 1
        funext i
        exact hf i
    -- Translate integer count to normalized Hamming distance over `ℝ`
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (pow_pos hn k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hS_real : (S.card : ℝ) = (n : ℝ) - (hammingDist (⇑σ) (⇑τ) : ℝ) := by
      have : (S.card : ℝ) + (hammingDist (⇑σ) (⇑τ) : ℝ) = (n : ℝ) := by exact_mod_cast hS_add
      linarith
    have hSm_real : (hammingDist (⇑(P σ)) (⇑(P τ)) : ℝ) = (m : ℝ) - (S.card : ℝ) ^ k := by
      have : (Sm.card : ℝ) + (hammingDist (⇑(P σ)) (⇑(P τ)) : ℝ) = (m : ℝ) := by exact_mod_cast hSm_add
      have hc : (Sm.card : ℝ) = (S.card : ℝ) ^ k := by exact_mod_cast hSm_card
      linarith
    unfold hammingDistNorm
    rw [hSm_real]
    have hm_eq : (m : ℝ) = (n : ℝ) ^ k := by exact_mod_cast rfl
    rw [sub_div, div_self hm_pos.ne', hm_eq, ← div_pow, hS_real, sub_div, div_self hn_pos.ne']

end OMA.P_Green100_green_100_variants_higman_isSofic_R2_H2

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isSofic_R2.H2 :=
  OMA.P_Green100_green_100_variants_higman_isSofic_R2_H2.main
