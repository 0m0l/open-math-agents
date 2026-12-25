import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R2

/-!
Amplification by diagonal product actions. For a homomorphism `P : Sym(n) →* Sym(m)` the
map `σ ↦ P σ × σ` acts on `Fin m × Fin n`, numbered by `Fin (m * n)`. Two permutations agree
at a pair exactly when they agree in both coordinates, so the proportion of agreements
multiplies. Induction on `k` gives the proportion `(1 - d) ^ k`.
-/

open Green100

namespace OMA.Amplify

/-- The proportion of points where two permutations agree. -/
theorem one_sub_dist {n : ℕ} (hn : 0 < n) (σ τ : Equiv.Perm (Fin n)) :
    1 - hammingDistNorm σ τ = ((Finset.univ.filter fun i => σ i = τ i).card : ℝ) / n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => σ i = τ i)
  have h' : (Finset.univ.filter fun i => σ i = τ i).card + hammingDist (⇑σ) (⇑τ) = n := by
    simpa [hammingDist] using h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : ((Finset.univ.filter fun i => σ i = τ i).card : ℝ) + hammingDist (⇑σ) (⇑τ) = n := by
    exact_mod_cast h'
  unfold hammingDistNorm
  rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn', one_mul]
  linarith

/-- The diagonal product of a homomorphism with the identity action. -/
def prodHom {n m : ℕ} (P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m * n)) where
  toFun σ := finProdFinEquiv.permCongr ((P σ).prodCongr σ)
  map_one' := by
    apply Equiv.ext
    intro x
    rw [map_one]
    change finProdFinEquiv (finProdFinEquiv.symm x) = x
    exact Equiv.apply_symm_apply _ _
  map_mul' σ τ := by
    ext x
    simp [Equiv.Perm.mul_apply]

theorem prodHom_apply {n m : ℕ} (P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin n)) (x : Fin m × Fin n) :
    prodHom P σ (finProdFinEquiv x) = finProdFinEquiv (P σ x.1, σ x.2) := by
  change finProdFinEquiv.permCongr ((P σ).prodCongr σ) (finProdFinEquiv x) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem agree_prod {n m : ℕ} (P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m))
    (σ τ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun z => prodHom P σ z = prodHom P τ z).card =
      (Finset.univ.filter fun i => P σ i = P τ i).card *
        (Finset.univ.filter fun j => σ j = τ j).card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun x _ => finProdFinEquiv x) ?_ ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [prodHom_apply, prodHom_apply, hx.1, hx.2]
  · intro a _ b _ h
    exact finProdFinEquiv.injective h
  · intro z hz
    obtain ⟨x, rfl⟩ := (@finProdFinEquiv m n).surjective z
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [prodHom_apply, prodHom_apply] at hz
    have h := (@finProdFinEquiv m n).injective hz
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem amplify (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m),
      ∀ σ τ : Equiv.Perm (Fin n),
        1 - hammingDistNorm (P σ) (P τ) = (1 - hammingDistNorm σ τ) ^ k := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, 1, fun σ τ => ?_⟩
    simp [hammingDistNorm]
  | succ k ih =>
    obtain ⟨m, hm, P, hP⟩ := ih
    refine ⟨m * n, Nat.mul_pos hm hn, prodHom P, fun σ τ => ?_⟩
    rw [one_sub_dist (Nat.mul_pos hm hn), agree_prod, pow_succ, ← hP, one_sub_dist hm,
      one_sub_dist hn]
    push_cast
    rw [div_mul_div_comm]

end OMA.Amplify

theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isSofic_R2.H2 := by
  intro n k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, fun σ τ => ?_⟩
    simp [hammingDistNorm]
  · obtain ⟨m, _, P, hP⟩ := OMA.Amplify.amplify n hn k
    refine ⟨m, P, fun σ τ => ?_⟩
    have h := hP σ τ
    linarith
