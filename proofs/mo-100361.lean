import OMAStatements.S_mo_100361

/-
Crux. Let G be the free group on ℕ, and write s₀ and s₁ for its generators
0 and 1. For every f in ℓ²(G × G, ℂ) with ‖f‖ = 1, there exists
n ∈ {0, 1} such that
‖((a,b) ↦ f (sₙ⁻¹ * a, b * sₙ)) - f‖ ≥ 1/4.
-/

noncomputable section

namespace OMA.Mo100361

universe u

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

private abbrev L2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

private theorem norm_sq_sum {ι : Type*} (f : L2 ι) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [hp, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (p := 2) (by rw [hp]; norm_num) f)

private theorem sq_summable {ι : Type*} (f : L2 ι) :
    Summable (fun i => ‖f i‖ ^ 2) := by
  have hp : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [hp, Real.rpow_two] using
    ((lp.memℓp f).summable (by rw [hp]; norm_num))

private def reindex {ι : Type*} (e : Equiv.Perm ι) : L2 ι ≃ₗᵢ[ℂ] L2 ι where
  toFun f := ⟨fun i => f (e i), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (show Summable (fun i => ‖f (e i)‖ ^ 2) from e.summable_iff.mpr (sq_summable f))⟩
  invFun f := ⟨fun i => f (e.symm i), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (show Summable (fun i => ‖f (e.symm i)‖ ^ 2) from e.symm.summable_iff.mpr (sq_summable f))⟩
  left_inv f := by apply Subtype.ext; funext i; exact congrArg f (e.apply_symm_apply i)
  right_inv f := by apply Subtype.ext; funext i; exact congrArg f (e.symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_sum, norm_sq_sum]
    exact e.tsum_eq (fun i => ‖f i‖ ^ 2)

private theorem reindex_apply {ι : Type*} (e : Equiv.Perm ι) (f : L2 ι) (i : ι) :
    reindex e f i = f (e i) := rfl

private def cut {ι : Type*} (s : Set ι) (f : L2 ι) : L2 ι := by
  classical
  refine ⟨s.indicator f, (lp.memℓp f).mono' ?_⟩
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

private theorem cut_apply {ι : Type*} (s : Set ι) (f : L2 ι) (i : ι) :
    cut s f i = s.indicator f i := rfl

private theorem cut_norm_le {ι : Type*} (s : Set ι) (f : L2 ι) :
    ‖cut s f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_sum, norm_sq_sum]
  apply (sq_summable (cut s f)).tsum_le_tsum _ (sq_summable f)
  intro i
  by_cases hi : i ∈ s <;> simp [cut_apply, hi]

private theorem cut_sub {ι : Type*} (s : Set ι) (f g : L2 ι) :
    cut s (f - g) = cut s f - cut s g := by
  apply Subtype.ext
  funext i
  change cut s (f - g) i = cut s f i - cut s g i
  by_cases hi : i ∈ s
  · rw [cut_apply, Set.indicator_of_mem hi, cut_apply, Set.indicator_of_mem hi,
      cut_apply, Set.indicator_of_mem hi]
    rfl
  · simp only [cut_apply, Set.indicator_of_notMem hi, sub_zero]

private theorem mask_sq_compl {ι : Type*} (s : Set ι) (f : L2 ι) :
    ‖cut sᶜ f‖ ^ 2 + ‖cut s f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp only [norm_sq_sum, ← (sq_summable _).tsum_add (sq_summable _)]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [cut_apply, hi]

private theorem cut_reindex {ι : Type*} (e : Equiv.Perm ι) (s : Set ι) (f : L2 ι) :
    cut s (reindex e f) = reindex e (cut (e.symm ⁻¹' s) f) := by
  apply Subtype.ext
  funext i
  change cut s (reindex e f) i = reindex e (cut (e.symm ⁻¹' s) f) i
  by_cases hi : i ∈ s <;> simp [cut_apply, reindex_apply, hi]

private abbrev G := ULift.{u} (FreeGroup ℕ)
private abbrev Γ := G.{u} × G.{u}
private abbrev H := L2 Γ.{u}
private abbrev Op := H.{u} →L[ℂ] H.{u}

private def gen (n : ℕ) : G.{u} := ULift.up (FreeGroup.of n)

private def letterSet (n : ℕ) (b : Bool) : Set Γ.{u} :=
  (fun x : Γ.{u} => x.1.down) ⁻¹' FreeGroup.startsWith (n, b)

private def twist (n : ℕ) : Equiv.Perm Γ.{u} :=
  Equiv.prodCongr (Equiv.mulLeft (gen.{u} n)⁻¹) (Equiv.mulRight (gen.{u} n))

private theorem twist_preimage (n : ℕ) :
    (twist.{u} n).symm ⁻¹' letterSet.{u} n true = (letterSet.{u} n false)ᶜ := by
  ext x
  change (FreeGroup.of n * x.1.down ∈ FreeGroup.startsWith (n, true)) ↔
    x.1.down ∉ FreeGroup.startsWith (n, false)
  constructor
  · intro hp hn
    cases hw : x.1.down.toWord with
    | nil => simp [FreeGroup.startsWith, hw] at hn
    | cons a l =>
      have ha : a = (n, false) := by simpa [FreeGroup.startsWith, hw] using hn
      subst a
      have hr : FreeGroup.IsReduced ((n, false) :: l) :=
        hw ▸ FreeGroup.isReduced_toWord
      have htail : FreeGroup.IsReduced l := (List.isChain_cons.mp hr).2
      have hword : FreeGroup.of n * x.1.down = FreeGroup.mk l := by
        have hx : x.1.down = (FreeGroup.of n)⁻¹ * FreeGroup.mk l := by
          rw [show (FreeGroup.of n)⁻¹ = FreeGroup.mk [(n, false)] by
            simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev], FreeGroup.mul_mk]
          change x.1.down = FreeGroup.mk ((n, false) :: l)
          rw [← hw, FreeGroup.mk_toWord]
        simp [hx]
      have hhead : l.head? = some (n, true) := by
        simpa [hword, FreeGroup.startsWith, FreeGroup.toWord_mk, htail.reduce_eq,
          List.head?_eq_getElem?] using hp
      have hrel := (List.isChain_cons.mp hr).1 (n, true) (by simp [hhead]) rfl
      cases hrel
  · exact FreeGroup.startsWith_mk_mul (w := (n, true)) x.1.down

private theorem pair_mass (n : ℕ) (f : H.{u}) (hf : ‖f‖ = 1)
    (hd : ‖reindex (twist.{u} n) f - f‖ < 1 / 4) :
    1 / 2 < ‖cut (letterSet.{u} n true) f‖ ^ 2 + ‖cut (letterSet.{u} n false) f‖ ^ 2 := by
  have hdiff := cut_norm_le (letterSet.{u} n true) (reindex (twist.{u} n) f - f)
  rw [cut_sub, cut_reindex, twist_preimage] at hdiff
  let a := cut (letterSet.{u} n false)ᶜ f
  let b := cut (letterSet.{u} n true) f
  have ha : ‖a‖ ≤ 1 := hf ▸ cut_norm_le _ f
  have hb : ‖b‖ ≤ 1 := hf ▸ cut_norm_le _ f
  have hn : ‖a‖ - ‖b‖ < 1 / 4 := by
    rw [← (reindex (twist.{u} n)).norm_map a]
    exact (norm_sub_norm_le _ _).trans_lt (hdiff.trans_lt hd)
  have hsq : ‖a‖ ^ 2 - ‖b‖ ^ 2 < 1 / 2 := by
    have h₁ := mul_lt_mul_of_pos_right hn (show (0 : ℝ) < 2 by norm_num)
    have h₂ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    by_cases hh : ‖a‖ ≤ ‖b‖
    · nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (sub_nonneg.mpr hh)
        (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    · have h₃ := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh))
          (show 0 ≤ 2 - (‖a‖ + ‖b‖) by linarith)
      nlinarith
  have hc := mask_sq_compl (letterSet.{u} n false) f
  rw [hf] at hc
  change ‖a‖ ^ 2 + ‖cut (letterSet.{u} n false) f‖ ^ 2 = 1 ^ 2 at hc
  change 1 / 2 < ‖b‖ ^ 2 + ‖cut (letterSet.{u} n false) f‖ ^ 2
  linarith

private theorem four_mass (f : H.{u}) :
    (‖cut (letterSet.{u} 0 true) f‖ ^ 2 + ‖cut (letterSet.{u} 0 false) f‖ ^ 2) +
    (‖cut (letterSet.{u} 1 true) f‖ ^ 2 + ‖cut (letterSet.{u} 1 false) f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have h0 := sq_summable (cut (letterSet.{u} 0 true) f)
  have h1 := sq_summable (cut (letterSet.{u} 0 false) f)
  have h2 := sq_summable (cut (letterSet.{u} 1 true) f)
  have h3 := sq_summable (cut (letterSet.{u} 1 false) f)
  simp only [norm_sq_sum]
  rw [← h0.tsum_add h1, ← h2.tsum_add h3, ← (h0.add h1).tsum_add (h2.add h3)]
  apply ((h0.add h1).add (h2.add h3)).tsum_le_tsum _ (sq_summable f)
  intro i
  simp only [Pi.add_apply, cut_apply, letterSet, Set.indicator, Set.mem_preimage, FreeGroup.startsWith,
    Set.mem_setOf_eq]
  generalize i.1.down.toWord[0]? = w
  rcases w with _ | ⟨n, b⟩
  · simp
  · cases b <;> by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;>
      simp_all [Prod.mk.injEq]

private theorem spectralGap (f : H.{u}) (hf : ‖f‖ = 1) :
    (1 / 4 ≤ ‖reindex (twist.{u} 0) f - f‖) ∨
      (1 / 4 ≤ ‖reindex (twist.{u} 1) f - f‖) := by
  by_contra! h
  have h0 := pair_mass 0 f hf h.1
  have h1 := pair_mass 1 f hf h.2
  have hsum := four_mass f
  rw [hf] at hsum
  linarith

section GroupOperators

variable {K : Type*} [Group K]

private abbrev Operator (K : Type*) := L2 K →L[ℂ] L2 K

private def delta {ι : Type*} (i : ι) : L2 ι := by
  classical
  exact lp.single 2 i 1

private theorem delta_norm {ι : Type*} (i : ι) : ‖delta i‖ = 1 := by
  classical
  rw [delta, lp.norm_single (by norm_num), norm_one]

private theorem delta_inner_left {ι : Type*} (i : ι) (f : L2 ι) :
    ⟪delta i, f⟫_ℂ = f i := by
  classical
  simp [delta, lp.inner_single_left, RCLike.inner_apply]

private theorem delta_inner_right {ι : Type*} (i : ι) (f : L2 ι) :
    ⟪f, delta i⟫_ℂ = star (f i) := by
  classical
  simp [delta, lp.inner_single_right, RCLike.inner_apply]

private def leftReg (g : K) : Operator K :=
  reindex (Equiv.mulLeft g).symm

private def rightReg (g : K) : Operator K :=
  reindex (Equiv.mulRight g).symm

private theorem left_eval (g i : K) (f : L2 K) :
    leftReg g f i = f (g⁻¹ * i) := rfl

private theorem right_eval (g i : K) (f : L2 K) :
    rightReg g f i = f (i * g⁻¹) := rfl

private theorem right_star (g : K) : star (rightReg g) = rightReg g⁻¹ := by
  rw [rightReg, LinearIsometryEquiv.star_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  change f (i * g) = f (i * g⁻¹⁻¹)
  rw [inv_inv]

private def groupAlgebra (K : Type*) [Group K] : VonNeumannAlgebra (L2 K) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (rightReg (K := K)))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      (↑(StarSubalgebra.centralizer ℂ (Set.range (rightReg (K := K)))) :
        Set (Operator K))) = _
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]
    rfl

private theorem mem_groupAlgebra {A : Operator K} :
    A ∈ (groupAlgebra K).toStarSubalgebra ↔ ∀ g : K, rightReg g * A = A * rightReg g := by
  change A ∈ StarSubalgebra.centralizer ℂ (Set.range (rightReg (K := K))) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_range, right_star]
  exact ⟨fun h g => (h g).1, fun h g => ⟨h g, h g⁻¹⟩⟩

private theorem left_mem (g : K) : leftReg g ∈ (groupAlgebra K).toStarSubalgebra := by
  apply mem_groupAlgebra.mpr
  intro h
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  change leftReg g f (i * h⁻¹) = rightReg h f (g⁻¹ * i)
  rw [left_eval, right_eval, mul_assoc]

private def leftElt (g : K) : (groupAlgebra K).toStarSubalgebra :=
  ⟨leftReg g, left_mem g⟩

private theorem left_delta (g : K) : leftReg g (delta 1) = delta g := by
  classical
  apply Subtype.ext
  funext i
  change leftReg g (delta 1) i = delta g i
  rw [left_eval]
  simp [delta, lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]

private theorem right_delta (g : K) : rightReg g (delta 1) = delta g := by
  classical
  apply Subtype.ext
  funext i
  change rightReg g (delta 1) i = delta g i
  rw [right_eval]
  simp [delta, lp.single_apply, Pi.single_apply, mul_inv_eq_one]

private theorem map_delta {A : Operator K} (hA : A ∈ (groupAlgebra K).toStarSubalgebra)
    (g : K) : A (delta g) = rightReg g (A (delta 1)) := by
  have h := congrArg (fun B : Operator K => B (delta 1)) (mem_groupAlgebra.mp hA g)
  change rightReg g (A (delta 1)) = A (rightReg g (delta 1)) at h
  rwa [right_delta, eq_comm] at h

private theorem separating {A B : Operator K} (hA : A ∈ (groupAlgebra K).toStarSubalgebra)
    (hB : B ∈ (groupAlgebra K).toStarSubalgebra) (h : A (delta 1) = B (delta 1)) :
    A = B := by
  apply (show Function.Injective (adjoint : Operator K → Operator K) from
    fun _ _ h' => by simpa using congrArg adjoint h')
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  change (adjoint A f) i = (adjoint B f) i
  rw [← delta_inner_left, ← delta_inner_left, adjoint_inner_right, adjoint_inner_right,
     map_delta hA, map_delta hB, h]

private theorem adjoint_coeff {A : Operator K} (hA : A ∈ (groupAlgebra K).toStarSubalgebra)
    (i : K) : (adjoint A (delta 1)) i = star ((A (delta 1)) i⁻¹) := by
  rw [← delta_inner_left, adjoint_inner_right, delta_inner_right, map_delta hA, right_eval, one_mul]

private theorem adjoint_norm_delta {A : Operator K}
    (hA : A ∈ (groupAlgebra K).toStarSubalgebra) :
    ‖adjoint A (delta 1)‖ = ‖A (delta 1)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_sum, adjoint_coeff hA, norm_star]
  exact (Equiv.inv K).tsum_eq (fun i => ‖A (delta 1) i‖ ^ 2)

private theorem group_finite (x : (groupAlgebra K).toStarSubalgebra)
    (hx : star x * x = 1) : x * star x = 1 := by
  let A : Operator K := x
  have hA : A ∈ (groupAlgebra K).toStarSubalgebra := x.property
  have hnorm : ∀ f, ‖A f‖ = ‖f‖ := by
    apply (norm_map_iff_adjoint_comp_self A).mpr
    exact congrArg Subtype.val hx
  have hu : ‖adjoint A (delta 1)‖ = 1 := by
    rw [adjoint_norm_delta hA, hnorm, delta_norm]
  have hd : ‖(delta (1 : K)) - A (adjoint A (delta 1))‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), delta_norm, hnorm, ← adjoint_inner_left,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), hu]
    norm_num
  have hδ : (delta (1 : K)) = A (adjoint A (delta 1)) := by
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd)
  apply Subtype.ext
  apply separating (mul_mem hA (star_mem hA)) (one_mem _)
  exact hδ.symm

private theorem group_infinite [Infinite K] :
    ¬FiniteDimensional ℂ (groupAlgebra K).toStarSubalgebra := by
  classical
  intro h
  let eval : (groupAlgebra K).toStarSubalgebra →ₗ[ℂ] L2 K :=
    { toFun := fun x => (x : Operator K) (delta 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ho : Orthonormal ℂ (delta (ι := K)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [delta_inner_left]
    simp [delta, lp.single_apply, Pi.single_apply, eq_comm]
  have hl : LinearIndependent ℂ (leftElt (K := K)) := by
    apply LinearIndependent.of_comp eval
    have he : eval ∘ leftElt = delta (ι := K) := by
      funext g
      exact left_delta g
    rw [he]
    exact ho.linearIndependent
  letI : Finite K := hl.finite
  exact not_finite K

private theorem invariant_coeff {A : Operator K}
    (hA : A ∈ (groupAlgebra K).toStarSubalgebra)
    (hc : ∀ g : K, A * leftReg g = leftReg g * A) (g i : K) :
    A (delta 1) (g * i * g⁻¹) = A (delta 1) i := by
  have h := congrArg (fun B : Operator K => B (delta 1) (g * i)) (hc g)
  change A (leftReg g (delta 1)) (g * i) = leftReg g (A (delta 1)) (g * i) at h
  rw [left_delta, map_delta hA g, right_eval, left_eval, inv_mul_cancel_left] at h
  exact h

private theorem group_center
    (hicc : ∀ i : K, i ≠ 1 → ∃ c : ℕ → K, Function.Injective (fun n => c n * i * (c n)⁻¹))
    (x : (groupAlgebra K).toStarSubalgebra)
    (hx : ∀ y : (groupAlgebra K).toStarSubalgebra, Commute x y) :
    ∃ c : ℂ, x = algebraMap ℂ (groupAlgebra K).toStarSubalgebra c := by
  classical
  let A : Operator K := x
  have hA : A ∈ (groupAlgebra K).toStarSubalgebra := x.property
  refine ⟨A (delta 1) 1, Subtype.ext ?_⟩
  change A = algebraMap ℂ (Operator K) (A (delta 1) 1)
  apply separating hA ((groupAlgebra K).toStarSubalgebra.algebraMap_mem _)
  have hc (g : K) : A * leftReg g = leftReg g * A :=
    congrArg Subtype.val (hx (leftElt g)).eq
  have hz (i : K) (hi : i ≠ 1) : A (delta 1) i = 0 := by
    obtain ⟨c, hci⟩ := hicc i hi
    have hs := (sq_summable (A (delta 1))).comp_injective hci
    have heq : (fun k : ℕ => ‖A (delta 1) (c k * i * (c k)⁻¹)‖ ^ 2) =
        (fun _ : ℕ => ‖A (delta 1) i‖ ^ 2) := by
      funext k
      rw [invariant_coeff hA hc]
    change Summable (fun k : ℕ => ‖A (delta 1) (c k * i * (c k)⁻¹)‖ ^ 2) at hs
    rw [heq] at hs
    have hp : ‖A (delta 1) i‖ ^ 2 = 0 := (summable_const_iff _).mp hs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  apply Subtype.ext
  funext i
  change A (delta 1) i = (algebraMap ℂ (Operator K) (A (delta 1) 1)) (delta 1) i
  rw [Algebra.algebraMap_eq_smul_one]
  by_cases hi : i = 1
  · subst i
    simp [delta, lp.single_apply, Pi.single_apply, smul_apply, lp.coeFn_smul]
  · rw [hz i hi]
    simp [delta, lp.single_apply, Pi.single_apply, smul_apply, lp.coeFn_smul, hi]

end GroupOperators

private theorem fresh_word (x : FreeGroup ℕ) (hx : x ≠ 1) (n : ℕ)
    (hn : (x.toWord.map Prod.fst).sum < n) :
    (FreeGroup.of n * x * (FreeGroup.of n)⁻¹).toWord =
      [(n, true)] ++ (x.toWord ++ [(n, false)]) := by
  have hne : x.toWord ≠ [] := fun h => hx (FreeGroup.toWord_eq_nil_iff.mp h)
  have hfresh (a : ℕ × Bool) (ha : a ∈ x.toWord) : a.1 ≠ n := by
    have hmem : a.1 ∈ x.toWord.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hle := List.single_le_sum (fun k _ => Nat.zero_le k) _ hmem
    exact ne_of_lt (hle.trans_lt hn)
  have hr : FreeGroup.IsReduced (x.toWord ++ [(n, false)]) := by
    apply List.IsChain.append FreeGroup.isReduced_toWord FreeGroup.IsReduced.singleton
    intro a ha b hb hab
    have hb' : (n, false) = b := by simpa using hb
    subst b
    exact (hfresh a (List.mem_of_mem_getLast? ha) hab).elim
  have hw : FreeGroup.IsReduced ([(n, true)] ++ (x.toWord ++ [(n, false)])) := by
    apply List.IsChain.append FreeGroup.IsReduced.singleton hr
    intro a ha b hb hab
    have ha' : (n, true) = a := by simpa using ha
    subst a
    rw [List.head?_append_of_ne_nil _ hne] at hb
    exact (hfresh b (List.mem_of_mem_head? hb) hab.symm).elim
  have hi : (FreeGroup.of n)⁻¹ = FreeGroup.mk [(n, false)] := by
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  calc
    _ = (FreeGroup.mk ([(n, true)] ++ (x.toWord ++ [(n, false)]))).toWord := by
      rw [hi, ← FreeGroup.mk_toWord (x := x), FreeGroup.of, FreeGroup.mul_mk,
        FreeGroup.mul_mk, List.append_assoc, FreeGroup.mk_toWord]
    _ = _ := by rw [FreeGroup.toWord_mk, hw.reduce_eq]

private theorem free_icc (x : FreeGroup ℕ) (hx : x ≠ 1) :
    ∃ c : ℕ → FreeGroup ℕ, Function.Injective (fun n => c n * x * (c n)⁻¹) := by
  let N := (x.toWord.map Prod.fst).sum + 1
  refine ⟨fun n => FreeGroup.of (n + N), ?_⟩
  intro i j hij
  have hw (k : ℕ) := fresh_word x hx (k + N) (by dsimp [N]; omega)
  have hh := congrArg (fun y : FreeGroup ℕ => y.toWord.head?.map Prod.fst) hij
  change ((FreeGroup.of (i + N) * x * (FreeGroup.of (i + N))⁻¹).toWord.head?.map Prod.fst) =
    ((FreeGroup.of (j + N) * x * (FreeGroup.of (j + N))⁻¹).toWord.head?.map Prod.fst) at hh
  rw [hw i, hw j] at hh
  have : i + N = j + N := Option.some.inj hh
  omega

private theorem prod_icc (x : Γ.{u}) (hx : x ≠ 1) :
    ∃ c : ℕ → Γ.{u}, Function.Injective (fun n => c n * x * (c n)⁻¹) := by
  by_cases h : x.1 = 1
  · have h' : x.2 ≠ 1 := fun h' => hx (Prod.ext h h')
    have hd : x.2.down ≠ 1 := fun he => h' (congrArg ULift.up he)
    obtain ⟨c, hc⟩ := free_icc x.2.down hd
    exact ⟨fun n => (1, ULift.up (c n)), fun _ _ hij => hc (congrArg (fun z : Γ.{u} => z.2.down) hij)⟩
  · have hd : x.1.down ≠ 1 := fun he => h (congrArg ULift.up he)
    obtain ⟨c, hc⟩ := free_icc x.1.down hd
    exact ⟨fun n => (ULift.up (c n), 1), fun _ _ hij => hc (congrArg (fun z : Γ.{u} => z.1.down) hij)⟩

private theorem group_isTypeII₁ : OMA.S_mo_100361.IsTypeII₁ (groupAlgebra Γ.{u}) := by
  letI : Infinite Γ.{u} := Infinite.of_injective (fun n : ℕ => (gen.{u} n, (1 : G.{u})))
    (fun _ _ h => FreeGroup.of_injective (congrArg (fun z : Γ.{u} => z.1.down) h))
  exact ⟨group_center prod_icc, group_finite, group_infinite⟩

private def flip : H.{u} ≃ₗᵢ[ℂ] H.{u} := reindex (Equiv.prodComm G.{u} G.{u})

private theorem flip_left (g : Γ.{u}) :
    (flip.{u}).conjStarAlgEquiv (leftReg g) = leftReg (g.2, g.1) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  rfl

private theorem flip_right (g : Γ.{u}) :
    (flip.{u}).conjStarAlgEquiv (rightReg g) = rightReg (g.2, g.1) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  funext i
  rfl

private theorem flip_preserves {A : Op.{u}} (hA : A ∈ (groupAlgebra Γ.{u}).toStarSubalgebra) :
    (flip.{u}).conjStarAlgEquiv A ∈ (groupAlgebra Γ.{u}).toStarSubalgebra := by
  apply mem_groupAlgebra.mpr
  intro g
  rw [← flip_right (g.2, g.1), ← map_mul, ← map_mul, mem_groupAlgebra.mp hA]

private theorem flip_involution (A : Op.{u}) :
    (flip.{u}).conjStarAlgEquiv ((flip.{u}).conjStarAlgEquiv A) = A := by
  apply ContinuousLinearMap.ext
  intro f
  have hh : (flip.{u}).symm ((flip.{u}).symm f) = f := by
    apply Subtype.ext
    funext i
    rfl
  have hf (v : H.{u}) : flip.{u} (flip.{u} v) = v := by
    apply Subtype.ext
    funext i
    rfl
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hh, hf]

private def swap : (groupAlgebra Γ.{u}).toStarSubalgebra ≃⋆ₐ[ℂ] (groupAlgebra Γ.{u}).toStarSubalgebra where
  toFun x := ⟨(flip.{u}).conjStarAlgEquiv x, flip_preserves x.property⟩
  invFun x := ⟨(flip.{u}).conjStarAlgEquiv x, flip_preserves x.property⟩
  left_inv x := Subtype.ext (flip_involution x)
  right_inv x := Subtype.ext (flip_involution x)
  map_mul' x y := Subtype.ext ((flip.{u}).conjStarAlgEquiv.map_mul (x : Op.{u}) (y : Op.{u}))
  map_add' x y := Subtype.ext ((flip.{u}).conjStarAlgEquiv.map_add (x : Op.{u}) (y : Op.{u}))
  map_star' x := Subtype.ext ((flip.{u}).conjStarAlgEquiv.map_star' (x : Op.{u}))
  map_smul' c x := Subtype.ext ((flip.{u}).conjStarAlgEquiv.map_smul' c (x : Op.{u}))

private def generator (n : ℕ) : Γ.{u} := (gen.{u} n, 1)

private theorem twist_difference (n : ℕ) (f : H.{u}) :
    ‖reindex (twist.{u} n) f - f‖ = ‖rightReg (1, gen.{u} n) f - leftReg (generator.{u} n) f‖ := by
  let g : Γ.{u} := (1, gen.{u} n)
  have hh : reindex (twist.{u} n) f - f =
      reindex (Equiv.mulRight g) (leftReg (generator.{u} n) f - rightReg g f) := by
    apply Subtype.ext
    funext i
    change f ((gen.{u} n)⁻¹ * i.1, i.2 * gen.{u} n) - f i =
      leftReg (generator.{u} n) f (i * g) - rightReg g f (i * g)
    rw [left_eval, right_eval, mul_inv_cancel_right]
    change _ = f ((gen.{u} n)⁻¹ * (i.1 * 1), (1 : G.{u})⁻¹ * (i.2 * gen.{u} n)) - f i
    simp
  rw [hh, LinearIsometryEquiv.norm_map, norm_sub_rev]

private theorem swap_obstruction
    [DecidableEq (groupAlgebra Γ.{u}).toStarSubalgebra] [DecidableEq H.{u}]
    (unit : unitary (groupAlgebra Γ.{u}).toStarSubalgebra)
    (hu : ∀ x ∈ ({leftElt (generator.{u} 0), leftElt (generator.{u} 1)} :
          Finset (groupAlgebra Γ.{u}).toStarSubalgebra),
        ∀ ξ ∈ ({delta (1 : Γ.{u})} : Finset H.{u}),
          ‖((swap.{u} x : Op.{u}) -
            (((unit : (groupAlgebra Γ.{u}).toStarSubalgebra) * x *
                star (unit : (groupAlgebra Γ.{u}).toStarSubalgebra)) : Op.{u})) ξ‖ < 1 / 4) :
    False := by
  classical
  let U : Op.{u} := (unit : (groupAlgebra Γ.{u}).toStarSubalgebra)
  have hU : star U * U = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self_of_mem unit.property)
  have hU' : U * star U = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self_of_mem unit.property)
  have hnorm (f : H.{u}) : ‖star U f‖ = ‖f‖ := by
    apply (norm_map_iff_adjoint_comp_self (star U)).mpr
    simpa only [← star_eq_adjoint, star_star, ContinuousLinearMap.mul_def] using hU'
  let f := star U (delta 1)
  have hf : ‖f‖ = 1 := (hnorm _).trans (delta_norm _)
  have hdefect (n : ℕ) (hn : n = 0 ∨ n = 1) : ‖reindex (twist.{u} n) f - f‖ < 1 / 4 := by
    let g : Γ.{u} := (1, gen.{u} n)
    have hh := hu (leftElt (generator.{u} n)) (by rcases hn with rfl | rfl <;> simp) (delta 1) (by simp)
    change ‖((flip.{u}).conjStarAlgEquiv (leftReg (generator.{u} n)) -
      U * leftReg (generator.{u} n) * star U) (delta 1)‖ < 1 / 4 at hh
    rw [flip_left] at hh
    change ‖(leftReg g - U * leftReg (generator.{u} n) * star U) (delta 1)‖ < 1 / 4 at hh
    have hmem : star U ∈ (groupAlgebra Γ.{u}).toStarSubalgebra :=
      star_mem (unit : (groupAlgebra Γ.{u}).toStarSubalgebra).property
    have hcomm := congrArg (fun B : Op.{u} => B (delta 1)) (mem_groupAlgebra.mp hmem g)
    change rightReg g f = star U (rightReg g (delta 1)) at hcomm
    have hcancel : star U (U (leftReg (generator.{u} n) f)) = leftReg (generator.{u} n) f :=
      congrArg (fun B : Op.{u} => B (leftReg (generator.{u} n) f)) hU
    have he : star U ((leftReg g - U * leftReg (generator.{u} n) * star U) (delta 1)) =
        rightReg g f - leftReg (generator.{u} n) f := by
      simp only [sub_apply, map_sub, mul_apply_eq_comp]
      change star U (leftReg g (delta 1)) - star U (U (leftReg (generator.{u} n) f)) = _
      rw [left_delta, ← right_delta, ← hcomm, hcancel]
    rw [twist_difference, ← he, hnorm]
    exact hh
  rcases spectralGap f hf with h0 | h1
  · exact (not_lt_of_ge h0) (hdefect 0 (Or.inl rfl))
  · exact (not_lt_of_ge h1) (hdefect 1 (Or.inr rfl))

end OMA.Mo100361

open OMA.Mo100361 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100361.main) := by
  classical
  intro h
  obtain ⟨unit, hu⟩ := h H (groupAlgebra Γ) group_isTypeII₁ swap
    {leftElt (generator 0), leftElt (generator 1)} {delta 1} (1 / 4) (by norm_num)
  exact swap_obstruction unit hu
