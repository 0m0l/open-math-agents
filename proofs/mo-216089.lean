import OMAStatements.S_mo_216089

open OMA.S_mo_216089 RootPairing

private lemma autAlgHom_linPoly {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (g : P.Aut) (m : M) :
    autAlgHom k P g (linPoly k M m) = linPoly k M (g • m) := by
  let b := Module.Free.chooseBasis ℤ M
  have h1 : autAlgHom k P g (linPoly k M m) =
      ∑ s, (algebraMap ℤ k (b.repr m s)) • linPoly k M (g • b s) := by
    simp only [linPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, autAlgHom,
      MvPolynomial.aeval_X, b]
  have hzsmul : ∀ (c : ℤ) (x : M),
      @HSMul.hSMul ℤ M M (@instHSMul ℤ M DistribMulAction.toDistribSMul.toSMul) c x = c • x := by
    intro c x
    induction c using Int.induction_on with
    | zero => simp
    | succ n ih => simp [add_smul, add_zsmul, ih]; exact @one_smul ℤ M _ DistribMulAction.toMulAction x
    | pred n ih =>
        rw [sub_eq_add_neg, add_smul, add_zsmul, ih, neg_smul, neg_one_zsmul, add_right_inj, neg_inj]
        exact @one_smul ℤ M _ DistribMulAction.toMulAction x
  have h2 : ∀ (c : ℤ) (x : M), (algebraMap ℤ k c) • linPoly k M x = linPoly k M (c • x) := by
    intro c x
    rw [← hzsmul, (linPoly k M).map_smul c x, Algebra.smul_def, zsmul_eq_mul,
      ← IsScalarTower.algebraMap_apply ℤ k (coordRing k M), eq_intCast]
  have h3 : ∀ (c : ℤ) (x : M), c • (g • x) = g • (c • x) :=
    fun c x => (map_zsmul (Equiv.weightHom P g).toAddMonoidHom c x).symm
  calc autAlgHom k P g (linPoly k M m)
      = ∑ s, (algebraMap ℤ k (b.repr m s)) • linPoly k M (g • b s) := h1
    _ = ∑ s, linPoly k M (b.repr m s • (g • b s)) :=
        Finset.sum_congr rfl fun s _ => h2 (b.repr m s) (g • b s)
    _ = linPoly k M (∑ s, b.repr m s • (g • b s)) := (map_sum (linPoly k M) _ _).symm
    _ = linPoly k M (∑ s, g • (b.repr m s • b s)) := by
        congr 1; exact Finset.sum_congr rfl fun s _ => h3 _ _
    _ = linPoly k M (g • ∑ s, b.repr m s • b s) := by
        congr 1; exact (map_sum (Equiv.weightHom P g) _ _).symm
    _ = linPoly k M (g • m) := by
        congr 1; convert congrArg (g • ·) (b.sum_repr m) using 2
        exact Finset.sum_congr rfl fun s _ => (hzsmul _ _).symm

private lemma autAlgHom_mul {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (g h : P.Aut) (f : coordRing k M) :
    autAlgHom k P (g * h) f = autAlgHom k P g (autAlgHom k P h f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [autAlgHom]
    change MvPolynomial.aeval _ (MvPolynomial.C a) =
      MvPolynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.C a))
    simp only [MvPolynomial.aeval_C, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    have hX : ∀ x : P.Aut, autAlgHom k P x (MvPolynomial.X s) =
        linPoly k M (x • Module.Free.chooseBasis ℤ M s) := fun x => MvPolynomial.aeval_X _ s
    simp only [map_mul, hp, hX, autAlgHom_linPoly, mul_smul]

private lemma autAlgHom_one {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (f : coordRing k M) :
    autAlgHom k P 1 f = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [autAlgHom]
    change MvPolynomial.aeval _ (MvPolynomial.C a) = MvPolynomial.C a
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    have hX : autAlgHom k P 1 (MvPolynomial.X s) = MvPolynomial.X s := by
      have hlin : linPoly k M (Module.Free.chooseBasis ℤ M s) = MvPolynomial.X s := by
        simp [linPoly, Module.Basis.repr_self, Finsupp.single_apply]
      simpa [autAlgHom, one_smul] using hlin
    simp only [map_mul, hp, hX]

private lemma autAlgHom_closure {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (S : Set P.Aut) (f : coordRing k M)
    (hS : ∀ g ∈ S, autAlgHom k P g f = f) :
    ∀ g ∈ Subgroup.closure S, autAlgHom k P g f = f := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact autAlgHom_one P f
  | mul x y _ _ hx hy => rw [autAlgHom_mul, hy, hx]
  | inv x _ hx =>
    calc autAlgHom k P x⁻¹ f
        = autAlgHom k P x⁻¹ (autAlgHom k P x f) := by rw [hx]
      _ = autAlgHom k P (x⁻¹ * x) f := (autAlgHom_mul P x⁻¹ x f).symm
      _ = f := by rw [inv_mul_cancel, autAlgHom_one]

private lemma even_card_of_invol {α : Type*} [DecidableEq α] (s : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ s, τ x ∈ s) (hinv : ∀ x ∈ s, τ (τ x) = x) (hne : ∀ x ∈ s, τ x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.card_empty] at hn; subst hn; exact ⟨0, rfl⟩
    · let s' := (s.erase x).erase (τ x)
      have hτx : τ x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard : s'.card + 2 = s.card := by
        rw [Finset.card_erase_of_mem hτx, Finset.card_erase_of_mem hx]
        have : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨x, hx, τ x, hmem x hx, (hne x hx).symm⟩
        omega
      have hmem' : ∀ y ∈ s', τ y ∈ s' := by
        intro y hy
        have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hy_s : y ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy_s⟩⟩
        · intro h; apply hy2; rw [← hinv y hy_s, h, hinv x hx]
        · intro h; apply hy1; rw [← hinv y hy_s, h]
      have hs' : s'.card < n := by omega
      obtain ⟨m, hm⟩ := ih s'.card hs' s' hmem'
        (fun y hy => hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)))
        (fun y hy => hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))) rfl
      exact ⟨m + 1, by omega⟩

private lemma autAlgHom_root {k ι M N : Type*} [Field k] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (P : RootPairing ι ℤ M N) (g : P.Aut) (i : ι) :
    autAlgHom k P g (linPoly k M (P.root i)) = linPoly k M (P.root (g.indexEquiv i)) := by
  rw [autAlgHom_linPoly]
  congr 1
  change Equiv.weightEquiv P P g (P.root i) = P.root (g.indexEquiv i)
  rw [Equiv.weightEquiv_apply]
  exact congrFun g.toHom.root_weightMap i

theorem OMA.solution : type_of% @OMA.S_mo_216089.main := by
  intro k _ ι M N _ _ _ _ _ _ _ P _ b S_H hneg hrefl
  classical
  let D_G : coordRing k M := ∏ i : ι, linPoly k M (P.root i)
  let S_fin : Finset ι := Finset.univ.filter (· ∈ S_H)
  let D_H : coordRing k M := ∏ i ∈ S_fin, linPoly k M (P.root i)
  let Ψ : Finset ι := Finset.univ.filter (fun i => b.IsPos i ∧ i ∉ S_H)
  let R : coordRing k M := ∏ i ∈ Ψ, linPoly k M (P.root i)
  have hrefl_invol : ∀ i : ι, P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i := by
    intro i; let _ := P.indexNeg; exact neg_neg i
  have hDG : ∀ g ∈ P.weylGroup, autAlgHom k P g D_G = D_G := by
    intro g _
    simp only [D_G, map_prod, autAlgHom_root]
    exact Fintype.prod_equiv g.indexEquiv _ _ (fun _ => rfl)
  have hDH : ∀ g ∈ subWeyl P S_H, autAlgHom k P g D_H = D_H := by
    refine autAlgHom_closure P _ D_H ?_
    rintro _ ⟨j, hj, rfl⟩
    simp only [D_H, map_prod, autAlgHom_root, Equiv.reflection_indexEquiv]
    refine Finset.prod_bij (fun i _ => P.reflectionPerm j i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl j hj i (Finset.mem_filter.mp hi).2⟩)
      (fun a₁ _ a₂ _ h => P.reflectionPerm j |>.injective h)
      (fun i hi => ⟨P.reflectionPerm j i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl j hj i (Finset.mem_filter.mp hi).2⟩, by simp⟩)
      (fun _ _ => rfl)
  have hR : ∀ g ∈ subWeyl P S_H, autAlgHom k P g R = R := by
    refine autAlgHom_closure P _ R ?_
    rintro _ ⟨j, hj, rfl⟩
    simp only [R, map_prod, autAlgHom_root, Equiv.reflection_indexEquiv]
    let σ := P.reflectionPerm j
    let A := Ψ.filter (fun i => σ i ∈ Ψ)
    let B := Ψ.filter (fun i => σ i ∉ Ψ)
    have hσσ : ∀ i, σ (σ i) = i := fun i => by simp [σ]
    have hσ_not : ∀ i, i ∉ S_H → σ i ∉ S_H := fun i hi hmem => hi (hσσ i ▸ hrefl j hj (σ i) hmem)
    have hσ_neg : ∀ i, σ (P.reflectionPerm i i) = P.reflectionPerm (σ i) (σ i) := by
      intro i; apply P.root.injective
      change P.root (P.reflectionPerm j (P.reflectionPerm i i)) =
        P.root (P.reflectionPerm (P.reflectionPerm j i) (P.reflectionPerm j i))
      rw [root_reflectionPerm, root_reflectionPerm, reflection_apply_self, map_neg,
        root_reflectionPerm, reflection_apply_self, root_reflectionPerm]
    have hA : ∏ i ∈ A, linPoly k M (P.root (σ i)) = ∏ i ∈ A, linPoly k M (P.root i) :=
      Finset.prod_bij (fun i _ => σ i)
        (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,
          by rw [hσσ]; exact (Finset.mem_filter.mp hi).1⟩)
        (fun a₁ _ a₂ _ h => (P.reflectionPerm j).injective h)
        (fun i hi => ⟨σ i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,
          by rw [hσσ]; exact (Finset.mem_filter.mp hi).1⟩, hσσ i⟩)
        (fun _ _ => rfl)
    let τ : ι → ι := fun i => P.reflectionPerm (σ i) (σ i)
    have hB_mem : ∀ i ∈ B, τ i ∈ B := by
      intro i hi
      obtain ⟨hiΨ, hσi⟩ := Finset.mem_filter.mp hi
      have hi_nSH : i ∉ S_H := (Finset.mem_filter.mp hiΨ).2.2
      have hσi_nSH : σ i ∉ S_H := hσ_not i hi_nSH
      have hσi_npos : ¬ b.IsPos (σ i) := fun hp => hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hσi_nSH⟩)
      have hτ_pos : b.IsPos (τ i) := by
        let _ := P.indexNeg
        exact (RootPairing.Base.IsPos.neg_iff_not b (σ i)).mpr hσi_npos
      have hτ_nSH : τ i ∉ S_H := fun hmem => hσi_nSH (hrefl_invol (σ i) ▸ hneg (τ i) hmem)
      have hστ_npos : ¬ b.IsPos (σ (τ i)) := by
        change ¬ b.IsPos (σ (P.reflectionPerm (σ i) (σ i)))
        rw [hσ_neg (σ i), hσσ i]
        let _ := P.indexNeg
        change ¬ b.IsPos (-i)
        rw [RootPairing.Base.IsPos.neg_iff_not b i, not_not]
        exact (Finset.mem_filter.mp hiΨ).2.1
      have hστ_nΨ : σ (τ i) ∉ Ψ := fun hm => hστ_npos (Finset.mem_filter.mp hm).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_pos, hτ_nSH⟩, hστ_nΨ⟩
    have hB_inv : ∀ i ∈ B, τ (τ i) = i := by
      intro i _
      change P.reflectionPerm (σ (τ i)) (σ (τ i)) = i
      rw [show σ (τ i) = P.reflectionPerm i i by simp only [τ, hσ_neg, hσσ]]
      exact hrefl_invol i
    have hB_ne : ∀ i ∈ B, τ i ≠ i := by
      intro i hi heq
      have hi_nSH : i ∉ S_H := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2
      have hroot : P.reflection j (P.root i) = - P.root i := by
        have := congr_arg P.root heq
        change P.root (P.reflectionPerm (P.reflectionPerm j i) (P.reflectionPerm j i)) = P.root i at this
        rw [root_reflectionPerm, reflection_apply_self, root_reflectionPerm] at this
        exact neg_eq_iff_eq_neg.mp this
      have hdep : ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
        rw [LinearIndependent.pair_iff]
        push Not
        refine ⟨2, - P.pairing i j, ?_, fun h => by norm_num at h⟩
        rw [reflection_apply, root_coroot'_eq_pairing] at hroot
        rw [two_smul ℤ (P.root i), neg_smul, add_assoc, add_comm (P.root i),
          ← sub_eq_add_neg, hroot, neg_add_cancel]
      rcases IsReduced.eq_or_eq_neg (P := P) i j hdep with h1 | h2
      · exact hi_nSH (P.root.injective h1 ▸ hj)
      · exact hi_nSH (P.root.injective (by simpa using h2) ▸ hneg j hj)
    have hB_even : Even B.card := even_card_of_invol B τ hB_mem hB_inv hB_ne
    have hB_prod : ∏ i ∈ B, linPoly k M (P.root (σ i)) = ∏ i ∈ B, linPoly k M (P.root i) := by
      calc ∏ i ∈ B, linPoly k M (P.root (σ i))
          = ∏ i ∈ B, (- linPoly k M (P.root (τ i))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← map_neg]; congr 2; simp [τ]
        _ = (-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ B.card *
              ∏ i ∈ B, linPoly k M (P.root (τ i)) :=
            Finset.prod_neg (s := B) (f := fun i => linPoly k M (P.root (τ i)))
        _ = ∏ i ∈ B, linPoly k M (P.root (τ i)) := by rw [hB_even.neg_one_pow, one_mul]
        _ = ∏ i ∈ B, linPoly k M (P.root i) :=
            Finset.prod_bij (fun i _ => τ i) hB_mem
              (fun a₁ ha₁ a₂ ha₂ h => by simpa [hB_inv a₁ ha₁, hB_inv a₂ ha₂] using congr_arg τ h)
              (fun i hi => ⟨τ i, hB_mem i hi, hB_inv i hi⟩) (fun _ _ => rfl)
    rw [← Finset.prod_filter_mul_prod_filter_not Ψ (fun i => σ i ∈ Ψ), hA, hB_prod,
      Finset.prod_filter_mul_prod_filter_not]
  refine ⟨D_G, D_H, R, hDG, hDH, hR, rfl, rfl, rfl, ?_⟩
  let Ψneg := Ψ.image (fun i => P.reflectionPerm i i)
  have hdisj1 : Disjoint S_fin Ψ := Finset.disjoint_filter.mpr fun i _ h1 h2 => h2.2 h1
  have hdisj2 : Disjoint S_fin Ψneg := Finset.disjoint_left.mpr fun i hiS hiN => by
    obtain ⟨j, hjΨ, rfl⟩ := Finset.mem_image.mp hiN
    have hjS : j ∈ S_H := hrefl_invol j ▸ hneg (P.reflectionPerm j j) (Finset.mem_filter.mp hiS).2
    exact (Finset.mem_filter.mp hjΨ).2.2 hjS
  have hdisj3 : Disjoint Ψ Ψneg := Finset.disjoint_left.mpr fun i hiΨ hiN => by
    obtain ⟨j, hjΨ, rfl⟩ := Finset.mem_image.mp hiN
    let _ := P.indexNeg
    exact (RootPairing.Base.IsPos.neg_iff_not b j |>.mp (Finset.mem_filter.mp hiΨ).2.1)
      (Finset.mem_filter.mp hjΨ).2.1
  have huniv : Finset.univ = S_fin ∪ (Ψ ∪ Ψneg) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases hiS : i ∈ S_H
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩)
    · by_cases hiP : b.IsPos i
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP, hiS⟩))
      · refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨P.reflectionPerm i i, ?_, hrefl_invol i⟩))
        let _ := P.indexNeg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (RootPairing.Base.IsPos.neg_iff_not b i).mpr hiP, fun h => ?_⟩
        exact hiS (hrefl_invol i ▸ hneg _ h)
  have hneg_prod : ∏ i ∈ Ψneg, linPoly k M (P.root i) =
      (-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ Ψ.card * R := by
    rw [Finset.prod_image (fun a _ b _ h => by
      have := congr_arg (fun x => P.reflectionPerm x x) h
      simpa [hrefl_invol] using this)]
    calc ∏ x ∈ Ψ, linPoly k M (P.root (P.reflectionPerm x x))
        = ∏ x ∈ Ψ, (- linPoly k M (P.root x)) := by
          refine Finset.prod_congr rfl fun x _ => ?_; rw [← map_neg]; simp
      _ = (-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ Ψ.card * R :=
          Finset.prod_neg (s := Ψ) (f := fun x => linPoly k M (P.root x))
  have hpoly : D_G = (-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ Ψ.card * (D_H * R ^ 2) := by
    calc D_G = ∏ i ∈ S_fin ∪ (Ψ ∪ Ψneg), linPoly k M (P.root i) := by rw [← huniv]
      _ = D_H * (R * ((-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ Ψ.card * R)) := by
          rw [Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩),
            Finset.prod_union hdisj3, hneg_prod]
      _ = (-1 : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) ^ Ψ.card * (D_H * R ^ 2) := by ring
  dsimp only
  have hu : ∀ (c : Subalgebra k (coordRing k M)), ((-1 : c) ^ Ψ.card) * ((-1 : c) ^ Ψ.card) = 1 :=
    fun c => by rw [← mul_pow]; apply Subtype.ext; simp
  refine ⟨?_, ?_⟩
  · rw [pow_two (Ideal.span _), Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, ← pow_two, Ideal.span_singleton_eq_span_singleton]
    refine ⟨⟨(-1) ^ Ψ.card, (-1) ^ Ψ.card, hu _, hu _⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one,
      NegMemClass.coe_neg, hpoly]
    rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · refine ⟨⟨(-1) ^ Ψ.card, (-1) ^ Ψ.card, hu _, hu _⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one,
      NegMemClass.coe_neg, hpoly]
    rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
