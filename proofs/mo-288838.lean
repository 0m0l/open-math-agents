import OMAStatements.S_mo_288838

open OMA.S_mo_288838

lemma kr_card_orbit_free {G X : Type*} [Group G] [MulAction G X] (x : X)
    (hfree : ∀ (g : G) (y : X), g • y = y → g = 1) :
    Nat.card (MulAction.orbit G x) = Nat.card G := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun g => ⟨g • x, MulAction.mem_orbit x g⟩) ⟨?_, ?_⟩
  · intro g h hgh
    have h1 : g • x = h • x := congrArg Subtype.val hgh
    have : (h⁻¹ * g) • x = x := by rw [mul_smul, h1, inv_smul_smul]
    have := hfree _ _ this
    exact (inv_mul_eq_one.mp this).symm
  · rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩

lemma kr_card_orbitRel_mul {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (hfree : ∀ (g : G) (y : X), g • y = y → g = 1) :
    Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G = Nat.card X := by
  classical
  have : Finite (MulAction.orbitRel.Quotient G X) := Quotient.finite _
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X)]
  have : ∀ ω : MulAction.orbitRel.Quotient G X, Finite (MulAction.orbit G ω.out) :=
    fun ω => Finite.of_injective (fun y : MulAction.orbit G ω.out => (y : X)) Subtype.val_injective
  rw [Nat.card_sigma]
  simp only [kr_card_orbit_free _ hfree, Finset.sum_const, Finset.card_univ]
  rw [smul_eq_mul, Nat.card_eq_fintype_card]



section KrPart
variable {K : Type} [Field K] {n m : ℕ}

def krS (A : KronRep K n 1 m) : Submodule K (Fin m → K) := ⨆ i, LinearMap.range (A i)

lemma kr_apply (V : Type) [AddCommGroup V] [Module K V] (f : (Fin 1 → K) →ₗ[K] V) (x : Fin 1 → K) :
    f x = x 0 • f (fun _ => 1) := by
  rw [← map_smul]
  congr 1
  funext j
  fin_cases j
  simp

lemma kr_indec_iff (A : KronRep K n 1 m) : Indecomposable K A ↔ krS A = ⊤ := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hS
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (krS A)
    have h1 := h ⊤ ⊥ (krS A) W isCompl_top_bot hW
      (fun i x _ => le_iSup (fun i => LinearMap.range (A i)) i ⟨x, rfl⟩)
      (fun i x hx => by
        rw [(Submodule.mem_bot K).1 hx, map_zero]
        exact W.zero_mem)
    rcases h1 with ⟨h0, -⟩ | ⟨-, hW0⟩
    · have := (Submodule.eq_bot_iff _).1 h0 (fun _ => 1) trivial
      have := congrFun this 0
      simp at this
    · have := hW.sup_eq_top
      rw [hW0, sup_bot_eq] at this
      exact hS this
  · intro hS
    refine ⟨by omega, ?_⟩
    intro W0 W0' W1 W1' h0 h1 hA hA'
    have hfin := Submodule.finrank_add_eq_of_isCompl h0
    rw [Module.finrank_fin_fun] at hfin
    by_cases hz : Module.finrank K W0' = 0
    · have hW0' : W0' = ⊥ := Submodule.finrank_eq_zero.1 hz
      have hW0 : W0 = ⊤ := by
        have := h0.sup_eq_top
        rwa [hW0', sup_bot_eq] at this
      have hle : krS A ≤ W1 := by
        refine iSup_le fun i => ?_
        rintro _ ⟨x, rfl⟩
        exact hA i x (by rw [hW0]; trivial)
      have hW1 : W1 = ⊤ := by
        rw [hS] at hle
        exact top_le_iff.1 hle
      have := h1.inf_eq_bot
      rw [hW1, top_inf_eq] at this
      exact Or.inr ⟨hW0', this⟩
    · have hz0 : Module.finrank K W0 = 0 := by omega
      have hW0 : W0 = ⊥ := Submodule.finrank_eq_zero.1 hz0
      have hW0' : W0' = ⊤ := by
        have := h0.sup_eq_top
        rwa [hW0, bot_sup_eq] at this
      have hle : krS A ≤ W1' := by
        refine iSup_le fun i => ?_
        rintro _ ⟨x, rfl⟩
        exact hA' i x (by rw [hW0']; trivial)
      have hW1 : W1' = ⊤ := by
        rw [hS] at hle
        exact top_le_iff.1 hle
      have := h1.inf_eq_bot
      rw [hW1, inf_top_eq] at this
      exact Or.inl ⟨hW0, this⟩

abbrev KrX (K : Type) [Field K] (n m : ℕ) := {A : KronRep K n 1 m // krS A = ⊤}

instance : MulAction ((Fin m → K) ≃ₗ[K] (Fin m → K)) (KrX K n m) where
  smul g A := ⟨fun i => (g : (Fin m → K) →ₗ[K] (Fin m → K)) ∘ₗ A.1 i, by
    have : krS (fun i => (g : (Fin m → K) →ₗ[K] (Fin m → K)) ∘ₗ A.1 i)
        = Submodule.map (g : (Fin m → K) →ₗ[K] (Fin m → K)) (krS A.1) := by
      simp only [krS, Submodule.map_iSup, LinearMap.range_comp]
    rw [this, A.2, Submodule.map_top]
    exact LinearEquiv.range g⟩
  one_smul A := Subtype.ext (funext fun i => LinearMap.ext fun x => rfl)
  mul_smul g h A := Subtype.ext (funext fun i => LinearMap.ext fun x => rfl)

lemma kr_free (g : (Fin m → K) ≃ₗ[K] (Fin m → K)) (A : KrX K n m) (h : g • A = A) : g = 1 := by
  have hg : ∀ i x, g (A.1 i x) = A.1 i x := fun i x => by
    have := congrArg (fun B : KrX K n m => B.1 i x) h
    exact this
  have hle : krS A.1 ≤ LinearMap.ker ((g : (Fin m → K) →ₗ[K] (Fin m → K)) - LinearMap.id) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨x, rfl⟩
    simp [hg]
  rw [A.2] at hle
  refine LinearEquiv.ext fun x => ?_
  have := hle (Submodule.mem_top : x ∈ (⊤ : Submodule K (Fin m → K)))
  simpa [LinearMap.mem_ker, sub_eq_zero] using this

lemma kr_iso_iff (A B : KronRep K n 1 m) : IsoRel K A B ↔
    ∃ g : (Fin m → K) ≃ₗ[K] (Fin m → K),
      ∀ i, (g : (Fin m → K) →ₗ[K] (Fin m → K)) ∘ₗ A i = B i := by
  constructor
  · rintro ⟨e0, e1, h⟩
    have hc0 : e0.symm (fun _ => 1) 0 ≠ 0 := by
      intro h0
      have h1 : e0.symm (fun _ => (1 : K)) = 0 := by
        funext j
        fin_cases j
        simpa using h0
      have h2 := e0.symm.injective (h1.trans (map_zero e0.symm).symm)
      have := congrFun h2 0
      simp at this
    refine ⟨(LinearEquiv.smulOfNeZero K _ _ hc0).trans e1, fun i => LinearMap.ext fun x => ?_⟩
    have hx := LinearMap.congr_fun (h i) (e0.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply]
    have hxx : e0.symm x = x 0 • e0.symm (fun _ => 1) := by
      rw [← map_smul]
      congr 1
      funext j
      fin_cases j
      simp
    rw [← hx]
    congr 1
    rw [kr_apply _ (A i) x, kr_apply _ (A i) (e0.symm x), hxx]
    simp [smul_smul, mul_comm]
  · rintro ⟨g, h⟩
    exact ⟨LinearEquiv.refl K _, g, fun i => by simpa using h i⟩

end KrPart

section KrCount
variable {K : Type} [Field K] {n m : ℕ}

def krMat (A : KronRep K n 1 m) : Fin m → Fin n → K := fun j i => A i (fun _ => 1) j

def krEquiv (K : Type) [Field K] (n m : ℕ) : KronRep K n 1 m ≃ (Fin m → Fin n → K) where
  toFun := krMat
  invFun M := fun i => (LinearMap.proj (0 : Fin 1)).smulRight (fun j => M j i)
  left_inv A := by
    funext i
    refine LinearMap.ext fun x => ?_
    show x 0 • (fun j => krMat A j i) = A i x
    rw [kr_apply _ (A i) x]
    rfl
  right_inv M := by
    funext j i
    show (1 : K) • M j i = M j i
    simp

lemma kr_top_iff (A : KronRep K n 1 m) : krS A = ⊤ ↔ LinearIndependent K (krMat A) := by
  classical
  let M : Matrix (Fin m) (Fin n) K := krMat A
  have hS : krS A = Submodule.span K (Set.range M.col) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro _ ⟨x, rfl⟩
      rw [kr_apply _ (A i) x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact le_iSup (fun i => LinearMap.range (A i)) i ⟨_, rfl⟩
  have hrank : M.rank = Module.finrank K (Submodule.span K (Set.range M.col)) :=
    M.rank_eq_finrank_span_cols
  have hrow : M.rank = Module.finrank K (Submodule.span K (Set.range M.row)) :=
    M.rank_eq_finrank_span_row
  rw [hS]
  constructor
  · intro h
    have h1 : M.rank = m := by
      rw [hrank, h, finrank_top, Module.finrank_fin_fun]
    have : LinearIndependent K M.row := by
      refine linearIndependent_iff_card_eq_finrank_span.2 ?_
      rw [Set.finrank, Fintype.card_fin, ← hrow, h1]
    exact this
  · intro h
    have h1 : M.rank = Fintype.card (Fin m) := LinearIndependent.rank_matrix h
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← hrank, h1, Module.finrank_fin_fun, Fintype.card_fin]

lemma kr_card_X_le [Fintype K] (hmn : m ≤ n) :
    Nat.card (KrX K n m) = ∏ i : Fin m, (Fintype.card K ^ n - Fintype.card K ^ (i : ℕ)) := by
  rw [Nat.card_congr (Equiv.subtypeEquiv (krEquiv K n m)
    (q := fun s : Fin m → Fin n → K => LinearIndependent K s) (fun A => kr_top_iff A))]
  have := card_linearIndependent (K := K) (V := Fin n → K) (k := m)
    (by rw [Module.finrank_fin_fun]; exact hmn)
  rw [this, Module.finrank_fin_fun]

lemma kr_card_X_gt [Fintype K] (hmn : n < m) : Nat.card (KrX K n m) = 0 := by
  rw [Nat.card_congr (Equiv.subtypeEquiv (krEquiv K n m)
    (q := fun s : Fin m → Fin n → K => LinearIndependent K s) (fun A => kr_top_iff A))]
  have : IsEmpty {s : Fin m → (Fin n → K) // LinearIndependent K s} :=
    ⟨fun ⟨s, hs⟩ => by
      have := hs.fintype_card_le_finrank
      rw [Module.finrank_fin_fun, Fintype.card_fin] at this
      omega⟩
  exact Nat.card_of_isEmpty

lemma kr_card_H [Fintype K] :
    Nat.card ((Fin m → K) ≃ₗ[K] (Fin m → K))
      = ∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ (i : ℕ)) := by
  have e : Matrix.GeneralLinearGroup (Fin m) K ≃* ((Fin m → K) ≃ₗ[K] (Fin m → K)) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin m → K))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field]

lemma kr_orbits_mul [Fintype K] :
    Nat.card (Quotient (Setoid.comap
        (Subtype.val : {A : KronRep K n 1 m // Indecomposable K A} → KronRep K n 1 m)
        (isoSetoid K n 1 m)))
      * Nat.card ((Fin m → K) ≃ₗ[K] (Fin m → K)) = Nat.card (KrX K n m) := by
  have hX : Finite (KrX K n m) :=
    Finite.of_injective (fun A : KrX K n m => krEquiv K n m A.1)
      ((krEquiv K n m).injective.comp Subtype.val_injective)
  let e : Quotient (Setoid.comap
        (Subtype.val : {A : KronRep K n 1 m // Indecomposable K A} → KronRep K n 1 m)
        (isoSetoid K n 1 m)) ≃ MulAction.orbitRel.Quotient ((Fin m → K) ≃ₗ[K] (Fin m → K))
          (KrX K n m) :=
    Quotient.congr (Equiv.subtypeEquivRight (fun A => kr_indec_iff A)) (fun A B => by
      show IsoRel K A.1 B.1 ↔ _
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      constructor
      · intro h
        obtain ⟨g, hg⟩ := (kr_iso_iff _ _).1 ((isoSetoid K n 1 m).iseqv.symm h)
        exact ⟨g, Subtype.ext (funext hg)⟩
      · rintro ⟨g, hg⟩
        have hg' : ∀ i, (g : (Fin m → K) →ₗ[K] (Fin m → K)) ∘ₗ B.1 i = A.1 i :=
          fun i => congrFun (congrArg Subtype.val hg) i
        exact (isoSetoid K n 1 m).iseqv.symm ((kr_iso_iff B.1 A.1).2 ⟨g, hg'⟩))
  rw [Nat.card_congr e]
  exact kr_card_orbitRel_mul (fun g y h => kr_free g y h)

lemma kr_arith (q n m N : ℕ) (hq : 0 < q)
    (U : N * ∏ i ∈ Finset.range m, (q ^ m - q ^ i) = ∏ i ∈ Finset.range m, (q ^ n - q ^ i)) :
    N * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) = ∏ i ∈ Finset.range m, (q ^ (n - i) - 1) := by
  have key : ∀ a b : ℕ, q ^ a - q ^ b = q ^ b * (q ^ (a - b) - 1) := by
    intro a b
    rcases le_total b a with h | h
    · rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' h]
    · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right hq h), Nat.sub_eq_zero_of_le h]
      simp
  have hD : ∏ i ∈ Finset.range m, (q ^ (m - i) - 1) = ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
    rw [← Finset.prod_range_reflect (fun j => q ^ (j + 1) - 1) m]
    refine Finset.prod_congr rfl fun j hj => ?_
    have : m - 1 - j + 1 = m - j := by
      have := Finset.mem_range.1 hj
      omega
    simp only [this]
  have hQ : 0 < ∏ i ∈ Finset.range m, q ^ i := Finset.prod_pos fun i _ => pow_pos hq i
  simp only [key m, key n, Finset.prod_mul_distrib, hD] at U
  refine Nat.eq_of_mul_eq_mul_left hQ ?_
  calc (∏ i ∈ Finset.range m, q ^ i) * (N * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1))
      = N * ((∏ i ∈ Finset.range m, q ^ i) * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) := by ring
    _ = _ := U

end KrCount

theorem OMA.solution : type_of% @OMA.S_mo_288838.main := by
  intro K _ _ n m
  have hq : 0 < Fintype.card K := Fintype.card_pos
  refine kr_arith _ n m _ hq ?_
  have hH' : Nat.card ((Fin m → K) ≃ₗ[K] (Fin m → K))
      = ∏ i ∈ Finset.range m, (Fintype.card K ^ m - Fintype.card K ^ i) := by
    rw [kr_card_H]
    exact Fin.prod_univ_eq_prod_range (fun i => Fintype.card K ^ m - Fintype.card K ^ i) m
  rw [← hH']
  rcases le_or_gt m n with hmn | hmn
  · have hX' : Nat.card (KrX K n m)
        = ∏ i ∈ Finset.range m, (Fintype.card K ^ n - Fintype.card K ^ i) := by
      rw [kr_card_X_le hmn]
      exact Fin.prod_univ_eq_prod_range (fun i => Fintype.card K ^ n - Fintype.card K ^ i) m
    rw [← hX']
    exact kr_orbits_mul
  · have h0 := kr_orbits_mul (K := K) (n := n) (m := m)
    rw [kr_card_X_gt hmn] at h0
    have hfin : Finite ((Fin m → K) ≃ₗ[K] (Fin m → K)) :=
      Finite.of_injective (fun g : (Fin m → K) ≃ₗ[K] (Fin m → K) => (g : (Fin m → K) → (Fin m → K)))
        (fun g h hgh => LinearEquiv.ext (congrFun hgh))
    have hH : 0 < Nat.card ((Fin m → K) ≃ₗ[K] (Fin m → K)) := Nat.card_pos
    have hN : Nat.card (Quotient (Setoid.comap
        (Subtype.val : {A : KronRep K n 1 m // Indecomposable K A} → KronRep K n 1 m)
        (isoSetoid K n 1 m))) = 0 := by
      rcases Nat.mul_eq_zero.1 h0 with h | h
      · exact h
      · omega
    rw [hN, zero_mul]
    exact (Finset.prod_eq_zero (f := fun i => Fintype.card K ^ n - Fintype.card K ^ i) (i := n)
      (Finset.mem_range.2 hmn) (Nat.sub_self _)).symm
