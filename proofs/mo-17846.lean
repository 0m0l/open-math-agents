import OMAStatements.S_mo_17846

namespace OMA.P_mo_17846

open Polynomial IntermediateField
open OMA.S_mo_17846

private theorem binomial_irreducible
    (R F : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    {a : R} (ha : Irreducible a) {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C (algebraMap R F a) : F[X]) := by
  have hm := monic_X_pow_sub_C a hn.ne'
  have hi : Irreducible (X ^ n - C a : R[X]) := by
    apply irreducible_of_eisenstein_criterion
      (P := IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    · rw [hm.leadingCoeff]
      exact Ideal.one_notMem (IsLocalRing.maximalIdeal R)
    · intro i hi
      rw [degree_X_pow_sub_C hn] at hi
      have hlt : i < n := by exact_mod_cast hi
      rw [coeff_sub, coeff_X_pow, if_neg hlt.ne, coeff_C]
      split_ifs
      · rw [zero_sub, Ideal.neg_mem_iff, ha.maximalIdeal_eq]
        exact Ideal.subset_span (Set.mem_singleton a)
      · simp
    · rw [degree_X_pow_sub_C hn]
      exact_mod_cast hn
    · rw [coeff_sub, coeff_X_pow, if_neg (Ne.symm hn.ne'), coeff_C, if_pos rfl,
        zero_sub, Ideal.neg_mem_iff, ha.maximalIdeal_eq, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      intro hd
      have hle := (pow_dvd_pow_iff ha.ne_zero ha.not_isUnit (n := 2) (m := 1)).mp
        (by simpa only [pow_one] using hd)
      omega
    · exact hm.isPrimitive
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using
    (hm.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hi

private def step (p i : ℕ) : ℕ :=
  if p ∣ i + 1 then 1 else i + 1

private def degreeAt (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => degreeAt p i * step p i

private theorem tame_one {p : ℕ} (hp : p.Prime ∨ p = 0) : TameDegree p 1 := by
  refine ⟨by omega, ?_⟩
  rcases hp with hp | rfl
  · exact hp.not_dvd_one
  · simp

private theorem tame_mul {p m n : ℕ} (hp : p.Prime ∨ p = 0)
    (hm : TameDegree p m) (hn : TameDegree p n) : TameDegree p (m * n) := by
  refine ⟨Nat.mul_pos hm.1 hn.1, ?_⟩
  rcases hp with hp | rfl
  · exact fun h => (hp.dvd_mul.mp h).elim hm.2 hn.2
  · simpa using (Nat.mul_pos hm.1 hn.1).ne'

private theorem tame_step {p : ℕ} (hp : p.Prime ∨ p = 0) (i : ℕ) :
    TameDegree p (step p i) := by
  unfold step
  split_ifs with h
  · exact tame_one hp
  · exact ⟨by omega, h⟩

private theorem tame_degreeAt {p : ℕ} (hp : p.Prime ∨ p = 0) (i : ℕ) :
    TameDegree p (degreeAt p i) := by
  induction i with
  | zero => exact tame_one hp
  | succ i ih => exact tame_mul hp ih (tame_step hp i)

private theorem dvd_degreeAt {p n : ℕ} (hn : TameDegree p n) : n ∣ degreeAt p n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
  have h : ¬ p ∣ i + 1 := hn.2
  simp [degreeAt, step, if_neg h]

private theorem exists_next_root {T : Type} [Field T] {a b : T} {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hb : b ^ d = a)
    (hs : (X ^ (m * d) - C a : T[X]).Splits) :
    ∃ c : T, c ^ m = b := by
  have hdvd : (X ^ m - C b : T[X]) ∣ (X ^ (m * d) - C a : T[X]) := by
    rw [pow_mul, ← hb, map_pow C]
    exact sub_dvd_pow_sub_pow (X ^ m) (C b) d
  have hs' := hs.of_dvd (X_pow_sub_C_ne_zero (Nat.mul_pos hm hd) a) hdvd
  obtain ⟨c, hc⟩ := hs'.exists_eval_eq_zero (by rw [degree_X_pow_sub_C hm]; exact_mod_cast hm.ne')
  exact ⟨c, sub_eq_zero.mp (by simpa only [eval_sub, eval_pow, eval_X, eval_C] using hc)⟩

private theorem coherent_roots {T : Type} [Field T] {p : ℕ} (hp : p.Prime ∨ p = 0)
    (a : T) (hs : ∀ n, TameDegree p n → (X ^ n - C a : T[X]).Splits) :
    ∃ r : ℕ → T, (∀ i, r i ^ degreeAt p i = a) ∧
      (∀ i, r (i + 1) ^ step p i = r i) := by
  classical
  have next (i : ℕ) (b : {x : T // x ^ degreeAt p i = a}) :
      ∃ c : {x : T // x ^ degreeAt p (i + 1) = a}, c.val ^ step p i = b.val := by
    have htd := tame_degreeAt hp i
    have hts := tame_step hp i
    have hs' := hs _ (tame_mul hp hts htd)
    obtain ⟨c, hc⟩ := exists_next_root htd.1 hts.1 b.property hs'
    refine ⟨⟨c, ?_⟩, hc⟩
    change c ^ (degreeAt p i * step p i) = a
    rw [Nat.mul_comm, pow_mul, hc, b.property]
  let r : (i : ℕ) → {x : T // x ^ degreeAt p i = a} :=
    Nat.rec ⟨a, by simp [degreeAt]⟩ (fun i b => (next i b).choose)
  exact ⟨fun i => (r i).val, fun i => (r i).property, fun i => (next i (r i)).choose_spec⟩

private theorem mem_fixing_adjoin {K T : Type} [Field K] [Field T] [Algebra K T]
    {S : Set T} {g : T ≃ₐ[K] T} :
    g ∈ (adjoin K S).fixingSubgroup ↔ ∀ x ∈ S, g x = x := by
  simpa only [IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.smul_def] using
    (forall_mem_adjoin_smul_eq_self_iff K (S := S) g)

private theorem lift_fixing_root {K T : Type} [Field K] [Field T] [Algebra K T]
    [Normal K T] (U : IntermediateField K T) [Normal K U]
    {a : T} {π : K} {n : ℕ} (hn : 0 < n) (ha : a ^ n = algebraMap K T π)
    (hirr : Irreducible (X ^ n - C (algebraMap K U π) : U[X])) (σ : U ≃ₐ[K] U) :
    ∃ g : T ≃ₐ[K] T, AlgEquiv.restrictNormalHom U g = σ ∧ g a = a := by
  let τ := σ.liftNormal T
  have haeval (x : T) (hx : x ^ n = algebraMap K T π) :
      aeval x (X ^ n - C (algebraMap K U π) : U[X]) = 0 := by
    simp [hx, ← IsScalarTower.algebraMap_apply]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr (haeval a ha)
    (monic_X_pow_sub_C _ hn.ne')
  have hτ : (τ a) ^ n = algebraMap K T π := by
    rw [← map_pow, ha, AlgEquiv.commutes]
  obtain ⟨ρ, hρ⟩ := minpoly.exists_algEquiv_of_root
    (Algebra.IsAlgebraic.isAlgebraic (R := U) a) (x := τ a) (hmin ▸ haeval (τ a) hτ)
  let g : T ≃ₐ[K] T := ρ.restrictScalars K * τ
  refine ⟨g, ?_, hρ⟩
  apply AlgEquiv.ext
  intro u
  apply Subtype.ext
  change algebraMap U T ((g.restrictNormal U) u) = algebraMap U T (σ u)
  rw [AlgEquiv.restrictNormal_commutes]
  change ρ (τ (algebraMap U T u)) = algebraMap U T (σ u)
  rw [AlgEquiv.liftNormal_commutes, AlgEquiv.commutes]

end OMA.P_mo_17846

open OMA.S_mo_17846 OMA.P_mo_17846 IntermediateField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_17846.main := by
  classical
  intro K T R _ _ _ _ U _ _ _ _ _ _ π ϖ hϖ hπ hsplit hunity hgen
  let p := ringChar (IsLocalRing.ResidueField R)
  have hp : p.Prime ∨ p = 0 := CharP.char_is_prime_or_zero (IsLocalRing.ResidueField R) p
  let a := algebraMap K T π
  have hπ₀ : a ≠ 0 := by
    intro ha
    have hk := (algebraMap K T).injective (ha.trans (map_zero _).symm)
    apply hϖ.ne_zero
    apply IsFractionRing.injective R U
    rw [hπ, hk, map_zero, map_zero]
  obtain ⟨r, hr, hrstep⟩ := coherent_roots hp a hsplit
  let V (i : ℕ) := adjoin K ({r i} : Set T)
  let W := adjoin K (Set.range r)
  let H := W.fixingSubgroup
  let res : (T ≃ₐ[K] T) →* (U ≃ₐ[K] U) := AlgEquiv.restrictNormalHom U
  have hres : Continuous res := InfiniteGalois.restrictNormalHom_continuous U
  let f := res.comp H.subtype
  have hf : Continuous f := hres.comp continuous_subtype_val
  have hV (i : ℕ) (g : T ≃ₐ[K] T) : g ∈ (V i).fixingSubgroup ↔ g (r i) = r i := by
    change g ∈ (adjoin K ({r i} : Set T)).fixingSubgroup ↔ g (r i) = r i
    rw [mem_fixing_adjoin]
    simp
  have hW (g : T ≃ₐ[K] T) : g ∈ H ↔ ∀ i, g (r i) = r i := by
    change g ∈ (adjoin K (Set.range r)).fixingSubgroup ↔ ∀ i, g (r i) = r i
    rw [mem_fixing_adjoin]
    simp
  have down (g : T ≃ₐ[K] T) {i j : ℕ} (hij : i ≤ j) :
      g (r j) = r j → g (r i) = r i := by
    induction j, hij using Nat.le_induction with
    | base => exact id
    | succ j _ ih =>
      intro hg
      apply ih
      rw [← hrstep j, map_pow, hg]
  have hs : Function.Surjective f := by
    intro σ
    let B : Set (T ≃ₐ[K] T) := res ⁻¹' {σ}
    have hB : IsCompact B := (isClosed_singleton.preimage hres).isCompact
    let D (i : ℕ) : Set (T ≃ₐ[K] T) := (V i).fixingSubgroup
    have hD (i : ℕ) : IsClosed (D i) := InfiniteGalois.fixingSubgroup_isClosed (V i)
    have hdir : Directed (· ⊇ ·) D := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · intro g hg
        exact (hV i g).mpr (down g (le_max_left i j) ((hV _ g).mp hg))
      · intro g hg
        exact (hV j g).mpr (down g (le_max_right i j) ((hV _ g).mp hg))
    have hfinite (i : ℕ) : (B ∩ D i).Nonempty := by
      have hn := (tame_degreeAt hp i).1
      have hirr : Irreducible (Polynomial.X ^ degreeAt p i -
          Polynomial.C (algebraMap K U π) : U[X]) := by
        rw [← hπ]
        exact binomial_irreducible R U hϖ hn
      obtain ⟨g, hg, hgr⟩ := lift_fixing_root U hn (hr i) hirr σ
      exact ⟨g, hg, (hV i g).mpr hgr⟩
    have hnon : (B ∩ ⋂ i, D i).Nonempty := by
      by_contra! he
      obtain ⟨i, hi⟩ := hB.elim_directed_family_closed D hD he hdir
      exact (hfinite i).ne_empty hi
    obtain ⟨g, hgB, hgD⟩ := hnon
    exact ⟨⟨g, (hW g).mpr fun i => (hV i g).mp (Set.mem_iInter.mp hgD i)⟩, hgB⟩
  have hi : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    refine le_antisymm ?_ bot_le
    intro g hg
    let γ : T ≃ₐ[K] T := g.val
    have hU : γ ∈ U.fixingSubgroup := by
      rw [← U.restrictNormalHom_ker]
      exact hg
    have hroot (x : T) (hx : ∃ n, TameDegree p n ∧ x ^ n = a) : γ x = x := by
      obtain ⟨n, hn, hx⟩ := hx
      obtain ⟨q, hq⟩ := dvd_degreeAt hn
      let y := r n ^ q
      have hy : y ^ n = a := by
        dsimp [y]
        rw [← pow_mul, Nat.mul_comm q n, ← hq, hr]
      have hy₀ : y ≠ 0 := by
        intro he
        exact hπ₀ (hy.symm.trans (by rw [he, zero_pow hn.1.ne']))
      have hz : x / y ∈ U := hunity _ n hn (by rw [div_pow, hx, hy, div_self hπ₀])
      have hgy : γ y = y := by
        dsimp [y]
        rw [map_pow, (hW γ).mp g.property n]
      calc
        γ x = γ (x / y * y) := congrArg γ (div_mul_cancel₀ x hy₀).symm
        _ = x / y * y := by rw [map_mul, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hU _ hz, hgy]
        _ = x := div_mul_cancel₀ x hy₀
    have htop : γ ∈ (⊤ : IntermediateField K T).fixingSubgroup := by
      rw [← hgen, fixingSubgroup_sup, Subgroup.mem_inf]
      exact ⟨hU, mem_fixing_adjoin.mpr hroot⟩
    rw [fixingSubgroup_top] at htop
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp htop))
  let e := MulEquiv.ofBijective f ⟨hi, hs⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed W).isCompact
  have he : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hf
  refine ⟨H.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp he, ?_⟩
  apply MonoidHom.ext
  intro σ
  exact e.apply_symm_apply σ
