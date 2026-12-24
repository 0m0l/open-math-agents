import OMAStatements.S_mo_219229

open OMA.S_mo_219229

/-!
# Ordinary third cohomology of a double loop algebra

Source: https://mathoverflow.net/questions/219229/double-loop-groups-and-cohomology
Credit: @asieke

Based on this account's earlier dimension calculation with Claude Opus 5.6.
Codex extracted the linear equivalences in both cases. All cochains are algebraic.
Continuous cohomology for a chosen topology is a separate question.

Outline.
* `weyl`: Weyl-type reduction to invariants, using Casimir elements and the Cartan criterion.
* `tri_eq`, `tri_alt`: invariant trilinear forms on a semisimple algebra.
* `cyc`: the relevant additive homology of a field over `ℂ`, using formal smoothness.
* `rank_simple`: the semisimple case without cubic invariants.
* `rank_cubic_ge`, `rank_le`: the case with a cubic invariant.
-/

namespace OMAProof
open scoped TensorProduct
open Module

section Weyl
open LieModule Polynomial

/-- a non nilpotent endomorphism has nonzero trace against some polynomial in itself -/
lemma exists_trace_ne {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : Module.End ℂ W) (h : ¬ IsNilpotent φ) :
    ∃ q : ℂ[X], LinearMap.trace ℂ W (φ * aeval φ q) ≠ 0 := by
  have hint : IsIntegral ℂ φ := Algebra.IsIntegral.isIntegral φ
  have hm : minpoly ℂ φ ≠ 0 := minpoly.ne_zero hint
  obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hm 0
  set m := rootMultiplicity 0 (minpoly ℂ φ)
  rw [C_0, sub_zero] at hr hnd
  have hcop : IsCoprime (X ^ (m + 1) : ℂ[X]) r :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have h0 : aeval φ (X ^ m * r) = 0 := by rw [← hr]; exact minpoly.aeval ℂ φ
  set p : Module.End ℂ W := aeval φ (u * X ^ (m + 1)) with hp
  have hpp : p * p = p := by
    have e : u * X ^ (m + 1) * (u * X ^ (m + 1)) =
        u * X ^ (m + 1) - (u * v * X) * (X ^ m * r) := by
      have : v * r = 1 - u * X ^ (m + 1) := by rw [← huv]; ring
      calc _ = u * X ^ (m + 1) - u * X ^ (m + 1) * (1 - u * X ^ (m + 1)) := by ring
        _ = _ := by rw [← this]; ring
    rw [hp, ← map_mul, e, map_sub, map_mul _ (u * v * X), h0, mul_zero, sub_zero]
  have hp0 : p ≠ 0 := by
    intro hp0
    apply h
    refine ⟨m, ?_⟩
    have e : (X ^ m : ℂ[X]) = X ^ m * (u * X ^ (m + 1)) + v * (X ^ m * r) := by
      calc (X ^ m : ℂ[X]) = X ^ m * (u * X ^ (m + 1) + v * r) := by rw [huv, mul_one]
        _ = _ := by ring
    have : aeval φ (X ^ m : ℂ[X]) = 0 := by
      rw [e, map_add, map_mul, map_mul _ v, h0, ← hp, hp0]; simp
    simpa using this
  refine ⟨u * X ^ m, ?_⟩
  have e : φ * aeval φ (u * X ^ m) = p := by
    have : (u * X ^ (m + 1) : ℂ[X]) = X * (u * X ^ m) := by ring
    rw [hp, this, map_mul _ X, aeval_X]
  rw [e]
  have hproj : LinearMap.IsProj (LinearMap.range p) p :=
    ⟨fun x => ⟨x, rfl⟩, by
      rintro _ ⟨y, rfl⟩
      exact congrArg (fun f : Module.End ℂ W => f y) hpp⟩
  rw [hproj.trace]
  have : 0 < finrank ℂ (LinearMap.range p) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
    intro hb
    exact hp0 (LinearMap.range_eq_bot.1 hb)
  exact_mod_cast this.ne'

/-- Fitting projection as a polynomial without constant term -/
lemma exists_fitting {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : Module.End ℂ W) :
    ∃ (q : ℂ[X]) (m : ℕ), ∀ v, (φ ^ m) (v - (φ * aeval φ q) v) = 0 := by
  have hint : IsIntegral ℂ φ := Algebra.IsIntegral.isIntegral φ
  have hm : minpoly ℂ φ ≠ 0 := minpoly.ne_zero hint
  obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hm 0
  set m := rootMultiplicity 0 (minpoly ℂ φ)
  rw [C_0, sub_zero] at hr hnd
  have hcop : IsCoprime (X : ℂ[X]) r :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd).2 hnd
  obtain ⟨u, v, huv⟩ := hcop
  have h0 : aeval φ (X ^ m * r) = 0 := by rw [← hr]; exact minpoly.aeval ℂ φ
  refine ⟨u, m, fun w => ?_⟩
  have e : φ ^ m * (1 - φ * aeval φ u) = 0 := by
    have e1 : (X ^ m * (1 - X * u) : ℂ[X]) = v * (X ^ m * r) := by
      have : v * r = 1 - X * u := by rw [← huv]; ring
      rw [← this]; ring
    have := congrArg (aeval φ) e1
    rw [map_mul _ v, h0, mul_zero] at this
    simpa using this
  have := congrArg (fun f : Module.End ℂ W => f w) e
  simpa using this

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]

lemma killing_nd {x : g} (h : ∀ y, killingForm ℂ g x y = 0) : x = 0 := by
  have := LieAlgebra.IsKilling.ker_killingForm_eq_bot ℂ g
  have hx : x ∈ LinearMap.ker (killingForm ℂ g) := by
    rw [LinearMap.mem_ker]; ext y; exact h y
  rwa [this, Submodule.mem_bot] at hx

lemma killing_inv (u x y : g) : killingForm ℂ g ⁅u, x⁆ y = - killingForm ℂ g x ⁅u, y⁆ := by
  have h1 := LieModule.traceForm_apply_lie_apply ℂ g g x u y
  have h2 : ⁅u, x⁆ = -⁅x, u⁆ := (lie_skew u x).symm
  rw [h2, map_neg, LinearMap.neg_apply]
  exact congrArg Neg.neg h1

lemma perfect_fun {f : g →ₗ[ℂ] ℂ} (h : ∀ x y : g, f ⁅x, y⁆ = 0) : f = 0 := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
  obtain ⟨x, rfl⟩ := (LinearMap.BilinForm.toDual (killingForm ℂ g) hnd).surjective f
  have hx : ∀ y, ⁅y, x⁆ = 0 := fun y => killing_nd fun z => by
    rw [killing_inv]
    have := h y z
    rw [LinearMap.BilinForm.toDual_def] at this
    rw [this, neg_zero]
  have : x = 0 := killing_nd fun z => by
    rw [LieModule.traceForm_apply_apply]
    have : LieModule.toEnd ℂ g g x = 0 := by
      ext y
      rw [LieModule.toEnd_apply_apply, ← lie_skew, hx, neg_zero]; rfl
    rw [this]; simp
  rw [this, map_zero]

lemma perfect_span : Submodule.span ℂ {m : g | ∃ x y : g, ⁅x, y⁆ = m} = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  exact hf (perfect_fun fun x y => hle (Submodule.subset_span ⟨x, y, rfl⟩))

lemma perfect_ext {W : Type*} [AddCommGroup W] [Module ℂ W] {f₁ f₂ : g →ₗ[ℂ] W}
    (h : ∀ x y : g, f₁ ⁅x, y⁆ = f₂ ⁅x, y⁆) : f₁ = f₂ := by
  apply LinearMap.ext_on perfect_span
  rintro _ ⟨x, y, rfl⟩
  exact h x y

lemma perfect_top : LieAlgebra.derivedSeries ℂ g 1 = ⊤ := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.toSubmodule_inj,
    LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.top_toSubmodule, eq_top_iff,
    ← perfect_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, y, rfl⟩
  exact ⟨x, trivial, y, trivial, rfl⟩

lemma trivial_of_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [LieModule.IsNilpotent g V] (x : g) (v : V) : ⁅x, v⁆ = 0 := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top (R := ℂ) (L := g) (M := V)).1 inferInstance
  have key : ∀ k, ∀ v ∈ (⊥ : LieSubmodule ℂ g V).ucs k, ∀ x : g, ⁅x, v⁆ = 0 := by
    intro k
    induction k with
    | zero => intro v hv x; simp at hv; simp [hv]
    | succ k ih =>
      intro v hv x
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hv
      have h2 : ∀ x y : g, ⁅⁅x, y⁆, v⁆ = 0 := fun x y => by
        rw [lie_lie, ih _ (hv y), ih _ (hv x), sub_zero]
      have : ((LieModule.toEnd ℂ g V : g →ₗ[ℂ] Module.End ℂ V).flip v) = 0 :=
        perfect_ext fun x y => by simpa using h2 x y
      simpa using LinearMap.congr_fun this x
  exact key k v (by rw [hk]; trivial) x

lemma traceForm_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] (h : ∃ (x : g) (v : V), ⁅x, v⁆ ≠ 0) :
    LieModule.traceForm ℂ g V ≠ 0 := by
  intro h0
  have h1 := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero h0
  have : LieModule.IsNilpotent g V := by
    rw [LieModule.isNilpotent_iff_forall' (R := ℂ)]
    intro x
    have hx : x ∈ LieAlgebra.derivedSeries ℂ g 1 := by rw [perfect_top]; trivial
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).1 h1 ⟨x, hx⟩
  obtain ⟨x, v, hxv⟩ := h
  exact hxv (trivial_of_nilpotent x v)

/-- a nilpotent endomorphism commuting with the adjoint action vanishes -/
lemma centroid_reduced (n : ℕ) : ∀ φ : Module.End ℂ g, (∀ u x : g, φ ⁅u, x⁆ = ⁅u, φ x⁆) →
    φ ^ (2 ^ n) = 0 → φ = 0 := by
  have sq : ∀ φ : Module.End ℂ g, (∀ u x : g, φ ⁅u, x⁆ = ⁅u, φ x⁆) → φ ^ 2 = 0 → φ = 0 := by
    intro φ hφ h2
    let I : LieIdeal ℂ g :=
      { LinearMap.range φ with
        lie_mem := by
          rintro x _ ⟨y, rfl⟩
          exact ⟨⁅x, y⁆, hφ x y⟩ }
    have hφ2 : ∀ x, φ (φ x) = 0 := fun x => by
      have := LinearMap.congr_fun h2 x
      simpa [pow_two] using this
    have hI : IsLieAbelian I := by
      refine ⟨?_⟩
      rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
      apply Subtype.ext
      change ⁅φ x, φ y⁆ = 0
      rw [← hφ, ← lie_skew, map_neg, hφ, hφ2, lie_zero, neg_zero]
    have hb : I = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I
    ext x
    have : φ x ∈ I := ⟨x, rfl⟩
    rw [hb] at this
    simpa using this
  induction n with
  | zero => intro φ _ h; simpa using h
  | succ n ih =>
    intro φ hφ h
    apply sq φ hφ
    apply ih
    · intro u x
      simp [pow_two, hφ]
    · rw [← pow_mul, ← pow_succ']; exact h

/-- basis and Killing-dual basis -/
noncomputable def eb (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] :
    Basis (Fin (finrank ℂ g)) ℂ g := finBasis ℂ g

noncomputable def ed (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsKilling ℂ g] : Basis (Fin (finrank ℂ g)) ℂ g :=
  LinearMap.BilinForm.dualBasis (killingForm ℂ g)
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g) (eb g)

lemma killing_ed (i j) : killingForm ℂ g (ed g i) (eb g j) = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left ..

lemma repr_eq (x : g) (i) : (eb g).repr x i = killingForm ℂ g (ed g i) x := by
  have : (Finsupp.lapply i ∘ₗ (eb g).repr.toLinearMap) = killingForm ℂ g (ed g i) := by
    apply (eb g).ext
    intro j
    rw [killing_ed]
    simp [Finsupp.single_apply]
  exact LinearMap.congr_fun this x

lemma expand_eb (x : g) : ∑ i, killingForm ℂ g (ed g i) x • eb g i = x := by
  conv_rhs => rw [← (eb g).sum_repr x]
  simp [repr_eq]

lemma expand_ed (x : g) : ∑ i, killingForm ℂ g x (eb g i) • ed g i = x := by
  rw [← sub_eq_zero]
  apply killing_nd
  have : ∀ y, killingForm ℂ g (∑ i, killingForm ℂ g x (eb g i) • ed g i) y
      = killingForm ℂ g x y := by
    intro y
    conv_rhs => rw [← expand_eb y]
    simp [map_sum, mul_comm]
  intro y
  rw [map_sub, LinearMap.sub_apply, this, sub_self]

/-- invariance of the Casimir tensor -/
lemma casimir_inv {W : Type*} [AddCommGroup W] [Module ℂ W] (F : g →ₗ[ℂ] g →ₗ[ℂ] W) (x : g) :
    ∑ i, F ⁅x, eb g i⁆ (ed g i) = - ∑ i, F (eb g i) ⁅x, ed g i⁆ := by
  have h1 : ∀ i, F ⁅x, eb g i⁆ (ed g i) =
      ∑ j, killingForm ℂ g (ed g j) ⁅x, eb g i⁆ • F (eb g j) (ed g i) := fun i => by
    conv_lhs => rw [← expand_eb ⁅x, eb g i⁆]
    simp
  have h2 : ∀ j, F (eb g j) ⁅x, ed g j⁆ =
      ∑ i, killingForm ℂ g ⁅x, ed g j⁆ (eb g i) • F (eb g j) (ed g i) := fun j => by
    conv_lhs => rw [← expand_ed ⁅x, ed g j⁆]
    simp
  simp_rw [h1, h2]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [killing_inv x (ed g j) (eb g i), neg_smul, neg_neg]

lemma trace_casimir (f : Module.End ℂ g) :
    LinearMap.trace ℂ g f = ∑ i, killingForm ℂ g (f (eb g i)) (ed g i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (eb g), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_eq, LieModule.traceForm_comm]

theorem weyl {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] (S : Module.End ℂ V → Prop)
    (hadd : ∀ a b, S a → S b → S (a + b)) (hsmul : ∀ (c : ℂ) a, S a → S (c • a))
    (hmul : ∀ a b, S a → S b → S (a * b)) (hact : ∀ x : g, S (LieModule.toEnd ℂ g V x)) :
    ∃ P, S P ∧ ∀ (v : V) (x : g), ⁅x, v - P v⁆ = 0 := by
  have hzero : S 0 := by simpa using hact 0
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Module.End ℂ V), (∀ i, S (f i)) →
      S (∑ i ∈ s, f i) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hf a) ih
  suffices H : ∀ n, ∀ N : LieSubmodule ℂ g V, finrank ℂ N < n →
      ∃ P, S P ∧ ∀ v ∈ N, ∀ x : g, ⁅x, v - P v⁆ = 0 by
    obtain ⟨P, h1, h2⟩ := H _ ⊤ (Nat.lt_succ_self _)
    exact ⟨P, h1, fun v x => h2 v trivial x⟩
  intro n
  induction n with
  | zero => intro N h; omega
  | succ n ih =>
    intro N hN
    by_cases htriv : ∀ v ∈ N, ∀ x : g, ⁅x, v⁆ = 0
    · exact ⟨0, hzero, fun v hv x => by simpa using htriv v hv x⟩
    push Not at htriv
    obtain ⟨v₀, hv₀, x₀, hx₀⟩ := htriv
    have hB : LieModule.traceForm ℂ g N ≠ 0 := traceForm_ne_zero
      ⟨x₀, ⟨v₀, hv₀⟩, fun h => hx₀ (congrArg Subtype.val h)⟩
    set B := LieModule.traceForm ℂ g N with hBdef
    have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
    let φ : Module.End ℂ g := (LinearMap.BilinForm.toDual (killingForm ℂ g) hnd).symm.toLinearMap ∘ₗ B
    have hφ : ∀ x y, killingForm ℂ g (φ x) y = B x y := fun x y => by
      have := LinearEquiv.apply_symm_apply (LinearMap.BilinForm.toDual (killingForm ℂ g) hnd) (B x)
      have := LinearMap.congr_fun this y
      rwa [LinearMap.BilinForm.toDual_def] at this
    have hBinv : ∀ u x y : g, B ⁅u, x⁆ y = - B x ⁅u, y⁆ := fun u x y => by
      have h1 := LieModule.traceForm_apply_lie_apply ℂ g N x u y
      rw [← lie_skew u x, map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg h1
    have hφc : ∀ u x : g, φ ⁅u, x⁆ = ⁅u, φ x⁆ := fun u x => by
      rw [← sub_eq_zero]
      refine killing_nd fun y => ?_
      rw [map_sub, LinearMap.sub_apply, hφ, killing_inv, hφ, hBinv, sub_self]
    have hφ0 : ¬ IsNilpotent φ := by
      rintro ⟨k, hk⟩
      have : φ = 0 := centroid_reduced k φ hφc (pow_eq_zero_of_le Nat.lt_two_pow_self.le hk)
      apply hB
      ext x y
      rw [← hφ, this]; simp
    obtain ⟨q, hq⟩ := exists_trace_ne φ hφ0
    set ψ : Module.End ℂ g := aeval φ q
    have hψc : ∀ u x : g, ψ ⁅u, x⁆ = ⁅u, ψ x⁆ := by
      have hcomm : ∀ u : g, Commute (LieAlgebra.ad ℂ g u : Module.End ℂ g) φ := fun u => by
        ext x; simp [hφc]
      intro u x
      have h1 : ψ ∈ Algebra.adjoin ℂ {φ} := Polynomial.aeval_mem_adjoin_singleton ℂ φ
      have h2 := Algebra.commute_of_mem_adjoin_singleton_of_commute h1 (hcomm u)
      have := LinearMap.congr_fun h2 x
      simpa using this.symm
    let Ω : Module.End ℂ V :=
      ∑ i, LieModule.toEnd ℂ g V (ψ (eb g i)) * LieModule.toEnd ℂ g V (ed g i)
    have hΩS : S Ω := hsum _ _ fun i => hmul _ _ (hact _) (hact _)
    have hΩ : ∀ v, Ω v = ∑ i, ⁅ψ (eb g i), ⁅ed g i, v⁆⁆ := fun v => by
      simp [Ω]
    have hΩc : ∀ (x : g) (v : V), ⁅x, Ω v⁆ = Ω ⁅x, v⁆ := by
      intro x v
      let F : g →ₗ[ℂ] g →ₗ[ℂ] V := LinearMap.mk₂ ℂ (fun a b => ⁅ψ a, ⁅b, v⁆⁆)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
      have h := casimir_inv F x
      have e1 : ∀ i, F ⁅x, eb g i⁆ (ed g i) = ⁅⁅x, ψ (eb g i)⁆, ⁅ed g i, v⁆⁆ := fun i => by
        simp [F, hψc]
      have e2 : ∀ i, F (eb g i) ⁅x, ed g i⁆ = ⁅ψ (eb g i), ⁅⁅x, ed g i⁆, v⁆⁆ := fun i => by
        simp [F]
      simp_rw [e1, e2] at h
      rw [hΩ, hΩ, lie_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leibniz_lie x (ψ (eb g i)), leibniz_lie x (ed g i) v, lie_add]
      abel
    have hΩN : ∀ v ∈ N, Ω v ∈ N := fun v hv => by
      rw [hΩ]
      exact Submodule.sum_mem _ fun i _ => N.lie_mem (N.lie_mem hv)
    have hΩnil : ∀ m, ¬ ∀ v ∈ N, (Ω ^ m) v = 0 := by
      intro m hm
      let ΩN : Module.End ℂ N :=
        ∑ i, LieModule.toEnd ℂ g N (ψ (eb g i)) * LieModule.toEnd ℂ g N (ed g i)
      have hval : ∀ v : N, ((ΩN v : N) : V) = Ω v := fun v => by
        simp [ΩN, hΩ]
      have hpow : ∀ (k : ℕ) (v : N), (((ΩN ^ k) v : N) : V) = (Ω ^ k) v := by
        intro k
        induction k with
        | zero => intro v; simp
        | succ k ihk => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, ihk, hval,
            Module.End.mul_apply]
      have hnil : IsNilpotent ΩN := ⟨m, by
        ext v
        rw [hpow, hm v v.2]; rfl⟩
      have h1 := LinearMap.isNilpotent_trace_of_isNilpotent hnil
      rw [isNilpotent_iff_eq_zero] at h1
      apply hq
      rw [trace_casimir, ← h1, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.mul_apply, hφ]
      rfl
    obtain ⟨q', m, hm⟩ := exists_fitting Ω
    have hSpoly : ∀ p : ℂ[X], S (Ω * aeval Ω p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, mul_add]; exact hadd _ _ hp hq
      | monomial k c =>
        rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_succ']
        refine hsmul _ _ ?_
        induction k with
        | zero => simpa using hΩS
        | succ k ihk => rw [pow_succ]; exact hmul _ _ ihk hΩS
    set P₁ := Ω * aeval Ω q'
    have hΩpowc : ∀ (k : ℕ) (x : g) (v : V), ⁅x, (Ω ^ k) v⁆ = (Ω ^ k) ⁅x, v⁆ := by
      intro k
      induction k with
      | zero => intro x v; simp
      | succ k ihk => intro x v; rw [pow_succ, Module.End.mul_apply, ihk, hΩc, Module.End.mul_apply]
    have hP₁N : ∀ v ∈ N, P₁ v ∈ N := by
      have : ∀ p : ℂ[X], ∀ v ∈ N, aeval Ω p v ∈ N := by
        intro p v hv
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact N.add_mem hp hq
        | monomial k c =>
          rw [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply]
          refine N.smul_mem _ ?_
          induction k with
          | zero => simpa using hv
          | succ k ihk => rw [pow_succ', Module.End.mul_apply]; exact hΩN _ ihk
      intro v hv
      exact hΩN _ (this q' v hv)
    let N₀ : LieSubmodule ℂ g V :=
      { N.toSubmodule ⊓ LinearMap.ker (Ω ^ m) with
        lie_mem := by
          rintro x v ⟨h1, h2⟩
          refine ⟨N.lie_mem h1, ?_⟩
          change (Ω ^ m) ⁅x, v⁆ = 0
          rw [← hΩpowc, show (Ω ^ m) v = 0 from h2, lie_zero] }
    have hlt : N₀.toSubmodule < N.toSubmodule := by
      refine lt_of_le_of_ne inf_le_left fun he => hΩnil m fun v hv => ?_
      have : v ∈ N₀.toSubmodule := by rw [he]; exact hv
      exact this.2
    have hfr : finrank ℂ N₀ < n := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      change finrank ℂ N₀.toSubmodule < n
      change finrank ℂ N.toSubmodule < n + 1 at hN
      omega
    obtain ⟨P₀, hP₀, hP₀'⟩ := ih N₀ hfr
    refine ⟨P₀ + P₁ + (-1 : ℂ) • (P₀ * P₁), hadd _ _ (hadd _ _ hP₀ (hSpoly _))
      (hsmul _ _ (hmul _ _ hP₀ (hSpoly _))), fun v hv x => ?_⟩
    have hmem : v - P₁ v ∈ N₀ := ⟨N.sub_mem hv (hP₁N v hv), hm v⟩
    have := hP₀' _ hmem x
    rw [← this]
    congr 1
    simp
    abel

end Weyl
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module

section Tri
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]

lemma center_zero {x : g} (h : ∀ u : g, ⁅u, x⁆ = 0) : x = 0 := killing_nd fun z => by
  rw [LieModule.traceForm_apply_apply]
  have : LieModule.toEnd ℂ g g x = 0 := by
    ext y
    rw [LieModule.toEnd_apply_apply, ← lie_skew, h, neg_zero]; rfl
  rw [this]; simp

lemma kill_sum (x y : g) :
    ∑ i, killingForm ℂ g ⁅x, eb g i⁆ ⁅y, ed g i⁆ = - killingForm ℂ g x y := by
  have h1 : killingForm ℂ g x y = killingForm ℂ g y x := LieModule.traceForm_comm ℂ g g x y
  have h2 : killingForm ℂ g y x = LinearMap.trace ℂ g
      (LieAlgebra.ad ℂ g y ∘ₗ LieAlgebra.ad ℂ g x) := rfl
  rw [h1, h2, trace_casimir, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
    killing_inv y ⁅x, eb g i⁆ (ed g i), neg_neg]

lemma casimir_ad (x : g) : ∑ i, ⁅eb g i, ⁅ed g i, x⁆⁆ = x := by
  rw [← sub_eq_zero]
  refine killing_nd fun y => ?_
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero]
  have h := kill_sum y x
  rw [LieModule.traceForm_comm ℂ g g x y, ← neg_eq_iff_eq_neg.2 h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [killing_inv, LieModule.traceForm_comm ℂ g g ⁅ed g i, x⁆, ← lie_skew (eb g i) y,
    ← lie_skew (ed g i) x]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

lemma casimir_ad' (x : g) : ∑ i, ⁅ed g i, ⁅eb g i, x⁆⁆ = x := by
  rw [← sub_eq_zero]
  refine killing_nd fun y => ?_
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero]
  have h := kill_sum x y
  rw [← neg_eq_iff_eq_neg.2 h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [killing_inv, ← lie_skew (eb g i) x, ← lie_skew (ed g i) y]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- invariant bilinear forms -/
def Inv2 (B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) : Prop := ∀ u x y : g, B ⁅u, x⁆ y = - B x ⁅u, y⁆

/-- invariant trilinear forms -/
def Inv3 (T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) : Prop :=
  ∀ u x y z : g, T ⁅u, x⁆ y z + T x ⁅u, y⁆ z + T x y ⁅u, z⁆ = 0

lemma Inv2.brk {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 B) (x y z : g) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  rw [← lie_skew x y, map_neg, LinearMap.neg_apply, h, neg_neg]

lemma Inv2.symm {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 B) (x y : g) : B x y = B y x := by
  have : B = B.flip := by
    apply perfect_ext
    intro a b
    ext c
    rw [LinearMap.flip_apply]
    -- B [a,b] c = B c [a,b]
    have h1 : B ⁅a, b⁆ c = B ⁅b, c⁆ a := by
      rw [h, h.brk b c a, ← lie_skew a c, map_neg, neg_neg]
    have h2 : B ⁅b, c⁆ a = B ⁅c, a⁆ b := by
      rw [h, h.brk c a b, ← lie_skew b a, map_neg, neg_neg]
    rw [h1, h2, h.brk]
  exact LinearMap.congr_fun (LinearMap.congr_fun this x) y

lemma Inv2.eq_zero {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ}
    (h0 : ∀ x y z w : g, B ⁅x, y⁆ ⁅z, w⁆ = 0) : B = 0 := by
  apply perfect_ext
  intro x y
  apply perfect_ext
  intro z w
  simpa using h0 x y z w

lemma Inv2.sub {B C : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 B) (k : Inv2 C) : Inv2 (B - C) := by
  intro u x y
  simp only [LinearMap.sub_apply, h u x y, k u x y]; ring

lemma Inv2.add {B C : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 B) (k : Inv2 C) : Inv2 (B + C) := by
  intro u x y
  simp only [LinearMap.add_apply, h u x y, k u x y]; ring

lemma Inv2.smul {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 B) (c : ℂ) : Inv2 (c • B) := by
  intro u x y
  simp only [LinearMap.smul_apply, h u x y, smul_neg]

lemma Inv2.jac {N : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : Inv2 N) (x y z w : g) :
    N ⁅x, y⁆ ⁅z, w⁆ - N ⁅x, z⁆ ⁅y, w⁆ + N ⁅x, w⁆ ⁅y, z⁆ = 0 := by
  rw [h.brk, h.brk, h.brk, ← map_sub, ← map_add]
  have : ⁅y, ⁅z, w⁆⁆ - ⁅z, ⁅y, w⁆⁆ + ⁅w, ⁅y, z⁆⁆ = 0 := by
    rw [leibniz_lie y z w, ← lie_skew w ⁅y, z⁆]; abel
  rw [this, map_zero]

lemma jac_forms {U V W : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hU : Inv2 U) (hV : Inv2 V) (hW : Inv2 W)
    (h : ∀ x y z w : g, U ⁅x, y⁆ ⁅z, w⁆ - V ⁅x, z⁆ ⁅y, w⁆ + W ⁅x, w⁆ ⁅y, z⁆ = 0) : U = W := by
  have hP := hU.sub hV
  have hQ := hW.sub hV
  have h1 : ∀ x y z w : g, (U - V) ⁅x, y⁆ ⁅z, w⁆ + (W - V) ⁅x, w⁆ ⁅y, z⁆ = 0 := by
    intro x y z w
    have e1 := h x y z w
    have e2 := hV.jac x y z w
    simp only [LinearMap.sub_apply]
    linear_combination e1 - e2
  have h2 : ∀ x w z : g, (W - V) w ⁅x, ⁅x, z⁆⁆ = 0 := by
    intro x w z
    have := h1 x x z w
    rw [lie_self, map_zero, LinearMap.zero_apply, zero_add, hQ] at this
    exact neg_eq_zero.1 this
  have h3 : ∀ x y w z : g, (W - V) w ⁅x, ⁅y, z⁆⁆ + (W - V) w ⁅y, ⁅x, z⁆⁆ = 0 := by
    intro x y w z
    have := h2 (x + y) w z
    simp only [add_lie, lie_add, map_add, h2] at this
    linear_combination this
  have hQ0 : W - V = 0 := by
    ext w z
    have h4 : ∑ i, ((W - V) w ⁅eb g i, ⁅ed g i, z⁆⁆ + (W - V) w ⁅ed g i, ⁅eb g i, z⁆⁆) = 0 :=
      Finset.sum_eq_zero fun i _ => h3 _ _ _ _
    rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, casimir_ad, casimir_ad'] at h4
    have : (W - V) w z = 0 := by linear_combination (1 / 2 : ℂ) * h4
    simpa using this
  have hP0 : U - V = 0 := by
    apply Inv2.eq_zero
    intro x y z w
    have := h1 x y z w
    rw [hQ0] at this
    simpa using this
  rw [sub_eq_zero.1 hP0, sub_eq_zero.1 hQ0]

/-- the bilinear form attached to a trilinear form -/
noncomputable def bOf (T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) : g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x w => - ∑ i, T x (eb g i) ⁅w, ed g i⁆)
    (by intros; simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum, smul_neg])
    (by intros; simp only [add_lie, map_add, Finset.sum_add_distrib]; ring)
    (by intros; simp only [smul_lie, map_smul, ← Finset.smul_sum, smul_neg])

lemma bOf_apply (T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (x w : g) :
    bOf T x w = - ∑ i, T x (eb g i) ⁅w, ed g i⁆ := rfl

lemma tri_eq {T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hT : Inv3 T)
    (ha : ∀ x y z, T x y z = - T x z y) (x y z : g) : T x y z = bOf T x ⁅y, z⁆ := by
  have hT' : ∀ u x y z : g, T ⁅u, x⁆ y z = - T x ⁅u, y⁆ z - T x y ⁅u, z⁆ := fun u x y z => by
    linear_combination hT u x y z
  have h1 : ∀ u v : g, T ⁅u, ⁅v, x⁆⁆ y z = T x ⁅v, ⁅u, y⁆⁆ z + T x ⁅u, y⁆ ⁅v, z⁆
      + T x ⁅v, y⁆ ⁅u, z⁆ + T x y ⁅v, ⁅u, z⁆⁆ := fun u v => by
    rw [hT', hT', hT']; ring
  have h2 : T x y z = T x y z + (∑ i, T x ⁅eb g i, y⁆ ⁅ed g i, z⁆)
      + (∑ i, T x ⁅ed g i, y⁆ ⁅eb g i, z⁆) + T x y z := by
    have e : ∑ i, T ⁅eb g i, ⁅ed g i, x⁆⁆ y z = T x y z := by
      conv_rhs => rw [← casimir_ad x]
      simp
    have e1 : ∑ i, T x ⁅ed g i, ⁅eb g i, y⁆⁆ z = T x y z := by
      conv_rhs => rw [← casimir_ad' y]
      simp
    have e2 : ∑ i, T x y ⁅ed g i, ⁅eb g i, z⁆⁆ = T x y z := by
      conv_rhs => rw [← casimir_ad' z]
      simp
    conv_lhs => rw [← e]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2]
  -- first sum
  let F : g → g →ₗ[ℂ] g →ₗ[ℂ] ℂ := fun z => LinearMap.mk₂ ℂ (fun a b => T x a ⁅b, z⁆)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have hF : ∀ z a b, F z a b = T x a ⁅b, z⁆ := fun _ _ _ => rfl
  have h3 : ∀ y z : g, ∑ i, T x ⁅eb g i, y⁆ ⁅ed g i, z⁆ = ∑ i, T x (eb g i) ⁅⁅y, ed g i⁆, z⁆ := by
    intro y z
    have := casimir_inv (F z) y
    simp only [hF] at this
    rw [← neg_eq_iff_eq_neg] at this
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lie_skew (eb g i) y, map_neg, LinearMap.neg_apply]
  have h4 : ∑ i, T x ⁅ed g i, y⁆ ⁅eb g i, z⁆ = - ∑ i, T x (eb g i) ⁅⁅z, ed g i⁆, y⁆ := by
    rw [← h3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => ha _ _ _
  have h5 : (∑ i, T x (eb g i) ⁅⁅y, ed g i⁆, z⁆) - ∑ i, T x (eb g i) ⁅⁅z, ed g i⁆, y⁆ =
      ∑ i, T x (eb g i) ⁅⁅y, z⁆, ed g i⁆ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sub]
    congr 1
    rw [lie_lie y z, ← lie_skew ⁅y, ed g i⁆ z, ← lie_skew ⁅z, ed g i⁆ y]
    abel
  rw [h3, h4] at h2
  rw [bOf_apply, ← h5]
  linear_combination -h2

lemma bOf_inv {T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hT : Inv3 T)
    (ha : ∀ x y z, T x y z = - T x z y) : Inv2 (bOf T) := by
  intro u x w
  have : (bOf T ⁅u, x⁆) = - (bOf T x) ∘ₗ (LieAlgebra.ad ℂ g u) := by
    apply perfect_ext
    intro y z
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
    rw [← tri_eq hT ha, leibniz_lie, map_add, ← tri_eq hT ha, ← tri_eq hT ha]
    linear_combination hT u x y z
  rw [this]; simp

/-- without cubic invariants, invariant trilinear forms are alternating -/
lemma tri_alt (hc : ∀ P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ, (∀ x y z, P x y z = P y x z) →
    (∀ x y z, P x y z = P x z y) → Inv3 P → P = 0)
    {T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hT : Inv3 T) (x y z : g) : T x y z = - T x z y := by
  let S : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ := T + LinearMap.mk₂ ℂ (fun x y => (T x).flip y)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
  have hS : ∀ x y z, S x y z = T x y z + T x z y := fun _ _ _ => rfl
  have hSs : ∀ x y z, S x y z = S x z y := fun x y z => by rw [hS, hS]; ring
  have hSi : Inv3 S := fun u x y z => by
    simp only [hS]
    linear_combination hT u x y z + hT u x z y
  let A : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun z x => (S x).flip z - (S.flip x).flip z)
      (by intros; ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring)
      (by intros; ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub])
      (by intros; ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.flip_apply]; ring)
      (by intros; ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.flip_apply, smul_sub])
  have hA : ∀ z x y, A z x y = S x y z - S y x z := fun _ _ _ => rfl
  have hAi : Inv3 A := fun u x y z => by
    simp only [hA]
    linear_combination hSi u y z x - hSi u z y x
  have hAa : ∀ x y z, A x y z = - A x z y := fun x y z => by rw [hA, hA]; ring
  have hAB := tri_eq hAi hAa
  have hBi := bOf_inv hAi hAa
  have hcyc : ∀ x y z, A x y z = A z x y := fun x y z => by
    rw [hAB, hAB, ← hBi.brk, hBi.symm]
  have hA0 : ∀ x y z, A x y z = 0 := fun x y z => by
    have h1 : A x y z + A z x y + A y z x = 0 := by
      rw [hA, hA, hA, hSs y z x, hSs z y x, hSs x y z]
      ring
    have h2 := hcyc x y z
    have h3 := hcyc z x y
    linear_combination (1 / 3 : ℂ) * h1 + (2 / 3 : ℂ) * h2 + (1 / 3 : ℂ) * h3
  have hS0 : S = 0 := hc S (fun x y z => by
    have := hA0 z x y
    rw [hA] at this
    linear_combination this) hSs hSi
  have := hS x y z
  rw [hS0] at this
  simp only [LinearMap.zero_apply] at this
  linear_combination -this
end Tri
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module

section FieldPart
open MvPolynomial

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma exists_derivation {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {s : Set K}
    (hs : AlgebraicIndepOn F id s) (w : K → K) :
    ∃ D : Derivation F K K, ∀ x ∈ s, D x = w x := by
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  let v : t → K := (↑)
  have hv : AlgebraicIndependent F v := ht.1
  let A := Algebra.adjoin F (Set.range v)
  let E := IntermediateField.adjoin F (Set.range v)
  have hEt : Algebra.FormallyEtale A K := by
    have h1 : Algebra.FormallyEtale A E := .of_isLocalization (nonZeroDivisors _)
    have : Algebra.IsAlgebraic A K := ht.isAlgebraic
    have h2 : Algebra.IsAlgebraic E K := ht.isAlgebraic_field
    have h3 : Algebra.FormallyEtale E K := .of_isSeparable E K
    exact .comp A E K
  let _ : Algebra (MvPolynomial t F) K := (aeval v).toAlgebra
  have : IsScalarTower F (MvPolynomial t F) K := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = aeval v (algebraMap F _ x)
    rw [AlgHom.commutes]
  let δ : Derivation F (MvPolynomial t F) K := mkDerivation F (fun i => w (v i))
  let e : MvPolynomial t F ≃ₐ[F] A := hv.aevalEquiv
  have hsm : ∀ (a : A) (k : K), e.symm a • k = a • k := fun a k => by
    have h1 : ((e (e.symm a) : A) : K) = aeval v (e.symm a) :=
      hv.algebraMap_aevalEquiv _
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [Algebra.smul_def]
    change aeval v (e.symm a) * k = (a : K) * k
    rw [← h1]
  let DA : Derivation F A K := Derivation.mk' (δ.toLinearMap ∘ₗ e.symm.toLinearMap) (by
    intro a b
    change δ (e.symm (a * b)) = a • δ (e.symm b) + b • δ (e.symm a)
    rw [map_mul, Derivation.leibniz, hsm, hsm])
  let ℓ : Ω[K⁄F] →ₗ[K] K := (DA.liftKaehlerDifferential.liftBaseChange K) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F A K).symm.toLinearMap
  refine ⟨ℓ.compDer (KaehlerDifferential.D F K), fun x hx => ?_⟩
  let i : t := ⟨x, hst hx⟩
  let a : A := e (X i)
  have ha : algebraMap A K a = x := by
    rw [show algebraMap A K a = aeval v (X i) from hv.algebraMap_aevalEquiv _, aeval_X]
  have h1 : ℓ (KaehlerDifferential.D F K x) = DA a := by
    rw [← ha]
    simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp
  change ℓ (KaehlerDifferential.D F K x) = w x
  rw [h1]
  change δ (e.symm (e (X i))) = w x
  rw [AlgEquiv.symm_apply_apply]
  simp [δ, v, i]

/-- the differential only kills constants -/
lemma D_eq_zero {K : Type} [Field K] [Algebra ℂ K] {x : K}
    (hx : KaehlerDifferential.D ℂ K x = 0) : ∃ c : ℂ, algebraMap ℂ K c = x := by
  by_contra hne
  have htr : Transcendental ℂ x := by
    intro halg
    have : x ∈ (⊥ : IntermediateField ℂ K) := by
      have h1 : IsIntegral ℂ x := halg.isIntegral
      have h2 := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h1)
      exact IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one ℂ x h2)
    exact hne (IntermediateField.mem_bot.1 this)
  have hs : AlgebraicIndepOn ℂ id ({x} : Set K) := by
    exact (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).2 htr
  obtain ⟨D, hD⟩ := exists_derivation hs (fun _ => 1)
  have h1 := hD x rfl
  rw [← Derivation.liftKaehlerDifferential_comp_D D x, hx, map_zero] at h1
  exact zero_ne_one h1

lemma formallySmooth (K : Type) [Field K] [Algebra ℂ K] : Algebra.FormallySmooth ℂ K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ K
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range ((↑) : s → K))) K :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- symmetric trilinear maps satisfying the four term relation -/
structure SymCoc (K : Type) [Field K] [Algebra ℂ K] (J : Type*) [AddCommGroup J] [Module ℂ J] where
  F : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] J
  h12 : ∀ a b c, F a b c = F b a c
  h23 : ∀ a b c, F a b c = F a c b
  hR : ∀ a b c d, F (a * b) c d + F (c * d) a b = F (b * c) a d + F (d * a) b c

variable {K : Type} [Field K] [Algebra ℂ K] {J : Type*} [AddCommGroup J] [Module ℂ J]

/-- the square zero extension attached to the cocycle -/
def HB (_ : SymCoc K J) : Type _ := K × (K →ₗ[ℂ] J)

namespace HB
variable (c : SymCoc K J)

noncomputable instance : AddCommGroup (HB c) := inferInstanceAs (AddCommGroup (K × (K →ₗ[ℂ] J)))
noncomputable instance : Module ℂ (HB c) := inferInstanceAs (Module ℂ (K × (K →ₗ[ℂ] J)))

variable {c}
lemma ext {p q : HB c} (h1 : p.1 = q.1) (h2 : ∀ x, p.2 x = q.2 x) : p = q :=
  Prod.ext h1 (LinearMap.ext h2)

noncomputable instance : Mul (HB c) := ⟨fun p q => (p.1 * q.1,
  q.2 ∘ₗ LinearMap.mulLeft ℂ p.1 + p.2 ∘ₗ LinearMap.mulLeft ℂ q.1 + c.F p.1 q.1)⟩
noncomputable instance : One (HB c) := ⟨((1 : K), - c.F 1 1)⟩

lemma add_fst (p q : HB c) : (p + q).1 = p.1 + q.1 := rfl
lemma add_snd (p q : HB c) (x : K) : (p + q).2 x = p.2 x + q.2 x := rfl
lemma zero_fst : (0 : HB c).1 = 0 := rfl
lemma zero_snd (x : K) : (0 : HB c).2 x = 0 := rfl
lemma smul_fst (r : ℂ) (p : HB c) : (r • p).1 = r • p.1 := rfl
lemma smul_snd (r : ℂ) (p : HB c) (x : K) : (r • p).2 x = r • p.2 x := rfl
lemma mul_fst (p q : HB c) : (p * q).1 = p.1 * q.1 := rfl
lemma mul_snd (p q : HB c) (x : K) :
    (p * q).2 x = q.2 (p.1 * x) + p.2 (q.1 * x) + c.F p.1 q.1 x := rfl
lemma one_fst : (1 : HB c).1 = 1 := rfl
lemma one_snd (x : K) : (1 : HB c).2 x = - c.F 1 1 x := rfl

lemma F_one (c : SymCoc K J) (b x : K) : c.F 1 1 (b * x) = c.F 1 b x := by
  have h := c.hR 1 1 b x
  rw [one_mul, one_mul, mul_one] at h
  have e1 : c.F (b * x) 1 1 = c.F 1 1 (b * x) := by rw [c.h12, c.h23]
  have e2 : c.F b 1 x = c.F 1 b x := c.h12 _ _ _
  have e3 : c.F x 1 b = c.F 1 b x := by rw [c.h12, c.h23]
  rw [e1, e2, e3] at h
  exact add_left_cancel h

noncomputable instance : CommRing (HB c) :=
  { (inferInstance : AddCommGroup (HB c)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun p q r => by
      apply ext
      · simp only [mul_fst, mul_assoc]
      · intro x
        simp only [mul_fst, mul_snd]
        have h := c.hR p.1 q.1 r.1 x
        have e1 : c.F (r.1 * x) p.1 q.1 = c.F p.1 q.1 (r.1 * x) := by rw [c.h12, c.h23]
        have e2 : c.F (q.1 * r.1) p.1 x = c.F p.1 (q.1 * r.1) x := c.h12 _ _ _
        have e3 : c.F (x * p.1) q.1 r.1 = c.F q.1 r.1 (p.1 * x) := by
          rw [c.h12, c.h23, mul_comm]
        rw [e1, e2, e3] at h
        rw [mul_assoc p.1 q.1 x, mul_left_comm q.1 p.1 x, mul_left_comm r.1 p.1 x,
          mul_assoc q.1 r.1 x]
        rw [← sub_eq_zero] at h ⊢
        rw [← h]
        abel
    one_mul := fun p => by
      apply ext
      · simp only [mul_fst, one_fst, one_mul]
      · intro x
        simp only [mul_snd, one_fst, one_snd, one_mul, F_one]
        abel
    mul_one := fun p => by
      apply ext
      · simp only [mul_fst, one_fst, mul_one]
      · intro x
        simp only [mul_snd, one_fst, one_snd, one_mul, F_one]
        rw [c.h12 p.1 1 x]
        abel
    left_distrib := fun p q r => by
      apply ext
      · simp only [mul_fst, add_fst, mul_add]
      · intro x
        simp only [mul_snd, add_fst, add_snd, add_mul, map_add, LinearMap.add_apply]
        abel
    right_distrib := fun p q r => by
      apply ext
      · simp only [mul_fst, add_fst, add_mul]
      · intro x
        simp only [mul_snd, add_fst, add_snd, add_mul, map_add, LinearMap.add_apply]
        abel
    zero_mul := fun p => by
      apply ext
      · simp only [mul_fst, zero_fst, zero_mul]
      · intro x
        simp only [mul_snd, zero_fst, zero_snd, zero_mul, map_zero, LinearMap.zero_apply,
          add_zero]
    mul_zero := fun p => by
      apply ext
      · simp only [mul_fst, zero_fst, mul_zero]
      · intro x
        simp only [mul_snd, zero_fst, zero_snd, zero_mul, map_zero, LinearMap.zero_apply,
          add_zero]
    mul_comm := fun p q => by
      apply ext
      · simp only [mul_fst, mul_comm]
      · intro x
        simp only [mul_snd]
        rw [c.h12 p.1 q.1 x]
        abel }

noncomputable instance : Algebra ℂ (HB c) := Algebra.ofModule
  (fun r p q => by
    apply ext
    · simp only [mul_fst, smul_fst, smul_mul_assoc]
    · intro x
      simp only [mul_snd, smul_fst, smul_snd, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        smul_add])
  (fun r p q => by
    apply ext
    · simp only [mul_fst, smul_fst, mul_smul_comm]
    · intro x
      simp only [mul_snd, smul_fst, smul_snd, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        smul_add])

end HB

lemma hoch (c : SymCoc K J) : ∃ h : K →ₗ[ℂ] K →ₗ[ℂ] J, ∀ x y z,
    c.F x y z = h (x * y) z + h (x * z) y - h x (y * z) := by
  have := formallySmooth K
  let g : HB c →ₐ[ℂ] K := AlgHom.ofLinearMap
    { toFun := fun p => p.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } rfl
    (fun _ _ => rfl)
  have hg : ∀ p, g p = p.1 := fun _ => rfl
  have hsurj : Function.Surjective g := fun k => ⟨((k, 0) : K × (K →ₗ[ℂ] J)), rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : HB c →+* K)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro p hp q hq
    have hp : p.1 = 0 := hp
    have hq : q.1 = 0 := hq
    rw [Ideal.mem_bot]
    apply HB.ext
    · rw [HB.mul_fst, hp, zero_mul]; rfl
    · intro x
      rw [HB.mul_snd, hp, hq]
      simp [HB.zero_snd]
  let σ : K →ₐ[ℂ] HB c := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℂ K) g hsurj hnil
  have hσ : ∀ k, (σ k).1 = k := fun k =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℂ K) g hsurj hnil k
  let h : K →ₗ[ℂ] K →ₗ[ℂ] J := LinearMap.mk₂ ℂ (fun x y => - (σ y).2 x)
    (by intros; simp only [map_add]; abel) (by intros; simp)
    (by intros; simp only [map_add, HB.add_snd]; abel)
    (by intros; simp only [map_smul, HB.smul_snd, smul_neg])
  refine ⟨h, fun x y z => ?_⟩
  have key : (σ (y * z)).2 x = (σ z).2 (y * x) + (σ y).2 (z * x) + c.F y z x := by
    rw [map_mul, HB.mul_snd, hσ, hσ]
  have e : c.F x y z = c.F y z x := by rw [c.h12, c.h23]
  simp only [h, LinearMap.mk₂_apply]
  rw [key, e, mul_comm x y, mul_comm x z]
  abel

lemma exists_comp_eq {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (D : U →ₗ[ℂ] V) (ψ : U →ₗ[ℂ] W)
    (h : LinearMap.ker D ≤ LinearMap.ker ψ) : ∃ ℓ : V →ₗ[ℂ] W, ∀ x, ℓ (D x) = ψ x := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend
    (((LinearMap.ker D).liftQ ψ h) ∘ₗ D.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ℓ, fun x => ?_⟩
  have h1 := LinearMap.congr_fun hℓ ⟨D x, x, rfl⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h1
  rw [h1]
  have h2 : D.quotKerEquivRange.symm ⟨D x, x, rfl⟩ = (LinearMap.ker D).mkQ x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [h2]
  simp

/-- vanishing of the relevant additive homology of a field over `ℂ` -/
theorem cyc (c : SymCoc K J) (h1 : c.F 1 1 1 = 0) :
    ∃ G : K →ₗ[ℂ] K →ₗ[ℂ] J, (∀ a b, G a b = - G b a) ∧
      ∀ x y z, c.F x y z = G (x * y) z + G (y * z) x + G (z * x) y := by
  obtain ⟨h, hh⟩ := hoch c
  let ψ : K →ₗ[ℂ] J := (1 / 2 : ℂ) • (c.F 1 1 + h 1)
  have hψ : ∀ x y, h x y + h y x = (2 : ℂ) • ψ (x * y) := fun x y => by
    have e := hh 1 x y
    rw [one_mul, one_mul, ← HB.F_one] at e
    simp only [ψ, LinearMap.smul_apply, LinearMap.add_apply]
    rw [smul_smul, e]
    norm_num
  have hψ1 : ψ 1 = 0 := by
    have e := hh 1 1 1
    rw [h1] at e
    simp only [mul_one] at e
    have : h 1 1 = 0 := by rw [e]; abel
    simp [ψ, h1, this]
  obtain ⟨ℓ, hℓ⟩ := exists_comp_eq
    ((KaehlerDifferential.D ℂ K : Derivation ℂ K (Ω[K⁄ℂ])) : K →ₗ[ℂ] Ω[K⁄ℂ]) ψ (by
      intro x hx
      obtain ⟨r, rfl⟩ := D_eq_zero (show KaehlerDifferential.D ℂ K x = 0 from hx)
      rw [LinearMap.mem_ker, Algebra.algebraMap_eq_smul_one, map_smul, hψ1, smul_zero])
  have hℓ : ∀ x, ℓ (KaehlerDifferential.D ℂ K x) = ψ x := hℓ
  have hDs : ∀ (r : ℂ) (u : K), KaehlerDifferential.D ℂ K (r • u) =
      r • KaehlerDifferential.D ℂ K u := fun r u =>
    ((KaehlerDifferential.D ℂ K : Derivation ℂ K (Ω[K⁄ℂ])) : K →ₗ[ℂ] Ω[K⁄ℂ]).map_smul r u
  let G₁ : K →ₗ[ℂ] K →ₗ[ℂ] J := LinearMap.mk₂ ℂ
    (fun u v => ℓ (v • KaehlerDifferential.D ℂ K u - u • KaehlerDifferential.D ℂ K v))
    (by intros; rw [← map_add]; congr 1; simp only [map_add, smul_add, add_smul]; abel)
    (by
      intro r u v
      rw [← ℓ.map_smul, hDs, smul_sub, smul_assoc, smul_comm v r])
    (by intros; rw [← map_add]; congr 1; simp only [map_add, smul_add, add_smul]; abel)
    (by
      intro r u v
      rw [← ℓ.map_smul, hDs, smul_sub, smul_assoc, smul_comm u r])
  have hG₁ : ∀ u v, G₁ u v =
    ℓ (v • KaehlerDifferential.D ℂ K u - u • KaehlerDifferential.D ℂ K v) := fun _ _ => rfl
  let G₂ : K →ₗ[ℂ] K →ₗ[ℂ] J := (1 / 2 : ℂ) • (h - h.flip)
  have hG₂ : ∀ u v, G₂ u v = h u v - ψ (u * v) := fun u v => by
    have := hψ u v
    have e : h v u = (2 : ℂ) • ψ (u * v) - h u v := by rw [← this]; abel
    simp only [G₂, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply, e]
    module
  refine ⟨G₂ + G₁, fun a b => ?_, fun x y z => ?_⟩
  · simp only [LinearMap.add_apply, hG₂, hG₁]
    have := hψ a b
    have e : h b a = (2 : ℂ) • ψ (a * b) - h a b := by rw [← this]; abel
    rw [e, mul_comm b a, ← neg_sub (b • _), map_neg]
    module
  · simp only [LinearMap.add_apply, hG₂, hG₁]
    have e1 : ℓ (z • KaehlerDifferential.D ℂ K (x * y) - (x * y) • KaehlerDifferential.D ℂ K z) +
        ℓ (x • KaehlerDifferential.D ℂ K (y * z) - (y * z) • KaehlerDifferential.D ℂ K x) +
        ℓ (y • KaehlerDifferential.D ℂ K (z * x) - (z * x) • KaehlerDifferential.D ℂ K y) =
        ψ (x * y * z) := by
      rw [← hℓ, ← map_add, ← map_add]
      congr 1
      simp only [Derivation.leibniz, smul_add, smul_smul]
      rw [mul_comm z x, mul_comm z y, mul_comm y x]
      module
    have e2 : h x (y * z) = (2 : ℂ) • ψ (x * y * z) - h (y * z) x := by
      have := hψ x (y * z)
      rw [mul_assoc, ← this]; abel
    have e3 : y * z * x = x * y * z := by ring
    have e4 : z * x * y = x * y * z := by ring
    rw [hh, e2, e3, e4, mul_comm x z]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    module

end FieldPart
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module

section Atoms
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsKilling ℂ g]

lemma atom_ind {I : LieIdeal ℂ g} (hI : IsAtom I) {J : LieIdeal ℂ g}
    (h : ∀ x ∈ I, ∀ u : g, ⁅u, x⁆ ∈ J) : I ≤ J := by
  rcases hI.le_iff.1 (inf_le_left : I ⊓ J ≤ I) with h0 | h0
  · exfalso
    apply hI.1
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    refine center_zero fun u => ?_
    have : ⁅u, x⁆ ∈ I ⊓ J := (LieSubmodule.mem_inf _ _ _).2 ⟨I.lie_mem hx, h x hx u⟩
    rw [h0] at this
    simpa using this
  · exact inf_eq_left.1 h0

lemma atoms_orth {I I' : LieIdeal ℂ g} (hI : IsAtom I) (hI' : IsAtom I') (hne : I ≠ I')
    {x y : g} (hx : x ∈ I') (hy : y ∈ I) : killingForm ℂ g y x = 0 := by
  have hle : I' ≤ I.killingCompl := by
    apply atom_ind hI'
    intro x hx u
    rw [LieIdeal.mem_killingCompl]
    intro y hy
    have h0 : ⁅x, y⁆ = 0 := by
      have : ⁅x, y⁆ ∈ I ⊓ I' := (LieSubmodule.mem_inf _ _ _).2
        ⟨I.lie_mem hy, by rw [← lie_skew]; exact I'.neg_mem (I'.lie_mem hx)⟩
      rw [(hI.disjoint_of_ne hI' hne).eq_bot] at this
      simpa using this
    have h1 := killing_inv x y u
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    rw [← lie_skew, map_neg]
    exact h1.symm
  exact (LieIdeal.mem_killingCompl ℂ g I).1 (hle hx) y hy

lemma atom_vec {I : LieIdeal ℂ g} (hI : IsAtom I) : ∃ x ∈ I, killingForm ℂ g x x ≠ 0 := by
  by_contra hne
  push Not at hne
  apply hI.1
  have hle : I ≤ I.killingCompl := by
    intro x hx
    rw [LieIdeal.mem_killingCompl]
    intro y hy
    have h1 := hne _ (I.add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, hne x hx, hne y hy, zero_add, add_zero] at h1
    have h2 : killingForm ℂ g x y = killingForm ℂ g y x := LieModule.traceForm_comm ℂ g g x y
    rw [h2] at h1
    linear_combination (1 / 2 : ℂ) * h1
  have := (LieIdeal.isCompl_killingCompl I).disjoint
  exact disjoint_self.1 (this.mono_right hle)

lemma atom_form {I : LieIdeal ℂ g} : ∃ κ : g →ₗ[ℂ] g →ₗ[ℂ] ℂ, Inv2 κ ∧
    (∀ x ∈ I, κ x x = killingForm ℂ g x x) ∧ (∀ x ∈ I.killingCompl, κ x x = 0) := by
  have hc := LieIdeal.isCompl_killingCompl I
  have hc' : IsCompl I.toSubmodule I.killingCompl.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.2 hc
  let π : g →ₗ[ℂ] g := I.toSubmodule.subtype ∘ₗ
    Submodule.projectionOnto I.toSubmodule I.killingCompl.toSubmodule hc'
  have h1 : ∀ x ∈ I, π x = x := fun x hx => by
    have := Submodule.projectionOnto_apply_left hc' ⟨x, hx⟩
    exact congrArg Subtype.val this
  have h2 : ∀ x ∈ I.killingCompl, π x = 0 := fun x hx => by
    have := Submodule.projectionOnto_apply_right hc' ⟨x, hx⟩
    exact congrArg Subtype.val this
  have hdec : ∀ x : g, ∃ a ∈ I, ∃ b ∈ I.killingCompl, a + b = x := fun x => by
    have : x ∈ I.toSubmodule ⊔ I.killingCompl.toSubmodule := by rw [hc'.sup_eq_top]; trivial
    exact Submodule.mem_sup.1 this
  have hπ : ∀ u x : g, π ⁅u, x⁆ = ⁅u, π x⁆ := fun u x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
    rw [lie_add, map_add, map_add, h1 _ (I.lie_mem ha), h2 _ (I.killingCompl.lie_mem hb),
      h1 a ha, h2 b hb, add_zero, add_zero]
  refine ⟨killingForm ℂ g ∘ₗ π, fun u x y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change killingForm ℂ g (π ⁅u, x⁆) y = - killingForm ℂ g (π x) ⁅u, y⁆
    rw [hπ, killing_inv]
  · rw [LinearMap.comp_apply, h1 x hx]
  · rw [LinearMap.comp_apply, h2 x hx]; simp

lemma inv_zero {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hB : Inv2 B)
    (h : ∀ I : LieIdeal ℂ g, IsAtom I → ∃ x ∈ I, killingForm ℂ g x x ≠ 0 ∧ B x x = 0) :
    B = 0 := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g
  let φ : Module.End ℂ g :=
    (LinearMap.BilinForm.toDual (killingForm ℂ g) hnd).symm.toLinearMap ∘ₗ B
  have hφ : ∀ x y, killingForm ℂ g (φ x) y = B x y := fun x y => by
    have := LinearEquiv.apply_symm_apply (LinearMap.BilinForm.toDual (killingForm ℂ g) hnd) (B x)
    have := LinearMap.congr_fun this y
    rwa [LinearMap.BilinForm.toDual_def] at this
  have hφc : ∀ u x : g, φ ⁅u, x⁆ = ⁅u, φ x⁆ := fun u x => by
    rw [← sub_eq_zero]
    refine killing_nd fun y => ?_
    rw [map_sub, LinearMap.sub_apply, hφ, killing_inv, hφ, hB, sub_self]
  let E : ℂ → LieIdeal ℂ g := fun c =>
    { LinearMap.ker (φ - c • (1 : Module.End ℂ g)) with
      lie_mem := by
        intro u x hx
        have hx : (φ - c • (1 : Module.End ℂ g)) x = 0 := hx
        change (φ - c • (1 : Module.End ℂ g)) ⁅u, x⁆ = 0
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hx ⊢
        rw [hφc, ← lie_smul, ← lie_sub, hx, lie_zero] }
  have hE : ∀ c x, x ∈ E c ↔ φ x = c • x := fun c x => by
    change (φ - c • (1 : Module.End ℂ g)) x = 0 ↔ _
    simp [sub_eq_zero]
  have key : ∀ I : LieIdeal ℂ g, IsAtom I → I ≤ E 0 := by
    intro I hI
    have hpres : ∀ x ∈ I, φ x ∈ I := by
      let J : LieIdeal ℂ g :=
        { I.toSubmodule.comap φ with
          lie_mem := by
            intro u x hx
            have hx : φ x ∈ I := hx
            change φ ⁅u, x⁆ ∈ I
            rw [hφc]; exact I.lie_mem hx }
      have : I ≤ J := by
        apply atom_ind hI
        intro x hx u
        change φ ⁅u, x⁆ ∈ I
        rw [← lie_skew, map_neg, hφc, lie_skew, ← neg_neg ⁅φ u, x⁆]
        rw [← lie_skew]
        simp only [neg_neg, lie_skew]; exact I.lie_mem hx
      exact this
    have hnt : Nontrivial I.toSubmodule := by
      rw [Submodule.nontrivial_iff_ne_bot]
      intro hb
      exact hI.1 ((LieSubmodule.toSubmodule_eq_bot I).1 hb)
    let φI : Module.End ℂ I.toSubmodule := φ.restrict hpres
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue φI
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv1 : φ (v : g) = c • (v : g) := by
      have := hv.apply_eq_smul
      exact congrArg Subtype.val this
    have hle : I ≤ E c := by
      rcases hI.le_iff.1 (inf_le_left : I ⊓ E c ≤ I) with h0 | h0
      · exfalso
        have : (v : g) ∈ I ⊓ E c := (LieSubmodule.mem_inf _ _ _).2 ⟨v.2, (hE c v).2 hv1⟩
        rw [h0, LieSubmodule.mem_bot] at this
        exact hv.2 (Subtype.ext this)
      · exact inf_eq_left.1 h0
    obtain ⟨x, hx, hne, h0⟩ := h I hI
    have h1 := (hE c x).1 (hle hx)
    rw [← hφ, h1, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    have : c = 0 := (mul_eq_zero.1 h0).resolve_right hne
    rwa [this] at hle
  have htop : (⊤ : LieIdeal ℂ g) ≤ E 0 := by
    rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℂ) (L := g)]
    exact sSup_le key
  ext x y
  have := (hE 0 x).1 (htop trivial)
  rw [← hφ, this, zero_smul]
  simp

theorem atoms_basis : ∃ (κ : {I : LieIdeal ℂ g // IsAtom I} → (g →ₗ[ℂ] g →ₗ[ℂ] ℂ))
    (h : {I : LieIdeal ℂ g // IsAtom I} → g), (∀ I, Inv2 (κ I)) ∧
    (∀ I, κ I (h I) (h I) = 1) ∧ (∀ I I', I ≠ I' → κ I (h I') (h I') = 0) ∧
    ∀ B, Inv2 B → (∀ I, B (h I) (h I) = 0) → B = 0 := by
  choose h hh hne using fun I : {I : LieIdeal ℂ g // IsAtom I} => atom_vec I.2
  choose κ hκ hκ1 hκ2 using fun I : {I : LieIdeal ℂ g // IsAtom I} => atom_form (I := I.1)
  refine ⟨fun I => (killingForm ℂ g (h I) (h I))⁻¹ • κ I, h, fun I => (hκ I).smul _,
    fun I => ?_, fun I I' hII => ?_, fun B hB h0 => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hκ1 I _ (hh I)]
    exact inv_mul_cancel₀ (hne I)
  · have : h I' ∈ I.1.killingCompl := by
      rw [LieIdeal.mem_killingCompl]
      intro y hy
      exact atoms_orth I.2 I'.2 (fun e => hII (Subtype.ext e)) (hh I') hy
    simp only [LinearMap.smul_apply, hκ2 I _ this, smul_zero]
  · exact inv_zero hB fun I hI => ⟨h ⟨I, hI⟩, hh ⟨I, hI⟩, hne ⟨I, hI⟩, h0 ⟨I, hI⟩⟩

lemma atoms_finite : Finite {I : LieIdeal ℂ g // IsAtom I} := by
  have : WellFoundedGT (LieIdeal ℂ g) := inferInstance
  exact (WellFoundedGT.finite_of_sSupIndep
    (LieAlgebra.IsSemisimple.sSupIndep_isAtom (R := ℂ) (L := g))).to_subtype

end Atoms
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module OMA.S_mo_219229

section Cochains

/-- trilinear map from a function -/
def mk3 {A B C W : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W] (f : A → B → C → W)
    (a1 : ∀ x x' y z, f (x + x') y z = f x y z + f x' y z)
    (s1 : ∀ (r : ℂ) x y z, f (r • x) y z = r • f x y z)
    (a2 : ∀ x y y' z, f x (y + y') z = f x y z + f x y' z)
    (s2 : ∀ (r : ℂ) x y z, f x (r • y) z = r • f x y z)
    (a3 : ∀ x y z z', f x y (z + z') = f x y z + f x y z')
    (s3 : ∀ (r : ℂ) x y z, f x y (r • z) = r • f x y z) : A →ₗ[ℂ] B →ₗ[ℂ] C →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun x y => { toFun := f x y, map_add' := a3 x y, map_smul' := fun r z => s3 r x y z })
    (fun x x' y => LinearMap.ext fun z => a1 x x' y z)
    (fun r x y => LinearMap.ext fun z => s1 r x y z)
    (fun x y y' => LinearMap.ext fun z => a2 x y y' z)
    (fun r x y => LinearMap.ext fun z => s2 r x y z)

variable {M : Type*} [LieRing M] [LieAlgebra ℂ M]

lemma upd3_0 (x y z w : M) : Function.update ![x, y, z] 0 w = ![w, y, z] := by
  ext i; fin_cases i <;> simp
lemma upd3_1 (x y z w : M) : Function.update ![x, y, z] 1 w = ![x, w, z] := by
  ext i; fin_cases i <;> simp
lemma upd3_2 (x y z w : M) : Function.update ![x, y, z] 2 w = ![x, y, w] := by
  ext i; fin_cases i <;> simp
lemma upd2_0 (x y w : M) : Function.update ![x, y] 0 w = ![w, y] := by
  ext i; fin_cases i <;> simp
lemma upd2_1 (x y w : M) : Function.update ![x, y] 1 w = ![x, w] := by
  ext i; fin_cases i <;> simp

/-- curried form of a 3-cochain -/
def cur3 (ω : Cochain M 3) : M →ₗ[ℂ] M →ₗ[ℂ] M →ₗ[ℂ] ℂ :=
  mk3 (fun x y z => ω ![x, y, z])
    (fun x x' y z => by simpa only [upd3_0] using ω.map_update_add ![x, y, z] 0 x x')
    (fun r x y z => by simpa only [upd3_0] using ω.map_update_smul ![x, y, z] 0 r x)
    (fun x y y' z => by simpa only [upd3_1] using ω.map_update_add ![x, y, z] 1 y y')
    (fun r x y z => by simpa only [upd3_1] using ω.map_update_smul ![x, y, z] 1 r y)
    (fun x y z z' => by simpa only [upd3_2] using ω.map_update_add ![x, y, z] 2 z z')
    (fun r x y z => by simpa only [upd3_2] using ω.map_update_smul ![x, y, z] 2 r z)

lemma cur3_apply (ω : Cochain M 3) (x y z : M) : cur3 ω x y z = ω ![x, y, z] := rfl

/-- curried form of a 2-cochain -/
def cur2 (β : Cochain M 2) : M →ₗ[ℂ] M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => β ![x, y])
    (fun x x' y => by simpa only [upd2_0] using β.map_update_add ![x, y] 0 x x')
    (fun r x y => by simpa only [upd2_0] using β.map_update_smul ![x, y] 0 r x)
    (fun x y y' => by simpa only [upd2_1] using β.map_update_add ![x, y] 1 y y')
    (fun r x y => by simpa only [upd2_1] using β.map_update_smul ![x, y] 1 r y)

lemma cur2_apply (β : Cochain M 2) (x y : M) : cur2 β x y = β ![x, y] := rfl

lemma cur2_self (β : Cochain M 2) (x : M) : cur2 β x x = 0 :=
  β.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

lemma cur3_a (ω : Cochain M 3) (x z : M) : cur3 ω x x z = 0 :=
  ω.map_eq_zero_of_eq ![x, x, z] (i := 0) (j := 1) rfl (by decide)
lemma cur3_b (ω : Cochain M 3) (x y : M) : cur3 ω x y y = 0 :=
  ω.map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)

lemma skew_of_alt {A : Type*} [AddCommGroup A] [Module ℂ A] {b : A →ₗ[ℂ] A →ₗ[ℂ] ℂ}
    (h : ∀ x, b x x = 0) (x y : A) : b x y = - b y x := by
  have := h (x + y)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at this
  linear_combination this

lemma cur3_s12 (ω : Cochain M 3) (x y z : M) : cur3 ω x y z = - cur3 ω y x z := by
  have := cur3_a ω (x + y) z
  simp only [map_add, LinearMap.add_apply, cur3_a, zero_add, add_zero] at this
  linear_combination this
lemma cur3_s23 (ω : Cochain M 3) (x y z : M) : cur3 ω x y z = - cur3 ω x z y :=
  skew_of_alt (b := cur3 ω x) (fun y => cur3_b ω x y) y z

/-- alternating 2-cochain from a bilinear form -/
def alt2 (b : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (h : ∀ x, b x x = 0) : Cochain M 2 where
  toFun v := b (v 0) (v 1)
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    change b (v 0) (v 1) = 0
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hne
      | (have e : v 0 = v 1 := hij; rw [e]; exact h _)
      | (have e : v 1 = v 0 := hij; rw [e]; exact h _)

lemma alt2_apply (b : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (h : ∀ x, b x x = 0) (x y : M) :
    alt2 b h ![x, y] = b x y := rfl

/-- alternating 3-cochain from a trilinear form -/
def alt3 (t : M →ₗ[ℂ] M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (h1 : ∀ x z, t x x z = 0) (h2 : ∀ x y, t x y y = 0) :
    Cochain M 3 where
  toFun v := t (v 0) (v 1) (v 2)
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    have h3 : ∀ x y, t x y x = 0 := fun x y => by
      have := h1 (x + y) x
      simp only [map_add, LinearMap.add_apply, h1, h2, zero_add, add_zero] at this
      exact this
    intro v i j hij hne
    change t (v 0) (v 1) (v 2) = 0
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hne
      | (have h : v 0 = v 1 := hij; rw [h]; exact h1 _ _)
      | (have h : v 1 = v 0 := hij; rw [h]; exact h1 _ _)
      | (have h : v 0 = v 2 := hij; rw [h]; exact h3 _ _)
      | (have h : v 2 = v 0 := hij; rw [h]; exact h3 _ _)
      | (have h : v 1 = v 2 := hij; rw [h]; exact h2 _ _)
      | (have h : v 2 = v 1 := hij; rw [h]; exact h2 _ _)

lemma alt3_apply (t : M →ₗ[ℂ] M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (h1 h2) (x y z : M) :
    alt3 t h1 h2 ![x, y, z] = t x y z := rfl

lemma mem_Z3 {ω : Cochain M 3} : ω ∈ Z3 M ↔ ∀ x y z w : M,
    - cur3 ω ⁅x, y⁆ z w + cur3 ω ⁅x, z⁆ y w - cur3 ω ⁅x, w⁆ y z
      - cur3 ω ⁅y, z⁆ x w + cur3 ω ⁅y, w⁆ x z - cur3 ω ⁅z, w⁆ x y = 0 := Iff.rfl

lemma mem_B3 {ω : Cochain M 3} (b : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (h : ∀ x, b x x = 0)
    (hω : ∀ x y z, cur3 ω x y z = - b ⁅x, y⁆ z + b ⁅x, z⁆ y - b ⁅y, z⁆ x) : ω ∈ B3 M :=
  ⟨alt2 b h, hω⟩

lemma of_mem_B3 {ω : Cochain M 3} (h : ω ∈ B3 M) : ∃ b : M →ₗ[ℂ] M →ₗ[ℂ] ℂ, (∀ x, b x x = 0) ∧
    ∀ x y z, cur3 ω x y z = - b ⁅x, y⁆ z + b ⁅x, z⁆ y - b ⁅y, z⁆ x := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨cur2 β, cur2_self β, hβ⟩

lemma B3_le_Z3 : B3 M ≤ Z3 M := by
  intro ω hω
  obtain ⟨b, hb, h⟩ := of_mem_B3 hω
  rw [mem_Z3]
  intro x y z w
  have sk := skew_of_alt hb
  have J : ∀ x y z w : M, b ⁅⁅x, y⁆, z⁆ w - b ⁅⁅x, z⁆, y⁆ w + b ⁅⁅y, z⁆, x⁆ w = 0 := by
    intro x y z w
    have : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
      rw [lie_lie x y z, ← lie_skew ⁅x, z⁆ y, ← lie_skew ⁅y, z⁆ x]; abel
    rw [← LinearMap.sub_apply, ← map_sub, ← LinearMap.add_apply, ← map_add, this]; simp
  simp only [h]
  linear_combination J x y z w - J x y w z + J x z w y - J y z w x
    + sk ⁅x, y⁆ ⁅z, w⁆ - sk ⁅x, z⁆ ⁅y, w⁆ + sk ⁅x, w⁆ ⁅y, z⁆

/-- the Lie algebra acts trivially on cohomology -/
lemma act_B3 {ω : Cochain M 3} (hω : ω ∈ Z3 M) (u : M) : ∃ ω' ∈ B3 M, ∀ x y z,
    cur3 ω' x y z = - cur3 ω ⁅u, x⁆ y z - cur3 ω x ⁅u, y⁆ z - cur3 ω x y ⁅u, z⁆ := by
  let t : M →ₗ[ℂ] M →ₗ[ℂ] M →ₗ[ℂ] ℂ :=
    mk3 (fun x y z : M => - cur3 ω ⁅u, x⁆ y z - cur3 ω x ⁅u, y⁆ z - cur3 ω x y ⁅u, z⁆)
      (by intros; simp only [lie_add, map_add, LinearMap.add_apply]; ring)
      (by intros; simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (by intros; simp only [lie_add, map_add, LinearMap.add_apply]; ring)
      (by intros; simp only [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (by intros; simp only [lie_add, map_add]; ring)
      (by intros; simp only [lie_smul, map_smul, smul_eq_mul]; ring)
  have ht : ∀ x y z, t x y z =
    - cur3 ω ⁅u, x⁆ y z - cur3 ω x ⁅u, y⁆ z - cur3 ω x y ⁅u, z⁆ := fun _ _ _ => rfl
  let ω' : Cochain M 3 := alt3 t
    (fun x z => by rw [ht, cur3_a, cur3_s12 ω x ⁅u, x⁆]; ring)
    (fun x y => by rw [ht, cur3_b, cur3_s23 ω x y ⁅u, y⁆]; ring)
  refine ⟨ω', mem_B3 (cur3 ω u) (cur3_b ω u) fun x y z => ?_, fun x y z => rfl⟩
  change t x y z = _
  rw [ht]
  have h := (mem_Z3.1 hω) u x y z
  rw [cur3_s12 ω u ⁅x, y⁆, cur3_s12 ω u ⁅x, z⁆, cur3_s12 ω u ⁅y, z⁆]
  rw [cur3_s12 ω x ⁅u, y⁆, cur3_s23 ω x y ⁅u, z⁆, cur3_s12 ω x ⁅u, z⁆]
  linear_combination h

/-- the cocycle of an invariant symmetric form -/
lemma cartan_cocycle (b : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (hs : ∀ x y, b x y = b y x)
    (hi : ∀ u x y : M, b ⁅u, x⁆ y = - b x ⁅u, y⁆) :
    ∃ ω ∈ Z3 M, ∀ x y z, cur3 ω x y z = b x ⁅y, z⁆ := by
  let t : M →ₗ[ℂ] M →ₗ[ℂ] M →ₗ[ℂ] ℂ := mk3 (fun x y z : M => b x ⁅y, z⁆)
      (by intros; simp only [map_add, LinearMap.add_apply])
      (by intros; simp only [map_smul, LinearMap.smul_apply])
      (by intros; simp only [add_lie, map_add])
      (by intros; simp only [smul_lie, map_smul])
      (by intros; simp only [lie_add, map_add])
      (by intros; simp only [lie_smul, map_smul])
  have h1 : ∀ x z, t x x z = 0 := fun x z => by
    change b x ⁅x, z⁆ = 0
    have := hi x x z
    rw [lie_self, map_zero, LinearMap.zero_apply] at this
    linear_combination this
  refine ⟨alt3 t h1 (fun x y => by change b x ⁅y, y⁆ = 0; simp), ?_, fun _ _ _ => rfl⟩
  rw [mem_Z3]
  intro x y z w
  change - b ⁅x, y⁆ ⁅z, w⁆ + b ⁅x, z⁆ ⁅y, w⁆ - b ⁅x, w⁆ ⁅y, z⁆
      - b ⁅y, z⁆ ⁅x, w⁆ + b ⁅y, w⁆ ⁅x, z⁆ - b ⁅z, w⁆ ⁅x, y⁆ = 0
  have hb : ∀ x y z : M, b ⁅x, y⁆ z = b x ⁅y, z⁆ := fun x y z => by
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, hi, neg_neg]
  have hj : b ⁅x, y⁆ ⁅z, w⁆ - b ⁅x, z⁆ ⁅y, w⁆ + b ⁅x, w⁆ ⁅y, z⁆ = 0 := by
    rw [hb, hb, hb, ← map_sub, ← map_add]
    have : ⁅y, ⁅z, w⁆⁆ - ⁅z, ⁅y, w⁆⁆ + ⁅w, ⁅y, z⁆⁆ = 0 := by
      rw [leibniz_lie y z w, ← lie_skew w ⁅y, z⁆]; abel
    rw [this, map_zero]
  rw [hs ⁅y, z⁆, hs ⁅y, w⁆, hs ⁅z, w⁆]
  linear_combination -2 * hj

variable {K : Type} [Field K] [Algebra ℂ K]
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- restriction of a 3-cochain to coefficients -/
noncomputable def res (ω : Cochain (K ⊗[ℂ] g) 3) (a b c : K) : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
  mk3 (fun x y z => cur3 ω (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z))
      (by intros; simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
      (by intros; simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply])
      (by intros; simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
      (by intros; simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply])
      (by intros; simp only [TensorProduct.tmul_add, map_add])
      (by intros; simp only [TensorProduct.tmul_smul, map_smul])

lemma res_apply (ω : Cochain (K ⊗[ℂ] g) 3) (a b c : K) (x y z : g) :
    res ω a b c x y z = cur3 ω (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) := rfl

lemma cur3_add (ω ω' : Cochain M 3) (x y z : M) :
    cur3 (ω + ω') x y z = cur3 ω x y z + cur3 ω' x y z := rfl
lemma cur3_sub (ω ω' : Cochain M 3) (x y z : M) :
    cur3 (ω - ω') x y z = cur3 ω x y z - cur3 ω' x y z := rfl
lemma cur3_smul (r : ℂ) (ω : Cochain M 3) (x y z : M) :
    cur3 (r • ω) x y z = r * cur3 ω x y z := rfl

lemma act3 (u : g) (T : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (x y z : g) :
    LieModule.toEnd ℂ g (g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) u T x y z =
      - T ⁅u, x⁆ y z - T x ⁅u, y⁆ z - T x y ⁅u, z⁆ := by
  simp only [LieModule.toEnd_apply_apply, LieHom.lie_apply, Module.Dual.lie_apply,
    LinearMap.sub_apply]
  ring

lemma act2 (u : g) (T : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (x y : g) :
    LieModule.toEnd ℂ g (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) u T x y = - T ⁅u, x⁆ y - T x ⁅u, y⁆ := by
  simp only [LieModule.toEnd_apply_apply, LieHom.lie_apply, Module.Dual.lie_apply,
    LinearMap.sub_apply]
  ring

variable [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]

/-- every class has an invariant representative -/
theorem make_inv {ω : Cochain (K ⊗[ℂ] g) 3} (hω : ω ∈ Z3 (K ⊗[ℂ] g)) :
    ∃ ω' ∈ B3 (K ⊗[ℂ] g), ∀ a b c, Inv3 (res (ω - ω') a b c) := by
  let S : Module.End ℂ (g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) → Prop := fun P =>
    ∀ ω ∈ Z3 (K ⊗[ℂ] g), ∃ ω' ∈ B3 (K ⊗[ℂ] g), ∀ a b c, res ω' a b c = P (res ω a b c)
  have s1 : ∀ P Q, S P → S Q → S (P + Q) := by
    intro P Q hP hQ ω hω
    obtain ⟨ω₁, h1, h1'⟩ := hP ω hω
    obtain ⟨ω₂, h2, h2'⟩ := hQ ω hω
    refine ⟨ω₁ + ω₂, (B3 _).add_mem h1 h2, fun a b c => ?_⟩
    rw [LinearMap.add_apply, ← h1', ← h2']; rfl
  have s2 : ∀ (r : ℂ) P, S P → S (r • P) := by
    intro r P hP ω hω
    obtain ⟨ω₁, h1, h1'⟩ := hP ω hω
    refine ⟨r • ω₁, (B3 _).smul_mem r h1, fun a b c => ?_⟩
    rw [LinearMap.smul_apply, ← h1']; rfl
  have s3 : ∀ P Q, S P → S Q → S (P * Q) := by
    intro P Q hP hQ ω hω
    obtain ⟨ω₂, h2, h2'⟩ := hQ ω hω
    obtain ⟨ω₁, h1, h1'⟩ := hP ω₂ (B3_le_Z3 h2)
    refine ⟨ω₁, h1, fun a b c => ?_⟩
    rw [Module.End.mul_apply, ← h2', h1']
  have s4 : ∀ u : g, S (LieModule.toEnd ℂ g (g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) u) := by
    intro u ω hω
    obtain ⟨ω', h1, h2⟩ := act_B3 hω ((1 : K) ⊗ₜ[ℂ] u)
    refine ⟨ω', h1, fun a b c => ?_⟩
    ext x y z
    rw [act3, res_apply, h2]
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  obtain ⟨P, hP, hPi⟩ := weyl (g := g) (V := g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) S s1 s2 s3 s4
  obtain ⟨ω', h1, h2⟩ := hP ω hω
  refine ⟨ω', h1, fun a b c u x y z => ?_⟩
  have h3 := hPi (res ω a b c) u
  have h4 := act3 u (res ω a b c - P (res ω a b c)) x y z
  rw [LieModule.toEnd_apply_apply, h3] at h4
  have h5 : res (ω - ω') a b c = res ω a b c - P (res ω a b c) := by rw [← h2]; rfl
  rw [h5]
  simp only [LinearMap.zero_apply] at h4
  linear_combination h4

/-- an invariant form whose cocycle bounds on `g` vanishes -/
theorem form_zero {B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (hB : Inv2 B) (b : g →ₗ[ℂ] g →ₗ[ℂ] ℂ)
    (hb : ∀ x, b x x = 0)
    (h : ∀ x y z, B x ⁅y, z⁆ = - b ⁅x, y⁆ z + b ⁅x, z⁆ y - b ⁅y, z⁆ x) : B = 0 := by
  let dd : (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) → g → g → g → ℂ :=
    fun (b : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (x y z : g) =>
    - b ⁅x, y⁆ z + b ⁅x, z⁆ y - b ⁅y, z⁆ x
  have hdd : ∀ (b : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (x y z : g), dd b x y z = - b ⁅x, y⁆ z + b ⁅x, z⁆ y - b ⁅y, z⁆ x :=
    fun _ _ _ _ => rfl
  let Q : (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) → Prop := fun b => (∀ x, b x x = 0) ∧
    ∀ u x y z : g, dd b ⁅u, x⁆ y z + dd b x ⁅u, y⁆ z + dd b x y ⁅u, z⁆ = 0
  let S : Module.End ℂ (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) → Prop := fun P =>
    ∀ b, Q b → (∀ x, P b x x = 0) ∧ ∀ x y z, dd (P b) x y z = 0
  have s1 : ∀ P R, S P → S R → S (P + R) := by
    intro P R hP hR b hb
    obtain ⟨p1, p2⟩ := hP b hb
    obtain ⟨r1, r2⟩ := hR b hb
    refine ⟨fun x => by simp [p1, r1], fun x y z => ?_⟩
    have h1 := p2 x y z
    have h2 := r2 x y z
    simp only [hdd, LinearMap.add_apply] at h1 h2 ⊢
    linear_combination h1 + h2
  have s2 : ∀ (r : ℂ) P, S P → S (r • P) := by
    intro r P hP b hb
    obtain ⟨p1, p2⟩ := hP b hb
    refine ⟨fun x => by simp [p1], fun x y z => ?_⟩
    have h1 := p2 x y z
    simp only [hdd, LinearMap.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination r * h1
  have s3 : ∀ P R, S P → S R → S (P * R) := by
    intro P R hP hR b hb
    obtain ⟨r1, r2⟩ := hR b hb
    exact hP (R b) ⟨r1, fun u x y z => by rw [r2, r2, r2]; ring⟩
  have s4 : ∀ u : g, S (LieModule.toEnd ℂ g (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) u) := by
    intro u b hb
    obtain ⟨b1, b2⟩ := hb
    have sk := skew_of_alt b1
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [act2, sk x ⁅u, x⁆]; ring
    · have h1 := b2 u x y z
      simp only [hdd] at h1 ⊢
      rw [act2, act2, act2, leibniz_lie u x y, leibniz_lie u x z, leibniz_lie u y z]
      simp only [map_add, LinearMap.add_apply]
      linear_combination -h1
  obtain ⟨P, hP, hPi⟩ := weyl S s1 s2 s3 s4
  have hQ : Q b := by
    refine ⟨hb, fun u x y z => ?_⟩
    simp only [hdd]
    rw [← h, ← h, ← h, hB, leibniz_lie, map_add]
    ring
  obtain ⟨h1, h2⟩ := hP b hQ
  have h3 : Inv2 (b - P b) := fun u x y => by
    have h4 := act2 u (b - P b) x y
    rw [LieModule.toEnd_apply_apply, hPi] at h4
    simp only [LinearMap.zero_apply] at h4
    linear_combination h4
  have h5 : ∀ x y, b x y = P b x y := fun x y => by
    have e1 := h3.symm x y
    have e2 := skew_of_alt hb x y
    have e3 := skew_of_alt h1 x y
    simp only [LinearMap.sub_apply] at e1
    linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 - (1 / 2 : ℂ) * e3
  ext x w
  have : B x = 0 := by
    apply perfect_ext
    intro y z
    have := h2 x y z
    rw [hdd, ← h5, ← h5, ← h5, ← h] at this
    simpa using this
  rw [this]; rfl

end Cochains
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module OMA.S_mo_219229

section Assembly
variable {K : Type} [Field K] [Algebra ℂ K]
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

lemma ind1 {E : K ⊗[ℂ] g → ℂ} (h : ∀ x x', E (x + x') = E x + E x')
    (hp : ∀ a x, E (a ⊗ₜ x) = 0) (x : K ⊗[ℂ] g) : E x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => have := h 0 0; rw [add_zero] at this; linear_combination -this
  | tmul a x => exact hp a x
  | add x y hx hy => rw [h, hx, hy, add_zero]

/-- a bilinear form on `K ⊗ g` from forms on the factors -/
noncomputable def mkB (G : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (κ : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) :
    (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] ℂ :=
  (TensorProduct.map₂ G κ).compr₂ (LinearMap.mul' ℂ ℂ)

lemma mkB_tmul (G : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (κ : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (a b : K) (x y : g) :
    mkB G κ (a ⊗ₜ x) (b ⊗ₜ y) = G a b * κ x y := by
  simp [mkB]

/-- a trilinear form on `K ⊗ g` from forms on the factors -/
noncomputable def mkT (G : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) :
    (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] ℂ :=
  (TensorProduct.map₂ G P).compr₂ (TensorProduct.dualDistrib ℂ K g)

lemma mkT_tmul (G : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ)
    (a b c : K) (x y z : g) :
    mkT G P (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) = G a b c * P x y z := by
  simp [mkT]

lemma bil_ext {b b' : (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] ℂ}
    (h : ∀ (a c : K) (x y : g), b (a ⊗ₜ x) (c ⊗ₜ y) = b' (a ⊗ₜ x) (c ⊗ₜ y)) (X Y) :
    b X Y = b' X Y := by
  rw [← sub_eq_zero]
  refine ind1 (E := fun X => b X Y - b' X Y) (fun X X' => by simp; ring) (fun a x => ?_) X
  refine ind1 (E := fun Y => b (a ⊗ₜ x) Y - b' (a ⊗ₜ x) Y) (fun X X' => by simp; ring)
    (fun c y => ?_) Y
  rw [h, sub_self]

lemma alt_of_pure {b : (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] ℂ}
    (h : ∀ (a c : K) (x y : g), b (a ⊗ₜ x) (c ⊗ₜ y) = - b (c ⊗ₜ y) (a ⊗ₜ x)) (X) :
    b X X = 0 := by
  have := bil_ext (b := b) (b' := - b.flip) (fun a c x y => by simpa using h a c x y) X X
  simp only [LinearMap.neg_apply, LinearMap.flip_apply] at this
  linear_combination (1 / 2 : ℂ) * this

lemma ind3 {E : K ⊗[ℂ] g → K ⊗[ℂ] g → K ⊗[ℂ] g → ℂ}
    (h1 : ∀ x x' y z, E (x + x') y z = E x y z + E x' y z)
    (h2 : ∀ x y y' z, E x (y + y') z = E x y z + E x y' z)
    (h3 : ∀ x y z z', E x y (z + z') = E x y z + E x y z')
    (hp : ∀ a x b y c z, E (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) = 0) (X Y Z) : E X Y Z = 0 :=
  ind1 (E := fun X => E X Y Z) (fun _ _ => h1 _ _ _ _) (fun a x =>
    ind1 (E := fun Y => E (a ⊗ₜ x) Y Z) (fun _ _ => h2 _ _ _ _) (fun b y =>
      ind1 (E := fun Z => E (a ⊗ₜ x) (b ⊗ₜ y) Z) (fun _ _ => h3 _ _ _ _) (fun c z =>
        hp a x b y c z) Z) Y) X

lemma ind4 {E : K ⊗[ℂ] g → K ⊗[ℂ] g → K ⊗[ℂ] g → K ⊗[ℂ] g → ℂ}
    (h1 : ∀ x x' y z w, E (x + x') y z w = E x y z w + E x' y z w)
    (h2 : ∀ x y y' z w, E x (y + y') z w = E x y z w + E x y' z w)
    (h3 : ∀ x y z z' w, E x y (z + z') w = E x y z w + E x y z' w)
    (h4 : ∀ x y z w w', E x y z (w + w') = E x y z w + E x y z w')
    (hp : ∀ a x b y c z d w, E (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) (d ⊗ₜ w) = 0) (X Y Z W) :
    E X Y Z W = 0 :=
  ind1 (E := fun X => E X Y Z W) (fun _ _ => h1 _ _ _ _ _) (fun a x =>
    ind3 (E := fun Y Z W => E (a ⊗ₜ x) Y Z W) (fun _ _ _ _ => h2 _ _ _ _ _)
      (fun _ _ _ _ => h3 _ _ _ _ _) (fun _ _ _ _ => h4 _ _ _ _ _)
      (fun b y c z d w => hp a x b y c z d w) Y Z W) X

lemma coch_ext {M : Type*} [LieRing M] [LieAlgebra ℂ M] {ω ω' : Cochain M 3}
    (h : ∀ x y z, cur3 ω x y z = cur3 ω' x y z) : ω = ω' := by
  apply AlternatingMap.ext
  intro v
  have e : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [e]
  exact h _ _ _

lemma coch_ext_pure {ω ω' : Cochain (K ⊗[ℂ] g) 3}
    (h : ∀ (a b c : K) (x y z : g), cur3 ω (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) =
      cur3 ω' (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z)) : ω = ω' := by
  apply coch_ext
  intro X Y Z
  rw [← sub_eq_zero]
  exact ind3 (E := fun X Y Z => cur3 ω X Y Z - cur3 ω' X Y Z)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_add]; ring)
    (fun a x b y c z => by rw [h, sub_self]) X Y Z

lemma sum_cur3 {M : Type*} [LieRing M] [LieAlgebra ℂ M] {ι : Type*} (s : Finset ι)
    (f : ι → Cochain M 3) (x y z : M) :
    cur3 (∑ i ∈ s, f i) x y z = ∑ i ∈ s, cur3 (f i) x y z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cur3_add, ih]

section Simple
variable [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]

lemma form_ext {B C : g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : ∀ x y z : g, B x ⁅y, z⁆ = C x ⁅y, z⁆) : B = C := by
  ext x w
  exact LinearMap.congr_fun (perfect_ext (f₁ := B x) (f₂ := C x) (h x)) w

lemma bOf_congr {T T' : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h : T = T') : bOf T = bOf T' := by rw [h]

/-- structure of invariant cocycles -/
theorem inv_cocycle (hc : ∀ P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ, (∀ x y z, P x y z = P y x z) →
    (∀ x y z, P x y z = P x z y) → Inv3 P → P = 0)
    {ω : Cochain (K ⊗[ℂ] g) 3} (hω : ω ∈ Z3 (K ⊗[ℂ] g)) (hinv : ∀ a b c, Inv3 (res ω a b c)) :
    ∃ F : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] (g →ₗ[ℂ] g →ₗ[ℂ] ℂ), (∀ a b c, Inv2 (F a b c)) ∧
      (∀ a b c x y z, cur3 ω (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) = F a b c x ⁅y, z⁆) ∧
      (∀ a b c, F a b c = F b a c) ∧ (∀ a b c, F a b c = F a c b) ∧
      ∀ a b c d, F (a * b) c d + F (c * d) a b = F (b * c) a d + F (d * a) b c := by
  let F : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) := mk3 (fun a b c => bOf (res ω a b c))
    (by intros; ext; simp only [bOf_apply, res_apply, TensorProduct.add_tmul, map_add,
          LinearMap.add_apply, Finset.sum_add_distrib]; ring)
    (by intros; ext; simp only [bOf_apply, res_apply, ← TensorProduct.smul_tmul', map_smul,
          LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)
    (by intros; ext; simp only [bOf_apply, res_apply, TensorProduct.add_tmul, map_add,
          LinearMap.add_apply, Finset.sum_add_distrib]; ring)
    (by intros; ext; simp only [bOf_apply, res_apply, ← TensorProduct.smul_tmul', map_smul,
          LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)
    (by intros; ext; simp only [bOf_apply, res_apply, TensorProduct.add_tmul, map_add,
          LinearMap.add_apply, Finset.sum_add_distrib]; ring)
    (by intros; ext; simp only [bOf_apply, res_apply, ← TensorProduct.smul_tmul', map_smul,
          LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)
  have ha : ∀ a b c x y z, res ω a b c x y z = - res ω a b c x z y := fun a b c =>
    tri_alt hc (hinv a b c)
  have hF : ∀ a b c, Inv2 (F a b c) := fun a b c => bOf_inv (hinv a b c) (ha a b c)
  have hT : ∀ a b c x y z, cur3 ω (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) = F a b c x ⁅y, z⁆ :=
    fun a b c x y z => tri_eq (hinv a b c) (ha a b c) x y z
  refine ⟨F, hF, hT, fun a b c => form_ext fun x y z => ?_, fun a b c => form_ext fun x y z => ?_,
    fun a b c d => ?_⟩
  · rw [← hT, cur3_s12, hT, ← (hF b a c).brk, ← LinearMap.neg_apply, ← map_neg, lie_skew,
      (hF b a c).brk]
  · rw [← hT, cur3_s23, hT, ← lie_skew z y, map_neg, neg_neg]
  · have h := jac_forms ((hF (a * b) c d).add (hF (c * d) a b))
      ((hF (a * c) b d).add (hF (b * d) a c)) ((hF (b * c) a d).add (hF (d * a) b c)) (by
        intro x y z w
        have h1 := (mem_Z3.1 hω) (a ⊗ₜ x) (b ⊗ₜ y) (c ⊗ₜ z) (d ⊗ₜ w)
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, hT] at h1
        simp only [LinearMap.add_apply]
        rw [(hF (c * d) a b).symm ⁅x, y⁆, (hF (b * d) a c).symm ⁅x, z⁆,
          (hF (b * c) a d).symm ⁅x, w⁆, mul_comm d a]
        linear_combination -h1)
    exact h

theorem rank_simple (hc : ∀ P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ, (∀ x y z, P x y z = P y x z) →
    (∀ x y z, P x y z = P x z y) → Inv3 P → P = 0) :
    Module.rank ℂ (H3 (K ⊗[ℂ] g)) = Cardinal.mk {I : LieIdeal ℂ g // IsAtom I} ∧
    Nonempty (H3 (K ⊗[ℂ] g) ≃ₗ[ℂ] ({I : LieIdeal ℂ g // IsAtom I} → ℂ)) := by
  classical
  have hfin := atoms_finite (g := g)
  have := Fintype.ofFinite {I : LieIdeal ℂ g // IsAtom I}
  obtain ⟨κ, h, hκ, hκ1, hκ0, hB0⟩ := atoms_basis (g := g)
  have hexp : ∀ B, Inv2 B → B = ∑ I, B (h I) (h I) • κ I := by
    intro B hB
    rw [← sub_eq_zero]
    apply hB0
    · have : Inv2 (∑ I, B (h I) (h I) • κ I) := by
        intro u x y
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, hκ _ u x y, smul_neg,
          Finset.sum_neg_distrib]
      exact hB.sub this
    · intro I
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single I (fun J _ hJ => by rw [hκ0 J I hJ, mul_zero])
        (fun hI => absurd (Finset.mem_univ I) hI), hκ1, mul_one, sub_self]
  obtain ⟨ε, hε⟩ : ∃ ε : K →ₗ[ℂ] ℂ, ε 1 = 1 := by
    obtain ⟨ε, hε⟩ := (Algebra.linearMap ℂ K).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap ℂ K).injective)
    refine ⟨ε, ?_⟩
    have := LinearMap.congr_fun hε 1
    simpa using this
  let e2 : K →ₗ[ℂ] K →ₗ[ℂ] ℂ := (LinearMap.mul ℂ K).compr₂ ε
  have he2 : ∀ a b, e2 a b = ε (a * b) := fun _ _ => rfl
  have hω : ∀ I, ∃ ω ∈ Z3 (K ⊗[ℂ] g), ∀ x y z, cur3 ω x y z = mkB e2 (κ I) x ⁅y, z⁆ := by
    intro I
    apply cartan_cocycle
    · exact fun X Y => bil_ext (b := mkB e2 (κ I)) (b' := (mkB e2 (κ I)).flip)
        (fun a c x y => by
          rw [LinearMap.flip_apply, mkB_tmul, mkB_tmul, he2, he2, mul_comm a c,
            (hκ I).symm x y]) X Y
    · intro U X Y
      rw [← sub_eq_zero]
      refine ind3 (E := fun U X Y => mkB e2 (κ I) ⁅U, X⁆ Y - - mkB e2 (κ I) X ⁅U, Y⁆)
        (by intros; simp only [add_lie, map_add, LinearMap.add_apply]; ring)
        (by intros; simp only [lie_add, map_add, LinearMap.add_apply]; ring)
        (by intros; simp only [lie_add, map_add]; ring) ?_ U X Y
      intro a u b x c y
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, mkB_tmul, he2]
      rw [hκ I u x y, mul_assoc, mul_left_comm b a c]
      ring
  choose ω hωZ hωe using hω
  let Θ : ({I : LieIdeal ℂ g // IsAtom I} → ℂ) →ₗ[ℂ] Z3 (K ⊗[ℂ] g) :=
    Fintype.linearCombination ℂ (fun I => (⟨ω I, hωZ I⟩ : Z3 (K ⊗[ℂ] g)))
  have hΘ : ∀ c, ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3) = ∑ I, c I • ω I := fun c => by
    simp [Θ, Fintype.linearCombination_apply]
  have hΘ3 : ∀ c a b d x y z, cur3 ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3)
      (a ⊗ₜ x) (b ⊗ₜ y) (d ⊗ₜ z) = ∑ I, c I * (ε (a * (b * d)) * κ I x ⁅y, z⁆) := by
    intro c a b d x y z
    rw [hΘ, sum_cur3]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [cur3_smul, hωe, LieAlgebra.ExtendScalars.bracket_tmul, mkB_tmul, he2]
  let Ψ : ({I : LieIdeal ℂ g // IsAtom I} → ℂ) →ₗ[ℂ] H3 (K ⊗[ℂ] g) :=
    ((B3 (K ⊗[ℂ] g)).comap (Z3 (K ⊗[ℂ] g)).subtype).mkQ ∘ₗ Θ
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    have h1 : ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3) ∈ B3 (K ⊗[ℂ] g) := by
      have : Θ c ∈ (B3 (K ⊗[ℂ] g)).comap (Z3 (K ⊗[ℂ] g)).subtype :=
        (Submodule.Quotient.mk_eq_zero _).1 hc0
      exact this
    obtain ⟨b, hb, hbe⟩ := of_mem_B3 h1
    let b' : g →ₗ[ℂ] g →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y => b ((1 : K) ⊗ₜ x) ((1 : K) ⊗ₜ y))
      (by intros; simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply])
      (by intros; simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply])
      (by intros; simp only [TensorProduct.tmul_add, map_add])
      (by intros; simp only [TensorProduct.tmul_smul, map_smul])
    have hinvB : Inv2 (∑ I, c I • κ I) := by
      intro u x y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hκ _ u x y, smul_neg,
        Finset.sum_neg_distrib]
    have h2 := form_zero hinvB b' (fun x => hb _) (fun x y z => by
      have := hbe ((1 : K) ⊗ₜ x) ((1 : K) ⊗ₜ y) ((1 : K) ⊗ₜ z)
      rw [hΘ3] at this
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, hε, one_mul] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact this)
    ext I
    have h3 := LinearMap.congr_fun (LinearMap.congr_fun h2 (h I)) (h I)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    rw [Finset.sum_eq_single I (fun J _ hJ => by rw [hκ0 J I hJ, mul_zero])
      (fun hI => absurd (Finset.mem_univ I) hI), hκ1, mul_one] at h3
    simpa using h3
  have hsurj : Function.Surjective Ψ := by
    intro q
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨w', hw', hinv⟩ := make_inv hw
    obtain ⟨F, hF, hFe, h12, h23, hR⟩ := inv_cocycle hc
      ((Z3 _).sub_mem hw (B3_le_Z3 hw')) hinv
    let ev : {I : LieIdeal ℂ g // IsAtom I} → (g →ₗ[ℂ] g →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := fun I =>
      { toFun := fun B => B (h I) (h I), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev : ∀ I B, ev I B = B (h I) (h I) := fun _ _ => rfl
    let c : {I : LieIdeal ℂ g // IsAtom I} → ℂ := fun I => ev I (F 1 1 1)
    let Fc : {I : LieIdeal ℂ g // IsAtom I} → SymCoc K ℂ := fun I =>
      { F := mk3 (fun x y z => ev I (F x y z) - c I * ε (x * y * z))
          (by intros; simp only [map_add, LinearMap.add_apply, add_mul]; ring)
          (by intros; simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_eq_mul]; ring)
          (by intros; simp only [map_add, LinearMap.add_apply, add_mul, mul_add]; ring)
          (by intros; simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
                smul_eq_mul]; ring)
          (by intros; simp only [map_add, mul_add]; ring)
          (by intros; simp only [map_smul, mul_smul_comm, smul_eq_mul]; ring)
        h12 := fun x y z => by
          change ev I (F x y z) - c I * ε (x * y * z) = ev I (F y x z) - c I * ε (y * x * z)
          rw [h12, mul_comm x y]
        h23 := fun x y z => by
          change ev I (F x y z) - c I * ε (x * y * z) = ev I (F x z y) - c I * ε (x * z * y)
          rw [h23, mul_right_comm]
        hR := fun x y z t => by
          change ev I (F (x * y) z t) - c I * ε (x * y * z * t) +
            (ev I (F (z * t) x y) - c I * ε (z * t * x * y)) =
            ev I (F (y * z) x t) - c I * ε (y * z * x * t) +
            (ev I (F (t * x) y z) - c I * ε (t * x * y * z))
          have e := congrArg (ev I) (hR x y z t)
          rw [map_add, map_add] at e
          rw [show z * t * x * y = x * y * z * t by ring, show y * z * x * t = x * y * z * t by ring,
            show t * x * y * z = x * y * z * t by ring]
          linear_combination e }
    have hFc : ∀ I x y z, (Fc I).F x y z = ev I (F x y z) - c I * ε (x * y * z) :=
      fun _ _ _ _ => rfl
    have hcyc := fun I => cyc (Fc I) (by rw [hFc, one_mul, one_mul, hε, mul_one, sub_self])
    choose G hG1 hG2 using hcyc
    refine ⟨c, ?_⟩
    have key : w - w' - ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3) ∈ B3 (K ⊗[ℂ] g) := by
      let β : (K ⊗[ℂ] g) →ₗ[ℂ] (K ⊗[ℂ] g) →ₗ[ℂ] ℂ := - ∑ I, mkB (G I) (κ I)
      have hβ : ∀ a b x y, β (a ⊗ₜ x) (b ⊗ₜ y) = - ∑ I, G I a b * κ I x y := by
        intro a b x y
        simp only [β, LinearMap.neg_apply, LinearMap.sum_apply, mkB_tmul]
      refine mem_B3 β (alt_of_pure fun a b x y => ?_) fun X Y Z => ?_
      · rw [hβ, hβ, neg_inj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [hG1 I a b, (hκ I).symm x y]; ring
      · rw [← sub_eq_zero]
        refine ind3 (E := fun X Y Z =>
          cur3 (w - w' - ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3)) X Y Z -
            (- β ⁅X, Y⁆ Z + β ⁅X, Z⁆ Y - β ⁅Y, Z⁆ X))
          (by intros; simp only [add_lie, map_add, LinearMap.add_apply]; ring)
          (by intros; simp only [add_lie, lie_add, map_add, LinearMap.add_apply]; ring)
          (by intros; simp only [lie_add, map_add, LinearMap.add_apply]; ring) ?_ X Y Z
        intro a x b y d z
        rw [cur3_sub, hFe, hΘ3]
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, hβ]
        have e1 : F a b d x ⁅y, z⁆ = ∑ I, ev I (F a b d) * κ I x ⁅y, z⁆ := by
          conv_lhs => rw [hexp _ (hF a b d)]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hev]
        rw [e1, neg_neg, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, sub_neg_eq_add, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun I _ => ?_
        have e2 := hG2 I a b d
        rw [hFc] at e2
        have k1 : κ I ⁅x, y⁆ z = κ I x ⁅y, z⁆ := (hκ I).brk x y z
        have k2 : κ I ⁅x, z⁆ y = - κ I x ⁅y, z⁆ := by
          rw [(hκ I).brk x z y, ← lie_skew z y, map_neg]
        have k3 : κ I ⁅y, z⁆ x = κ I x ⁅y, z⁆ := (hκ I).symm _ _
        rw [k1, k2, k3, mul_comm a d, ← mul_assoc a b d]
        linear_combination (κ I x ⁅y, z⁆) * e2
    rw [← sub_eq_zero, LinearMap.comp_apply, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change ((Θ c : Z3 (K ⊗[ℂ] g)) : Cochain (K ⊗[ℂ] g) 3) - w ∈ B3 (K ⊗[ℂ] g)
    have := (B3 (K ⊗[ℂ] g)).neg_mem ((B3 _).add_mem key hw')
    convert this using 1
    abel
  have e := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  refine ⟨?_, ⟨e.symm⟩⟩
  rw [← e.rank_eq, rank_fun', Cardinal.mk_fintype]

end Simple
end Assembly
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module OMA.S_mo_219229

section Triple
open Cardinal

lemma raw1 (c : LaurentSeries ℂ) (F : LaurentSeries (LaurentSeries ℂ)) (n : ℤ) :
    (HahnSeries.C c * F).coeff n = c * F.coeff n := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

lemma raw2 (c : LaurentSeries ℂ) :
    (HahnSeries.C c : LaurentSeries (LaurentSeries ℂ)).coeff 0 = c := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same]

lemma raw4 (φ : ℚ →+* LaurentSeries ℂ) (f : PowerSeries ℚ) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ (LaurentSeries ℂ) (PowerSeries.map φ f)).coeff (n : ℤ) =
      φ (PowerSeries.coeff n f) := by
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]

/-- `ℂ((t))` -/
def LS : Type := LaurentSeries ℂ

noncomputable instance : Field LS := inferInstanceAs (Field (LaurentSeries ℂ))
noncomputable instance : Algebra ℂ LS := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))

/-- constants -/
noncomputable def cst : LS →+* DoubleLaurent :=
  (HahnSeries.C : LaurentSeries ℂ →+* LaurentSeries (LaurentSeries ℂ))

noncomputable instance : Algebra LS DoubleLaurent := cst.toAlgebra
instance : CharZero LS := charZero_of_injective_algebraMap (algebraMap ℂ LS).injective

/-- coefficient functional -/
noncomputable def cf (n : ℤ) : DoubleLaurent →ₗ[LS] LS where
  toFun F := HahnSeries.coeff (F : LaurentSeries (LaurentSeries ℂ)) n
  map_add' _ _ := rfl
  map_smul' c F := raw1 c F n

lemma cf_alg (a : LS) : cf 0 (algebraMap LS DoubleLaurent a) = a := raw2 a

lemma raw3 (x : ℂ) : algebraMap ℂ DoubleLaurent x = cst (algebraMap ℂ LS x) := by
  change HahnSeries.ofPowerSeries ℤ (LaurentSeries ℂ)
    (algebraMap ℂ (PowerSeries (LaurentSeries ℂ)) x) =
      HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) x)
  rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

instance : IsScalarTower ℂ LS DoubleLaurent := IsScalarTower.of_algebraMap_eq raw3

/-- the embedding of `ℚ` -/
noncomputable def qe : ℚ →+* LaurentSeries ℂ := (algebraMap ℚ LS : ℚ →+* LS)

/-- power series over `ℚ` as elements of the big field -/
noncomputable def pq : PowerSeries ℚ →+* DoubleLaurent :=
  ((HahnSeries.ofPowerSeries ℤ (LaurentSeries ℂ)).comp (PowerSeries.map qe) :
    PowerSeries ℚ →+* LaurentSeries (LaurentSeries ℂ))

lemma pq_coeff (f : PowerSeries ℚ) (n : ℕ) :
    cf n (pq f) = algebraMap ℚ LS (PowerSeries.coeff n f) := raw4 qe f n

/-- linear independence is preserved by the extension of scalars -/
lemma pq_indep {ι : Type} {f : ι → PowerSeries ℚ} (hf : LinearIndependent ℚ f) :
    LinearIndependent LS (fun i => pq (f i)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : LS →ₗ[ℚ] ℚ, φ (c i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ (c i)).1 hall)
  have h1 : ∑ j ∈ s, φ (c j) • f j = 0 := by
    ext n
    have h2 := congrArg (fun F => φ (cf (n : ℤ) F)) hc
    simp only [map_sum, map_smul, map_zero, pq_coeff] at h2
    rw [map_sum, map_zero, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm (c j), ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]
  exact hφ (linearIndependent_iff'.1 hf s _ h1 i hi)

lemma pq_algInd {x : Fin 3 → PowerSeries ℚ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent LS (fun i => pq (x i)) := by
  have hmon : LinearIndependent ℚ (fun m : Fin 3 →₀ ℕ => MvPolynomial.aeval x
      (MvPolynomial.monomial m (1 : ℚ))) := by
    have := (MvPolynomial.basisMonomials (Fin 3) ℚ).linearIndependent.map'
      (MvPolynomial.aeval x : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] _).toLinearMap
      (LinearMap.ker_eq_bot.2 hx)
    simpa [Function.comp_def] using this
  have h2 := pq_indep hmon
  rw [algebraicIndependent_iff]
  intro p hp
  have h3 : ∑ m ∈ p.support, p.coeff m • pq (MvPolynomial.aeval x
      (MvPolynomial.monomial m (1 : ℚ))) = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod]
    simp
  ext m
  by_cases hm : m ∈ p.support
  · rw [linearIndependent_iff'.1 h2 p.support _ h3 m hm, MvPolynomial.coeff_zero]
  · simpa using hm

lemma exists_triple_q : ∃ x : Fin 3 → PowerSeries ℚ, AlgebraicIndependent ℚ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (PowerSeries ℚ)
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : s → PowerSeries ℚ)))
      (PowerSeries ℚ) := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin ℚ (Set.range ((↑) : s → PowerSeries ℚ))) (PowerSeries ℚ)
    have h2 : #(Algebra.adjoin ℚ (Set.range ((↑) : s → PowerSeries ℚ))) ≤ ℵ₀ := by
      rw [← mk_congr hs.1.aevalEquiv.toEquiv]
      have : Countable (MvPolynomial s ℚ) := by
        rw [← mk_le_aleph0_iff]
        refine (MvPolynomial.cardinalMk_le_max).trans ?_
        simp
      exact mk_le_aleph0
    have h3 : #(PowerSeries ℚ) ≤ ℵ₀ := h1.trans (max_le h2 le_rfl)
    have h4 : #(ℕ → ℚ) ≤ #(PowerSeries ℚ) :=
      mk_le_of_injective (f := fun f : ℕ → ℚ => PowerSeries.mk f) fun a b hab => by
        ext n
        have := congrArg (PowerSeries.coeff n) hab
        simpa using this
    have h5 : #(ℕ → ℚ) = 𝔠 := by simp
    rw [h5] at h4
    exact absurd (h4.trans h3) (not_le.2 aleph0_lt_continuum)
  let e : ℕ ↪ s := Infinite.natEmbedding s
  exact ⟨fun i => (e i : PowerSeries ℚ), hs.1.comp (fun i : Fin 3 => e i) fun i j hij => by
    have := e.injective hij
    exact Fin.ext this⟩

/-- three independent derivations over `ℂ((t))` -/
lemma exists_derivs : ∃ (x : Fin 3 → DoubleLaurent)
    (D : Fin 3 → Derivation LS DoubleLaurent DoubleLaurent),
    ∀ i j, D i (x j) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := exists_triple_q
  have h1 := pq_algInd hx
  set y : Fin 3 → DoubleLaurent := fun i => pq (x i)
  have hinj : Function.Injective y := h1.injective
  have hs : AlgebraicIndepOn LS id (Set.range y) := h1.coe_range
  classical
  choose D hD using fun i : Fin 3 =>
    exists_derivation hs (fun z => if z = y i then 1 else 0)
  refine ⟨y, D, fun i j => ?_⟩
  rw [hD i (y j) ⟨j, rfl⟩]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (hinj e).symm]

end Triple
end OMAProof

namespace OMAProof
open scoped TensorProduct
open Module OMA.S_mo_219229

section Cubic
open Cardinal

universe v

lemma exists_data : ∃ (x : Fin 3 → DoubleLaurent) (D : Fin 3 → (DoubleLaurent →ₗ[ℂ] DoubleLaurent)),
    (∀ i a b, D i (a * b) = a * D i b + b * D i a) ∧
    (∀ i j, D i (x j) = if i = j then 1 else 0) ∧
    ∀ i (e : LS), D i (algebraMap LS DoubleLaurent e) = 0 := by
  obtain ⟨x, D, hD⟩ := exists_derivs
  refine ⟨x, fun i => (D i : DoubleLaurent →ₗ[LS] DoubleLaurent).restrictScalars ℂ,
    fun i a b => ?_, hD, fun i e => ?_⟩
  · exact (D i).leibniz a b
  · exact (D i).map_algebraMap e

section CC
variable {K : Type} [Field K] [Algebra ℂ K]
variable {g : Type v} [LieRing g] [LieAlgebra ℂ g]

lemma cubic_cocycle (δ : K →ₗ[ℂ] K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (u : K → K → K → K → ℂ)
    (h1 : ∀ a b c, δ a b c = - δ b a c) (h2 : ∀ a b c, δ a b c = - δ a c b)
    (hu1 : ∀ a b c d, u a b c d = - u a c b d) (hu2 : ∀ a b c d, u a b c d = - u a b d c)
    (hu : ∀ a b c d, δ (a * b) c d = u a b c d + u b a c d)
    (P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (p12 : ∀ x y z, P x y z = P y x z)
    (p23 : ∀ x y z, P x y z = P x z y)
    (hP : ∀ u x y z : g, P ⁅u, x⁆ y z + P x ⁅u, y⁆ z + P x y ⁅u, z⁆ = 0) :
    ∃ ω ∈ Z3 (K ⊗[ℂ] g), ∀ X Y Z, cur3 ω X Y Z = mkT δ P X Y Z := by
  have e1 : ∀ X Z, mkT δ P X X Z = 0 := by
    intro X Z
    refine alt_of_pure (b := (mkT δ P).compr₂ (LinearMap.applyₗ Z)) (fun a c x y => ?_) X
    change mkT δ P (a ⊗ₜ x) (c ⊗ₜ y) Z = - mkT δ P (c ⊗ₜ y) (a ⊗ₜ x) Z
    rw [← sub_eq_zero]
    refine ind1 (E := fun Z => mkT δ P (a ⊗ₜ x) (c ⊗ₜ y) Z - - mkT δ P (c ⊗ₜ y) (a ⊗ₜ x) Z)
      (by intros; simp only [map_add]; ring) (fun d z => ?_) Z
    rw [mkT_tmul, mkT_tmul, h1 a c d, p12 x y z]; ring
  have e2 : ∀ X Y, mkT δ P X Y Y = 0 := by
    intro X Y
    refine ind1 (E := fun X => mkT δ P X Y Y)
      (by intros; simp only [map_add, LinearMap.add_apply]) (fun d z => ?_) X
    refine alt_of_pure (b := mkT δ P (d ⊗ₜ z)) (fun a c x y => ?_) Y
    rw [mkT_tmul, mkT_tmul, h2 d a c, p23 z x y]; ring
  refine ⟨alt3 (mkT δ P) e1 e2, ?_, fun _ _ _ => rfl⟩
  rw [mem_Z3]
  intro X Y Z W
  change - mkT δ P ⁅X, Y⁆ Z W + mkT δ P ⁅X, Z⁆ Y W - mkT δ P ⁅X, W⁆ Y Z
      - mkT δ P ⁅Y, Z⁆ X W + mkT δ P ⁅Y, W⁆ X Z - mkT δ P ⁅Z, W⁆ X Y = 0
  refine ind4 (E := fun X Y Z W => - mkT δ P ⁅X, Y⁆ Z W + mkT δ P ⁅X, Z⁆ Y W - mkT δ P ⁅X, W⁆ Y Z
      - mkT δ P ⁅Y, Z⁆ X W + mkT δ P ⁅Y, W⁆ X Z - mkT δ P ⁅Z, W⁆ X Y)
    (by intros; simp only [add_lie, map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [add_lie, lie_add, map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [add_lie, lie_add, map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [lie_add, map_add, LinearMap.add_apply]; ring) ?_ X Y Z W
  intro a x b y c z d w
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, mkT_tmul, hu]
  have a1 : u a c b d = - u a b c d := hu1 _ _ _ _
  have a2 : u a d b c = u a b c d := by rw [hu1, hu2, neg_neg]
  have b1 : u b c a d = - u b a c d := hu1 _ _ _ _
  have b2 : u b d a c = u b a c d := by rw [hu1, hu2, neg_neg]
  have c1 : u c b a d = - u c a b d := hu1 _ _ _ _
  have c2 : u c d a b = u c a b d := by rw [hu1, hu2, neg_neg]
  have d1 : u d b a c = - u d a b c := hu1 _ _ _ _
  have d2 : u d c a b = u d a b c := by rw [hu1, hu2, neg_neg]
  rw [a1, a2, b1, b2, c1, c2, d1, d2]
  have cy : ∀ x y z, P x y z = P z x y := fun x y z => by rw [p23, p12]
  have Ix := hP x y z w
  rw [p12 y ⁅x, z⁆ w, cy y z ⁅x, w⁆] at Ix
  have Iy := hP y x z w
  rw [← lie_skew y x, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, p12 x ⁅y, z⁆ w,
    cy x z ⁅y, w⁆] at Iy
  have Iz := hP z x y w
  rw [← lie_skew z x, ← lie_skew z y, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
    LinearMap.neg_apply, p12 x ⁅y, z⁆ w, cy x y ⁅z, w⁆] at Iz
  have Iw := hP w x y z
  rw [← lie_skew w x, ← lie_skew w y, ← lie_skew w z, map_neg, map_neg, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, p12 x ⁅y, w⁆ z,
    cy x y ⁅z, w⁆] at Iw
  linear_combination (- u a b c d) * Ix + (u b a c d) * Iy - (u c a b d) * Iz + (u d a b c) * Iw

lemma cube_ne {P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ} (h0 : P ≠ 0) (p12 : ∀ x y z, P x y z = P y x z)
    (p23 : ∀ x y z, P x y z = P x z y) : ∃ x, P x x x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h0
  have h1 : ∀ x y, P x x y = 0 := fun x y => by
    have a := hall (x + y)
    have b := hall (x - y)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hall] at a b
    have c1 : P x y x = P x x y := p23 _ _ _
    have c2 : P y x x = P x x y := by rw [p12, p23]
    have c3 : P y x y = P x y y := p12 _ _ _
    have c4 : P y y x = P x y y := by rw [p23, p12]
    rw [c1, c2, c3, c4] at a b
    linear_combination (1 / 6 : ℂ) * a - (1 / 6 : ℂ) * b
  ext x y z
  have a := h1 (x + y) z
  simp only [map_add, LinearMap.add_apply, h1] at a
  rw [p12 y x z] at a
  simp only [LinearMap.zero_apply]
  linear_combination (1 / 2 : ℂ) * a

end CC

lemma alg_LS (c : ℂ) : algebraMap ℂ LS c = (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) :
    LaurentSeries ℂ) := by
  change HahnSeries.ofPowerSeries ℤ ℂ (algebraMap ℂ (PowerSeries ℂ) c) = _
  rw [PowerSeries.algebraMap_apply]
  rfl

/-- sequences embed linearly into Laurent series -/
noncomputable def seqL : (ℕ → ℂ) →ₗ[ℂ] LS where
  toFun f := (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk f) : LaurentSeries ℂ)
  map_add' f f' := by
    have : PowerSeries.mk (f + f') = PowerSeries.mk f + PowerSeries.mk f' := by ext n; simp
    rw [this, map_add]; rfl
  map_smul' c f := by
    have : PowerSeries.mk (c • f) = PowerSeries.C c * PowerSeries.mk f := by
      ext n; simp [PowerSeries.coeff_C_mul]
    have e : ∀ y : LS, c • y = algebraMap ℂ LS c * y := fun y => Algebra.smul_def c y
    rw [this, map_mul]
    refine Eq.symm ((e _).trans ?_)
    rw [alg_LS]
    rfl

lemma seqL_inj : Function.Injective seqL := by
  intro f f' h
  have h1 : PowerSeries.mk f = PowerSeries.mk f' := HahnSeries.ofPowerSeries_injective h
  ext n
  have := congrArg (PowerSeries.coeff n) h1
  simpa using this

lemma rank_LS : 𝔠 ≤ Module.rank ℂ LS := by
  have h1 := max_aleph0_card_le_rank_fun_nat ℂ
  rw [Cardinal.mk_complex] at h1
  exact (le_max_right _ _).trans (h1.trans (LinearMap.rank_le_of_injective seqL seqL_inj))

lemma rank_dual_LS : 2 ^ 𝔠 ≤ Module.rank ℂ (LS →ₗ[ℂ] ℂ) := by
  rw [rank_dual_eq_card_dual_of_aleph0_le_rank (aleph0_le_continuum.trans rank_LS)]
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := ℂ) (M := LS)
  rw [← (b.constr ℂ (M' := ℂ)).toEquiv.cardinal_eq, ← Cardinal.power_def, Cardinal.mk_complex,
    b.mk_eq_rank'']
  calc (2 : Cardinal) ^ 𝔠 ≤ 𝔠 ^ 𝔠 :=
        Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans aleph0_le_continuum)
    _ ≤ 𝔠 ^ (Module.rank ℂ LS) :=
        Cardinal.power_le_power_left continuum_ne_zero rank_LS

variable {g : Type v} [LieRing g] [LieAlgebra ℂ g]

theorem dual_injection (h : HasCubicInvariant g) :
    ∃ Ψ : (LS →ₗ[ℂ] ℂ) →ₗ[ℂ] H3 (DoubleLoop g), Function.Injective Ψ := by
  obtain ⟨P, h0, p12, p23, hP⟩ := h
  obtain ⟨x₀, hx₀⟩ := cube_ne h0 p12 p23
  obtain ⟨x, D, hL, hx, hc⟩ := exists_data
  let Δ : DoubleLaurent → DoubleLaurent → DoubleLaurent → DoubleLaurent := fun a b c =>
    D 0 a * (D 1 b * D 2 c - D 2 b * D 1 c) - D 1 a * (D 0 b * D 2 c - D 2 b * D 0 c)
      + D 2 a * (D 0 b * D 1 c - D 1 b * D 0 c)
  have hΔ : ∀ a b c, Δ a b c = D 0 a * (D 1 b * D 2 c - D 2 b * D 1 c)
      - D 1 a * (D 0 b * D 2 c - D 2 b * D 0 c) + D 2 a * (D 0 b * D 1 c - D 1 b * D 0 c) :=
    fun _ _ _ => rfl
  let π : DoubleLaurent →ₗ[ℂ] LS := (cf 0).restrictScalars ℂ
  let δ : (LS →ₗ[ℂ] ℂ) → (DoubleLaurent →ₗ[ℂ] DoubleLaurent →ₗ[ℂ] DoubleLaurent →ₗ[ℂ] ℂ) :=
    fun ℓ => mk3 (fun a b c => ℓ (π (Δ a b c)))
      (by intros; rw [← map_add, ← map_add]; congr 2; simp only [hΔ, map_add]; ring)
      (by intros; rw [← map_smul, ← map_smul]; congr 2
          simp only [hΔ, map_smul]; simp only [Algebra.smul_def]; ring)
      (by intros; rw [← map_add, ← map_add]; congr 2; simp only [hΔ, map_add]; ring)
      (by intros; rw [← map_smul, ← map_smul]; congr 2
          simp only [hΔ, map_smul]; simp only [Algebra.smul_def]; ring)
      (by intros; rw [← map_add, ← map_add]; congr 2; simp only [hΔ, map_add]; ring)
      (by intros; rw [← map_smul, ← map_smul]; congr 2
          simp only [hΔ, map_smul]; simp only [Algebra.smul_def]; ring)
  have hδ : ∀ ℓ a b c, δ ℓ a b c = ℓ (π (Δ a b c)) := fun _ _ _ _ => rfl
  have hω : ∀ ℓ, ∃ ω ∈ Z3 (DoubleLoop g), ∀ X Y Z, cur3 ω X Y Z = mkT (δ ℓ) P X Y Z := by
    intro ℓ
    refine cubic_cocycle (δ ℓ) (fun a b c d => ℓ (π (a * Δ b c d))) ?_ ?_ ?_ ?_ ?_ P p12 p23 hP
    · intro a b c
      rw [hδ, hδ, ← map_neg, ← map_neg]; congr 2; simp only [hΔ]; ring
    · intro a b c
      rw [hδ, hδ, ← map_neg, ← map_neg]; congr 2; simp only [hΔ]; ring
    · intro a b c d
      rw [← map_neg, ← map_neg]; congr 2; simp only [hΔ]; ring
    · intro a b c d
      rw [← map_neg, ← map_neg]; congr 2; simp only [hΔ]; ring
    · intro a b c d
      rw [hδ, ← map_add, ← map_add]; congr 2; simp only [hΔ, hL]; ring
  choose ω hωZ hωe using hω
  let Θ : (LS →ₗ[ℂ] ℂ) →ₗ[ℂ] Z3 (DoubleLoop g) :=
    { toFun := fun ℓ => ⟨ω ℓ, hωZ ℓ⟩
      map_add' := fun ℓ ℓ' => Subtype.ext (coch_ext_pure fun a b c x y z => by
        change cur3 (ω (ℓ + ℓ')) _ _ _ = cur3 (ω ℓ) _ _ _ + cur3 (ω ℓ') _ _ _
        rw [hωe, hωe, hωe, mkT_tmul, mkT_tmul, mkT_tmul, hδ, hδ, hδ, LinearMap.add_apply]
        ring)
      map_smul' := fun r ℓ => Subtype.ext (coch_ext_pure fun a b c x y z => by
        change cur3 (ω (r • ℓ)) _ _ _ = r * cur3 (ω ℓ) _ _ _
        rw [hωe, hωe, mkT_tmul, mkT_tmul, hδ, hδ, LinearMap.smul_apply, smul_eq_mul]
        ring) }
  let Ψ : (LS →ₗ[ℂ] ℂ) →ₗ[ℂ] H3 (DoubleLoop g) :=
    ((B3 (DoubleLoop g)).comap (Z3 (DoubleLoop g)).subtype).mkQ ∘ₗ Θ
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ℓ hℓ
    have h1 : ω ℓ ∈ B3 (DoubleLoop g) := by
      have : Θ ℓ ∈ (B3 (DoubleLoop g)).comap (Z3 (DoubleLoop g)).subtype :=
        (Submodule.Quotient.mk_eq_zero _).1 hℓ
      exact this
    obtain ⟨b, hb, hbe⟩ := of_mem_B3 h1
    ext e
    have h2 := hbe ((algebraMap LS DoubleLaurent e * x 0) ⊗ₜ x₀) (x 1 ⊗ₜ x₀) (x 2 ⊗ₜ x₀)
    rw [hωe, mkT_tmul, hδ] at h2
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero,
      map_zero, LinearMap.zero_apply] at h2
    have h3 : Δ (algebraMap LS DoubleLaurent e * x 0) (x 1) (x 2) =
        algebraMap LS DoubleLaurent e := by
      simp only [hΔ, hL, hx, hc]
      simp
    rw [h3] at h2
    have h4 : π (algebraMap LS DoubleLaurent e) = e := cf_alg e
    rw [h4] at h2
    have h5 : ℓ e * P x₀ x₀ x₀ = 0 := by linear_combination h2
    simpa using (mul_eq_zero.1 h5).resolve_right hx₀
  exact ⟨Ψ, hinj⟩

lemma mk_DL : #DoubleLaurent ≤ 𝔠 := by
  let f : DoubleLaurent → (ℤ → ℤ → ℂ) := fun F m n =>
    HahnSeries.coeff (HahnSeries.coeff (F : LaurentSeries (LaurentSeries ℂ)) m) n
  have hf : Function.Injective f := by
    intro F F' h
    apply HahnSeries.ext
    funext m
    apply HahnSeries.ext
    funext n
    exact congrFun (congrFun h m) n
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  simp [Cardinal.mk_complex]

theorem rank_le [FiniteDimensional ℂ g] : Module.rank ℂ (H3 (DoubleLoop g)) ≤ 2 ^ 𝔠 := by
  have hL : #(DoubleLoop g) ≤ 𝔠 := by
    let b := (finBasis ℂ g).baseChange DoubleLaurent
    have e := Cardinal.lift_mk_eq'.2 ⟨b.equivFun.toEquiv⟩
    have h1 : #(Fin (finrank ℂ g) → DoubleLaurent) ≤ 𝔠 := by
      rw [← Cardinal.power_def]
      calc #DoubleLaurent ^ #(Fin (finrank ℂ g)) ≤ 𝔠 ^ #(Fin (finrank ℂ g)) :=
            Cardinal.power_le_power_right mk_DL
        _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left continuum_ne_zero (Cardinal.mk_le_aleph0)
        _ = 𝔠 := continuum_power_aleph0
    have h2 := Cardinal.lift_le.{v}.2 h1
    rw [← e] at h2
    simpa using h2
  have h1 : Module.rank ℂ (H3 (DoubleLoop g)) ≤ #(H3 (DoubleLoop g)) := rank_le_card _ _
  have h2 : #(H3 (DoubleLoop g)) ≤ #(Z3 (DoubleLoop g)) :=
    Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective _)
  have h3 : #(Z3 (DoubleLoop g)) ≤ #(Cochain (DoubleLoop g) 3) :=
    Cardinal.mk_le_of_injective Subtype.val_injective
  have h4 : #(Cochain (DoubleLoop g) 3) ≤ #((Fin 3 → DoubleLoop g) → ℂ) :=
    Cardinal.mk_le_of_injective DFunLike.coe_injective
  have h5 : #((Fin 3 → DoubleLoop g) → ℂ) ≤ 2 ^ 𝔠 := by
    have h6 : #(Fin 3 → DoubleLoop g) ≤ 𝔠 := by
      have : #(Fin 3 → DoubleLoop g) = #(DoubleLoop g) ^ 3 := by
        rw [← Cardinal.power_natCast]
        simp
      rw [this]
      calc #(DoubleLoop g) ^ 3 ≤ 𝔠 ^ 3 := by gcongr
        _ ≤ 𝔠 := Cardinal.power_nat_le aleph0_le_continuum
    rw [Cardinal.mk_arrow, Cardinal.mk_complex, Cardinal.lift_continuum, Cardinal.lift_uzero]
    calc 𝔠 ^ #(Fin 3 → DoubleLoop g) ≤ 𝔠 ^ 𝔠 :=
          Cardinal.power_le_power_left continuum_ne_zero h6
      _ = 2 ^ 𝔠 := Cardinal.power_self_eq aleph0_le_continuum
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- a reductive algebra without cubic invariants is semisimple -/
theorem killing_of_no_cubic [FiniteDimensional ℂ g] [IsReductive g] (h : ¬ HasCubicInvariant g) :
    LieAlgebra.IsKilling ℂ g := by
  have : LieAlgebra.HasTrivialRadical ℂ g := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro I hI
    by_contra hne
    apply h
    obtain ⟨J, hJ⟩ := exists_isCompl I
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne ((LieSubmodule.eq_bot_iff I).2 hc)
    have hzJ : z ∉ J.toSubmodule := fun hzJ => hz0 (by
      have : z ∈ I ⊓ J := (LieSubmodule.mem_inf _ _ _).2 ⟨hz, hzJ⟩
      rw [hJ.inf_eq_bot] at this
      simpa using this)
    obtain ⟨f, hf, hfJ⟩ := Submodule.exists_le_ker_of_notMem hzJ
    have hbr : ∀ u x : g, f ⁅u, x⁆ = 0 := by
      intro u x
      have hdec : ∀ x : g, ∃ a ∈ I, ∃ b ∈ J, a + b = x := fun x => by
        have : x ∈ I ⊔ J := by rw [hJ.sup_eq_top]; trivial
        exact (LieSubmodule.mem_sup _ _ _).1 this
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec u
      obtain ⟨a', ha', b', hb', rfl⟩ := hdec x
      have q1 : ⁅a, a'⁆ = 0 := by
        have := trivial_lie_zero I I ⟨a, ha⟩ ⟨a', ha'⟩
        exact congrArg Subtype.val this
      have q2 : ⁅a, b'⁆ ∈ J := J.lie_mem hb'
      have q3 : ⁅b, a'⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hb)
      have q4 : ⁅b, b'⁆ ∈ J := J.lie_mem hb'
      apply hfJ
      rw [add_lie, lie_add, lie_add, q1, zero_add]
      exact J.add_mem q2 (J.add_mem q3 q4)
    let P : g →ₗ[ℂ] g →ₗ[ℂ] g →ₗ[ℂ] ℂ := mk3 (fun x y z => f x * f y * f z)
      (by intros; simp only [map_add]; ring) (by intros; simp only [map_smul, smul_eq_mul]; ring)
      (by intros; simp only [map_add]; ring) (by intros; simp only [map_smul, smul_eq_mul]; ring)
      (by intros; simp only [map_add]; ring) (by intros; simp only [map_smul, smul_eq_mul]; ring)
    have hPe : ∀ x y z, P x y z = f x * f y * f z := fun _ _ _ => rfl
    refine ⟨P, fun h0 => ?_, fun x y z => by rw [hPe, hPe]; ring,
      fun x y z => by rw [hPe, hPe]; ring, fun u x y z => by
        rw [hPe, hPe, hPe, hbr, hbr, hbr]; ring⟩
    have := hPe z z z
    rw [h0] at this
    exact mul_ne_zero (mul_ne_zero hf hf) hf this.symm
  infer_instance

/-- The explicit injection of the Laurent field dual has the same rank as
the full cohomology. This suffices for a possibly noncanonical equivalence. -/
theorem rank_cubic_ge [FiniteDimensional ℂ g] (h : HasCubicInvariant g) :
    Module.rank ℂ (H3 (DoubleLoop g)) = 2 ^ 𝔠 ∧
    Nonempty (H3 (DoubleLoop g) ≃ₗ[ℂ] (LS →ₗ[ℂ] ℂ)) := by
  obtain ⟨Ψ, hinj⟩ := dual_injection h
  have h₁ := LinearMap.lift_rank_le_of_injective Ψ hinj
  have h₂ := Cardinal.lift_le.{v}.2 rank_dual_LS
  have h₃ : 2 ^ 𝔠 ≤ Module.rank ℂ (H3 (DoubleLoop g)) := by
    simpa using h₂.trans h₁
  have e := le_antisymm rank_le h₃
  refine ⟨e, ⟨LinearEquiv.ofLiftRankEq _ _ (le_antisymm ?_ h₁)⟩⟩
  rw [e]
  simpa using h₂

noncomputable def laurentEquiv : LaurentSeries ℂ ≃ₗ[ℂ] LS where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    let y : LS := x
    change (c • x : LaurentSeries ℂ) = c • y
    have h : c • y = algebraMap ℂ LS c * y := Algebra.smul_def _ _
    refine Eq.trans ?_ h.symm
    rw [alg_LS, HahnSeries.ofPowerSeries_C]
    exact (HahnSeries.C_mul_eq_smul (x := x) (r := c)).symm

end Cubic
end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_219229.main := by
  intro 𝔤 _ _ _ _
  by_cases h : HasCubicInvariant 𝔤
  · rw [if_pos h]
    obtain ⟨hr, ⟨e⟩⟩ := OMAProof.rank_cubic_ge h
    exact ⟨hr, ⟨e.trans OMAProof.laurentEquiv.dualMap⟩⟩
  · rw [if_neg h]
    have := OMAProof.killing_of_no_cubic h
    refine OMAProof.rank_simple (K := DoubleLaurent) fun P p12 p23 hP => ?_
    by_contra h0
    exact h ⟨P, h0, p12, p23, hP⟩
