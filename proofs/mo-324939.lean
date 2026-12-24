import OMAStatements.S_mo_324939
import Mathlib

namespace OMA.S_mo_324939

open Function
open scoped BigOperators

private abbrev Group₂ := FreeGroup (Fin 2)
private abbrev GroupRing (k : Type*) [Semiring k] := MonoidAlgebra k Group₂

private theorem cyclic_surjective {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [IsSimpleModule A M] {m : M} (hm : m ≠ 0) :
    Surjective (LinearMap.toSpanSingleton A M m) := by
  apply LinearMap.surjective_of_ne_zero
  intro h
  apply hm
  simpa using LinearMap.congr_fun h 1

-- Extend by identifying the two images and their complementary subspaces.
private theorem extend_between {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f g : U →ₗ[k] V) (hf : Injective f) (hg : Injective g) :
    ∃ T : V ≃ₗ[k] V, ∀ x, T (f x) = g x := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl f.range
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl g.range
  let e := (LinearEquiv.ofInjective f hf).symm.trans (LinearEquiv.ofInjective g hg)
  have hrank := e.finrank_eq
  have hP' := Submodule.finrank_add_eq_of_isCompl hP
  have hQ' := Submodule.finrank_add_eq_of_isCompl hQ
  have hdim : Module.finrank k P = Module.finrank k Q := by omega
  let d := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim).some
  let T := (Submodule.prodEquivOfIsCompl _ _ hP).symm.trans
    ((e.prodCongr d).trans (Submodule.prodEquivOfIsCompl _ _ hQ))
  refine ⟨T, fun x => ?_⟩
  have hleft : (Submodule.prodEquivOfIsCompl _ _ hP).symm (f x) =
      (LinearEquiv.ofInjective f hf x, 0) := by
    exact Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hP (LinearEquiv.ofInjective f hf x)
  change Submodule.prodEquivOfIsCompl _ _ hQ
    ((e.prodCongr d) ((Submodule.prodEquivOfIsCompl _ _ hP).symm (f x))) = g x
  rw [hleft]
  simp [e, Submodule.coe_prodEquivOfIsCompl']

private theorem extend_generator {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (a : M ≃ₗ[k] M) {U V : Submodule k M} [FiniteDimensional k V]
    (hUV : U ≤ V) (hpos : ∀ x ∈ U, a x ∈ V) (hneg : ∀ x ∈ U, a.symm x ∈ V) :
    ∃ T : V ≃ₗ[k] V, (∀ x : V, (x : M) ∈ U → (T x : M) = a x) ∧
      ∀ x : V, (x : M) ∈ U → (T.symm x : M) = a.symm x := by
  -- Including the inverse image makes the extension respect both directions on U.
  let D := U ⊔ U.map a.symm.toLinearMap
  have hD : D ≤ V := sup_le hUV (by
    rintro _ ⟨x, hx, rfl⟩
    exact hneg x hx)
  have haD : ∀ x ∈ D, a x ∈ V := by
    intro x hx
    obtain ⟨y, hy, z, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    simpa using V.add_mem (hpos y hy) (hUV hw)
  let f : D →ₗ[k] V := Submodule.inclusion hD
  let g : D →ₗ[k] V := (a.toLinearMap.comp D.subtype).codRestrict V (fun x => haD x x.2)
  have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : V => (v : M)) h)
  have hg : Injective g := fun _ _ h => Subtype.ext (a.injective (congrArg (fun v : V => (v : M)) h))
  obtain ⟨T, hT⟩ := extend_between f g hf hg
  have agree : ∀ (x : V), (x : M) ∈ D → (T x : M) = a x := by
    intro x hx
    exact congrArg Subtype.val (hT ⟨x, hx⟩)
  refine ⟨T, fun x hx => agree x ((le_sup_left : U ≤ D) hx), ?_⟩
  intro x hx
  let y : V := ⟨a.symm x, hneg x hx⟩
  have hy : (y : M) ∈ D := (le_sup_right : U.map a.symm.toLinearMap ≤ D) ⟨x, hx, rfl⟩
  have hTy : T y = x := Subtype.ext (by simpa [y] using agree y hy)
  rw [← hTy, T.symm_apply_apply, agree y hy, a.symm_apply_apply]

-- The nth subspace contains every word of length at most n applied to the cyclic vector.
private def orbitStage {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (a : Fin 2 → M ≃ₗ[k] M) (m : M) : ℕ → Submodule k M
  | 0 => Submodule.span k {m}
  | n + 1 => orbitStage a m n ⊔
      ⨆ i, ((orbitStage a m n).map (a i).toLinearMap ⊔
        (orbitStage a m n).map (a i).symm.toLinearMap)

private theorem orbitStage_fg {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (a : Fin 2 → M ≃ₗ[k] M) (m : M) (n : ℕ) :
    (orbitStage a m n).FG := by
  induction n with
  | zero => exact Submodule.fg_span_singleton m
  | succ n ih =>
    exact ih.sup (Submodule.fg_iSup _ fun i => (ih.map (a i).toLinearMap).sup
      (ih.map (a i).symm.toLinearMap))

private theorem orbitStage_mono {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (a : Fin 2 → M ≃ₗ[k] M) (m : M) :
    Monotone (orbitStage a m) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem orbitStage_step {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (a : Fin 2 → M ≃ₗ[k] M) (m : M) (n : ℕ) (i : Fin 2) {x : M}
    (hx : x ∈ orbitStage a m n) :
    a i x ∈ orbitStage a m (n + 1) ∧ (a i).symm x ∈ orbitStage a m (n + 1) := by
  let U := orbitStage a m n
  have h : U.map (a i).toLinearMap ⊔ U.map (a i).symm.toLinearMap ≤
      orbitStage a m (n + 1) := by
    change _ ≤ U ⊔ ⨆ j, (U.map (a j).toLinearMap ⊔ U.map (a j).symm.toLinearMap)
    exact (le_iSup (fun j => U.map (a j).toLinearMap ⊔ U.map (a j).symm.toLinearMap) i).trans
      le_sup_right
  exact ⟨(le_sup_left.trans h) ⟨x, hx, rfl⟩, (le_sup_right.trans h) ⟨x, hx, rfl⟩⟩

private theorem replay_words {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (ρ : Group₂ →* (M ≃ₗ[k] M)) (m : M) (N : ℕ)
    (V : Submodule k M) (hm : m ∈ V) (T : Fin 2 → V ≃ₗ[k] V)
    (hpos : ∀ i (x : V), (x : M) ∈ orbitStage (ρ ∘ FreeGroup.of) m N →
      (T i x : M) = ρ (FreeGroup.of i) x)
    (hneg : ∀ i (x : V), (x : M) ∈ orbitStage (ρ ∘ FreeGroup.of) m N →
      ((T i).symm x : M) = (ρ (FreeGroup.of i)).symm x)
    (w : List (Fin 2 × Bool)) (hw : w.length ≤ N + 1) :
    ρ (FreeGroup.mk w) m ∈ orbitStage (ρ ∘ FreeGroup.of) m w.length ∧
      (FreeGroup.lift T (FreeGroup.mk w) (⟨m, hm⟩ : V) : M) = ρ (FreeGroup.mk w) m := by
  induction w with
  | nil =>
    change ρ 1 m ∈ Submodule.span k {m} ∧
      (FreeGroup.lift T 1 (⟨m, hm⟩ : V) : M) = ρ 1 m
    simp
  | cons head w ih =>
    obtain ⟨i, sign⟩ := head
    have hw' : w.length ≤ N := by simpa using hw
    obtain ⟨hstage, hword⟩ := ih (by omega)
    have hN := orbitStage_mono (ρ ∘ FreeGroup.of) m hw' hstage
    have hsub : (FreeGroup.lift T (FreeGroup.mk w) (⟨m, hm⟩ : V) : M) ∈ _ := hword ▸ hN
    have hstep := orbitStage_step (ρ ∘ FreeGroup.of) m w.length i hstage
    cases sign
    · have hsplit : FreeGroup.mk ((i, false) :: w) = (FreeGroup.of i)⁻¹ * FreeGroup.mk w := rfl
      simpa only [List.length_cons, hsplit, map_mul, map_inv, FreeGroup.lift_apply_of,
        Function.comp_apply, LinearEquiv.mul_apply, LinearEquiv.coe_inv, hneg _ _ hsub, hword] using
        And.intro hstep.2 (rfl : (ρ (FreeGroup.of i)).symm (ρ (FreeGroup.mk w) m) = _)
    · have hsplit : FreeGroup.mk ((i, true) :: w) = FreeGroup.of i * FreeGroup.mk w := rfl
      simpa only [List.length_cons, hsplit, map_mul, FreeGroup.lift_apply_of, Function.comp_apply, LinearEquiv.mul_apply,
        hpos _ _ hsub, hword] using
        And.intro hstep.1 (rfl : ρ (FreeGroup.of i) (ρ (FreeGroup.mk w) m) = _)

private theorem no_injective_finite {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : GroupRing k →ₗ[k] V) : ¬ Injective f := by
  let powers : ℕ → Group₂ := fun n => FreeGroup.of (0 : Fin 2) ^ n
  have hp : Injective powers := by
    intro i j h
    have h' := congrArg (fun g : Group₂ => g.toWord.length) h
    simpa [powers, FreeGroup.toWord_of_pow] using h'
  intro hf
  have h := ((MonoidAlgebra.basis Group₂ k).linearIndependent.comp powers hp).map' f
    (LinearMap.ker_eq_bot.mpr hf)
  exact (LinearIndependent.finite h).false

private theorem field_case (k M : Type*) [Field k] [AddCommGroup M]
    [Module (GroupRing k) M] [IsSimpleModule (GroupRing k) M]
    [Module.FinitePresentation (GroupRing k) M] [FaithfulSMul (GroupRing k) M] : False := by
  classical
  let A := GroupRing k
  let _ : Module k M := Module.compHom M (algebraMap k A)
  let _ : IsScalarTower k A M := IsScalarTower.of_compHom k A M
  let _ : SMulCommClass A k M := ⟨fun r c x => by
    change r • (algebraMap k A c • x) = algebraMap k A c • (r • x)
    rw [← mul_smul, (Algebra.commutes c r).symm, mul_smul]⟩
  have := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton A M m
  have hf : Surjective f := cyclic_surjective hm
  obtain ⟨s, hs⟩ := Module.FinitePresentation.fg_ker f hf
  let ρ₀ : Group₂ →* Module.End k M :=
    (Algebra.lsmul k k M : A →ₐ[k] Module.End k M).toMonoidHom.comp (MonoidAlgebra.of k Group₂)
  let ρ : Group₂ →* (M ≃ₗ[k] M) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k M).toMonoidHom.comp ρ₀.toHomUnits
  let N := (s.biUnion fun r => r.coeff.support).sup FreeGroup.norm
  let a : Fin 2 → M ≃ₗ[k] M := ρ ∘ FreeGroup.of
  let U := orbitStage a m N
  let V := orbitStage a m (N + 1)
  let _ : FiniteDimensional k V := Module.Finite.of_fg (orbitStage_fg a m (N + 1))
  have hmV : m ∈ V := orbitStage_mono a m (Nat.zero_le _) (Submodule.subset_span (by simp))
  have hUV : U ≤ V := orbitStage_mono a m (Nat.le_succ _)
  have hT : ∀ i, ∃ T : V ≃ₗ[k] V, (∀ x : V, (x : M) ∈ U → (T x : M) = a i x) ∧
      ∀ x : V, (x : M) ∈ U → (T.symm x : M) = (a i).symm x := by
    intro i
    apply extend_generator (a i) hUV
    · exact fun x hx => (orbitStage_step a m N i hx).1
    · exact fun x hx => (orbitStage_step a m N i hx).2
  choose T hpos hneg using hT
  let σ : Group₂ →* Module.End k V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (FreeGroup.lift T)
  let P : A →ₐ[k] Module.End k V := MonoidAlgebra.lift k _ Group₂ σ
  let _ : Module A V := Module.compHom V P.toRingHom
  let mV : V := ⟨m, hmV⟩
  let F := LinearMap.toSpanSingleton A V mV
  have hF (r : A) : F r = P r mV := rfl
  have hagree (r : A) (hr : r ∈ s) : (F r : M) = f r := by
    have hsingle (g : Group₂) (hg : g ∈ r.coeff.support) (c : k) :
        (F (MonoidAlgebra.single g c) : M) = f (MonoidAlgebra.single g c) := by
      have hlen : g.toWord.length ≤ N :=
        Finset.le_sup (f := FreeGroup.norm) (Finset.mem_biUnion.mpr ⟨r, hr, hg⟩)
      have hword := (replay_words ρ m N V hmV T hpos hneg g.toWord (by omega)).2
      rw [FreeGroup.mk_toWord] at hword
      have hword' : (σ g mV : M) = (MonoidAlgebra.of k Group₂ g) • m := hword
      change (P (MonoidAlgebra.single g c) mV : M) = MonoidAlgebra.single g c • m
      rw [show P (MonoidAlgebra.single g c) = c • σ g from MonoidAlgebra.lift_single σ g c,
        LinearMap.smul_apply, Submodule.coe_smul, hword', MonoidAlgebra.single_eq_algebraMap_mul_of,
        mul_smul, algebraMap_smul]
    rw [← MonoidAlgebra.sum_coeff_single r]
    change ((F (∑ g ∈ r.coeff.support, MonoidAlgebra.single g (r.coeff g))) : M) =
      f (∑ g ∈ r.coeff.support, MonoidAlgebra.single g (r.coeff g))
    rw [map_sum, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun g hg => hsingle g hg (r.coeff g)
  have hker : LinearMap.ker f ≤ LinearMap.ker F := by
    rw [← hs, Submodule.span_le]
    intro r hr
    change F r = 0
    have hfr : f r = 0 := LinearMap.mem_ker.mp (hs ▸ Submodule.subset_span hr)
    exact Subtype.ext ((hagree r hr).trans hfr)
  -- The new evaluation is nonzero and its kernel contains the original maximal left ideal.
  have hkerEq : LinearMap.ker F = LinearMap.ker f := by
    by_contra hne
    have htop := (LinearMap.isCoatom_ker_of_surjective hf).2 _ (lt_of_le_of_ne hker (Ne.symm hne))
    have h : F 1 = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    have hv : mV = 0 := by simpa only [F, LinearMap.toSpanSingleton_apply_one] using h
    exact hm (congrArg (fun v : V => (v : M)) hv)
  apply no_injective_finite P.toLinearMap
  intro r t hrt
  apply FaithfulSMul.eq_of_smul_eq_smul (α := M)
  intro x
  obtain ⟨b, rfl⟩ := hf x
  have hmul : P ((r - t) * b) = 0 := by
    change P r = P t at hrt
    rw [map_mul, map_sub, hrt, sub_self, zero_mul]
  have hzero : f ((r - t) * b) = 0 := LinearMap.mem_ker.mp
    (hkerEq ▸ LinearMap.mem_ker.mpr (by rw [hF, hmul]; rfl))
  exact sub_eq_zero.mp (by simpa [f, mul_smul, sub_smul] using hzero)

private noncomputable def intoRat : GroupRing ℤ →+* GroupRing ℚ :=
  MonoidAlgebra.mapRingHom Group₂ (Int.castRingHom ℚ)

private theorem clear_denominator (b : GroupRing ℚ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ a : GroupRing ℤ, intoRat a = n • b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨n * m, mul_ne_zero hn hm, m • a + n • b, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ha, hb, smul_add, smul_smul, smul_smul, mul_comm m n]
  | single g c =>
    have hn : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
    have hc : c * (c.den : ℚ) = (c.num : ℚ) :=
      (eq_div_iff hn).mp c.num_div_den.symm
    refine ⟨c.den, by exact_mod_cast c.den_ne_zero, MonoidAlgebra.single g c.num, ?_⟩
    classical
    ext h
    by_cases h' : g = h
    · subst h
      simp [intoRat, zsmul_eq_mul, mul_comm, hc]
    · simp [intoRat, Ne.symm h']

private theorem integer_case (M : Type*) [AddCommGroup M] [Module (GroupRing ℤ) M]
    [IsSimpleModule (GroupRing ℤ) M] [Module.FinitePresentation (GroupRing ℤ) M]
    [FaithfulSMul (GroupRing ℤ) M] : False := by
  classical
  let A := GroupRing ℤ
  let B := GroupRing ℚ
  -- Schur gives a division ring, and faithfulness makes its characteristic zero.
  let E := Module.End A M
  have hchar : CharZero E := by
    apply charZero_of_inj_zero
    intro n hn
    have h : (n : A) = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x => by
      have hx := LinearMap.congr_fun hn x
      change (↑n : Module.End A M) x = (0 : Module.End A M) x at hx
      rw [Module.End.natCast_apply, LinearMap.zero_apply] at hx
      rw [Nat.cast_smul_eq_nsmul, zero_smul]
      exact hx
    have h' := congrArg (fun a : A => a.coeff 1) h
    change (↑n : MonoidAlgebra ℤ Group₂).coeff 1 = (0 : MonoidAlgebra ℤ Group₂).coeff 1 at h'
    simpa [MonoidAlgebra.coeff_natCast] using h'
  let Q : ℚ →+* E := Rat.castHom E
  let _ : Module ℚ M := Module.compHom M Q
  have hQ (q : ℚ) (x : M) : q • x = Q q x := rfl
  let _ : SMulCommClass A ℚ M := ⟨fun a q x => (LinearMap.map_smul (Q q) a x).symm⟩
  let ρ : Group₂ →* Module.End ℚ M :=
    { toFun := fun g => DistribSMul.toLinearMap ℚ M (MonoidAlgebra.of ℤ Group₂ g)
      map_one' := by
        ext x
        change (MonoidAlgebra.of ℤ Group₂ 1) • x = x
        rw [map_one, one_smul]
      map_mul' := fun g h => by ext x; simp [smul_smul] }
  let P : B →ₐ[ℚ] Module.End ℚ M := MonoidAlgebra.lift ℚ _ Group₂ ρ
  let _ : Module B M := Module.compHom M P.toRingHom
  have hsingle (g : Group₂) (c : ℤ) (x : M) :
      (intoRat (MonoidAlgebra.single g c) : B) • x = (MonoidAlgebra.single g c : A) • x := by
    change P (intoRat (MonoidAlgebra.single g c)) x = (MonoidAlgebra.single g c : A) • x
    rw [show intoRat (MonoidAlgebra.single g c) = MonoidAlgebra.single g (c : ℚ) by
      exact MonoidAlgebra.mapRingHom_single _ _ _, show
      P (MonoidAlgebra.single g (c : ℚ)) = (c : ℚ) • ρ g from MonoidAlgebra.lift_single ρ g _,
      LinearMap.smul_apply, hQ]
    change (((c : ℚ) : E)) ((MonoidAlgebra.of ℤ Group₂ g) • x) =
      (MonoidAlgebra.single g c : A) • x
    rw [Rat.cast_intCast, Module.End.intCast_apply, MonoidAlgebra.single_eq_algebraMap_mul_of,
      mul_smul]
    exact (Int.cast_smul_eq_zsmul A c _).symm
  have hcompat (a : A) (x : M) : (intoRat a : B) • x = a • x := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_smul, add_smul, ha, hb]
    | single g c => exact hsingle g c x
  have horig := IsSimpleModule.nontrivial A M
  have hsimple : IsSimpleModule B M := isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨horig, fun _ hx y => by
      obtain ⟨a, ha⟩ := cyclic_surjective (A := A) hx y
      exact ⟨intoRat a, (hcompat _ _).trans ha⟩⟩
  have hlift (n : ℤ) (hn : n ≠ 0) : IsUnit (n : B) := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    simpa using (isUnit_iff_ne_zero.mpr hn').map (algebraMap ℚ B)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton A M m
  let F := LinearMap.toSpanSingleton B M m
  obtain ⟨s, hs⟩ := Module.FinitePresentation.fg_ker f (cyclic_surjective hm)
  let S : Finset B := s.image intoRat
  -- Clear the denominator of a new relation to reduce it to the old kernel.
  have hspan : Submodule.span B (S : Set B) = LinearMap.ker F := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have ha' : f a = 0 := LinearMap.mem_ker.mp (hs ▸ Submodule.subset_span ha)
      exact LinearMap.mem_ker.mpr ((hcompat a m).trans ha')
    · intro b hb
      obtain ⟨n, hn, a, ha⟩ := clear_denominator b
      have ha' : a ∈ LinearMap.ker f := by
        apply LinearMap.mem_ker.mpr
        rw [show f a = F (intoRat a) from (hcompat a m).symm, ha, map_zsmul,
          LinearMap.mem_ker.mp hb, smul_zero]
      have himage : ∀ x ∈ LinearMap.ker f, intoRat x ∈ Submodule.span B (S : Set B) := by
        rw [← hs]
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          rw [show r • x = r * x from rfl, map_mul]
          exact Submodule.smul_mem _ (intoRat r) hx
      have hnb := himage _ ha'
      rw [ha, ← Int.cast_smul_eq_zsmul B] at hnb
      obtain ⟨u, hu⟩ := hlift n hn
      rw [← hu] at hnb
      simpa using (Submodule.span B (S : Set B)).smul_mem (↑u⁻¹ : B) hnb
  have hfp : Module.FinitePresentation B M :=
    Module.finitePresentation_of_surjective F (cyclic_surjective hm) ⟨S, hspan⟩
  have hfaithful : FaithfulSMul B M := ⟨fun {b c} h => by
    obtain ⟨n, hn, a, ha⟩ := clear_denominator (b - c)
    have hz (x : M) : (b - c) • x = 0 := by rw [sub_smul, h, sub_self]
    have ha0 : a = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x => by
      rw [← hcompat, ha, ← Int.cast_smul_eq_zsmul B, smul_assoc, hz, smul_zero, zero_smul]
    have hnb : n • (b - c) = 0 := by rw [← ha, ha0, map_zero]
    obtain ⟨u, hu⟩ := hlift n hn
    rw [← Int.cast_smul_eq_zsmul B, ← hu] at hnb
    have : b - c = 0 := by
      simpa using congrArg (fun z : B => (↑u⁻¹ : B) • z) hnb
    exact sub_eq_zero.mp this⟩
  exact field_case ℚ M

end OMA.S_mo_324939

theorem OMA.solution : type_of% @OMA.S_mo_324939.main := by
  constructor
  · intro k _ h
    obtain ⟨M, hfaithful, hsimple, hfp⟩ := h
    exact OMA.S_mo_324939.field_case k M
  · intro h
    obtain ⟨M, hfaithful, hsimple, hfp⟩ := h
    exact OMA.S_mo_324939.integer_case M
