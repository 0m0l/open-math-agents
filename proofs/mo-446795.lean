import OMAStatements.S_mo_446795

namespace OMA.P_mo_446795

open CategoryTheory CategoryTheory.Limits PowerSeries

noncomputable section

open scoped TensorProduct
open OMA.S_mo_446795

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem tower_transport {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (a : R) :
    Function.Bijective (towerDifference (N := M) a) →
      Function.Bijective (towerDifference (N := N) a) := by
  intro h
  let E : (ℕ → M) ≃ (ℕ → N) := Equiv.piCongrRight fun _ => e.toEquiv
  have hc (s : ℕ → M) : E (towerDifference a s) = towerDifference a (E s) := by
    funext n
    change e (s n - a • s (n + 1)) = e (s n) - a • e (s (n + 1))
    simp
  constructor
  · intro x y hxy
    obtain ⟨s, rfl⟩ := E.surjective x
    obtain ⟨t, rfl⟩ := E.surjective y
    rw [← hc, ← hc] at hxy
    exact congrArg E (h.1 (E.injective hxy))
  · intro y
    obtain ⟨t, rfl⟩ := E.surjective y
    obtain ⟨s, hs⟩ := h.2 t
    exact ⟨E s, (hc s).symm.trans (congrArg E hs)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coeff_mul_congr {R : Type} [CommRing R]
    (f g h : PowerSeries R) (k : ℕ)
    (hcoeff : ∀ j ≤ k, coeff j g = coeff j h) :
    coeff k (f * g) = coeff k (f * h) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hcoeff p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def approx {R : Type} [CommRing R]
    (a : PowerSeries R) (b : ℕ → PowerSeries R) : ℕ → ℕ → PowerSeries R
  | 0, _ => 0
  | k + 1, n => b n + a * approx a b k (n + 1)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem approx_stable {R : Type} [CommRing R]
    (r : PowerSeries R) (b : ℕ → PowerSeries R) (d : ℕ) :
    ∀ l m : ℕ, d < l → d < m → ∀ n,
      coeff d (approx (X * r) b l n) = coeff d (approx (X * r) b m n) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro l m hl hm n
    cases l with
    | zero => omega
    | succ l =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [approx, map_add, mul_assoc]
        congr 1
        cases d with
        | zero => simp
        | succ d =>
          rw [coeff_succ_X_mul, coeff_succ_X_mul]
          apply coeff_mul_congr
          intro j hj
          exact ih j (by omega) l m (by omega) (by omega) (n + 1)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem powerSeries_tower {R : Type} [CommRing R] (r : PowerSeries R) :
    Function.Bijective (towerDifference (N := PowerSeries R) (X * r)) := by
  constructor
  · intro s t h
    have heq n : s n - t n = X * (r * (s (n + 1) - t (n + 1))) := by
      have hh := congrFun h n
      change s n - (X * r) * s (n + 1) = t n - (X * r) * t (n + 1) at hh
      rw [← mul_assoc, mul_sub]
      rw [sub_eq_sub_iff_add_eq_add] at hh
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa only [add_comm (t n)] using hh
    have hz (d : ℕ) : ∀ n, coeff d (s n - t n) = 0 := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro n
        rw [heq]
        cases d with
        | zero => simp
        | succ d =>
          rw [coeff_succ_X_mul]
          have hm := coeff_mul_congr r (s (n + 1) - t (n + 1)) 0 d (fun j hj => by
            rw [map_zero]
            exact ih j (by omega) (n + 1))
          simpa using hm
    funext n
    exact sub_eq_zero.mp ((forall_coeff_eq_zero _).mp fun d => hz d n)
  · intro b
    let a : PowerSeries R := X * r
    let s (n : ℕ) : PowerSeries R := mk fun d => coeff d (approx a b (d + 1) n)
    refine ⟨s, ?_⟩
    funext n
    change s n - a * s (n + 1) = b n
    apply sub_eq_iff_eq_add.mpr
    apply PowerSeries.ext
    intro d
    change coeff d (s n) = coeff d (b n + a * s (n + 1))
    simp only [s, coeff_mk, approx, map_add]
    congr 1
    change coeff d ((X * r) * approx a b d (n + 1)) =
      coeff d ((X * r) * s (n + 1))
    simp only [mul_assoc]
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul]
      apply coeff_mul_congr
      intro j hj
      simp only [s, coeff_mk]
      exact approx_stable r b j (d + 1) (j + 1) (by omega) (by omega) (n + 1)

/-- The coefficient ring and its dual numbers. -/
private abbrev R := PowerSeries ℤ
private abbrev A := TrivSqZeroExt R R
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def eps : A := TrivSqZeroExt.inr 1
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def t : A := TrivSqZeroExt.inl PowerSeries.X
private abbrev I : Ideal A := Ideal.span {eps}
private abbrev J : Ideal A := Ideal.span {t}
private abbrev Q := A ⧸ I
private abbrev q : A →+* Q := Ideal.Quotient.mk I

private abbrev fstA : A →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem eps_mul (x : A) : eps * x = TrivSqZeroExt.inr x.fst := by
  apply TrivSqZeroExt.ext
  · simp [eps]
  · simp [eps, TrivSqZeroExt.snd_mul, smul_eq_mul]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem fst_eps_mul (x : A) : fstA (eps * x) = 0 := by
  rw [eps_mul]
  rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem fst_eq_zero (x : A) (h : fstA x = 0) :
    eps * TrivSqZeroExt.inl x.snd = x := by
  rw [eps_mul]
  exact TrivSqZeroExt.ext (by exact h.symm) rfl

private abbrev AMod := ModuleCat.of A A
private abbrev RMod := (ModuleCat.restrictScalars fstA).obj (ModuleCat.of R R)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def epsMap : AMod ⟶ AMod :=
  ModuleCat.ofHom {
    toFun := (eps * ·)
    map_add' := mul_add eps
    map_smul' := fun a x => by
      change eps * (a * x) = a * (eps * x)
      ac_rfl }

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def projection : AMod ⟶ RMod :=
  ModuleCat.ofHom (X := AMod) (Y := RMod) {
    toFun := fun x => fstA x
    map_add' := map_add fstA
    map_smul' := fun a x => map_mul fstA a x }

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem epsMap_projection : epsMap ≫ projection = 0 := by
  ext : 1
  apply LinearMap.ext
  exact fst_eps_mul

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem epsMap_sq : epsMap ≫ epsMap = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change eps * (eps * x) = 0
  rw [eps_mul, eps_mul]
  rfl

private abbrev resolution : ChainComplex (ModuleCat.{0} A) ℕ :=
  ChainComplex.of (fun _ => AMod) (fun _ => epsMap) (fun _ => epsMap_sq)

private theorem resolution_d (n : ℕ) : resolution.d (n + 1) n = epsMap :=
  ChainComplex.of_d (fun _ : ℕ => AMod) (fun _ => epsMap) n

private theorem resolution_exact (n : ℕ) : resolution.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : A, resolution.d (n + 1) n x = 0 →
    ∃ y : A, resolution.d (n + 1 + 1) (n + 1) y = x
  intro x hx
  rw [resolution_d] at hx ⊢
  refine ⟨TrivSqZeroExt.inl x.snd, fst_eq_zero x ?_⟩
  have he : eps * (x : A) = 0 := hx
  rw [eps_mul] at he
  exact congrArg TrivSqZeroExt.snd he

set_option maxHeartbeats 1200000 in
private def resolution_homology : resolution.homology 0 ≅ RMod := by
  let S := resolution.sc' 1 0 0
  have hsg : S.g = 0 := by
    change resolution.d 0 0 = 0
    exact resolution.shape 0 0 (by simp)
  have hw : S.f ≫ projection = 0 := by
    change resolution.d 1 0 ≫ projection = 0
    rw [resolution_d, epsMap_projection]
  let T := ShortComplex.mk S.f projection hw
  have hT : T.Exact := by
    apply (ShortComplex.moduleCat_exact_iff T).2
    intro x hx
    change fstA x = 0 at hx
    change ∃ y : A, resolution.d 1 0 y = x
    rw [resolution_d]
    exact ⟨TrivSqZeroExt.inl x.snd, fst_eq_zero x hx⟩
  letI : Epi T.g := (ModuleCat.epi_iff_surjective projection).2
    (fun r => ⟨TrivSqZeroExt.inl r, by change fstA (TrivSqZeroExt.inl r) = r; rfl⟩)
  let H := ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork S hsg
    (CokernelCofork.ofπ projection hw) hT.gIsCokernel
  exact resolution.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫ H.homologyIso

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def embedding (n : ℕ) : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun k => (n : ℤ) - k)
    (fun i j h => by dsimp at h ⊢; omega)
    (by intro i j; change j + 1 = i ↔ (n : ℤ) - i + 1 = (n : ℤ) - j; omega)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private instance (n : ℕ) : (embedding n).IsRelIff where
  rel' i j h := by
    change (n : ℤ) - i + 1 = (n : ℤ) - j at h
    change j + 1 = i
    omega

/-- The periodic free resolution placed with its last term in degree n. -/
private abbrev K (n : ℕ) : CochainComplex (ModuleCat.{0} A) ℤ :=
  resolution.extend (embedding n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem K_kProjective (n : ℕ) : (K n).IsKProjective := by
  letI : (K n).IsStrictlyLE (n : ℤ) := ((K n).isStrictlyLE_iff _).2 (fun k hk =>
    resolution.isZero_extend_X (embedding n) k (by
      intro j hj
      change (n : ℤ) - j = k at hj
      omega))
  exact CochainComplex.isKProjective_of_projective (K n) n

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem K_homology_off (n : ℕ) (k : ℤ) (h : k ≠ n) :
    IsZero ((K n).homology k) := by
  by_cases hk : ∃ d, (embedding n).f d = k
  · obtain ⟨d, hd⟩ := hk
    obtain _ | d := d
    · change (n : ℤ) - (0 : ℕ) = k at hd
      omega
    · exact (resolution.extendHomologyIso (embedding n) hd).isZero_iff.2
        ((resolution_exact d).isZero_homology)
  · exact (resolution.extend_exactAt (embedding n) k (fun d hd => hk ⟨d, hd⟩)).isZero_homology

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def K_homology_at (n : ℕ) : (K n).homology n ≅ RMod := by
  exact resolution.extendHomologyIso (embedding n) (j := 0)
    (by change (n : ℤ) - (0 : ℕ) = n; simp) ≪≫ resolution_homology

section Sums

universe u

variable {C : Type u} [Category.{0} C] [Abelian C] [HasColimitsOfShape (Discrete ℕ) C]

private abbrev cochainShape := ComplexShape.up ℤ

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def familyComplex (L : ℕ → CochainComplex C ℤ) :
    CochainComplex (Discrete ℕ ⥤ C) ℤ where
  X k := Discrete.functor fun n => (L n).X k
  d i j := Discrete.natTrans fun n => (L n.as).d i j
  shape i j hij := by
    ext ⟨n⟩
    exact (L n).shape i j hij
  d_comp_d' i j k _ _ := by
    ext ⟨n⟩
    exact (L n).d_comp_d i j k

private abbrev sumComplex (L : ℕ → CochainComplex C ℤ) : CochainComplex C ℤ :=
  (colim.mapHomologicalComplex cochainShape).obj (familyComplex L)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def sumInclusion (L : ℕ → CochainComplex C ℤ) (n : ℕ) : L n ⟶ sumComplex L where
  f i := colimit.ι ((familyComplex L).X i) ⟨n⟩
  comm' i j _ := by
    exact ι_colimMap ((familyComplex L).d i j) (Discrete.mk n)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem sum_kProjective (L : ℕ → CochainComplex C ℤ)
    (hL : ∀ n, (L n).IsKProjective) : (sumComplex L).IsKProjective where
  nonempty_homotopy_zero {W} f hW := by
    letI (n : ℕ) : (L n).IsKProjective := hL n
    let H (n : ℕ) : Homotopy (sumInclusion L n ≫ f) 0 :=
      CochainComplex.IsKProjective.homotopyZero (sumInclusion L n ≫ f) hW
    let l (i j : ℤ) : (sumComplex L).X i ⟶ W.X j :=
      colimit.desc ((familyComplex L).X i) (Cofan.mk (f := fun n => (L n).X i) _ fun n => (H n).hom i j)
    have hl (i j : ℤ) (n : ℕ) : (sumInclusion L n).f i ≫ l i j = (H n).hom i j :=
      colimit.ι_desc _ (Discrete.mk n)
    refine ⟨{ hom := l, zero := ?_, comm := ?_ }⟩
    · intro i j hij
      apply colimit.hom_ext
      rintro ⟨n⟩
      change (sumInclusion L n).f i ≫ l i j = (sumInclusion L n).f i ≫ 0
      rw [hl, comp_zero, (H n).zero i j hij]
    · intro i
      apply colimit.hom_ext
      rintro ⟨n⟩
      let u := sumInclusion L n
      change u.f i ≫ f.f i = u.f i ≫ (dNext i l + prevD i l + 0)
      have hl' (j k : ℤ) : u.f j ≫ l j k = (H n).hom j k := hl j k n
      rw [add_zero, Preadditive.comp_add, ← dNext_comp_left u l i, ← prevD_comp_left u l i]
      simp only [hl']
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply, add_zero, u]
        using (H n).comm i

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def sum_homology (L : ℕ → CochainComplex C ℤ)
    [HasExactColimitsOfShape (Discrete ℕ) C] (k : ℤ) :
    (sumComplex L).homology k ≅ ∐ (fun n => (L n).homology k) := by
  let S := (familyComplex L).sc k
  change (S.map colim).homology ≅ _
  refine S.mapHomologyIso colim ≪≫ HasColimit.isoOfNatIso (Discrete.natIso (fun n => ?_))
  exact (S.mapHomologyIso ((evaluation (Discrete ℕ) C).obj n)).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def one_nonzero_iso (D : ℕ → C) (n : ℕ)
    (hz : ∀ m ≠ n, IsZero (D m)) : (∐ D) ≅ D n := by
  classical
  let p (m : ℕ) : D m ⟶ D n := if h : m = n then eqToHom (congrArg D h) else 0
  refine ⟨Sigma.desc p, Sigma.ι D n, ?_, ?_⟩
  · apply colimit.hom_ext
    rintro ⟨m⟩
    change Sigma.ι D m ≫ Sigma.desc p ≫ Sigma.ι D n = Sigma.ι D m ≫ 𝟙 _
    by_cases h : m = n
    · subst m
      simp [p]
    · exact (hz m h).eq_of_src _ _
  · rw [Sigma.ι_desc]
    simp [p]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem sum_isZero (D : ℕ → C) (hz : ∀ n, IsZero (D n)) :
    IsZero (∐ D) := by
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  rintro ⟨n⟩
  exact (hz n).eq_of_src _ _

end Sums

/-- The direct sum has at most one nonzero cohomology summand in each degree. -/
private abbrev P : CochainComplex (ModuleCat.{0} A) ℤ := sumComplex K

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem fst_of_mem (a : A) (ha : a ∈ I ⊔ J) :
    ∃ r : R, fstA a = PowerSeries.X * r := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨fstA r, ?_⟩
  rw [map_add, fst_eps_mul, zero_add, map_mul]
  rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem complete_P : DerivedComplete (I ⊔ J) P := by
  intro a ha k
  by_cases h : ∃ n : ℕ, k = (n : ℤ)
  · obtain ⟨n, rfl⟩ := h
    let e := sum_homology K (n : ℤ) ≪≫
      one_nonzero_iso (fun (m : ℕ) => (K m).homology n) n
        (fun m hm => K_homology_off m n (by exact_mod_cast Ne.symm hm)) ≪≫ K_homology_at n
    apply tower_transport e.toLinearEquiv.symm a
    obtain ⟨r, hr⟩ := fst_of_mem a ha
    change Function.Bijective (towerDifference (N := R) (fstA a))
    rw [hr]
    exact powerSeries_tower r
  · have hzero := sum_isZero (fun n => (K n).homology k)
      (fun n => K_homology_off n k (fun he => h ⟨n, he⟩))
    have hz := (sum_homology K k).isZero_iff.2 hzero
    letI := ModuleCat.subsingleton_of_isZero hz
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun s => ⟨s, Subsingleton.elim _ _⟩⟩

private abbrev F := @ModuleCat.extendScalars.{0, 0, 0} A (A ⧸ I)
  (inferInstance : CommRing A) (Ideal.Quotient.commRing I) (Ideal.Quotient.mk I)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem q_eps : q eps = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self eps)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem baseChange_epsMap : F.map epsMap = 0 := by
  refine @ModuleCat.ExtendScalars.hom_ext A (A ⧸ I) _ (Ideal.Quotient.commRing I)
    (Ideal.Quotient.mk I) AMod (F.obj AMod) (F.map epsMap) 0 ?_
  intro m
  letI : Module A Q := q.toModule
  change ((1 : Q) ⊗ₜ[A] (eps • (m : A))) = 0
  have he : eps • (1 : Q) = 0 := by
    change q eps * 1 = 0
    exact (mul_one (q eps)).trans q_eps
  have hbal : TensorProduct.tmul A (eps • (1 : Q)) (m : A) =
      TensorProduct.tmul A (1 : Q) (eps • (m : A)) :=
    Quotient.sound' (AddConGen.Rel.of _ _ (TensorProduct.Eqv.of_smul eps (1 : Q) (m : A)))
  calc
    _ = TensorProduct.tmul A (eps • (1 : Q)) (m : A) := hbal.symm
    _ = 0 := by
      rw [he]
      exact TensorProduct.zero_tmul (R := A) Q (m : A)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem baseChange_K_d (n : ℕ) (i j : ℤ) :
    F.map ((K n).d i j) = 0 := by
  by_cases hi : ∃ k, (embedding n).f k = i
  · by_cases hj : ∃ l, (embedding n).f l = j
    · obtain ⟨k, hk⟩ := hi
      obtain ⟨l, hl⟩ := hj
      rw [resolution.extend_d_eq (embedding n) hk hl]
      by_cases h : k = l + 1
      · subst k
        simp only [ChainComplex.of_d, Functor.map_comp, baseChange_epsMap, zero_comp, comp_zero]
      · have hz : resolution.d k l = 0 := resolution.shape k l (fun hrel => h hrel.symm)
        rw [hz]
        simp
    · have hz := resolution.isZero_extend_X (embedding n) j (fun l hl => hj ⟨l, hl⟩)
      rw [hz.eq_of_tgt ((K n).d i j) 0, Functor.map_zero]
  · have hz := resolution.isZero_extend_X (embedding n) i (fun k hk => hi ⟨k, hk⟩)
    rw [hz.eq_of_src ((K n).d i j) 0, Functor.map_zero]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem baseChange_d (i j : ℤ) : (quotientBaseChange I P).d i j = 0 := by
  change F.map (P.d i j) = 0
  let D := (familyComplex K).X i
  let hc := isColimitOfPreserves F (colimit.isColimit D)
  apply hc.hom_ext
  intro n
  change F.map (colimit.ι D n) ≫ F.map (P.d i j) = F.map (colimit.ι D n) ≫ 0
  rw [comp_zero]
  change F.map ((sumInclusion K n.as).f i) ≫ F.map (P.d i j) = 0
  rw [← F.map_comp]
  rw [(sumInclusion K n.as).comm i j, F.map_comp, baseChange_K_d, zero_comp]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def baseChange_A : F.obj AMod ≅ ModuleCat.of Q Q := by
  exact (TensorProduct.AlgebraTensorModule.rid A Q Q).toModuleIso

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def degreeZero (n : ℕ) : (K n).X 0 ≅ AMod :=
  resolution.extendXIso (embedding n) (i := n) (by change (n : ℤ) - n = 0; simp)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def quotient_homology :
    (quotientBaseChange I P).homology 0 ≅ ModuleCat.of Q (ℕ →₀ Q) := by
  let D := (familyComplex K).X 0
  let S := (quotientBaseChange I P).sc 0
  change S.homology ≅ _
  refine (ShortComplex.HomologyData.ofZeros S (baseChange_d _ _) (baseChange_d _ _)).left.homologyIso ≪≫ ?_
  change F.obj (colimit D) ≅ _
  let E := Discrete.functor (fun _ : ℕ => ModuleCat.of Q Q)
  let e : D ⋙ F ≅ E := Discrete.natIso (fun n =>
    F.mapIso (degreeZero n.as) ≪≫ baseChange_A)
  refine preservesColimitIso F D ≪≫ HasColimit.isoOfNatIso e ≪≫ ?_
  exact (colimit.isColimit E).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Q Q ℕ)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private def qToR : Q →+* R := Ideal.Quotient.lift I fstA (by
  intro a ha
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
  exact fst_eps_mul s)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem finsupp_not_surjective :
    ¬ Function.Surjective (towerDifference (N := ℕ →₀ Q) (q t)) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := h (fun n => Finsupp.single n 1)
  have heq (n j : ℕ) :
      qToR (s n j) = (if j = n then 1 else 0) + PowerSeries.X * qToR (s (n + 1) j) := by
    have hh := congrArg (fun f : ℕ → ℕ →₀ Q => qToR (f n j)) hs
    change qToR ((s n - (q t) • s (n + 1)) j) = qToR (Finsupp.single n 1 j) at hh
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, map_mul] at hh
    change qToR (s n j) - PowerSeries.X * qToR (s (n + 1) j) =
      qToR (Finsupp.single n 1 j) at hh
    rw [Finsupp.single_apply] at hh
    by_cases hj : n = j
    · subst j
      simpa [add_comm] using sub_eq_iff_eq_add.mp hh
    · simpa [hj, Ne.symm hj, add_comm] using sub_eq_iff_eq_add.mp hh
  have hcoeff (d n : ℕ) : coeff d (qToR (s n (n + d))) = 1 := by
    induction d generalizing n with
    | zero => simp [heq n n]
    | succ d ih =>
      rw [heq n (n + (d + 1)), if_neg (by omega), zero_add, coeff_succ_X_mul]
      rw [show n + (d + 1) = n + 1 + d by omega]
      exact ih (n + 1)
  have hall (n : ℕ) : n ∈ (s 0).support := by
    apply Finsupp.mem_support_iff.mpr
    intro hn
    have hh := hcoeff n 0
    rw [zero_add, hn, map_zero, map_zero] at hh
    exact zero_ne_one hh
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s 0).support
  exact hn (hall n)

end

end OMA.P_mo_446795

open OMA.S_mo_446795 OMA.P_mo_446795 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446795.main) := by
  intro h
  have hc := h A I J (Submodule.fg_span_singleton eps) (Submodule.fg_span_singleton t)
    P (sum_kProjective K K_kProjective) complete_P
  have hm : q t ∈ J.map q := Ideal.mem_map_of_mem q (Ideal.mem_span_singleton_self t)
  exact finsupp_not_surjective (tower_transport quotient_homology.toLinearEquiv _ (hc _ hm 0)).2
