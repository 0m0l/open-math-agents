import OMAStatements.S_mo_260137

/-!
Let `D = 𝔽₂[[u]]` and adjoin a sequence of roots `xₙ` with `xₙ² = u xₙ`.
The resulting ring is a filtered union of Noetherian rings with free transition maps,
and its localization `R` at the common residue map to `𝔽₂` is coherent.
The branch sending every `xₙ` to zero gives a prime localization `B` of `R`,
generated over `R` by `1/u`. The kernel of `R[X] → B` contains the regular
polynomial `uX - 1`. Every finite set of kernel elements vanishes on a branch
with a sufficiently late `xₙ` sent to `u`, so the kernel is infinitely generated
and cannot be projective.
-/

noncomputable section

open Polynomial TensorProduct
open scoped nonZeroDivisors TensorProduct

namespace OMA.Mo260137

private theorem projective_ideal_fg {S : Type} [CommRing S] (I : Ideal S)
    (s : S) (hs : s ∈ I) (hreg : s ∈ S⁰) (hp : Module.Projective S I) : I.FG := by
  classical
  obtain ⟨i, hi⟩ := hp
  let z : I := ⟨s, hs⟩
  let T := (i z).support
  let generators : Finset S := T.image fun (k : I) => k.val
  refine ⟨generators, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro a ha
    have hm : a ∈ T.image (fun (k : I) => k.val) := by
      exact Finset.mem_coe.mp (by simpa only [generators] using ha)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact hk ▸ k.property
  · intro a ha
    let y : I := ⟨a, ha⟩
    have hsupp : (i y).support ⊆ T := by
      intro k hk
      by_contra hn
      have hz : i z k = 0 := Finsupp.notMem_support_iff.mp hn
      have he : s • y = a • z := Subtype.ext (mul_comm s a)
      have hh := congrArg (fun w : I => i w k) he
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hz, mul_zero] at hh
      exact (Finsupp.mem_support_iff.mp hk) ((mul_left_mem_nonZeroDivisors_eq_zero_iff hreg).mp hh)
    have hmem : ∀ k ∈ (i y).support, (i y k) * (k : S) ∈ Ideal.span (↑generators : Set S) := by
      intro k hk
      apply Ideal.mul_mem_left
      apply Ideal.subset_span
      apply Finset.mem_coe.mpr
      show k.val ∈ generators
      exact (Finset.mem_image (s := T) (f := fun (k : I) => k.val)).mpr ⟨k, hsupp hk, rfl⟩
    have hsum : a = ∑ k ∈ (i y).support, i y k * (k : S) := by
      have e := congrArg (fun w : I => (w : S)) (hi y)
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_smul, smul_eq_mul] using e.symm
    rw [hsum]
    exact Submodule.sum_mem _ hmem

private theorem polynomial_regular {S : Type} [CommRing S] (t : S) :
    C t * X - 1 ∈ S[X]⁰ := by
  apply Polynomial.mem_nonzeroDivisors_of_coeff_mem (n := 0)
  simpa only [coeff_sub, coeff_mul_X_zero, coeff_one_zero, zero_sub] using
    (show -(1 : S) ∈ S⁰ from (isUnit_one.neg).mem_nonZeroDivisors)

private abbrev D := PowerSeries (ZMod 2)
private abbrev u : D := PowerSeries.X

private def quad {S : Type} [CommRing S] (t : S) : S[X] := X ^ 2 - C t * X

private lemma quad_monic {S : Type} [CommRing S] (t : S) : (quad t).Monic := by
  nontriviality S
  apply Monic.sub_of_left (monic_X_pow 2)
  calc
    degree (C t * X) ≤ (1 : WithBot ℕ) := by
      simpa using degree_C_mul_X_le (a := t)
    _ < degree ((X : S[X]) ^ 2) := by simp

private abbrev stages : ℕ → Σ S : CommRingCat, S
  | 0 => ⟨CommRingCat.of D, u⟩
  | n + 1 =>
    let s := stages n
    ⟨CommRingCat.of (AdjoinRoot (quad s.2)), AdjoinRoot.of (quad s.2) s.2⟩

private abbrev A (n : ℕ) : Type := (stages n).1
private abbrev t (n : ℕ) : A n := (stages n).2

private def step (n : ℕ) : A n →+* A (n+1) :=
  AdjoinRoot.of (quad (t n))

private def x (n : ℕ) : A (n+1) := AdjoinRoot.root (quad (t n))

private def trans (n m : ℕ) (h : n ≤ m) : A n →+* A m :=
  Nat.leRecOn h (fun {k} f => (step k).comp f) (RingHom.id (A n))

private lemma trans_succ {n m : ℕ} (h : n ≤ m) :
    trans n (m+1) (h.trans (Nat.le_succ m)) = (step m).comp (trans n m h) :=
  Nat.leRecOn_succ h _

private lemma trans_self (n : ℕ) : trans n n le_rfl = RingHom.id (A n) :=
  Nat.leRecOn_self _

private lemma trans_comp {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) :
    (trans m k h').comp (trans n m h) = trans n k (h.trans h') := by
  induction h' with
  | refl => rw [trans_self, RingHom.id_comp]
  | step h' ih => rw [trans_succ h', trans_succ (h.trans h'), RingHom.comp_assoc, ih]

private instance : DirectedSystem A (trans · · ·) where
  map_self := fun {n} a => DFunLike.congr_fun (trans_self n) a
  map_map := fun {_ _ _} h h' a => DFunLike.congr_fun (trans_comp h h') a

private abbrev L := DirectLimit A trans
private def inc (n : ℕ) : A n →+* L := DirectLimit.Ring.of A trans n

private lemma inc_trans {n m : ℕ} (h : n ≤ m) (a : A n) :
    inc m (trans n m h a) = inc n a :=
  DirectLimit.Ring.of_f h a

private lemma trans_param {n m : ℕ} (h : n ≤ m) : trans n m h (t n) = t m := by
  induction h with
  | refl => rw [trans_self]; rfl
  | step h ih => rw [trans_succ h, RingHom.comp_apply, ih]; rfl

private lemma inc_param (n : ℕ) : inc n (t n) = inc 0 u := by
  rw [← trans_param (Nat.zero_le n), inc_trans]

private lemma root_relation (n : ℕ) :
    x n * x n = step n (t n) * x n := by
  have h := AdjoinRoot.eval₂_root (quad (t n))
  change (quad (t n)).eval₂ (step n) (x n) = 0 at h
  simpa [quad, pow_two, sub_eq_zero] using h

private def specialize (b : ℕ → Bool) : (n : ℕ) → A n →+* D
  | 0 => RingHom.id D
  | n + 1 => by
    let f := specialize b n
    let a := if b n then f (t n) else 0
    exact AdjoinRoot.lift f a (by
      change (quad (t n)).eval₂ f a = 0
      cases hb : b n <;> simp [quad, a, hb, pow_two])

private lemma specialize_step (b : ℕ → Bool) (n : ℕ) :
    (specialize b (n+1)).comp (step n) = specialize b n := by
  rw [specialize]
  exact AdjoinRoot.lift_comp_of _

private lemma specialize_trans (b : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    (specialize b m).comp (trans n m h) = specialize b n := by
  induction h with
  | refl => rw [trans_self, RingHom.comp_id]
  | step h ih => rw [trans_succ h, ← RingHom.comp_assoc, specialize_step, ih]

private lemma specialize_param (b : ℕ → Bool) (n : ℕ) : specialize b n (t n) = u := by
  rw [← trans_param (Nat.zero_le n)]
  exact DFunLike.congr_fun (specialize_trans b (Nat.zero_le n)) u

private lemma specialize_root (b : ℕ → Bool) (n : ℕ) :
    specialize b (n+1) (x n) = if b n then u else 0 := by
  rw [specialize]
  dsimp only [x]
  rw [AdjoinRoot.lift_root, specialize_param]

private def evalL (b : ℕ → Bool) : L →+* D :=
  DirectLimit.Ring.lift A trans D (specialize b) fun _ _ h a =>
    DFunLike.congr_fun (specialize_trans b h) a

private lemma evalL_inc (b : ℕ → Bool) (n : ℕ) (a : A n) :
    evalL b (inc n a) = specialize b n a := rfl

private lemma step_injective (n : ℕ) : Function.Injective (step n) := by
  let f : A (n+1) →+* A n :=
    AdjoinRoot.lift (RingHom.id _) 0 (by simp [quad])
  have hf : f.comp (step n) = RingHom.id _ := AdjoinRoot.lift_comp_of _
  exact Function.LeftInverse.injective (g := f) (fun a => DFunLike.congr_fun hf a)

private lemma trans_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (trans n m h) := by
  induction h with
  | refl => rw [trans_self]; exact fun _ _ hab => hab
  | step h ih => rw [trans_succ h]; exact (step_injective _).comp ih

private lemma inc_injective (n : ℕ) : Function.Injective (inc n) := by
  intro a b hab
  obtain ⟨m, h, h', e⟩ := Quotient.exact hab
  exact trans_injective h e

private lemma stage_noetherian (n : ℕ) : IsNoetherianRing (A n) := by
  induction n with
  | zero => exact inferInstanceAs (IsNoetherianRing D)
  | succ n ih =>
    let : IsNoetherianRing (A n) := ih
    change IsNoetherianRing ((A n)[X] ⧸ Ideal.span {quad (t n)})
    infer_instance

private lemma trans_flat {n m : ℕ} (h : n ≤ m) : (trans n m h).Flat := by
  induction h with
  | refl => rw [trans_self]; exact RingHom.Flat.id _
  | @step m h ih =>
    rw [trans_succ h]
    apply ih.comp
    change (algebraMap (A m) (AdjoinRoot (quad (t m)))).Flat
    rw [RingHom.flat_algebraMap_iff]
    have := (quad_monic (t m)).free_adjoinRoot
    infer_instance

private lemma exists_stage_finset (s : Finset L) (n : ℕ) :
    ∃ m ≥ n, ∀ a ∈ s, ∃ b : A m, inc m b = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨n, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, hs⟩ := ih
    obtain ⟨k, b, hb⟩ := DirectLimit.exists_eq_mk (f := trans) a
    change a = inc k b at hb
    refine ⟨max m k, hm.trans (le_max_left _ _), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨trans k _ (le_max_right _ _) b, (inc_trans _ _).trans hb.symm⟩
    · obtain ⟨c, hc⟩ := hs z hz
      exact ⟨trans m _ (le_max_left _ _) c, (inc_trans _ _).trans hc⟩

set_option maxHeartbeats 1500000 in
private lemma inc_flat (n : ℕ) : (inc n).Flat := by
  classical
  let : Algebra (A n) L := (inc n).toAlgebra
  change Module.Flat (A n) L
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f a ha
  change ∑ i, inc n (f i) * a i = 0 at ha
  obtain ⟨m, hm, h⟩ := exists_stage_finset (Finset.univ.image a) n
  choose b hb using fun j => h (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))
  let : Algebra (A n) (A m) := (trans n m hm).toAlgebra
  have : Module.Flat (A n) (A m) := trans_flat hm
  have hrel : ∑ i, f i • b i = 0 := by
    change ∑ i, trans n m hm (f i) * b i = 0
    apply inc_injective m
    simpa only [map_sum, map_zero, map_mul, inc_trans, hb] using ha
  obtain ⟨k, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := b) hrel
  refine ⟨k, c, fun j => inc m (y j), ?_, hc⟩
  intro j
  have e : b j = ∑ i, trans n m hm (c j i) * y i := hy j
  change a j = ∑ i, inc n (c j i) * inc m (y i)
  simpa only [map_sum, map_mul, inc_trans, hb] using congrArg (inc m) e

private abbrev zeroChoice : ℕ → Bool := fun _ => false
private def residueL (b : ℕ → Bool) : L →+* ZMod 2 :=
  PowerSeries.constantCoeff.comp (evalL b)

private def maximal : Ideal L := RingHom.ker (residueL zeroChoice)
private instance : maximal.IsPrime := RingHom.ker_isPrime _
private abbrev R := Localization.AtPrime maximal

private def incl (n : ℕ) : A n →+* R := (algebraMap L R).comp (inc n)

private lemma incl_flat (n : ℕ) : (incl n).Flat :=
  (inc_flat n).comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R maximal.primeCompl))

private lemma exists_fraction_stage (f : Finset R) :
    ∃ n, ∀ r ∈ f, ∃ a s : A n, inc n s ∈ maximal.primeCompl ∧ r * incl n s = incl n a := by
  classical
  have h : ∀ r : R, ∃ (a : L) (s : maximal.primeCompl),
      r * algebraMap L R s = algebraMap L R a := by
    intro r
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj maximal.primeCompl r
    exact ⟨a, s, h⟩
  choose a s hs using h
  obtain ⟨n, _, hn⟩ := exists_stage_finset
    ((f.image a) ∪ (f.image fun r => (s r : L))) 0
  refine ⟨n, fun r hr => ?_⟩
  obtain ⟨a', ha'⟩ := hn (a r) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  obtain ⟨s', hs'⟩ := hn (s r) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  refine ⟨a', s', hs' ▸ ?_, ?_⟩
  · exact (s r).property
  · simpa only [incl, RingHom.comp_apply, ha', hs'] using hs r

private lemma finitePresentation_map {S T : Type} [CommRing S] [CommRing T]
    [Algebra S T] [Module.Flat S T] [IsNoetherianRing S] (K : Ideal S) :
    Module.FinitePresentation T (K.map (algebraMap S T)) := by
  let e := AlgebraTensorModule.rid S T T
  have he : (K.baseChange T).map e.toLinearMap = K.map (algebraMap S T) := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span, Ideal.map]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [e, Algebra.smul_def]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨1 ⊗ₜ[S] y, ⟨y, hy, rfl⟩, by simp [e, Algebra.smul_def]⟩
  have := Module.finitePresentation_of_finite S K
  exact Module.FinitePresentation.of_equiv
    ((Submodule.toBaseChange.toLinearEquiv T K).trans (e.ofSubmodules _ _ he))

set_option maxHeartbeats 1500000 in
private lemma coherent : OMA.S_mo_260137.IsCoherentRing R := by
  classical
  intro J hJ
  obtain ⟨T, rfl⟩ := hJ
  obtain ⟨n, hn⟩ := exists_fraction_stage T
  choose a s hs ha using fun r : T => hn r r.property
  let K : Ideal (A n) := Ideal.span (Set.range a)
  have he : K.map (incl n) = Ideal.span (↑T : Set R) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      rw [← ha r]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span r.property)
    · apply Ideal.span_le.mpr
      intro r hr
      have hh : r * incl n (s ⟨r, hr⟩) ∈ Ideal.span (incl n '' Set.range a) := by
        rw [ha ⟨r, hr⟩]
        exact Ideal.subset_span ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
      have hu : IsUnit (incl n (s ⟨r, hr⟩)) :=
        IsLocalization.map_units R ⟨_, hs ⟨r, hr⟩⟩
      obtain ⟨v, hv⟩ := hu
      have hh' := Ideal.mul_mem_right (↑v⁻¹ : R) _ hh
      change r ∈ Ideal.span (incl n '' Set.range a)
      simpa only [← hv, mul_assoc, Units.mul_inv, mul_one] using hh'
  rw [← he]
  let : Algebra (A n) R := (incl n).toAlgebra
  have : Module.Flat (A n) R := incl_flat n
  have : IsNoetherianRing (A n) := stage_noetherian n
  exact finitePresentation_map K

private lemma specialize_agree {b c : ℕ → Bool} (n : ℕ) (h : ∀ i < n, b i = c i) :
    specialize b n = specialize c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AdjoinRoot.ringHom_ext
    · change (specialize b (n+1)).comp (step n) =
        (specialize c (n+1)).comp (step n)
      rw [specialize_step, specialize_step, ih fun i hi => h i (by omega)]
    · change specialize b (n+1) (x n) = specialize c (n+1) (x n)
      rw [specialize_root, specialize_root, h n (Nat.lt_succ_self n)]

private lemma residue_stage (b : ℕ → Bool) (n : ℕ) :
    PowerSeries.constantCoeff.comp (specialize b n) =
      PowerSeries.constantCoeff.comp (specialize zeroChoice n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AdjoinRoot.ringHom_ext
    · change (PowerSeries.constantCoeff.comp (specialize b (n+1))).comp (step n) =
        (PowerSeries.constantCoeff.comp (specialize zeroChoice (n+1))).comp (step n)
      rw [RingHom.comp_assoc, RingHom.comp_assoc, specialize_step, specialize_step, ih]
    · change PowerSeries.constantCoeff (specialize b (n+1) (x n)) =
        PowerSeries.constantCoeff (specialize zeroChoice (n+1) (x n))
      rw [specialize_root, specialize_root]
      cases b n <;> simp [zeroChoice, u]

private lemma residue_eq (b : ℕ → Bool) : residueL b = residueL zeroChoice := by
  apply DirectLimit.Ring.hom_ext
  intro n
  exact residue_stage b n

private def evalR (b : ℕ → Bool) : R →+* D :=
  IsLocalization.lift (M := maximal.primeCompl) (g := evalL b) fun d => by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change residueL b d ≠ 0
    rw [residue_eq]
    exact d.property

private lemma evalR_incl (b : ℕ → Bool) (n : ℕ) (a : A n) :
    evalR b (incl n a) = specialize b n a := by
  unfold evalR incl
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

private def prime : Ideal L := RingHom.ker (evalL zeroChoice)
private instance : prime.IsPrime := RingHom.ker_isPrime _
private abbrev B := Localization.AtPrime prime

private lemma compl_le : maximal.primeCompl ≤ prime.primeCompl := by
  intro a ha hp
  apply ha
  change PowerSeries.constantCoeff (evalL zeroChoice a) = 0
  change evalL zeroChoice a = 0 at hp
  rw [hp, map_zero]

private instance : Algebra R B :=
  IsLocalization.localizationAlgebraOfSubmonoidLe R B _ _ compl_le

private instance : IsScalarTower L R B :=
  IsLocalization.localization_isScalarTower_of_submonoid_le R B _ _ compl_le

private lemma flat_B : Module.Flat R B := by
  have := IsLocalization.isLocalization_of_submonoid_le R B _ _ compl_le
  exact IsLocalization.flat B (prime.primeCompl.map (algebraMap L R))

private def baseB : D →+* B := (algebraMap L B).comp (inc 0)
private def tR : R := incl 0 u
private def xnR (n : ℕ) : R := incl (n+1) (x n)

private lemma baseB_u_isUnit : IsUnit (baseB u) := by
  apply IsLocalization.map_units B (⟨inc 0 u, ?_⟩ : prime.primeCompl)
  change evalL zeroChoice (inc 0 u) ≠ 0
  exact PowerSeries.X_ne_zero

private lemma B_root_zero (n : ℕ) : algebraMap L B (inc (n+1) (x n)) = 0 := by
  let a := inc (n+1) (x n)
  let d := inc 0 u - a
  have hd : d ∈ prime.primeCompl := by
    change evalL zeroChoice d ≠ 0
    rw [show d = inc 0 u - inc (n+1) (x n) from rfl, map_sub, evalL_inc, evalL_inc,
      specialize_root]
    simp [specialize, zeroChoice, u]
  have hz : d * a = 0 := by
    have e := congrArg (inc (n+1)) (root_relation n)
    have ht : inc (n+1) (step n (t n)) = inc 0 u := inc_param (n+1)
    rw [map_mul, map_mul, ht] at e
    change (inc 0 u - a) * a = 0
    rw [sub_mul, ← e, sub_self]
  have hu := IsLocalization.map_units B (⟨d, hd⟩ : prime.primeCompl)
  apply (mul_left_mem_nonZeroDivisors_eq_zero_iff hu.mem_nonZeroDivisors).mp
  rw [← map_mul, hz, map_zero]

private lemma B_stage (n : ℕ) :
    (algebraMap L B).comp (inc n) = baseB.comp (specialize zeroChoice n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply AdjoinRoot.ringHom_ext
    · change ((algebraMap L B).comp (inc (n+1))).comp (step n) =
        (baseB.comp (specialize zeroChoice (n+1))).comp (step n)
      have hi : (inc (n+1)).comp (step n) = inc n := by
        apply RingHom.ext
        intro a
        have e := inc_trans (Nat.le_succ n) a
        rw [trans_succ (n := n) (m := n) le_rfl, trans_self, RingHom.comp_id] at e
        exact e
      rw [RingHom.comp_assoc, RingHom.comp_assoc, specialize_step, hi, ih]
    · change algebraMap L B (inc (n+1) (x n)) =
        baseB (specialize zeroChoice (n+1) (x n))
      rw [B_root_zero, specialize_root]
      simp [zeroChoice]

private lemma B_evalL (a : L) : algebraMap L B a = baseB (evalL zeroChoice a) := by
  induction a using DirectLimit.induction with
  | _ n a => exact DFunLike.congr_fun (B_stage n) a

private lemma alt_zero : baseB.comp (evalR zeroChoice) = algebraMap R B := by
  apply IsLocalization.ringHom_ext maximal.primeCompl
  apply RingHom.ext
  intro a
  change baseB (evalR zeroChoice (algebraMap L R a)) = algebraMap R B (algebraMap L R a)
  rw [← IsScalarTower.algebraMap_apply L R B, B_evalL]
  unfold evalR
  rw [IsLocalization.lift_eq]

private def v : B := ↑baseB_u_isUnit.unit⁻¹

private lemma tR_mul_v : algebraMap R B tR * v = 1 := by
  change algebraMap R B (algebraMap L R (inc 0 u)) * v = 1
  rw [← IsScalarTower.algebraMap_apply L R B]
  change baseB u * v = 1
  rw [← baseB_u_isUnit.unit_spec]
  exact Units.mul_inv _

private def f : R[X] →ₐ[R] B := aeval v

set_option maxHeartbeats 1500000 in
private lemma f_surj : Function.Surjective f := by
  intro z
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj prime.primeCompl z
  let g := evalL zeroChoice (d : L)
  have hg : g ≠ 0 := d.prop
  obtain ⟨w, hw⟩ := PowerSeries.isUnit_divided_by_X_pow_order hg
  let k := g.order.toNat
  have hd : (u ^ k) * (w : D) = g := by
    rw [hw]
    exact PowerSeries.X_pow_order_mul_divXPowOrder
  have hdB : algebraMap L B d = baseB u ^ k * baseB (w : D) := by
    calc
      algebraMap L B d = baseB g := B_evalL d
      _ = baseB (u ^ k * (w : D)) := congrArg baseB hd.symm
      _ = _ := by rw [map_mul, map_pow]
  refine ⟨C (incl 0 (evalL zeroChoice a * (↑w⁻¹ : D))) * X ^ k, ?_⟩
  have hunit := IsLocalization.map_units B d
  apply (IsUnit.mul_left_inj hunit).mp
  change z * algebraMap L B d = algebraMap L B a at h
  rw [h]
  rw [map_mul f, map_pow f]
  simp only [f, aeval_C, aeval_X]
  rw [show ∀ s : D, algebraMap R B (incl 0 s) = baseB s from
    fun s => (IsScalarTower.algebraMap_apply L R B (inc 0 s)).symm]
  rw [B_evalL a, hdB, map_mul baseB]
  have huv : baseB u * v = 1 := by
    rw [← show algebraMap R B tR = baseB u from
      (IsScalarTower.algebraMap_apply L R B (inc 0 u)).symm]
    exact tR_mul_v
  have hpow : v ^ k * baseB u ^ k = 1 := by
    rw [← mul_pow, mul_comm v, huv, one_pow]
  have hinv : baseB (↑w⁻¹ : D) * baseB (w : D) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  calc
    baseB (evalL zeroChoice a) * baseB (↑w⁻¹ : D) * v ^ k *
        (baseB u ^ k * baseB (w : D)) =
      baseB (evalL zeroChoice a) * (baseB (↑w⁻¹ : D) * baseB (w : D)) *
        (v ^ k * baseB u ^ k) := by ring
    _ = _ := by rw [hinv, hpow, mul_one, mul_one]

private def kernel : Ideal R[X] := RingHom.ker f.toRingHom

private lemma flat_quotient_of_surj {S P Q : Type} [CommRing S] [CommRing P] [CommRing Q]
    [Algebra S P] [Algebra S Q] (φ : P →ₐ[S] Q) (hφ : Function.Surjective φ)
    (hQ : Module.Flat S Q) : Module.Flat S (P ⧸ RingHom.ker φ) :=
  Module.Flat.of_linearEquiv (Ideal.quotientKerAlgEquivOfSurjective (f := φ) hφ).toLinearEquiv

private def alt (b : ℕ → Bool) : R →+* B := baseB.comp (evalR b)

private lemma alt_incl_agree (n : ℕ) {b : ℕ → Bool}
    (h : ∀ i < n, b i = false) (a : A n) :
    alt b (incl n a) = algebraMap R B (incl n a) := by
  rw [← alt_zero]
  change baseB (evalR b (incl n a)) = baseB (evalR zeroChoice (incl n a))
  rw [evalR_incl, evalR_incl, specialize_agree n h]

set_option maxHeartbeats 1500000 in
private lemma kernel_not_fg : ¬ kernel.FG := by
  classical
  rintro ⟨T, hT⟩
  let U : Finset R := T.biUnion fun p => p.support.image p.coeff
  obtain ⟨n, hn⟩ := exists_fraction_stage U
  let b : ℕ → Bool := fun i => decide (i = n)
  have hb : ∀ i < n, b i = false := by
    intro i hi
    simp [b, Nat.ne_of_lt hi]
  have hU (r : R) (hr : r ∈ U) : alt b r = algebraMap R B r := by
    obtain ⟨a, s, hs, h⟩ := hn r hr
    have hu : IsUnit (algebraMap R B (incl n s)) :=
      (IsLocalization.map_units R (⟨inc n s, hs⟩ : maximal.primeCompl)).map (algebraMap R B)
    apply hu.mul_left_injective
    calc
      alt b r * algebraMap R B (incl n s) = alt b (r * incl n s) := by
        rw [map_mul, alt_incl_agree n hb]
      _ = algebraMap R B (incl n a) := by rw [h, alt_incl_agree n hb]
      _ = _ := by rw [← h, map_mul]
  let g : R[X] →+* B := eval₂RingHom (alt b) v
  have hle : kernel ≤ RingHom.ker g := by
    rw [← hT]
    apply Ideal.span_le.mpr
    intro p hp
    have hp' : p ∈ T := Finset.mem_coe.mp hp
    have hmap : p.map (alt b) = p.map (algebraMap R B) := by
      ext k
      rw [coeff_map, coeff_map]
      by_cases hk : k ∈ p.support
      · apply hU
        exact Finset.mem_biUnion.mpr ⟨p, hp', Finset.mem_image_of_mem _ hk⟩
      · rw [notMem_support_iff.mp hk, map_zero, map_zero]
    have hpk : f p = 0 := by
      have hpk : p ∈ kernel := hT ▸ Ideal.subset_span hp
      exact hpk
    change p.eval₂ (alt b) v = 0
    rw [eval₂_eq_eval_map, hmap, ← eval₂_eq_eval_map]
    exact hpk
  have hx : C (xnR n) ∈ kernel := by
    change f (C (xnR n)) = 0
    simp only [f, aeval_C]
    change algebraMap R B (algebraMap L R (inc (n+1) (x n))) = 0
    rw [← IsScalarTower.algebraMap_apply L R B, B_root_zero]
  have hh : g (C (xnR n)) = 0 := hle hx
  change (C (xnR n)).eval₂ (alt b) v = 0 at hh
  rw [eval₂_C] at hh
  change baseB (evalR b (incl (n+1) (x n))) = 0 at hh
  rw [evalR_incl, specialize_root] at hh
  simp only [b, decide_true, ite_true] at hh
  exact baseB_u_isUnit.ne_zero hh

set_option maxHeartbeats 1500000 in
private lemma kernel_not_projective : ¬ Module.Projective R[X] kernel := by
  intro hp
  apply kernel_not_fg
  apply projective_ideal_fg kernel (C tR * X - 1) _ (polynomial_regular tR) hp
  change f (C tR * X - 1) = 0
  simp [f, tR_mul_v]

set_option maxHeartbeats 1500000 in
private lemma rejectCriterion {S P : Type} [CommRing S] [CommRing P] [Algebra S P]
    (hloc : IsLocalRing S)
    (hc : OMA.S_mo_260137.IsCoherentRing S)
    (φ : S[X] →ₐ[S] P) (hφ : Function.Surjective φ) (hP : Module.Flat S P)
    (hproj : ¬ Module.Projective S[X] (RingHom.ker φ)) :
    ¬ (type_of% @OMA.S_mo_260137.main) := by
  intro h
  apply hproj
  have hflat := flat_quotient_of_surj (S := S) (P := S[X]) (Q := P) φ hφ hP
  exact ((@h S _ hloc hc (RingHom.ker φ)).mp hflat).1

end OMA.Mo260137

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260137.main) := by
  open OMA.Mo260137 in
  exact rejectCriterion (S := R) (P := B) (Localization.AtPrime.isLocalRing (P := maximal))
    coherent f f_surj flat_B kernel_not_projective
