import OMAStatements.S_mo_260137

namespace OMACounter
open OMA.S_mo_260137
open scoped TensorProduct

lemma fpMap {D S : Type*} [CommRing D] [CommRing S] [Algebra D S] [Module.Flat D S]
    (J : Ideal D) [Module.FinitePresentation D J] :
    Module.FinitePresentation S (J.map (algebraMap D S)) := by
  let K := J.map (algebraMap D S)
  let g : S ⊗[D] J →ₗ[S] S := (TensorProduct.AlgebraTensorModule.rid D S S).toLinearMap ∘ₗ
    J.subtype.baseChange S
  have gt (s : S) (j : J) : g (s ⊗ₜ[D] j) = s * algebraMap D S j := by
    simp [g, Algebra.smul_def, mul_comm]
  have hg : Function.Injective g := by
    have hi : Function.Injective (J.subtype.lTensor S) :=
      Module.Flat.lTensor_preserves_injective_linearMap J.subtype Subtype.val_injective
    exact (TensorProduct.AlgebraTensorModule.rid D S S).injective.comp hi
  have hr : LinearMap.range g = K := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      induction x using TensorProduct.induction_on with
      | zero => simpa using K.zero_mem
      | tmul s j => rw [gt]; exact K.mul_mem_left _ (Ideal.mem_map_of_mem _ j.property)
      | add x y hx hy => rw [map_add]; exact K.add_mem hx hy
    · apply Ideal.map_le_iff_le_comap.mpr
      intro j hj
      exact ⟨1 ⊗ₜ[D] (⟨j,hj⟩ : J), by rw [gt, one_mul]⟩
  let e : S ⊗[D] J ≃ₗ[S] K := (LinearEquiv.ofInjective g hg).trans
    (LinearEquiv.ofEq _ _ hr)
  let f : J →ₗ[D] K := e.toLinearMap.restrictScalars D ∘ₗ TensorProduct.mk D S J 1
  exact FinitePresentation.of_isBaseChange f (IsBaseChange.of_equiv e (fun _ => rfl))

lemma localCoherent {D S : Type} [CommRing D] [CommRing S] [Algebra D S]
    (M : Submonoid D) [IsLocalization M S] (h : IsCoherentRing D) : IsCoherentRing S := by
  intro J hJ
  classical
  obtain ⟨t,rfl⟩ := hJ
  have hrep (x : S) : ∃ a : D, ∃ s : M, x * algebraMap D S s = algebraMap D S a := by
    obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj M x
    exact ⟨a,s,hs⟩
  choose a s hs using hrep
  let K : Ideal D := Ideal.span (↑(t.image a) : Set D)
  have hK : K.map (algebraMap D S) = Ideal.span (↑t : Set S) := by
    rw [Ideal.map_span]
    apply le_antisymm <;> apply Ideal.span_le.mpr
    · rintro _ ⟨_,ht,rfl⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      rw [← hs x, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hx)
    · intro x hx
      have hh : x * algebraMap D S (s x) ∈ Ideal.span ((algebraMap D S) '' (↑(t.image a) : Set D)) := by
        rw [hs x]
        exact Ideal.subset_span ⟨a x, Finset.mem_image.mpr ⟨x,hx,rfl⟩, rfl⟩
      obtain ⟨v,hv⟩ := IsLocalization.map_units S (s x)
      rw [← hv] at hh
      simpa [mul_assoc] using Ideal.mul_mem_right (↑v⁻¹) _ hh
  rw [← hK]
  letI : Module.Flat D S := IsLocalization.flat S M
  letI : Module.FinitePresentation D K := h K ⟨_,rfl⟩
  exact fpMap K

lemma projFg {S : Type*} [CommRing S] (I : Ideal S) [Module.Projective S I] (a : I)
    (ha : ∀ x : S, (a : S) * x = 0 → x = 0) : I.FG := by
  classical
  obtain ⟨s,hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective S I)
  let T : Ideal S := Ideal.span (↑((s a).support.image Subtype.val) : Set S)
  refine ⟨(s a).support.image Subtype.val, le_antisymm (Ideal.span_le.2 ?_) ?_⟩
  · intro x hx; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx; exact y.property
  · intro x hx
    let y : I := ⟨x,hx⟩
    have hsm : (a : S) • s y = x • s a := by
      rw [← map_smul, ← map_smul]
      congr 1
      exact Subtype.ext (mul_comm _ _)
    have hsupport : (s y).support ⊆ (s a).support := by
      intro z hz
      by_contra hn
      have hz0 := Finsupp.notMem_support_iff.mp hn
      have h := congrFun (congrArg DFunLike.coe hsm) z
      change (a : S) * (s y) z = x * (s a) z at h
      rw [hz0, mul_zero] at h
      exact (Finsupp.mem_support_iff.mp hz) (ha _ h)
    have hy := congrArg Subtype.val (hs y)
    change ((Finsupp.linearCombination S id (s y) : I) : S) = x at hy
    change x ∈ T
    rw [← hy, Finsupp.linearCombination_apply, Finsupp.sum]
    change I.subtype (∑ z ∈ (s y).support, (s y) z • z) ∈ T
    rw [map_sum]
    exact Submodule.sum_mem _ fun z hz => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Finset.mem_image.mpr ⟨z, hsupport hz, rfl⟩))

open AddMonoidAlgebra
abbrev G := ℕ →₀ ZMod 2
abbrev A := AddMonoidAlgebra ℤ G

def piece (s : Set ℕ) : AddSubgroup G where
  carrier := {g | ∀ i ∉ s, g i = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; simp [ha i hi, hb i hi]
  neg_mem' := by intro a ha i hi; simp [ha i hi]

noncomputable def cut (s : Set ℕ) (g : G) : piece s := by
  classical
  exact ⟨g.filter (· ∈ s), by intro i hi; simp [hi]⟩

noncomputable def splitG (s : Set ℕ) : G ≃+ (piece sᶜ × piece s) := by
  classical
  refine { toFun := fun g => (cut sᶜ g, cut s g), invFun := fun z => (z.1 : G) + z.2,
           left_inv := ?_, right_inv := ?_, map_add' := ?_ }
  · intro g; ext i; by_cases h : i ∈ s <;> simp [cut, h]
  · rintro ⟨a,b⟩
    apply Prod.ext
    · apply Subtype.ext; ext i
      by_cases h : i ∈ s
      · have ha := a.property i (by simpa using h)
        simp [cut, h, ha]
      · have hb := b.property i h
        simp [cut, h, hb]
    · apply Subtype.ext; ext i
      by_cases h : i ∈ s
      · have ha := a.property i (by simpa using h)
        simp [cut, h, ha]
      · have hb := b.property i h
        simp [cut, h, hb]
  · intro a b; apply Prod.ext <;> apply Subtype.ext <;> ext i <;>
      by_cases h : i ∈ s <;> simp [cut, h]

abbrev Stage (s : Finset ℕ) := AddMonoidAlgebra ℤ (piece (s : Set ℕ))
noncomputable def incl (s : Finset ℕ) : Stage s →+* A :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (piece (s : Set ℕ)).subtype

lemma stageNoeth (s : Finset ℕ) : IsNoetherianRing (Stage s) := by
  letI : Finite (piece (s : Set ℕ)) := Finite.of_injective (fun g (i : s) => (g : G) i) (by
    intro g h he; apply Subtype.ext; ext i
    by_cases hi : i ∈ s
    · exact congrFun he ⟨i,hi⟩
    · rw [g.property i hi, h.property i hi])
  letI : Module.Finite ℤ (Stage s) := Module.Finite.of_surjective
    (AddMonoidAlgebra.coeffLinearEquiv ℤ (S := ℤ) (M := piece (s : Set ℕ))).symm.toLinearMap
    (LinearEquiv.surjective _)
  exact IsNoetherianRing.of_finite ℤ (Stage s)

lemma split_incl (s : Set ℕ) (g : piece s) : splitG s (g : G) = (0,g) := by
  classical
  apply Prod.ext <;> apply Subtype.ext <;> ext i
  · change (cut sᶜ (g : G) : G) i = 0
    by_cases h : i ∈ s
    · simp [cut,h]
    · simp [cut,h,g.property i h]
  · change (cut s (g : G) : G) i = (g : G) i
    by_cases h : i ∈ s
    · simp [cut,h]
    · simp [cut,h,g.property i h]

lemma incl_single (s : Finset ℕ) (g : piece (s : Set ℕ)) (a : ℤ) :
    incl s (single g a) = single (g : G) a := by simp [incl]

lemma stageFlat (s : Finset ℕ) : letI := (incl s).toAlgebra; Module.Flat (Stage s) A := by
  letI := (incl s).toAlgebra
  let B := AddMonoidAlgebra (Stage s) (piece (s : Set ℕ)ᶜ)
  let e : A ≃ₐ[ℤ] B := (AddMonoidAlgebra.domCongr ℤ ℤ (splitG (s : Set ℕ))).trans
    (AddMonoidAlgebra.curryAlgEquiv ℤ)
  have aux (g : piece (s : Set ℕ)) (a : ℤ) :
      e (incl s (single g a)) = algebraMap (Stage s) B (single g a) := by
    rw [incl_single]
    simp [e, split_incl, B]
  have he : e.toRingHom.comp (incl s) = algebraMap (Stage s) B := by
    apply AddMonoidAlgebra.ringHom_ext
    · exact aux 0
    · intro g; exact aux g 1
  let e' : A ≃ₐ[Stage s] B := { e.toRingEquiv with commutes' := RingHom.congr_fun he }
  exact Module.Flat.of_linearEquiv e'.toLinearEquiv

noncomputable def used (a : A) : Finset ℕ := a.coeff.support.biUnion Finsupp.support

lemma liftStage (s : Finset ℕ) (a : A) (ha : used a ⊆ s) : ∃ z, incl s z = a := by
  classical
  have hh (g : a.coeff.support) : (g : G) ∈ piece (s : Set ℕ) := by
    intro i hi
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hi (ha (Finset.mem_biUnion.mpr ⟨g,g.property,h⟩))
  refine ⟨∑ g ∈ a.coeff.support.attach, single ⟨g,hh g⟩ (a.coeff g), ?_⟩
  rw [map_sum]
  simp only [incl_single]
  exact (Finset.sum_attach _ (fun g => single g (a.coeff g))).trans (AddMonoidAlgebra.sum_coeff_single a)

lemma coherentA : IsCoherentRing A := by
  classical
  intro J hJ
  obtain ⟨t,rfl⟩ := hJ
  let s := t.biUnion used
  have hl (a : t) : ∃ z, incl s z = (a : A) :=
    liftStage s a (fun _ h => Finset.mem_biUnion.mpr ⟨a,a.property,h⟩)
  choose z hz using hl
  let K : Ideal (Stage s) := Ideal.span (↑(t.attach.image z) : Set (Stage s))
  have he : K.map (incl s) = Ideal.span (↑t : Set A) := by
    rw [Ideal.map_span]
    congr 1
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
      rw [hz x]
      exact x.property
    · intro ha
      exact ⟨z ⟨a,ha⟩, Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_attach _ _,rfl⟩, hz _⟩
  rw [← he]
  letI := (incl s).toAlgebra
  letI : Module.Flat (Stage s) A := stageFlat s
  letI : IsNoetherianRing (Stage s) := stageNoeth s
  letI : Module.Finite (Stage s) K := Module.Finite.of_fg (show K.FG from ⟨_,rfl⟩)
  letI : Module.FinitePresentation (Stage s) K := Module.finitePresentation_of_finite _ _
  exact fpMap K

def sign2 (a : ZMod 2) : ℤ := if a = 0 then 1 else -1
lemma sign2_add (a b : ZMod 2) : sign2 (a + b) = sign2 a * sign2 b := by
  fin_cases a <;> fin_cases b <;> decide
lemma sign2_cast (a : ZMod 2) : (sign2 a : ZMod 2) = 1 := by
  fin_cases a <;> decide

def coord (o : Option ℕ) (g : G) : ZMod 2 := o.elim 0 (fun j => g j)
noncomputable def charG (o : Option ℕ) : Multiplicative G →* ℤ where
  toFun g := sign2 (coord o g.toAdd)
  map_one' := by cases o <;> simp [coord, sign2]
  map_mul' x y := by
    cases o with
    | none => simp [coord, sign2]
    | some j => exact sign2_add (x.toAdd j) (y.toAdd j)

noncomputable def evalA (o : Option ℕ) : A →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ G (charG o)).toRingHom
lemma evalA_single (o : Option ℕ) (g : G) (c : ℤ) :
    evalA o (single g c) = c * sign2 (coord o g) := by
  change (AddMonoidAlgebra.lift ℤ ℤ G (charG o)) (single g c) = _
  rw [AddMonoidAlgebra.lift_single]
  simp [charG]

noncomputable def redA : A →+* ZMod 2 := (Int.castRingHom _).comp (evalA none)
lemma red_eval (o : Option ℕ) (a : A) : (evalA o a : ZMod 2) = redA a := by
  change (Int.castRingHom (ZMod 2)).comp (evalA o) a = redA a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g c => simp [redA, evalA_single, sign2_cast]

noncomputable def P : Ideal A := RingHom.ker redA
instance pprime : P.IsPrime := RingHom.ker_isPrime redA
abbrev R := Localization.AtPrime P

lemma coherentR : IsCoherentRing R := localCoherent P.primeCompl coherentA

noncomputable def evaQ (o : Option ℕ) : A →+* ℚ := (Int.castRingHom _).comp (evalA o)
lemma evaUnits (o : Option ℕ) (s : P.primeCompl) : IsUnit (evaQ o s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  change (evalA o (s : A) : ℚ) = 0 at h
  have hz : evalA o (s : A) = 0 := by exact_mod_cast h
  have hred := red_eval o (s : A)
  rw [hz, Int.cast_zero] at hred
  exact s.property hred.symm

noncomputable def evalR (o : Option ℕ) : R →+* ℚ := IsLocalization.lift (evaUnits o)
@[simp] lemma evalR_apply (o : Option ℕ) (a : A) :
    evalR o (algebraMap A R a) = evaQ o a := IsLocalization.lift_eq _ _

lemma evalA_same (a : A) (j : ℕ) (h : j ∉ used a) : evalA (some j) a = evalA none a := by
  classical
  change (AddMonoidAlgebra.lift ℤ ℤ G (charG (some j))) a =
    (AddMonoidAlgebra.lift ℤ ℤ G (charG none)) a
  simp only [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hz : g j = 0 := Finsupp.notMem_support_iff.mp (fun hj => h (Finset.mem_biUnion.mpr ⟨g,hg,hj⟩))
  simp [charG, coord, hz]

lemma evalR_same_of (a b : A) (r : R) (he : r * algebraMap A R b = algebraMap A R a)
    (s : b ∈ P.primeCompl) (j : ℕ) (ha : j ∉ used a) (hb : j ∉ used b) :
    evalR (some j) r = evalR none r := by
  have H (o : Option ℕ) : evalR o r * evaQ o b = evaQ o a := by
    simpa only [map_mul, evalR_apply] using congrArg (evalR o) he
  have hqa : evaQ (some j) a = evaQ none a := by simp [evaQ, evalA_same a j ha]
  have hqb : evaQ (some j) b = evaQ none b := by simp [evaQ, evalA_same b j hb]
  apply mul_right_cancel₀ (evaUnits none ⟨b,s⟩).ne_zero
  rw [H none, ← hqa, ← hqb, H (some j)]

lemma killA (a : A) (h : evalA none a = 0) : ∃ b : A, evalA none b ≠ 0 ∧ b * a = 0 := by
  classical
  let T := a.coeff.support
  let f : G → A := fun g => 1 + single g 1
  let b := ∏ g ∈ T, f g
  refine ⟨b, ?_, ?_⟩
  · simp [b, f, map_prod, evalA_single, coord, sign2]
  have hinv (g : G) (hg : g ∈ T) : b * single g 1 = b := by
    have hgg : g + g = 0 := by
      ext i
      change g i + g i = 0
      exact (show ∀ x : ZMod 2, x + x = 0 from by intro x; fin_cases x <;> decide) (g i)
    have hf : f g * single g 1 = f g := by
      simp [f, add_mul, AddMonoidAlgebra.single_mul_single, hgg, ← AddMonoidAlgebra.one_def, add_comm]
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (f := f) hg
    change b = f g * d at hd
    rw [hd, mul_right_comm, hf]
  have hterm (g : G) (hg : g ∈ T) (c : ℤ) : b * single g c = c • b := by
    have eq : single g c = c • (single g 1 : A) := by simp
    rw [eq, mul_smul_comm, hinv g hg]
  have Ha : ∑ g ∈ T, single g (a.coeff g) = a := AddMonoidAlgebra.sum_coeff_single a
  have hsum : ∑ g ∈ T, a.coeff g = 0 := by
    have hh := congrArg (evalA none) Ha
    simpa [map_sum, evalA_single, coord, sign2, h] using hh
  rw [← Ha, Finset.mul_sum]
  calc
    _ = ∑ g ∈ T, (a.coeff g) • b := Finset.sum_congr rfl fun g hg => hterm g hg _
    _ = 0 := by rw [← Finset.sum_smul, hsum, zero_smul]

lemma killR (r : R) (hr : evalR none r = 0) :
    ∃ b : R, evalR none b ≠ 0 ∧ b * r = 0 := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj P.primeCompl r
  have H := congrArg (evalR none) hs
  have hz : evalA none a = 0 := by
    simp only [map_mul, evalR_apply, hr, zero_mul] at H
    have hh : (evalA none a : ℚ) = 0 := H.symm
    exact_mod_cast hh
  obtain ⟨b,hb,hba⟩ := killA a hz
  refine ⟨algebraMap A R b, ?_, ?_⟩
  · rw [evalR_apply]
    change (evalA none b : ℚ) ≠ 0
    exact_mod_cast hb
  · obtain ⟨v,hv⟩ := IsLocalization.map_units R s
    have hv0 : (algebraMap A R b * r) * (v : R) = 0 := by
      rw [mul_assoc, hv, hs, ← map_mul, hba, map_zero]
    exact (v.mul_left_inj.mp (hv0.trans (zero_mul _).symm))

lemma flatQ : letI := (evalR none).toAlgebra; Module.Flat R ℚ := by
  letI := (evalR none).toAlgebra
  let M := (nonZeroDivisors ℚ).comap (evalR none).toMonoidHom
  letI : IsLocalization M ℚ := by
    refine ⟨⟨?_,?_,?_⟩⟩
    · intro s; exact isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
    · intro q
      refine ⟨((q.num : R), ⟨(q.den : R), ?_⟩), ?_⟩
      · change (evalR none) (q.den : R) ∈ nonZeroDivisors ℚ
        simp [mem_nonZeroDivisors_iff_ne_zero]
      · change q * evalR none (q.den : R) = evalR none (q.num : R)
        simp only [map_natCast, map_intCast]
        have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        exact ((div_eq_iff hden).mp (Rat.num_div_den q)).symm
    · intro x y h
      change evalR none x = evalR none y at h
      obtain ⟨b,hb,he⟩ := killR (x-y) (by simp [h])
      exact ⟨⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩, by rwa [mul_sub, sub_eq_zero] at he⟩
  exact IsLocalization.flat ℚ M

open Polynomial
noncomputable def evPoly (o : Option ℕ) : Polynomial R →+* ℚ := eval₂RingHom (evalR o) (1/2)
noncomputable def badI : Ideal (Polynomial R) := RingHom.ker (evPoly none)

lemma evC (o : Option ℕ) (r : R) : evPoly o (C r) = evalR o r := by simp [evPoly]
lemma evX (o : Option ℕ) : evPoly o X = 1/2 := by simp [evPoly]

lemma evSurj : Function.Surjective (evPoly none) := by
  have invN (n : ℕ) (hn : n ≠ 0) : ∃ p : Polynomial R, evPoly none p = (n : ℚ)⁻¹ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hodd : n % 2 = 1
      · let s : P.primeCompl := ⟨(n : A), by
          change redA (n : A) ≠ 0
          rw [map_natCast]
          intro he
          have hh := (ZMod.natCast_eq_zero_iff n 2).mp he
          omega⟩
        obtain ⟨v,hv⟩ := IsLocalization.map_units R s
        have hv' : (v : R) = n := by simpa [s] using hv
        refine ⟨C (↑v⁻¹), ?_⟩
        rw [evC]
        have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
        have H := congrArg (evalR none) (show (↑v⁻¹ : R) * n = 1 by rw [← hv']; simp)
        have he : evalR none (↑v⁻¹ : R) * (n : ℚ) = 1 := by simpa using H
        simpa only [one_div] using (eq_div_iff hnq).mpr he
      · let k := n / 2
        have hk : k < n := by dsimp [k]; omega
        have hk0 : k ≠ 0 := by dsimp [k]; omega
        have hn' : n = 2*k := by dsimp [k]; omega
        obtain ⟨p,hp⟩ := ih k hk hk0
        refine ⟨p * X, ?_⟩
        simp only [map_mul, hp, evX, one_div, hn', Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  intro q
  obtain ⟨p,hp⟩ := invN q.den q.den_ne_zero
  refine ⟨C (q.num : R) * p, ?_⟩
  rw [map_mul, evC, map_intCast, hp, ← div_eq_mul_inv, Rat.num_div_den]

lemma flatG {S : Type*} [CommRing S] (f : S →+* ℚ) (x : ℚ)
    (hf : Function.Surjective (Polynomial.eval₂RingHom f x))
    (h : letI := f.toAlgebra; Module.Flat S ℚ) :
    Module.Flat S (Polynomial S ⧸ RingHom.ker (Polynomial.eval₂RingHom f x)) := by
  letI := f.toAlgebra
  let F := Polynomial.eval₂RingHom f x
  let e : (Polynomial S ⧸ RingHom.ker F) ≃+* ℚ := RingHom.quotientKerEquivOfSurjective hf
  have he (r : S) : e (Ideal.Quotient.mk _ (Polynomial.C r)) = f r := by
    change F (Polynomial.C r) = f r
    simp [F]
  let e' : (Polynomial S ⧸ RingHom.ker F) ≃ₐ[S] ℚ := { e with commutes' := he }
  exact Module.Flat.of_linearEquiv e'.toLinearEquiv

lemma polReg {S : Type*} [CommRing S] (p : Polynomial S) (h : (1 - C 2 * X) * p = 0) : p = 0 := by
  ext n
  simp only [Polynomial.coeff_zero]
  have H (i : ℕ) := congrArg (fun q : Polynomial S => q.coeff i) h
  simp only [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, coeff_C_mul, Polynomial.coeff_zero, sub_eq_zero] at H
  induction n with
  | zero => simpa using H 0
  | succ n ih => simpa [coeff_X_mul, ih] using H (n+1)

lemma evDiff {S : Type*} [CommRing S] (f : S →+* ℚ) (x : ℚ) (r : S) :
    eval₂RingHom f x (1 - C r) = 1 - f r := by
  rw [map_sub, map_one]
  simp

lemma regMem {S : Type*} [CommRing S] (f : S →+* ℚ) :
    eval₂RingHom f (1/2) (1 - C 2 * X) = 0 := by
  rw [map_sub, map_one, map_mul]
  change 1 - eval₂ f (1/2) (C 2) * eval₂ f (1/2) X = 0
  rw [eval₂_C, eval₂_X, map_ofNat]
  norm_num

lemma badNotFG : ¬ badI.FG := by
  classical
  rintro ⟨t, ht⟩
  let c := t.biUnion fun p => p.support.image p.coeff
  have H (r : R) : ∃ a : A, ∃ b : P.primeCompl,
      r * algebraMap A R (b : A) = algebraMap A R a := by
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj P.primeCompl r
    exact ⟨a,b,h⟩
  choose a b hab using H
  let s := c.biUnion fun r => used (a r) ∪ used (b r : A)
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset s
  have hr (r : R) (h : r ∈ c) : evalR (some j) r = evalR none r := by
    apply evalR_same_of (a r) (b r) r (hab r) (b r).property j
    · intro hja; exact hj (Finset.mem_biUnion.mpr ⟨r,h,Finset.mem_union_left _ hja⟩)
    · intro hjb; exact hj (Finset.mem_biUnion.mpr ⟨r,h,Finset.mem_union_right _ hjb⟩)
  have htj : badI ≤ RingHom.ker (evPoly (some j)) := by
    rw [← ht]
    apply Ideal.span_le.mpr
    intro p hp
    have hh : evPoly (some j) p = evPoly none p := by
      change eval₂ (evalR (some j)) (1/2) p = eval₂ (evalR none) (1/2) p
      simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
      exact Finset.sum_congr rfl (fun i hi => by
        rw [hr (p.coeff i) (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)])
    have hz : p ∈ badI := ht ▸ Ideal.subset_span hp
    exact hh.trans hz
  let g : G := Finsupp.single j 1
  let z : A := single g 1
  let q : Polynomial R := 1 - C (algebraMap A R z)
  have hq : q ∈ badI := by
    change eval₂RingHom (evalR none) (1/2) (1 - C (algebraMap A R z)) = 0
    rw [evDiff, evalR_apply]
    simp [evaQ, z, evalA_single, coord, sign2]
  have hbad : eval₂RingHom (evalR (some j)) (1/2) (1 - C (algebraMap A R z)) = 0 := htj hq
  rw [evDiff, evalR_apply] at hbad
  norm_num [evaQ, z, evalA_single, coord, g, sign2] at hbad

end OMACounter

open OMACounter Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260137.main) := by
  intro h
  letI := ((h R coherentR badI).mp (flatG (evalR none) (1/2) evSurj flatQ)).1
  have ha : (1 - C 2 * X : Polynomial R) ∈ badI := regMem (evalR none)
  exact badNotFG (projFg badI ⟨_,ha⟩ polReg)
