import OMAStatements.S_mo_389007
import Mathlib

-- Problem: mo-389007
-- Upstream: https://mathoverflow.net/questions/389007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

universe u


namespace OMA.Aux_mo_389007
open OMA.S_mo_389007
open TrivSqZeroExt

variable {R S A B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

def base (p : S →ₐ[R] DualNumber A) : S →ₐ[R] A := (fstHom R A A).comp p

section Fiber
variable [Algebra S A] [IsScalarTower R S A]

def ofDer (d : Derivation R S A) : S →ₐ[R] DualNumber A where
  toFun s := ⟨algebraMap S A s, d s⟩
  map_one' := by ext <;> simp [Derivation.map_one_eq_zero]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · change algebraMap S A (x+y) = algebraMap S A x + algebraMap S A y
      simp
    · change d (x+y) = d x + d y
      simp
  map_mul' x y := by
    ext
    · change algebraMap S A (x*y) = algebraMap S A x * algebraMap S A y
      simp
    · change d (x*y) = algebraMap S A x * d y + d x * algebraMap S A y
      rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (d x)]
  commutes' r := by
    ext
    · change algebraMap S A (algebraMap R S r) = algebraMap R A r
      exact (IsScalarTower.algebraMap_apply R S A r).symm
    · change d (algebraMap R S r) = 0
      simp

def toDer (p : S →ₐ[R] DualNumber A)
    (h : base p = IsScalarTower.toAlgHom R S A) : Derivation R S A where
  toFun s := (p s).snd
  map_add' x y := by simp
  map_smul' r s := by
    rw [Algebra.smul_def, map_mul, p.commutes]
    change algebraMap R A r * (p s).snd + 0 * (p s).fst = r • (p s).snd
    simp [Algebra.smul_def]
  map_one_eq_zero' := by change (p 1).snd = 0; simp
  leibniz' x y := by
    have he (s : S) : (p s).fst = algebraMap S A s := DFunLike.congr_fun h s
    change (p (x*y)).snd = x • (p y).snd + y • (p x).snd
    rw [map_mul]
    change (p x).fst * (p y).snd + (p x).snd * (p y).fst = _
    rw [he, he, Algebra.smul_def, Algebra.smul_def, mul_comm (p x).snd]

def fiberEquiv : {p : S →ₐ[R] DualNumber A // base p = IsScalarTower.toAlgHom R S A} ≃
    Derivation R S A where
  toFun p := toDer p.1 p.2
  invFun d := ⟨ofDer d, by ext s; rfl⟩
  left_inv p := by
    apply Subtype.ext
    ext s
    · exact (DFunLike.congr_fun p.2 s).symm
    · rfl
  right_inv d := by ext; rfl

end Fiber

instance tangentTower : IsScalarTower R S (SymmetricAlgebra S (KaehlerDifferential R S)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable def universal (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₐ[R] DualNumber (TangentBundleRing R S) where
  toFun s := ⟨algebraMap S _ s, SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S s)⟩
  map_one' := by
    ext
    · change algebraMap S (TangentBundleRing R S) 1 = 1
      simp
    · change SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S 1) = 0
      simp
  map_zero' := by
    ext
    · change algebraMap S (TangentBundleRing R S) 0 = 0
      simp
    · change SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S 0) = 0
      simp
  map_add' x y := by
    ext
    · change algebraMap S (TangentBundleRing R S) (x+y) = _ + _
      simp
    · change SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S (x+y)) =
        SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S x) +
          SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S y)
      simp
  map_mul' x y := by
    ext
    · change algebraMap S (TangentBundleRing R S) (x*y) = _ * _
      simp
    · change SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S (x*y)) =
        algebraMap S _ x * SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S y) +
          SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S x) * algebraMap S _ y
      rw [Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
        mul_comm (SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S x))]
  commutes' r := by
    ext
    · rfl
    · change SymmetricAlgebra.ι S _ (KaehlerDifferential.D R S (algebraMap R S r)) = 0
      simp

noncomputable def forward (p : TangentBundleRing R S →ₐ[R] A) : S →ₐ[R] DualNumber A :=
  (dualNumberMap p).comp (universal R S)

theorem forward_fst (p : TangentBundleRing R S →ₐ[R] A) (s : S) :
    (forward p s).fst = p (algebraMap S (TangentBundleRing R S) s) := by
  change (dualNumberMap p (universal R S s)).fst = _
  simp only [dualNumberMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, fst_add, fst_inl, fst_inr, add_zero]
  rfl

theorem forward_snd (p : TangentBundleRing R S →ₐ[R] A) (s : S) :
    (forward p s).snd = p (SymmetricAlgebra.ι S (KaehlerDifferential R S)
      (KaehlerDifferential.D R S s)) := by
  change (dualNumberMap p (universal R S s)).snd = _
  simp only [dualNumberMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add]
  rfl

theorem forward_natural (f : A →ₐ[R] B) (p : TangentBundleRing R S →ₐ[R] A) :
    forward (f.comp p) = (dualNumberMap f).comp (forward p) := by
  ext s
  · simp [forward_fst, dualNumberMap]
  · simp [forward_snd, dualNumberMap]

noncomputable def backward (p : S →ₐ[R] DualNumber A) : TangentBundleRing R S →ₐ[R] A :=
  letI : Algebra S A := (base p).toRingHom.toAlgebra
  letI : IsScalarTower R S A := IsScalarTower.of_algHom (base p)
  let d := toDer p (by ext; rfl)
  @AlgHom.restrictScalars R S (TangentBundleRing R S) A _ _ _ _ _ _ _ _ _ tangentTower (IsScalarTower.of_algHom (base p)) (SymmetricAlgebra.lift d.liftKaehlerDifferential)

theorem forward_backward (p : S →ₐ[R] DualNumber A) : forward (backward p) = p := by
  let : Algebra S A := (base p).toRingHom.toAlgebra
  let : IsScalarTower R S A := IsScalarTower.of_algHom (base p)
  ext s
  · rw [forward_fst]
    exact (SymmetricAlgebra.lift (toDer p (by ext; rfl)).liftKaehlerDifferential).commutes s
  · rw [forward_snd]
    change SymmetricAlgebra.lift (toDer p (by ext; rfl)).liftKaehlerDifferential
      (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) = _
    rw [SymmetricAlgebra.lift_ι_apply, Derivation.liftKaehlerDifferential_comp_D]
    rfl

theorem forward_injective : Function.Injective (forward (R := R) (S := S) (A := A)) := by
  intro p q h
  have h₁ (s : S) : p (algebraMap S (TangentBundleRing R S) s) =
      q (algebraMap S (TangentBundleRing R S) s) := by
    simpa only [forward_fst] using congrArg (fun g : S →ₐ[R] DualNumber A => (g s).fst) h
  have h₂ (s : S) : p (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) =
      q (SymmetricAlgebra.ι S (KaehlerDifferential R S) (KaehlerDifferential.D R S s)) := by
    simpa only [forward_snd] using congrArg (fun g : S →ₐ[R] DualNumber A => (g s).snd) h
  let : Algebra S A := (p.comp (tangentProjHom R S)).toRingHom.toAlgebra
  let p' : TangentBundleRing R S →ₐ[S] A := { p.toRingHom with commutes' := fun _ => rfl }
  let q' : TangentBundleRing R S →ₐ[S] A := { q.toRingHom with commutes' := fun s => (h₁ s).symm }
  have eq : p' = q' := by
    apply SymmetricAlgebra.algHom_ext
    apply Derivation.liftKaehlerDifferential_unique
    ext s
    exact h₂ s
  exact AlgHom.ext fun x => DFunLike.congr_fun eq x

noncomputable def phi : (TangentBundleRing R S →ₐ[R] A) ≃ (S →ₐ[R] DualNumber A) :=
  Equiv.ofBijective forward ⟨forward_injective, fun p => ⟨backward p, forward_backward p⟩⟩


section Cotangent
variable {k : Type u} [Field k] [Algebra k S]

def splitKer (p : S →ₐ[k] k) : S →ₗ[k] RingHom.ker p.toRingHom where
  toFun x := ⟨x - algebraMap k S (p x), by
    change p (x - algebraMap k S (p x)) = 0
    simp⟩
  map_add' x y := by
    apply Subtype.ext
    change x + y - algebraMap k S (p (x+y)) =
      (x - algebraMap k S (p x)) + (y - algebraMap k S (p y))
    simp only [map_add]
    ring
  map_smul' r x := by
    apply Subtype.ext
    change r • x - algebraMap k S (p (r • x)) = r • (x - algebraMap k S (p x))
    simp [Algebra.smul_def, mul_sub]

abbrev cotSub (p : S →ₐ[k] k) :
    Submodule S (RingHom.ker p.toRingHom) :=
  Submodule.comap (RingHom.ker p.toRingHom).subtype ((RingHom.ker p.toRingHom)^2)

def cotMk (p : S →ₐ[k] k) : RingHom.ker p.toRingHom →ₗ[k] zariskiCotangentSpace p :=
  (cotSub p).mkQ.restrictScalars k

def cotForward (p : S →ₐ[k] k)
    (ψ : {ψ : S →ₐ[k] DualNumber k // base ψ = p}) :
    zariskiCotangentSpace p →ₗ[k] k := by
  let l : RingHom.ker p.toRingHom →ₗ[k] k :=
    { toFun := fun x => (ψ.1 x.1).snd
      map_add' := fun x y => by change (ψ.1 (x.1+y.1)).snd = _; simp
      map_smul' := fun r x => by
        change (ψ.1 (r • x.1)).snd = _
        rw [map_smul, snd_smul]
        rfl }
  have hz (x : S) (hx : x ∈ (RingHom.ker p.toRingHom)^2) : (ψ.1 x).snd = 0 := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on (C := fun x => (ψ.1 x).snd = 0) hx ?_ ?_
    · intro a ha b hb
      have hfa : (ψ.1 a).fst = 0 := (DFunLike.congr_fun ψ.2 a).trans ha
      have hfb : (ψ.1 b).fst = 0 := (DFunLike.congr_fun ψ.2 b).trans hb
      rw [map_mul]
      change (ψ.1 a).fst * (ψ.1 b).snd + (ψ.1 a).snd * (ψ.1 b).fst = 0
      simp [hfa, hfb]
    · intro a b ha hb
      simp [ha, hb]
  have hle : (cotSub p).restrictScalars k ≤ LinearMap.ker l := by
    intro x hx
    exact hz x.1 hx
  exact ((cotSub p).restrictScalars k).liftQ l hle ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (cotSub p)).symm.toLinearMap

theorem cotForward_mk (p : S →ₐ[k] k)
    (ψ : {ψ : S →ₐ[k] DualNumber k // base ψ = p}) (x : RingHom.ker p.toRingHom) :
    cotForward p ψ (Submodule.Quotient.mk x) = (ψ.1 x.1).snd := rfl

def cotBackward (p : S →ₐ[k] k) (g : zariskiCotangentSpace p →ₗ[k] k) :
    {ψ : S →ₐ[k] DualNumber k // base ψ = p} := by
  letI : Algebra S k := p.toRingHom.toAlgebra
  letI : IsScalarTower k S k := IsScalarTower.of_algHom p
  let l := g ∘ₗ cotMk p ∘ₗ splitKer p
  have hl (x : S) : l x = g (Submodule.Quotient.mk (splitKer p x)) := rfl
  let d : Derivation k S k :=
    { toLinearMap := l
      map_one_eq_zero' := by
        rw [hl]
        have h : splitKer p 1 = 0 := by
          apply Subtype.ext
          change 1 - algebraMap k S (p 1) = 0
          simp
        rw [h]
        exact map_zero g
      leibniz' := by
        intro x y
        change l (x*y) = p x * l y + p y * l x
        rw [hl, hl, hl]
        have hq : cotMk p (splitKer p (x*y)) =
            cotMk p (p x • splitKer p y + p y • splitKer p x) := by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]
          change (x*y - algebraMap k S (p (x*y))) -
            (p x • (y - algebraMap k S (p y)) + p y • (x - algebraMap k S (p x))) ∈
              (RingHom.ker p.toRingHom)^2
          have he : (x*y - algebraMap k S (p (x*y))) -
              (p x • (y - algebraMap k S (p y)) + p y • (x - algebraMap k S (p x))) =
              (splitKer p x).1 * (splitKer p y).1 := by
            change _ = (x - algebraMap k S (p x)) * (y - algebraMap k S (p y))
            simp only [map_mul, Algebra.smul_def]
            ring
          rw [he, pow_two]
          exact Ideal.mul_mem_mul (splitKer p x).2 (splitKer p y).2
        change g (cotMk p (splitKer p (x*y))) =
          p x * g (cotMk p (splitKer p y)) + p y * g (cotMk p (splitKer p x))
        rw [hq, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        rfl }
  exact ⟨ofDer d, by ext x; rfl⟩

theorem cotBackward_fst (p : S →ₐ[k] k) (g : zariskiCotangentSpace p →ₗ[k] k) (x : S) :
    ((cotBackward p g).1 x).fst = p x := rfl

theorem cotBackward_snd (p : S →ₐ[k] k) (g : zariskiCotangentSpace p →ₗ[k] k) (x : S) :
    ((cotBackward p g).1 x).snd = g (Submodule.Quotient.mk (splitKer p x)) := rfl

theorem cotLeft (p : S →ₐ[k] k)
    (ψ : {ψ : S →ₐ[k] DualNumber k // base ψ = p}) :
    cotBackward p (cotForward p ψ) = ψ := by
    apply Subtype.ext
    ext x
    · exact (DFunLike.congr_fun ψ.2 x).symm
    · rw [cotBackward_snd, cotForward_mk]
      change (ψ.1 (x - algebraMap k S (p x))).snd = (ψ.1 x).snd
      rw [map_sub, ψ.1.commutes]
      change (ψ.1 x).snd - 0 = (ψ.1 x).snd
      exact sub_zero _

theorem cotRight (p : S →ₐ[k] k) (g : zariskiCotangentSpace p →ₗ[k] k) :
    cotForward p (cotBackward p g) = g := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cotSub p) q
    rw [cotForward_mk, cotBackward_snd]
    have hx : splitKer p x.1 = x := by
      apply Subtype.ext
      change x.1 - algebraMap k S (p x.1) = x.1
      have h : p x.1 = 0 := x.2
      simp [h]
    rw [hx]

noncomputable def cotEquiv (p : S →ₐ[k] k) :
    {ψ : S →ₐ[k] DualNumber k // base ψ = p} ≃ (zariskiCotangentSpace p →ₗ[k] k) where
  toFun := cotForward p
  invFun := cotBackward p
  left_inv := cotLeft p
  right_inv := cotRight p

end Cotangent


theorem dualUnit (v : DualNumber A) : IsUnit v ↔ IsUnit v.fst :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

theorem localIso (f : S) :
    ∃ e : TangentBundleRing R (Localization.Away f) ≃ₐ[R]
        Localization.Away (tangentProjHom R S f),
      ∀ s : S, e (tangentProjHom R (Localization.Away f) (algebraMap S (Localization.Away f) s)) =
        algebraMap (TangentBundleRing R S) (Localization.Away (tangentProjHom R S f))
          (tangentProjHom R S s) := by
  let T := TangentBundleRing R S
  let L := Localization.Away f
  let U := TangentBundleRing R L
  let t := tangentProjHom R S f
  let V := Localization.Away t
  let i : S →ₐ[R] L := Algebra.algHom R S L
  let j : T →ₐ[R] V := Algebra.algHom R T V
  let w : L →ₐ[R] DualNumber U := forward (AlgHom.id R U)
  let a : T →ₐ[R] U := backward (w.comp i)
  have ha : forward a = w.comp i := forward_backward _
  have hap (s : S) : a (tangentProjHom R S s) = tangentProjHom R L (i s) := by
    have h := congrArg (fun p : S →ₐ[R] DualNumber U => (p s).fst) ha
    change (forward a s).fst = (forward (AlgHom.id R U) (i s)).fst at h
    rw [forward_fst, forward_fst] at h
    exact h
  have hau : IsUnit (a t) := by
    change IsUnit (a (tangentProjHom R S f))
    rw [hap]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L) f).map (tangentProjHom R L)
  let g : V →ₐ[R] U := IsLocalization.Away.liftAlgHom t hau
  have hg (x : T) : g (j x) = a x := IsLocalization.Away.lift_eq t hau x
  have hj : IsUnit (forward j f) := by
    rw [dualUnit, forward_fst]
    exact IsLocalization.Away.algebraMap_isUnit (S := V) t
  let b : L →ₐ[R] DualNumber V := IsLocalization.Away.liftAlgHom f hj
  have hb (s : S) : b (i s) = forward j s := IsLocalization.Away.lift_eq f hj s
  let e : U →ₐ[R] V := backward b
  have he : forward e = b := forward_backward _
  have hea : e.comp a = j := by
    apply forward_injective
    rw [forward_natural, ha]
    apply AlgHom.ext
    intro s
    change dualNumberMap e (w (i s)) = forward j s
    have h := congrArg (fun p : L →ₐ[R] DualNumber V => p (i s))
      (forward_natural e (AlgHom.id R U))
    change forward (e.comp (AlgHom.id R U)) (i s) = dualNumberMap e (w (i s)) at h
    rw [AlgHom.comp_id, he, hb] at h
    exact h.symm
  have h₁ : e.comp g = AlgHom.id R V := by
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    apply AlgHom.ext
    intro x
    change e (g (j x)) = j x
    rw [hg]
    exact DFunLike.congr_fun hea x
  have h₂ : g.comp e = AlgHom.id R U := by
    apply forward_injective
    rw [forward_natural, he]
    apply IsLocalization.algHom_ext (Submonoid.powers f)
    apply AlgHom.ext
    intro s
    change dualNumberMap g (b (i s)) = w (i s)
    rw [hb]
    have hgj : g.comp j = a := AlgHom.ext hg
    have h := congrArg (fun p : S →ₐ[R] DualNumber U => p s) (forward_natural g j)
    rw [hgj, ha] at h
    exact h.symm
  refine ⟨AlgEquiv.ofAlgHom e g h₁ h₂, ?_⟩
  intro s
  change e (tangentProjHom R L (i s)) = j (tangentProjHom R S s)
  rw [← hap]
  exact DFunLike.congr_fun hea _

end OMA.Aux_mo_389007

open OMA.S_mo_389007 OMA.Aux_mo_389007 in
theorem OMA.solution : type_of% @OMA.S_mo_389007.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ _
    refine ⟨fun A _ _ => phi, ?_, ?_, ?_⟩
    · intro A _ _ ψ
      apply AlgHom.ext
      intro s
      exact forward_fst ψ s
    · intro A _ _ φ
      ext s
      · change (forward (φ.comp (tangentZeroSectionHom R S)) s).fst = φ s
        rw [forward_fst]
        change φ (SymmetricAlgebra.algebraMapInv (algebraMap S (TangentBundleRing R S) s)) = φ s
        rw [SymmetricAlgebra.algebraMap_leftInverse]
      · change (forward (φ.comp (tangentZeroSectionHom R S)) s).snd = 0
        rw [forward_snd]
        change φ (SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι S _
          (KaehlerDifferential.D R S s))) = 0
        rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
    · intro A B _ _ _ _ f ψ
      exact forward_natural f ψ
  · intro R S A _ _ _ _ _ _ _
    refine ⟨fiberEquiv, fiberEquiv.trans (KaehlerDifferential.linearMapEquivDerivation R S).symm.toEquiv,
      ?_, ?_⟩
    · intro ψ s
      rfl
    · intro ψ
      exact (KaehlerDifferential.linearMapEquivDerivation R S).apply_symm_apply _
  · intro k S _ _ _ p
    exact ⟨cotEquiv p, cotForward_mk p⟩
  · intro R S _ _ _ f
    refine ⟨?_, localIso f⟩
    intro A _ _ ψ
    exact dualUnit (ψ f)
