import OMAStatements.S_mo_84620

open OMA.S_mo_84620 Matrix
open DihedralGroup IsLocalRing

namespace OMA_Helpers
noncomputable section
universe u v w x

abbrev D := DihedralGroup 4
abbrev G := ULift.{u} D

def mats : D → Matrix (Fin 2) (Fin 2) ℤ
  | r i => ![!![1,0;0,1], !![0,1;-1,0], !![-1,0;0,-1], !![0,-1;1,0]] i
  | sr i => ![!![1,0;0,-1], !![0,1;1,0], !![-1,0;0,1], !![0,-1;-1,0]] i

def base : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun g := mats g.down
  map_one' := by change mats (r 0) = 1; decide
  map_mul' := by
    have h : ∀ a b : D, mats (a * b) = mats a * mats b := by decide
    exact fun a b => h a.down b.down

def rep (S : Type*) [CommRing S] : G →* GL (Fin 2) S :=
  (GeneralLinearGroup.map (Int.castRingHom S)).comp (MonoidHom.toHomUnits base)

lemma natural {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (g : G) :
    GeneralLinearGroup.map f (rep S g) = rep T g := by
  apply Units.ext
  ext i j
  exact map_intCast f _

-- The universal ring is the localization of the integers at 3.
abbrev K := ULift.{v} (ZMod 3)
abbrev A := ULift.{w} (ZMod 9)
abbrev p := RingHom.ker (Int.castRingHom (ZMod 3))
instance : p.IsPrime := RingHom.ker_isPrime _
abbrev R := ULift.{w} (Localization.AtPrime p)

instance : IsLocalRing A := by
  have : Fact (1 < 9) := ⟨by decide⟩
  have : IsLocalRing (ZMod 9) := by
    refine of_isUnit_or_isUnit_one_sub_self fun a => ?_
    have h : ∀ a : ZMod 9, ∃ b : ZMod 9, a * b = 1 ∨ (1 - a) * b = 1 := by decide
    obtain ⟨b, hb|hb⟩ := h a
    · exact .inl (IsUnit.of_mul_eq_one _ hb)
    · exact .inr (IsUnit.of_mul_eq_one _ hb)
  exact ULift.ringEquiv.symm.isLocalRing

instance : IsLocalRing R :=
  ULift.ringEquiv.symm.isLocalRing
instance : IsNoetherianRing R :=
  isNoetherianRing_of_ringEquiv (Localization.AtPrime p) ULift.ringEquiv.symm
instance : IsLocalization p.primeCompl R :=
  IsLocalization.isLocalization_of_algEquiv _ ULift.algEquiv.symm

lemma castOnto {n : ℕ} (a : ULift (ZMod n)) : ∃ z : ℤ, (z : ULift (ZMod n)) = a := by
  obtain ⟨z,h⟩ := ZMod.intCast_surjective a.down
  exact ⟨z, ULift.ringEquiv.injective ((map_intCast ULift.ringEquiv z).trans h)⟩

lemma uniq {T : Type*} [CommRing T] (f g : R →+* T) : f = g :=
  IsLocalization.ringHom_ext p.primeCompl (Subsingleton.elim _ _)

def residueIso {S : Type*} [CommRing S] [IsLocalRing S] (f : S →+* K.{v}) :
    ResidueField S ≃+* K.{v} := by
  have hf : Function.Surjective f := fun y => by
    obtain ⟨z, rfl⟩ := castOnto y
    exact ⟨z, map_intCast f z⟩
  exact (Ideal.quotEquivOfEq (ker_eq_maximalIdeal f hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective hf)

def eA : ResidueField A ≃+* K :=
  residueIso (RingHom.ulift (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)))

def toCoeff {T : Type*} [CommRing T] [IsLocalRing T] (e : ResidueField T ≃+* K.{v}) :
    R →+* T :=
  IsLocalization.lift (M := p.primeCompl) (g := Int.castRingHom T) fun y =>
    (residue_ne_zero_iff_isUnit _).mp fun h => y.property (show (y.val : ZMod 3) = 0 by
      change residue T (y.val : T) = 0 at h
      simpa using congrArg (ULift.ringEquiv.toRingHom.comp e.toRingHom) h)

def eR : ResidueField R ≃+* K.{v} :=
  residueIso ((residueToField eA.{0,v}).comp (toCoeff eA.{0,v}))

-- The two reflections allow us to isolate and interchange the coordinates.
lemma irr : AbsolutelyIrreducible (rep K.{v}) := by
  intro L _ _ W h
  simp only [natural] at h
  have swap (z : Fin 2 → L) (hz : z ∈ W) : ![z 1,z 0] ∈ W := by
    have H := h ⟨sr 1⟩ z hz
    change ((!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom L)) *ᵥ z ∈ W at H
    simpa [mulVec, dotProduct, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two] using H
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨y,hy,hy0⟩ : ∃ y ∈ W, y 0 ≠ 0 := by
    by_cases h0 : z 0 = 0
    · refine ⟨_,swap z hz,fun h1 => hne ?_⟩
      change z 1 = 0 at h1
      ext i
      fin_cases i <;> assumption
    exact ⟨z,hz,h0⟩
  have h2 : (2 : L) ≠ 0 := by
    have hK : (2 : K.{v}) ≠ 0 := by decide
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K.{v} L)).mpr hK
  have he : ![(1 : L),0] ∈ W := by
    have hw := h ⟨sr 0⟩ y hy
    change ((!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom L)) *ᵥ y ∈ W at hw
    have hm := W.smul_mem (2 * y 0)⁻¹ (W.add_mem hy hw)
    convert hm using 1
    ext i
    fin_cases i <;> simp [vecHead, vecTail, ← two_mul]
    field_simp
  refine top_unique fun a _ => ?_
  convert W.add_mem (W.smul_mem (a 0) he) (W.smul_mem (a 1) (swap _ he)) using 1
  ext i
  fin_cases i <;> simp

lemma classify {S : Type*} [CommRing S] [IsLocalRing S] {e : ResidueField S ≃+* K.{v}}
    {σ : G →* GL (Fin 2) S} (h : IsLifting e (rep K.{v}) σ) :
    StrictEquiv e σ ((GeneralLinearGroup.map (toCoeff e)).comp (rep R)) := by
  rw [show (GeneralLinearGroup.map (toCoeff e)).comp (rep R) = rep S from
    MonoidHom.ext (natural _)]
  -- The negative of the sum reduces to the identity since -8 = 1 modulo 3.
  let T := fun g => σ g * (rep S g)⁻¹
  let P : Matrix (Fin 2) (Fin 2) S := -∑ g, (T g).val
  let f := residueToField e
  have ht (g) : f.mapMatrix (T g).val = 1 := by
    change (GeneralLinearGroup.map f (σ g * (rep S g)⁻¹)).val = _
    rw [map_mul, map_inv, natural, show GeneralLinearGroup.map f (σ g) = _ from h g,
      mul_inv_cancel, Units.val_one]
  have hp : f.mapMatrix P = 1 := by
    simp only [P, map_neg, map_sum, ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_ulift, DihedralGroup.card, show 2 * 4 = 8 by rfl]
    rw [← Nat.cast_smul_eq_nsmul K.{v}, ← neg_smul]
    rw [show -((8 : ℕ) : K.{v}) = 1 by decide, one_smul]
  have hu : IsUnit P := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit]
    intro he
    have hh : f P.det = 0 := by
      change e (residue S _) = 0
      rw [he, map_zero]
    rw [RingHom.map_det, hp, det_one] at hh
    exact one_ne_zero hh
  refine ⟨hu.unit, Units.ext hp, fun g => ?_⟩
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Units.ext
  change (σ g).val * P = P * (rep S g).val
  unfold P
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => ?_
  change (σ g * T a).val = (T (g * a) * rep S g).val
  simp [T, mul_assoc]

lemma coeff {T : Type*} [CommRing T] [IsLocalRing T] (e : ResidueField T ≃+* K) :
    CoeffHom eR e (toCoeff e) :=
  fun a => DFunLike.congr_fun (uniq ((residueToField e).comp (toCoeff e)) (residueToField eR)) a

lemma absolute : IsUniversalAbsolute eR (rep K) (rep R) :=
  ⟨natural _, fun _ _ _ _ e _ h => ⟨toCoeff e, ⟨coeff e, classify h⟩, fun _ _ => uniq _ _⟩⟩

-- Conjugate by an integral shear which is the identity modulo 3.
def shear (S : Type*) [CommRing S] : GL (Fin 2) S :=
  GeneralLinearGroup.map (Int.castRingHom S)
    ⟨!![1,3;0,1], !![1,-3;0,1], by decide, by decide⟩

def twist (S : Type*) [CommRing S] : G →* GL (Fin 2) S :=
  (MulAut.conj (shear S)).toMonoidHom.comp (rep S)

lemma twist_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (g : G) :
    GeneralLinearGroup.map f (twist S g) = twist T g := by
  change GeneralLinearGroup.map f (shear S * rep S g * (shear S)⁻¹) = _
  have hs : GeneralLinearGroup.map f (shear S) = shear T := by
    apply Units.ext
    ext i j
    exact map_intCast f _
  rw [map_mul, map_mul, map_inv, hs, natural]
  rfl

lemma lifts : IsLifting eA (rep K.{v}) (twist A) := by
  intro g
  rw [twist_map]
  change shear K.{v} * rep K.{v} g * (shear K.{v})⁻¹ = _
  simp [show shear K.{v} = 1 by apply Units.ext; decide]

lemma traces : TraceGenerates (twist A) := by
  refine top_unique fun a _ => ?_
  obtain ⟨z, rfl⟩ := castOnto a
  exact intCast_mem _ z

def changeLevel : A.{x} →+* A.{w} :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

lemma compat : CoeffHom eA eA changeLevel := by
  intro a
  obtain ⟨z, rfl⟩ := castOnto a
  simp only [map_intCast]

-- Over the identity of ZMod 9, relative conjugacy forces equality.
lemma impossible {f : A.{x} →+* A.{w}} {r : R →+* A.{w}}
    (h : IsUniversalRelative eR eA (rep K) (twist A.{w}) (rep R) r f) : False := by
  obtain ⟨g, ⟨_, _, P, hP, hg⟩, _⟩ := h (twist A.{x}) lifts (twist_map f)
  have he := congrArg (GeneralLinearGroup.map f) (hg ⟨sr 0⟩)
  rw [twist_map, map_mul, map_mul, map_inv, hP, MonoidHom.comp_apply, natural, natural,
    one_mul, inv_one, mul_one] at he
  -- The upper right entry of the conjugated reflection is -6, hence 3 modulo 9.
  have hh := congrArg (fun M : GL (Fin 2) A.{w} => M.val 0 1) he
  exact (by decide : (3 : ZMod 9) ≠ 0) (congrArg ULift.down hh)

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84620.main) := by
  intro H
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  exact impossible (H K 2 G (rep _) (isOpen_discrete _) irr A eA _ lifts traces R eR _
    absolute _ (coeff eA) (classify lifts) A eA _ compat)
