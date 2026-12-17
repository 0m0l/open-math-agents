import OMAStatements.S_mo_406718

open CategoryTheory Limits Filter
open scoped TensorProduct

namespace OMA.Mo406718Proof

open OMA.S_mo_406718

-- The extra index none is the common value outside a finite subset of the integers.
def eventualRing (R : Type) [CommRing R] : Subring (Option ℤ → R) where
  carrier := {f | ∀ᶠ i : ℤ in cofinite, f (some i) = f none}
  zero_mem' := by
    change ∀ᶠ _ : ℤ in cofinite, (0 : R) = 0
    exact Eventually.of_forall fun _ => rfl
  one_mem' := by
    change ∀ᶠ _ : ℤ in cofinite, (1 : R) = 1
    exact Eventually.of_forall fun _ => rfl
  add_mem' {f g} hf hg := by
    change (∀ᶠ i : ℤ in cofinite, f (some i) = f none) at hf
    change (∀ᶠ i : ℤ in cofinite, g (some i) = g none) at hg
    change ∀ᶠ i : ℤ in cofinite, f (some i) + g (some i) = f none + g none
    exact (Eventually.and hf hg).mono fun _ h => congrArg₂ (· + ·) h.1 h.2
  mul_mem' {f g} hf hg := by
    change (∀ᶠ i : ℤ in cofinite, f (some i) = f none) at hf
    change (∀ᶠ i : ℤ in cofinite, g (some i) = g none) at hg
    change ∀ᶠ i : ℤ in cofinite, f (some i) * g (some i) = f none * g none
    exact (Eventually.and hf hg).mono fun _ h => congrArg₂ (· * ·) h.1 h.2
  neg_mem' {f} hf := by
    change ∀ᶠ i : ℤ in cofinite, -f (some i) = -f none
    exact Eventually.mono (show ∀ᶠ i : ℤ in cofinite, f (some i) = f none from hf)
      fun _ h => congrArg Neg.neg h

abbrev E (R : Type) [CommRing R] := ↥(eventualRing R)

lemma E.eventually_eq {R : Type} [CommRing R] (x : E R) :
    ∀ᶠ i : ℤ in cofinite, x.val (some i) = x.val none := x.property

def ec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : E R →+* E S where
  toFun x := ⟨f ∘ x.val, x.eventually_eq.mono fun _ h => congrArg f h⟩
  map_one' := Subtype.ext (funext fun _ => f.map_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => f.map_mul _ _)
  map_zero' := Subtype.ext (funext fun _ => f.map_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => f.map_add _ _)

def constE (R : Type) [CommRing R] : R →+* E R where
  toFun x := ⟨fun _ => x, by
    change ∀ᶠ _ : ℤ in cofinite, x = x
    exact Eventually.of_forall fun _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instAlgebraE (R : Type) [CommRing R] : Algebra R (E R) := (constE R).toAlgebra

@[simp] lemma alg_E {R : Type} [CommRing R] (r : R) (i : Option ℤ) :
    (algebraMap R (E R) r).val i = r := rfl

def E.eval {R : Type} [CommRing R] (i : Option ℤ) : E R →ₐ[R] R where
  __ := (Pi.evalRingHom _ i).comp (eventualRing R).subtype
  commutes' _ := rfl

def cut (s : Finset ℤ) (i : Option ℤ) : Option ↥s :=
  i.bind fun j => if h : j ∈ s then some ⟨j,h⟩ else none

def uncut (s : Finset ℤ) (i : Option ↥s) : Option ℤ := i.map Subtype.val

@[simp] lemma cut_uncut (s : Finset ℤ) (i : Option ↥s) : cut s (uncut s i) = i := by
  cases i with
  | none => rfl
  | some j => simp [cut, uncut, j.property]

lemma cut_subset {s t : Finset ℤ} (h : s ≤ t) (i : Option ℤ) :
    cut s (uncut t (cut t i)) = cut s i := by
  cases i with
  | none => rfl
  | some j =>
    by_cases hj : j ∈ t
    · simp [cut, uncut, hj]
    · have hjs : j ∉ s := fun hx => hj (h hx)
      simp [cut, uncut, hj, hjs]

-- Each finite stage remembers its finite set of indices and the common value.
abbrev Stage (R : Type) (s : Finset ℤ) := Option ↥s → R

def fromStage (R : Type) [CommRing R] (s : Finset ℤ) : Stage R s →ₐ[R] E R where
  toFun x := ⟨fun i => x (cut s i), s.eventually_cofinite_notMem.mono fun _ h => by simp [cut, h]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def toStage (R : Type) [CommRing R] (s : Finset ℤ) : E R →ₐ[R] Stage R s where
  toFun x i := x.val (uncut s i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma to_from (R : Type) [CommRing R] (s : Finset ℤ) (x : Stage R s) :
    toStage R s (fromStage R s x) = x := by ext i; exact congrArg x (cut_uncut s i)

lemma from_inj (R : Type) [CommRing R] (s : Finset ℤ) :
    Function.Injective (fromStage R s) :=
  (show Function.LeftInverse (toStage R s) (fromStage R s) from to_from R s).injective

lemma exists_stage {R : Type} [CommRing R] (x : E R) :
    ∃ s, fromStage R s (toStage R s x) = x := by
  classical
  let hf := eventually_cofinite.mp x.property
  refine ⟨hf.toFinset, Subtype.ext (funext fun i => ?_)⟩
  cases i with
  | none => rfl
  | some j =>
    by_cases h : j ∈ hf.toFinset
    · change x.val (uncut _ (cut _ (some j))) = x.val (some j)
      simp only [cut, uncut, Option.bind_some, dif_pos h, Option.map_some]
    · have heq : x.val (some j) = x.val none := by
        by_contra hn
        exact h (hf.mem_toFinset.mpr hn)
      change x.val (uncut _ (cut _ (some j))) = x.val (some j)
      simp only [cut, uncut, Option.bind_some, dif_neg h, Option.map_none, heq]

lemma from_to_mono {R : Type} [CommRing R] {s t : Finset ℤ} (h : s ≤ t) (x : E R)
    (hx : fromStage R s (toStage R s x) = x) :
    fromStage R t (toStage R t x) = x := by
  apply Subtype.ext
  funext i
  have hi (j : Option ℤ) : x.val (uncut s (cut s j)) = x.val j :=
    congrArg (fun y : E R => y.val j) hx
  change x.val (uncut t (cut t i)) = x.val i
  rw [← hi (uncut t (cut t i)), cut_subset h, hi]

def stageMap (R : Type) [CommRing R] {s t : Finset ℤ} :
    Stage R s →ₐ[R] Stage R t := (toStage R t).comp (fromStage R s)

lemma from_stageMap {R : Type} [CommRing R] {s t : Finset ℤ} (h : s ≤ t) (x : Stage R s) :
    fromStage R t (stageMap R x) = fromStage R s x :=
  from_to_mono h _ (congrArg (fromStage R s) (to_from R s x))

def stageDiagram (R : Type) [CommRing R] : Finset ℤ ⥤ CommRingCat where
  obj s := CommRingCat.of (Stage R s)
  map _ := CommRingCat.ofHom (stageMap R).toRingHom
  map_id s := by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact to_from R s x
  map_comp {s t u} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg (toStage R u) (from_stageMap (leOfHom f) x).symm

def stageCocone (R : Type) [CommRing R] : Cocone (stageDiagram R) where
  pt := CommRingCat.of (E R)
  ι :=
    { app := fun s => CommRingCat.ofHom (fromStage R s).toRingHom
      naturality := fun s t h => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact from_stageMap (leOfHom h) x }

noncomputable def stageColimit (R : Type) [CommRing R] : IsColimit (stageCocone R) := by
  letI := reflectsColimit_of_reflectsIsomorphisms (stageDiagram R) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨s, hs⟩ := exists_stage (R := R) x
    exact ⟨s, toStage R s x, hs.symm⟩
  · intro s x y h
    exact ⟨s, 𝟙 s, congrArg (fun z => (stageDiagram R).map (𝟙 s) z) (from_inj R s h)⟩

lemma indE (R : Type) [CommRing R] :
    IndEtale (CommRingCat.ofHom (constE R)) := by
  refine ⟨Finset ℤ, inferInstance, inferInstance, stageDiagram R, ?_, (stageCocone R).ι,
    stageColimit R, ?_⟩
  · exact { app := fun s => CommRingCat.ofHom (algebraMap R (Stage R s))
            naturality := fun s t _ => by
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro x
              exact ((stageMap R (s := s) (t := t)).commutes x).symm }
  · intro s
    refine ⟨?_, rfl⟩
    change (algebraMap R (Stage R s)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance

open Algebra.TensorProduct

-- The diagonal of a finitely presented étale algebra is cut out by an idempotent.
lemma diag_idempotent (R D : Type) [CommRing R] [CommRing D] [Algebra R D]
    [Algebra.Etale R D] :
    ∃ e : D ⊗[R] D, IsIdempotentElem e ∧
      RingHom.ker (lmul' R (S := D)).toRingHom = Ideal.span {e} := by
  let mu := lmul' R (S := D)
  have hs : Function.Surjective mu := fun x => ⟨1 ⊗ₜ x, by simp [mu, lmul'_apply_tmul]⟩
  let : Algebra (D ⊗[R] D) D := mu.toRingHom.toAlgebra
  have ht : IsScalarTower R (D ⊗[R] D) D :=
    IsScalarTower.of_algebraMap_eq fun r => (mu.commutes r).symm
  have hDE : Algebra.Etale R (D ⊗[R] D) := Algebra.Etale.comp R D _
  have hE : Algebra.Etale (D ⊗[R] D) D := Algebra.Etale.of_restrictScalars R _ _
  have hker := (Algebra.FormallyEtale.iff_of_surjective hs).mp
    (inferInstance : Algebra.FormallyEtale (D ⊗[R] D) D)
  exact (Ideal.isIdempotentElem_iff_of_fg _ (Algebra.FinitePresentation.ker_fG_of_surjective mu hs)).mp hker

-- Agreement after a reduction of a domain forces agreement in the domain.
lemma eq_of_reduction {R D K F : Type} [CommRing R] [CommRing D] [CommRing K] [CommRing F]
    [IsDomain K] [Nontrivial F] [Algebra R D] [Algebra R K] [Algebra.Etale R D]
    (f g : D →ₐ[R] K) (r : K →+* F) (h : ∀ x, r (f x) = r (g x)) : f = g := by
  obtain ⟨e, he, hker⟩ := diag_idempotent R D
  let sigma : D ⊗[R] D →ₐ[R] K := lift f g fun _ _ => Commute.all _ _
  have heker : lmul' R e = 0 := by
    apply (RingHom.mem_ker (f := (lmul' R (S := D)).toRingHom)).mp
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hr (z : D ⊗[R] D) : r (sigma z) = r (f (lmul' R z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [sigma, lift_tmul, lmul'_apply_tmul, h b]
    | add a b ha hb => simp [ha, hb]
  have hzero : sigma e = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map sigma) with hz | ho
    · exact hz
    · have h' := hr e
      rw [ho, heker, map_zero, map_zero, map_one] at h'
      exact (one_ne_zero h').elim
  ext1 x
  let d : D ⊗[R] D := x ⊗ₜ 1 - 1 ⊗ₜ x
  have hd : d ∈ RingHom.ker (lmul' R (S := D)).toRingHom := by
    apply RingHom.mem_ker.mpr
    simp [d, lmul'_apply_tmul]
  rw [hker] at hd
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hd
  apply sub_eq_zero.mp
  calc
    f x - g x = sigma d := by simp [d, sigma, lift_tmul]
    _ = 0 := by rw [← hc, map_mul, hzero, mul_zero]

noncomputable section

abbrev P := Polynomial ℚ

def ev (t : ℚ) : P →+* ℚ := Polynomial.evalRingHom t

def leftNode (t : ℚ) : (P × P) →+* ℚ := (ev t).comp (RingHom.fst P P)

def rightNode (t : ℚ) : (P × P) →+* ℚ := (ev t).comp (RingHom.snd P P)

def nodeRing (t : ℚ) : Subring (P × P) := (leftNode t).eqLocus (rightNode t)

def baseRing : Subring (P × P) := nodeRing 0 ⊓ nodeRing 1

abbrev A := ↥baseRing

def shift (i : Option ℤ) : Option ℤ := i.map (· + 1)

def unshift (i : Option ℤ) : Option ℤ := i.map (· - 1)

@[simp] lemma shift_unshift (i : Option ℤ) : shift (unshift i) = i := by
  cases i <;> simp [shift, unshift, sub_add_cancel]

@[simp] lemma unshift_shift (i : Option ℤ) : unshift (shift i) = i := by
  cases i <;> simp [shift, unshift]

def reindex {R : Type} [CommRing R] (t : ℤ → ℤ) (ht : Function.Injective t) : E R →+* E R where
  toFun x := ⟨x.val ∘ Option.map t, by
    change ∀ᶠ i : ℤ in cofinite, x.val (some (t i)) = x.val none
    exact ht.tendsto_cofinite.eventually x.eventually_eq⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

-- The gluing at zero shifts one branch. The gluing at one pairs the same indices.
def coverRing : Subring (E (P × P)) :=
  ((ec (leftNode 0)).eqLocus ((reindex (· + 1) (add_left_injective 1)).comp (ec (rightNode 0)))) ⊓
    ((ec (leftNode 1)).eqLocus (ec (rightNode 1)))

abbrev B := ↥coverRing

def baseToB : A →+* B :=
  ((constE (P × P)).comp baseRing.subtype).codRestrict coverRing fun x => by
    refine ⟨?_, ?_⟩
    · exact Subtype.ext (funext fun _ => x.property.1)
    · exact Subtype.ext (funext fun _ => x.property.2)

instance : Algebra A B := baseToB.toAlgebra

instance : Algebra A P := ((RingHom.fst P P).comp baseRing.subtype).toAlgebra

def evalLeft (i : Option ℤ) : B →ₐ[A] P where
  __ := (RingHom.fst P P).comp ((E.eval i).toRingHom.comp coverRing.subtype)
  commutes' _ := rfl

def evalRight (i : Option ℤ) : B →+* P :=
  (RingHom.snd P P).comp ((E.eval i).toRingHom.comp coverRing.subtype)

-- Keep the two scalar structures separate.
abbrev RightP := ULift.{0} P

instance : IsDomain RightP := (ULift.ringEquiv : RightP ≃+* P).toMulEquiv.isDomain

instance : Algebra A RightP :=
  (ULift.ringEquiv.symm.toRingHom.comp ((RingHom.snd P P).comp baseRing.subtype)).toAlgebra

def evalRightAlg (i : Option ℤ) : B →ₐ[A] RightP where
  __ := ULift.ringEquiv.symm.toRingHom.comp (evalRight i)
  commutes' _ := rfl

lemma glueZero (x : B) (i : Option ℤ) : ev 0 (evalLeft i x) = ev 0 (evalRight (shift i) x) :=
  congrArg (fun y : E ℚ => y.val i) x.property.1

lemma glueOne (x : B) (i : Option ℤ) : ev 1 (evalLeft i x) = ev 1 (evalRight i x) :=
  congrArg (fun y : E ℚ => y.val i) x.property.2

-- Agreement at the common value propagates backward through the two gluings.
lemma etale_image_equal {D : Type} [CommRing D] [Algebra A D] [Algebra.Etale A D]
    (f : D →ₐ[A] B) (d : D) (i : ℤ) : evalLeft (some i) (f d) = evalLeft none (f d) := by
  let p (j : Option ℤ) := (evalLeft j).comp f
  let q (j : Option ℤ) := (evalRightAlg j).comp f
  have hstep (n : ℤ) (hn : p (some (n + 1)) = p none) : p (some n) = p none := by
    have hq : q (some (n + 1)) = q none := by
      apply eq_of_reduction _ _ ((ev 1).comp ULift.ringEquiv.toRingHom)
      intro x
      change ev 1 (evalRight (some (n + 1)) (f x)) = ev 1 (evalRight none (f x))
      rw [← glueOne (f x), ← glueOne (f x)]
      exact congrArg (fun g : D →ₐ[A] P => ev 1 (g x)) hn
    apply eq_of_reduction _ _ (ev 0)
    intro x
    change ev 0 (evalLeft (some n) (f x)) = ev 0 (evalLeft none (f x))
    rw [glueZero (f x), glueZero (f x)]
    exact congrArg (fun g : D →ₐ[A] RightP => ev 0 (g x).down) hq
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A D).out
  have hall (x : D) : ∀ᶠ n : ℤ in cofinite, p (some n) x = p none x :=
    (f x).val.eventually_eq.mono fun _ h => congrArg Prod.fst h
  have hall' : ∀ᶠ n : ℤ in cofinite, p (some n) = p none := by
    have h := Filter.eventually_all.2 fun x : ↥s => hall x.val
    exact h.mono fun n hn => AlgHom.ext_of_adjoin_eq_top hs fun x hx => hn ⟨x, hx⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (atTop_le_cofinite hall')
  have hnat (m : ℕ) (h : p (some (i + m)) = p none) : p (some i) = p none := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      apply ih
      apply hstep
      simpa [Nat.cast_succ, add_assoc] using h
  have hN' := hN (i + (N - i).toNat) (by omega)
  exact congrArg (fun g : D →ₐ[A] P => g d) (hnat _ hN')

def witness : B := by
  let f : Option ℤ → P × P := fun i => if i = some 0 then (Polynomial.X, Polynomial.X) else (0, 0)
  let e : E (P × P) := ⟨f, by
    change ∀ᶠ i : ℤ in cofinite, f (some i) = f none
    exact (eventually_cofinite_ne 0).mono fun i hi => by simp [f, hi]⟩
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    funext i
    change Polynomial.eval 0 (f i).1 = Polynomial.eval 0 (f (shift i)).2
    have hz (j : Option ℤ) : Polynomial.eval 0 (f j).1 = 0 := by
      by_cases hj : j = some 0 <;> simp [f, hj]
    have hz' (j : Option ℤ) : Polynomial.eval 0 (f j).2 = 0 := by
      by_cases hj : j = some 0 <;> simp [f, hj]
    rw [hz, hz']
  · apply Subtype.ext
    funext i
    change Polynomial.eval 1 (f i).1 = Polynomial.eval 1 (f i).2
    by_cases h : i = some 0 <;> simp [f, h]

lemma witness_ne : evalLeft (some 0) witness ≠ evalLeft none witness := by
  change Polynomial.X ≠ (0 : P)
  exact Polynomial.X_ne_zero

lemma not_indB : ¬ IndEtale (CommRingCat.ofHom baseToB) := by
  rintro ⟨J, _, _, D, t, s, hs, hst⟩
  obtain ⟨j, v, hv⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget CommRingCat) hs) witness
  let : Algebra A (D.obj j) := (t.app j).hom.toAlgebra
  have he : Algebra.Etale A (D.obj j) := (hst j).1
  let f : D.obj j →ₐ[A] B :=
    { __ := (s.app j).hom
      commutes' := fun a => congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of B => g a) (hst j).2 }
  have hv' : f v = witness := hv
  exact witness_ne (hv' ▸ etale_image_equal f v 0)

def remaining (b : Bool) : ℚ := if b then 0 else 1

def omitted (b : Bool) : ℚ := if b then 1 else 0

abbrev V (b : Bool) := ↥(nodeRing (remaining b))

def aPoly (b : Bool) : P := if b then 1 - Polynomial.X else Polynomial.X

lemma aPoly_ne (b : Bool) : aPoly b ≠ 0 := by
  have ha : ev (remaining b) (aPoly b) = 1 := by
    cases b <;> simp [remaining, aPoly, ev]
  exact fun h => one_ne_zero (ha.symm.trans (h ▸ map_zero _))

lemma ev_aPoly (b : Bool) : ev (omitted b) (aPoly b) = 0 := by
  cases b <;> simp [omitted, aPoly, ev]

def aBase (b : Bool) : A :=
  ⟨(aPoly b, aPoly b), by exact ⟨rfl, rfl⟩⟩

def baseToV (b : Bool) : A →+* V b := baseRing.subtype.codRestrict _ fun x => by
  cases b
  · exact x.property.2
  · exact x.property.1

instance (b : Bool) : Algebra A (V b) := (baseToV b).toAlgebra

def aV (b : Bool) : V b := algebraMap A (V b) (aBase b)

lemma base_clears (b : Bool) (x : V b) : ∃ y : A, baseToV b y = aV b * x := by
  let v := aV b * x
  have hz : ev (omitted b) v.val.1 = ev (omitted b) v.val.2 := by
    change ev (omitted b) (aPoly b * x.val.1) = ev (omitted b) (aPoly b * x.val.2)
    rw [map_mul, map_mul, ev_aPoly, zero_mul, zero_mul]
  refine ⟨⟨v.val, ?_⟩, rfl⟩
  cases b
  · exact ⟨hz, v.property⟩
  · exact ⟨v.property, hz⟩

def indexMap (b : Bool) : Option ℤ → Option ℤ :=
  if b then shift else id

def indexInv (b : Bool) : Option ℤ → Option ℤ :=
  if b then unshift else id

@[simp] lemma indexMap_inv (b : Bool) (i : Option ℤ) : indexMap b (indexInv b i) = i := by
  cases b <;> simp [indexMap, indexInv]

@[simp] lemma indexInv_map (b : Bool) (i : Option ℤ) : indexInv b (indexMap b i) = i := by
  cases b <;> simp [indexMap, indexInv]

def port (b : Bool) : B →+* E (V b) where
  toFun x :=
    ⟨fun i => ⟨(x.val.val i |>.1, x.val.val (indexMap b i) |>.2), by
      cases b
      · exact glueOne x i
      · exact glueZero x i⟩, by
      cases b
      · exact x.val.eventually_eq.mono fun _ h => Subtype.ext h
      · have h := (add_left_injective (1 : ℤ)).tendsto_cofinite.eventually x.val.eventually_eq
        refine (x.val.eventually_eq.and h).mono fun i hp => Subtype.ext ?_
        apply Prod.ext
        · change (x.val.val (some i)).1 = (x.val.val none).1
          exact congrArg Prod.fst hp.1
        · change (x.val.val (some (i + 1))).2 = (x.val.val none).2
          exact congrArg Prod.snd hp.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma port_injective (b : Bool) : Function.Injective (port b) := by
  intro x y h
  have hf (i : Option ℤ) := congrArg (fun z : E (V b) => (z.val i).val.1) h
  have hg (i : Option ℤ) := congrArg (fun z : E (V b) => (z.val (indexInv b i)).val.2) h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Prod.ext
  · exact hf i
  · specialize hg i
    change (x.val.val (indexMap b (indexInv b i))).2 =
      (y.val.val (indexMap b (indexInv b i))).2 at hg
    simpa only [indexMap_inv] using hg

-- Multiplication by the chosen polynomial clears the omitted endpoint condition.
lemma port_clears (b : Bool) (x : E (V b)) :
    ∃ y : B, port b y = constE (V b) (aV b) * x := by
  let f (i : Option ℤ) : P × P :=
    (aPoly b * (x.val i).val.1, aPoly b * (x.val (indexInv b i)).val.2)
  let fE : E (P × P) := ⟨f, by
    change ∀ᶠ i : ℤ in cofinite, f (some i) = f none
    cases b
    · exact x.eventually_eq.mono fun _ h => by simp [f, indexInv, h]
    · have h := (sub_left_injective (b := (1 : ℤ))).tendsto_cofinite.eventually x.eventually_eq
      exact (x.eventually_eq.and h).mono fun i hi => by
        change x.val (some i) = x.val none ∧ x.val (some (i - 1)) = x.val none at hi
        simp [f, indexInv, unshift, hi.1, hi.2]⟩
  have hz (i : Option ℤ) : ev 0 (f i).1 = ev 0 (f (shift i)).2 := by
    change ev 0 (aPoly b * (x.val i).val.1) =
      ev 0 (aPoly b * (x.val (indexInv b (shift i))).val.2)
    rw [map_mul, map_mul]
    cases b
    · rw [show ev 0 (aPoly false) = 0 from ev_aPoly false, zero_mul, zero_mul]
    · have h : ev 0 (x.val i).val.1 = ev 0 (x.val i).val.2 := (x.val i).property
      simp only [indexInv, if_true, unshift_shift, h]
  have ho (i : Option ℤ) : ev 1 (f i).1 = ev 1 (f i).2 := by
    change ev 1 (aPoly b * (x.val i).val.1) =
      ev 1 (aPoly b * (x.val (indexInv b i)).val.2)
    rw [map_mul, map_mul]
    cases b
    · have h : ev 1 (x.val i).val.1 = ev 1 (x.val i).val.2 := (x.val i).property
      simp only [indexInv, Bool.false_eq_true, if_false, id_eq, h]
    · rw [show ev 1 (aPoly true) = 0 from ev_aPoly true, zero_mul, zero_mul]
  refine ⟨⟨fE, Subtype.ext (funext hz), Subtype.ext (funext ho)⟩, ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change (aPoly b * (x.val i).val.1, aPoly b * (x.val (indexInv b (indexMap b i))).val.2) =
    (aPoly b * (x.val i).val.1, aPoly b * (x.val i).val.2)
  rw [indexInv_map]

end

section LocalModels

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma away_of_clearing (f : R →+* S) (hf : Function.Injective f) (a : R)
    [Algebra S T] [IsLocalization.Away (f a) T]
    (hclear : ∀ s : S, ∃ r : R, f r = f a * s) :
    letI : Algebra R T := ((algebraMap S T).comp f).toAlgebra
    IsLocalization.Away a T := by
  let : Algebra R T := ((algebraMap S T).comp f).toAlgebra
  refine IsLocalization.Away.mk a (IsLocalization.Away.algebraMap_isUnit (f a)) ?_ ?_
  · intro z
    obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj (f a) z
    obtain ⟨r, hr⟩ := hclear s
    use n + 1, r
    change z * (algebraMap S T (f a)) ^ (n + 1) = algebraMap S T (f r)
    rw [pow_succ, ← mul_assoc, hs, hr, map_mul, mul_comm]
  · intro x y h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (f a)
      (show algebraMap S T (f x) = algebraMap S T (f y) from h)
    exact ⟨n, hf (by simpa only [map_mul, map_pow] using hn)⟩

lemma awayE (a : R) [Algebra R S] [IsLocalization.Away a S]
    (hinj : Function.Injective (algebraMap R S)) :
    letI : Algebra (E R) (E S) := (ec (algebraMap R S)).toAlgebra
    IsLocalization.Away (constE R a) (E S) := by
  classical
  let : Algebra (E R) (E S) := (ec (algebraMap R S)).toAlgebra
  refine IsLocalization.Away.mk _ ((IsLocalization.Away.algebraMap_isUnit (S := S) a).map (constE S)) ?_ ?_
  · intro x
    obtain ⟨s, hs⟩ := exists_stage x
    let z := toStage S s x
    let den (j : Option ↥s) := (IsLocalization.Away.sec a (z j)).2
    let N := Finset.univ.sup den
    let num (j : Option ↥s) := (IsLocalization.Away.sec a (z j)).1 * a ^ (N - den j)
    have hnum (j : Option ↥s) : z j * algebraMap R S a ^ N = algebraMap R S (num j) := by
      have hj : den j ≤ N := Finset.le_sup (Finset.mem_univ j)
      have hd : z j * algebraMap R S a ^ den j =
          algebraMap R S (IsLocalization.Away.sec a (z j)).1 := by
        simpa only [map_pow] using IsLocalization.Away.sec_spec a (z j)
      dsimp only [num]
      rw [map_mul, map_pow, ← hd, mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    refine ⟨N, fromStage R s num, Subtype.ext (funext fun i => ?_)⟩
    change x.val i * algebraMap R S a ^ N = algebraMap R S (num (cut s i))
    have hi : z (cut s i) = x.val i := congrArg (fun y : E S => y.val i) hs
    rw [← hi]
    exact hnum _
  · intro x y h
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    exact Subtype.ext (funext fun i => hinj (congrArg (fun z : E S => z.val i) h))

end LocalModels

noncomputable section

def W (b : Bool) := Localization.Away (aV b)

instance (b : Bool) : CommRing (W b) :=
  inferInstanceAs (CommRing (Localization.Away (aV b)))

instance (b : Bool) : Algebra (V b) (W b) :=
  inferInstanceAs (Algebra (V b) (Localization.Away (aV b)))

instance (b : Bool) : IsLocalization.Away (aV b) (W b) :=
  inferInstanceAs (IsLocalization.Away (aV b) (Localization.Away (aV b)))

instance (b : Bool) : Algebra A (W b) :=
  ((algebraMap (V b) (W b)).comp (baseToV b)).toAlgebra

lemma baseToV_injective (b : Bool) : Function.Injective (baseToV b) :=
  fun _ _ h => Subtype.ext (congrArg (fun v : V b => v.val) h)

instance (b : Bool) : IsLocalization.Away (aBase b) (W b) :=
  @away_of_clearing A (V b) (W b) _ _ _ (baseToV b) (baseToV_injective b)
    (aBase b) _ (by change IsLocalization.Away (aV b) (W b); infer_instance) (base_clears b)

lemma vToW_inj (b : Bool) : Function.Injective (algebraMap (V b) (W b)) := by
  intro x y h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (aV b) h
  apply Subtype.ext
  apply Prod.ext
  · have he := congrArg (fun z : V b => z.val.1) hn
    change aPoly b ^ n * x.val.1 = aPoly b ^ n * y.val.1 at he
    exact mul_left_cancel₀ (pow_ne_zero _ (aPoly_ne b)) he
  · have he := congrArg (fun z : V b => z.val.2) hn
    change aPoly b ^ n * x.val.2 = aPoly b ^ n * y.val.2 at he
    exact mul_left_cancel₀ (pow_ne_zero _ (aPoly_ne b)) he

instance (b : Bool) : Algebra B (E (W b)) :=
  ((ec (algebraMap (V b) (W b))).comp (port b)).toAlgebra

instance (b : Bool) : Algebra A (E (W b)) :=
  ((constE (W b)).comp (algebraMap A (W b))).toAlgebra

instance (b : Bool) : IsScalarTower A (W b) (E (W b)) :=
  by apply IsScalarTower.of_algebraMap_eq; intro a; rfl

instance (b : Bool) : IsScalarTower A B (E (W b)) :=
  by apply IsScalarTower.of_algebraMap_eq; intro a; rfl

lemma port_a (b : Bool) :
    port b (algebraMap A B (aBase b)) = constE (V b) (aV b) := rfl

instance localModel (b : Bool) :
    IsLocalization.Away (algebraMap A B (aBase b)) (E (W b)) := by
  let : Algebra (E (V b)) (E (W b)) := (ec (algebraMap (V b) (W b))).toAlgebra
  have hl : IsLocalization.Away (port b (algebraMap A B (aBase b))) (E (W b)) := by
    rw [port_a]
    exact awayE (aV b) (vToW_inj b)
  exact away_of_clearing (port b) (port_injective b) (algebraMap A B (aBase b)) fun x => by
    rw [port_a]
    exact port_clears b x

instance localPushout (b : Bool) : Algebra.IsPushout A B (W b) (E (W b)) := by
  have heq : Algebra.algebraMapSubmonoid B (Submonoid.powers (aBase b)) =
      Submonoid.powers (algebraMap A B (aBase b)) :=
    Submonoid.map_powers _ _
  have hl : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (aBase b))) (E (W b)) := by
    rw [heq]
    exact localModel b
  exact (Algebra.isLocalization_iff_isPushout (Submonoid.powers (aBase b)) (W b)).mp hl

abbrev C := (b : Bool) → W b

def Epi (U : Bool → Type) [∀ b, CommRing (U b)] : E ((b : Bool) → U b) ≃+* ((b : Bool) → E (U b)) where
  toFun x b := ec (Pi.evalRingHom U b) x
  invFun x := ⟨fun i b => (x b).val i, by
    change ∀ᶠ n : ℤ in cofinite, (fun b => (x b).val (some n)) = fun b => (x b).val none
    exact (Filter.eventually_all.2 (fun b => (x b).eventually_eq)).mono fun _ h => funext h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def coverEquivRing : C ⊗[A] B ≃+* E C :=
  (Algebra.TensorProduct.comm A C B).toRingEquiv.trans
    ((Algebra.TensorProduct.piRight A B B W).toRingEquiv.trans
      ((RingEquiv.piCongrRight fun b => (Algebra.IsPushout.equiv A B (W b) (E (W b))).toRingEquiv).trans
        (Epi W).symm))

def coverEquiv : C ⊗[A] B ≃ₐ[C] E C :=
  { coverEquivRing with
    commutes' c := by
      apply (Epi W).injective
      funext b
      change (Algebra.IsPushout.equiv A B (W b) (E (W b))) (1 ⊗ₜ[A] c b) =
        constE (W b) (c b)
      rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
      rfl }

lemma aBase_add : aBase false + aBase true = 1 := by
  apply Subtype.ext
  apply Prod.ext <;> change Polynomial.X + (1 - Polynomial.X) = (1 : P) <;> ring

lemma cover_faithful : Module.FaithfullyFlat A C := by
  have (b : Bool) : Module.Flat A (W b) :=
    IsLocalization.flat (W b) (Submonoid.powers (aBase b))
  have : Module.Flat A C :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype : (Π₀ b : Bool, W b) ≃ₗ[A] C).symm
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  have h : ∃ b, aBase b ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem (aBase_add ▸ p.asIdeal.add_mem (h false) (h true)) isUnit_one)
  obtain ⟨b, hb⟩ := h
  have hr : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (W b))) := by
    rw [PrimeSpectrum.localization_away_comap_range (W b) (aBase b)]
    exact hb
  obtain ⟨q, hq⟩ := hr
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom W b) q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact hq

end

section FlatnessOfEventualSequences

variable (R : Type) [CommRing R]

def coordDiff (x : E R) (i : Option ℤ) : R :=
  match i with
  | none => x.val none
  | some n => x.val (some n) - x.val none

lemma finiteDiff (x : E R) : (Function.support (coordDiff R x)).Finite := by
  refine ((Set.finite_singleton none).union
      ((eventually_cofinite.mp x.eventually_eq).image some)).subset ?_
  intro i hi
  cases i with
  | none => exact Or.inl rfl
  | some n =>
    exact Or.inr ⟨n, fun h => hi (sub_eq_zero.mpr h), rfl⟩

noncomputable def ecoords : E R ≃ₗ[R] (Option ℤ →₀ R) where
  toFun x := Finsupp.ofSupportFinite (coordDiff R x) (finiteDiff R x)
  invFun f := ⟨fun i => match i with
     | none => f none
     | some n => f (some n) + f none, by
       change ∀ᶠ n : ℤ in cofinite, f (some n) + f none = f none
       have h : {n : ℤ | some n ∈ f.support}.Finite :=
         f.support.finite_toSet.preimage (fun _ _ _ _ h => Option.some.inj h)
       exact h.eventually_cofinite_notMem.mono fun n hn => by
         rw [Finsupp.notMem_support_iff.mp hn, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i <;> simp [Finsupp.ofSupportFinite_coe, coordDiff]
  right_inv f := by
    ext i
    cases i <;> simp [Finsupp.ofSupportFinite_coe, coordDiff]
  map_add' x y := by
    ext i
    cases i with
    | none => rfl
    | some n =>
      change x.val (some n) + y.val (some n) - (x.val none + y.val none) =
        x.val (some n) - x.val none + (y.val (some n) - y.val none)
      ring
  map_smul' r x := by
    ext i
    cases i with
    | none => rfl
    | some n =>
      change r * x.val (some n) - r * x.val none = r * (x.val (some n) - x.val none)
      exact (mul_sub _ _ _).symm

lemma exists_diag_stage (z : E R ⊗[R] E R) :
    ∃ (s : Finset ℤ) (v : Stage R s ⊗[R] Stage R s),
      map (fromStage R s) (fromStage R s) v = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | tmul x y =>
    obtain ⟨s, hs⟩ := exists_stage x
    obtain ⟨t, ht⟩ := exists_stage y
    exact ⟨s ⊔ t, toStage R (s ⊔ t) x ⊗ₜ toStage R (s ⊔ t) y, by
      rw [map_tmul, from_to_mono le_sup_left x hs, from_to_mono le_sup_right y ht]⟩
  | add x y hx hy =>
    obtain ⟨s, v, hv⟩ := hx
    obtain ⟨t, w, hw⟩ := hy
    let u := s ⊔ t
    let f := stageMap R (s := s) (t := u)
    let g := stageMap R (s := t) (t := u)
    have hf : (fromStage R u).comp f = fromStage R s :=
      AlgHom.ext (from_stageMap le_sup_left)
    have hg : (fromStage R u).comp g = fromStage R t :=
      AlgHom.ext (from_stageMap le_sup_right)
    refine ⟨u, map f f v + map g g w, ?_⟩
    rw [map_add, ← AlgHom.comp_apply, ← map_comp, hf, hv,
      ← AlgHom.comp_apply, ← map_comp, hg, hw]

-- Invert the elements mapping to one to realize the surjection as a localization.
lemma surj_flat_of_annihilator {D K : Type} [CommRing D] [CommRing K]
    (f : D →+* K) (hs : Function.Surjective f)
    (ha : ∀ z, f z = 0 → ∃ e, f e = 0 ∧ z * e = z) : f.Flat := by
  let : Algebra D K := f.toAlgebra
  let M : Submonoid D := (⊥ : Submonoid K).comap f
  have : IsLocalization M K := ⟨{
    map_units := by
      rintro ⟨x, hx⟩
      change IsUnit (f x)
      have he : f x = 1 := hx
      rw [he]
      exact isUnit_one
    surj := by
      intro x
      obtain ⟨a, rfl⟩ := hs x
      refine ⟨(a, 1), ?_⟩
      change f a * f 1 = f a
      rw [map_one, mul_one]
    exists_of_eq := by
      intro x y h
      change f x = f y at h
      obtain ⟨e, he, hxy⟩ := ha (x - y) (by rw [map_sub, h, sub_self])
      refine ⟨⟨1 - e, show f (1 - e) = 1 by simp [he]⟩, ?_⟩
      change (1 - e) * x = (1 - e) * y
      linear_combination -hxy }⟩
  exact IsLocalization.flat K M

lemma weakE : Algebra.WeaklyEtale R (E R) := by
  refine ⟨Module.Flat.of_linearEquiv (ecoords R), ?_⟩
  let mu := lmul' R (S := E R)
  apply surj_flat_of_annihilator mu.toRingHom (fun x => ⟨1 ⊗ₜ x, by simp [mu, lmul'_apply_tmul]⟩)
  intro z hz
  obtain ⟨s, z0, rfl⟩ := exists_diag_stage R z
  let a := fromStage R s
  let m := map a a
  let mu0 := lmul' R (S := Stage R s)
  have hm : mu.comp m = a.comp mu0 := by
    ext <;> rfl
  have hm_apply (x : Stage R s ⊗[R] Stage R s) : mu (m x) = a (mu0 x) :=
    AlgHom.congr_fun hm x
  have hz0 : mu0 z0 = 0 := from_inj R s (by
    change a (mu0 z0) = a 0
    rw [← hm_apply, map_zero]
    exact hz)
  obtain ⟨e, he, hgen⟩ := diag_idempotent R (Stage R s)
  have he0 : mu0 e = 0 := by
    apply (RingHom.mem_ker (f := mu0.toRingHom)).mp
    rw [hgen]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hzker : z0 ∈ RingHom.ker mu0.toRingHom := RingHom.mem_ker.mpr hz0
  rw [hgen] at hzker
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hzker
  refine ⟨m e, ?_, ?_⟩
  · change mu (m e) = 0
    rw [hm_apply, he0, map_zero]
  · change m z0 * m e = m z0
    rw [← map_mul, ← hc, mul_assoc, he.eq]

end FlatnessOfEventualSequences

section Descent

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

lemma weak_of_equiv (e : S ≃ₐ[R] T) [Algebra.WeaklyEtale R T] : Algebra.WeaklyEtale R S := by
  refine ⟨Module.Flat.of_linearEquiv e.toLinearEquiv, ?_⟩
  let q := Algebra.TensorProduct.congr e e
  have h : (lmul' R (S := S)).toRingHom =
      e.symm.toRingEquiv.toRingHom.comp ((lmul' R (S := T)).toRingHom.comp q.toRingEquiv.toRingHom) := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [q, lmul'_apply_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [h]
  exact ((RingHom.Flat.of_bijective q.bijective).comp
    (Algebra.WeaklyEtale.flat_lmul' R T)).comp (RingHom.Flat.of_bijective e.symm.bijective)

-- The multiplication map after base change is the base change of the multiplication map.
lemma weak_desc [Module.FaithfullyFlat R T] [Algebra.WeaklyEtale T (T ⊗[R] S)] :
    Algebra.WeaklyEtale R S := by
  refine ⟨Module.Flat.of_flat_tensorProduct R S T, ?_⟩
  let D := S ⊗[R] S
  let Y := T ⊗[R] S
  let V := D ⊗[R] T
  let mu := lmul' R (S := S)
  let : Algebra D S := mu.toRingHom.toAlgebra
  have : IsScalarTower R D S := IsScalarTower.of_algebraMap_eq fun r => (mu.commutes r).symm
  let e : Y ⊗[T] Y ≃ₐ[T] T ⊗[R] D :=
    (Algebra.TensorProduct.cancelBaseChange R T T Y S).trans
      (Algebra.TensorProduct.assoc R R T T S S)
  let q : V ≃+* Y ⊗[T] Y :=
    (Algebra.TensorProduct.comm R D T).toRingEquiv.trans e.symm.toRingEquiv
  let j : V ⊗[D] S ≃+* Y :=
    (Algebra.TensorProduct.comm D V S).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange R D S S T).toRingEquiv.trans
        (Algebra.TensorProduct.comm R S T).toRingEquiv)
  let alg : Algebra V (V ⊗[D] S) :=
    Algebra.TensorProduct.leftAlgebra (R := D) (S := V) (A := V) (B := S)
  let f := @algebraMap V (V ⊗[D] S) _ _ alg
  let g : V →+* Y := (lmul' T (S := Y)).toRingHom.comp q.toRingHom
  have hg : j.toRingHom.comp f = g := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul d t =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a b =>
        change t ⊗ₜ[R] ((a ⊗ₜ[R] b) • (1 : S)) =
          (t ⊗ₜ[R] a) * ((1 : T) ⊗ₜ[R] b)
        change t ⊗ₜ[R] ((a * b) * (1 : S)) = _
        rw [tmul_mul_tmul, mul_one, mul_one]
  have hf : f = j.symm.toRingHom.comp g :=
    RingHom.ext fun x => j.injective (by simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] using RingHom.congr_fun hg x)
  have hflat : @RingHom.Flat V (V ⊗[D] S) _ _ f := by
    rw [hf]
    exact ((RingHom.Flat.of_bijective q.bijective).comp
      (Algebra.WeaklyEtale.flat_lmul' T Y)).comp (RingHom.Flat.of_bijective j.symm.bijective)
  have hV : Module.Flat V (V ⊗[D] S) :=
    (@RingHom.flat_algebraMap_iff V (V ⊗[D] S) _ _ alg).mp hflat
  exact Module.Flat.of_flat_tensorProduct D S V

end Descent

section Result

lemma ind_of_equiv {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (e : S ≃ₐ[R] T) (h : IndEtale (CommRingCat.ofHom (algebraMap R T))) :
    IndEtale (CommRingCat.ofHom (algebraMap R S)) := by
  have : EtaleHom.RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso
  let i := e.toRingEquiv.toCommRingCatIso
  have he : CommRingCat.ofHom (algebraMap R S) ≫ i.hom = CommRingCat.ofHom (algebraMap R T) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext e.commutes
  rw [← IndEtale.cancel_right_of_respectsIso _ i.hom, he]
  exact h

lemma cover_ind : IndEtale (CommRingCat.ofHom (algebraMap C (C ⊗[A] B))) :=
  ind_of_equiv coverEquiv (indE C)

lemma weakB : Algebra.WeaklyEtale A B := by
  have : Module.FaithfullyFlat A C := cover_faithful
  have : Algebra.WeaklyEtale C (E C) := weakE C
  have : Algebra.WeaklyEtale C (C ⊗[A] B) := weak_of_equiv coverEquiv
  exact weak_desc (T := C)

end Result

end OMA.Mo406718Proof

open OMA.Mo406718Proof in
theorem OMA.solution : type_of% @OMA.S_mo_406718.main := by
  exact ⟨⟨A, B, inferInstance, inferInstance, inferInstance, weakB, not_indB⟩,
    ⟨A, B, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      cover_faithful, weakB, not_indB, cover_ind⟩⟩
