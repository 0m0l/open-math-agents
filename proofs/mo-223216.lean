import OMAStatements.S_mo_223216
import Mathlib

open CategoryTheory OMA.S_mo_223216

namespace OMA223216

universe u

lemma map_eq_of_eq {F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} {A B : CommRingCat.{u}}
    {f g : A ⟶ B} (h : f = g) (x : F.obj A) : F.map f x = F.map g x := by subst h; rfl

lemma map_comp_apply {F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} {A B C : CommRingCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (x : F.obj A) : F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp]; rfl

lemma map_id_apply {F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} {A : CommRingCat.{u}}
    (x : F.obj A) : F.map (𝟙 A) x = x := by
  rw [F.map_id]; rfl

lemma nat_apply {F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} (τ : F ⟶ G)
    {A B : CommRingCat.{u}} (f : A ⟶ B) (x : F.obj A) :
    G.map f (τ.app A x) = τ.app B (F.map f x) :=
  (congrArg (fun φ : F.obj A ⟶ G.obj B => φ x) (τ.naturality f)).symm

lemma const_comp_eval0 (R : CommRingCat.{u}) : constHom R ≫ eval0Hom R = 𝟙 R := by
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro r
  change Polynomial.eval 0 (Polynomial.C r) = r
  simp

lemma part1 (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (R : CommRingCat.{u}) :
    (∃ e : F.obj (polyFunctor.obj R) ≃+ F.obj R × (NFun F 1).obj R,
      (∀ x, (e x).1 = F.map (eval0Hom R) x) ∧
      (∀ a b, e.symm (a, b) = F.map (constHom R) a + N1toF F R b)) ∧
    (Subsingleton ((NFun F 1).obj R) ↔ Function.Bijective (F.map (constHom R)).hom) := by
  have hcomp : ∀ a : F.obj R, F.map (eval0Hom R) (F.map (constHom R) a) = a := fun a => by
    rw [map_comp_apply, const_comp_eval0, map_id_apply]
  let toF : F.obj (polyFunctor.obj R) → F.obj R × (NFun F 1).obj R := fun x =>
    (F.map (eval0Hom R) x,
     ⟨x - F.map (constHom R) (F.map (eval0Hom R) x), by
       change F.map (eval0Hom R) (x - F.map (constHom R) (F.map (eval0Hom R) x)) = 0
       rw [map_sub, hcomp, sub_self]⟩)
  let fromF : F.obj R × (NFun F 1).obj R → F.obj (polyFunctor.obj R) := fun p =>
    F.map (constHom R) p.1 + N1toF F R p.2
  let e : F.obj (polyFunctor.obj R) ≃+ F.obj R × (NFun F 1).obj R :=
    { toFun := toF
      invFun := fromF
      left_inv := fun x => by
        change F.map (constHom R) (F.map (eval0Hom R) x) +
          (x - F.map (constHom R) (F.map (eval0Hom R) x)) = x
        abel
      right_inv := fun ⟨a, b⟩ => by
        have hb0 : F.map (eval0Hom R) (N1toF F R b) = 0 := b.2
        apply Prod.ext
        · change F.map (eval0Hom R) (F.map (constHom R) a + N1toF F R b) = a
          rw [map_add, hcomp, hb0, add_zero]
        · apply Subtype.ext
          change (F.map (constHom R) a + N1toF F R b) -
            F.map (constHom R) (F.map (eval0Hom R) (F.map (constHom R) a + N1toF F R b)) =
            N1toF F R b
          rw [map_add, hcomp, hb0, add_zero, add_sub_cancel_left]
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add _ x y
        · apply Subtype.ext
          change (x + y) - F.map (constHom R) (F.map (eval0Hom R) (x + y)) =
            (x - F.map (constHom R) (F.map (eval0Hom R) x)) +
            (y - F.map (constHom R) (F.map (eval0Hom R) y))
          rw [map_add, map_add]; abel }
  refine ⟨⟨e, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  constructor
  · intro hsub
    refine ⟨fun a b hab => by rw [← hcomp a, ← hcomp b]; exact congrArg _ hab, fun x => ?_⟩
    refine ⟨(e x).1, ?_⟩
    have h0 : (e x).2 = 0 := @Subsingleton.elim _ hsub _ _
    have hinv := e.symm_apply_apply x
    rw [show e x = ((e x).1, 0) from Prod.ext rfl h0] at hinv
    change F.map (constHom R) (e x).1 + 0 = x at hinv
    simpa using hinv
  · rintro ⟨_, hsurj⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨r₁, hr₁⟩ := hsurj (N1toF F R a)
    obtain ⟨r₂, hr₂⟩ := hsurj (N1toF F R b)
    have h1 : r₁ = 0 := by rw [← hcomp r₁, hr₁]; exact a.2
    have h2 : r₂ = 0 := by rw [← hcomp r₂, hr₂]; exact b.2
    apply Subtype.ext
    change N1toF F R a = N1toF F R b
    rw [← hr₁, ← hr₂, h1, h2]

-- Commuting idempotent decomposition in any `AddCommGroup`.
def compTerm {A : Type u} [AddCommGroup A] :
    ∀ {n : ℕ}, (Fin n → A →+ A) → Finset (Fin n) → (A →+ A)
  | 0, _, _ => AddMonoidHom.id A
  | n + 1, E, T =>
    let T' : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ T)
    let rest := compTerm (fun i => E i.castSucc) T'
    if Fin.last n ∈ T then (AddMonoidHom.id A - E (Fin.last n)).comp rest
    else (E (Fin.last n)).comp rest

lemma compTerm_sum {A : Type u} [AddCommGroup A] :
    ∀ {n : ℕ} (E : Fin n → A →+ A) (x : A),
      ∑ T : Finset (Fin n), compTerm E T x = x
  | 0, _, x => by
    have : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T; simp [Finset.eq_empty_of_isEmpty]
    rw [this, Finset.sum_singleton]; rfl
  | n + 1, E, x => by
    let eEquiv : Finset (Fin (n + 1)) ≃ Finset (Fin n) × Bool :=
      { toFun := fun T => (Finset.univ.filter (fun i => i.castSucc ∈ T), decide (Fin.last n ∈ T))
        invFun := fun ⟨T', b⟩ =>
          let base := T'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
          if b then insert (Fin.last n) base else base
        left_inv := fun T => by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · by_cases h : Fin.last n ∈ T <;> simp [h, Fin.castSucc_ne_last]
          · by_cases h : Fin.last n ∈ T <;> simp [h]
        right_inv := fun ⟨T', b⟩ => by
          apply Prod.ext
          · ext i; cases b <;> simp [Fin.castSucc_ne_last]
          · cases b <;> simp [Fin.castSucc_ne_last] }
    rw [← Equiv.sum_comp eEquiv.symm, Fintype.sum_prod_type]
    have hpair : ∀ T' : Finset (Fin n),
        compTerm E (eEquiv.symm (T', false)) x + compTerm E (eEquiv.symm (T', true)) x =
        compTerm (fun i => E i.castSucc) T' x := by
      intro T'
      have hf1 : Fin.last n ∉ eEquiv.symm (T', false) := by simp [eEquiv]
      have ht1 : Fin.last n ∈ eEquiv.symm (T', true) := by simp [eEquiv]
      have hf2 : Finset.univ.filter (fun i => i.castSucc ∈ eEquiv.symm (T', false)) = T' := by
        ext i; simp [eEquiv]
      have ht2 : Finset.univ.filter (fun i => i.castSucc ∈ eEquiv.symm (T', true)) = T' := by
        ext i; simp [eEquiv, Fin.castSucc_ne_last]
      simp only [compTerm, hf1, ht1, hf2, ht2, ↓reduceIte, AddMonoidHom.comp_apply,
        AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
      abel
    have : ∑ T' : Finset (Fin n), ∑ b : Bool, compTerm E (eEquiv.symm (T', b)) x =
        ∑ T' : Finset (Fin n), compTerm (fun i => E i.castSucc) T' x := by
      refine Finset.sum_congr rfl fun T' _ => ?_
      rw [Fintype.sum_bool, add_comm, hpair T']
    rw [this, compTerm_sum]

lemma compTerm_apply_mem {A : Type u} [AddCommGroup A] :
    ∀ {n : ℕ} (E : Fin n → A →+ A)
      (_hcomm : ∀ i j a, E i (E j a) = E j (E i a))
      (_hidem : ∀ i a, E i (E i a) = E i a)
      (T : Finset (Fin n)) (j : Fin n),
      j ∈ T → ∀ x, E j (compTerm E T x) = 0
  | 0, _, _, _, _, j, _, _ => Fin.elim0 j
  | n + 1, E, hcomm, hidem, T, j, hj, x => by
    refine Fin.lastCases ?_ (fun i => ?_) j hj
    · intro hlast
      simp [compTerm, hlast, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, hidem]
    · intro hi
      have hi' : i ∈ Finset.univ.filter (fun k => k.castSucc ∈ T) := by simpa using hi
      have ih := compTerm_apply_mem (fun k => E k.castSucc)
        (fun a b => hcomm a.castSucc b.castSucc) (fun a => hidem a.castSucc)
        (Finset.univ.filter (fun k => k.castSucc ∈ T)) i hi' x
      by_cases hlast : Fin.last n ∈ T
      · simp only [compTerm, hlast, ↓reduceIte, AddMonoidHom.comp_apply,
          AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub]
        rw [hcomm i.castSucc (Fin.last n), ih, map_zero, sub_self]
      · simp only [compTerm, hlast, ↓reduceIte, AddMonoidHom.comp_apply]
        rw [hcomm i.castSucc (Fin.last n), ih, map_zero]

lemma compTerm_apply_not_mem {A : Type u} [AddCommGroup A] :
    ∀ {n : ℕ} (E : Fin n → A →+ A)
      (_hcomm : ∀ i j a, E i (E j a) = E j (E i a))
      (_hidem : ∀ i a, E i (E i a) = E i a)
      (T : Finset (Fin n)) (j : Fin n),
      j ∉ T → ∀ x, E j (compTerm E T x) = compTerm E T x
  | 0, _, _, _, _, j, _, _ => Fin.elim0 j
  | n + 1, E, hcomm, hidem, T, j, hj, x => by
    refine Fin.lastCases ?_ (fun i => ?_) j hj
    · intro hlast
      simp [compTerm, hlast, AddMonoidHom.comp_apply, hidem]
    · intro hi
      have hi' : i ∉ Finset.univ.filter (fun k => k.castSucc ∈ T) := by simpa using hi
      have ih := compTerm_apply_not_mem (fun k => E k.castSucc)
        (fun a b => hcomm a.castSucc b.castSucc) (fun a => hidem a.castSucc)
        (Finset.univ.filter (fun k => k.castSucc ∈ T)) i hi' x
      by_cases hlast : Fin.last n ∈ T
      · simp only [compTerm, hlast, ↓reduceIte, AddMonoidHom.comp_apply,
          AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub]
        rw [hcomm i.castSucc (Fin.last n), ih]
      · simp only [compTerm, hlast, ↓reduceIte, AddMonoidHom.comp_apply]
        rw [hcomm i.castSucc (Fin.last n), ih]

-- `MvPolynomial (Fin n) R` zeroing endomorphisms.
noncomputable def mvZeroHom {R : Type u} [CommRing R] {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = j then 0 else MvPolynomial.X i)

lemma mvZeroHom_comm {R : Type u} [CommRing R] {n : ℕ} (i j : Fin n) :
    (mvZeroHom (R := R) i).comp (mvZeroHom j) = (mvZeroHom j).comp (mvZeroHom i) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvZeroHom]
  · intro k
    change mvZeroHom i (mvZeroHom j (MvPolynomial.X k)) = mvZeroHom j (mvZeroHom i (MvPolynomial.X k))
    rw [mvZeroHom, mvZeroHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    by_cases hkj : k = j
    · subst hkj
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]

lemma mvZeroHom_idem {R : Type u} [CommRing R] {n : ℕ} (i : Fin n) :
    (mvZeroHom (R := R) i).comp (mvZeroHom i) = mvZeroHom i := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvZeroHom]
  · intro k
    by_cases hki : k = i <;> simp [mvZeroHom, hki]

noncomputable def mvProjSub {R : Type u} [CommRing R] {n : ℕ} (T : Finset (Fin n)) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin T.card) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    if hi : i ∈ T then MvPolynomial.X ((T.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

noncomputable def mvInclSub {R : Type u} [CommRing R] {n : ℕ} (T : Finset (Fin n)) :
    MvPolynomial (Fin T.card) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun k => MvPolynomial.X (T.orderIsoOfFin rfl k).1

lemma mvIncl_comp_proj {R : Type u} [CommRing R] {n : ℕ} (T : Finset (Fin n)) :
    (mvInclSub (R := R) T).comp (mvProjSub T) =
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∈ T then MvPolynomial.X i else 0) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvInclSub, mvProjSub]
  · intro i
    by_cases hi : i ∈ T
    · simp only [RingHom.comp_apply, mvProjSub, mvInclSub, MvPolynomial.eval₂Hom_X', hi,
        ↓reduceDIte, ↓reduceIte]
      exact congrArg (fun x : T => MvPolynomial.X x.1) ((T.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    · simp [mvInclSub, mvProjSub, hi]

-- Helper for `Polynomial (Polynomial R)` swap.
noncomputable def polySwapHom (R : Type u) [CommRing R] :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

lemma polySwapHom_C_X (R : Type u) [CommRing R] :
    polySwapHom R (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [polySwapHom]

lemma polySwapHom_X (R : Type u) [CommRing R] :
    polySwapHom R Polynomial.X = Polynomial.C Polynomial.X := by
  simp [polySwapHom]

lemma polySwapHom_CC (R : Type u) [CommRing R] (r : R) :
    polySwapHom R (Polynomial.C (Polynomial.C r)) = Polynomial.C (Polynomial.C r) := by
  simp [polySwapHom]

lemma polyPoly_ringHom_ext {R S : Type u} [CommRing R] [CommRing S]
    {f g : Polynomial (Polynomial R) →+* S}
    (hCC : ∀ r : R, f (Polynomial.C (Polynomial.C r)) = g (Polynomial.C (Polynomial.C r)))
    (hCX : f (Polynomial.C Polynomial.X) = g (Polynomial.C Polynomial.X))
    (hX : f Polynomial.X = g Polynomial.X) : f = g := by
  apply Polynomial.ringHom_ext
  · intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hCC r, hCX]
  · exact hX

lemma polySwapHom_invol (R : Type u) [CommRing R] :
    (polySwapHom R).comp (polySwapHom R) = RingHom.id _ :=
  polyPoly_ringHom_ext
    (fun r => by simp [polySwapHom_CC])
    (by simp [polySwapHom_C_X, polySwapHom_X])
    (by simp [polySwapHom_C_X, polySwapHom_X])

lemma polySwapHom_eval0_in (R : Type u) [CommRing R] :
    (Polynomial.evalRingHom (0 : Polynomial R)).comp (polySwapHom R) =
    Polynomial.mapRingHom (Polynomial.evalRingHom (0 : R)) :=
  polyPoly_ringHom_ext
    (fun r => by simp [polySwapHom_CC])
    (by simp [polySwapHom_C_X])
    (by simp [polySwapHom_X])

lemma polySwapHom_eval0_out (R : Type u) [CommRing R] :
    (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : R))).comp (polySwapHom R) =
    Polynomial.evalRingHom (0 : Polynomial R) :=
  polyPoly_ringHom_ext
    (fun r => by simp [polySwapHom_CC])
    (by simp [polySwapHom_C_X])
    (by simp [polySwapHom_X])

lemma polySwapHom_nat {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (Polynomial.mapRingHom (Polynomial.mapRingHom f)).comp (polySwapHom R) =
    (polySwapHom S).comp (Polynomial.mapRingHom (Polynomial.mapRingHom f)) :=
  polyPoly_ringHom_ext
    (fun r => by simp [polySwapHom_CC])
    (by simp [polySwapHom_C_X])
    (by simp [polySwapHom_X])

-- Swap order of two `NStep`s.
noncomputable def NStep_swap (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u})
    (R : CommRingCat.{u}) : (NStep (NStep F)).obj R ≃+ (NStep (NStep F)).obj R :=
  let swHom : polyFunctor.obj (polyFunctor.obj R) ⟶ polyFunctor.obj (polyFunctor.obj R) :=
    CommRingCat.ofHom (polySwapHom R)
  let hsw : ∀ z : F.obj (polyFunctor.obj (polyFunctor.obj R)),
      F.map (eval0Hom (polyFunctor.obj R)) z = 0 →
      F.map (polyFunctor.map (eval0Hom R)) z = 0 →
      F.map (eval0Hom (polyFunctor.obj R)) (F.map swHom z) = 0 ∧
      F.map (polyFunctor.map (eval0Hom R)) (F.map swHom z) = 0 := by
    intro z h1 h2
    constructor
    · rw [map_comp_apply, map_eq_of_eq (CommRingCat.hom_ext (polySwapHom_eval0_in R) :
        swHom ≫ eval0Hom (polyFunctor.obj R) = polyFunctor.map (eval0Hom R)), h2]
    · rw [map_comp_apply, map_eq_of_eq (CommRingCat.hom_ext (polySwapHom_eval0_out R) :
        swHom ≫ polyFunctor.map (eval0Hom R) = eval0Hom (polyFunctor.obj R)), h1]
  let swInv : ∀ z, F.map swHom (F.map swHom z) = z := fun z => by
    rw [map_comp_apply, map_eq_of_eq (CommRingCat.hom_ext (polySwapHom_invol R) :
      swHom ≫ swHom = 𝟙 _), map_id_apply]
  let toFun : (NStep (NStep F)).obj R → (NStep (NStep F)).obj R := fun x =>
    have h1 : F.map (polyFunctor.map (eval0Hom R)) x.1.1 = 0 :=
      congrArg Subtype.val (show (NStep F).map (eval0Hom R) x.1 = 0 from x.2)
    have h2 : F.map (eval0Hom (polyFunctor.obj R)) x.1.1 = 0 := x.1.2
    have hx := hsw x.1.1 h2 h1
    ⟨⟨F.map swHom x.1.1, hx.1⟩, Subtype.ext hx.2⟩
  { toFun := toFun
    invFun := toFun
    left_inv := fun x => Subtype.ext (Subtype.ext (swInv x.1.1))
    right_inv := fun x => Subtype.ext (Subtype.ext (swInv x.1.1))
    map_add' := fun x y => Subtype.ext (Subtype.ext (map_add _ x.1.1 y.1.1)) }

-- Natural isomorphism `NFun (NStep F) q ≅ NStep (NFun F q)`.
noncomputable def NStep_NFun_iso (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ∀ q : ℕ, NFun (NStep F) q ≅ NStep (NFun F q)
  | 0 => Iso.refl _
  | q + 1 =>
    let ih := NStep_NFun_iso F q
    let hobj (R : CommRingCat.{u}) :
        (NStep (NFun (NStep F) q)).obj R ≅ (NStep (NStep (NFun F q))).obj R :=
      { hom := AddCommGrpCat.ofHom
          { toFun := fun x =>
              ⟨ih.hom.app (polyFunctor.obj R) x.1, by
                change (NStep (NFun F q)).map (eval0Hom R) (ih.hom.app (polyFunctor.obj R) x.1) = 0
                rw [nat_apply ih.hom (eval0Hom R) x.1,
                  show (NFun (NStep F) q).map (eval0Hom R) x.1 = 0 from x.2, map_zero]⟩
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
        inv := AddCommGrpCat.ofHom
          { toFun := fun y =>
              ⟨ih.inv.app (polyFunctor.obj R) y.1, by
                change (NFun (NStep F) q).map (eval0Hom R) (ih.inv.app (polyFunctor.obj R) y.1) = 0
                rw [nat_apply ih.inv (eval0Hom R) y.1,
                  show (NStep (NFun F q)).map (eval0Hom R) y.1 = 0 from y.2, map_zero]⟩
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
        hom_inv_id := by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
          exact congrArg (fun φ => φ x.1) (congrArg (fun τ => τ.app (polyFunctor.obj R)) ih.hom_inv_id)
        inv_hom_id := by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro y; apply Subtype.ext
          exact congrArg (fun φ => φ y.1) (congrArg (fun τ => τ.app (polyFunctor.obj R)) ih.inv_hom_id) }
    let eMid : NStep (NFun (NStep F) q) ≅ NStep (NStep (NFun F q)) :=
      NatIso.ofComponents hobj fun f => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
        exact (nat_apply ih.hom (polyFunctor.map f) x.1).symm
    let eSwap : NStep (NStep (NFun F q)) ≅ NStep (NStep (NFun F q)) :=
      NatIso.ofComponents (fun R => (NStep_swap (NFun F q) R).toAddCommGrpIso) fun {R S} f => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
        apply Subtype.ext; apply Subtype.ext
        change (NFun F q).map (CommRingCat.ofHom (polySwapHom S))
            ((NFun F q).map (polyFunctor.map (polyFunctor.map f)) x.1.1) =
          (NFun F q).map (polyFunctor.map (polyFunctor.map f))
            ((NFun F q).map (CommRingCat.ofHom (polySwapHom R)) x.1.1)
        exact (map_comp_apply (F := NFun F q) (polyFunctor.map (polyFunctor.map f))
            (CommRingCat.ofHom (polySwapHom S)) x.1.1).trans
          ((map_eq_of_eq (F := NFun F q) (CommRingCat.hom_ext (polySwapHom_nat f.hom).symm) x.1.1).trans
            (map_comp_apply (F := NFun F q) (CommRingCat.ofHom (polySwapHom R))
              (polyFunctor.map (polyFunctor.map f)) x.1.1).symm)
    eMid ≪≫ eSwap

-- `NFun` functoriality on morphisms `F ⟶ G`.
noncomputable def NStep_map {F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} (τ : F ⟶ G) :
    NStep F ⟶ NStep G where
  app R := AddCommGrpCat.ofHom
    { toFun := fun x =>
        ⟨τ.app (polyFunctor.obj R) x.1, by
          change G.map (eval0Hom R) (τ.app (polyFunctor.obj R) x.1) = 0
          rw [nat_apply τ (eval0Hom R) x.1, show F.map (eval0Hom R) x.1 = 0 from x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
  naturality := fun {_ _} f => by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
    exact (nat_apply τ (polyFunctor.map f) x.1).symm

noncomputable def NFun_map {F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} (τ : F ⟶ G) :
    ∀ q : ℕ, NFun F q ⟶ NFun G q
  | 0 => τ
  | q + 1 => NStep_map (NFun_map τ q)

lemma NFun_map_id (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ∀ q : ℕ, NFun_map (𝟙 F) q = 𝟙 (NFun F q)
  | 0 => rfl
  | q + 1 => by
    apply NatTrans.ext; funext R
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
    change (NFun_map (𝟙 F) q).app (polyFunctor.obj R) x.1 = x.1
    rw [NFun_map_id F q]; rfl

lemma NFun_map_comp {F G H : CommRingCat.{u} ⥤ AddCommGrpCat.{u}} (τ : F ⟶ G) (σ : G ⟶ H) :
    ∀ q : ℕ, NFun_map (τ ≫ σ) q = NFun_map τ q ≫ NFun_map σ q
  | 0 => rfl
  | q + 1 => by
    apply NatTrans.ext; funext R
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
    change (NFun_map (τ ≫ σ) q).app (polyFunctor.obj R) x.1 =
      (NFun_map σ q).app (polyFunctor.obj R) ((NFun_map τ q).app (polyFunctor.obj R) x.1)
    rw [NFun_map_comp τ σ q]; rfl

lemma finSucc_C {R : Type u} [CommRing R] {q : ℕ} (r : R) :
    MvPolynomial.finSuccEquiv R q (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  (MvPolynomial.finSuccEquiv R q).symm.injective (by
    rw [(MvPolynomial.finSuccEquiv R q).symm_apply_apply]
    exact (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := R) q) r).symm)

lemma finSucc_symm_CC {R : Type u} [CommRing R] {q : ℕ} (r : R) :
    (MvPolynomial.finSuccEquiv R q).symm (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
  rw [← finSucc_C]; exact (MvPolynomial.finSuccEquiv R q).symm_apply_apply _

lemma finSucc_symm_CX {R : Type u} [CommRing R] {q : ℕ} (i : Fin q) :
    (MvPolynomial.finSuccEquiv R q).symm (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.succ := by
  rw [← MvPolynomial.finSuccEquiv_X_succ]; exact (MvPolynomial.finSuccEquiv R q).symm_apply_apply _

lemma finSucc_symm_X {R : Type u} [CommRing R] {q : ℕ} :
    (MvPolynomial.finSuccEquiv R q).symm Polynomial.X = MvPolynomial.X 0 := by
  rw [← MvPolynomial.finSuccEquiv_X_zero]; exact (MvPolynomial.finSuccEquiv R q).symm_apply_apply _

lemma mv_killed_implies_zero (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ∀ (q : ℕ) (R : CommRingCat.{u}),
      Subsingleton ((NFun F q).obj R) →
      ∀ z : F.obj (CommRingCat.of (MvPolynomial (Fin q) R)),
        (∀ j : Fin q, F.map (CommRingCat.ofHom (mvZeroHom (R := R) j)) z = 0) →
        z = 0
  | 0, R, hsub, z, _ => by
    let e0 : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    have h0 : F.map (CommRingCat.ofHom e0.toRingHom) z = 0 := @Subsingleton.elim _ hsub _ _
    have hc : CommRingCat.ofHom e0.toRingHom ≫ CommRingCat.ofHom e0.symm.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext e0.left_inv)
    have hback : F.map (CommRingCat.ofHom e0.symm.toRingHom) (F.map (CommRingCat.ofHom e0.toRingHom) z) = z := by
      rw [map_comp_apply, hc, map_id_apply]
    rw [← hback, h0, map_zero]
  | q + 1, R, hsub, z, hz => by
    let eSucc : MvPolynomial (Fin (q + 1)) R ≃+* Polynomial (MvPolynomial (Fin q) R) :=
      (MvPolynomial.finSuccEquiv R q).toRingEquiv
    let shiftHom : MvPolynomial (Fin q) R →+* MvPolynomial (Fin (q + 1)) R :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i.succ)
    let w : F.obj (polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R))) :=
      F.map (CommRingCat.ofHom eSucc.toRingHom) z
    have h0 : F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))) w = 0 := by
      have hc : CommRingCat.ofHom eSucc.toRingHom ≫
          eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)) ≫
          CommRingCat.ofHom shiftHom =
          CommRingCat.ofHom (mvZeroHom (R := R) 0) := by
        apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
        · intro r
          change shiftHom (Polynomial.eval 0 (MvPolynomial.finSuccEquiv R q (MvPolynomial.C r))) =
            mvZeroHom (R := R) 0 (MvPolynomial.C r)
          rw [finSucc_C, Polynomial.eval_C, mvZeroHom, MvPolynomial.eval₂Hom_C]
          exact (MvPolynomial.eval₂Hom_C (MvPolynomial.C : R →+* MvPolynomial (Fin (q + 1)) R) _ r).symm
        · intro k
          refine Fin.cases ?_ (fun i => ?_) k
          · change shiftHom (Polynomial.eval 0 (MvPolynomial.finSuccEquiv R q (MvPolynomial.X 0))) =
              mvZeroHom (R := R) 0 (MvPolynomial.X 0)
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X, map_zero, mvZeroHom, MvPolynomial.eval₂Hom_X']
            simp
          · change shiftHom (Polynomial.eval 0 (MvPolynomial.finSuccEquiv R q (MvPolynomial.X i.succ))) =
              mvZeroHom (R := R) 0 (MvPolynomial.X i.succ)
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C, mvZeroHom, MvPolynomial.eval₂Hom_X']
            simp [Fin.succ_ne_zero]
      have hsplit : CommRingCat.ofHom shiftHom ≫
          CommRingCat.ofHom eSucc.toRingHom ≫
          eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)) = 𝟙 _ := by
        apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
        · intro r
          change Polynomial.eval 0 (MvPolynomial.finSuccEquiv R q (shiftHom (MvPolynomial.C r))) = MvPolynomial.C r
          rw [show shiftHom (MvPolynomial.C r) = MvPolynomial.C r from MvPolynomial.eval₂Hom_C _ _ r,
            finSucc_C, Polynomial.eval_C]
        · intro i
          change Polynomial.eval 0 (MvPolynomial.finSuccEquiv R q (shiftHom (MvPolynomial.X i))) = MvPolynomial.X i
          rw [show shiftHom (MvPolynomial.X i) = MvPolynomial.X i.succ from MvPolynomial.eval₂Hom_X' _ _ i,
            MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]
      have h1 : F.map (CommRingCat.ofHom shiftHom)
          (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))) w) = 0 := by
        let f1 : CommRingCat.of (MvPolynomial (Fin (q + 1)) R) ⟶ polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) :=
          CommRingCat.ofHom eSucc.toRingHom
        let f2 : polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) ⟶ CommRingCat.of (MvPolynomial (Fin q) R) :=
          eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))
        let f3 : CommRingCat.of (MvPolynomial (Fin q) R) ⟶ CommRingCat.of (MvPolynomial (Fin (q + 1)) R) :=
          CommRingCat.ofHom shiftHom
        have hs1 := map_comp_apply (F := F) f1 f2 z
        have hs2 := map_comp_apply (F := F) (f1 ≫ f2) f3 z
        have h12 : f1 ≫ f2 ≫ f3 = (f1 ≫ f2) ≫ f3 := (Category.assoc f1 f2 f3).symm
        change F.map f3 (F.map f2 (F.map f1 z)) = 0
        rw [hs1, hs2, map_eq_of_eq (h12.symm.trans hc) z, hz 0]
      have h2 : F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)))
          (F.map (CommRingCat.ofHom eSucc.toRingHom)
            (F.map (CommRingCat.ofHom shiftHom)
              (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))) w))) =
          F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))) w := by
        let g1 : CommRingCat.of (MvPolynomial (Fin q) R) ⟶ CommRingCat.of (MvPolynomial (Fin (q + 1)) R) :=
          CommRingCat.ofHom shiftHom
        let g2 : CommRingCat.of (MvPolynomial (Fin (q + 1)) R) ⟶ polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) :=
          CommRingCat.ofHom eSucc.toRingHom
        let g3 : polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) ⟶ CommRingCat.of (MvPolynomial (Fin q) R) :=
          eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))
        let a := F.map g3 w
        change F.map g3 (F.map g2 (F.map g1 a)) = a
        rw [map_comp_apply (F := F) g1 g2 a, map_comp_apply (F := F) (g1 ≫ g2) g3 a,
          map_eq_of_eq ((Category.assoc g1 g2 g3).trans hsplit) a, map_id_apply]
      have h1' : F.map (CommRingCat.ofHom eSucc.toRingHom)
          (F.map (CommRingCat.ofHom shiftHom)
            (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))) w)) = 0 := by
        rw [h1]; exact map_zero (F.map (CommRingCat.ofHom eSucc.toRingHom)).hom
      exact h2.symm.trans ((congrArg (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)))) h1').trans
        (map_zero (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)))).hom))
    let w' : (NStep F).obj (CommRingCat.of (MvPolynomial (Fin q) R)) := ⟨w, h0⟩
    have hsub' : Subsingleton ((NFun (NStep F) q).obj R) :=
      ((NStep_NFun_iso F q).app R).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub
    have hw'_kill : ∀ j : Fin q,
        (NStep F).map (CommRingCat.ofHom (mvZeroHom (R := R) j)) w' = 0 := by
      intro j
      apply Subtype.ext
      let p1 : CommRingCat.of (MvPolynomial (Fin (q + 1)) R) ⟶ polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) :=
        CommRingCat.ofHom eSucc.toRingHom
      let p2 : polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) ⟶ polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) :=
        polyFunctor.map (CommRingCat.ofHom (mvZeroHom (R := R) j))
      let p3 : CommRingCat.of (MvPolynomial (Fin (q + 1)) R) ⟶ CommRingCat.of (MvPolynomial (Fin (q + 1)) R) :=
        CommRingCat.ofHom (mvZeroHom (R := R) j.succ)
      change F.map p2 (F.map p1 z) = 0
      have hc : p1 ≫ p2 = p3 ≫ p1 := by
        apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
        · intro r
          change Polynomial.map (mvZeroHom (R := R) j) (MvPolynomial.finSuccEquiv R q (MvPolynomial.C r)) =
            MvPolynomial.finSuccEquiv R q (mvZeroHom (R := R) j.succ (MvPolynomial.C r))
          rw [finSucc_C, show mvZeroHom (R := R) j.succ (MvPolynomial.C r) = MvPolynomial.C r from MvPolynomial.eval₂Hom_C _ _ r,
            finSucc_C, Polynomial.map_C, mvZeroHom, MvPolynomial.eval₂Hom_C]
        · intro k
          refine Fin.cases ?_ (fun i => ?_) k
          · change Polynomial.map (mvZeroHom (R := R) j) (MvPolynomial.finSuccEquiv R q (MvPolynomial.X 0)) =
              MvPolynomial.finSuccEquiv R q (mvZeroHom (R := R) j.succ (MvPolynomial.X 0))
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, mvZeroHom, MvPolynomial.eval₂Hom_X',
              if_neg (Fin.succ_ne_zero j).symm, MvPolynomial.finSuccEquiv_X_zero]
          · change Polynomial.map (mvZeroHom (R := R) j) (MvPolynomial.finSuccEquiv R q (MvPolynomial.X i.succ)) =
              MvPolynomial.finSuccEquiv R q (mvZeroHom (R := R) j.succ (MvPolynomial.X i.succ))
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, mvZeroHom, MvPolynomial.eval₂Hom_X']
            by_cases hij : i = j
            · subst hij
              have hL : Polynomial.map (mvZeroHom (R := R) i) (Polynomial.C (MvPolynomial.X i)) = 0 := by
                rw [Polynomial.map_C, mvZeroHom, MvPolynomial.eval₂Hom_X', if_pos rfl, map_zero]
              have hR : (MvPolynomial.finSuccEquiv R q) ((mvZeroHom (R := R) i.succ) (MvPolynomial.X i.succ)) = 0 := by
                rw [mvZeroHom, MvPolynomial.eval₂Hom_X', if_pos rfl, map_zero]
              rw [hR]
              exact by rw [← hL, Polynomial.map_C, mvZeroHom, MvPolynomial.eval₂Hom_X', if_pos rfl, map_zero]
            · rw [if_neg hij]
              have hR : (mvZeroHom (R := R) j.succ) (MvPolynomial.X i.succ) = MvPolynomial.X i.succ := by
                rw [mvZeroHom, MvPolynomial.eval₂Hom_X', if_neg (Fin.succ_inj.not.mpr hij)]
              rw [hR, MvPolynomial.finSuccEquiv_X_succ]
      rw [map_comp_apply (F := F) p1 p2 z, map_eq_of_eq hc z,
        ← map_comp_apply (F := F) p3 p1 z, hz j.succ, map_zero]
    have hw'0 : w' = 0 := mv_killed_implies_zero (NStep F) q R hsub' w' hw'_kill
    have hw0 : w = 0 := congrArg Subtype.val hw'0
    have hinv : CommRingCat.ofHom eSucc.toRingHom ≫ CommRingCat.ofHom eSucc.symm.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext eSucc.left_inv)
    have hback : F.map (CommRingCat.ofHom eSucc.symm.toRingHom) w = z := by
      rw [map_comp_apply, hinv, map_id_apply]
    exact hback.symm.trans (by
      rw [hw0]; exact map_zero (F.map (CommRingCat.ofHom eSucc.symm.toRingHom)).hom)

lemma NFun_inj_mv (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ∀ (q : ℕ) (R : CommRingCat.{u}),
      ∃ ι : (NFun F q).obj R →+ F.obj (CommRingCat.of (MvPolynomial (Fin q) R)),
        Function.Injective ι ∧
        (0 < q → ∀ x,
          F.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin q => (0 : R)))) (ι x) = 0)
  | 0, R =>
    let e0 : R ≃+* MvPolynomial (Fin 0) R := (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
    ⟨(F.map (CommRingCat.ofHom e0.toRingHom)).hom,
     fun a b hab => by
       have hc : CommRingCat.ofHom e0.toRingHom ≫ CommRingCat.ofHom e0.symm.toRingHom = 𝟙 _ :=
         CommRingCat.hom_ext (RingHom.ext e0.left_inv)
       have hback : ∀ z, F.map (CommRingCat.ofHom e0.symm.toRingHom) (F.map (CommRingCat.ofHom e0.toRingHom) z) = z :=
         fun z => by rw [map_comp_apply, hc, map_id_apply]
       exact (hback a).symm.trans ((congrArg (F.map (CommRingCat.ofHom e0.symm.toRingHom)) hab).trans (hback b)),
     fun h => absurd h (Nat.lt_irrefl 0)⟩
  | q + 1, R => by
    obtain ⟨ι', hinj', _⟩ := NFun_inj_mv (NStep F) q R
    let eSwap : (NFun F (q + 1)).obj R ≃+ (NFun (NStep F) q).obj R :=
      ((NStep_NFun_iso F q).symm.app R).addCommGroupIsoToAddEquiv
    let eSucc : Polynomial (MvPolynomial (Fin q) R) ≃+* MvPolynomial (Fin (q + 1)) R :=
      (MvPolynomial.finSuccEquiv R q).symm.toRingEquiv
    let subHom : (NStep F).obj (CommRingCat.of (MvPolynomial (Fin q) R)) →+
        F.obj (polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R))) :=
      (F.map (eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R)))).hom.ker.subtype
    let ι : (NFun F (q + 1)).obj R →+ F.obj (CommRingCat.of (MvPolynomial (Fin (q + 1)) R)) :=
      (F.map (CommRingCat.ofHom eSucc.toRingHom)).hom.comp (subHom.comp (ι'.comp eSwap.toAddMonoidHom))
    refine ⟨ι, ?_, fun _ x => ?_⟩
    · intro a b hab
      have heInv : CommRingCat.ofHom eSucc.toRingHom ≫ CommRingCat.ofHom eSucc.symm.toRingHom = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext eSucc.left_inv)
      have hback : ∀ z, F.map (CommRingCat.ofHom eSucc.symm.toRingHom) (F.map (CommRingCat.ofHom eSucc.toRingHom) z) = z :=
        fun z => by rw [map_comp_apply, heInv, map_id_apply]
      have h1 : subHom (ι' (eSwap a)) = subHom (ι' (eSwap b)) :=
        (hback _).symm.trans ((congrArg (F.map (CommRingCat.ofHom eSucc.symm.toRingHom)) hab).trans (hback _))
      exact eSwap.injective (hinj' (Subtype.ext h1))
    · let q1 : polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) ⟶ CommRingCat.of (MvPolynomial (Fin (q + 1)) R) :=
        CommRingCat.ofHom eSucc.toRingHom
      let q2 : CommRingCat.of (MvPolynomial (Fin (q + 1)) R) ⟶ R :=
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin (q + 1) => (0 : R)))
      let q3 : polyFunctor.obj (CommRingCat.of (MvPolynomial (Fin q) R)) ⟶ CommRingCat.of (MvPolynomial (Fin q) R) :=
        eval0Hom (CommRingCat.of (MvPolynomial (Fin q) R))
      let q4 : CommRingCat.of (MvPolynomial (Fin q) R) ⟶ R :=
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin q => (0 : R)))
      have hc : q1 ≫ q2 = q3 ≫ q4 := by
        apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext
        · intro p
          induction p using MvPolynomial.induction_on with
          | C r =>
            change MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R))
                ((MvPolynomial.finSuccEquiv R q).symm (Polynomial.C (MvPolynomial.C r))) =
              MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R)) (Polynomial.eval 0 (Polynomial.C (MvPolynomial.C r)))
            rw [finSucc_symm_CC, Polynomial.eval_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
          | add a b ha hb =>
            have h := congrArg₂ (· + ·) ha hb
            change MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R))
                ((MvPolynomial.finSuccEquiv R q).symm (Polynomial.C (a + b))) =
              MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R)) (Polynomial.eval 0 (Polynomial.C (a + b)))
            rw [map_add, map_add, map_add, Polynomial.eval_add, map_add]; exact h
          | mul_X p i hp =>
            change MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R))
                ((MvPolynomial.finSuccEquiv R q).symm (Polynomial.C (p * MvPolynomial.X i))) =
              MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R)) (Polynomial.eval 0 (Polynomial.C (p * MvPolynomial.X i)))
            rw [map_mul, map_mul, map_mul, Polynomial.eval_mul, map_mul]
            refine congrArg₂ (· * ·) hp ?_
            rw [finSucc_symm_CX, Polynomial.eval_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        · change MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R))
              ((MvPolynomial.finSuccEquiv R q).symm Polynomial.X) =
            MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R)) (Polynomial.eval 0 Polynomial.X)
          rw [finSucc_symm_X, Polynomial.eval_X, map_zero, MvPolynomial.eval₂Hom_X']
      change F.map q2 (F.map q1 (ι' (eSwap x)).1) = 0
      exact (map_comp_apply (F := F) q1 q2 _).trans
        ((map_eq_of_eq (F := F) hc _).trans
          ((map_comp_apply (F := F) q3 q4 _).symm.trans
            (by rw [show F.map q3 (ι' (eSwap x)).1 = 0 from (ι' (eSwap x)).2, map_zero])))

lemma part2 (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (R : CommRingCat.{u}) :
    (∀ q : ℕ, 0 < q → Subsingleton ((NFun F q).obj R)) ↔
    (∀ n : ℕ, Function.Bijective (F.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))).hom) := by
  constructor
  · intro hreg n
    have hev_comp : CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ≫
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin n => (0 : R))) = 𝟙 R := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      change MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => (0 : R)) (MvPolynomial.C r) = r
      exact MvPolynomial.eval₂Hom_C _ _ r
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · let cHom : R ⟶ CommRingCat.of (MvPolynomial (Fin n) R) :=
        CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      let eHom : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ R :=
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin n => (0 : R)))
      have hev : cHom ≫ eHom = 𝟙 R := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro r
        exact MvPolynomial.eval₂Hom_C _ _ r
      have hback : ∀ z : F.obj R, F.map eHom (F.map cHom z) = z :=
        fun z => (map_comp_apply (F := F) cHom eHom z).trans
          ((map_eq_of_eq (F := F) hev z).trans (map_id_apply (F := F) z))
      exact (hback a).symm.trans ((congrArg (F.map eHom) hab).trans (hback b))
    · let E : Fin n → F.obj (CommRingCat.of (MvPolynomial (Fin n) R)) →+ F.obj (CommRingCat.of (MvPolynomial (Fin n) R)) :=
        fun j => (F.map (CommRingCat.ofHom (mvZeroHom (R := R) j))).hom
      have hcomm : ∀ i j a, E i (E j a) = E j (E i a) := fun i j a => by
        dsimp only [E]
        exact (map_comp_apply (F := F) (CommRingCat.ofHom (mvZeroHom (R := R) j))
            (CommRingCat.ofHom (mvZeroHom (R := R) i)) a).trans
          ((map_eq_of_eq (F := F) (CommRingCat.hom_ext (mvZeroHom_comm j i).symm) a).trans
            (map_comp_apply (F := F) (CommRingCat.ofHom (mvZeroHom (R := R) i))
              (CommRingCat.ofHom (mvZeroHom (R := R) j)) a).symm)
      have hidem : ∀ i a, E i (E i a) = E i a := fun i a => by
        dsimp only [E]
        exact (map_comp_apply (F := F) (CommRingCat.ofHom (mvZeroHom (R := R) i))
            (CommRingCat.ofHom (mvZeroHom (R := R) i)) a).trans
          (map_eq_of_eq (F := F) (CommRingCat.hom_ext (mvZeroHom_idem i)) a)
      refine ⟨F.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin n => (0 : R)))) x, ?_⟩
      have hterm : ∀ T : Finset (Fin n), T ≠ ∅ → compTerm E T x = 0 := by
        intro T hTne
        have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
        let y := compTerm E T x
        let z : F.obj (CommRingCat.of (MvPolynomial (Fin T.card) R)) :=
          F.map (CommRingCat.ofHom (mvProjSub T)) y
        have hz_kill : ∀ k : Fin T.card,
            F.map (CommRingCat.ofHom (mvZeroHom (R := R) k)) z = 0 := by
          intro k
          have hc : CommRingCat.ofHom (mvProjSub (R := R) T) ≫ CommRingCat.ofHom (mvZeroHom k) =
              CommRingCat.ofHom (mvZeroHom (T.orderIsoOfFin rfl k).1) ≫ CommRingCat.ofHom (mvProjSub T) := by
            apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
            · intro r; simp [mvProjSub, mvZeroHom]
            · intro i
              change mvZeroHom k (mvProjSub T (MvPolynomial.X i)) =
                mvProjSub T (mvZeroHom (T.orderIsoOfFin rfl k).1 (MvPolynomial.X i))
              by_cases hi : i ∈ T
              · by_cases heq : (T.orderIsoOfFin rfl).symm ⟨i, hi⟩ = k
                · have hi' : i = (T.orderIsoOfFin rfl k).1 := by rw [← heq]; simp
                  rw [mvProjSub, MvPolynomial.eval₂Hom_X', dif_pos hi,
                    mvZeroHom, MvPolynomial.eval₂Hom_X', if_pos heq,
                    mvZeroHom, MvPolynomial.eval₂Hom_X', if_pos hi', map_zero]
                · have hi' : i ≠ (T.orderIsoOfFin rfl k).1 := by
                    intro h; apply heq
                    exact (T.orderIsoOfFin rfl).symm_apply_eq.mpr (Subtype.ext h)
                  rw [show mvProjSub (R := R) T (MvPolynomial.X i) =
                      MvPolynomial.X ((T.orderIsoOfFin rfl).symm ⟨i, hi⟩) by
                        rw [mvProjSub, MvPolynomial.eval₂Hom_X', dif_pos hi],
                    mvZeroHom, MvPolynomial.eval₂Hom_X', if_neg heq,
                    mvZeroHom, MvPolynomial.eval₂Hom_X', if_neg hi',
                    show mvProjSub (R := R) T (MvPolynomial.X i) =
                      MvPolynomial.X ((T.orderIsoOfFin rfl).symm ⟨i, hi⟩) by
                        rw [mvProjSub, MvPolynomial.eval₂Hom_X', dif_pos hi]]
              · have hi' : i ≠ (T.orderIsoOfFin rfl k).1 := fun h => hi (h ▸ (T.orderIsoOfFin rfl k).2)
                rw [show mvProjSub (R := R) T (MvPolynomial.X i) = 0 by
                      rw [mvProjSub, MvPolynomial.eval₂Hom_X', dif_neg hi],
                  map_zero, mvZeroHom, MvPolynomial.eval₂Hom_X', if_neg hi',
                  show mvProjSub (R := R) T (MvPolynomial.X i) = 0 by
                    rw [mvProjSub, MvPolynomial.eval₂Hom_X', dif_neg hi]]
          change F.map (CommRingCat.ofHom (mvZeroHom k)) (F.map (CommRingCat.ofHom (mvProjSub T)) y) = 0
          rw [map_comp_apply, map_eq_of_eq hc y, ← map_comp_apply]
          change F.map _ (E (T.orderIsoOfFin rfl k).1 y) = 0
          rw [compTerm_apply_mem E hcomm hidem T _ (T.orderIsoOfFin rfl k).2 x, map_zero]
        have hz0 : z = 0 := mv_killed_implies_zero F T.card R (hreg T.card hpos) z hz_kill
        have hproj_y : F.map (CommRingCat.ofHom (mvInclSub T)) z = y := by
          have h1 : CommRingCat.ofHom (mvProjSub (R := R) T) ≫ CommRingCat.ofHom (mvInclSub T) =
              CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∈ T then MvPolynomial.X i else 0)) :=
            CommRingCat.hom_ext (mvIncl_comp_proj T)
          have hprod : ∀ S : Finset (Fin n), (∀ i ∈ S, i ∉ T) →
              F.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ S then MvPolynomial.X i else 0))) y = y := by
            intro S hS
            induction S using Finset.induction with
            | empty =>
              have hid : CommRingCat.ofHom (MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* _)
                  (fun i : Fin n => if i ∉ (∅ : Finset (Fin n)) then MvPolynomial.X i else 0)) =
                  𝟙 (CommRingCat.of (MvPolynomial (Fin n) R)) :=
                CommRingCat.hom_ext (MvPolynomial.ringHom_ext (by simp) (by simp))
              rw [map_eq_of_eq hid y, map_id_apply]
            | @insert a S ha ih =>
              have ha_not : a ∉ T := hS a (Finset.mem_insert_self a S)
              have hS_not : ∀ i ∈ S, i ∉ T := fun i hi => hS i (Finset.mem_insert_of_mem hi)
              have hc : CommRingCat.ofHom (mvZeroHom (R := R) a) ≫
                  CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ S then MvPolynomial.X i else 0)) =
                  CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ insert a S then MvPolynomial.X i else 0)) := by
                apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
                · intro r; simp [mvZeroHom]
                · intro i
                  by_cases hia : i = a
                  · subst hia; simp [mvZeroHom, ha]
                  · by_cases hiS : i ∈ S <;> simp [mvZeroHom, hia, hiS]
              rw [← map_eq_of_eq hc y, ← map_comp_apply]
              change F.map _ (E a y) = y
              rw [compTerm_apply_not_mem E hcomm hidem T a ha_not x, ih hS_not]
          have hT_eq := hprod Tᶜ (fun i hi => by simpa using hi)
          have hsub_eq : CommRingCat.ofHom (MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* _)
              (fun i : Fin n => if i ∈ T then MvPolynomial.X i else 0)) =
              CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ Tᶜ then MvPolynomial.X i else 0)) :=
            CommRingCat.hom_ext (MvPolynomial.ringHom_ext (by simp) (by intro i; by_cases hi : i ∈ T <;> simp [hi]))
          change F.map (CommRingCat.ofHom (mvInclSub T)) (F.map (CommRingCat.ofHom (mvProjSub T)) y) = y
          rw [map_comp_apply, map_eq_of_eq h1 y, map_eq_of_eq hsub_eq y, hT_eq]
        exact hproj_y.symm.trans (by rw [hz0, map_zero])
      have hx_eq : x = compTerm E ∅ x :=
        (compTerm_sum E x).symm.trans
          (Finset.sum_eq_single ∅ (fun T _ hT => hterm T hT) (by simp))
      have hfix : ∀ i : Fin n, E i (compTerm E ∅ x) = compTerm E ∅ x := fun i =>
        compTerm_apply_not_mem E hcomm hidem ∅ i (Finset.notMem_empty i) x
      have hprod_id : ∀ (S : Finset (Fin n)) (a : _),
          (∀ i ∈ S, E i a = a) →
          F.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ S then MvPolynomial.X i else 0))) a = a := by
        intro S a ha_fix
        induction S using Finset.induction with
        | empty =>
          have hid : CommRingCat.ofHom (MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* _)
              (fun i : Fin n => if i ∉ (∅ : Finset (Fin n)) then MvPolynomial.X i else 0)) =
              𝟙 (CommRingCat.of (MvPolynomial (Fin n) R)) :=
            CommRingCat.hom_ext (MvPolynomial.ringHom_ext (by simp) (by simp))
          rw [map_eq_of_eq hid a, map_id_apply]
        | @insert b S hb ih =>
          have hc : CommRingCat.ofHom (mvZeroHom (R := R) b) ≫
              CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ S then MvPolynomial.X i else 0)) =
              CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i ∉ insert b S then MvPolynomial.X i else 0)) := by
            apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext
            · intro r; simp [mvZeroHom]
            · intro i
              by_cases hib : i = b
              · subst hib; simp [mvZeroHom, hb]
              · by_cases hiS : i ∈ S <;> simp [mvZeroHom, hib, hiS]
          rw [← map_eq_of_eq hc a, ← map_comp_apply]
          change F.map _ (E b a) = a
          rw [ha_fix b (Finset.mem_insert_self b S), ih (fun i hi => ha_fix i (Finset.mem_insert_of_mem hi))]
      let evAllHom : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ CommRingCat.of (MvPolynomial (Fin n) R) :=
        CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n => if i ∉ (Finset.univ : Finset (Fin n)) then MvPolynomial.X i else 0))
      have hCE : CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin n => (0 : R))) ≫
          CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) = evAllHom := by
        apply CommRingCat.hom_ext; apply MvPolynomial.ringHom_ext <;> simp [evAllHom]
      have hsum_ev := congrArg (F.map evAllHom) (compTerm_sum E x)
      rw [map_sum, Finset.sum_eq_single ∅ (fun T _ hT => by rw [hterm T hT, map_zero]) (by simp),
        hprod_id Finset.univ (compTerm E ∅ x) (fun i _ => hfix i)] at hsum_ev
      let cHom : R ⟶ CommRingCat.of (MvPolynomial (Fin n) R) :=
        CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      let eHom : CommRingCat.of (MvPolynomial (Fin n) R) ⟶ R :=
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin n => (0 : R)))
      exact (map_comp_apply (F := F) eHom cHom x).trans
        ((map_eq_of_eq (F := F) hCE x).trans (hsum_ev.symm.trans hx_eq.symm))
  · intro hinv q hq
    obtain ⟨ι, hinj, hkill⟩ := NFun_inj_mv F q R
    refine ⟨fun a b => ?_⟩
    obtain ⟨r₁, hr₁⟩ := (hinv q).2 (ι a)
    obtain ⟨r₂, hr₂⟩ := (hinv q).2 (ι b)
    let cHom : R ⟶ CommRingCat.of (MvPolynomial (Fin q) R) :=
      CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin q) R)
    let eHom : CommRingCat.of (MvPolynomial (Fin q) R) ⟶ R :=
      CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin q => (0 : R)))
    have hev : cHom ≫ eHom = 𝟙 R := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact MvPolynomial.eval₂Hom_C _ _ r
    have h0 : ∀ r : F.obj R, F.map eHom (F.map cHom r) = r :=
      fun r => (map_comp_apply (F := F) cHom eHom r).trans
        ((map_eq_of_eq (F := F) hev r).trans (map_id_apply (F := F) r))
    have hr₁0 : r₁ = 0 := by rw [← h0 r₁, hr₁, hkill hq a]
    have hr₂0 : r₂ = 0 := by rw [← h0 r₂, hr₂, hkill hq b]
    exact hinj (by rw [← hr₁, ← hr₂, hr₁0, hr₂0])

lemma part3 (G H : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (s : G ⟶ H) (d : H ⟶ G)
    (hsd : s ≫ d = 𝟙 G) (q : ℕ) (R : CommRingCat.{u})
    (hsub : Subsingleton ((NFun H q).obj R)) : Subsingleton ((NFun G q).obj R) := by
  have hcomp : NFun_map s q ≫ NFun_map d q = 𝟙 (NFun G q) := by
    rw [← NFun_map_comp, hsd, NFun_map_id]
  refine ⟨fun a b => ?_⟩
  have h1 := congrArg (fun φ => φ a) (congrArg (fun τ => τ.app R) hcomp)
  have h2 := congrArg (fun φ => φ b) (congrArg (fun τ => τ.app R) hcomp)
  have heq : (NFun_map s q).app R a = (NFun_map s q).app R b := @Subsingleton.elim _ hsub _ _
  exact h1.symm.trans ((congrArg ((NFun_map d q).app R) heq).trans h2)

lemma laurent_ringHom_ext {R S : Type u} [CommRing R] [CommRing S]
    {f g : LaurentPolynomial R →+* S}
    (hC : ∀ r : R, f (LaurentPolynomial.C r) = g (LaurentPolynomial.C r))
    (hT : ∀ n : ℤ, f (LaurentPolynomial.T n) = g (LaurentPolynomial.T n)) : f = g :=
  RingHom.ext fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a => rw [map_mul, map_mul, hC a, hT n]

lemma laurentUnitT_zpow (R : Type u) [CommRing R] (n : ℤ) :
    ((laurentUnitT R) ^ n).val = LaurentPolynomial.T n := by
  refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
  · rw [zpow_add, zpow_one, Units.val_mul, ih,
      show (laurentUnitT R).val = LaurentPolynomial.T 1 from rfl, ← LaurentPolynomial.T_add]
  · rw [zpow_sub, zpow_one, Units.val_mul, ih,
      show ((laurentUnitT R)⁻¹).val = LaurentPolynomial.T (-1) from rfl, ← LaurentPolynomial.T_add]
    rfl

noncomputable def polyLaurentEquiv (R : Type u) [CommRing R] :
    Polynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (Polynomial R) :=
  let uCT : (Polynomial (LaurentPolynomial R))ˣ :=
    { val := Polynomial.C (LaurentPolynomial.T 1)
      inv := Polynomial.C (LaurentPolynomial.T (-1))
      val_inv := by rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num
      inv_val := by rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num }
  have huCT : ∀ n : ℤ, (uCT ^ n).val = Polynomial.C (LaurentPolynomial.T n) := fun n => by
    refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
    · rw [zpow_add, zpow_one, Units.val_mul, ih,
        show uCT.val = Polynomial.C (LaurentPolynomial.T 1) from rfl, ← map_mul, ← LaurentPolynomial.T_add]
    · rw [zpow_sub, zpow_one, Units.val_mul, ih,
        show uCT⁻¹.val = Polynomial.C (LaurentPolynomial.T (-1)) from rfl, ← map_mul, ← LaurentPolynomial.T_add]
      rfl
  let toF : Polynomial (LaurentPolynomial R) →+* LaurentPolynomial (Polynomial R) :=
    Polynomial.eval₂RingHom
      (LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp Polynomial.C) (laurentUnitT (Polynomial R)))
      (LaurentPolynomial.C Polynomial.X)
  let fromF : LaurentPolynomial (Polynomial R) →+* Polynomial (LaurentPolynomial R) :=
    LaurentPolynomial.eval₂
      (Polynomial.eval₂RingHom (Polynomial.C.comp LaurentPolynomial.C) Polynomial.X)
      uCT
  have hleft : fromF.comp toF = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro p
      have h := laurent_ringHom_ext (f := (fromF.comp toF).comp Polynomial.C) (g := Polynomial.C)
        (fun r => by simp [toF, fromF, LaurentPolynomial.eval₂_C])
        (fun n => by simp [toF, fromF, LaurentPolynomial.eval₂_T, laurentUnitT_zpow, huCT])
      exact congrArg (fun φ : _ →+* _ => φ p) h
    · simp [toF, fromF, LaurentPolynomial.eval₂_C]
  have hright : toF.comp fromF = RingHom.id _ :=
    laurent_ringHom_ext
      (fun p => by
        have h : (toF.comp fromF).comp LaurentPolynomial.C = LaurentPolynomial.C :=
          Polynomial.ringHom_ext
            (fun r => by simp [toF, fromF, LaurentPolynomial.eval₂_C])
            (by simp [toF, fromF, LaurentPolynomial.eval₂_C])
        exact congrArg (fun φ : _ →+* _ => φ p) h)
      (fun n => by simp [toF, fromF, LaurentPolynomial.eval₂_T, laurentUnitT_zpow, huCT])
  { toFun := toF
    invFun := fromF
    left_inv := fun x => congrArg (fun φ : _ →+* _ => φ x) hleft
    right_inv := fun y => congrArg (fun φ : _ →+* _ => φ y) hright
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

lemma polyLaurentEquiv_eval0 (R : Type u) [CommRing R] :
    (laurentMap (Polynomial.evalRingHom (0 : R))).comp (polyLaurentEquiv R).toRingHom =
    Polynomial.evalRingHom (0 : LaurentPolynomial R) := by
  apply Polynomial.ringHom_ext
  · intro p
    have h := laurent_ringHom_ext
      (f := ((laurentMap (Polynomial.evalRingHom (0 : R))).comp (polyLaurentEquiv R).toRingHom).comp Polynomial.C)
      (g := (Polynomial.evalRingHom (0 : LaurentPolynomial R)).comp Polynomial.C)
      (fun r => by simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_C])
      (fun n => by simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_T, laurentUnitT_zpow])
    exact congrArg (fun φ : _ →+* _ => φ p) h
  · simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_C]

lemma polyLaurentEquiv_nat {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (laurentMap (Polynomial.mapRingHom f)).comp (polyLaurentEquiv R).toRingHom =
    (polyLaurentEquiv S).toRingHom.comp (Polynomial.mapRingHom (laurentMap f)) := by
  apply Polynomial.ringHom_ext
  · intro p
    have h := laurent_ringHom_ext
      (f := ((laurentMap (Polynomial.mapRingHom f)).comp (polyLaurentEquiv R).toRingHom).comp Polynomial.C)
      (g := ((polyLaurentEquiv S).toRingHom.comp (Polynomial.mapRingHom (laurentMap f))).comp Polynomial.C)
      (fun r => by simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_C])
      (fun n => by simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_T, laurentUnitT_zpow])
    exact congrArg (fun φ : _ →+* _ => φ p) h
  · simp [polyLaurentEquiv, laurentMap, LaurentPolynomial.eval₂_C]

noncomputable def NFun_laurent_iso (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) :
    ∀ q : ℕ, NFun (laurentFunctor ⋙ F) q ≅ laurentFunctor ⋙ NFun F q
  | 0 => Iso.refl _
  | q + 1 =>
    let ih := NFun_laurent_iso F q
    let G := NFun F q
    let hobj (R : CommRingCat.{u}) :
        (NStep (NFun (laurentFunctor ⋙ F) q)).obj R ≅
        (NStep G).obj (laurentFunctor.obj R) :=
      let eR := polyLaurentEquiv R
      let eInvHom : laurentFunctor.obj (polyFunctor.obj R) ⟶ polyFunctor.obj (laurentFunctor.obj R) :=
        CommRingCat.ofHom eR.symm.toRingHom
      let eToHom : polyFunctor.obj (laurentFunctor.obj R) ⟶ laurentFunctor.obj (polyFunctor.obj R) :=
        CommRingCat.ofHom eR.toRingHom
      let hto : ∀ x : (NStep (NFun (laurentFunctor ⋙ F) q)).obj R,
          G.map (eval0Hom (laurentFunctor.obj R))
            (G.map eInvHom (ih.hom.app (polyFunctor.obj R) x.1)) = 0 := by
        intro x
        have hc : eInvHom ≫ eval0Hom (laurentFunctor.obj R) = laurentFunctor.map (eval0Hom R) := by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro z
          have hz := congrArg (fun φ : _ →+* _ => φ (eR.symm z)) (polyLaurentEquiv_eval0 R)
          change laurentMap (Polynomial.evalRingHom (0 : R)) (eR (eR.symm z)) =
            Polynomial.evalRingHom (0 : LaurentPolynomial R) (eR.symm z) at hz
          rw [show eR (eR.symm z) = z from eR.apply_symm_apply z] at hz
          exact hz.symm
        exact (map_comp_apply (F := G) eInvHom (eval0Hom (laurentFunctor.obj R)) _).trans
          ((map_eq_of_eq (F := G) hc _).trans
            ((nat_apply ih.hom (eval0Hom R) x.1).trans
              (by rw [show (NFun (laurentFunctor ⋙ F) q).map (eval0Hom R) x.1 = 0 from x.2, map_zero])))
      let hfrom : ∀ y : (NStep G).obj (laurentFunctor.obj R),
          (NFun (laurentFunctor ⋙ F) q).map (eval0Hom R)
            (ih.inv.app (polyFunctor.obj R) (G.map eToHom y.1)) = 0 := by
        intro y
        have hc : eToHom ≫ laurentFunctor.map (eval0Hom R) = eval0Hom (laurentFunctor.obj R) :=
          CommRingCat.hom_ext (polyLaurentEquiv_eval0 R)
        have harg : G.map (laurentFunctor.map (eval0Hom R)) (G.map eToHom y.1) = 0 :=
          (map_comp_apply (F := G) eToHom (laurentFunctor.map (eval0Hom R)) y.1).trans
            ((map_eq_of_eq (F := G) hc y.1).trans
              (show G.map (eval0Hom (laurentFunctor.obj R)) y.1 = 0 from y.2))
        have hn := nat_apply ih.inv (eval0Hom R) (G.map eToHom y.1)
        exact hn.trans ((congrArg (ih.inv.app R) harg).trans (map_zero (ih.inv.app R).hom))
      { hom := AddCommGrpCat.ofHom
          { toFun := fun x => ⟨G.map eInvHom (ih.hom.app (polyFunctor.obj R) x.1), hto x⟩
            map_zero' := Subtype.ext (by change G.map eInvHom (ih.hom.app _ 0) = 0; rw [map_zero, map_zero])
            map_add' := fun a b => Subtype.ext (by
              change G.map eInvHom (ih.hom.app _ (a.1 + b.1)) =
                G.map eInvHom (ih.hom.app _ a.1) + G.map eInvHom (ih.hom.app _ b.1)
              rw [map_add, map_add]) }
        inv := AddCommGrpCat.ofHom
          { toFun := fun y => ⟨ih.inv.app (polyFunctor.obj R) (G.map eToHom y.1), hfrom y⟩
            map_zero' := Subtype.ext (by change ih.inv.app _ (G.map eToHom 0) = 0; rw [map_zero, map_zero])
            map_add' := fun a b => Subtype.ext (by
              change ih.inv.app _ (G.map eToHom (a.1 + b.1)) =
                ih.inv.app _ (G.map eToHom a.1) + ih.inv.app _ (G.map eToHom b.1)
              rw [map_add, map_add]) }
        hom_inv_id := by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
          change ih.inv.app (polyFunctor.obj R) (G.map eToHom (G.map eInvHom (ih.hom.app (polyFunctor.obj R) x.1))) = x.1
          have hc : eInvHom ≫ eToHom = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext eR.right_inv)
          rw [map_comp_apply, map_eq_of_eq hc, map_id_apply]
          exact congrArg (fun φ => φ x.1) (congrArg (fun τ => τ.app (polyFunctor.obj R)) ih.hom_inv_id)
        inv_hom_id := by
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro y; apply Subtype.ext
          change G.map eInvHom (ih.hom.app (polyFunctor.obj R) (ih.inv.app (polyFunctor.obj R) (G.map eToHom y.1))) = y.1
          have hhi := congrArg (fun φ => φ (G.map eToHom y.1))
            (congrArg (fun τ => τ.app (polyFunctor.obj R)) ih.inv_hom_id)
          change ih.hom.app (polyFunctor.obj R) (ih.inv.app (polyFunctor.obj R) (G.map eToHom y.1)) = G.map eToHom y.1 at hhi
          rw [hhi, map_comp_apply,
            map_eq_of_eq (CommRingCat.hom_ext (RingHom.ext eR.left_inv) : eToHom ≫ eInvHom = 𝟙 _),
            map_id_apply] }
    NatIso.ofComponents hobj fun {R S} f => by
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext
      let eRInv : laurentFunctor.obj (polyFunctor.obj R) ⟶ polyFunctor.obj (laurentFunctor.obj R) :=
        CommRingCat.ofHom (polyLaurentEquiv R).symm.toRingHom
      let eSInv : laurentFunctor.obj (polyFunctor.obj S) ⟶ polyFunctor.obj (laurentFunctor.obj S) :=
        CommRingCat.ofHom (polyLaurentEquiv S).symm.toRingHom
      change G.map eSInv (ih.hom.app (polyFunctor.obj S) ((NFun (laurentFunctor ⋙ F) q).map (polyFunctor.map f) x.1)) =
        G.map (polyFunctor.map (laurentFunctor.map f)) (G.map eRInv (ih.hom.app (polyFunctor.obj R) x.1))
      have hc : eRInv ≫ polyFunctor.map (laurentFunctor.map f) =
          laurentFunctor.map (polyFunctor.map f) ≫ eSInv := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro (z : LaurentPolynomial (Polynomial R))
        have hz := congrArg (fun φ : _ →+* _ => (polyLaurentEquiv S).symm (φ ((polyLaurentEquiv R).symm z)))
          (polyLaurentEquiv_nat f.hom)
        change (polyLaurentEquiv S).symm (laurentMap (Polynomial.mapRingHom f.hom)
            (polyLaurentEquiv R ((polyLaurentEquiv R).symm z))) =
          (polyLaurentEquiv S).symm (polyLaurentEquiv S
            (Polynomial.mapRingHom (laurentMap f.hom) ((polyLaurentEquiv R).symm z))) at hz
        rw [(polyLaurentEquiv R).apply_symm_apply, (polyLaurentEquiv S).symm_apply_apply] at hz
        exact hz.symm
      rw [← nat_apply ih.hom (polyFunctor.map f) x.1]
      exact (map_comp_apply (F := G) (laurentFunctor.map (polyFunctor.map f)) eSInv _).trans
        ((map_eq_of_eq (F := G) hc.symm _).trans
          (map_comp_apply (F := G) eRInv (polyFunctor.map (laurentFunctor.map f)) _).symm)

lemma part4 (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u}) (q : ℕ) (R : CommRingCat.{u}) :
    Nonempty ((NFun (laurentFunctor ⋙ F) q).obj R ≃+ (NFun F q).obj (laurentFunctor.obj R)) :=
  ⟨((NFun_laurent_iso F q).app R).addCommGroupIsoToAddEquiv⟩

lemma part5 (F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u})
    (s : G ⟶ laurentFunctor ⋙ F) (d : laurentFunctor ⋙ F ⟶ G) (hsd : s ≫ d = 𝟙 G)
    (R : CommRingCat.{u})
    (hreg : ∀ q : ℕ, 0 < q → Subsingleton ((NFun F q).obj (laurentFunctor.obj R))) :
    ∀ q : ℕ, 0 < q → Subsingleton ((NFun G q).obj R) := fun q hq =>
  part3 G (laurentFunctor ⋙ F) s d hsd q R
    (((NFun_laurent_iso F q).app R).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr (hreg q hq))

lemma poly_isReduced {R : Type u} [CommRing R] [IsReduced R] : IsReduced (Polynomial R) := by
  refine ⟨fun p ⟨n, hn⟩ => ?_⟩
  by_contra hp
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact hp (by haveI : Subsingleton (Polynomial R) := subsingleton_of_zero_eq_one hn.symm; exact Subsingleton.elim p 0)
  | succ m =>
    have hlc : p.leadingCoeff ^ (m + 1) = 0 := by
      have hc := congrArg (fun q : Polynomial R => q.coeff ((m + 1) * p.natDegree)) hn
      rw [Polynomial.coeff_zero, Polynomial.coeff_pow_mul_natDegree] at hc
      exact hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (IsNilpotent.eq_zero ⟨m + 1, hlc⟩)

lemma part6_aux : ∀ (q : ℕ) (R : Type u) [CommRing R] [IsReduced R],
    0 < q → Subsingleton ((NFun unitsFun q).obj (CommRingCat.of R))
  | 0, _, _, _, hq => absurd hq (Nat.lt_irrefl 0)
  | 1, R, _, _, _ => by
    refine (part1 unitsFun (CommRingCat.of R)).2.mpr ?_
    refine ⟨fun a b hab => ?_, fun u => ?_⟩
    · let a' : Rˣ := a.toMul
      let b' : Rˣ := b.toMul
      have h0 := congrArg (fun x : Additive (Polynomial R)ˣ => (x.toMul : Polynomial R).coeff 0) hab
      change Polynomial.coeff (Polynomial.C (a' : R)) 0 = Polynomial.coeff (Polynomial.C (b' : R)) 0 at h0
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h0
      exact congrArg Additive.ofMul (Units.ext h0)
    · let u' : (Polynomial R)ˣ := u.toMul
      obtain ⟨hu0, hnil⟩ := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp u'.isUnit
      have hconst : (u' : Polynomial R) = Polynomial.C ((u' : Polynomial R).coeff 0) := by
        ext n
        cases n with
        | zero => simp
        | succ m => simp [IsNilpotent.eq_zero (hnil (m + 1) (Nat.succ_ne_zero m))]
      refine ⟨Additive.ofMul hu0.unit, ?_⟩
      apply congrArg Additive.ofMul; apply Units.ext
      change Polynomial.C hu0.unit.val = (u' : Polynomial R)
      exact hconst.symm
  | q + 2, R, _, _, _ => by
    have : IsReduced (Polynomial R) := poly_isReduced
    have ih := part6_aux (q + 1) (Polynomial R) (Nat.succ_pos q)
    exact ⟨fun a b => Subtype.ext (@Subsingleton.elim _ ih a.1 b.1)⟩

lemma part6 (R : Type u) [CommRing R] [IsReduced R] (q : ℕ) (hq : 0 < q) :
    Subsingleton ((NFun unitsFun q).obj (CommRingCat.of R)) := part6_aux q R hq

lemma mv2_eval_coeff {k : Type u} [Field k] (p : MvPolynomial (Fin 2) k)
    (a b : Fin 2) (hab : a ≠ b) (m : ℕ) :
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = a then Polynomial.X else 0) p).coeff m =
    MvPolynomial.coeff (Finsupp.single a m) p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single a m)]
  · rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro e _ hed
    rw [MvPolynomial.eval₂Hom_monomial]
    by_cases heb : e b = 0
    · have hea : e a ≠ m := fun h => hed (by
        ext i; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all)
      have he_eq : e = Finsupp.single a (e a) := by
        ext i; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
      rw [he_eq, Finsupp.prod_single_index (by simp)]
      simp [hea.symm]
    · have hprod0 : (e.prod fun i n => (if i = a then (Polynomial.X : Polynomial k) else 0) ^ n) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr heb) ?_
        simp [hab.symm, zero_pow heb]
      rw [hprod0, mul_zero, Polynomial.coeff_zero]
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, map_zero, Polynomial.coeff_zero]

lemma part7 (k : Type u) [Field k] :
    IsReduced (MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}) ∧
    (∀ q : ℕ, 0 < q → Subsingleton ((NFun unitsFun q).obj
      (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})))) ∧
    Nontrivial ((NFun unitsFun 1).obj
      (CommRingCat.of (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 2}))) := by
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}
  let toProd0 : MvPolynomial (Fin 2) k →+* Polynomial k × Polynomial k :=
    RingHom.prod
      (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0))
      (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 1 then Polynomial.X else 0))
  have hker_le : I ≤ RingHom.ker toProd0 := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change toProd0 (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
    apply Prod.ext <;> simp [toProd0]
  let toProd : (MvPolynomial (Fin 2) k ⧸ I) →+* Polynomial k × Polynomial k :=
    Ideal.Quotient.lift I toProd0 fun a ha => hker_le ha
  have hinj : Function.Injective toProd := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Quotient.inductionOn' with
    | h p =>
      change toProd0 p = 0 at hq
      have h0 : MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0) p = 0 :=
        congrArg Prod.fst hq
      have h1 : MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 1 then Polynomial.X else 0) p = 0 :=
        congrArg Prod.snd hq
      have hdvd : p ∈ I := by
        rw [p.as_sum]
        refine Ideal.sum_mem I fun d hd => ?_
        have hpos : 0 < d 0 ∧ 0 < d 1 := by
          constructor
          · by_contra h0z
            have hd0 : d 0 = 0 := by omega
            have hd_eq : d = Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp [hd0]
            have hc := congrArg (fun r : Polynomial k => r.coeff (d 1)) h1
            rw [Polynomial.coeff_zero, mv2_eval_coeff p 1 0 (by decide) (d 1), ← hd_eq] at hc
            exact (MvPolynomial.mem_support_iff.mp hd) hc
          · by_contra h1z
            have hd1 : d 1 = 0 := by omega
            have hd_eq : d = Finsupp.single 0 (d 0) := by ext i; fin_cases i <;> simp [hd1]
            have hc := congrArg (fun r : Polynomial k => r.coeff (d 0)) h0
            rw [Polynomial.coeff_zero, mv2_eval_coeff p 0 1 (by decide) (d 0), ← hd_eq] at hc
            exact (MvPolynomial.mem_support_iff.mp hd) hc
        have hd_eq : d = (Finsupp.single 0 1 + Finsupp.single 1 1) +
            (Finsupp.single 0 (d 0 - 1) + Finsupp.single 1 (d 1 - 1)) := by
          ext i; fin_cases i <;> simp <;> omega
        have hmono : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.C (MvPolynomial.coeff d p) *
              ((MvPolynomial.X 0 * MvPolynomial.X 1) *
                (MvPolynomial.X 0 ^ (d 0 - 1) * MvPolynomial.X 1 ^ (d 1 - 1))) := by
          rw [MvPolynomial.monomial_eq]
          congr 1
          conv_lhs => rw [hd_eq]
          have hps : ∀ (i : Fin 2) (m : ℕ),
              (Finsupp.single i m).prod (fun x n => (MvPolynomial.X x : MvPolynomial (Fin 2) k) ^ n) =
              MvPolynomial.X i ^ m := fun i m => Finsupp.prod_single_index (pow_zero _)
          simp only [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          rw [hps, hps, hps, hps, pow_one, pow_one]
        rw [hmono]
        exact I.mul_mem_left _ (I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _)))
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hdvd
  have hred : IsReduced (MvPolynomial (Fin 2) k ⧸ I) :=
    ⟨fun x ⟨n, hn⟩ => hinj (by
      have hpx : (toProd x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
      have h1 : (toProd x).1 = 0 := IsNilpotent.eq_zero ⟨n, congrArg Prod.fst hpx⟩
      have h2 : (toProd x).2 = 0 := IsNilpotent.eq_zero ⟨n, congrArg Prod.snd hpx⟩
      exact (Prod.ext h1 h2).trans (map_zero toProd).symm)⟩
  have hreg : ∀ q : ℕ, 0 < q → Subsingleton ((NFun unitsFun q).obj
      (CommRingCat.of (MvPolynomial (Fin 2) k ⧸ I))) := fun q hq => by
    have := hred; exact part6 _ q hq
  let J : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
  let Dual := Polynomial k ⧸ J
  let ε : Dual := Ideal.Quotient.mk J Polynomial.X
  have hε2 : ε ^ 2 = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  have hε_ne : ε ≠ 0 := by
    intro h
    have hmem : (Polynomial.X : Polynomial k) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hc := congrArg (fun p : Polynomial k => p.coeff 1) hq
    simp [Polynomial.coeff_X_pow_mul'] at hc
  let u : (Polynomial Dual)ˣ :=
    { val := 1 + Polynomial.C ε * Polynomial.X
      inv := 1 - Polynomial.C ε * Polynomial.X
      val_inv := by
        calc (1 + Polynomial.C ε * Polynomial.X) * (1 - Polynomial.C ε * Polynomial.X)
            = 1 - Polynomial.C (ε ^ 2) * Polynomial.X ^ 2 := by rw [map_pow]; ring
          _ = 1 := by rw [hε2, map_zero, zero_mul, sub_zero]
      inv_val := by
        calc (1 - Polynomial.C ε * Polynomial.X) * (1 + Polynomial.C ε * Polynomial.X)
            = 1 - Polynomial.C (ε ^ 2) * Polynomial.X ^ 2 := by rw [map_pow]; ring
          _ = 1 := by rw [hε2, map_zero, zero_mul, sub_zero] }
  have hu_ker : Additive.ofMul u ∈ (unitsFun.map (eval0Hom (CommRingCat.of Dual))).hom.ker := by
    change Additive.ofMul (Units.map (Polynomial.evalRingHom (0 : Dual)).toMonoidHom u) = 0
    apply congrArg Additive.ofMul; apply Units.ext
    change Polynomial.eval 0 (1 + Polynomial.C ε * Polynomial.X) = 1
    simp
  have hu_ne : (⟨Additive.ofMul u, hu_ker⟩ : (NFun unitsFun 1).obj (CommRingCat.of Dual)) ≠ 0 := by
    intro h
    have hval : (u : Polynomial Dual) = 1 :=
      congrArg (fun x : (NFun unitsFun 1).obj (CommRingCat.of Dual) =>
        let y : Additive (Polynomial Dual)ˣ := x.1
        (y.toMul : Polynomial Dual)) h
    have hc := congrArg (fun p : Polynomial Dual => p.coeff 1) hval
    simp [u] at hc
    exact hε_ne hc
  exact ⟨hred, hreg, ⟨⟨⟨Additive.ofMul u, hu_ker⟩, 0, hu_ne⟩⟩⟩

end OMA223216

theorem OMA.solution : type_of% @OMA.S_mo_223216.main :=
  ⟨OMA223216.part1, OMA223216.part2, OMA223216.part3, OMA223216.part4,
   OMA223216.part5, OMA223216.part6, OMA223216.part7⟩
