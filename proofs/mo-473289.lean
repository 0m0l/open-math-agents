import OMAStatements.S_mo_473289

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open OMA.S_mo_473289
universe u
namespace OMA_Helpers

variable {T A P C V : Scheme.{u}} {F : SpaceFunctor.{u}}

lemma liftY {p : P ⟶ T} {q : P ⟶ A} {x : yoneda.obj T ⟶ F} {a : yoneda.obj A ⟶ F}
    (h : IsPullback (yoneda.map p) (yoneda.map q) x a)
    (i : V ⟶ T) (j : V ⟶ A) (e : yoneda.map i ≫ x = yoneda.map j ≫ a) :
    ∃ k : V ⟶ P, k ≫ p = i ∧ k ≫ q = j := by
  refine ⟨yoneda.preimage (h.lift _ _ e), ?_, ?_⟩
  · apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_preimage, h.lift_fst]
  · apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_preimage, h.lift_snd]


variable {G : SpaceFunctor.{u}} {f : F ⟶ G}

set_option maxHeartbeats 800000 in
lemma locus (hf : IsEtale f) (x y : yoneda.obj T ⟶ F) (e : x ≫ f = y ≫ f) :
    ∃ (W : Scheme.{u}) (w : W ⟶ T), Etale w ∧ yoneda.map w ≫ x = yoneda.map w ≫ y ∧
      ∀ (Z : Scheme.{u}) (i : Z ⟶ T), yoneda.map i ≫ x = yoneda.map i ≫ y →
        Set.range i ⊆ Set.range w := by
  obtain ⟨A,a,ha,hb⟩ := hf
  obtain ⟨P,p,q,hp,ep,sp⟩ := ha T x
  obtain ⟨B,b,d,hd,eb,_⟩ := ha T y
  obtain ⟨C,r,s,hr,er,_⟩ := hb T (y ≫ f)
  obtain ⟨k,kr,ks⟩ := liftY hr p q (by rw [← e, ← Category.assoc, hp.w, Category.assoc])
  obtain ⟨l,lr,ls⟩ := liftY hr b d (by rw [← Category.assoc, hd.w, Category.assoc])
  have : Etale (l ≫ r) := lr.symm ▸ eb
  have : Etale l := Etale.of_comp l r
  let m := pullback.fst k l
  let n := pullback.snd k l
  have eq : m ≫ k = n ≫ l := pullback.condition
  have eqp : m ≫ p = n ≫ b := by rw [← kr, ← lr, ← Category.assoc, eq, Category.assoc]
  have eqq : m ≫ q = n ≫ d := by rw [← ks, ← ls, ← Category.assoc, eq, Category.assoc]
  refine ⟨_,m ≫ p,by unfold m; infer_instance,?_,?_⟩
  · conv_rhs => rw [eqp]
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hp.w, Category.assoc, hd.w,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, eqq]
  intro Z i hi t ht
  obtain ⟨z,rfl⟩ := ht
  have : Surjective p := sp rfl
  obtain ⟨v,hv⟩ := p.surjective (i z)
  obtain ⟨u,hu,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := p) z v hv.symm
  let j := pullback.fst i p
  let g := pullback.snd i p
  have gg : g ≫ p = j ≫ i := pullback.condition.symm
  obtain ⟨c,cb,cd⟩ := liftY hd (g ≫ p) (g ≫ q) (by
    rw [gg, Functor.map_comp, Category.assoc, ← hi, ← Category.assoc, ← Functor.map_comp,
      ← gg, Functor.map_comp, Category.assoc, hp.w, Functor.map_comp, Category.assoc])
  have eqc : g ≫ k = c ≫ l := by
    apply yoneda.map_injective
    apply hr.hom_ext
    · simp only [← Functor.map_comp, Category.assoc, kr, lr, cb]
    · simp only [← Functor.map_comp, Category.assoc, ks, ls, cd]
  refine ⟨pullback.lift g c eqc u, ?_⟩
  rw [← Scheme.Hom.comp_apply, show pullback.lift g c eqc ≫ m ≫ p = j ≫ i by
    unfold m; rw [pullback.lift_fst_assoc, gg], Scheme.Hom.comp_apply]
  exact congrArg i hu

lemma sep (hF : IsSpace F) {w : V ⟶ T} (hw : Etale w) (hs : Function.Surjective w)
    {x y : F.obj (op T)} (e : F.map w.op x = F.map w.op y) : x = y := by
  have H : Sieve.generate (Presieve.singleton w) ∈ Scheme.etaleTopology T :=
    Precoverage.generate_mem_toGrothendieck ((Scheme.singleton_mem_precoverage_iff
      (@Etale) w).mpr ⟨hs,hw⟩)
  have D := (Presieve.isSheafFor_iff_generate _).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mp hF.1 _ H)
  apply D.isSeparatedFor.ext
  intro Z i hi
  cases hi
  exact e

abbrev res (i : V ⟶ T) := Units.map i.appTop.hom.toMonoidHom

lemma res_comp {W : Scheme.{u}} (i : V ⟶ T) (j : W ⟶ V) (g : Γ(T, ⊤)ˣ) :
    res j (res i g) = res (j ≫ i) g := by
  ext
  rfl

lemma map_comp' (F : SpaceFunctor.{u}) {W : Scheme.{u}} (i : V ⟶ T) (j : W ⟶ V)
    (x : F.obj (op T)) : F.map j.op (F.map i.op x) = F.map (j ≫ i).op x := by
  rw [op_comp, Functor.map_comp]
  rfl

lemma locus' (hf : IsEtale f) (x y : F.obj (op T)) (e : f.app (op T) x = f.app (op T) y) :
    ∃ (W : Scheme.{u}) (w : W ⟶ T), Etale w ∧ F.map w.op x = F.map w.op y ∧
      ∀ (Z : Scheme.{u}) (i : Z ⟶ T), F.map i.op x = F.map i.op y →
        Set.range i ⊆ Set.range w := by
  obtain ⟨W,w,ew,hw,h⟩ := locus hf (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, e])
  refine ⟨W,w,ew,?_,?_⟩
  · apply yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map]
    exact hw
  intro Z i hi
  apply h
  have E := congrArg yonedaEquiv.symm hi
  rw [yonedaEquiv_symm_map, yonedaEquiv_symm_map] at E
  exact E

lemma intersect {B : Scheme.{u}} [IrreducibleSpace T] (p : P ⟶ T) (q : B ⟶ T)
    [Etale p] [Etale q] (hp : (Set.range p).Nonempty) (hq : (Set.range q).Nonempty) :
    Nonempty (pullback p q).carrier := by
  obtain ⟨_,⟨a,rfl⟩,b,hb⟩ := nonempty_preirreducible_inter (p.isOpenMap.isOpen_range)
    (q.isOpenMap.isOpen_range) hp hq
  obtain ⟨z,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := q) a b hb.symm
  exact ⟨z⟩

set_option maxHeartbeats 800000 in
open LaurentPolynomial in
lemma curve (K : CommRingCat.{u}) [IsDomain K] :
    ∃ (Y : Scheme.{u}) (_ : IrreducibleSpace Y) (p : Y ⟶ Spec K) (t : Γ(Y, ⊤)ˣ),
      ∀ g : Γ(Spec K, ⊤)ˣ, ∃ i : Spec K ⟶ Y, i ≫ p = 𝟙 _ ∧ res i t = g := by
  let R := CommRingCat.of (LaurentPolynomial K)
  let a : K ⟶ R := CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)
  let t : Rˣ := (isUnit_T (R := K) 1).unit
  refine ⟨Spec R, ?_, Spec.map a, Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom t, ?_⟩
  · dsimp [R, LaurentPolynomial]
    infer_instance
  intro g
  let b := Units.map (Scheme.ΓSpecIso K).hom.hom.toMonoidHom g
  let h := (Units.coeHom K).comp (zpowersHom Kˣ b)
  let z := AddMonoidAlgebra.lift K K ℤ h
  let l : R ⟶ K := CommRingCat.ofHom z.toRingHom
  refine ⟨Spec.map l, ?_, ?_⟩
  · have e : a ≫ l = 𝟙 K := by
      ext k
      change z (AddMonoidAlgebra.single 0 k) = k
      unfold z
      rw [AddMonoidAlgebra.lift_single]
      simp
    rw [← Spec.map_comp, e, Spec.map_id]
  · apply Units.ext
    change (Spec.map l).appTop ((Scheme.ΓSpecIso R).inv (t : R)) = (g : Γ(Spec K, ⊤))
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    have eq : l (t : R) = (b : K) := by
      change z (AddMonoidAlgebra.single 1 1) = (b : K)
      unfold z
      rw [AddMonoidAlgebra.lift_single]
      simp [h]
    rw [eq]
    change (Scheme.ΓSpecIso K).inv ((Scheme.ΓSpecIso K).hom (g : Γ(Spec K, ⊤))) = _
    simp

variable {S : Scheme.{u}} {U X : GmSpace S} {φ : U.F ⟶ X.F}

lemma neighborhood (hf : IsEtale φ)
    (he : ∀ (Z : Scheme.{u}) (g : Γ(Z, ⊤)ˣ) (z : U.F.obj (op Z)),
      φ.app (op Z) (U.act g z) = X.act g (φ.app (op Z) z))
    {x : U.F.obj (op T)} (hx : Fixed X (φ.app (op T) x))
    (p : V ⟶ T) (g : Γ(V, ⊤)ˣ) {D : Scheme.{u}} [Nonempty D]
    (i : D ⟶ V) (hi : res i g = 1) :
    ∃ (W : Scheme.{u}) (w : W ⟶ V), Etale w ∧ (Set.range w).Nonempty ∧
      U.act (res w g) (U.F.map (w ≫ p).op x) = U.F.map (w ≫ p).op x := by
  let y := U.F.map p.op x
  have E : φ.app (op V) (U.act g y) = φ.app (op V) y := by
    unfold y
    rw [he, NatTrans.naturality_apply φ p.op x, hx V p g]
  obtain ⟨W,w,ew,hw,h⟩ := locus' hf _ _ E
  refine ⟨W,w,ew,?_,?_⟩
  · apply (Set.range_nonempty i).mono
    apply h
    rw [U.natural, show Units.map i.appTop.hom.toMonoidHom g = 1 from hi, U.unit]
  · unfold y at hw
    rw [U.natural, map_comp'] at hw
    exact hw

lemma further {x : U.F.obj (op T)} {p : V ⟶ T} {g : Γ(V, ⊤)ˣ}
    {w : P ⟶ V} (h : U.act (res w g) (U.F.map (w ≫ p).op x) = U.F.map (w ≫ p).op x)
    (j : A ⟶ P) :
    U.act (res (j ≫ w) g) (U.F.map ((j ≫ w) ≫ p).op x) =
      U.F.map ((j ≫ w) ≫ p).op x := by
  have E := congrArg (U.F.map j.op) h
  rw [U.natural, map_comp', ← Category.assoc] at E
  rw [← res_comp]
  exact E

set_option maxHeartbeats 800000 in
lemma invariant (hf : IsEtale φ)
    (he : ∀ (Z : Scheme.{u}) (g : Γ(Z, ⊤)ˣ) (z : U.F.obj (op Z)),
      φ.app (op Z) (U.act g z) = X.act g (φ.app (op Z) z))
    {x : U.F.obj (op T)} (hx : Fixed X (φ.app (op T) x))
    (g : Γ(T, ⊤)ˣ) : U.act g x = x := by
  have ee : φ.app (op T) (U.act g x) = φ.app (op T) x := by
    rw [he]
    simpa using hx T (𝟙 T) g
  obtain ⟨W,w,ew,hw,H⟩ := locus' hf _ _ ee
  apply sep U.space ew _ hw
  intro z
  let d := T.fromSpecResidueField z
  obtain ⟨Y,irr,p,t,ht⟩ := curve (T.residueField z)
  obtain ⟨a,_,ha⟩ := ht 1
  obtain ⟨b,hb,hb'⟩ := ht (res d g)⁻¹
  let r := p ≫ d
  let u := res r g * t
  have hu : res b u = 1 := by
    unfold u r
    rw [map_mul, hb', res_comp, ← Category.assoc, hb, Category.id_comp, mul_inv_cancel]
  obtain ⟨P,k,ek,nk,hk⟩ := neighborhood hf he hx r t a ha
  obtain ⟨B,l,el,nl,hl⟩ := neighborhood hf he hx r u b hu
  obtain ⟨v⟩ := intersect k l nk nl
  have h₁ := further (U := U) (x := x) (p := r) (g := t) (w := k) hk (pullback.fst k l)
  have h₂ := further (U := U) (x := x) (p := r) (g := u) (w := l) hl (pullback.snd k l)
  rw [← pullback.condition] at h₂
  unfold u at h₂
  rw [map_mul, U.mul, h₁, res_comp] at h₂
  let j := pullback.fst k l ≫ k
  have eq : U.F.map (j ≫ r).op (U.act g x) = U.F.map (j ≫ r).op x := by
    rw [U.natural]
    exact h₂
  apply H _ _ eq
  have hz : d (p (j v)) = z := by
    have mem : d (p (j v)) ∈ Set.range d := Set.mem_range_self _
    rw [show Set.range d = {z} from Scheme.range_fromSpecResidueField z] at mem
    exact mem
  exact ⟨v,hz⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473289.main := by
  intro S U X f _ hf he T x
  constructor
  · intro hx V i g
    rw [← NatTrans.naturality_apply f i.op x, ← he, hx V i g]
  · intro hx V i g
    apply OMA_Helpers.invariant hf he (x := U.F.map i.op x) _ g
    rw [NatTrans.naturality_apply f i.op x]
    intro W j h
    rw [OMA_Helpers.map_comp']
    exact hx W (j ≫ i) h
