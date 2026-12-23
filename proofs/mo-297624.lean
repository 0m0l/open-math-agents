import OMAStatements.S_mo_297624

open CategoryTheory OMA.S_mo_297624

namespace IntTest

abbrev Z := AddCommGrpCat.of ℤ
abbrev R := restrictedYoneda singletonInt
abbrev pt : singletonInt.FullSubcategoryᵒᵖ := Opposite.op ⟨Z, rfl⟩

open AddCommGrpCat

lemma eval {A : AddCommGrpCat.{0}} (x : A) : (asHom x).hom (1 : ℤ) = x := by
  change (1 : ℤ) • x = x
  exact one_zsmul x

lemma strong : IsStrongGenerator singletonInt := by
  constructor
  · constructor
    intro A B f g h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    have e := congrArg (fun k : R.obj A ⟶ R.obj B => k.app pt (asHom x)) h
    change asHom x ≫ f = asHom x ≫ g at e
    have q := congrArg (fun k : Z ⟶ B => k.hom (1 : ℤ)) e
    change f.hom ((asHom x).hom (1 : ℤ)) = g.hom ((asHom x).hom (1 : ℤ)) at q
    rwa [eval] at q
  · constructor
    intro A B f hf
    have b : Function.Bijective (fun k : Z ⟶ A => k ≫ f) :=
      (isIso_iff_bijective ((R.map f).app pt)).mp inferInstance
    have bij : Function.Bijective f.hom := by
      constructor
      · intro x y h
        apply asHom_injective
        apply b.1
        apply int_hom_ext
        change f.hom ((asHom x).hom (1 : ℤ)) = f.hom ((asHom y).hom (1 : ℤ))
        rwa [eval, eval]
      · intro y
        obtain ⟨k, hk⟩ := b.2 (asHom y)
        refine ⟨k.hom (1 : ℤ), ?_⟩
        exact (congrArg (fun t : Z ⟶ B => t.hom (1 : ℤ)) hk).trans (eval y)
    exact (AddEquiv.ofBijective f.hom bij).toAddCommGrpIso.isIso_hom

abbrev V := AddCommGrpCat.of (ℤ × ℤ)

def cut (x : ℤ × ℤ) : ℤ := if x.1 = 0 then x.2 else 0

lemma scales (n : ℤ) (x : ℤ × ℤ) : cut (n • x) = n • cut x := by
  by_cases hn : n = 0
  · subst n
    simp [cut]
  · simp [cut, Prod.smul_fst, Prod.smul_snd, hn, mul_ite]

def component (A : AddCommGrpCat.{0}) (h : singletonInt A) : (A ⟶ V) → (A ⟶ Z) := by
  change A = Z at h
  subst A
  exact fun k => asHom (G := Z) (cut (k.hom (1 : ℤ)))

lemma natural (A B : AddCommGrpCat.{0}) (ha : singletonInt A) (hb : singletonInt B)
    (u : B ⟶ A) (k : A ⟶ V) :
    component B hb (u ≫ k) = u ≫ component A ha k := by
  change A = Z at ha
  change B = Z at hb
  subst A
  subst B
  apply int_hom_ext
  let n : ℤ := u.hom (1 : ℤ)
  change (asHom (G := Z) (cut (k.hom n))).hom (1 : ℤ) =
    (asHom (G := Z) (cut (k.hom (1 : ℤ)))).hom n
  rw [eval]
  have e : k.hom n = n • k.hom (1 : ℤ) := by
    rw [← map_zsmul]
    congr 1
    change n = n • (1 : ℤ)
    simp
  rw [e]
  exact scales n (k.hom (1 : ℤ))

def transCut : R.obj V ⟶ R.obj Z where
  app X := TypeCat.ofHom (component X.unop.obj X.unop.property)
  naturality X Y u := by
    ext k
    exact natural _ _ X.unop.property Y.unop.property u.unop.hom k

lemma nondense : ¬ IsDenseGenerator singletonInt := by
  rintro ⟨full, _⟩
  obtain ⟨f, hf⟩ := full.map_surjective transCut
  have eq (x : ℤ × ℤ) : f.hom x = cut x := by
    let k := asHom (G := V) x
    have e := congrArg (fun t : R.obj V ⟶ R.obj Z => t.app pt k) hf
    change k ≫ f = asHom (G := Z) (cut (k.hom (1 : ℤ))) at e
    have q := congrArg (fun t : Z ⟶ Z => t.hom (1 : ℤ)) e
    change f.hom (k.hom (1 : ℤ)) = (asHom (G := Z) (cut (k.hom (1 : ℤ)))).hom (1 : ℤ) at q
    unfold k at q
    rwa [eval, eval] at q
  have h := map_add f.hom ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ)
  rw [eq, eq, eq] at h
  exact (by decide : cut ((1, 0) + (0, 1)) ≠ cut (1, 0) + cut (0, 1)) h

end IntTest

theorem OMA.solution : type_of% @OMA.S_mo_297624.main := by
  refine ⟨?_, IntTest.strong, IntTest.nondense⟩
  intro C inst P
  constructor
  · rintro ⟨full, faithful⟩
    exact ⟨faithful, inferInstance⟩
  · exact fun h => h.1
