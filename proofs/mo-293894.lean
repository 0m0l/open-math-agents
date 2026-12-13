import OMAStatements.S_mo_293894

namespace OMA.MSetDisproof
open CategoryTheory Limits

structure Th (M : Type) where
  n : ℕ

variable {M : Type} [Monoid M]

instance : SmallCategory (Th M) where
  Hom a b := Fin b.n → Fin a.n × M
  id a := fun k => (k, 1)
  comp f g := fun k => ((f (g k).1).1, (g k).2 * (f (g k).1).2)
  id_comp f := by funext k; simp
  comp_id f := by funext k; simp
  assoc f g h := by funext k; simp [mul_assoc]

lemma comp_apply' {a b c : Th M} (f : a ⟶ b) (g : b ⟶ c) (k : Fin c.n) :
    (f ≫ g) k = ((f (g k).1).1, (g k).2 * (f (g k).1).2) := rfl

lemma id_apply' (a : Th M) (k : Fin a.n) : (𝟙 a : a ⟶ a) k = (k, 1) := rfl

lemma hom_ext' {a b : Th M} (f g : a ⟶ b) (h : ∀ k, f k = g k) : f = g := funext h

abbrev one : Th M := ⟨1⟩

def z0 : Fin (one (M := M)).n := ⟨0, Nat.one_pos⟩

lemma eq_z0 (k : Fin (one (M := M)).n) : k = z0 := Subsingleton.elim (α := Fin 1) _ _

def proj (n : ℕ) (i : Fin n) : (⟨n⟩ : Th M) ⟶ one := fun _ => (i, 1)

def act (a : M) : (one : Th M) ⟶ one := fun _ => (z0, a)

def powFan (n : ℕ) : Fan (fun _ : Fin n => (one : Th M)) := Fan.mk ⟨n⟩ (proj n)

def powFanIsLimit (n : ℕ) : IsLimit (powFan (M := M) n) :=
  mkFanLimit _ (fun s k => s.proj k z0)
    (by intro s i; apply hom_ext'; intro k; rw [eq_z0 k]
        simp [powFan, proj, comp_apply'])
    (by intro s m hm; apply hom_ext'; intro k
        have := congrFun (hm k) z0
        simp only [powFan, Fan.mk_pt, Fan.mk_π_app, Fan.proj] at this
        erw [comp_apply'] at this
        simp only [proj, one_mul] at this
        exact this)

def termIsTerminal : IsTerminal (⟨0⟩ : Th M) :=
  IsTerminal.ofUniqueHom (fun _ => fun k => k.elim0) (by intro X f; funext k; exact k.elim0)

def bfan (a b : Th M) : BinaryFan a b :=
  BinaryFan.mk (P := (⟨a.n + b.n⟩ : Th M)) (fun k => (Fin.castAdd b.n k, 1))
    (fun k => (Fin.natAdd a.n k, 1))

def bfanIsLimit (a b : Th M) : IsLimit (bfan a b) :=
  BinaryFan.IsLimit.mk _ (fun {W} f g => (fun k => Fin.append f g k : W ⟶ (⟨a.n + b.n⟩ : Th M)))
    (by
      intro W f g; apply hom_ext'; intro k
      show ((Fin.append f g (Fin.castAdd b.n k)).1, 1 * (Fin.append f g (Fin.castAdd b.n k)).2) = f k
      change Fin a.n at k
      simp only [one_mul, Prod.mk.eta]; exact Fin.append_left _ _ _)
    (by
      intro W f g; apply hom_ext'; intro k
      show ((Fin.append f g (Fin.natAdd a.n k)).1, 1 * (Fin.append f g (Fin.natAdd a.n k)).2) = g k
      change Fin b.n at k
      simp only [one_mul, Prod.mk.eta]; exact Fin.append_right _ _ _)
    (by
      intro W f g m h1 h2; apply hom_ext'; intro k
      change Fin (a.n + b.n) at k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · have := congrFun h1 i
        change ((m (Fin.castAdd b.n i : Fin (a.n + b.n))).1, 1 * (m (Fin.castAdd b.n i : Fin (a.n + b.n))).2) = f i at this
        change m (Fin.castAdd b.n i : Fin (a.n + b.n)) = Fin.append f g (Fin.castAdd b.n i)
        rw [Fin.append_left, ← this, one_mul]
      · have := congrFun h2 i
        change ((m (Fin.natAdd a.n i : Fin (a.n + b.n))).1, 1 * (m (Fin.natAdd a.n i : Fin (a.n + b.n))).2) = g i at this
        change m (Fin.natAdd a.n i : Fin (a.n + b.n)) = Fin.append f g (Fin.natAdd a.n i)
        rw [Fin.append_right, ← this, one_mul])

instance : HasTerminal (Th M) := (termIsTerminal (M := M)).hasTerminal

instance : HasBinaryProducts (Th M) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ (fun {a b} => HasLimit.mk ⟨bfan a b, bfanIsLimit a b⟩)

instance : HasFiniteProducts (Th M) := hasFiniteProducts_of_has_binary_and_terminal

lemma powers (X : Th M) : ∃ n : ℕ, Nonempty (X ≅ ∏ᶜ fun _ : Fin n => (one : Th M)) :=
  ⟨X.n, ⟨(powFanIsLimit X.n).conePointUniqueUpToIso (limit.isLimit _)⟩⟩

lemma act_comp (a b : M) : act a ≫ act b = act (b * a) := by
  apply hom_ext'; intro k; rfl

lemma not_comm (a b : M) (hab : a * b ≠ b * a) :
    ¬ OMA.S_mo_293894.IsCommutative (Th M) one := by
  intro h
  have := h 1 1 (Pi.π _ 0 ≫ act a) (Pi.π _ 0 ≫ act b)
  have := congrArg (fun t => Pi.lift (fun _ : Fin 1 × Fin 1 => 𝟙 (one : Th M)) ≫ t) this
  simp only [← Category.assoc, Pi.lift_π] at this
  simp only [Category.assoc, Pi.lift_π, Category.comp_id] at this
  rw [act_comp, act_comp, Category.id_comp, Category.id_comp] at this
  exact hab (congrArg (fun t : (one : Th M) ⟶ one => (t z0).2) this)

abbrev MSet (M : Type) [Monoid M] := SingleObj M ⥤ Type

abbrev st (M : Type) [Monoid M] : SingleObj M := SingleObj.star M

def xa (X : MSet M) (a : M) : X.obj (st M) → X.obj (st M) :=
  X.map (show st M ⟶ st M from a)

lemma xa_one (X : MSet M) (x : X.obj (st M)) : xa X 1 x = x := by
  have : X.map (𝟙 (st M)) x = x := by simp
  rw [SingleObj.id_as_one] at this
  exact this

lemma xa_mul (X : MSet M) (a b : M) (x : X.obj (st M)) : xa X (b * a) x = xa X b (xa X a x) := by
  have : X.map ((show st M ⟶ st M from a) ≫ (show st M ⟶ st M from b)) x
      = X.map (show st M ⟶ st M from b) (X.map (show st M ⟶ st M from a) x) := by simp
  rw [SingleObj.comp_as_mul] at this
  exact this

lemma xa_nat {X Y : MSet M} (φ : X ⟶ Y) (a : M) (x : X.obj (st M)) :
    φ.app (st M) (xa X a x) = xa Y a (φ.app (st M) x) :=
  FunctorToTypes.naturality φ (show st M ⟶ st M from a) x

def freeF (X : MSet M) : Th M ⥤ Type where
  obj a := Fin a.n → X.obj (st M)
  map {a b} f := TypeCat.ofHom (fun v k => xa X (f k).2 (v (f k).1))
  map_id a := by ext v k; exact xa_one X _
  map_comp f g := by ext v k; exact xa_mul X _ _ _


lemma freeF_map_apply (X : MSet M) {a b : Th M} (f : a ⟶ b) (v : Fin a.n → X.obj (st M))
    (k : Fin b.n) : (freeF X).map f v k = xa X (f k).2 (v (f k).1) := rfl

def freeTermLim (X : MSet M) : IsTerminal ((freeF X).obj (⟨0⟩ : Th M)) :=
  (Types.isTerminalEquivUnique _).symm
    ⟨⟨fun k => k.elim0⟩, fun v => funext fun k => k.elim0⟩

def freeBinLim (X : MSet M) (a b : Th M) :
    IsLimit (BinaryFan.mk ((freeF X).map (bfan a b).fst) ((freeF X).map (bfan a b).snd)) :=
  BinaryFan.IsLimit.mk _
    (fun {W} f g => TypeCat.ofHom (fun w => (Fin.append (f w) (g w) :
      Fin (a.n + b.n) → X.obj (st M))))
    (by
      intro W f g; ext w; funext k
      change xa X 1 (Fin.append (f w) (g w) (Fin.castAdd b.n k)) = f w k
      rw [xa_one]; exact Fin.append_left _ _ _)
    (by
      intro W f g; ext w; funext k
      change xa X 1 (Fin.append (f w) (g w) (Fin.natAdd a.n k)) = g w k
      rw [xa_one]; exact Fin.append_right _ _ _)
    (by
      intro W f g m h1 h2; ext w; funext k
      let u : Fin a.n → X.obj (st M) := f w
      let v : Fin b.n → X.obj (st M) := g w
      change m w k = Fin.append u v k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left]
        have := congrFun (congrArg (fun t => t.hom w) h1) i
        change xa X 1 (m w (Fin.castAdd b.n i)) = f w i at this
        rw [xa_one] at this; exact this
      · rw [Fin.append_right]
        have := congrFun (congrArg (fun t => t.hom w) h2) i
        change xa X 1 (m w (Fin.natAdd a.n i)) = g w i at this
        rw [xa_one] at this; exact this)

instance freeF_pres (X : MSet M) : PreservesFiniteProducts (freeF X) := by
  have : PreservesLimit (Functor.empty.{0} (Th M)) (freeF X) :=
    preservesLimit_of_preserves_limit_cone (termIsTerminal (M := M))
      ((isLimitMapConeEmptyConeEquiv _ _).symm (freeTermLim X))
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (freeF X) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  have : PreservesLimitsOfShape (Discrete WalkingPair) (freeF X) := by
    constructor; intro K
    have : PreservesLimit (pair (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)) (freeF X) :=
      preservesLimit_of_preserves_limit_cone (bfanIsLimit _ _)
        ((isLimitMapConeBinaryFanEquiv _ _ _).symm (freeBinLim X _ _))
    exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _


abbrev Mods (M : Type) [Monoid M] := OMA.S_mo_293894.Models (Th M)

lemma proj_nat {a b : Th M} (f : a ⟶ b) (i : Fin b.n) :
    f ≫ proj b.n i = proj a.n (f i).1 ≫ act (f i).2 := by
  apply hom_ext'; intro k
  show ((f i).1, 1 * (f i).2) = ((f i).1, (f i).2 * 1)
  simp

def cmp (F : Mods M) (a : Th M) (y : F.obj.obj a) : Fin a.n → F.obj.obj one :=
  fun i => F.obj.map (proj a.n i) y

lemma cmp_bij (F : Mods M) (a : Th M) : Function.Bijective (cmp F a) := by
  haveI := F.property
  have hc := isLimitOfPreserves F.obj (powFanIsLimit (M := M) a.n)
  have hb := (Types.isLimit_iff_bijective_sectionOfCone _).1 ⟨hc⟩
  constructor
  · intro y1 y2 h
    apply hb.1
    apply Subtype.ext; funext j
    rcases j with ⟨j⟩
    exact congrFun h j
  · intro v
    obtain ⟨y, hy⟩ := hb.2 ⟨fun j => v j.as, by
      rintro ⟨j⟩ ⟨j'⟩ f
      obtain rfl : j = j' := Discrete.eq_of_hom f
      have : f = 𝟙 _ := Subsingleton.elim _ _
      subst this; simp⟩
    refine ⟨y, funext fun i => ?_⟩
    exact congrArg (fun s : (Discrete.functor (fun _ : Fin a.n => (one : Th M)) ⋙ F.obj).sections =>
      s.1 ⟨i⟩) hy


def Emb : SingleObj M ⥤ Th M where
  obj _ := one
  map f := act f
  map_id _ := by
    apply hom_ext'; intro k; rw [eq_z0 k]; rfl
  map_comp f g := by
    rw [act_comp]; rfl

def Rf : Mods M ⥤ MSet M :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ Type).obj Emb

def Lf : MSet M ⥤ Mods M where
  obj X := ⟨freeF X, inferInstance⟩
  map {X Y} φ := ObjectProperty.homMk
    { app := fun a => TypeCat.ofHom (fun v k => φ.app (st M) (v k))
      naturality := by
        intro a b f; ext v; funext k
        exact xa_nat φ _ _ }
  map_id X := by ext a v; funext k; rfl
  map_comp f g := by ext a v; funext k; rfl


def unitIso' : 𝟭 (MSet M) ≅ Lf ⋙ Rf :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun _ => (Equiv.funUnique (Fin 1) (X.obj (st M))).symm.toIso)
      (by intro _ _ f; ext x; funext k; rfl))
    (by intro X Y φ; ext x; funext k; rfl)

noncomputable def counitInv : 𝟭 (Mods M) ≅ Rf ⋙ Lf :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun a => (Equiv.ofBijective _ (cmp_bij F a)).toIso)
      (by
        intro a b f; ext y; funext i
        change F.obj.map (proj b.n i) (F.obj.map f y) =
          F.obj.map (act (f i).2) (F.obj.map (proj a.n (f i).1) y)
        rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, proj_nat])))
    (by
      intro F G ψ; ext a y; funext i
      exact (FunctorToTypes.naturality ψ.hom (proj a.n i) y).symm)

noncomputable def equiv : MSet M ≌ Mods M := CategoryTheory.Equivalence.mk Lf Rf unitIso' counitInv.symm


instance modsHasFP : HasFiniteProducts (Mods M) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (equiv (M := M)).inverse⟩

noncomputable def modsCMC : CartesianMonoidalCategory (Mods M) :=
  CartesianMonoidalCategory.ofHasFiniteProducts

noncomputable def modsClosed : @MonoidalClosed (Mods M) _ modsCMC.toMonoidalCategory :=
  letI := modsCMC (M := M)
  letI : MonoidalClosed (MSet M) := cartesianClosedFunctorToTypes
  cartesianClosedOfEquiv (equiv (M := M))

end OMA.MSetDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293894.main) := by
  intro h
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hab : a * b ≠ b * a := by decide
  exact OMA.MSetDisproof.not_comm a b hab
    (h (OMA.MSetDisproof.Th (Equiv.Perm (Fin 3))) OMA.MSetDisproof.one OMA.MSetDisproof.powers
      ⟨OMA.MSetDisproof.modsCMC, ⟨OMA.MSetDisproof.modsClosed⟩⟩)
