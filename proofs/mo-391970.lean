import OMAStatements.S_mo_391970

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Simplicial OMA.S_mo_391970
open scoped Classical

namespace OMA.P_mo_391970

-- 1. Acyclic 3-term chain complex K: 0 -> Z -(*2)-> Z -(mod 2)-> ZMod 2 -> 0

def kObj (n : ℕ) : AddCommGrpCat.{0} :=
  match n with
  | 0 => AddCommGrpCat.of (ZMod 2)
  | 1 => AddCommGrpCat.of ℤ
  | 2 => AddCommGrpCat.of ℤ
  | Nat.succ (Nat.succ (Nat.succ _)) => AddCommGrpCat.of (ZMod 1)

def mulTwoHom : ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x : ℤ => 2 * x) (fun x y => mul_add 2 x y)

def intToZMod2 : ℤ →+ ZMod 2 :=
  (Int.castRingHom (ZMod 2)).toAddMonoidHom

def kD1 (n : ℕ) : kObj (n + 1) ⟶ kObj n :=
  match n with
  | 0 => AddCommGrpCat.ofHom intToZMod2
  | 1 => AddCommGrpCat.ofHom mulTwoHom
  | 2 => AddCommGrpCat.ofHom (0 : ZMod 1 →+ ℤ)
  | Nat.succ (Nat.succ (Nat.succ _)) => AddCommGrpCat.ofHom (0 : ZMod 1 →+ ZMod 1)

lemma kD1_sq (n : ℕ) : kD1 (n + 1) ≫ kD1 n = 0 := by
  rcases n with _ | _ | _ | n
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    let x' : ℤ := x
    change ((2 * x' : ℤ) : ZMod 2) = 0
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl
  · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl
  · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl

noncomputable def K : ChainComplex AddCommGrpCat.{0} ℕ :=
  ChainComplex.of kObj kD1 kD1_sq

lemma K_X_0 : K.X 0 = AddCommGrpCat.of (ZMod 2) := rfl
lemma K_X_1 : K.X 1 = AddCommGrpCat.of ℤ := rfl
lemma K_X_2 : K.X 2 = AddCommGrpCat.of ℤ := rfl
lemma K_X_ge3 (k : ℕ) : K.X (k + 3) = AddCommGrpCat.of (ZMod 1) := rfl

lemma K_d_2_1 : K.d (1 + 1) 1 = eqToHom K_X_2 ≫ AddCommGrpCat.ofHom mulTwoHom ≫ eqToHom K_X_1.symm := by
  have h : K.d (1 + 1) 1 = kD1 1 := ChainComplex.of_d kObj kD1 1
  rw [h]
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl

lemma K_exactAt (n : ℕ) : K.ExactAt n := by
  rcases n with _ | _ | _ | n
  · rw [HomologicalComplex.exactAt_iff' K 1 0 0 (by simp) (by simp)]
    rw [ShortComplex.ab_exact_iff]
    intro x _
    let x' : ZMod 2 := x
    refine ⟨(x'.val : ℤ), ?_⟩
    change ((x'.val : ℤ) : ZMod 2) = x'
    simp
  · rw [HomologicalComplex.exactAt_iff' K 2 1 0 (by simp) (by simp)]
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    let x' : ℤ := x
    change (x' : ZMod 2) = 0 at hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    rcases hx with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rw [HomologicalComplex.exactAt_iff' K 3 2 1 (by simp) (by simp)]
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    let x' : ℤ := x
    change (2 * x' : ℤ) = 0 at hx
    refine ⟨(0 : ZMod 1), ?_⟩
    change (0 : ℤ) = x'
    omega
  · rw [HomologicalComplex.exactAt_iff' K (n + 4) (n + 3) (n + 2) (by simp) (by simp)]
    rw [ShortComplex.ab_exact_iff]
    intro x _
    exact ⟨(0 : ZMod 1), Subsingleton.elim (α := ZMod 1) _ x⟩

lemma K_acyclic (n : ℕ) : IsZero (K.homology n) :=
  (K_exactAt n).isZero_homology

-- 2. Dold-Kan simplicial abelian group M = Γ₀(K)

noncomputable abbrev M : SimplicialObject AddCommGrpCat.{0} :=
  DoldKan.Γ₀.obj K

lemma M_acyclic (n : ℕ) :
    IsZero (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj M).homology n) := by
  have h1 : IsZero (((normalizedMooreComplex AddCommGrpCat.{0}).obj M).homology n) := by
    have e : (normalizedMooreComplex AddCommGrpCat.{0}).obj M ≅ K :=
      CategoryTheory.Abelian.DoldKan.equivalence.counitIso.app K
    exact (K_acyclic n).of_iso ((HomologicalComplex.homologyFunctor _ _ n).mapIso e)
  have h2 : ((normalizedMooreComplex AddCommGrpCat.{0}).obj M).homology n ≅
      ((alternatingFaceMapComplex AddCommGrpCat.{0}).obj M).homology n :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := M)).toHomologyIso n
  exact h1.of_iso h2.symm

-- 3. Square-zero extension SqZero G = Z ⊕ G

structure SqZero (G : Type) where
  fst : ℤ
  snd : G

namespace SqZero

variable {G : Type} [AddCommGroup G]

lemma ext {x y : SqZero G} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance : Zero (SqZero G) := ⟨⟨0, 0⟩⟩
instance : One (SqZero G) := ⟨⟨1, 0⟩⟩
instance : Add (SqZero G) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (SqZero G) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (SqZero G) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (SqZero G) := ⟨fun x y => ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩⟩
instance : SMul ℕ (SqZero G) := ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
instance : SMul ℤ (SqZero G) := ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
instance : NatCast (SqZero G) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (SqZero G) := ⟨fun n => ⟨n, 0⟩⟩

instance : AddCommGroup (SqZero G) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

instance : CommRing (SqZero G) where
  mul_assoc a b c := by
    apply ext
    · exact mul_assoc _ _ _
    · change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
        a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
      simp only [smul_add, mul_smul]
      rw [smul_comm c.fst a.fst b.snd, smul_comm c.fst b.fst a.snd]
      abel
  one_mul a := by
    apply ext (one_mul _)
    change (1 : ℤ) • a.snd + a.fst • (0 : G) = a.snd
    simp
  mul_one a := by
    apply ext (mul_one _)
    change a.fst • (0 : G) + (1 : ℤ) • a.snd = a.snd
    simp
  left_distrib a b c := by
    apply ext (left_distrib _ _ _)
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    simp only [smul_add, add_smul]
    abel
  right_distrib a b c := by
    apply ext (right_distrib _ _ _)
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    simp only [smul_add, add_smul]
    abel
  zero_mul a := by
    apply ext (zero_mul _)
    change (0 : ℤ) • a.snd + a.fst • (0 : G) = 0
    simp
  mul_zero a := by
    apply ext (mul_zero _)
    change a.fst • (0 : G) + (0 : ℤ) • a.snd = 0
    simp
  mul_comm a b := by
    apply ext (mul_comm _ _)
    change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
    exact add_comm _ _
  natCast_zero := ext rfl rfl
  natCast_succ _ := ext rfl (add_zero (0 : G)).symm
  intCast_ofNat _ := ext rfl rfl
  intCast_negSucc _ := ext rfl neg_zero.symm

def mapRingHom {H : Type} [AddCommGroup H] (g : G →+ H) : SqZero G →+* SqZero H where
  toFun x := ⟨x.fst, g x.snd⟩
  map_one' := ext rfl g.map_zero
  map_mul' x y := ext rfl (by change g (x.fst • y.snd + y.fst • x.snd) = x.fst • g y.snd + y.fst • g x.snd; simp)
  map_zero' := ext rfl g.map_zero
  map_add' x y := ext rfl (g.map_add _ _)

def inlRingHom (G : Type) [AddCommGroup G] : ℤ →+* SqZero G where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := ext rfl (by change (0 : G) = a • 0 + b • 0; simp)
  map_zero' := rfl
  map_add' _ _ := ext rfl (add_zero (0 : G)).symm

def fstAddHom (G : Type) [AddCommGroup G] : SqZero G →+ ℤ where
  toFun x := x.fst
  map_zero' := rfl
  map_add' _ _ := rfl

def sndAddHom (G : Type) [AddCommGroup G] : SqZero G →+ G where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

def inrAddHom (G : Type) [AddCommGroup G] : G →+ SqZero G where
  toFun x := ⟨0, x⟩
  map_zero' := rfl
  map_add' _ _ := ext (add_zero (0 : ℤ)).symm rfl

end SqZero

-- 4. Simplicial commutative rings A = const(Z), B = SqZero(M), and f : A ⟶ B

def A : SimplicialObject CommRingCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (CommRingCat.of ℤ)

noncomputable def B : SimplicialObject CommRingCat.{0} where
  obj Δ := CommRingCat.of (SqZero (M.obj Δ))
  map θ := CommRingCat.ofHom (SqZero.mapRingHom (M.map θ).hom)
  map_id Δ := by
    ext ⟨a, x⟩
    apply SqZero.ext
    · rfl
    · change (M.map (𝟙 Δ)).hom x = x
      rw [M.map_id]
      rfl
  map_comp θ η := by
    ext ⟨a, x⟩
    apply SqZero.ext
    · rfl
    · change (M.map (θ ≫ η)).hom x = (M.map η).hom ((M.map θ).hom x)
      rw [M.map_comp]
      rfl

noncomputable def f : A ⟶ B where
  app Δ := CommRingCat.ofHom (SqZero.inlRingHom (M.obj Δ))
  naturality _ _ _ := by
    ext (a : ℤ)
    apply SqZero.ext
    · rfl
    · change (0 : M.obj _) = (M.map _).hom 0
      exact (map_zero _).symm

lemma f_isQuasiIso : isQuasiIso f := by
  let A' : SimplicialObject AddCommGrpCat.{0} := A ⋙ forgetCommRingToAddCommGrp
  let B' : SimplicialObject AddCommGrpCat.{0} := B ⋙ forgetCommRingToAddCommGrp
  let ι : A' ⟶ B' := Functor.whiskerRight f forgetCommRingToAddCommGrp
  let π : B' ⟶ A' := {
    app := fun Δ => AddCommGrpCat.ofHom (SqZero.fstAddHom (M.obj Δ))
    naturality := fun _ _ _ => by ext ⟨a, x⟩; rfl
  }
  let j : M ⟶ B' := {
    app := fun Δ => AddCommGrpCat.ofHom (SqZero.inrAddHom (M.obj Δ))
    naturality := fun _ _ _ => by ext x; apply SqZero.ext rfl rfl
  }
  let q : B' ⟶ M := {
    app := fun Δ => AddCommGrpCat.ofHom (SqZero.sndAddHom (M.obj Δ))
    naturality := fun _ _ _ => by ext ⟨a, x⟩; rfl
  }
  have hιπ : ι ≫ π = 𝟙 A' := by
    ext Δ (a : ℤ); rfl
  have hsplit : π ≫ ι + q ≫ j = 𝟙 B' := by
    ext Δ ⟨a, x⟩
    apply SqZero.ext
    · change a + 0 = a; simp
    · change 0 + x = x; simp
  let F := alternatingFaceMapComplex AddCommGrpCat.{0}
  unfold isQuasiIso
  rw [quasiIso_iff]
  intro n
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) n
  have h1 : H.map (F.map ι) ≫ H.map (F.map π) = 𝟙 _ := by
    rw [← H.map_comp, ← F.map_comp, hιπ, F.map_id, H.map_id]
  have hq0 : H.map (F.map q) = 0 := (M_acyclic n).eq_of_tgt _ _
  have h2 : H.map (F.map π) ≫ H.map (F.map ι) = 𝟙 _ := by
    have hsum : H.map (F.map π) ≫ H.map (F.map ι) + H.map (F.map q) ≫ H.map (F.map j) = 𝟙 _ := by
      rw [← H.map_comp, ← H.map_comp, ← H.map_add, ← F.map_comp, ← F.map_comp, ← F.map_add,
        hsplit, F.map_id, H.map_id]
    rw [hq0, zero_comp, add_zero] at hsum
    exact hsum
  exact ⟨⟨H.map (F.map π), h1, h2⟩⟩

-- 5. Summand projections on M_2 and M_3

abbrev idx2_1 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌) :=
  SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.σ (0 : Fin 2))

abbrev idx2_2 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌) :=
  SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.σ (1 : Fin 2))

abbrev idx2_3 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌) :=
  SimplicialObject.Splitting.IndexSet.id (op ⦋2⦌)

@[simp] lemma idx2_mk_id :
    SimplicialObject.Splitting.IndexSet.mk (𝟙 (⦋2⦌ : SimplexCategory)) = idx2_3 := rfl

noncomputable def proj2 (A0 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌))
    (hA0 : K.X A0.1.unop.len = AddCommGrpCat.of ℤ) :
    M.obj (op ⦋2⦌) ⟶ AddCommGrpCat.of ℤ :=
  ((DoldKan.Γ₀.splitting K).isColimit (op ⦋2⦌)).desc
    (Cofan.mk (AddCommGrpCat.of ℤ) fun A =>
      if h : A = A0 then eqToHom (by rw [h]; exact hA0) else 0)

lemma inj_comp_proj2 (A0 A : SimplicialObject.Splitting.IndexSet (op ⦋2⦌))
    (hA0 : K.X A0.1.unop.len = AddCommGrpCat.of ℤ) :
    ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj A ≫ proj2 A0 hA0 =
      if h : A = A0 then eqToHom (by rw [h]; exact hA0) else 0 :=
  ((DoldKan.Γ₀.splitting K).isColimit (op ⦋2⦌)).fac _ ⟨A⟩

noncomputable abbrev p1 : M.obj (op ⦋2⦌) ⟶ AddCommGrpCat.of ℤ := proj2 idx2_1 K_X_1
noncomputable abbrev p2 : M.obj (op ⦋2⦌) ⟶ AddCommGrpCat.of ℤ := proj2 idx2_2 K_X_1
noncomputable abbrev p3 : M.obj (op ⦋2⦌) ⟶ AddCommGrpCat.of ℤ := proj2 idx2_3 K_X_2

-- 6. Bilinear form β : M_2 × M_2 → ZMod 4 and derivation lifting to Ω¹_{B_2/Z}

noncomputable def β (x y : M.obj (op ⦋2⦌)) : ZMod 4 :=
  ((p1.hom x * p2.hom y - p2.hom x * p1.hom y +
    2 * (p1.hom x * p3.hom y - p3.hom x * p1.hom y) : ℤ) : ZMod 4)

lemma β_zero_left (y : M.obj (op ⦋2⦌)) : β 0 y = 0 := by
  simp [β]

lemma β_zero_right (x : M.obj (op ⦋2⦌)) : β x 0 = 0 := by
  simp [β]

lemma β_add_left (x₁ x₂ y : M.obj (op ⦋2⦌)) : β (x₁ + x₂) y = β x₁ y + β x₂ y := by
  simp only [β, map_add]
  push_cast
  ring

lemma β_add_right (x y₁ y₂ : M.obj (op ⦋2⦌)) : β x (y₁ + y₂) = β x y₁ + β x y₂ := by
  simp only [β, map_add]
  push_cast
  ring

lemma β_zsmul_left (n : ℤ) (x y : M.obj (op ⦋2⦌)) : β (n • x) y = n • β x y := by
  simp only [β, map_zsmul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

lemma β_zsmul_right (n : ℤ) (x y : M.obj (op ⦋2⦌)) : β x (n • y) = n • β x y := by
  simp only [β, map_zsmul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

lemma β_antisymm (x y : M.obj (op ⦋2⦌)) : β x y + β y x = 0 := by
  simp only [β]
  push_cast
  ring

-- Module structure on M_2 × ZMod 4 over B_2 = SqZero (M_2)
structure BetaMod where
  m : M.obj (op ⦋2⦌)
  c : ZMod 4

namespace BetaMod

lemma ext {x y : BetaMod} (h1 : x.m = y.m) (h2 : x.c = y.c) : x = y := by
  cases x; cases y; congr

noncomputable instance : Zero BetaMod := ⟨⟨0, 0⟩⟩
noncomputable instance : Add BetaMod := ⟨fun x y => ⟨x.m + y.m, x.c + y.c⟩⟩
noncomputable instance : Neg BetaMod := ⟨fun x => ⟨-x.m, -x.c⟩⟩
noncomputable instance : Sub BetaMod := ⟨fun x y => ⟨x.m - y.m, x.c - y.c⟩⟩
noncomputable instance : SMul ℕ BetaMod := ⟨fun n x => ⟨n • x.m, n • x.c⟩⟩
noncomputable instance : SMul ℤ BetaMod := ⟨fun n x => ⟨n • x.m, n • x.c⟩⟩

noncomputable instance : AddCommGroup BetaMod where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

noncomputable instance : SMul (SqZero (M.obj (op ⦋2⦌))) BetaMod :=
  ⟨fun r x => ⟨r.fst • x.m, r.fst • x.c + β r.snd x.m⟩⟩

noncomputable instance : Module (SqZero (M.obj (op ⦋2⦌))) BetaMod where
  one_smul x := by
    apply ext
    · change (1 : ℤ) • x.m = x.m; simp
    · change (1 : ℤ) • x.c + β 0 x.m = x.c; simp [β_zero_left]
  mul_smul r s x := by
    apply ext
    · change (r.fst * s.fst) • x.m = r.fst • (s.fst • x.m); exact mul_smul _ _ _
    · change (r.fst * s.fst) • x.c + β (r.fst • s.snd + s.fst • r.snd) x.m =
        r.fst • (s.fst • x.c + β s.snd x.m) + β r.snd (s.fst • x.m)
      rw [β_add_left, β_zsmul_left, β_zsmul_left, β_zsmul_right, smul_add, mul_smul]
      abel
  smul_zero r := by
    apply ext
    · change r.fst • (0 : M.obj (op ⦋2⦌)) = 0; simp
    · change r.fst • (0 : ZMod 4) + β r.snd 0 = 0; simp [β_zero_right]
  smul_add r x y := by
    apply ext
    · change r.fst • (x.m + y.m) = r.fst • x.m + r.fst • y.m; simp
    · change r.fst • (x.c + y.c) + β r.snd (x.m + y.m) =
        (r.fst • x.c + β r.snd x.m) + (r.fst • y.c + β r.snd y.m)
      rw [β_add_right, smul_add]; abel
  add_smul r s x := by
    apply ext
    · change (r.fst + s.fst) • x.m = r.fst • x.m + s.fst • x.m; exact add_smul _ _ _
    · change (r.fst + s.fst) • x.c + β (r.snd + s.snd) x.m =
        (r.fst • x.c + β r.snd x.m) + (s.fst • x.c + β s.snd x.m)
      rw [β_add_left, add_smul]; abel
  zero_smul x := by
    apply ext
    · change (0 : ℤ) • x.m = 0; simp
    · change (0 : ℤ) • x.c + β 0 x.m = 0; simp [β_zero_left]

noncomputable instance : IsScalarTower ℤ (SqZero (M.obj (op ⦋2⦌))) BetaMod := by
  let _ : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
  refine ⟨fun a r x => ?_⟩
  apply ext
  · change (a • r.fst) • x.m = a • (r.fst • x.m)
    rw [smul_eq_mul, mul_smul]
  · change (a • r.fst) • x.c + β (a • r.snd) x.m = a • (r.fst • x.c + β r.snd x.m)
    simp only [smul_eq_mul, β_zsmul_left, smul_add, mul_smul]

noncomputable def sndHom : BetaMod →+ ZMod 4 where
  toFun x := x.c
  map_zero' := rfl
  map_add' _ _ := rfl

end BetaMod

noncomputable def derivBeta :
    let _ : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
    Derivation ℤ (SqZero (M.obj (op ⦋2⦌))) BetaMod := by
  letI : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
  exact {
    toFun := fun r => ⟨r.snd, 0⟩
    map_add' := fun r s => BetaMod.ext rfl (add_zero (0 : ZMod 4)).symm
    map_smul' := fun a r => by
      apply BetaMod.ext
      · change a • r.snd + r.fst • (0 : M.obj (op ⦋2⦌)) = a • r.snd
        simp
      · change (0 : ZMod 4) = a • (0 : ZMod 4); simp
    map_one_eq_zero' := rfl
    leibniz' := fun r s => by
      apply BetaMod.ext
      · change r.fst • s.snd + s.fst • r.snd = r.fst • s.snd + s.fst • r.snd; rfl
      · change (0 : ZMod 4) = (r.fst • 0 + β r.snd s.snd) + (s.fst • 0 + β s.snd r.snd)
        simp only [smul_zero, zero_add]
        exact (β_antisymm r.snd s.snd).symm
  }

lemma hTowerBeta :
    @IsScalarTower ℤ (SqZero (M.obj (op ⦋2⦌))) BetaMod
      ((f.app (op ⦋2⦌)).hom.toAlgebra).toSMul _ _ :=
  @IsScalarTower.mk ℤ (SqZero (M.obj (op ⦋2⦌))) BetaMod
    ((f.app (op ⦋2⦌)).hom.toAlgebra).toSMul _ _ (fun a r x => by
    apply BetaMod.ext
    · change (a * r.fst) • x.m = a • (r.fst • x.m); exact mul_smul _ _ _
    · change (a * r.fst) • x.c + β (a • r.snd + r.fst • 0) x.m =
        a • (r.fst • x.c + β r.snd x.m)
      simp only [smul_zero, add_zero, β_zsmul_left, smul_add, mul_smul])

noncomputable def φ : kaehlerObj f (op ⦋2⦌) →+ ZMod 4 :=
  letI inst : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
  BetaMod.sndHom.comp
    (@Derivation.liftKaehlerDifferential ℤ (SqZero (M.obj (op ⦋2⦌)))
      Int.instCommRing inferInstance inst BetaMod _ _ _ hTowerBeta derivBeta).toAddMonoidHom

lemma φ_smul_D (r s : SqZero (M.obj (op ⦋2⦌))) :
    let _ : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
    φ (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋2⦌))) s) =
      β r.snd s.snd := by
  dsimp only
  let inst : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
  change ((@Derivation.liftKaehlerDifferential ℤ (SqZero (M.obj (op ⦋2⦌)))
      Int.instCommRing inferInstance inst BetaMod _ _ _ hTowerBeta derivBeta)
      (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋2⦌))) s)).c =
    β r.snd s.snd
  rw [LinearMap.map_smul,
    @Derivation.liftKaehlerDifferential_comp_D ℤ (SqZero (M.obj (op ⦋2⦌)))
      Int.instCommRing inferInstance inst BetaMod _ _ _ hTowerBeta derivBeta]
  change r.fst • (0 : ZMod 4) + β r.snd s.snd = β r.snd s.snd
  simp

-- 7. Explicit 2-cycle ω ∈ Ω¹_{B_2/Z} with φ(ω) = 2 ≠ 0

noncomputable def e₁ : M.obj (op ⦋2⦌) :=
  (((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_1).hom ((eqToHom K_X_1.symm).hom (1 : ℤ))

noncomputable def e₃ : M.obj (op ⦋2⦌) :=
  (((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_3).hom ((eqToHom K_X_2.symm).hom (1 : ℤ))

lemma indexSet_mk_inj {Δ Δ' : SimplexCategory} {f g : Δ ⟶ Δ'} [Epi f] [Epi g]
    (h : SimplicialObject.Splitting.IndexSet.mk f = SimplicialObject.Splitting.IndexSet.mk g) :
    f = g :=
  congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

@[simp] lemma idx2_1_ne_2 : idx2_1 ≠ idx2_2 := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 1) (indexSet_mk_inj h)) (by decide)

@[simp] lemma idx2_2_ne_1 : idx2_2 ≠ idx2_1 := idx2_1_ne_2.symm

@[simp] lemma idx2_1_ne_3 : idx2_1 ≠ idx2_3 := fun h =>
  absurd (congrArg (fun X => X.1.unop.len) h) (by decide)

@[simp] lemma idx2_3_ne_1 : idx2_3 ≠ idx2_1 := idx2_1_ne_3.symm

@[simp] lemma idx2_2_ne_3 : idx2_2 ≠ idx2_3 := fun h =>
  absurd (congrArg (fun X => X.1.unop.len) h) (by decide)

@[simp] lemma idx2_3_ne_2 : idx2_3 ≠ idx2_2 := idx2_2_ne_3.symm

lemma p1_e1 : p1.hom e₁ = 1 := by
  have h := inj_comp_proj2 idx2_1 idx2_1 K_X_1
  simp only [↓reduceDIte] at h
  have h' : eqToHom K_X_1.symm ≫ ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_1 ≫ p1 =
      𝟙 (AddCommGrpCat.of ℤ) :=
    (congrArg (eqToHom K_X_1.symm ≫ ·) h).trans (eqToHom_trans _ _)
  exact congrArg (fun g => g.hom (1 : ℤ)) h'

lemma p2_e1 : p2.hom e₁ = 0 := by
  have h := inj_comp_proj2 idx2_2 idx2_1 K_X_1
  simp only [idx2_1_ne_2, ↓reduceDIte] at h
  exact congrArg (fun g => g.hom ((eqToHom K_X_1.symm).hom (1 : ℤ))) h

lemma p3_e1 : p3.hom e₁ = 0 := by
  have h := inj_comp_proj2 idx2_3 idx2_1 K_X_2
  simp only [idx2_1_ne_3, ↓reduceDIte] at h
  exact congrArg (fun g => g.hom ((eqToHom K_X_1.symm).hom (1 : ℤ))) h

lemma p1_e3 : p1.hom e₃ = 0 := by
  have h := inj_comp_proj2 idx2_1 idx2_3 K_X_1
  simp only [idx2_1_ne_3.symm, ↓reduceDIte] at h
  exact congrArg (fun g => g.hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) h

lemma p2_e3 : p2.hom e₃ = 0 := by
  have h := inj_comp_proj2 idx2_2 idx2_3 K_X_1
  simp only [idx2_2_ne_3.symm, ↓reduceDIte] at h
  exact congrArg (fun g => g.hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) h

lemma p3_e3 : p3.hom e₃ = 1 := by
  have h := inj_comp_proj2 idx2_3 idx2_3 K_X_2
  simp only [↓reduceDIte] at h
  have h' : eqToHom K_X_2.symm ≫ ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_3 ≫ p3 =
      𝟙 (AddCommGrpCat.of ℤ) :=
    (congrArg (eqToHom K_X_2.symm ≫ ·) h).trans (eqToHom_trans _ _)
  exact congrArg (fun g => g.hom (1 : ℤ)) h'

noncomputable def ω : kaehlerObj f (op ⦋2⦌) :=
  let _ : Algebra ℤ (SqZero (M.obj (op ⦋2⦌))) := (f.app (op ⦋2⦌)).hom.toAlgebra
  (⟨0, e₁⟩ : SqZero (M.obj (op ⦋2⦌))) •
    KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋2⦌))) ⟨0, e₃⟩

lemma φ_ω : φ ω = 2 := by
  unfold ω
  rw [φ_smul_D, β, p1_e1, p2_e1, p3_e1, p1_e3, p2_e3, p3_e3]
  decide

-- Compute faces of e₁ and e₃
lemma d0_e1 :
    (M.map (SimplexCategory.δ (0 : Fin 3)).op).hom e₁ =
      (((DoldKan.Γ₀.splitting K).cofan (op ⦋1⦌)).inj
        (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌))).hom
        ((eqToHom K_X_1.symm).hom (1 : ℤ)) := by
  have hfac : 𝟙 ⦋1⦌ ≫ 𝟙 ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) := by
    ext i; fin_cases i <;> rfl
  let j' : ⦋1⦌ ⟶ idx2_1.1.unop := 𝟙 ⦋1⦌
  have : Mono j' := show Mono (𝟙 (⦋1⦌ : SimplexCategory)) from inferInstance
  have h : ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_1 ≫ M.map (SimplexCategory.δ (0 : Fin 3)).op =
      DoldKan.Γ₀.Obj.Termwise.mapMono K (𝟙 ⦋1⦌) ≫
        ((DoldKan.Γ₀.splitting K).cofan (op ⦋1⦌)).inj (SimplicialObject.Splitting.IndexSet.mk (𝟙 ⦋1⦌)) :=
    DoldKan.Γ₀.Obj.map_on_summand K idx2_1 (SimplexCategory.δ (0 : Fin 3)).op (e := 𝟙 ⦋1⦌) (i := j') hfac
  rw [DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
  exact congrArg (fun g => g.hom ((eqToHom K_X_1.symm).hom (1 : ℤ))) (h.trans (Category.id_comp _))

lemma d0_e3 :
    (M.map (SimplexCategory.δ (0 : Fin 3)).op).hom e₃ =
      (2 : ℤ) • (((DoldKan.Γ₀.splitting K).cofan (op ⦋1⦌)).inj
        (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌))).hom
        ((eqToHom K_X_1.symm).hom (1 : ℤ)) := by
  have h := DoldKan.Γ₀.Obj.mapMono_on_summand_id K (SimplexCategory.δ (0 : Fin 3))
  rw [DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀] at h
  have h1 : (M.map (SimplexCategory.δ (0 : Fin 3)).op).hom e₃ =
      (((DoldKan.Γ₀.splitting K).cofan (op ⦋1⦌)).inj
        (SimplicialObject.Splitting.IndexSet.id (op ⦋1⦌))).hom
        ((K.d 2 1).hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) :=
    congrArg (fun g => g.hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) h
  have hd : (K.d 2 1).hom ((eqToHom K_X_2.symm).hom (1 : ℤ)) =
      (2 : ℤ) • ((eqToHom K_X_1.symm).hom (1 : ℤ)) := by
    have hcomp : eqToHom K_X_2.symm ≫ K.d 2 1 = AddCommGrpCat.ofHom mulTwoHom ≫ eqToHom K_X_1.symm := by
      rw [show K.d 2 1 = K.d (1 + 1) 1 from rfl, K_d_2_1, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    have h1' := congrArg (fun g => g.hom (1 : ℤ)) hcomp
    change (K.d 2 1).hom ((eqToHom K_X_2.symm).hom (1 : ℤ)) =
      (eqToHom K_X_1.symm).hom ((2 : ℤ) • (1 : ℤ)) at h1'
    exact h1'.trans (map_zsmul (eqToHom K_X_1.symm).hom (2 : ℤ) (1 : ℤ))
  exact (h1.trans (congrArg _ hd)).trans (map_zsmul _ (2 : ℤ) _)

lemma d1_e3 : (M.map (SimplexCategory.δ (1 : Fin 3)).op).hom e₃ = 0 := by
  have h := DoldKan.Γ₀.Obj.mapMono_on_summand_id K (SimplexCategory.δ (1 : Fin 3))
  have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := by intro hc; exact absurd (congrArg SimplexCategory.len hc) (by decide)
  have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (1 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
  rw [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd] at h
  have h' : ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_3 ≫ M.map (SimplexCategory.δ (1 : Fin 3)).op = 0 :=
    h.trans zero_comp
  exact congrArg (fun g => g.hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) h'

lemma d2_e3 : (M.map (SimplexCategory.δ (2 : Fin 3)).op).hom e₃ = 0 := by
  have h := DoldKan.Γ₀.Obj.mapMono_on_summand_id K (SimplexCategory.δ (2 : Fin 3))
  have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := by intro hc; exact absurd (congrArg SimplexCategory.len hc) (by decide)
  have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (2 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
  rw [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd] at h
  have h' : ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj idx2_3 ≫ M.map (SimplexCategory.δ (2 : Fin 3)).op = 0 :=
    h.trans zero_comp
  exact congrArg (fun g => g.hom ((eqToHom K_X_2.symm).hom (1 : ℤ))) h'

lemma kaehler_leibniz_sq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (hx : x * x = 0) :
    x • KaehlerDifferential.D R S x + x • KaehlerDifferential.D R S x = 0 := by
  rw [← (KaehlerDifferential.D R S).leibniz x x, hx, map_zero]

-- Helper: kaehlerAddHom f g on r • D s
lemma kaehlerAddHom_smul_D {m k : SimplexCategoryᵒᵖ} (g : m ⟶ k)
    (r s : B.obj m) :
    kaehlerAddHom f g
      (r • @KaehlerDifferential.D (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra) s) =
      ((B.map g).hom r) •
        @KaehlerDifferential.D (A.obj k) (B.obj k) _ _ ((f.app k).hom.toAlgebra) ((B.map g).hom s) := by
  let _ : Algebra (A.obj m) (A.obj k) := (A.map g).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
  let _ : Algebra (B.obj m) (B.obj k) := (B.map g).hom.toAlgebra
  let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
  let _ : Algebra (A.obj m) (B.obj k) := (A.map g ≫ f.app k).hom.toAlgebra
  have _ : IsScalarTower (A.obj m) (A.obj k) (B.obj k) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj k) :=
    IsScalarTower.of_algebraMap_eq fun y =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) y
  change (KaehlerDifferential.map (A.obj m) (A.obj k) (B.obj m) (B.obj k))
    (r • KaehlerDifferential.D (A.obj m) (B.obj m) s) = _
  rw [(KaehlerDifferential.map (A.obj m) (A.obj k) (B.obj m) (B.obj k)).map_smulₛₗ r,
    KaehlerDifferential.map_D]
  rfl

lemma ω_is_cycle :
    (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f)).d 2 1).hom ω = 0 := by
  rw [alternatingFaceMapComplex_obj_d]
  change (AlternatingFaceMapComplex.objD (kaehlerSimplicial f) 1).hom ω = 0
  unfold AlternatingFaceMapComplex.objD
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, AddCommGrpCat.hom_add, AddCommGrpCat.hom_neg]
  change kaehlerAddHom f (SimplexCategory.δ (0 : Fin 3)).op ω +
    -kaehlerAddHom f (SimplexCategory.δ (1 : Fin 3)).op ω +
    kaehlerAddHom f (SimplexCategory.δ (2 : Fin 3)).op ω = 0
  have h0 : kaehlerAddHom f (SimplexCategory.δ (0 : Fin 3)).op ω = 0 := by
    refine (kaehlerAddHom_smul_D (SimplexCategory.δ (0 : Fin 3)).op
      (⟨0, e₁⟩ : SqZero (M.obj (op ⦋2⦌))) (⟨0, e₃⟩ : SqZero (M.obj (op ⦋2⦌)))).trans ?_
    let _ : Algebra ℤ (SqZero (M.obj (op ⦋1⦌))) := (f.app (op ⦋1⦌)).hom.toAlgebra
    set v : M.obj (op ⦋1⦌) := (M.map (SimplexCategory.δ (0 : Fin 3)).op).hom e₁
    let r : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (0 : Fin 3)).op).hom ⟨0, e₁⟩
    let s : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (0 : Fin 3)).op).hom ⟨0, e₃⟩
    have hb1 : r = ⟨0, v⟩ := rfl
    have hb3 : s = (⟨0, v⟩ : SqZero (M.obj (op ⦋1⦌))) + ⟨0, v⟩ := by
      apply SqZero.ext
      · change (0 : ℤ) = 0 + 0; rfl
      · exact (d0_e3.trans (congrArg ((2 : ℤ) • ·) d0_e1.symm)).trans (two_zsmul v)
    change r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋1⦌))) s = 0
    rw [hb1, hb3, map_add, smul_add]
    have hsq : (⟨0, v⟩ : SqZero (M.obj (op ⦋1⦌))) * ⟨0, v⟩ = 0 := by
      apply SqZero.ext (zero_mul 0)
      change (0 : ℤ) • v + (0 : ℤ) • v = 0; simp
    exact kaehler_leibniz_sq_zero (R := ℤ) (⟨0, v⟩ : SqZero (M.obj (op ⦋1⦌))) hsq
  have h1 : kaehlerAddHom f (SimplexCategory.δ (1 : Fin 3)).op ω = 0 := by
    refine (kaehlerAddHom_smul_D (SimplexCategory.δ (1 : Fin 3)).op
      (⟨0, e₁⟩ : SqZero (M.obj (op ⦋2⦌))) (⟨0, e₃⟩ : SqZero (M.obj (op ⦋2⦌)))).trans ?_
    let _ : Algebra ℤ (SqZero (M.obj (op ⦋1⦌))) := (f.app (op ⦋1⦌)).hom.toAlgebra
    let r : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (1 : Fin 3)).op).hom ⟨0, e₁⟩
    let s : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (1 : Fin 3)).op).hom ⟨0, e₃⟩
    have hb3 : s = 0 := SqZero.ext rfl d1_e3
    change r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋1⦌))) s = 0
    rw [hb3, map_zero, smul_zero]
  have h2 : kaehlerAddHom f (SimplexCategory.δ (2 : Fin 3)).op ω = 0 := by
    refine (kaehlerAddHom_smul_D (SimplexCategory.δ (2 : Fin 3)).op
      (⟨0, e₁⟩ : SqZero (M.obj (op ⦋2⦌))) (⟨0, e₃⟩ : SqZero (M.obj (op ⦋2⦌)))).trans ?_
    let _ : Algebra ℤ (SqZero (M.obj (op ⦋1⦌))) := (f.app (op ⦋1⦌)).hom.toAlgebra
    let r : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (2 : Fin 3)).op).hom ⟨0, e₁⟩
    let s : SqZero (M.obj (op ⦋1⦌)) := (B.map (SimplexCategory.δ (2 : Fin 3)).op).hom ⟨0, e₃⟩
    have hb3 : s = 0 := SqZero.ext rfl d2_e3
    change r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋1⦌))) s = 0
    rw [hb3, map_zero, smul_zero]
  rw [h0, h1, h2]
  simp

-- 8. Cocycle condition: φ ∘ d_3 = 0 on Ω¹_{B_3/Z}

-- Define the 6 non-trivial summands of M_3 (lengths 1 and 2)
abbrev s1aHom : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)
abbrev s1bHom : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)
abbrev s1cHom : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)

abbrev idx3_1a : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk s1aHom
abbrev idx3_1b : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk s1bHom
abbrev idx3_1c : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk s1cHom
abbrev idx3_2a : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.σ (0 : Fin 3))
abbrev idx3_2b : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.σ (1 : Fin 3))
abbrev idx3_2c : SimplicialObject.Splitting.IndexSet (op ⦋3⦌) :=
  SimplicialObject.Splitting.IndexSet.mk (SimplexCategory.σ (2 : Fin 3))

noncomputable def proj3 (A0 : SimplicialObject.Splitting.IndexSet (op ⦋3⦌))
    (hA0 : K.X A0.1.unop.len = AddCommGrpCat.of ℤ) :
    M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ :=
  ((DoldKan.Γ₀.splitting K).isColimit (op ⦋3⦌)).desc
    (Cofan.mk (AddCommGrpCat.of ℤ) fun A =>
      if h : A = A0 then eqToHom (by rw [h]; exact hA0) else 0)

noncomputable def inj3 (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    K.X A.1.unop.len ⟶ M.obj (op ⦋3⦌) :=
  ((DoldKan.Γ₀.splitting K).cofan (op ⦋3⦌)).inj A

lemma inj_comp_proj3 (A0 A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌))
    (hA0 : K.X A0.1.unop.len = AddCommGrpCat.of ℤ) :
    inj3 A ≫ proj3 A0 hA0 =
      if h : A = A0 then eqToHom (by rw [h]; exact hA0) else 0 :=
  ((DoldKan.Γ₀.splitting K).isColimit (op ⦋3⦌)).fac _ ⟨A⟩

noncomputable def q1a : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_1a K_X_1
noncomputable def q1b : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_1b K_X_1
noncomputable def q1c : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_1c K_X_1
noncomputable def q2a : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_2a K_X_2
noncomputable def q2b : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_2b K_X_2
noncomputable def q2c : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ := proj3 idx3_2c K_X_2

@[simp] lemma inj_q1a (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q1a =
      if h : A = idx3_1a then eqToHom (by subst h; exact K_X_1) else 0 :=
  inj_comp_proj3 idx3_1a A _

@[simp] lemma inj_q1b (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q1b =
      if h : A = idx3_1b then eqToHom (by subst h; exact K_X_1) else 0 :=
  inj_comp_proj3 idx3_1b A _

@[simp] lemma inj_q1c (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q1c =
      if h : A = idx3_1c then eqToHom (by subst h; exact K_X_1) else 0 :=
  inj_comp_proj3 idx3_1c A _

@[simp] lemma inj_q2a (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q2a =
      if h : A = idx3_2a then eqToHom (by subst h; exact K_X_2) else 0 :=
  inj_comp_proj3 idx3_2a A _

@[simp] lemma inj_q2b (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q2b =
      if h : A = idx3_2b then eqToHom (by subst h; exact K_X_2) else 0 :=
  inj_comp_proj3 idx3_2b A _

@[simp] lemma inj_q2c (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    inj3 A ≫ q2c =
      if h : A = idx3_2c then eqToHom (by subst h; exact K_X_2) else 0 :=
  inj_comp_proj3 idx3_2c A _

-- Any AddCommGrpCat morphism from ZMod 2 to ℤ is 0
lemma hom_zmod2_int_eq_zero (g : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ) : g = 0 := by
  ext (x : ZMod 2)
  have h2 : (2 : ℤ) • g.hom x = 0 := by
    rw [← map_zsmul]
    have hx : (2 : ℤ) • x = 0 := by fin_cases x <;> decide
    rw [hx, map_zero]
  rw [zsmul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

-- Classification of IndexSet (op ⦋3⦌) for len = 1 and len = 2
lemma indexSet3_cases (A : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)) :
    A.1.unop.len = 0 ∨ A.1.unop.len ≥ 3 ∨
    A = idx3_1a ∨ A = idx3_1b ∨ A = idx3_1c ∨
    A = idx3_2a ∨ A = idx3_2b ∨ A = idx3_2c := by
  rcases hlen : A.1.unop.len with _ | _ | _ | k
  · exact Or.inl rfl
  · right; right
    have hA1 : A.1 = op ⦋1⦌ := by
      apply Opposite.unop_injective
      cases h : A.1.unop with | mk n =>
      simp only [h] at hlen
      subst hlen; rfl
    let g : (⦋3⦌ : SimplexCategory) ⟶ ⦋1⦌ := A.e ≫ eqToHom (by rw [hA1])
    have hg_epi : Epi g := inferInstance
    have hsurj : Function.Surjective g.toOrderHom := SimplexCategory.epi_iff_surjective.mp hg_epi
    have h0 : g.toOrderHom 0 = 0 := by
      rcases hsurj 0 with ⟨i, hi⟩
      have hle : g.toOrderHom 0 ≤ g.toOrderHom i := g.toOrderHom.monotone (Fin.zero_le i)
      rw [hi] at hle
      exact le_antisymm hle (Fin.zero_le _)
    have h3 : g.toOrderHom 3 = 1 := by
      rcases hsurj 1 with ⟨i, hi⟩
      have hle : g.toOrderHom i ≤ g.toOrderHom 3 := g.toOrderHom.monotone (Fin.le_last i)
      rw [hi] at hle
      exact le_antisymm (Fin.le_last _) hle
    have h12 : g.toOrderHom 1 ≤ g.toOrderHom 2 := g.toOrderHom.monotone (by decide)
    generalize hv1 : g.toOrderHom 1 = v1
    generalize hv2 : g.toOrderHom 2 = v2
    fin_cases v1 <;> fin_cases v2
    · left
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_1a hA1
      change g = s1aHom
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val hv1
      · exact congrArg Fin.val hv2
      · exact congrArg Fin.val h3
    · right; left
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_1b hA1
      change g = s1bHom
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val hv1
      · exact congrArg Fin.val hv2
      · exact congrArg Fin.val h3
    · rw [hv1, hv2] at h12; exact absurd h12 (by decide)
    · right; right; left
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_1c hA1
      change g = s1cHom
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val hv1
      · exact congrArg Fin.val hv2
      · exact congrArg Fin.val h3
  · right; right; right; right; right
    have hA1 : A.1 = op ⦋2⦌ := by
      apply Opposite.unop_injective
      cases h : A.1.unop with | mk n =>
      simp only [h] at hlen
      subst hlen; rfl
    let g : (⦋3⦌ : SimplexCategory) ⟶ ⦋2⦌ := A.e ≫ eqToHom (by rw [hA1])
    have hg_epi : Epi g := inferInstance
    obtain ⟨j, hj⟩ := SimplexCategory.eq_σ_of_epi g
    fin_cases j
    · left
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_2a hA1
      change g = SimplexCategory.σ (0 : Fin 3)
      exact hj
    · right; left
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_2b hA1
      change g = SimplexCategory.σ (1 : Fin 3)
      exact hj
    · right; right
      apply SimplicialObject.Splitting.IndexSet.ext A idx3_2c hA1
      change g = SimplexCategory.σ (2 : Fin 3)
      exact hj
  · right; left; omega

-- Helper to evaluate inj A ≫ M.map (δ i).op ≫ proj2 A0 on any A using factorization e ≫ mono = δ i ≫ A.e
lemma face_proj2_of_fac
    {Δ' : SimplexCategory} {g : (⦋3⦌ : SimplexCategory) ⟶ Δ'} [Epi g]
    {i : Fin 4}
    {A0 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌)}
    {hA0 : K.X A0.1.unop.len = AddCommGrpCat.of ℤ}
    {Δ'' : SimplexCategory} (e : (⦋2⦌ : SimplexCategory) ⟶ Δ'') (j : Δ'' ⟶ Δ')
    [Epi e] [Mono j]
    (hfac : e ≫ j = SimplexCategory.δ i ≫ g) :
    inj3 (SimplicialObject.Splitting.IndexSet.mk g) ≫
      M.map (SimplexCategory.δ i).op ≫ proj2 A0 hA0 =
      DoldKan.Γ₀.Obj.Termwise.mapMono K j ≫
        (@dite _ (SimplicialObject.Splitting.IndexSet.mk e = A0) (Classical.propDecidable _)
          (fun h => eqToHom (by rw [← hA0]; exact congrArg (fun X => K.X X.1.unop.len) h))
          (fun _ => 0)) := by
  let j' : Δ'' ⟶ (SimplicialObject.Splitting.IndexSet.mk g).1.unop := j
  have : Mono j' := ‹Mono j›
  have h1 : inj3 (SimplicialObject.Splitting.IndexSet.mk g) ≫ M.map (SimplexCategory.δ i).op =
      DoldKan.Γ₀.Obj.Termwise.mapMono K j ≫
        ((DoldKan.Γ₀.splitting K).cofan (op ⦋2⦌)).inj (SimplicialObject.Splitting.IndexSet.mk e) :=
    DoldKan.Γ₀.Obj.map_on_summand K (SimplicialObject.Splitting.IndexSet.mk g)
      (SimplexCategory.δ i).op (e := e) (i := j') hfac
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ proj2 A0 hA0) h1).trans <|
    (Category.assoc _ _ _).trans <|
    congrArg (DoldKan.Γ₀.Obj.Termwise.mapMono K j ≫ ·)
      (inj_comp_proj2 A0 (SimplicialObject.Splitting.IndexSet.mk e) hA0)

-- Distinctness of the 6 IndexSet (op ⦋3⦌) elements
lemma idx3_ne_len {A B : SimplicialObject.Splitting.IndexSet (op ⦋3⦌)}
    (h : A.1.unop.len ≠ B.1.unop.len) : A ≠ B := fun he => h (by rw [he])

@[simp] lemma idx3_ne_1a_1b : idx3_1a ≠ idx3_1b := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 2) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_1b_1a : idx3_1b ≠ idx3_1a := idx3_ne_1a_1b.symm
@[simp] lemma idx3_ne_1a_1c : idx3_1a ≠ idx3_1c := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 1) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_1c_1a : idx3_1c ≠ idx3_1a := idx3_ne_1a_1c.symm
@[simp] lemma idx3_ne_1b_1c : idx3_1b ≠ idx3_1c := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 1) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_1c_1b : idx3_1c ≠ idx3_1b := idx3_ne_1b_1c.symm
@[simp] lemma idx3_ne_2a_2b : idx3_2a ≠ idx3_2b := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 1) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_2b_2a : idx3_2b ≠ idx3_2a := idx3_ne_2a_2b.symm
@[simp] lemma idx3_ne_2a_2c : idx3_2a ≠ idx3_2c := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 2) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_2c_2a : idx3_2c ≠ idx3_2a := idx3_ne_2a_2c.symm
@[simp] lemma idx3_ne_2b_2c : idx3_2b ≠ idx3_2c := fun h =>
  absurd (congrArg (fun g => g.toOrderHom 2) (indexSet_mk_inj h)) (by decide)
@[simp] lemma idx3_ne_2c_2b : idx3_2c ≠ idx3_2b := idx3_ne_2b_2c.symm
@[simp] lemma idx3_ne_1a_2a : idx3_1a ≠ idx3_2a := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2a_1a : idx3_2a ≠ idx3_1a := idx3_ne_1a_2a.symm
@[simp] lemma idx3_ne_1a_2b : idx3_1a ≠ idx3_2b := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2b_1a : idx3_2b ≠ idx3_1a := idx3_ne_1a_2b.symm
@[simp] lemma idx3_ne_1a_2c : idx3_1a ≠ idx3_2c := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2c_1a : idx3_2c ≠ idx3_1a := idx3_ne_1a_2c.symm
@[simp] lemma idx3_ne_1b_2a : idx3_1b ≠ idx3_2a := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2a_1b : idx3_2a ≠ idx3_1b := idx3_ne_1b_2a.symm
@[simp] lemma idx3_ne_1b_2b : idx3_1b ≠ idx3_2b := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2b_1b : idx3_2b ≠ idx3_1b := idx3_ne_1b_2b.symm
@[simp] lemma idx3_ne_1b_2c : idx3_1b ≠ idx3_2c := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2c_1b : idx3_2c ≠ idx3_1b := idx3_ne_1b_2c.symm
@[simp] lemma idx3_ne_1c_2a : idx3_1c ≠ idx3_2a := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2a_1c : idx3_2a ≠ idx3_1c := idx3_ne_1c_2a.symm
@[simp] lemma idx3_ne_1c_2b : idx3_1c ≠ idx3_2b := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2b_1c : idx3_2b ≠ idx3_1c := idx3_ne_1c_2b.symm
@[simp] lemma idx3_ne_1c_2c : idx3_1c ≠ idx3_2c := idx3_ne_len (by decide)
@[simp] lemma idx3_ne_2c_1c : idx3_2c ≠ idx3_1c := idx3_ne_1c_2c.symm

-- Constant map ⦋2⦌ ⟶ ⦋0⦌
def const20 : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩

instance : Epi const20 := by
  rw [SimplexCategory.epi_iff_surjective]
  intro y; fin_cases y; exact ⟨0, rfl⟩

lemma idx_const20_ne (A0 : SimplicialObject.Splitting.IndexSet (op ⦋2⦌))
    (h : A0.1.unop.len ≠ 0) : SimplicialObject.Splitting.IndexSet.mk const20 ≠ A0 :=
  fun he => h (by rw [← he]; rfl)

-- Master helper: verify an equality of morphisms M.obj (op ⦋3⦌) ⟶ ℤ by checking the 6 summands
lemma M3_hom_ext {g₁ g₂ : M.obj (op ⦋3⦌) ⟶ AddCommGrpCat.of ℤ}
    (h1a : inj3 idx3_1a ≫ g₁ = inj3 idx3_1a ≫ g₂)
    (h1b : inj3 idx3_1b ≫ g₁ = inj3 idx3_1b ≫ g₂)
    (h1c : inj3 idx3_1c ≫ g₁ = inj3 idx3_1c ≫ g₂)
    (h2a : inj3 idx3_2a ≫ g₁ = inj3 idx3_2a ≫ g₂)
    (h2b : inj3 idx3_2b ≫ g₁ = inj3 idx3_2b ≫ g₂)
    (h2c : inj3 idx3_2c ≫ g₁ = inj3 idx3_2c ≫ g₂) :
    g₁ = g₂ := by
  apply ((DoldKan.Γ₀.splitting K).isColimit (op ⦋3⦌)).hom_ext
  rintro ⟨A⟩
  rcases indexSet3_cases A with h0 | h3 | rfl | rfl | rfl | rfl | rfl | rfl
  · change inj3 A ≫ g₁ = inj3 A ≫ g₂
    have hX : K.X A.1.unop.len = AddCommGrpCat.of (ZMod 2) := by rw [h0]; exact K_X_0
    have e : K.X A.1.unop.len ≅ AddCommGrpCat.of (ZMod 2) := eqToIso hX
    rw [← Category.id_comp (inj3 A ≫ g₁),
        ← Category.id_comp (inj3 A ≫ g₂),
        ← e.hom_inv_id, Category.assoc, Category.assoc]
    rw [hom_zmod2_int_eq_zero (e.inv ≫ _), hom_zmod2_int_eq_zero (e.inv ≫ _)]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h3
    change inj3 A ≫ g₁ = inj3 A ≫ g₂
    have hX : K.X A.1.unop.len = AddCommGrpCat.of (ZMod 1) := by rw [hk]; exact K_X_ge3 k
    have e : K.X A.1.unop.len ≅ AddCommGrpCat.of (ZMod 1) := eqToIso hX
    rw [← Category.id_comp (inj3 A ≫ g₁),
        ← Category.id_comp (inj3 A ≫ g₂),
        ← e.hom_inv_id, Category.assoc, Category.assoc]
    congr 1
    ext (x : ZMod 1)
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact h1a
  · exact h1b
  · exact h1c
  · exact h2a
  · exact h2b
  · exact h2c

-- The 12 linear identities for M.map (δ i).op ≫ p_k

lemma d0_p1 : M.map (SimplexCategory.δ (0 : Fin 4)).op ≫ p1 = q1a + (2 : ℤ) • q2b := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, Preadditive.comp_add, idx3_ne_1a_1b.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_1 (by decide), Preadditive.comp_add, idx3_ne_1a_1c.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, Preadditive.comp_add, idx3_ne_len, idx3_ne_2a_2b]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp only [DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀, ↓reduceDIte,
      Preadditive.comp_add, Preadditive.comp_zsmul, inj_q1a, inj_q2b, idx3_ne_2b_1a, zero_add]
    rw [K_d_2_1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (2 * ((eqToHom K_X_2).hom x) : ℤ) = (2 : ℤ) • ((eqToHom K_X_2).hom x)
    simp [zsmul_eq_mul]
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, Preadditive.comp_add, idx3_ne_len, idx3_ne_2b_2c.symm]; rfl

lemma d1_p1 : M.map (SimplexCategory.δ (1 : Fin 4)).op ≫ p1 = q1a := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, idx3_ne_1a_1b.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, idx3_ne_1a_1c.symm]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, idx3_ne_len]; rfl

lemma d2_p1 : M.map (SimplexCategory.δ (2 : Fin 4)).op ≫ p1 = q1a + q1b := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_1a_1b]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_1a_1b.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, Preadditive.comp_add, idx3_ne_1a_1c.symm, idx3_ne_1b_1c.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := fun hc => absurd (congrArg SimplexCategory.len hc) (by decide)
    have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (1 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, Preadditive.comp_add, idx3_ne_len]; rfl

lemma d3_p1 : M.map (SimplexCategory.δ (3 : Fin 4)).op ≫ p1 = q1b := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_1 (by decide), idx3_ne_1a_1b]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, idx3_ne_1b_1c.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := fun hc => absurd (congrArg SimplexCategory.len hc) (by decide)
    have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (2 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3.symm, idx3_ne_len]; rfl

lemma d0_p2 : M.map (SimplexCategory.δ (0 : Fin 4)).op ≫ p2 = q1b + (2 : ℤ) • q2c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, Preadditive.comp_add, idx3_ne_1a_1b, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_2 (by decide), Preadditive.comp_add, idx3_ne_1b_1c.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, Preadditive.comp_add, idx3_ne_len, idx3_ne_2a_2c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, Preadditive.comp_add, idx3_ne_len, idx3_ne_2b_2c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp only [DoldKan.Γ₀.Obj.Termwise.mapMono_δ₀, ↓reduceDIte,
      Preadditive.comp_add, Preadditive.comp_zsmul, inj_q1b, inj_q2c, idx3_ne_2c_1b, zero_add]
    rw [K_d_2_1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change (2 * ((eqToHom K_X_2).hom x) : ℤ) = (2 : ℤ) • ((eqToHom K_X_2).hom x)
    simp [zsmul_eq_mul]

lemma d1_p2 : M.map (SimplexCategory.δ (1 : Fin 4)).op ≫ p2 = q1b + q1c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, Preadditive.comp_add, idx3_ne_1a_1b, idx3_ne_1a_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_1b_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_1b_1c.symm]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := fun hc => absurd (congrArg SimplexCategory.len hc) (by decide)
    have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (1 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd, Preadditive.comp_add, idx3_ne_len]; rfl

lemma d2_p2 : M.map (SimplexCategory.δ (2 : Fin 4)).op ≫ p2 = q1c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, idx3_ne_1a_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, idx3_ne_1b_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, idx3_ne_len]; rfl

lemma d3_p2 : M.map (SimplexCategory.δ (3 : Fin 4)).op ≫ p2 = q1c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_2 (by decide), idx3_ne_1a_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, idx3_ne_1b_1c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_2, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    have hne : (⦋2⦌ : SimplexCategory) ≠ ⦋1⦌ := fun hc => absurd (congrArg SimplexCategory.len hc) (by decide)
    have hnd : ¬ DoldKan.Isδ₀ (SimplexCategory.δ (2 : Fin 3)) := by rw [DoldKan.Isδ₀.iff]; decide
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_eq_zero K _ hne hnd, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3.symm, idx3_ne_len]; rfl

lemma d0_p3 : M.map (SimplexCategory.δ (0 : Fin 4)).op ≫ p3 = q2a := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_3 (by decide), idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, idx3_ne_2a_2b.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 0)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, idx3_ne_2a_2c.symm]; rfl

lemma d1_p3 : M.map (SimplexCategory.δ (1 : Fin 4)).op ≫ p3 = q2a + q2b := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_2a_2b]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_2a_2b.symm]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, Preadditive.comp_add, idx3_ne_2a_2c.symm, idx3_ne_2b_2c.symm]; rfl

lemma d2_p3 : M.map (SimplexCategory.δ (2 : Fin 4)).op ≫ p3 = q2b + q2c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, Preadditive.comp_add, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, Preadditive.comp_add, idx3_ne_2a_2b, idx3_ne_2a_2c]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_2b_2c]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id, Preadditive.comp_add, idx3_ne_2b_2c.symm]; rfl

lemma d3_p3 : M.map (SimplexCategory.δ (3 : Fin 4)).op ≫ p3 = q2c := by
  apply M3_hom_ext
  · erw [face_proj2_of_fac (const20) (SimplexCategory.δ 1)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx_const20_ne idx2_3 (by decide), idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (𝟙 ⦋1⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, idx3_ne_len]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 0) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_1_ne_3, idx3_ne_2a_2c]; rfl
  · erw [face_proj2_of_fac (SimplexCategory.σ 1) (SimplexCategory.δ 2)]; swap
    · ext i; fin_cases i <;> rfl
    simp [idx2_2_ne_3, idx3_ne_2b_2c]; rfl
  · erw [face_proj2_of_fac (𝟙 ⦋2⦌) (𝟙 ⦋2⦌)]; swap
    · ext i; fin_cases i <;> rfl
    simp [DoldKan.Γ₀.Obj.Termwise.mapMono_id]; rfl

lemma β_alt_sum_eq_zero (x y : M.obj (op ⦋3⦌)) :
    β ((M.map (SimplexCategory.δ (0 : Fin 4)).op).hom x) ((M.map (SimplexCategory.δ (0 : Fin 4)).op).hom y) -
    β ((M.map (SimplexCategory.δ (1 : Fin 4)).op).hom x) ((M.map (SimplexCategory.δ (1 : Fin 4)).op).hom y) +
    β ((M.map (SimplexCategory.δ (2 : Fin 4)).op).hom x) ((M.map (SimplexCategory.δ (2 : Fin 4)).op).hom y) -
    β ((M.map (SimplexCategory.δ (3 : Fin 4)).op).hom x) ((M.map (SimplexCategory.δ (3 : Fin 4)).op).hom y) = 0 := by
  have hp10 : ∀ z, p1.hom ((M.map (SimplexCategory.δ (0 : Fin 4)).op).hom z) = q1a.hom z + 2 * q2b.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d0_p1
    simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply, zsmul_eq_mul] at h
    exact h
  have hp11 : ∀ z, p1.hom ((M.map (SimplexCategory.δ (1 : Fin 4)).op).hom z) = q1a.hom z := fun z =>
    congrArg (fun g => g.hom z) d1_p1
  have hp12 : ∀ z, p1.hom ((M.map (SimplexCategory.δ (2 : Fin 4)).op).hom z) = q1a.hom z + q1b.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d2_p1
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply] at h
    exact h
  have hp13 : ∀ z, p1.hom ((M.map (SimplexCategory.δ (3 : Fin 4)).op).hom z) = q1b.hom z := fun z =>
    congrArg (fun g => g.hom z) d3_p1
  have hp20 : ∀ z, p2.hom ((M.map (SimplexCategory.δ (0 : Fin 4)).op).hom z) = q1b.hom z + 2 * q2c.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d0_p2
    simp only [AddCommGrpCat.hom_add, AddCommGrpCat.hom_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply, zsmul_eq_mul] at h
    exact h
  have hp21 : ∀ z, p2.hom ((M.map (SimplexCategory.δ (1 : Fin 4)).op).hom z) = q1b.hom z + q1c.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d1_p2
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply] at h
    exact h
  have hp22 : ∀ z, p2.hom ((M.map (SimplexCategory.δ (2 : Fin 4)).op).hom z) = q1c.hom z := fun z =>
    congrArg (fun g => g.hom z) d2_p2
  have hp23 : ∀ z, p2.hom ((M.map (SimplexCategory.δ (3 : Fin 4)).op).hom z) = q1c.hom z := fun z =>
    congrArg (fun g => g.hom z) d3_p2
  have hp30 : ∀ z, p3.hom ((M.map (SimplexCategory.δ (0 : Fin 4)).op).hom z) = q2a.hom z := fun z =>
    congrArg (fun g => g.hom z) d0_p3
  have hp31 : ∀ z, p3.hom ((M.map (SimplexCategory.δ (1 : Fin 4)).op).hom z) = q2a.hom z + q2b.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d1_p3
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply] at h
    exact h
  have hp32 : ∀ z, p3.hom ((M.map (SimplexCategory.δ (2 : Fin 4)).op).hom z) = q2b.hom z + q2c.hom z := fun z => by
    have h := congrArg (fun g => g.hom z) d2_p3
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply] at h
    exact h
  have hp33 : ∀ z, p3.hom ((M.map (SimplexCategory.δ (3 : Fin 4)).op).hom z) = q2c.hom z := fun z =>
    congrArg (fun g => g.hom z) d3_p3
  simp only [β, hp10, hp11, hp12, hp13, hp20, hp21, hp22, hp23, hp30, hp31, hp32, hp33]
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast
  linear_combination
    (q1a.hom x * q2c.hom y - q2c.hom x * q1a.hom y +
      q2b.hom x * q2c.hom y - q2c.hom x * q2b.hom y +
      q2b.hom x * q2a.hom y - q2a.hom x * q2b.hom y) * h4

lemma φ_d3_eq_zero (η : kaehlerObj f (op ⦋3⦌)) :
    φ ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f)).d 3 2).hom η) = 0 := by
  rw [alternatingFaceMapComplex_obj_d]
  change φ ((AlternatingFaceMapComplex.objD (kaehlerSimplicial f) 2).hom η) = 0
  unfold AlternatingFaceMapComplex.objD
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow,
    AddCommGrpCat.hom_add, AddCommGrpCat.hom_neg]
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h3pow : ((-1 : ℤ) ^ (3 : ℕ)) = -1 := by decide
  rw [h3val, h3pow]
  simp only [neg_smul, one_zsmul, AddCommGrpCat.hom_neg]
  let _ : Algebra ℤ (SqZero (M.obj (op ⦋3⦌))) := (f.app (op ⦋3⦌)).hom.toAlgebra
  have hη : η ∈ Submodule.span (SqZero (M.obj (op ⦋3⦌)))
      (Set.range (KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  -- Induct on η as a linear combination of r • D s
  have hgen : ∀ (r s : SqZero (M.obj (op ⦋3⦌))),
      φ (kaehlerAddHom f (SimplexCategory.δ (0 : Fin 4)).op (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))) s)) +
      -φ (kaehlerAddHom f (SimplexCategory.δ (1 : Fin 4)).op (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))) s)) +
      φ (kaehlerAddHom f (SimplexCategory.δ (2 : Fin 4)).op (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))) s)) +
      -φ (kaehlerAddHom f (SimplexCategory.δ (3 : Fin 4)).op (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))) s)) = 0 := by
    intro r s
    have hface : ∀ i : Fin 4,
        φ (kaehlerAddHom f (SimplexCategory.δ i).op (r • KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))) s)) =
          β ((M.map (SimplexCategory.δ i).op).hom r.snd) ((M.map (SimplexCategory.δ i).op).hom s.snd) := by
      intro i
      have hk := kaehlerAddHom_smul_D (SimplexCategory.δ i).op r s
      exact (congrArg φ hk).trans (φ_smul_D _ _)
    rw [hface 0, hface 1, hface 2, hface 3]
    simpa [sub_eq_add_neg] using β_alt_sum_eq_zero r.snd s.snd
  have h_all : ∀ (y : KaehlerDifferential ℤ (SqZero (M.obj (op ⦋3⦌)))),
      y ∈ Submodule.span (SqZero (M.obj (op ⦋3⦌)))
        (Set.range (KaehlerDifferential.D ℤ (SqZero (M.obj (op ⦋3⦌))))) →
      ∀ (r : SqZero (M.obj (op ⦋3⦌))),
        φ (kaehlerAddHom f (SimplexCategory.δ (0 : Fin 4)).op (r • y)) +
        -φ (kaehlerAddHom f (SimplexCategory.δ (1 : Fin 4)).op (r • y)) +
        φ (kaehlerAddHom f (SimplexCategory.δ (2 : Fin 4)).op (r • y)) +
        -φ (kaehlerAddHom f (SimplexCategory.δ (3 : Fin 4)).op (r • y)) = 0 := by
    intro y hy
    refine Submodule.span_induction
      (fun z hz r => by rcases hz with ⟨s, rfl⟩; exact hgen r s)
      (fun r => by
        rw [smul_zero]
        have h0 : ∀ i : Fin 4, φ (kaehlerAddHom f (SimplexCategory.δ i).op 0) = 0 := fun i => by
          have hz : kaehlerAddHom f (SimplexCategory.δ i).op 0 = 0 :=
            (kaehlerAddHom f (SimplexCategory.δ i).op).map_zero
          rw [hz]
          exact φ.map_zero
        exact (congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (h0 0) (congrArg Neg.neg (h0 1)))
            (h0 2))
          (congrArg Neg.neg (h0 3))).trans (by simp))
      (fun z₁ z₂ _ _ hz₁ hz₂ r => by
        rw [smul_add]
        have hadd : ∀ i : Fin 4,
            φ (kaehlerAddHom f (SimplexCategory.δ i).op (r • z₁ + r • z₂)) =
            φ (kaehlerAddHom f (SimplexCategory.δ i).op (r • z₁)) +
            φ (kaehlerAddHom f (SimplexCategory.δ i).op (r • z₂)) := fun i => by
          have h1 : kaehlerAddHom f (SimplexCategory.δ i).op (r • z₁ + r • z₂) =
              kaehlerAddHom f (SimplexCategory.δ i).op (r • z₁) +
              kaehlerAddHom f (SimplexCategory.δ i).op (r • z₂) :=
            (kaehlerAddHom f (SimplexCategory.δ i).op).map_add _ _
          rw [h1]
          exact φ.map_add _ _
        rw [hadd 0, hadd 1, hadd 2, hadd 3]
        linear_combination hz₁ r + hz₂ r)
      (fun s z _ hz r => by
        rw [← mul_smul]
        exact hz (r * s)) hy
  let a0 : kaehlerObj f (op ⦋2⦌) := kaehlerAddHom f (SimplexCategory.δ (0 : Fin 4)).op η
  let a1 : kaehlerObj f (op ⦋2⦌) := kaehlerAddHom f (SimplexCategory.δ (1 : Fin 4)).op η
  let a2 : kaehlerObj f (op ⦋2⦌) := kaehlerAddHom f (SimplexCategory.δ (2 : Fin 4)).op η
  let a3 : kaehlerObj f (op ⦋2⦌) := kaehlerAddHom f (SimplexCategory.δ (3 : Fin 4)).op η
  change φ (a0 + -a1 + a2 + -a3) = 0
  rw [map_add, map_add, map_add, map_neg, map_neg]
  let ηk : KaehlerDifferential ℤ (SqZero (M.obj (op ⦋3⦌))) := η
  have hres := h_all ηk hη 1
  have hone : (1 : SqZero (M.obj (op ⦋3⦌))) • ηk = ηk := one_smul _ _
  rw [hone] at hres
  exact hres

end OMA.P_mo_391970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391970.main) := by
  intro hmain
  have hAcyc := hmain OMA.P_mo_391970.A OMA.P_mo_391970.B OMA.P_mo_391970.f OMA.P_mo_391970.f_isQuasiIso
  have hZero2 := hAcyc 2
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at hZero2
  rw [HomologicalComplex.exactAt_iff' _ 3 2 1 (by simp) (by simp)] at hZero2
  rw [ShortComplex.ab_exact_iff] at hZero2
  obtain ⟨η, hη⟩ := hZero2 OMA.P_mo_391970.ω OMA.P_mo_391970.ω_is_cycle
  let η' : kaehlerObj OMA.P_mo_391970.f (op ⦋3⦌) := η
  have h1 : OMA.P_mo_391970.φ
      ((((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
        (kaehlerSimplicial OMA.P_mo_391970.f)).d 3 2).hom η') =
    OMA.P_mo_391970.φ OMA.P_mo_391970.ω := congrArg OMA.P_mo_391970.φ hη
  rw [OMA.P_mo_391970.φ_d3_eq_zero η', OMA.P_mo_391970.φ_ω] at h1
  exact absurd h1 (by decide)
