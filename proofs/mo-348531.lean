import OMAStatements.S_mo_348531

open OMA.S_mo_348531
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_348531

theorem nat_eqToHom {C D : Type*} [Category C] [Category D] {G H : C ⥤ D} (h : G = H)
    {X Y : C} (f : X ⟶ Y) (p : G.obj Y = H.obj Y) (q : G.obj X = H.obj X) :
    G.map f ≫ eqToHom p = eqToHom q ≫ H.map f := by
  subst h
  simp

section Fib

variable {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)] (E : SplitFibration B F)

theorem fun_eq {I J J' K : B} {f₁ : I ⟶ J} {g₁ : J ⟶ K} {f₂ : I ⟶ J'} {g₂ : J' ⟶ K}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) : E.reidx g₁ ⋙ E.reidx f₁ = E.reidx g₂ ⋙ E.reidx f₂ := by
  rw [← E.reidx_comp, ← E.reidx_comp, h]

theorem obj_eq {I J J' K : B} {f₁ : I ⟶ J} {g₁ : J ⟶ K} {f₂ : I ⟶ J'} {g₂ : J' ⟶ K}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) (X : F K) :
    (E.reidx f₁).obj ((E.reidx g₁).obj X) = (E.reidx f₂).obj ((E.reidx g₂).obj X) :=
  Functor.congr_obj (fun_eq E h) X

theorem slide {I J J' K : B} {f₁ : I ⟶ J} {g₁ : J ⟶ K} {f₂ : I ⟶ J'} {g₂ : J' ⟶ K}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) {X Y : F K} (m : X ⟶ Y) :
    (E.reidx f₁).map ((E.reidx g₁).map m) ≫ eqToHom (obj_eq E h Y) =
      eqToHom (obj_eq E h X) ≫ (E.reidx f₂).map ((E.reidx g₂).map m) :=
  nat_eqToHom (fun_eq E h) m _ _

theorem slide_assoc {I J J' K : B} {f₁ : I ⟶ J} {g₁ : J ⟶ K} {f₂ : I ⟶ J'} {g₂ : J' ⟶ K}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) {X Y : F K} (m : X ⟶ Y) {Z : F I}
    (n : (E.reidx f₂).obj ((E.reidx g₂).obj Y) ⟶ Z) :
    (E.reidx f₁).map ((E.reidx g₁).map m) ≫ eqToHom (obj_eq E h Y) ≫ n =
      eqToHom (obj_eq E h X) ≫ (E.reidx f₂).map ((E.reidx g₂).map m) ≫ n := by
  rw [← Category.assoc, slide E h, Category.assoc]

theorem fun_id {I J : B} {f : I ⟶ J} {g : J ⟶ I} (h : f ≫ g = 𝟙 I) :
    E.reidx g ⋙ E.reidx f = 𝟭 (F I) := by
  rw [← E.reidx_comp, h, E.reidx_id]

theorem obj_id {I J : B} {f : I ⟶ J} {g : J ⟶ I} (h : f ≫ g = 𝟙 I) (X : F I) :
    (E.reidx f).obj ((E.reidx g).obj X) = X :=
  Functor.congr_obj (fun_id E h) X

theorem slide_id {I J : B} {f : I ⟶ J} {g : J ⟶ I} (h : f ≫ g = 𝟙 I) {X Y : F I} (m : X ⟶ Y) :
    (E.reidx f).map ((E.reidx g).map m) ≫ eqToHom (obj_id E h Y) = eqToHom (obj_id E h X) ≫ m :=
  nat_eqToHom (fun_id E h) m _ _

theorem slide_id' {I J : B} {f : I ⟶ J} {g : J ⟶ I} (h : f ≫ g = 𝟙 I) {X Y : F I} (m : X ⟶ Y) :
    eqToHom (obj_id E h X).symm ≫ (E.reidx f).map ((E.reidx g).map m) =
      m ≫ eqToHom (obj_id E h Y).symm :=
  (nat_eqToHom (fun_id E h).symm m _ _).symm

theorem obj_comp {I J K : B} (f : I ⟶ J) (g : J ⟶ K) (X : F K) :
    (E.reidx f).obj ((E.reidx g).obj X) = (E.reidx (f ≫ g)).obj X :=
  (Functor.congr_obj (E.reidx_comp f g) X).symm

theorem collapse {I J K : B} (f : I ⟶ J) (g : J ⟶ K) {X Y : F K} (m : X ⟶ Y) :
    (E.reidx f).map ((E.reidx g).map m) =
      eqToHom (obj_comp E f g X) ≫ (E.reidx (f ≫ g)).map m ≫
        eqToHom (obj_comp E f g Y).symm := by
  rw [Functor.congr_hom (E.reidx_comp f g) m]
  simp

theorem id_map {I : B} {X Y : F I} (m : X ⟶ Y) :
    (E.reidx (𝟙 I)).map m = eqToHom (Functor.congr_obj (E.reidx_id I) X) ≫ m ≫
      eqToHom (Functor.congr_obj (E.reidx_id I) Y).symm := by
  simpa using Functor.congr_hom (E.reidx_id I) m

theorem bcMate_hom {P A B' C' : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C'} {k : B' ⟶ C'}
    (sq : f ≫ h = g ≫ k) (X : F A) {W : F B'} (m : (E.reidx k).obj ((E.sigma h).obj X) ⟶ W) :
    (E.adj g).homEquiv _ _ (bcMateApp E.reidx E.reidx_comp E.sigma E.adj sq X ≫ m) =
      (E.reidx f).map ((E.adj h).unit.app X) ≫ eqToHom (obj_eq E sq _) ≫ (E.reidx g).map m := by
  unfold bcMateApp
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc]

theorem bc_hom {P A B' C' : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C'} {k : B' ⟶ C'}
    (sq : f ≫ h = g ≫ k) (X : F A) :
    (E.adj g).homEquiv _ _ (bcMateApp E.reidx E.reidx_comp E.sigma E.adj sq X) =
      (E.reidx f).map ((E.adj h).unit.app X) ≫ eqToHom (obj_eq E sq _) := by
  unfold bcMateApp
  exact Equiv.apply_symm_apply _ _

end Fib

section Int

variable {B : Type} [Category B] [HasPullbacks B] {F : B → Type} [∀ I, Category (F I)]
  (E : SplitFibration B F) (C : InternalCat B)


noncomputable def bc1 (X : F C.C₀) :
    (E.sigma (pullback.snd C.d₁ C.d₀)).obj
        ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X)) ⟶
      (E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) :=
  bcMateApp E.reidx E.reidx_comp E.sigma E.adj (IsPullback.of_hasPullback C.d₁ C.d₀).w
    ((E.reidx C.d₀).obj X)

instance bc1_iso (X : F C.C₀) : IsIso (bc1 E C X) :=
  E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) _

noncomputable def bc2 (X : F C.C₀) :
    (E.sigma (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).obj
        ((E.reidx (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).obj
          ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))) ⟶
      (E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.sigma (pullback.snd C.d₁ C.d₀)).obj
          ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))) :=
  bcMateApp E.reidx E.reidx_comp E.sigma E.adj
    (IsPullback.of_hasPullback (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)).w
    ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))

instance bc2_iso (X : F C.C₀) : IsIso (bc2 E C X) :=
  E.bc (IsPullback.of_hasPullback (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) _

noncomputable def Psi {X W : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ W) :
    (E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X) ⟶
      (E.reidx (pullback.snd C.d₁ C.d₀)).obj ((E.reidx C.d₁).obj W) :=
  (E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _
    (bc1 E C X ≫ (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) W g)

theorem Psi_eq {X W : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ W) :
    Psi E C g = (E.reidx (pullback.fst C.d₁ C.d₀)).map
        ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
      eqToHom (obj_eq E (pullback.condition (f := C.d₁) (g := C.d₀)) _) ≫
      (E.reidx (pullback.snd C.d₁ C.d₀)).map
        ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) W g) :=
  bcMate_hom E _ _ _

theorem Psi_inj {X W : F C.C₀} {g g' : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ W}
    (h : Psi E C g = Psi E C g') : g = g' := by
  unfold Psi at h
  exact ((E.adj C.d₁).homEquiv _ _).injective
    ((cancel_epi (bc1 E C X)).1 (((E.adj _).homEquiv _ _).injective h))

theorem Psi_comp {X W W' : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ W) (h : W ⟶ W') :
    Psi E C (g ≫ h) = Psi E C g ≫
      (E.reidx (pullback.snd C.d₁ C.d₀)).map ((E.reidx C.d₁).map h) := by
  unfold Psi
  rw [(E.adj C.d₁).homEquiv_naturality_right, ← Category.assoc,
    (E.adj (pullback.snd C.d₁ C.d₀)).homEquiv_naturality_right]

noncomputable def beta (X : F C.C₀) :
    (E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X) ⟶
      (E.reidx (pullback.snd C.d₁ C.d₀)).obj ((E.reidx C.d₁).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) :=
  eqToHom (obj_eq E C.comp_d₀.symm X) ≫
    (E.reidx C.comp).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
    eqToHom (obj_eq E C.comp_d₁ _)

noncomputable def alpha (X : F C.C₀) :
    (E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) ⟶ (E.reidx C.d₁).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) :=
  inv (bc1 E C X) ≫ ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).symm (beta E C X)

noncomputable def mu (X : F C.C₀) : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ (E.sigma C.d₁).obj ((E.reidx C.d₀).obj X) :=
  ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))).symm
    (alpha E C X)

noncomputable def eta (X : F C.C₀) : X ⟶ (E.sigma C.d₁).obj ((E.reidx C.d₀).obj X) :=
  eqToHom (obj_id E C.idM_d₀ X).symm ≫
    (E.reidx C.idM).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
    eqToHom (obj_id E C.idM_d₁ _)

theorem Phi_mu (X : F C.C₀) :
    (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) (mu E C X) =
      alpha E C X :=
  Equiv.apply_symm_apply _ _

theorem Psi_mu (X : F C.C₀) : Psi E C (mu E C X) = beta E C X := by
  unfold Psi
  rw [Phi_mu, alpha, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

theorem key (X : F C.C₀) :
    (E.reidx (pullback.fst C.d₁ C.d₀)).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
      eqToHom (obj_eq E (pullback.condition (f := C.d₁) (g := C.d₀)) _) ≫
      (E.reidx (pullback.snd C.d₁ C.d₀)).map (alpha E C X) = beta E C X := by
  rw [← Psi_mu, Psi_eq, Phi_mu]

theorem Phi_T {X Y : F C.C₀} (f : X ⟶ Y) :
    (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj Y)) ((E.sigma C.d₁).map ((E.reidx C.d₀).map f)) =
      (E.reidx C.d₀).map f ≫ (E.adj C.d₁).unit.app ((E.reidx C.d₀).obj Y) := by
  rw [Adjunction.homEquiv_unit]
  exact (E.adj C.d₁).unit_naturality _

theorem Phi_Tcomp {X Y W : F C.C₀} (f : X ⟶ Y) (h : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj Y) ⟶ W) :
    (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) W ((E.sigma C.d₁).map ((E.reidx C.d₀).map f) ≫ h) =
      (E.reidx C.d₀).map f ≫ (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj Y) W h :=
  (E.adj C.d₁).homEquiv_naturality_left _ _

theorem Psi_Tmap_comp {X Y W : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj X) ⟶ Y) (h : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj Y) ⟶ W) :
    Psi E C ((E.sigma C.d₁).map ((E.reidx C.d₀).map g) ≫ h) =
      (E.reidx (pullback.fst C.d₁ C.d₀)).map ((E.adj C.d₁).homEquiv _ _ g) ≫
      eqToHom (obj_eq E (pullback.condition (f := C.d₁) (g := C.d₀)) _) ≫
      (E.reidx (pullback.snd C.d₁ C.d₀)).map ((E.adj C.d₁).homEquiv _ _ h) := by
  rw [Psi_eq, Phi_Tcomp, Functor.map_comp,
    ← slide_assoc E (pullback.condition (f := C.d₁) (g := C.d₀)), ← Functor.map_comp_assoc]
  simp only [Adjunction.homEquiv_unit]

theorem Psi_mu_comp {X W : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj X) ⟶ W) :
    Psi E C (mu E C X ≫ g) = eqToHom (obj_eq E C.comp_d₀.symm _) ≫
      (E.reidx C.comp).map ((E.adj C.d₁).homEquiv _ _ g) ≫ eqToHom (obj_eq E C.comp_d₁ _) := by
  rw [Psi_comp, Psi_mu, beta, Category.assoc, Category.assoc, ← slide E C.comp_d₁ g,
    ← Functor.map_comp_assoc]
  simp only [Adjunction.homEquiv_unit]

theorem eta_comp {X W : F C.C₀} (g : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj X) ⟶ W) :
    eta E C X ≫ g = eqToHom (obj_id E C.idM_d₀ X).symm ≫
      (E.reidx C.idM).map ((E.adj C.d₁).homEquiv _ _ g) ≫ eqToHom (obj_id E C.idM_d₁ W) := by
  rw [eta, Category.assoc, Category.assoc, ← slide_id E C.idM_d₁ g, ← Functor.map_comp_assoc]
  simp only [Adjunction.homEquiv_unit]

theorem eta_nat {X Y : F C.C₀} (f : X ⟶ Y) : f ≫ eta E C Y = eta E C X ≫ (E.sigma C.d₁).map ((E.reidx C.d₀).map f) := by
  rw [eta_comp, Phi_T, eta, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (slide_id' E C.idM_d₀ f)]

theorem mu_nat {X Y : F C.C₀} (f : X ⟶ Y) :
    (E.sigma C.d₁).map ((E.reidx C.d₀).map ((E.sigma C.d₁).map ((E.reidx C.d₀).map f))) ≫ mu E C Y = mu E C X ≫ (E.sigma C.d₁).map ((E.reidx C.d₀).map f) := by
  apply Psi_inj E C
  rw [Psi_Tmap_comp, Psi_mu_comp, Phi_T, Phi_mu, Functor.map_comp, Functor.map_comp,
    Category.assoc, key, beta, reassoc_of% (slide E C.comp_d₀.symm f)]
  simp only [Category.assoc]

theorem key_at {Q : B} (x : Q ⟶ pullback C.d₁ C.d₀) (a b c : Q ⟶ C.C₁)
    (ha : x ≫ pullback.fst C.d₁ C.d₀ = a) (hb : x ≫ pullback.snd C.d₁ C.d₀ = b)
    (hc : x ≫ C.comp = c) (X : F C.C₀) :
    (E.reidx a).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
      eqToHom (obj_eq E (show a ≫ C.d₁ = b ≫ C.d₀ by
        rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]) _) ≫
      (E.reidx b).map (alpha E C X) =
    eqToHom (obj_eq E (show a ≫ C.d₀ = c ≫ C.d₀ by
        rw [← ha, ← hc, Category.assoc, Category.assoc, C.comp_d₀]) _) ≫
      (E.reidx c).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
      eqToHom (obj_eq E (show c ≫ C.d₁ = b ≫ C.d₁ by
        rw [← hb, ← hc, Category.assoc, Category.assoc, C.comp_d₁]) _) := by
  subst ha hb hc
  have k := congrArg (fun m => (E.reidx x).map m) (key E C X)
  simp only [beta, Functor.map_comp, eqToHom_map, collapse E x, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc] at k
  rw [← cancel_epi (eqToHom (obj_comp E x (pullback.fst C.d₁ C.d₀) ((E.reidx C.d₀).obj X))),
    ← cancel_mono (eqToHom (obj_comp E x (pullback.snd C.d₁ C.d₀)
      ((E.reidx C.d₁).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)))).symm)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact k


theorem G_formula (X : F C.C₀) {W : F (pullback C.d₁ C.d₀)}
    (m : (E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))) ⟶ W) :
    (E.adj (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).homEquiv _ _
        (bc2 E C X ≫ (E.reidx (pullback.fst C.d₁ C.d₀)).map (bc1 E C X) ≫ m) =
      (E.reidx (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).map ((E.reidx (pullback.fst C.d₁ C.d₀)).map
        ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X))) ≫
      eqToHom ((congrArg (E.reidx (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).obj
          (obj_eq E (pullback.condition (f := C.d₁) (g := C.d₀)) _)).trans
        (obj_eq E (pullback.condition (f := pullback.snd C.d₁ C.d₀)
          (g := pullback.fst C.d₁ C.d₀)) _)) ≫
      (E.reidx (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).map m := by
  unfold bc2
  rw [bcMate_hom, Functor.map_comp, ← slide_assoc E (pullback.condition
      (f := pullback.snd C.d₁ C.d₀) (g := pullback.fst C.d₁ C.d₀)) (bc1 E C X),
    ← Functor.map_comp_assoc]
  have hb := bc_hom E (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X)
  rw [Adjunction.homEquiv_unit] at hb
  unfold bc1
  rw [hb, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

theorem CL (X : F C.C₀) :
    eqToHom (obj_eq E C.comp_d₀.symm _) ≫ (E.reidx C.comp).map (alpha E C X) ≫
      eqToHom (obj_eq E C.comp_d₁ _) =
    (E.reidx (pullback.fst C.d₁ C.d₀)).map (alpha E C X) ≫
      eqToHom (obj_eq E (pullback.condition (f := C.d₁) (g := C.d₀)) _) ≫
      (E.reidx (pullback.snd C.d₁ C.d₀)).map (alpha E C X) := by
  obtain ⟨l, r, hl0, hl1, hr0, hr1, hlr⟩ : ∃ l r : pullback (pullback.snd C.d₁ C.d₀)
      (pullback.fst C.d₁ C.d₀) ⟶ pullback C.d₁ C.d₀,
      l ≫ pullback.fst C.d₁ C.d₀ = (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) ≫ pullback.fst C.d₁ C.d₀ ∧
      l ≫ pullback.snd C.d₁ C.d₀ = (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) ≫ C.comp ∧
      r ≫ pullback.fst C.d₁ C.d₀ = (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) ≫ C.comp ∧
      r ≫ pullback.snd C.d₁ C.d₀ = (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) ≫ pullback.snd C.d₁ C.d₀ ∧
      r ≫ C.comp = l ≫ C.comp :=
    ⟨_, _, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _, C.assoc⟩
  rw [← cancel_epi ((E.reidx (pullback.fst C.d₁ C.d₀)).map (bc1 E C X)),
    ← cancel_epi (bc2 E C X)]
  apply ((E.adj (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀))).homEquiv _ _).injective
  rw [G_formula, G_formula]
  simp only [Functor.map_comp, eqToHom_map, collapse E (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)), collapse E (pullback.snd (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)),
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [reassoc_of% (key_at E C (pullback.fst (pullback.snd C.d₁ C.d₀) (pullback.fst C.d₁ C.d₀)) _ _ _ rfl pullback.condition rfl X)]
  simp only [eqToHom_trans, eqToHom_trans_assoc]
  rw [reassoc_of% (key_at E C r _ _ _ hr0 hr1 hlr X)]
  rw [reassoc_of% (key_at E C l _ _ _ hl0 hl1 rfl X)]
  simp only [eqToHom_trans, eqToHom_trans_assoc]

theorem left_unit_law (X : F C.C₀) :
    eta E C ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) ≫ mu E C X = 𝟙 _ := by
  rw [eta_comp, Phi_mu]
  apply ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_id, Category.comp_id, Functor.map_comp,
    eqToHom_map, collapse E C.d₁ C.idM, Category.assoc, eqToHom_trans_assoc]
  have k := key_at E C _ (𝟙 _) (C.d₁ ≫ C.idM) (𝟙 _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) C.right_unit X
  simp only [id_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at k
  have k' := (cancel_epi _).1 k
  rw [reassoc_of% k']
  simp

theorem right_unit_law (X : F C.C₀) :
    (E.sigma C.d₁).map ((E.reidx C.d₀).map (eta E C X)) ≫ mu E C X = 𝟙 _ := by
  apply ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X))).injective
  rw [Phi_Tcomp, Phi_mu]
  simp only [Adjunction.homEquiv_unit, Functor.map_id, Category.comp_id, eta, Functor.map_comp,
    eqToHom_map, collapse E C.d₀ C.idM, Category.assoc, eqToHom_trans_assoc]
  have k := key_at E C _ (C.d₀ ≫ C.idM) (𝟙 _) (𝟙 _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) C.left_unit X
  simp only [id_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at k
  simp only [← Category.assoc] at k
  rw [comp_eqToHom_iff] at k
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at k
  rw [k]
  simp

theorem assoc_law (X : F C.C₀) :
    (E.sigma C.d₁).map ((E.reidx C.d₀).map (mu E C X)) ≫ mu E C X =
      mu E C ((E.sigma C.d₁).obj ((E.reidx C.d₀).obj X)) ≫ mu E C X := by
  apply Psi_inj E C
  rw [Psi_Tmap_comp, Psi_mu_comp, Phi_mu]
  exact (CL E C X).symm

noncomputable def monadT : Monad (F C.C₀) where
  toFunctor := E.reidx C.d₀ ⋙ E.sigma C.d₁
  η := { app := eta E C, naturality := fun _ _ f => eta_nat E C f }
  μ := { app := mu E C, naturality := fun _ _ f => mu_nat E C f }
  assoc := assoc_law E C
  left_unit := left_unit_law E C
  right_unit := right_unit_law E C

noncomputable def toAlg (D : InternalDiagram C E) : Monad.Algebra (monadT E C) where
  A := D.obj
  a := ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj D.obj) D.obj).symm D.act
  unit := by
    change eta E C D.obj ≫ _ = _
    rw [eta_comp, Equiv.apply_symm_apply]
    exact D.unit_law
  assoc := by
    change mu E C D.obj ≫ _ = (E.sigma C.d₁).map ((E.reidx C.d₀).map _) ≫ _
    apply Psi_inj E C
    rw [Psi_mu_comp, Psi_Tmap_comp]
    simp only [Equiv.apply_symm_apply]
    exact D.comp_law

noncomputable def toAlgF : InternalDiagram C E ⥤ Monad.Algebra (monadT E C) where
  obj := toAlg E C
  map {D₁ D₂} f :=
    { f := InternalNatTrans.hom f
      h := by
        apply ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj D₁.obj) D₂.obj).injective
        change (E.adj C.d₁).homEquiv _ _ ((E.sigma C.d₁).map
            ((E.reidx C.d₀).map (InternalNatTrans.hom f)) ≫
            ((E.adj C.d₁).homEquiv _ _).symm D₂.act) =
          (E.adj C.d₁).homEquiv _ _ (((E.adj C.d₁).homEquiv _ _).symm D₁.act ≫
            InternalNatTrans.hom f)
        rw [Phi_Tcomp, Adjunction.homEquiv_naturality_right]
        simp only [Equiv.apply_symm_apply]
        exact (InternalNatTrans.naturality f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toAlgF_faithful : (toAlgF E C).Faithful := by
  constructor
  intro D₁ D₂ a b h
  have h' : InternalNatTrans.hom a = InternalNatTrans.hom b := congrArg Monad.Algebra.Hom.f h
  rcases a with ⟨ha, na⟩
  rcases b with ⟨hb, nb⟩
  change ha = hb at h'
  subst h'
  rfl

theorem nat_of_alg {X Y : F C.C₀} (actX : (E.reidx C.d₀).obj X ⟶ (E.reidx C.d₁).obj X)
    (actY : (E.reidx C.d₀).obj Y ⟶ (E.reidx C.d₁).obj Y) (g : X ⟶ Y)
    (h : (E.sigma C.d₁).map ((E.reidx C.d₀).map g) ≫
        ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj Y) Y).symm actY =
      ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) X).symm actX ≫ g) :
    actX ≫ (E.reidx C.d₁).map g = (E.reidx C.d₀).map g ≫ actY := by
  have h' := congrArg ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) Y) h
  rw [Phi_Tcomp, Adjunction.homEquiv_naturality_right] at h'
  simp only [Equiv.apply_symm_apply] at h'
  exact h'.symm

theorem toAlgF_full : (toAlgF E C).Full := by
  constructor
  intro D₁ D₂ f
  refine ⟨(InternalNatTrans.mk (Monad.Algebra.Hom.f f) ?_ : InternalNatTrans D₁ D₂), rfl⟩
  exact nat_of_alg E C D₁.act D₂.act (Monad.Algebra.Hom.f f) (Monad.Algebra.Hom.h f)

noncomputable def ofAlg (A : Monad.Algebra (monadT E C)) : InternalDiagram C E where
  obj := A.A
  act := (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A A.a
  unit_law := by
    have h := A.unit
    change eta E C A.A ≫ A.a = _ at h
    erw [eta_comp] at h
    exact h
  comp_law := by
    have h : mu E C A.A ≫ A.a = (E.sigma C.d₁).map ((E.reidx C.d₀).map A.a) ≫ A.a := A.assoc
    have h2 := congrArg (Psi E C) h
    erw [Psi_mu_comp, Psi_Tmap_comp] at h2
    exact h2

theorem toAlgF_ess : (toAlgF E C).EssSurj := by
  constructor
  intro A
  refine ⟨ofAlg E C A, ⟨Monad.Algebra.isoMk (Iso.refl _) ?_⟩⟩
  change (E.sigma C.d₁).map ((E.reidx C.d₀).map (𝟙 A.A)) ≫ A.a =
    ((E.adj C.d₁).homEquiv _ _).symm ((E.adj C.d₁).homEquiv _ _ A.a) ≫ 𝟙 A.A
  simp
  exact (Category.id_comp _).trans (Equiv.symm_apply_apply _ _).symm

end Int

end OMA.P_mo_348531

theorem OMA.solution : type_of% @OMA.S_mo_348531.main := by
  intro B _ _ F _ C E
  refine ⟨OMA.P_mo_348531.monadT E C, rfl, ?_, ?_, ?_⟩
  · intro X
    rfl
  · intro X
    show OMA.P_mo_348531.bc1 E C X ≫ (E.adj C.d₁).homEquiv _ _
        (eqToHom rfl ≫ OMA.P_mo_348531.mu E C X ≫ eqToHom rfl) =
      ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).symm (OMA.P_mo_348531.beta E C X)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, OMA.P_mo_348531.Phi_mu,
      OMA.P_mo_348531.alpha, IsIso.hom_inv_id_assoc]
  · haveI := OMA.P_mo_348531.toAlgF_faithful E C
    have := OMA.P_mo_348531.toAlgF_full E C
    have := OMA.P_mo_348531.toAlgF_ess E C
    have : (OMA.P_mo_348531.toAlgF E C).IsEquivalence := {}
    exact ⟨(OMA.P_mo_348531.toAlgF E C).asEquivalence, rfl⟩
