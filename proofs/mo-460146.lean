import OMAStatements.S_mo_460146
import Mathlib.Tactic

open OMA.S_mo_460146

namespace OMA.P_mo_460146

variable {C : SmallCat}

theorem pext {X Y : PSh C} {f g : PShHom X Y}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  cases f
  cases g
  congr
  funext c x
  exact h c x

theorem cext {X Y : CoPSh C} {f g : CoPShHom X Y}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  cases f
  cases g
  congr
  funext c x
  exact h c x

def cy {X : CoPSh C} {c : C.Obj} (x : X.obj c) : CoPShHom (coyoneda C c) X where
  app := fun _ f => X.map f x
  naturality := fun f g => (X.map_comp g f x).symm

theorem cy_rec {X : CoPSh C} {c : C.Obj} (u : CoPShHom (coyoneda C c) X) :
    cy (u.app c (C.id c)) = u := by
  apply cext
  intro d f
  change X.map f (u.app c (C.id c)) = u.app d f
  erw [u.naturality f (C.id c)]
  change u.app d (C.comp (C.id c) f) = u.app d f
  erw [C.id_comp]

theorem cy_eval {X : CoPSh C} {c : C.Obj} (x : X.obj c) :
    (cy x).app c (C.id c) = x := X.map_id c x

theorem adjext {A B : PShCoPShAdj C} {f g : AdjHom A B}
    (h : f.alpha = g.alpha) : f = g := by
  have hb : f.beta = g.beta := by
    funext D
    let X := A.Spec D
    let k := (A.homEquiv X D).symm (pshId X)
    have hf := f.mate X D k
    have hg := g.mate X D k
    rw [Equiv.apply_symm_apply] at hf hg
    rw [h, hg] at hf
    exact hf.symm
  cases f
  cases g
  congr

def mkAdj {A B : PShCoPShAdj C}
    (a : ∀ X, CoPShHom (A.O X) (B.O X))
    (an : ∀ {X Y} (u : PShHom X Y),
      coPShComp (A.O_map u) (a X) = coPShComp (a Y) (B.O_map u)) :
    AdjHom A B := by
  let b : ∀ D, PShHom (A.Spec D) (B.Spec D) := fun D =>
    B.homEquiv _ D (coPShComp ((A.homEquiv (A.Spec D) D).symm (pshId _)) (a _))
  have mate : ∀ X D (f : CoPShHom D (A.O X)),
      B.homEquiv X D (coPShComp f (a X)) = pshComp (A.homEquiv X D f) (b D) := by
    intro X D f
    let k := (A.homEquiv (A.Spec D) D).symm (pshId _)
    let u := A.homEquiv X D f
    have hk : coPShComp k (A.O_map u) = f := by
      apply (A.homEquiv X D).injective
      rw [A.homEquiv_nat_left]
      change pshComp u (A.homEquiv (A.Spec D) D k) = u
      rw [Equiv.apply_symm_apply]
      rfl
    calc
      _ = B.homEquiv X D (coPShComp k (coPShComp (A.O_map u) (a X))) := by rw [← hk]; rfl
      _ = B.homEquiv X D (coPShComp k (coPShComp (a _) (B.O_map u))) := by rw [an]
      _ = _ := B.homEquiv_nat_left D u (coPShComp k (a _))
  refine { alpha := a, alpha_nat := an, beta := b, mate := mate, beta_nat := ?_ }
  intro D E v
  let k := (A.homEquiv (A.Spec E) E).symm (pshId _)
  have h := mate (A.Spec E) D (coPShComp v k)
  rw [A.homEquiv_nat_right, Equiv.apply_symm_apply] at h
  have h' := B.homEquiv_nat_right (A.Spec E) v (coPShComp k (a _))
  exact h.symm.trans h'

def atEquiv (A : PShCoPShAdj C) (X : PSh C) (c : C.Obj)
    (v : PShHom X (A.Spec (coyoneda C c))) : (A.O X).obj c :=
  ((A.homEquiv X (coyoneda C c)).symm v).app c (C.id c)

theorem atEquiv_cy (A : PShCoPShAdj C) (X : PSh C) (c : C.Obj)
    (v : PShHom X (A.Spec (coyoneda C c))) :
    cy (atEquiv A X c v) = (A.homEquiv X (coyoneda C c)).symm v := cy_rec _

def aa {A : PShCoPShAdj C} (θ : YonedaComp A) (X : PSh C) :
    CoPShHom ((isbellAdj C).O X) (A.O X) where
  app := fun c u => atEquiv A X c (pshComp u (θ.app c))
  naturality := by
    intro c d f u
    let v := pshComp u (θ.app c)
    let k := (A.homEquiv X (coyoneda C c)).symm v
    have h : coPShComp (coyonedaMap C f) k =
        (A.homEquiv X (coyoneda C d)).symm (pshComp (pshComp u (yonedaMap C f)) (θ.app d)) := by
      apply (A.homEquiv X (coyoneda C d)).injective
      rw [A.homEquiv_nat_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change pshComp u (pshComp (θ.app c) (A.Spec_map (coyonedaMap C f))) =
        pshComp u (pshComp (yonedaMap C f) (θ.app d))
      rw [θ.naturality]
    change (A.O X).map f (k.app c (C.id c)) = _
    erw [k.naturality f (C.id c)]
    change k.app d (C.comp (C.id c) f) = _
    erw [C.id_comp]
    have hh := congrArg (fun t => t.app d (C.id d)) h
    change k.app d (C.comp f (C.id d)) = _ at hh
    rw [C.comp_id] at hh
    exact hh

theorem aa_nat {A : PShCoPShAdj C} (θ : YonedaComp A) {X Y : PSh C} (u : PShHom X Y) :
    coPShComp ((isbellAdj C).O_map u) (aa θ X) = coPShComp (aa θ Y) (A.O_map u) := by
  apply cext
  intro c v
  let k := (A.homEquiv Y (coyoneda C c)).symm (pshComp v (θ.app c))
  have h : coPShComp k (A.O_map u) =
      (A.homEquiv X (coyoneda C c)).symm (pshComp (pshComp u v) (θ.app c)) := by
    apply (A.homEquiv X (coyoneda C c)).injective
    rw [A.homEquiv_nat_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  exact (congrArg (fun t => t.app c (C.id c)) h).symm

def cell {A : PShCoPShAdj C} (θ : YonedaComp A) : AdjHom (isbellAdj C) A :=
  mkAdj (aa θ) (aa_nat θ)

theorem point {A : PShCoPShAdj C} (θ : YonedaComp A) (c : C.Obj) :
    pshComp ((isbellUnit C).app c) ((cell θ).beta (coyoneda C c)) = θ.app c := by
  let X := yoneda C c
  let k := cy (X := (isbellAdj C).O X) (c := c) (pshId X)
  have hk : (isbellAdj C).homEquiv X (coyoneda C c) k = (isbellUnit C).app c := rfl
  have ha : coPShComp k ((cell θ).alpha X) = (A.homEquiv X (coyoneda C c)).symm (θ.app c) := by
    rw [← cy_rec (coPShComp k ((cell θ).alpha X))]
    change cy ((aa θ X).app c (k.app c (C.id c))) = _
    erw [cy_eval]
    exact atEquiv_cy A X c (θ.app c)
  have h := (cell θ).mate X (coyoneda C c) k
  rw [hk, ha, Equiv.apply_symm_apply] at h
  exact h.symm

theorem cell_unique {A : PShCoPShAdj C} {θ : YonedaComp A} (f : AdjHom (isbellAdj C) A)
    (hf : ∀ c, pshComp ((isbellUnit C).app c) (f.beta (coyoneda C c)) = θ.app c) :
    f = cell θ := by
  apply adjext
  funext X
  apply cext
  intro c u
  let k := cy (X := (isbellAdj C).O X) u
  have hk : (isbellAdj C).homEquiv X (coyoneda C c) k = pshComp u ((isbellUnit C).app c) := rfl
  have h := f.mate X (coyoneda C c) k
  rw [hk] at h
  change A.homEquiv X (coyoneda C c) (coPShComp k (f.alpha X)) =
    pshComp u (pshComp ((isbellUnit C).app c) (f.beta (coyoneda C c))) at h
  rw [hf] at h
  have hh := congrArg (A.homEquiv X (coyoneda C c)).symm h
  rw [Equiv.symm_apply_apply] at hh
  have he := congrArg (fun t => t.app c (C.id c)) hh
  change (f.alpha X).app c (k.app c (C.id c)) = (aa θ X).app c u at he
  rw [cy_eval] at he
  exact he

def profPoint {A : PShCoPShAdj C} (p : ProfHom (homProf C) (adjProf A)) : YonedaComp A where
  app := fun c => {app := fun d h => p.app d c h, naturality := p.nat_left}
  naturality := by
    intro c d f
    apply pext
    intro e h
    exact p.nat_right f h

theorem prof_eq {A : PShCoPShAdj C} {p q : ProfHom (homProf C) (adjProf A)}
    (h : ∀ d c x, p.app d c x = q.app d c x) : p = q := by
  cases p
  cases q
  congr
  funext d c x
  exact h d c x

theorem bij_aa {A : PShCoPShAdj C} (θ : YonedaIso A) (X : PSh C) (c : C.Obj) :
    Function.Bijective ((aa θ.to X).app c) := by
  let e : PShHom X (yoneda C c) ≃ (A.O X).obj c :=
    { toFun := (aa θ.to X).app c
      invFun := fun x => pshComp (A.homEquiv X (coyoneda C c) (cy x)) (θ.inv c)
      left_inv := by
        intro u
        change pshComp (A.homEquiv X (coyoneda C c) (cy (atEquiv A X c (pshComp u (θ.to.app c))))) (θ.inv c) = u
        rw [atEquiv_cy, Equiv.apply_symm_apply]
        change pshComp u (pshComp (θ.to.app c) (θ.inv c)) = u
        rw [θ.left_inv]
        rfl
      right_inv := by
        intro x
        change atEquiv A X c (pshComp (A.homEquiv X (coyoneda C c) (cy x)) (pshComp (θ.inv c) (θ.to.app c))) = x
        rw [θ.right_inv]
        unfold atEquiv
        change ((A.homEquiv X (coyoneda C c)).symm (A.homEquiv X (coyoneda C c) (cy x))).app c (C.id c) = x
        rw [Equiv.symm_apply_apply, cy_eval] }
  exact e.bijective

noncomputable def inverseA {A : PShCoPShAdj C} (θ : YonedaIso A) (X : PSh C) :
    CoPShHom (A.O X) ((isbellAdj C).O X) where
  app := fun c => (Equiv.ofBijective _ (bij_aa θ X c)).symm
  naturality := by
    intro c d f x
    apply (bij_aa θ X d).1
    have h := (aa θ.to X).naturality f ((Equiv.ofBijective _ (bij_aa θ X c)).symm x)
    rw [← h]
    exact congrArg ((A.O X).map f) (Equiv.apply_symm_apply (Equiv.ofBijective _ (bij_aa θ X c)) x) |>.trans
      (Equiv.apply_symm_apply (Equiv.ofBijective _ (bij_aa θ X d)) ((A.O X).map f x)).symm

theorem inverse_nat {A : PShCoPShAdj C} (θ : YonedaIso A) {X Y : PSh C} (u : PShHom X Y) :
    coPShComp (A.O_map u) (inverseA θ X) = coPShComp (inverseA θ Y) ((isbellAdj C).O_map u) := by
  apply cext
  intro c x
  apply (bij_aa θ X c).1
  change (aa θ.to X).app c ((Equiv.ofBijective _ (bij_aa θ X c)).symm ((A.O_map u).app c x)) =
    (aa θ.to X).app c (((isbellAdj C).O_map u).app c ((Equiv.ofBijective _ (bij_aa θ Y c)).symm x))
  have hx : (aa θ.to X).app c ((Equiv.ofBijective _ (bij_aa θ X c)).symm ((A.O_map u).app c x)) = (A.O_map u).app c x :=
    Equiv.apply_symm_apply (Equiv.ofBijective _ (bij_aa θ X c)) _
  rw [hx]
  have h := congrArg (fun t => t.app c ((Equiv.ofBijective _ (bij_aa θ Y c)).symm x)) (aa_nat θ.to u)
  change _ = (A.O_map u).app c ((aa θ.to Y).app c ((Equiv.ofBijective _ (bij_aa θ Y c)).symm x)) at h
  have hy : (aa θ.to Y).app c ((Equiv.ofBijective _ (bij_aa θ Y c)).symm x) = x :=
    Equiv.apply_symm_apply (Equiv.ofBijective _ (bij_aa θ Y c)) x
  rw [hy] at h
  exact h.symm

theorem beta_inv {A B : PShCoPShAdj C} (f : AdjHom A B) (g : AdjHom B A)
    (h : ∀ X, coPShComp (f.alpha X) (g.alpha X) = coPShId (A.O X)) (D : CoPSh C) :
    pshComp (f.beta D) (g.beta D) = pshId (A.Spec D) := by
  let X := A.Spec D
  let k := (A.homEquiv X D).symm (pshId X)
  have hf := f.mate X D k
  have hg := g.mate X D (coPShComp k (f.alpha X))
  change A.homEquiv X D (coPShComp k (coPShComp (f.alpha X) (g.alpha X))) = _ at hg
  rw [h X] at hg
  change A.homEquiv X D k = _ at hg
  rw [hf, Equiv.apply_symm_apply] at hg
  exact hg.symm

noncomputable def makeIso {A : PShCoPShAdj C} (θ : YonedaIso A) : AdjIso (isbellAdj C) A := by
  let f := cell θ.to
  let g := mkAdj (inverseA θ) (inverse_nat θ)
  have hl : ∀ X, coPShComp (f.alpha X) (g.alpha X) = coPShId ((isbellAdj C).O X) := by
    intro X
    apply cext
    intro c u
    exact Equiv.symm_apply_apply (Equiv.ofBijective _ (bij_aa θ X c)) u
  have hr : ∀ X, coPShComp (g.alpha X) (f.alpha X) = coPShId (A.O X) := by
    intro X
    apply cext
    intro c x
    exact Equiv.apply_symm_apply (Equiv.ofBijective _ (bij_aa θ X c)) x
  exact ⟨f, g, hl, hr, beta_inv f g hl, beta_inv g f hr⟩

theorem iso_unique {A B : PShCoPShAdj C} {f g : AdjIso A B} (h : f.to = g.to) : f = g := by
  have hi : f.inv = g.inv := by
    apply adjext
    funext X
    apply cext
    intro c x
    have hr := congrArg (fun t => t.app c x) (f.alpha_right_inv X)
    have hl := congrArg (fun t => t.app c (f.inv.alpha X |>.app c x)) (g.alpha_left_inv X)
    change (f.to.alpha X).app c ((f.inv.alpha X).app c x) = x at hr
    change (g.inv.alpha X).app c ((g.to.alpha X).app c ((f.inv.alpha X).app c x)) = _ at hl
    rw [← h, hr] at hl
    exact hl.symm
  cases f
  cases g
  congr

end OMA.P_mo_460146

open OMA.P_mo_460146

theorem OMA.solution : type_of% @OMA.S_mo_460146.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C A θ
    exact ⟨cell θ, point θ, cell_unique⟩
  · intro C A p
    refine ⟨cell (profPoint p), ?_, ?_⟩
    · apply prof_eq
      intro d c x
      exact congrArg (fun t => t.app d x) (point (profPoint p) c)
    · intro f hf
      apply cell_unique
      intro c
      apply pext
      intro d x
      exact congrArg (fun t => t.app d c x) hf
  · intro C A θ
    refine ⟨makeIso θ, point θ.to, ?_⟩
    intro f hf
    apply iso_unique
    exact cell_unique f.to hf
  · rintro ⟨f⟩
    let w := (f.inv.beta (coyoneda walkingArrow false)).app true PUnit.unit
    exact (w.app false PUnit.unit : PEmpty).elim
  · let θ : YonedaComp (terminalAdj walkingArrow) :=
      { app := fun _ => {app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl}
        naturality := fun _ => rfl }
    refine ⟨cell θ, trivial, ?_⟩
    intro f _
    apply cell_unique
    intro c
    apply pext
    intro d x
    exact @Subsingleton.elim PUnit _ _ _
