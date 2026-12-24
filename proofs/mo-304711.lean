import OMAStatements.S_mo_304711
import Mathlib

-- Credit: @pankajarm

namespace OMA.P304711
open OMA.S_mo_304711

universe u

theorem eqToHom_refl' {G : Grpd.{u}} {x : G.Obj} (h : x = x) : Grpd.eqToHom h = G.id x := rfl

theorem eqToHom_trans' {G : Grpd.{u}} {a b c : G.Obj} (h1 : a = b) (h2 : b = c) :
    G.comp (Grpd.eqToHom h1) (Grpd.eqToHom h2) = Grpd.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact G.id_comp _

theorem natIso_ext {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α β : GrpdNatIso F K)
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α; cases β; congr 1; funext x; exact h x

theorem twoCat : IsTwoCatGpd.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H F K α
    exact ⟨natIso_ext _ _ fun x => H.id_comp _, natIso_ext _ _ fun x => H.comp_id _,
      natIso_ext _ _ fun x => H.comp_inv _, natIso_ext _ _ fun x => H.inv_comp _⟩
  · intro G H F K L M α β γ
    exact natIso_ext _ _ fun x => H.comp_assoc _ _ _
  · intro G H K F₁ F₂ F₃ L₁ L₂ L₃ α₁ α₂ β₁ β₂
    refine natIso_ext _ _ fun x => ?_
    show K.comp (L₁.map (H.comp (α₁.app x) (α₂.app x)))
        (K.comp (β₁.app (F₃.obj x)) (β₂.app (F₃.obj x))) =
      K.comp (K.comp (L₁.map (α₁.app x)) (β₁.app (F₂.obj x)))
        (K.comp (L₂.map (α₂.app x)) (β₂.app (F₃.obj x)))
    rw [L₁.map_comp, K.comp_assoc, K.comp_assoc, ← K.comp_assoc (L₁.map (α₂.app x)),
      β₁.naturality]
    simp only [K.comp_assoc]

def bagMap {G H : Grpd.{u}} (F : GrpdFunctor G H) : GrpdFunctor (bagGrpd G) (bagGrpd H) where
  obj x := ⟨x.size, fun i => F.obj (x.elem i)⟩
  map f := ⟨f.perm, fun i => F.map (f.maps i)⟩
  map_id x := by
    dsimp only [bagGrpd]
    congr 1; funext i; exact F.map_id _
  map_comp f g := by
    dsimp only [bagGrpd]
    congr 1; funext i; exact F.map_comp _ _

def bagNat {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K) :
    GrpdNatIso (bagMap F) (bagMap K) where
  app x := ⟨Bij.id _, fun i => α.app (x.elem i)⟩
  naturality f := by
    dsimp only [bagGrpd, bagMap]
    congr 1; funext i; exact α.naturality _

def bagT : TwoEndoFunctorGpd.{u} where
  onObj := bagGrpd
  onFun := bagMap
  onNat := bagNat
  onFun_id _ := rfl
  onFun_comp _ _ := rfl
  onNat_id _ := rfl
  onNat_vcomp _ _ := rfl
  onNat_hcomp α β x := by
    exact ((bagGrpd _).id_comp _).trans ((bagGrpd _).comp_id _).symm

def single (G : Grpd.{u}) : GrpdFunctor G (bagGrpd G) where
  obj a := ⟨1, fun _ => a⟩
  map f := ⟨Bij.id _, fun _ => f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def bagUnit : TwoNatTrans TwoEndoFunctorGpd.id bagT.{u} where
  comp := single
  nat_fun _ := rfl
  nat_two α x := by
    exact ((bagGrpd _).comp_id _).trans ((bagGrpd _).id_comp _).symm


def bijE {α β : Type} (e : α ≃ β) : Bij α β := ⟨e, e.symm, e.left_inv, e.right_inv⟩
def eqvB {α β : Type} (b : Bij α β) : α ≃ β := ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩

theorem bagHom_ext {G : Grpd.{u}} {x y : BagObj G} (f g : BagHom x y)
    (hp : ∀ i, f.perm.toFun i = g.perm.toFun i)
    (hm : ∀ i, G.comp (f.maps i) (Grpd.eqToHom (congrArg y.elem (hp i))) = g.maps i) :
    f = g := by
  obtain ⟨⟨t1, i1, l1, r1⟩, m1⟩ := f
  obtain ⟨⟨t2, i2, l2, r2⟩, m2⟩ := g
  have ht : t1 = t2 := funext hp
  subst ht
  have hi : i1 = i2 := funext fun b => by
    calc i1 b = i1 (t1 (i2 b)) := by rw [r2 b]
      _ = i2 b := l1 _
  subst hi
  congr 1
  funext i
  have := hm i
  rw [eqToHom_refl', G.comp_id] at this
  exact this

def IsRe {G : Grpd.{u}} {x y : BagObj G} (f : BagHom x y) : Prop :=
  ∀ i, ∃ h : x.elem i = y.elem (f.perm.toFun i), f.maps i = Grpd.eqToHom h

theorem re_eq {G : Grpd.{u}} {x y : BagObj G} (f g : BagHom x y) (hf : IsRe f) (hg : IsRe g)
    (hp : ∀ i, f.perm.toFun i = g.perm.toFun i) : f = g := by
  refine bagHom_ext f g hp fun i => ?_
  obtain ⟨h1, e1⟩ := hf i
  obtain ⟨h2, e2⟩ := hg i
  rw [e1, e2, eqToHom_trans']

theorem re_id {G : Grpd.{u}} (x : BagObj G) : IsRe ((bagGrpd G).id x : BagHom x x) :=
  fun _ => ⟨rfl, rfl⟩

theorem re_comp {G : Grpd.{u}} {x y z : BagObj G} (f : BagHom x y) (g : BagHom y z)
    (hf : IsRe f) (hg : IsRe g) : IsRe ((bagGrpd G).comp f g : BagHom x z) := fun i => by
  obtain ⟨h1, e1⟩ := hf i
  obtain ⟨h2, e2⟩ := hg (f.perm.toFun i)
  exact ⟨h1.trans h2, by show G.comp (f.maps i) (g.maps _) = _; rw [e1, e2, eqToHom_trans']; rfl⟩

theorem re_eqToHom {G : Grpd.{u}} {x y : BagObj G} (h : x = y) :
    IsRe (Grpd.eqToHom (G := bagGrpd G) h : BagHom x y) := by
  subst h; exact re_id x

theorem map_eqToHom {G H : Grpd.{u}} (F : GrpdFunctor G H) {a b : G.Obj} (h : a = b) :
    F.map (Grpd.eqToHom h) = Grpd.eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id a

theorem re_bagMap {G H : Grpd.{u}} (F : GrpdFunctor G H) {x y : BagObj G} (f : BagHom x y)
    (hf : IsRe f) : IsRe ((bagMap F).map f : BagHom _ _) := fun i => by
  obtain ⟨h1, e1⟩ := hf i
  exact ⟨congrArg F.obj h1, by show F.map (f.maps i) = _; rw [e1, map_eqToHom]; rfl⟩

theorem transport {G : Grpd.{u}} {S : Type} {A B : S → G.Obj} (Φ : ∀ s, G.Hom (A s) (B s))
    {s s' : S} (e : s = s') :
    G.comp (Grpd.eqToHom (congrArg A e)) (Φ s') = G.comp (Φ s) (Grpd.eqToHom (congrArg B e)) := by
  subst e; rw [eqToHom_refl', eqToHom_refl', G.id_comp, G.comp_id]

theorem comp_aux {G : Grpd.{u}} {p q r q' r' w' w : G.Obj} (a : G.Hom p q) (b : G.Hom q r)
    (c : G.Hom q' r') (h3 : q = q') (h5 : r = r')
    (hT : G.comp (Grpd.eqToHom h3) c = G.comp b (Grpd.eqToHom h5))
    (h1 : r = w') (h2 : w' = w) (h4 : r' = w) :
    G.comp (G.comp (G.comp a b) (Grpd.eqToHom h1)) (Grpd.eqToHom h2) =
      G.comp (G.comp a (Grpd.eqToHom h3)) (G.comp c (Grpd.eqToHom h4)) := by
  subst h3 h5 h1 h2
  simp only [eqToHom_refl', G.id_comp, G.comp_id] at hT ⊢
  rw [hT]

section flat
variable {G : Grpd.{u}}

abbrev sub (X : BagObj (bagGrpd G)) (i : Fin X.size) : BagObj G := X.elem i

def sz (X : BagObj (bagGrpd G)) : ℕ := ∑ i, (sub X i).size

def dec (X : BagObj (bagGrpd G)) : Fin (sz X) ≃ Σ i : Fin X.size, Fin (sub X i).size :=
  finSigmaFinEquiv.symm

def el (X : BagObj (bagGrpd G)) (s : Σ i : Fin X.size, Fin (sub X i).size) : G.Obj :=
  (sub X s.1).elem s.2

def flatObj (X : BagObj (bagGrpd G)) : BagObj G := ⟨sz X, fun k => el X (dec X k)⟩

abbrev subH {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (i : Fin X.size) :
    BagHom (sub X i) (sub Y (f.perm.toFun i)) := f.maps i

def sig {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) :
    (Σ i : Fin X.size, Fin (sub X i).size) ≃ Σ j : Fin Y.size, Fin (sub Y j).size :=
  Equiv.sigmaCongr (β₁ := fun i => Fin (sub X i).size) (β₂ := fun j => Fin (sub Y j).size)
    (eqvB f.perm) (fun i => eqvB (subH f i).perm)

theorem sig_apply {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (s) :
    sig f s = ⟨f.perm.toFun s.1, (subH f s.1).perm.toFun s.2⟩ := rfl

def flatHom {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) : BagHom (flatObj X) (flatObj Y) where
  perm := bijE ((dec X).trans ((sig f).trans (dec Y).symm))
  maps k := G.comp ((subH f (dec X k).1).maps (dec X k).2)
    (Grpd.eqToHom (congrArg (el Y) ((dec Y).apply_symm_apply (sig f (dec X k))).symm))

theorem flatHom_perm {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (k) :
    (flatHom f).perm.toFun k = (dec Y).symm (sig f (dec X k)) := rfl

theorem re_flat {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (hf : ∀ i, IsRe (subH f i)) :
    IsRe (flatHom f) := fun k => by
  obtain ⟨h1, e1⟩ := hf (dec X k).1 (dec X k).2
  exact ⟨_, by show G.comp _ _ = _; rw [e1]; exact eqToHom_trans' _ _⟩

theorem flatHom_comp {X Y Z : BagObj (bagGrpd G)} (f : BagHom X Y) (g : BagHom Y Z) :
    flatHom ((bagGrpd (bagGrpd G)).comp f g) = (bagGrpd G).comp (flatHom f) (flatHom g) := by
  refine bagHom_ext _ _ (fun k => ?_) (fun k => ?_)
  · show (dec Z).symm (sig _ (dec X k)) =
      (dec Z).symm (sig g (dec Y ((dec Y).symm (sig f (dec X k)))))
    rw [Equiv.apply_symm_apply]; rfl
  · exact comp_aux _ _ _ _ _
      (transport (fun s => (subH g s.1).maps s.2) ((dec Y).apply_symm_apply (sig f (dec X k))).symm)
      _ _ _

def mulF (G : Grpd.{u}) : GrpdFunctor (bagGrpd (bagGrpd G)) (bagGrpd G) where
  obj := flatObj
  map := flatHom
  map_id X := re_eq _ _ (re_flat _ fun i => re_id _) (re_id _) fun k => by
    exact (dec X).symm_apply_apply k
  map_comp f g := flatHom_comp f g
end flat


theorem functor_ext {G H : Grpd.{u}} (F K : GrpdFunctor G H) (ho : ∀ x, F.obj x = K.obj x)
    (hm : ∀ x y (f : G.Hom x y),
      H.comp (F.map f) (Grpd.eqToHom (ho y)) = H.comp (Grpd.eqToHom (ho x)) (K.map f)) :
    F = K := by
  obtain ⟨o1, m1, _, _⟩ := F
  obtain ⟨o2, m2, _, _⟩ := K
  have h : o1 = o2 := funext ho
  subst h
  have h2 : @m1 = @m2 := by
    funext x y f
    have := hm x y f
    rwa [eqToHom_refl', eqToHom_refl', H.comp_id, H.id_comp] at this
  subst h2
  rfl

theorem map_comp_eqToHom {G H : Grpd.{u}} (F : GrpdFunctor G H) {p q r : G.Obj}
    (b : G.Hom p q) (e' : q = r) (e : F.obj q = F.obj r) (e0 : F.obj r = F.obj r) :
    H.comp (H.comp (F.map b) (Grpd.eqToHom e)) (Grpd.eqToHom e0) =
      F.map (G.comp b (Grpd.eqToHom e')) := by
  subst e'
  simp only [eqToHom_refl', H.comp_id, G.comp_id]

theorem comp_eqToHom_self {G : Grpd.{u}} {p q q' : G.Obj} (a : G.Hom p q) (h : q = q')
    (h' : q' = q) : G.comp (G.comp a (Grpd.eqToHom h)) (Grpd.eqToHom h') = a := by
  subst h; simp only [eqToHom_refl', G.comp_id]

theorem mul_nat_fun {G H : Grpd.{u}} (F : GrpdFunctor G H) :
    GrpdFunctor.comp (bagMap (bagMap F)) (mulF H) = GrpdFunctor.comp (mulF G) (bagMap F) := by
  refine functor_ext _ _ (fun _ => rfl) (fun X Y f => ?_)
  refine ((bagGrpd H).comp_id _).trans (Eq.trans ?_ ((bagGrpd H).id_comp _).symm)
  exact bagHom_ext _ _ (fun _ => rfl) (fun k => map_comp_eqToHom F _ _ _ _)

theorem mul_nat_two {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K)
    (x : BagObj (bagGrpd G)) :
    (mulF H).map ((bagNat (bagNat α)).app x) = (bagNat α).app ((mulF G).obj x) := by
  refine bagHom_ext _ _ (fun k => (dec x).symm_apply_apply k) (fun k => ?_)
  exact comp_eqToHom_self _ _ _

def bagMul : TwoNatTrans (TwoEndoFunctorGpd.comp bagT bagT) bagT.{u} where
  comp := mulF
  nat_fun F := mul_nat_fun F
  nat_two α x := by
    refine ((bagGrpd _).comp_id _).trans (Eq.trans ?_ ((bagGrpd _).id_comp _).symm)
    exact mul_nat_two α x


def reidx {G : Grpd.{u}} (A B : BagObj G) {P : Type} (E : P → G.Obj) (pA : Fin A.size ≃ P)
    (pB : Fin B.size ≃ P) (hA : ∀ k, A.elem k = E (pA k)) (hB : ∀ k, B.elem k = E (pB k)) :
    BagHom A B :=
  ⟨bijE (pA.trans pB.symm), fun k => Grpd.eqToHom
    ((hA k).trans ((congrArg E (pB.apply_symm_apply (pA k))).symm.trans (hB _).symm))⟩

theorem re_reidx {G : Grpd.{u}} (A B : BagObj G) {P : Type} (E : P → G.Obj) (pA : Fin A.size ≃ P)
    (pB : Fin B.size ≃ P) (hA : ∀ k, A.elem k = E (pA k)) (hB : ∀ k, B.elem k = E (pB k)) :
    IsRe (reidx A B E pA pB hA hB) := fun _ => ⟨_, rfl⟩

theorem reidx_perm {G : Grpd.{u}} (A B : BagObj G) {P : Type} (E : P → G.Obj)
    (pA : Fin A.size ≃ P) (pB : Fin B.size ≃ P) (hA : ∀ k, A.elem k = E (pA k))
    (hB : ∀ k, B.elem k = E (pB k)) (k) :
    pB ((reidx A B E pA pB hA hB).perm.toFun k) = pA k :=
  pB.apply_symm_apply (pA k)

def uniq1 (n : ℕ) : (Σ _ : Fin 1, Fin n) ≃ Fin n where
  toFun s := s.2
  invFun b := ⟨0, b⟩
  left_inv s := by
    obtain ⟨i, b⟩ := s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

def uniq2 (n : ℕ) : (Σ _ : Fin n, Fin 1) ≃ Fin n where
  toFun s := s.1
  invFun b := ⟨b, 0⟩
  left_inv s := by
    obtain ⟨i, b⟩ := s
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

section coh
variable {G : Grpd.{u}}

def luPath (x : BagObj G) : Fin (flatObj ((single (bagGrpd G)).obj x)).size ≃ Fin x.size :=
  (dec ((single (bagGrpd G)).obj x)).trans (uniq1 x.size)

def luApp (x : BagObj G) : BagHom (flatObj ((single (bagGrpd G)).obj x)) x :=
  reidx _ _ x.elem (luPath x) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)

def ruPath (x : BagObj G) : Fin (flatObj ((bagMap (single G)).obj x)).size ≃ Fin x.size :=
  (dec ((bagMap (single G)).obj x)).trans (uniq2 x.size)

def ruApp (x : BagObj G) : BagHom (flatObj ((bagMap (single G)).obj x)) x :=
  reidx _ _ x.elem (ruPath x) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)

abbrev P3 (Y : BagObj (bagGrpd (bagGrpd G))) : Type :=
  Σ i : Fin Y.size, Σ j : Fin (sub Y i).size, Fin (sub (sub Y i) j).size

def E3 (Y : BagObj (bagGrpd (bagGrpd G))) (p : P3 Y) : G.Obj := (sub (sub Y p.1) p.2.1).elem p.2.2

def pathS (Y : BagObj (bagGrpd (bagGrpd G))) :
    Fin (flatObj ((bagMap (mulF G)).obj Y)).size ≃ P3 Y :=
  (dec ((bagMap (mulF G)).obj Y)).trans (Equiv.sigmaCongrRight fun i => dec (sub Y i))

def pathT (Y : BagObj (bagGrpd (bagGrpd G))) :
    Fin (flatObj (flatObj Y)).size ≃ P3 Y :=
  (dec (flatObj Y)).trans ((Equiv.sigmaCongrLeft
    (β := fun s : (Σ i : Fin Y.size, Fin (sub Y i).size) => Fin (sub (sub Y s.1) s.2).size)
    (dec Y)).trans (Equiv.sigmaAssoc (fun i j => Fin (sub (sub Y i) j).size)))

def asApp (Y : BagObj (bagGrpd (bagGrpd G))) :
    BagHom (flatObj ((bagMap (mulF G)).obj Y)) (flatObj (flatObj Y)) :=
  reidx _ _ (E3 Y) (pathS Y) (pathT Y) (fun _ => rfl) (fun _ => rfl)

end coh


def extF {a : ℕ} (f : Fin a → ℕ) (v : ℕ) : ℕ := if h : v < a then f ⟨v, h⟩ else 0

def Pfx {a : ℕ} (f : Fin a → ℕ) (v : ℕ) : ℕ := ∑ t ∈ Finset.range v, extF f t

theorem Pfx_succ {a : ℕ} (f : Fin a → ℕ) (v : ℕ) : Pfx f (v + 1) = Pfx f v + extF f v := by
  unfold Pfx; rw [Finset.sum_range_succ]

theorem enc_val {a : ℕ} (M : Fin a → ℕ) (s : Σ i : Fin a, Fin (M i)) :
    ((finSigmaFinEquiv s : Fin (∑ i, M i)) : ℕ) = Pfx M s.1 + s.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  unfold Pfx
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold extF
  rw [dif_pos (lt_trans t.2 s.1.2)]
  rfl

theorem L_key {a : ℕ} (M : Fin a → ℕ) (n : (Σ i : Fin a, Fin (M i)) → ℕ) :
    ∀ (i : Fin a) (j : ℕ), j ≤ M i →
      Pfx (fun q : Fin (∑ i, M i) => n (finSigmaFinEquiv.symm q)) (Pfx M i + j) =
        Pfx (fun i' => ∑ j' : Fin (M i'), n ⟨i', j'⟩) i + Pfx (fun j' : Fin (M i) => n ⟨i, j'⟩) j := by
  -- outer statement for j = 0 by induction on i
  have base : ∀ v : ℕ, ∀ hv : v ≤ a, (∀ (i : Fin a) (j : ℕ), i.val < v → j ≤ M i →
      Pfx (fun q : Fin (∑ i, M i) => n (finSigmaFinEquiv.symm q)) (Pfx M i + j) =
        Pfx (fun i' => ∑ j' : Fin (M i'), n ⟨i', j'⟩) i + Pfx (fun j' : Fin (M i) => n ⟨i, j'⟩) j) ∧
      Pfx (fun q : Fin (∑ i, M i) => n (finSigmaFinEquiv.symm q)) (Pfx M v) =
        Pfx (fun i' => ∑ j' : Fin (M i'), n ⟨i', j'⟩) v := by
    intro v
    induction v with
    | zero => intro _; exact ⟨fun i j h => absurd h (Nat.not_lt_zero _), by simp [Pfx]⟩
    | succ v ih =>
      intro hv
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hv)
      have inner : ∀ j : ℕ, j ≤ M ⟨v, hv⟩ →
          Pfx (fun q : Fin (∑ i, M i) => n (finSigmaFinEquiv.symm q)) (Pfx M v + j) =
            Pfx (fun i' => ∑ j' : Fin (M i'), n ⟨i', j'⟩) v +
              Pfx (fun j' : Fin (M ⟨v, hv⟩) => n ⟨⟨v, hv⟩, j'⟩) j := by
        intro j
        induction j with
        | zero => intro _; simp only [Nat.add_zero, ih2]; simp [Pfx]
        | succ j ihj =>
          intro hj
          rw [← Nat.add_assoc, Pfx_succ, ihj (Nat.le_of_succ_le hj), Pfx_succ, Nat.add_assoc]
          congr 1
          have hlt : Pfx M v + j < ∑ i, M i := by
            have h1 := (finSigmaFinEquiv (n := M) ⟨⟨v, hv⟩, ⟨j, hj⟩⟩).2
            rw [enc_val] at h1
            exact h1
          unfold extF
          rw [dif_pos hlt, dif_pos (show j < M ⟨v, hv⟩ from hj)]
          congr 1
          show n (finSigmaFinEquiv.symm _) = n _
          congr 1
          apply finSigmaFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          rw [enc_val]
      refine ⟨fun i j hi hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact ih1 i j h hj
        · have : i = ⟨v, hv⟩ := Fin.ext h
          subst this
          exact inner j hj
      · rw [Pfx_succ, Pfx_succ]
        have hM : extF M v = M ⟨v, hv⟩ := by unfold extF; rw [dif_pos (show v < a from hv)]
        rw [hM, inner _ le_rfl]
        congr 1
        unfold extF
        rw [dif_pos (show v < a from hv)]
        unfold Pfx
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold extF
        rw [dif_pos t.2]
  intro i j hj
  exact (base (i.val + 1) i.2).1 i j (Nat.lt_succ_self _) hj


def ValId {G : Grpd.{u}} {x y : BagObj G} (f : BagHom x y) : Prop :=
  ∀ k, (f.perm.toFun k : ℕ) = k

theorem valid_id {G : Grpd.{u}} (x : BagObj G) : ValId ((bagGrpd G).id x : BagHom x x) :=
  fun _ => rfl

theorem valid_comp {G : Grpd.{u}} {x y z : BagObj G} (f : BagHom x y) (g : BagHom y z)
    (hf : ValId f) (hg : ValId g) : ValId ((bagGrpd G).comp f g : BagHom x z) := fun k =>
  (hg (f.perm.toFun k)).trans (hf k)

theorem valid_eqToHom {G : Grpd.{u}} {x y : BagObj G} (h : x = y) :
    ValId (Grpd.eqToHom (G := bagGrpd G) h : BagHom x y) := by
  subst h; exact valid_id x

theorem size_eq_of_bij {n m : ℕ} (b : Bij (Fin n) (Fin m)) : n = m := by
  simpa using Fintype.card_congr (eqvB b)

theorem dec_val {G : Grpd.{u}} (X : BagObj (bagGrpd G)) (k : Fin (sz X)) :
    (k : ℕ) = Pfx (fun i => (sub X i).size) (dec X k).1 + (dec X k).2 := by
  have := enc_val (fun i => (sub X i).size) (dec X k)
  calc (k : ℕ) = ((dec X).symm (dec X k) : ℕ) := by rw [Equiv.symm_apply_apply]
    _ = _ := this

theorem valid_flat {G : Grpd.{u}} {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (hf : ValId f)
    (hi : ∀ i, ValId (subH f i)) : ValId (flatHom f) := fun k => by
  have hXY : X.size = Y.size := size_eq_of_bij f.perm
  have e1 := dec_val Y ((flatHom f).perm.toFun k)
  have e2 := dec_val X k
  rw [e1, e2]
  have h3 : dec Y ((flatHom f).perm.toFun k) = sig f (dec X k) := by
    rw [flatHom_perm, Equiv.apply_symm_apply]
  rw [h3]
  show Pfx _ (f.perm.toFun (dec X k).1 : ℕ) + ((subH f (dec X k).1).perm.toFun (dec X k).2 : ℕ) = _
  rw [hf, hi]
  congr 1
  unfold Pfx
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold extF
  by_cases ht : t < X.size
  · have ht' : t < Y.size := hXY ▸ ht
    rw [dif_pos ht, dif_pos ht']
    have hft : f.perm.toFun ⟨t, ht⟩ = ⟨t, ht'⟩ := Fin.ext (hf _)
    rw [← hft]
    exact (size_eq_of_bij (subH f ⟨t, ht⟩).perm).symm
  · have ht' : ¬ t < Y.size := hXY ▸ ht
    rw [dif_neg ht, dif_neg ht']

theorem valid_lu {G : Grpd.{u}} (x : BagObj G) : ValId (luApp x) := fun k => by
  have e := dec_val ((single (bagGrpd G)).obj x) k
  rw [e]
  have h0 : ((dec ((single (bagGrpd G)).obj x) k).1 : ℕ) = 0 := by
    have := (dec ((single (bagGrpd G)).obj x) k).1.2
    change _ < 1 at this
    omega
  rw [h0]
  simp [Pfx]
  rfl

theorem Pfx_one {a : ℕ} (v : ℕ) (hv : v ≤ a) : Pfx (fun _ : Fin a => 1) v = v := by
  induction v with
  | zero => simp [Pfx]
  | succ v ih =>
    rw [Pfx_succ, ih (Nat.le_of_succ_le hv)]
    unfold extF
    rw [dif_pos (show v < a from hv)]

theorem valid_ru {G : Grpd.{u}} (x : BagObj G) : ValId (ruApp x) := fun k => by
  have e := dec_val ((bagMap (single G)).obj x) k
  rw [e]
  have h0 : ((dec ((bagMap (single G)).obj x) k).2 : ℕ) = 0 := by
    have := (dec ((bagMap (single G)).obj x) k).2.2
    change _ < 1 at this
    omega
  rw [h0, Nat.add_zero]
  exact (Pfx_one (a := x.size) _ (le_of_lt (dec ((bagMap (single G)).obj x) k).1.2)).symm

theorem valid_as {G : Grpd.{u}} (Y : BagObj (bagGrpd (bagGrpd G))) : ValId (asApp Y) := fun k => by
  have hm := reidx_perm _ _ (E3 Y) (pathS Y) (pathT Y) (fun _ => rfl) (fun _ => rfl) k
  set m := (asApp Y).perm.toFun k with hmdef
  have hA : ((dec Y (dec (flatObj Y) m).1).1 : ℕ) =
      ((dec ((bagMap (mulF G)).obj Y) k).1 : ℕ) := congrArg (fun p : P3 Y => (p.1 : ℕ)) hm
  have hB : ((dec Y (dec (flatObj Y) m).1).2 : ℕ) =
      ((dec (sub Y (dec ((bagMap (mulF G)).obj Y) k).1)
        (dec ((bagMap (mulF G)).obj Y) k).2).1 : ℕ) := congrArg (fun p : P3 Y => (p.2.1 : ℕ)) hm
  have hC : ((dec (flatObj Y) m).2 : ℕ) =
      ((dec (sub Y (dec ((bagMap (mulF G)).obj Y) k).1)
        (dec ((bagMap (mulF G)).obj Y) k).2).2 : ℕ) := congrArg (fun p : P3 Y => (p.2.2 : ℕ)) hm
  have hi : (dec Y (dec (flatObj Y) m).1).1 = (dec ((bagMap (mulF G)).obj Y) k).1 := Fin.ext hA
  have hL := L_key (fun i => (sub Y i).size) (fun s => (sub (sub Y s.1) s.2).size)
    (dec Y (dec (flatObj Y) m).1).1 ((dec Y (dec (flatObj Y) m).1).2 : ℕ)
    (le_of_lt (dec Y (dec (flatObj Y) m).1).2.2)
  have em : (m : ℕ) = Pfx (fun q : Fin (∑ i, (sub Y i).size) =>
      (sub (sub Y (finSigmaFinEquiv.symm q).1) (finSigmaFinEquiv.symm q).2).size)
      ((dec (flatObj Y) m).1 : ℕ) + ((dec (flatObj Y) m).2 : ℕ) := dec_val (flatObj Y) m
  have eq : (((dec (flatObj Y) m).1 : Fin (∑ i, (sub Y i).size)) : ℕ) =
      Pfx (fun i => (sub Y i).size) (dec Y (dec (flatObj Y) m).1).1 +
        ((dec Y (dec (flatObj Y) m).1).2 : ℕ) := dec_val Y _
  have ek : (k : ℕ) = Pfx (fun i' => ∑ j' : Fin (sub Y i').size, (sub (sub Y i') j').size)
      (dec ((bagMap (mulF G)).obj Y) k).1 + ((dec ((bagMap (mulF G)).obj Y) k).2 : ℕ) :=
    dec_val _ k
  have ek' := dec_val (sub Y (dec ((bagMap (mulF G)).obj Y) k).1) (dec ((bagMap (mulF G)).obj Y) k).2
  rw [em, eq, hL, ek, ek', hB, hC]
  clear hL em eq ek ek' hA hB hC hm
  generalize (dec Y (dec (flatObj Y) m).1).2 = j at *
  rw [hi, Nat.add_assoc]


theorem re_lu {G : Grpd.{u}} (x : BagObj G) : IsRe (luApp x) := re_reidx _ _ _ _ _ _ _
theorem re_ru {G : Grpd.{u}} (x : BagObj G) : IsRe (ruApp x) := re_reidx _ _ _ _ _ _ _
theorem re_as {G : Grpd.{u}} (Y : BagObj (bagGrpd (bagGrpd G))) : IsRe (asApp Y) :=
  re_reidx _ _ _ _ _ _ _

def Sand {G : Grpd.{u}} {P : Type} {E E' : P → G.Obj} (Φ : ∀ p, G.Hom (E p) (E' p)) (p : P)
    {a b : G.Obj} (m : G.Hom a b) : Prop :=
  ∃ (h1 : a = E p) (h2 : E' p = b), m = G.comp (Grpd.eqToHom h1) (G.comp (Φ p) (Grpd.eqToHom h2))

theorem sand_base {G : Grpd.{u}} {P : Type} {E E' : P → G.Obj} (Φ : ∀ p, G.Hom (E p) (E' p))
    (p : P) : Sand Φ p (Φ p) :=
  ⟨rfl, rfl, by rw [eqToHom_refl', eqToHom_refl', G.id_comp, G.comp_id]⟩

theorem sand_post {G : Grpd.{u}} {P : Type} {E E' : P → G.Obj} {Φ : ∀ p, G.Hom (E p) (E' p)}
    {p : P} {a b c : G.Obj} {m : G.Hom a b} (hm : Sand Φ p m) {e : G.Hom b c}
    (he : ∃ h, e = Grpd.eqToHom h) : Sand Φ p (G.comp m e) := by
  obtain ⟨h1, h2, rfl⟩ := hm
  obtain ⟨h, rfl⟩ := he
  exact ⟨h1, h2.trans h, by rw [G.comp_assoc, G.comp_assoc, eqToHom_trans']⟩

theorem sand_pre {G : Grpd.{u}} {P : Type} {E E' : P → G.Obj} {Φ : ∀ p, G.Hom (E p) (E' p)}
    {p : P} {a b c : G.Obj} {m : G.Hom a b} (hm : Sand Φ p m) {e : G.Hom c a}
    (he : ∃ h, e = Grpd.eqToHom h) : Sand Φ p (G.comp e m) := by
  obtain ⟨h1, h2, rfl⟩ := hm
  obtain ⟨h, rfl⟩ := he
  exact ⟨h.trans h1, h2, by rw [← G.comp_assoc, eqToHom_trans']⟩

theorem sand_eq {G : Grpd.{u}} {P : Type} {E E' : P → G.Obj} {Φ : ∀ p, G.Hom (E p) (E' p)}
    {p p' : P} {a b : G.Obj} {m m' : G.Hom a b} (hm : Sand Φ p m) (hm' : Sand Φ p' m')
    (hp : p = p') : m = m' := by
  subst hp
  obtain ⟨h1, h2, rfl⟩ := hm
  obtain ⟨h1', h2', rfl⟩ := hm'
  rfl

theorem isEq_eqToHom {G : Grpd.{u}} {a b : G.Obj} (h : a = b) : ∃ h', Grpd.eqToHom h = Grpd.eqToHom (G := G) h' :=
  ⟨h, rfl⟩

theorem isEq_bag_maps {G : Grpd.{u}} {A B : BagObj G} (h : A = B) (l) :
    ∃ h', (Grpd.eqToHom (G := bagGrpd G) h : BagHom A B).maps l = Grpd.eqToHom h' :=
  re_eqToHom h l

theorem eqToHom_perm_val {G : Grpd.{u}} {A B : BagObj G} (h : A = B) (l) :
    ((Grpd.eqToHom (G := bagGrpd G) h : BagHom A B).perm.toFun l : ℕ) = l := by
  subst h; rfl

theorem fin1_val (z : Fin 1) : (z : ℕ) = 0 := by
  have := z.2; omega

theorem lu_nat {G : Grpd.{u}} {x y : BagObj G} (f : BagHom x y) :
    (bagGrpd G).comp (flatHom ((single (bagGrpd G)).map f)) (luApp y) =
      (bagGrpd G).comp (luApp x) f := by
  have hp : ∀ k, ((bagGrpd G).comp (flatHom ((single (bagGrpd G)).map f)) (luApp y) : BagHom _ _).perm.toFun k
      = ((bagGrpd G).comp (luApp x) f : BagHom _ _).perm.toFun k := fun k => by
    apply Fin.ext
    exact congrArg (fun t : (Σ _ : Fin 1, Fin y.size) => (t.2 : ℕ))
      ((dec ((single (bagGrpd G)).obj y)).apply_symm_apply _)
  refine bagHom_ext _ _ hp fun k => ?_
  refine sand_eq (Φ := fun a => f.maps a) (p := (dec ((single (bagGrpd G)).obj x) k).2)
    (p' := (dec ((single (bagGrpd G)).obj x) k).2) ?_ ?_ rfl
  · exact sand_post (sand_post (sand_post (sand_base _ _) ⟨_, rfl⟩) (re_lu y _)) ⟨_, rfl⟩
  · exact sand_pre (sand_base _ _) (re_lu x k)

theorem ru_nat {G : Grpd.{u}} {x y : BagObj G} (f : BagHom x y) :
    (bagGrpd G).comp (flatHom ((bagMap (single G)).map f)) (ruApp y) =
      (bagGrpd G).comp (ruApp x) f := by
  have hp : ∀ k, ((bagGrpd G).comp (flatHom ((bagMap (single G)).map f)) (ruApp y) : BagHom _ _).perm.toFun k
      = ((bagGrpd G).comp (ruApp x) f : BagHom _ _).perm.toFun k := fun k => by
    show (dec _ ((dec _).symm _)).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine bagHom_ext _ _ hp fun k => ?_
  refine sand_eq (Φ := fun a => f.maps a) (p := (dec ((bagMap (single G)).obj x) k).1)
    (p' := (dec ((bagMap (single G)).obj x) k).1) ?_ ?_ rfl
  · exact sand_post (sand_post (sand_post (sand_base _ _) ⟨_, rfl⟩) (re_ru y _)) ⟨_, rfl⟩
  · exact sand_pre (sand_base _ _) (re_ru x k)

theorem dec_flatHom {G : Grpd.{u}} {X Y : BagObj (bagGrpd G)} (f : BagHom X Y) (k) :
    dec Y ((flatHom f).perm.toFun k) = sig f (dec X k) := by
  rw [flatHom_perm, Equiv.apply_symm_apply]

theorem as_perm {G : Grpd.{u}} (Y : BagObj (bagGrpd (bagGrpd G))) (k) :
    pathT Y ((asApp Y).perm.toFun k) = pathS Y k :=
  reidx_perm _ _ _ _ _ _ _ k

def V3 {G : Grpd.{u}} {Y : BagObj (bagGrpd (bagGrpd G))} (p : P3 Y) : ℕ × ℕ × ℕ :=
  ((p.1 : ℕ), (p.2.1 : ℕ), (p.2.2 : ℕ))

theorem P3_ext {G : Grpd.{u}} {Y : BagObj (bagGrpd (bagGrpd G))} (p q : P3 Y)
    (h : V3 p = V3 q) : p = q := by
  obtain ⟨i, j, l⟩ := p
  obtain ⟨i', j', l'⟩ := q
  simp only [V3, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  obtain rfl : l = l' := Fin.ext h3
  rfl

theorem as_nat {G : Grpd.{u}} {X Y : BagObj (bagGrpd (bagGrpd G))} (f : BagHom X Y) :
    (bagGrpd G).comp (flatHom ((bagMap (mulF G)).map f)) (asApp Y) =
      (bagGrpd G).comp (asApp X) (flatHom (flatHom f)) := by
  have hm := fun k => as_perm X k
  let Φv : P3 X → ℕ × ℕ × ℕ := fun p => ((f.perm.toFun p.1 : ℕ),
    ((subH f p.1).perm.toFun p.2.1 : ℕ), ((subH (subH f p.1) p.2.1).perm.toFun p.2.2 : ℕ))
  have hA : ∀ k, V3 (pathS Y ((flatHom ((bagMap (mulF G)).map f)).perm.toFun k)) =
      Φv (pathS X k) := fun k => by
    have e1 := congrArg (fun s : (Σ i : Fin Y.size, Fin (sub ((bagMap (mulF G)).obj Y) i).size) =>
      ((s.1 : ℕ), ((dec (sub Y s.1) s.2).1 : ℕ), ((dec (sub Y s.1) s.2).2 : ℕ)))
      (dec_flatHom ((bagMap (mulF G)).map f) k)
    have e2 := congrArg (fun s : (Σ j : Fin (sub Y (f.perm.toFun (dec ((bagMap (mulF G)).obj X) k).1)).size,
        Fin (sub (sub Y (f.perm.toFun (dec ((bagMap (mulF G)).obj X) k).1)) j).size) =>
      ((s.1 : ℕ), (s.2 : ℕ)))
      (dec_flatHom (subH f (dec ((bagMap (mulF G)).obj X) k).1) (dec ((bagMap (mulF G)).obj X) k).2)
    refine e1.trans ?_
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have e3 := congrArg Prod.fst e2; exact e3
    · have e3 := congrArg Prod.snd e2; exact e3
  have hB : ∀ m, V3 (pathT Y ((flatHom (flatHom f)).perm.toFun m)) = Φv (pathT X m) := fun m => by
    have e1 := congrArg (fun s : (Σ q : Fin (flatObj Y).size, Fin (sub (flatObj Y) q).size) =>
      (((dec Y s.1).1 : ℕ), ((dec Y s.1).2 : ℕ), (s.2 : ℕ)))
      (dec_flatHom (flatHom f) m)
    have e2 := congrArg (fun s : (Σ i : Fin Y.size, Fin (sub Y i).size) => ((s.1 : ℕ), (s.2 : ℕ)))
      (dec_flatHom f (dec (flatObj X) m).1)
    refine e1.trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have e3 := congrArg Prod.fst e2; exact e3
    · have e3 := congrArg Prod.snd e2; exact e3
    · exact eqToHom_perm_val _ _
  have hp : ∀ k, ((bagGrpd G).comp (flatHom ((bagMap (mulF G)).map f)) (asApp Y) : BagHom _ _).perm.toFun k
      = ((bagGrpd G).comp (asApp X) (flatHom (flatHom f)) : BagHom _ _).perm.toFun k := fun k => by
    apply (pathT Y).injective
    apply P3_ext
    show V3 (pathT Y ((asApp Y).perm.toFun _)) = V3 (pathT Y ((flatHom (flatHom f)).perm.toFun _))
    rw [as_perm, hA, hB, hm]
  refine bagHom_ext _ _ hp fun k => ?_
  refine sand_eq (Φ := fun p : P3 X => (subH (subH f p.1) p.2.1).maps p.2.2) (p := pathS X k)
    (p' := pathT X ((asApp X).perm.toFun k)) ?_ ?_ (hm k).symm
  · exact sand_post (sand_post (sand_post (sand_post (sand_base _ _) ⟨_, rfl⟩) ⟨_, rfl⟩)
      (re_as Y _)) ⟨_, rfl⟩
  · exact sand_pre (sand_post (sand_post (sand_base (fun p : P3 X => (subH (subH f p.1) p.2.1).maps p.2.2)
      (pathT X ((asApp X).perm.toFun k))) (isEq_bag_maps _ _)) ⟨_, rfl⟩) (re_as X k)
def luNat (G : Grpd.{u}) : GrpdNatIso (GrpdFunctor.comp (single (bagGrpd G)) (mulF G))
    (GrpdFunctor.id (bagGrpd G)) where
  app := luApp
  naturality f := lu_nat f

def ruNat (G : Grpd.{u}) : GrpdNatIso (GrpdFunctor.comp (bagMap (single G)) (mulF G))
    (GrpdFunctor.id (bagGrpd G)) where
  app := ruApp
  naturality f := ru_nat f

def asNat (G : Grpd.{u}) : GrpdNatIso (GrpdFunctor.comp (bagMap (mulF G)) (mulF G))
    (GrpdFunctor.comp (mulF (bagGrpd G)) (mulF G)) where
  app := asApp
  naturality f := as_nat f

theorem re_valid_eq {G : Grpd.{u}} {x y : BagObj G} (f g : BagHom x y) (hf : IsRe f) (hg : IsRe g)
    (vf : ValId f) (vg : ValId g) : f = g :=
  re_eq f g hf hg fun k => Fin.ext ((vf k).trans (vg k).symm)

theorem valid_reidx_maps {G : Grpd.{u}} (A B : BagObj (bagGrpd G)) {P : Type}
    (E : P → (bagGrpd G).Obj) (pA : Fin A.size ≃ P)
    (pB : Fin B.size ≃ P) (hA : ∀ k, A.elem k = E (pA k)) (hB : ∀ k, B.elem k = E (pB k)) (k) :
    ValId (subH (reidx A B E pA pB hA hB) k) := valid_eqToHom _

theorem re_reidx_maps {G : Grpd.{u}} (A B : BagObj (bagGrpd G)) {P : Type}
    (E : P → (bagGrpd G).Obj) (pA : Fin A.size ≃ P)
    (pB : Fin B.size ≃ P) (hA : ∀ k, A.elem k = E (pA k)) (hB : ∀ k, B.elem k = E (pB k)) (k) :
    IsRe (subH (reidx A B E pA pB hA hB) k) := re_eqToHom _

theorem valid_bagNat {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K) (x : BagObj G) :
    ValId ((bagNat α).app x) := fun _ => rfl

theorem triangle_aux {G : Grpd.{u}} (x : BagObj (bagGrpd G)) (e1 e2)
    (h1 : IsRe e1) (h2 : IsRe e2) (v1 : ValId e1) (v2 : ValId e2) :
    (bagGrpd G).comp (asApp ((bagMap (single (bagGrpd G))).obj x)) (flatHom (ruApp x)) =
      (bagGrpd G).comp e1 ((bagGrpd G).comp (flatHom ((bagNat (luNat G)).app x)) e2) := by
  refine re_valid_eq _ _ ?_ ?_ ?_ ?_
  · exact re_comp _ _ (re_as _) (re_flat _ fun i => re_reidx_maps _ _ _ _ _ _ _ i)
  · exact re_comp _ _ h1 (re_comp _ _ (re_flat _ fun i => re_lu _) h2)
  · exact valid_comp _ _ (valid_as _) (valid_flat _ (valid_ru _)
      fun i => valid_reidx_maps _ _ _ _ _ _ _ i)
  · exact valid_comp _ _ v1 (valid_comp _ _ (valid_flat _ (valid_bagNat _ _) fun i => valid_lu _) v2)

theorem pentagon_aux {G : Grpd.{u}} (x : BagObj (bagGrpd (bagGrpd (bagGrpd G)))) (e0 e1 e2)
    (h0 : IsRe e0) (h1 : IsRe e1) (h2 : IsRe e2) (v0 : ValId e0) (v1 : ValId e1) (v2 : ValId e2) :
    (bagGrpd G).comp e0 ((bagGrpd G).comp (flatHom ((bagNat (asNat G)).app x))
      ((bagGrpd G).comp e1 ((bagGrpd G).comp (asApp ((bagMap (mulF (bagGrpd G))).obj x))
        (flatHom (asApp x))))) =
    (bagGrpd G).comp (asApp ((bagMap (bagMap (mulF G))).obj x))
      ((bagGrpd G).comp e2 (asApp ((mulF (bagGrpd (bagGrpd G))).obj x))) := by
  refine re_valid_eq _ _ ?_ ?_ ?_ ?_
  · exact re_comp _ _ h0 (re_comp _ _ (re_flat _ fun i => re_as _) (re_comp _ _ h1
      (re_comp _ _ (re_as _) (re_flat _ fun i => re_reidx_maps _ _ _ _ _ _ _ i))))
  · exact re_comp _ _ (re_as _) (re_comp _ _ h2 (re_as _))
  · exact valid_comp _ _ v0 (valid_comp _ _ (valid_flat _ (valid_bagNat _ _) fun i => valid_as _)
      (valid_comp _ _ v1 (valid_comp _ _ (valid_as _) (valid_flat _ (valid_as _)
        fun i => valid_reidx_maps _ _ _ _ _ _ _ i))))
  · exact valid_comp _ _ (valid_as _) (valid_comp _ _ v2 (valid_as _))

set_option maxHeartbeats 2000000 in
def bagPM : PseudoMonadOnGpd bagT.{u} where
  unit := bagUnit
  mul := bagMul
  leftUnit := luNat
  rightUnit := ruNat
  assoc := asNat
  triangle G x := triangle_aux x _ _ (re_eqToHom _) (re_eqToHom _) (valid_eqToHom _)
    (valid_eqToHom _)
  pentagon G x := pentagon_aux x _ _ _ (re_eqToHom _) (re_eqToHom _) (re_eqToHom _)
    (valid_eqToHom _) (valid_eqToHom _) (valid_eqToHom _)


theorem part3 : ∀ x y : (bagGrpd termGrpd.{u}).Obj,
    Nonempty (Bij ((bagGrpd termGrpd.{u}).Hom x y) (Bij (Fin x.size) (Fin y.size))) := by
  intro x y
  refine ⟨⟨fun f => BagHom.perm f, fun b => ⟨b, fun _ => PUnit.unit⟩, fun f => ?_, fun _ => rfl⟩⟩
  obtain ⟨p, m⟩ := f
  rfl

section union
variable {G : Grpd.{u}}

def uIdx (x y : BagObj G) : Fin (x.size + y.size) ≃ Fin x.size ⊕ Fin y.size := finSumFinEquiv.symm

def uEl (x y : BagObj G) : Fin x.size ⊕ Fin y.size → G.Obj := Sum.elim x.elem y.elem

def uObj (x y : BagObj G) : BagObj G := ⟨x.size + y.size, fun k => uEl x y (uIdx x y k)⟩

def uSum {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2) :
    Fin x1.size ⊕ Fin x2.size ≃ Fin y1.size ⊕ Fin y2.size :=
  Equiv.sumCongr (eqvB f1.perm) (eqvB f2.perm)

def uPsi {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2) :
    ∀ s, G.Hom (uEl x1 x2 s) (uEl y1 y2 (uSum f1 f2 s))
  | Sum.inl a => f1.maps a
  | Sum.inr b => f2.maps b

def uHom {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2) :
    BagHom (uObj x1 x2) (uObj y1 y2) :=
  ⟨bijE ((uIdx x1 x2).trans ((uSum f1 f2).trans (uIdx y1 y2).symm)), fun k =>
    G.comp (uPsi f1 f2 (uIdx x1 x2 k))
      (Grpd.eqToHom (congrArg (uEl y1 y2) ((uIdx y1 y2).apply_symm_apply _).symm))⟩

theorem uHom_perm {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2) (k) :
    (uHom f1 f2).perm.toFun k = (uIdx y1 y2).symm (uSum f1 f2 (uIdx x1 x2 k)) := rfl

theorem comp_aux2 {p q r r0 q' r' w' w : G.Obj} (ab : G.Hom p r0) (h0 : r0 = r) (a : G.Hom p q)
    (b : G.Hom q r)
    (hab : G.comp ab (Grpd.eqToHom h0) = G.comp a b) (c : G.Hom q' r') (h3 : q = q') (h5 : r = r')
    (hT : G.comp (Grpd.eqToHom h3) c = G.comp b (Grpd.eqToHom h5))
    (h1 : r0 = w') (h2 : w' = w) (h4 : r' = w) :
    G.comp (G.comp ab (Grpd.eqToHom h1)) (Grpd.eqToHom h2) =
      G.comp (G.comp a (Grpd.eqToHom h3)) (G.comp c (Grpd.eqToHom h4)) := by
  subst h0
  rw [eqToHom_refl', G.comp_id] at hab
  subst hab; exact comp_aux a b c h3 h5 hT h1 h2 h4

theorem uSum_comp {x1 x2 y1 y2 z1 z2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2)
    (g1 : BagHom y1 z1) (g2 : BagHom y2 z2) (s) :
    uSum ((bagGrpd G).comp f1 g1 : BagHom x1 z1) ((bagGrpd G).comp f2 g2 : BagHom x2 z2) s =
      uSum g1 g2 (uSum f1 f2 s) := by
  cases s <;> rfl

theorem uPsi_comp {x1 x2 y1 y2 z1 z2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2)
    (g1 : BagHom y1 z1) (g2 : BagHom y2 z2) (s) :
    G.comp (uPsi ((bagGrpd G).comp f1 g1 : BagHom x1 z1) ((bagGrpd G).comp f2 g2 : BagHom x2 z2) s)
      (Grpd.eqToHom (congrArg (uEl z1 z2) (uSum_comp f1 f2 g1 g2 s))) =
      G.comp (uPsi f1 f2 s) (uPsi g1 g2 (uSum f1 f2 s)) := by
  cases s <;> exact G.comp_id _

theorem uHom_comp {x1 x2 y1 y2 z1 z2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2)
    (g1 : BagHom y1 z1) (g2 : BagHom y2 z2) :
    uHom ((bagGrpd G).comp f1 g1 : BagHom x1 z1) ((bagGrpd G).comp f2 g2 : BagHom x2 z2) =
      (bagGrpd G).comp (uHom f1 f2) (uHom g1 g2) := by
  refine bagHom_ext _ _ (fun k => ?_) (fun k => ?_)
  · show (uIdx z1 z2).symm _ = (uIdx z1 z2).symm (uSum g1 g2 (uIdx y1 y2 ((uIdx y1 y2).symm _)))
    rw [Equiv.apply_symm_apply, uSum_comp]
  · exact comp_aux2 _ _ _ _ (uPsi_comp f1 f2 g1 g2 _) _ _ _
      (transport (fun s => uPsi g1 g2 s) ((uIdx y1 y2).apply_symm_apply (uSum f1 f2 (uIdx x1 x2 k))).symm)
      _ _ _

theorem uHom_id (x1 x2 : BagObj G) :
    uHom ((bagGrpd G).id x1 : BagHom x1 x1) ((bagGrpd G).id x2 : BagHom x2 x2) =
      (bagGrpd G).id (uObj x1 x2) := by
  refine re_eq _ _ (fun k => ?_) (re_id _) (fun k => ?_)
  · show ∃ h, G.comp (uPsi _ _ (uIdx x1 x2 k)) _ = _
    have : ∃ h, uPsi ((bagGrpd G).id x1 : BagHom x1 x1) ((bagGrpd G).id x2 : BagHom x2 x2)
        (uIdx x1 x2 k) = Grpd.eqToHom h := by
      cases uIdx x1 x2 k <;> exact ⟨rfl, rfl⟩
    obtain ⟨h, e⟩ := this
    rw [e]
    exact ⟨_, eqToHom_trans' _ _⟩
  · show (uIdx x1 x2).symm _ = k
    have : uSum ((bagGrpd G).id x1 : BagHom x1 x1) ((bagGrpd G).id x2 : BagHom x2 x2)
        (uIdx x1 x2 k) = uIdx x1 x2 k := by
      cases uIdx x1 x2 k <;> rfl
    rw [this]
    exact (uIdx x1 x2).symm_apply_apply k

def unionF (G : Grpd.{u}) : GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G) where
  obj p := uObj p.1 p.2
  map f := uHom f.1 f.2
  map_id p := uHom_id p.1 p.2
  map_comp f g := uHom_comp f.1 f.2 g.1 g.2

end union


section swap
variable {G : Grpd.{u}}

theorem sw_hB (x y : BagObj G) (k : Fin (uObj y x).size) :
    (uObj y x).elem k = uEl x y (((uIdx y x).trans (Equiv.sumComm _ _)) k) := by
  show uEl y x (uIdx y x k) = uEl x y (Sum.swap (uIdx y x k))
  cases uIdx y x k <;> rfl

def swApp (x y : BagObj G) : BagHom (uObj x y) (uObj y x) :=
  reidx _ _ (uEl x y) (uIdx x y) ((uIdx y x).trans (Equiv.sumComm _ _)) (fun _ => rfl) (sw_hB x y)

theorem re_sw (x y : BagObj G) : IsRe (swApp x y) := re_reidx _ _ _ _ _ _ _

theorem sw_perm (x y : BagObj G) (k) :
    uIdx y x ((swApp x y).perm.toFun k) = Sum.swap (uIdx x y k) := by
  have a : Sum.swap (uIdx y x ((swApp x y).perm.toFun k)) = uIdx x y k :=
    reidx_perm (uObj x y) (uObj y x) (uEl x y) (uIdx x y) ((uIdx y x).trans (Equiv.sumComm _ _))
      (fun _ => rfl) (sw_hB x y) k
  rw [← a, Sum.swap_swap]

theorem sand_swap {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2)
    (s : Fin x2.size ⊕ Fin x1.size) {a b : G.Obj} (m : G.Hom a b)
    (hm : Sand (uPsi f2 f1) s m) : Sand (uPsi f1 f2) (Sum.swap s) m := by
  cases s <;> exact hm

theorem sw_nat {x1 x2 y1 y2 : BagObj G} (f1 : BagHom x1 y1) (f2 : BagHom x2 y2) :
    (bagGrpd G).comp (uHom f1 f2) (swApp y1 y2) = (bagGrpd G).comp (swApp x1 x2) (uHom f2 f1) := by
  have hp : ∀ k, ((bagGrpd G).comp (uHom f1 f2) (swApp y1 y2) : BagHom _ _).perm.toFun k =
      ((bagGrpd G).comp (swApp x1 x2) (uHom f2 f1) : BagHom _ _).perm.toFun k := fun k => by
    apply (uIdx y2 y1).injective
    have e1 := sw_perm y1 y2 ((uHom f1 f2).perm.toFun k)
    have e2 := sw_perm x1 x2 k
    refine e1.trans ?_
    have e3 : uIdx y1 y2 ((uHom f1 f2).perm.toFun k) = uSum f1 f2 (uIdx x1 x2 k) :=
      (uIdx y1 y2).apply_symm_apply _
    have e4 : uIdx y2 y1 ((uHom f2 f1).perm.toFun ((swApp x1 x2).perm.toFun k)) =
        uSum f2 f1 (uIdx x2 x1 ((swApp x1 x2).perm.toFun k)) :=
      (uIdx y2 y1).apply_symm_apply _
    refine (congrArg Sum.swap e3).trans (Eq.trans ?_ e4.symm)
    rw [e2]
    cases uIdx x1 x2 k <;> rfl
  refine bagHom_ext _ _ hp fun k => ?_
  refine sand_eq (Φ := uPsi f1 f2) (p := uIdx x1 x2 k)
    (p' := Sum.swap (uIdx x2 x1 ((swApp x1 x2).perm.toFun k))) ?_ ?_
    (by rw [sw_perm, Sum.swap_swap])
  · exact sand_post (sand_post (sand_post (sand_base _ _) ⟨_, rfl⟩) (re_sw y1 y2 _)) ⟨_, rfl⟩
  · exact sand_pre (sand_swap f1 f2 _ _ (sand_post (sand_base (uPsi f2 f1) _) ⟨_, rfl⟩))
      (re_sw x1 x2 k)

def swNat (G : Grpd.{u}) : GrpdNatIso (unionF G)
    (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) (unionF G)) where
  app p := swApp p.1 p.2
  naturality f := sw_nat f.1 f.2

theorem sw_inv (x y : BagObj G) :
    (bagGrpd G).comp (swApp x y) (swApp y x) = (bagGrpd G).id (uObj x y) := by
  refine re_eq _ _ (re_comp _ _ (re_sw x y) (re_sw y x)) (re_id _) fun k => ?_
  apply (uIdx x y).injective
  have e1 := sw_perm y x ((swApp x y).perm.toFun k)
  have e2 := sw_perm x y k
  refine e1.trans ?_
  rw [e2, Sum.swap_swap]
  rfl

end swap

theorem part4 : ∀ G : Grpd.{u},
      ∃ (empty : (bagGrpd G).Obj)
        (union : GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G))
        (swap : GrpdNatIso union (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) union)),
        empty.size = 0 ∧
        (∀ x y : (bagGrpd G).Obj, (union.obj (x, y)).size = x.size + y.size) ∧
        (∀ x y : (bagGrpd G).Obj,
          (bagGrpd G).comp (swap.app (x, y)) (swap.app (y, x)) =
            (bagGrpd G).id (union.obj (x, y))) :=
  fun G => ⟨⟨0, Fin.elim0⟩, unionF G, swNat G, rfl, fun _ _ => rfl, fun x y => sw_inv x y⟩

theorem solution_aux : IsTwoCatGpd.{u} ∧
    (∃ T : TwoEndoFunctorGpd.{u},
      T.onObj = bagGrpd.{u} ∧ Nonempty (PseudoMonadOnGpd T)) ∧
    (∀ x y : (bagGrpd termGrpd.{u}).Obj,
      Nonempty (Bij ((bagGrpd termGrpd.{u}).Hom x y) (Bij (Fin x.size) (Fin y.size)))) ∧
    (∀ G : Grpd.{u},
      ∃ (empty : (bagGrpd G).Obj)
        (union : GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G))
        (swap : GrpdNatIso union (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) union)),
        empty.size = 0 ∧
        (∀ x y : (bagGrpd G).Obj, (union.obj (x, y)).size = x.size + y.size) ∧
        (∀ x y : (bagGrpd G).Obj,
          (bagGrpd G).comp (swap.app (x, y)) (swap.app (y, x)) =
            (bagGrpd G).id (union.obj (x, y)))) :=
  ⟨twoCat, ⟨bagT, rfl, ⟨bagPM⟩⟩, part3, part4⟩

end OMA.P304711

theorem OMA.solution : type_of% @OMA.S_mo_304711.main := OMA.P304711.solution_aux
