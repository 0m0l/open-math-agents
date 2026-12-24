import OMAStatements.S_mo_460380
import Mathlib

open OMA.S_mo_460380
open SimplexHom

namespace OMA.P_mo_460380

theorem homExt {m n : Nat} {f g : SimplexHom m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

theorem ssExt {X Y : OMA.S_mo_460380.SSet} {f g : SSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

theorem bsExt {X Y : BSSet} {f g : BSSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

theorem tsExt {X Y : TSSet} {f g : TSSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f; cases g; cases h; rfl

theorem oplusId (k l : Nat) : oplus (SimplexHom.id k) (SimplexHom.id l) = SimplexHom.id (k + l + 1) := by
  apply homExt
  intro i
  apply Fin.ext
  simp only [oplus, SimplexHom.id]
  split <;> (simp only <;> omega)

def adj (X : OMA.S_mo_460380.SSet) (Y : BSSet) : SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y where
  toFun a := ⟨fun k l x => (a.app _ x).app k l (SimplexHom.id _), by
    intro k k' l l' f g x
    have h := congrArg (fun b : (codiagonal Y).obj (k + l + 1) =>
      b.app k l (SimplexHom.id _)) (a.naturality (oplus f g) x)
    exact h.trans ((a.app _ x).naturality f g (SimplexHom.id _))⟩
  invFun b := ⟨fun n x => ⟨fun k l a => b.app k l (X.map a x), by
    intro k k' l l' f g a
    exact (congrArg (b.app k l) (X.map_comp a (oplus f g) x)).trans
      (b.naturality f g (X.map a x))⟩, by
    intro m n f x
    apply bsExt
    funext k l a
    exact congrArg (b.app k l) (X.map_comp f a x).symm⟩
  left_inv a := by
    apply ssExt
    funext n x
    apply bsExt
    funext k l f
    exact congrArg (fun b : (codiagonal Y).obj (k + l + 1) =>
      b.app k l (SimplexHom.id _)) (a.naturality f x)
  right_inv b := by
    apply bsExt
    funext k l x
    exact congrArg (b.app k l) (X.map_id _ x)

def adjLeft (Y : BSSet) (Z : TSSet) : BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z where
  toFun a := ⟨fun k l m x => (a.app k _ x).app l m (SimplexHom.id _), by
    intro k k' l l' m m' f g h x
    have e := congrArg (fun b : (sCodiagonal Z).obj k (l + m + 1) =>
      b.app l m (SimplexHom.id _)) (a.naturality f (oplus g h) x)
    have e' := (a.app k' _ x).naturality g h (SimplexHom.id _)
    change (a.app k' _ x).app l m (oplus g h) =
      Z.map (SimplexHom.id k') g h ((a.app k' _ x).app l' m' (SimplexHom.id _)) at e'
    refine e.trans ((congrArg (Z.map f (SimplexHom.id l) (SimplexHom.id m)) e').trans ?_)
    exact (Z.map_comp (SimplexHom.id k') f g (SimplexHom.id l) h (SimplexHom.id m) _).symm⟩
  invFun b := ⟨fun k n x => ⟨fun l m a => b.app k l m (Y.map (SimplexHom.id k) a x), by
    intro l l' m m' g h a
    exact (congrArg (b.app k l m) (Y.map_comp (SimplexHom.id k) (SimplexHom.id k) a (oplus g h) x)).trans
      (b.naturality (SimplexHom.id k) g h _)⟩, by
    intro k k' n n' f g x
    apply bsExt
    funext l m a
    refine (congrArg (b.app k l m) (Y.map_comp f (SimplexHom.id k) g a x).symm).trans ?_
    exact (congrArg (b.app k l m) (Y.map_comp (SimplexHom.id k') f (comp g a) (SimplexHom.id _) x)).trans
      (by simpa only [sOplusStar, sCodiagonal, oplusId] using b.naturality f (SimplexHom.id l) (SimplexHom.id m) (Y.map (SimplexHom.id k') (comp g a) x))⟩
  left_inv a := by
    apply bsExt
    funext k n x
    apply bsExt
    funext l m f
    exact (congrArg (fun b : (sCodiagonal Z).obj k (l + m + 1) =>
      b.app l m (SimplexHom.id _)) (a.naturality (SimplexHom.id k) f x)).trans (Z.map_id k l m _)
  right_inv b := by
    apply tsExt
    funext k l m x
    exact congrArg (b.app k l m) (Y.map_id _ _ x)

def adjRight (Y : BSSet) (Z : TSSet) : BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z where
  toFun a := ⟨fun k l m x => (a.app _ m x).app k l (SimplexHom.id _), by
    intro k k' l l' m m' f g h x
    have e := congrArg (fun b : (codiagonalS Z).obj (k + l + 1) m =>
      b.app k l (SimplexHom.id _)) (a.naturality (oplus f g) h x)
    have e' := (a.app _ m' x).naturality f g (SimplexHom.id _)
    change (a.app _ m' x).app k l (oplus f g) =
      Z.map f g (SimplexHom.id m') ((a.app _ m' x).app k' l' (SimplexHom.id _)) at e'
    refine e.trans ((congrArg (Z.map (SimplexHom.id k) (SimplexHom.id l) h) e').trans ?_)
    exact (Z.map_comp f (SimplexHom.id k) g (SimplexHom.id l) (SimplexHom.id m') h _).symm⟩
  invFun b := ⟨fun n m x => ⟨fun k l a => b.app k l m (Y.map a (SimplexHom.id m) x), by
    intro k k' l l' f g a
    exact (congrArg (b.app k l m) (Y.map_comp a (oplus f g) (SimplexHom.id m) (SimplexHom.id m) x)).trans
      (b.naturality f g (SimplexHom.id m) _)⟩, by
    intro n n' m m' f g x
    apply bsExt
    funext k l a
    refine (congrArg (b.app k l m) (Y.map_comp f a g (SimplexHom.id m) x).symm).trans ?_
    exact (congrArg (b.app k l m) (Y.map_comp (comp f a) (SimplexHom.id _) (SimplexHom.id m') g x)).trans
      (by simpa only [oplusSStar, codiagonalS, oplusId] using b.naturality (SimplexHom.id k) (SimplexHom.id l) g (Y.map (comp f a) (SimplexHom.id m') x))⟩
  left_inv a := by
    apply bsExt
    funext n m x
    apply bsExt
    funext k l f
    exact (congrArg (fun b : (codiagonalS Z).obj (k + l + 1) m =>
      b.app k l (SimplexHom.id _)) (a.naturality f (SimplexHom.id m) x)).trans (Z.map_id k l m _)
  right_inv b := by
    apply tsExt
    funext k l m x
    exact congrArg (b.app k l m) (Y.map_id _ _ x)

def adjThree (X : OMA.S_mo_460380.SSet) (Z : TSSet) : SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z where
  toFun a := ⟨fun k l m x => (a.app _ x).app k l m (SimplexHom.id _), by
    intro k k' l l' m m' f g h x
    have e := congrArg (fun b : (cotrigonal Z).obj (k + l + 1 + m + 1) =>
      b.app k l m (SimplexHom.id _)) (a.naturality (oplus (oplus f g) h) x)
    exact e.trans ((a.app _ x).naturality f g h (SimplexHom.id _))⟩
  invFun b := ⟨fun n x => ⟨fun k l m a => b.app k l m (X.map a x), by
    intro k k' l l' m m' f g h a
    exact (congrArg (b.app k l m) (X.map_comp a (oplus (oplus f g) h) x)).trans
      (b.naturality f g h _)⟩, by
    intro m n f x
    apply tsExt
    funext k l j a
    exact congrArg (b.app k l j) (X.map_comp f a x).symm⟩
  left_inv a := by
    apply ssExt
    funext n x
    apply tsExt
    funext k l m f
    exact congrArg (fun b : (cotrigonal Z).obj (k + l + 1 + m + 1) =>
      b.app k l m (SimplexHom.id _)) (a.naturality f x)
  right_inv b := by
    apply tsExt
    funext k l m x
    exact congrArg (b.app k l m) (X.map_id _ x)


def shift {a b : Nat} (e : a = b) : SimplexHom a b :=
  ⟨fun i => ⟨i.val, by subst b; exact i.isLt⟩, fun _ _ h => h⟩

theorem assocValues {k k' l l' m m' : Nat} (f : SimplexHom k k') (g : SimplexHom l l')
    (h : SimplexHom m m') (i : Fin (k + l + 1 + m + 1 + 1))
    (j : Fin (k + (l + m + 1) + 1 + 1)) (e : i.val = j.val) :
    ((oplus (oplus f g) h).toFun i).val = ((oplus f (oplus g h)).toFun j).val := by
  by_cases a : i.val < k + 1
  · have b : j.val < k + 1 := by omega
    have c : i.val < k + l + 1 + 1 := by omega
    simp only [oplus, dif_pos a, dif_pos b, dif_pos c]
    exact congrArg (fun t : Fin (k + 1) => (f.toFun t).val) (Fin.ext e)
  · have b : ¬j.val < k + 1 := by omega
    by_cases c : i.val < k + l + 1 + 1
    · have d : j.val - (k + 1) < l + 1 := by omega
      simp only [oplus, dif_neg a, dif_neg b, dif_pos c, dif_pos d]
      exact congrArg (fun t : Fin (l + 1) => (k' + 1) + (g.toFun t).val) (Fin.ext (show i.val - (k + 1) = j.val - (k + 1) by rw [e]))
    · have d : ¬j.val - (k + 1) < l + 1 := by omega
      simp only [oplus, dif_neg b, dif_neg c, dif_neg d]
      have eq : i.val - (k + l + 1 + 1) = j.val - (k + 1) - (l + 1) := by omega
      have eq' : (⟨i.val - (k + l + 1 + 1), by have := i.isLt; omega⟩ : Fin (m + 1)) =
          ⟨j.val - (k + 1) - (l + 1), by have := j.isLt; omega⟩ := Fin.ext eq
      rw [eq']
      omega

def reassoc (n : Nat) (Z : TSSet) :
    TSSetHom (sOplusStar (oplusStar (standardSimplex n))) Z ≃ (cotrigonal Z).obj n where
  toFun a := ⟨fun k l m f => a.app k l m (comp f (shift (by omega))), by
    intro k k' l l' m m' f g h x
    refine Eq.trans (congrArg (a.app k l m) ?_) (a.naturality f g h _)
    apply homExt
    intro i
    exact congrArg x.toFun (Fin.ext (assocValues f g h _ _ rfl))⟩
  invFun a := ⟨fun k l m f => a.app k l m (comp f (shift (by omega))), by
    intro k k' l l' m m' f g h x
    refine Eq.trans (congrArg (a.app k l m) ?_) (a.naturality f g h _)
    apply homExt
    intro i
    exact congrArg x.toFun (Fin.ext (assocValues f g h _ _ rfl).symm)⟩
  left_inv a := by
    apply tsExt
    funext k l m f
    rfl
  right_inv a := by
    apply tsExt
    funext k l m f
    rfl

def mkIso {X Y : OMA.S_mo_460380.SSet} (e : ∀ n, X.obj n ≃ Y.obj n)
    (hn : ∀ {m n} (f : SimplexHom m n) (x : X.obj n), e m (X.map f x) = Y.map f (e n x)) :
    SSetIso X Y :=
  ⟨⟨fun n => e n, hn⟩, ⟨fun n => (e n).symm, by
    intro m n f y
    apply (e m).injective
    rw [(e m).apply_symm_apply, hn, (e n).apply_symm_apply]⟩,
    fun n => (e n).symm_apply_apply, fun n => (e n).apply_symm_apply⟩

def leftIso (Z : TSSet) : SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z) :=
  mkIso (fun n => (adjLeft (oplusStar (standardSimplex n)) Z).trans (reassoc n Z)) (by
    intro m n f x
    apply tsExt
    rfl)

def rightIso (Z : TSSet) : SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)) :=
  let q : SSetIso (codiagonal (codiagonalS Z)) (cotrigonal Z) :=
    mkIso (fun n => adjRight (oplusStar (standardSimplex n)) Z) (by
      intro m n f x
      apply tsExt
      rfl)
  ⟨q.invHom, q.toHom, q.right_inv, q.left_inv⟩

def constMap (n : Nat) (a : Fin 2) : SimplexHom n 1 :=
  ⟨fun _ => a, fun _ _ _ => le_rfl⟩

def mask (t : Fin 6) (b : Bool) (v : Fin 2) : Fin 2 :=
  if b then
    if v.val = 0 then (if t.val = 5 then 1 else 0) else (if 3 ≤ t.val then 1 else 0)
  else
    if v.val = 0 then (if t.val = 2 ∨ 4 ≤ t.val then 1 else 0) else (if 1 ≤ t.val then 1 else 0)

theorem maskMono : ∀ (t : Fin 6) (b c : Bool) (u v : Fin 2),
    u ≤ v → (b = false → c = false) → mask t b u ≤ mask t c v := by decide +kernel

def modify (t : Fin 6) (k l : Nat) (a : SimplexHom (k + l + 1) 1) : SimplexHom (k + l + 1) 1 :=
  ⟨fun i => mask t (decide (i.val < k + 1)) (a.toFun i), fun i j hij =>
    maskMono t _ _ _ _ (a.monotone' i j hij) (by
      intro hi
      simp only [decide_eq_false_iff_not] at hi ⊢
      exact fun hj => hi (Nat.lt_of_le_of_lt hij hj))⟩

def endo (t : Fin 6) : (codiagonal (oplusStar (standardSimplex 1))).obj 1 :=
  ⟨modify t, by
    intro k k' l l' f g a
    apply homExt
    intro i
    change mask t (decide (i.val < k + 1)) (a.toFun ((oplus f g).toFun i)) =
      mask t (decide (((oplus f g).toFun i).val < k' + 1)) (a.toFun ((oplus f g).toFun i))
    congr 1
    by_cases h : i.val < k + 1
    · simp only [oplus, dif_pos h]
      simp [h, (f.toFun ⟨i.val, h⟩).isLt]
    · simp only [oplus, dif_neg h]
      have hb : ¬k' + 1 + (g.toFun ⟨i.val - (k + 1), by have := i.isLt; omega⟩).val < k' + 1 := by omega
      simp only [h, hb]⟩

theorem sixEndos : Function.Injective endo := by
  have h : Function.Injective (fun t : Fin 6 =>
      (mask t true 0, mask t false 0, mask t true 1, mask t false 1)) := by decide +kernel
  intro t u e
  apply h
  exact congrArg (fun a : (codiagonal (oplusStar (standardSimplex 1))).obj 1 =>
    ((a.app 0 0 (constMap 1 0)).toFun 0, (a.app 0 0 (constMap 1 0)).toFun 1,
      (a.app 0 0 (constMap 1 1)).toFun 0, (a.app 0 0 (constMap 1 1)).toFun 1)) e

theorem five : Nonempty (SimplexHom 3 1 ≃ Fin 5) := by
  let e : SimplexHom 3 1 ≃ {f : Fin 4 → Fin 2 // ∀ i j, i ≤ j → f i ≤ f j} :=
    ⟨fun f => ⟨f.toFun, f.monotone'⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.trans (Fintype.equivFinOfCardEq (by decide +kernel))⟩

end OMA.P_mo_460380

open OMA.P_mo_460380

theorem OMA.solution : type_of% @OMA.S_mo_460380.main := by
  exact ⟨fun X Y => ⟨adj X Y⟩, fun Y Z => ⟨adjLeft Y Z⟩, fun Y Z => ⟨adjRight Y Z⟩,
    fun X Z => ⟨adjThree X Z⟩, fun Z => ⟨⟨leftIso Z⟩, ⟨rightIso Z⟩⟩,
    ⟨oplusStar (standardSimplex 1), five, endo, sixEndos⟩⟩
