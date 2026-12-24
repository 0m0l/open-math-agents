import OMAStatements.S_mo_331657
import Mathlib

open OMA.S_mo_331657
namespace PBW

variable {F : FieldData} {n m : ℕ}

local instance (K : FieldData) : Zero K.Carrier := ⟨K.zero⟩
local instance (K : FieldData) : One K.Carrier := ⟨K.one⟩
local instance (K : FieldData) : Add K.Carrier := ⟨K.add⟩
local instance (K : FieldData) : Mul K.Carrier := ⟨K.mul⟩
local instance (K : FieldData) : Neg K.Carrier := ⟨K.neg⟩

local instance (K : FieldData) : CommRing K.Carrier :=
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

local instance : Fintype (Word n m) := inferInstanceAs (Fintype (Fin m → Fin n))
noncomputable local instance : LinearOrder (Word n m) :=
  LinearOrder.lift' (fun w => toLex (show Fin m → Fin n from w)) (fun _ _ h => h)

abbrev V (F : FieldData) (n m : ℕ) := Word n m → F.Carrier

local instance (K : FieldData) : AddCommGroup (Vec K n m) :=
  inferInstanceAs (AddCommGroup (V K n m))
local instance (K : FieldData) : Module K.Carrier (Vec K n m) :=
  inferInstanceAs (Module K.Carrier (V K n m))

open scoped Classical

lemma eqAux (x y : Word n m) (k : ℕ) (hk : k ≤ m) :
    wordEqAux x y k hk = true ↔ ∀ i : Fin m, i.val < k → x i = y i := by
  induction k with
  | zero => simp [wordEqAux]
  | succ k ih =>
    rw [wordEqAux, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h, g⟩ i hi
      by_cases e : i.val = k
      · exact (show i = ⟨k, by omega⟩ from Fin.ext e) ▸ h
      · exact g i (by omega)
    · exact fun h => ⟨h _ (by simp), fun i hi => h i (by omega)⟩

lemma delta (K : FieldData) (x y : Word n m) :
    vecBasis K x y = if y = x then 1 else 0 := by
  have E : wordEqAux y x m le_rfl = true ↔ y = x :=
    (eqAux y x m le_rfl).trans ⟨fun h => funext fun i => h i i.isLt, by simp +contextual⟩
  unfold vecBasis
  simp only [E]
  rfl

lemma sum_eq {A : Type} [AddCommMonoid A] (k : ℕ) (f : Fin k → A) :
    sumFin 0 (· + ·) k f = ∑ i, f i := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

variable (R : QuadRewrite F n) (w : Word n m) (p : ℕ) (hp : p + 1 < m)

def bad : Prop := R.allowed (w ⟨p, by omega⟩) (w ⟨p+1, hp⟩) = false
abbrev cf := R.coeff (w ⟨p, by omega⟩) (w ⟨p+1, hp⟩)

lemma forbidden (h : ¬ IsNormal R w) : ∃ p hp, bad R w p hp := by
  unfold IsNormal at h
  push Not at h
  obtain ⟨q,hq,e⟩ := h
  exact ⟨q,hq,by simpa [bad] using e⟩

lemma expansion :
    rewriteAt R w p hp =
      ∑ a, ∑ b, cf R w p hp a b • vecBasis F (replacePair w p hp a b) := by
  let f := fun a b => cf R w p hp a b • vecBasis F (replacePair w p hp a b)
  change sumFin (0 : Vec F n m) (· + ·) n (fun a =>
    sumFin (0 : Vec F n m) (· + ·) n (f a)) = _
  simp only [sum_eq, f]

lemma smaller (h : bad R w p hp) {a b} (e : cf R w p hp a b ≠ 0) :
    replacePair w p hp a b < w := by
  rcases R.support_lt _ _ _ _ h e with ha | ⟨ha,hb⟩
  · refine ⟨⟨p,by omega⟩, ?_, ?_⟩
    · intro i hi
      change replacePair w p hp a b i = w i
      change i.val < p at hi
      simp [replacePair, show i.val ≠ p by omega, show i.val ≠ p+1 by omega]
    · change (replacePair w p hp a b ⟨p,by omega⟩).val < (w ⟨p,by omega⟩).val
      simpa [replacePair] using ha
  · refine ⟨⟨p+1,hp⟩, ?_, ?_⟩
    · intro i hi
      change replacePair w p hp a b i = w i
      change i.val < p+1 at hi
      simp only [replacePair, if_neg (show i.val ≠ p+1 by omega)]
      split
      · exact (Fin.ext ha).trans (congrArg w (Fin.ext (by change p = i.val; omega)))
      · rfl
    · change (replacePair w p hp a b ⟨p+1,hp⟩).val < (w ⟨p+1,hp⟩).val
      simpa [replacePair] using hb

lemma wf : WellFounded ((· < ·) : Word n m → Word n m → Prop) := by
  exact wellFounded_lt

def atW (K : FieldData) (x : Word n m) : Vec K n m →ₗ[K.Carrier] K.Carrier where
  toFun v := v x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma support (h : bad R w p hp) (x : Word n m)
    (e : rewriteAt R w p hp x ≠ 0) : x < w := by
  by_contra hn
  apply e
  change atW F x (rewriteAt R w p hp) = 0
  rw [expansion, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b _
  by_cases z : cf R w p hp a b = 0
  · simp [z]
  have ne : x ≠ replacePair w p hp a b := fun he => hn (he.symm ▸ smaller R w p hp h z)
  rw [map_smul]
  change cf R w p hp a b * vecBasis F _ x = 0
  simp [delta, ne]

lemma rel : relVec R w p hp = vecBasis F w - rewriteAt R w p hp := rfl

lemma subIdeal {u v : Vec F n m} (hu : InQuadIdeal R u) (hv : InQuadIdeal R v) :
    InQuadIdeal R (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul F.Carrier v]
  exact .add hu (.scale _ hv)

lemma difference {u v : Vec F n m} (h : ReducesTo R u v) : InQuadIdeal R (u - v) := by
  induction h with
  | refl => rw [sub_self]; exact .zero
  | @step u v t s _ ih =>
    rw [← sub_add_sub_cancel u v t]
    refine .add ?_ ih
    obtain ⟨x,q,hq,_,b,rfl⟩ := s
    change InQuadIdeal R (u - (u - u x • relVec R x q hq))
    rw [sub_sub_cancel]
    exact .scale _ (.gen _ _ _ b)

def active (v : Vec F n m) (x : Word n m) := v x ≠ 0 ∧ ¬ IsNormal R x

lemma reduce (v : Vec F n m) :
    ∃ t, InNormalSpan R t ∧ ReducesTo R v t := by
  suffices H : ∀ x : Word n m, ∀ u : Vec F n m, active R u x →
      (∀ y, active R u y → y ≤ x) → ∃ t, InNormalSpan R t ∧ ReducesTo R u t by
    by_cases h : ∃ x, active R v x
    · obtain ⟨x,hx,max⟩ := Set.Finite.exists_maximalFor id {x | active R v x} (Set.toFinite _) h
      exact H x v hx fun y hy => le_of_not_gt fun e => e.not_ge (max hy e.le)
    · exact ⟨v,fun x hx => by_contra fun e => h ⟨x,e,hx⟩,.refl _⟩
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro u hx mx
    obtain ⟨q,hq,b⟩ := forbidden R x hx.2
    let v' := u - u x • relVec R x q hq
    have s : OneStepRed R u v' := ⟨x,q,hq,hx.1,b,rfl⟩
    have low : ∀ y, active R v' y → y < x := by
      intro y hy
      by_contra hn
      have z : rewriteAt R x q hq y = 0 := by_contra fun e => hn (support R x q hq b y e)
      apply hy.1
      change u y - u x * (vecBasis F x y - rewriteAt R x q hq y) = 0
      by_cases ey : y = x
      · subst y; simp [delta, z]
      · have uy : u y = 0 := by_contra fun e => hn (lt_of_le_of_ne (mx y ⟨e,hy.2⟩) ey)
        simp [uy, delta, ey, z]
    by_cases h : ∃ y, active R v' y
    · obtain ⟨y,hy,max⟩ := Set.Finite.exists_maximalFor id {x | active R v' x} (Set.toFinite _) h
      obtain ⟨t,ht,rt⟩ := ih y (low y hy) v' hy
        (fun z hz => le_of_not_gt fun e => e.not_ge (max hz e.le))
      exact ⟨t,ht,.step s rt⟩
    · exact ⟨v',fun y hy => by_contra fun e => h ⟨y,e,hy⟩,.step s (.refl _)⟩

def ev (f : V F n m) : Vec F n m →ₗ[F.Carrier] F.Carrier :=
  ∑ x, f x • atW F x

lemma ev_apply (f : V F n m) (u : Vec F n m) :
    ev f u = ∑ x, f x * u x := by
  rw [ev, LinearMap.sum_apply]
  rfl

lemma ev_basis (f : V F n m) : ev f (vecBasis F w) = f w := by
  simp [ev_apply, delta]

lemma ev_rw (f : V F n m) :
    ev f (rewriteAt R w p hp) =
      ∑ a, ∑ b, cf R w p hp a b * f (replacePair w p hp a b) := by
  simp only [expansion, map_sum, map_smul, ev_basis, smul_eq_mul]

def stable (f : V F n m) (x : Word n m) :=
  ∀ q hq, bad R x q hq → f x = ev f (rewriteAt R x q hq)

lemma invariant {f : V F n m} {P : Word n m → Prop}
    (st : ∀ x, P x → stable R f x)
    (down : ∀ x, P x → ∀ q hq, bad R x q hq →
      ∀ y, rewriteAt R x q hq y ≠ 0 → P y)
    {u v : Vec F n m} (r : ReducesTo R u v)
    (low : ∀ x, u x ≠ 0 → P x) : ev f u = ev f v := by
  induction r with
  | refl => rfl
  | @step u v t s _ ih =>
    obtain ⟨x,q,hq,e,b,rfl⟩ := s
    have px := low x e
    refine Eq.trans ?_ (ih ?_)
    · change ev f u = ev f (u - u x • relVec R x q hq)
      rw [map_sub, map_smul, rel, map_sub, ev_basis, st x px q hq b, sub_self,
          smul_zero, sub_zero]
    · intro y ey
      by_contra hn
      have uy : u y = 0 := by_contra fun h => hn (low y h)
      have ry : rewriteAt R x q hq y = 0 :=
        by_contra fun h => hn (down x px q hq b y h)
      have ne : y ≠ x := fun he => hn (he.symm ▸ px)
      apply ey
      change u y - u x * (vecBasis F x y - rewriteAt R x q hq y) = 0
      simp [delta, ne, uy, ry]

def plug (_h : p+2 < m) (x : Word n 3) : Word n m := fun t =>
  if t.val = p then x 0 else if t.val = p+1 then x 1
  else if t.val = p+2 then x 2 else w t

lemma plug_at (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q < 3) :
    plug w p h x ⟨p+q,by omega⟩ = x ⟨q,hq⟩ := by
  interval_cases q <;> simp [plug]

lemma plug_replace (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q+1 < 3)
    (a b : Fin n) : plug w p h (replacePair x q hq a b) =
    replacePair (plug w p h x) (p+q) (by omega) a b := by
  funext t
  have : q < 2 := by omega
  interval_cases q <;> simp [plug, replacePair] <;> split_ifs <;> first | rfl | omega

lemma lift_bad (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q+1 < 3)
    (b : bad R x q hq) : bad R (plug w p h x) (p+q) (by omega) := by
  unfold bad
  rw [plug_at w p h x q (by omega)]
  have g : plug w p h x ⟨p+q+1,by omega⟩ = x ⟨q+1,hq⟩ := plug_at w p h x (q+1) hq
  rw [g]
  exact b

lemma lift_cf (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q+1 < 3) :
    cf R (plug w p h x) (p+q) (by omega) = cf R x q hq := by
  unfold cf
  rw [plug_at w p h x q (by omega)]
  have g : plug w p h x ⟨p+q+1,by omega⟩ = x ⟨q+1,hq⟩ := plug_at w p h x (q+1) hq
  rw [g]

lemma lift_ev (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q+1 < 3)
    (f : V F n m) : ev (f ∘ plug w p h) (rewriteAt R x q hq) =
    ev f (rewriteAt R (plug w p h x) (p+q) (by omega)) := by
  rw [ev_rw, ev_rw, lift_cf R w p h x q hq]
  simp only [Function.comp_apply, plug_replace]

lemma lift_low (h : p+2 < m) (x : Word n 3) (q : ℕ) (hq : q+1 < 3)
    (b : bad R x q hq) (y : Word n 3) (e : rewriteAt R x q hq y ≠ 0) :
    plug w p h y < plug w p h x := by
  by_contra hn
  apply e
  change atW F y (rewriteAt R x q hq) = 0
  rw [expansion, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro c _
  by_cases z : cf R x q hq a c = 0
  · simp [z]
  have ne : y ≠ replacePair x q hq a c := by
    rintro rfl
    apply hn
    rw [plug_replace]
    exact smaller R _ _ _ (lift_bad R w p h x q hq b) (by rwa [lift_cf])
  rw [map_smul]
  change cf R x q hq a c * vecBasis F _ y = 0
  simp [delta, ne]

lemma overlap (C : ConfluentDeg3 R) (f : V F n m)
    (ih : ∀ y, y < w → stable R f y) (h : p+2 < m)
    (b : bad R w p hp) (c : bad R w (p+1) h) :
    ev f (rewriteAt R w p hp) = ev f (rewriteAt R w (p+1) h) := by
  let i := w ⟨p,by omega⟩
  let j := w ⟨p+1,hp⟩
  let k := w ⟨p+2,h⟩
  let x := word3 i j k
  have E : plug w p h x = w := by
    funext t
    unfold plug
    split_ifs with e e' e''
    · exact congrArg w (show (⟨p,by omega⟩ : Fin m) = t from Fin.ext e.symm)
    · exact congrArg w (show (⟨p+1,hp⟩ : Fin m) = t from Fin.ext e'.symm)
    · exact congrArg w (show (⟨p+2,h⟩ : Fin m) = t from Fin.ext e''.symm)
    · rfl
  obtain ⟨u,_,r,s⟩ := C i j k b c
  have path (q : ℕ) (hq : q+1 < 3) (d : bad R x q hq)
      (t : ReducesTo R (rewriteAt R x q hq) u) :
      ev f (rewriteAt R w (p+q) (by omega)) = ev (f ∘ plug w p h) u := by
    have L := lift_ev R w p h x q hq f
    rw [E] at L
    rw [← L]
    apply invariant R (P := fun y => plug w p h y < w) _ _ t
    · intro y ey
      have small := lift_low R w p h x q hq d y ey
      rwa [E] at small
    · intro y hy a ha ba
      rw [lift_ev]
      exact ih _ hy _ _ (lift_bad R w p h y a ha ba)
    · intro y hy a ha ba z ez
      exact lt_trans (lift_low R w p h y a ha ba z ez) hy
  have b0 : bad R x 0 (by decide) := by
    unfold bad
    exact b
  have b1 : bad R x 1 (by decide) := by
    unfold bad
    exact c
  exact (path 0 (by decide) b0 r).trans (path 1 (by decide) b1 s).symm

lemma apart (q : ℕ) (hq : q+1 < m) (d : p+1 < q ∨ q+1 < p)
    (f : V F n m) (ih : ∀ y, y < w → stable R f y)
    (b : bad R w p hp) (c : bad R w q hq) :
    ev f (rewriteAt R w p hp) =
      ∑ a, ∑ l, ∑ i, ∑ j, cf R w p hp a l * (cf R w q hq i j *
        f (replacePair (replacePair w p hp a l) q hq i j)) := by
  rw [ev_rw]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases z : cf R w p hp a l = 0
  · simp [z]
  have e : replacePair w p hp a l ⟨q,by omega⟩ = w ⟨q,by omega⟩ := by
    simp [replacePair, show q ≠ p by omega, show q ≠ p+1 by omega]
  have e' : replacePair w p hp a l ⟨q+1,hq⟩ = w ⟨q+1,hq⟩ := by
    simp [replacePair, show q+1 ≠ p by omega, show q ≠ p by omega]
  have t : bad R (replacePair w p hp a l) q hq := by unfold bad; rw [e,e']; exact c
  rw [ih _ (smaller R w p hp b z) q hq t, ev_rw]
  simp only [cf, e, e', Finset.mul_sum]

lemma compare_rw (C : ConfluentDeg3 R) (q : ℕ) (hq : q+1 < m)
    (f : V F n m) (ih : ∀ y, y < w → stable R f y)
    (b : bad R w p hp) (c : bad R w q hq) :
    ev f (rewriteAt R w p hp) = ev f (rewriteAt R w q hq) := by
  by_cases h : q = p
  · subst q; rfl
  by_cases h' : q = p+1
  · subst q; exact overlap R w p hp C f ih hq b c
  by_cases h'' : p = q+1
  · subst p; exact (overlap R w q hq C f ih hp c b).symm
  have d : p+1 < q ∨ q+1 < p := by omega
  rw [apart R w p hp q hq d f ih b c, apart R w q hq p hp d.symm f ih c b]
  rw [← Fintype.sum_prod_type']
  conv_rhs => rw [← Fintype.sum_prod_type']
  simp_rw [← Fintype.sum_prod_type' (α₁ := Fin n) (α₂ := Fin n)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => Finset.sum_congr rfl fun ⟨a,l⟩ _ => ?_
  dsimp
  rw [mul_left_comm]
  congr 3
  funext t
  simp only [replacePair]
  split_ifs <;> first | rfl | omega

noncomputable def extendStep (g : V F n m) (x : Word n m)
    (earlier : ∀ y : Word n m, y < x → F.Carrier) : F.Carrier :=
  if h : ¬ IsNormal R x then
    let a := forbidden R x h
    ev (fun y => if e : y < x then earlier y e else 0)
      (rewriteAt R x a.choose a.choose_spec.choose)
  else g x

noncomputable def extend (g : V F n m) : V F n m :=
  wf.fix (C := fun _ => F.Carrier) (extendStep R g)

lemma extend_eq (g : V F n m) :
    extend R g w = extendStep R g w (fun y _ => extend R g y) := by
  unfold extend
  rw [WellFounded.fix_eq]

lemma extend_stable (C : ConfluentDeg3 R) (g : V F n m) :
    stable R (extend R g) w := by
  induction w using wf.induction with
  | h x ih =>
    intro q hq c
    have hn : ¬ IsNormal R x := fun h => Bool.noConfusion ((h q hq).symm.trans c)
    let a := forbidden R x hn
    let l := a.choose
    let hl := a.choose_spec.choose
    have b : bad R x l hl := a.choose_spec.choose_spec
    refine Eq.trans ?_ (compare_rw R x l hl C q hq _ ih b c)
    rw [extend_eq, extendStep, dif_pos hn]
    rw [ev_apply, ev_apply]
    apply Finset.sum_congr rfl
    intro y _
    by_cases e : y < x
    · simp only [dif_pos e]; rfl
    · have z : rewriteAt R x l hl y = 0 :=
        by_contra fun t => e (support R x l hl b y t)
      change _ * rewriteAt R x l hl y = _ * rewriteAt R x l hl y
      simp [z]

lemma vanish (C : ConfluentDeg3 R) (g : V F n m) {v : Vec F n m}
    (i : InQuadIdeal R v) : ev (extend R g) v = 0 := by
  induction i with
  | zero => exact map_zero _
  | gen x q hq b =>
    rw [rel, map_sub, ev_basis, extend_stable R x C g q hq b, sub_self]
  | add h k ih ik =>
    exact (map_add _ _ _).trans (by rw [ih, ik, add_zero])
  | scale c h ih =>
    exact (map_smul _ c _).trans (by rw [ih, smul_zero])

lemma diamond : ConfluentDeg3 R ↔ HasPBWBasis R := by
  constructor
  · intro C m
    constructor
    · intro v
      obtain ⟨u,h,r⟩ := reduce R v
      exact ⟨u,h,difference R r⟩
    · intro v hv iv
      funext x
      let g : V F n m := vecBasis F x
      have e : ev (extend R g) v = ev g v := by
        rw [ev_apply, ev_apply]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : IsNormal R y
        · rw [extend_eq, extendStep, dif_neg (not_not.mpr h)]
        · have z : v y = 0 := hv y h
          simp [z]
      have z := vanish R C g iv
      rw [e, ev_apply] at z
      rw [Finset.sum_eq_single x] at z
      · change v x = 0
        simpa [g, delta] using z
      · intro y _ h
        simp [g, delta, h]
      · simp
  · intro H i j k b c
    let x := word3 i j k
    obtain ⟨u,hu,ru⟩ := reduce R (rewriteAt R x 0 (by decide))
    obtain ⟨v,hv,rv⟩ := reduce R (rewriteAt R x 1 (by decide))
    have U : InQuadIdeal R (vecBasis F x - u) := by
      rw [← sub_add_sub_cancel _ (rewriteAt R x 0 (by decide)) _]
      exact .add (.gen x 0 (by decide) (by exact b)) (difference R ru)
    have V' : InQuadIdeal R (vecBasis F x - v) := by
      rw [← sub_add_sub_cancel _ (rewriteAt R x 1 (by decide)) _]
      exact .add (.gen x 1 (by decide) (by exact c)) (difference R rv)
    have h := subIdeal R V' U
    rw [sub_sub_sub_cancel_left] at h
    have normal : InNormalSpan R (u - v) := by
      intro y hy
      change u y - v y = 0
      have z : u y = 0 := hu y hy
      have t : v y = 0 := hv y hy
      rw [z,t,sub_zero]
    have eq : u = v := sub_eq_zero.mp ((H 3).2 _ normal h)
    subst v
    exact ⟨u,hu,ru,rv⟩

lemma single (i j : Fin n) (c : F.Carrier)
    (coef : ∀ a b, cf R w p hp a b = if a = i ∧ b = j then c else 0) :
    rewriteAt R w p hp = c • vecBasis F (replacePair w p hp i j) := by
  rw [expansion, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [coef]
    · intro b _ h
      simp [coef,h]
    · simp
  · intro a _ h
    simp [coef,h]
  · simp

lemma basicStep (b : bad R w p hp) (c : F.Carrier) {t : Vec F n m}
    (r : ReducesTo R (c • rewriteAt R w p hp) t) :
    ReducesTo R (c • vecBasis F w) t := by
  by_cases z : c = 0
  · simpa [z] using r
  refine .step ⟨w,p,hp,?_,b,?_⟩ r
  · change c * vecBasis F w w ≠ 0
    simpa [delta] using z
  · change _ = c • vecBasis F w - (c * vecBasis F w w) • relVec R w p hp
    simp [delta, rel, smul_sub]

section Graded
variable (P : Fin n → Bool) (M : Fin n → Fin n → Bool)

def weight (K : FieldData) (i j : Fin n) : K.Carrier :=
  if j.val < i.val ∧ M j i = false then gradedSign K (P i) (P j) else 0

lemma swap (K : FieldData) :
    rewriteAt (gradedCommMonomialRewrite K P M) w p hp =
    weight P M K (w ⟨p,by omega⟩) (w ⟨p+1,hp⟩) •
      vecBasis K (replacePair w p hp (w ⟨p+1,hp⟩) (w ⟨p,by omega⟩)) := by
  apply single
  intro a b
  simp only [cf, gradedCommMonomialRewrite, weight]
  split_ifs <;> first | rfl | tauto

lemma leftSwap (K : FieldData) (i j k : Fin n) :
    rewriteAt (gradedCommMonomialRewrite K P M) (word3 i j k) 0 (by decide) =
      weight P M K i j • vecBasis K (word3 j i k) := by
  rw [swap]
  have e : replacePair (word3 i j k) 0 (by decide) j i = word3 j i k := by
    funext t; fin_cases t <;> rfl
  change weight P M K i j • vecBasis K (replacePair (word3 i j k) 0 _ j i) = _
  rw [e]

lemma rightSwap (K : FieldData) (i j k : Fin n) :
    rewriteAt (gradedCommMonomialRewrite K P M) (word3 i j k) 1 (by decide) =
      weight P M K j k • vecBasis K (word3 i k j) := by
  rw [swap]
  have e : replacePair (word3 i j k) 1 (by decide) k j = word3 i k j := by
    funext t; fin_cases t <;> rfl
  change weight P M K j k • vecBasis K (replacePair (word3 i j k) 1 _ k j) = _
  rw [e]

lemma transAllowed (K : FieldData) (hc : IsIntervalClosed M) (i j k : Fin n)
    (a : (gradedCommMonomialRewrite K P M).allowed i j = true)
    (b : (gradedCommMonomialRewrite K P M).allowed j k = true) :
    (gradedCommMonomialRewrite K P M).allowed i k = true := by
  by_cases e : i = j
  · exact e.symm ▸ b
  by_cases d : j = k
  · exact d ▸ a
  simp only [gradedCommMonomialRewrite, show i.val ≠ j.val by omega,
    show j.val ≠ k.val by omega, if_false] at a b ⊢
  split at a <;> try contradiction
  split at b <;> try contradiction
  rw [if_pos (by omega)]
  cases t : M i k
  · rfl
  · rcases hc i j k (by omega) (by omega) t with h | h <;> simp_all

lemma reverseAllowed (K : FieldData) (i j : Fin n)
    (h : weight P M K i j ≠ 0) :
    (gradedCommMonomialRewrite K P M).allowed j i = true := by
  unfold weight at h
  split at h
  · rename_i e
    simp only [gradedCommMonomialRewrite, if_pos e.1,e.2,Bool.not_false]
  · contradiction

lemma graded (K : FieldData) (hc : IsIntervalClosed M) :
    ConfluentDeg3 (gradedCommMonomialRewrite K P M) := by
  let G := gradedCommMonomialRewrite K P M
  intro i j k a b
  rw [leftSwap, rightSwap]
  cases h : G.allowed i k with
  | true =>
    have u : weight P M K i j = 0 := by
      by_contra e
      exact Bool.noConfusion (b.symm.trans (transAllowed P M K hc j i k
        (reverseAllowed P M K i j e) h))
    have v : weight P M K j k = 0 := by
      by_contra e
      exact Bool.noConfusion (a.symm.trans (transAllowed P M K hc i k j
        h (reverseAllowed P M K j k e)))
    rw [u,v,zero_smul,zero_smul]
    exact ⟨0,fun _ _ => rfl,.refl _,.refl _⟩
  | false =>
    let A := weight P M K i j
    let B := weight P M K j k
    let D := weight P M K i k
    obtain ⟨u,hu,r⟩ := reduce G ((A * D * B) • vecBasis K (word3 k j i))
    refine ⟨u,hu,?_,?_⟩
    · apply basicStep G (word3 j i k) 1 (by decide) (by unfold bad; exact h)
      unfold G
      rw [rightSwap, smul_smul]
      apply basicStep G (word3 j k i) 0 (by decide) (by unfold bad; exact b)
      unfold G
      rw [leftSwap, smul_smul]
      exact r
    · apply basicStep G (word3 i k j) 0 (by decide) (by unfold bad; exact h)
      unfold G
      rw [leftSwap, smul_smul]
      apply basicStep G (word3 k i j) 1 (by decide) (by unfold bad; exact a)
      unfold G
      rw [rightSwap, smul_smul]
      change ReducesTo G ((B * D * A) • vecBasis K (word3 k j i)) u
      rw [show B * D * A = A * D * B by ring]
      exact r
end Graded

lemma follow (b : bad R w p hp) (i j : Fin n) (y : Word n m)
    (coef : ∀ a l, cf R w p hp a l = if a = i ∧ l = j then 1 else 0)
    (e : replacePair w p hp i j = y) (h : InQuadIdeal R (vecBasis F w)) :
    InQuadIdeal R (vecBasis F y) := by
  have t := subIdeal R h (.gen w p hp b)
  rw [rel, sub_sub_cancel, single R w p hp i j 1 coef, one_smul, e] at t
  exact t

lemma obstruction (K : FieldData) : ¬ HasPBWBasis (nonPBWGradedRewrite K) := by
  let G := nonPBWGradedRewrite K
  intro H
  have first : InQuadIdeal G (vecBasis K (word3 1 1 2)) := by
    have t : InQuadIdeal G (relVec G (word3 1 1 2) 0 (by decide)) :=
      .gen _ _ _ (by rfl)
    rw [rel, single G _ _ _ 0 0 0 (by
      intro a b; fin_cases a <;> fin_cases b <;> rfl), zero_smul, sub_zero] at t
    exact t
  have last : InQuadIdeal G (vecBasis K (word3 0 0 2)) := by
    apply follow G (word3 0 1 2) 1 (by decide) (by rfl) 0 2
    · intro a b; fin_cases a <;> fin_cases b <;> rfl
    · funext t; fin_cases t <;> rfl
    apply follow G (word3 1 0 2) 0 (by decide) (by rfl) 0 1
    · intro a b; fin_cases a <;> fin_cases b <;> rfl
    · funext t; fin_cases t <;> rfl
    apply follow G (word3 1 1 2) 1 (by decide) (by rfl) 0 2
    · intro a b; fin_cases a <;> fin_cases b <;> rfl
    · funext t; fin_cases t <;> rfl
    exact first
  have normal : InNormalSpan G (vecBasis K (word3 0 0 2)) := by
    intro x hx
    rw [delta, if_neg]
    · rfl
    · rintro rfl
      apply hx
      intro q hq
      have : q < 2 := by omega
      interval_cases q <;> rfl
  have e := congrFun ((H 3).2 _ normal last) (word3 0 0 2)
  rw [delta, if_pos rfl] at e
  exact K.zero_ne_one e.symm

end PBW

theorem OMA.solution : type_of% @OMA.S_mo_331657.main := by
  refine ⟨fun _ _ R => PBW.diamond R, ?_, PBW.obstruction⟩
  intro F n P M h
  have C := PBW.graded P M F h
  exact ⟨C, (PBW.diamond _).mp C⟩
