import OMAStatements.S_mo_346027
import Mathlib

open OMA.S_mo_346027
namespace FlagCalc

local instance (F : FinField) : DecidableEq F.Carrier := F.decEq
local instance (F : FinField) : DecidableEq (P1 F) := p1DecEq F

local instance (F : FinField) : Field F.Carrier :=
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI : Inv F.Carrier := ⟨fun x => if x = 0 then 0 else F.inv x⟩
  Field.ofMinimalAxioms _ F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul (by
      intro a h
      change a * (if a = 0 then 0 else F.inv a) = 1
      rw [if_neg h]
      exact F.mul_inv_cancel _ h) (if_pos rfl) F.left_distrib ⟨_, _, F.zero_ne_one⟩

variable {F : FinField}

local instance (F : FinField) : Fintype F.Carrier :=
  ⟨⟨F.elems, F.elems_nodup⟩, F.elems_complete⟩

local instance (F : FinField) : Fintype (P1 F) :=
  ⟨⟨p1Elems F, List.nodup_cons.mpr ⟨by simp, F.elems_nodup.map (fun _ _ h => P1.pt.inj h)⟩⟩,
    fun x => by change x ∈ p1Elems F; cases x <;> simp [p1Elems, F.elems_complete]⟩

lemma cardP (F : FinField) : Fintype.card (P1 F) = q F + 1 := by
  change (p1Elems F).length = _
  simp [p1Elems, q]

lemma flat {α β : Type} {l : List α} {f : α → List β} (p : β → α)
    (hl : l.Nodup) (hn : ∀ a, (f a).Nodup) (hp : ∀ a b, b ∈ f a → p b = a) :
    (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => hn a, hl.imp ?_⟩
  intro a c h b hb hc
  exact h ((hp a b hb).symm.trans (hp c b hc))

def pick (a b c d : F.Carrier) : Option (GL2 F) :=
  match F.decEq (det2 F a b c d) F.zero with
  | isTrue _ => none
  | isFalse h => some ⟨a,b,c,d,h⟩

lemma picked {a b c d : F.Carrier} {g : GL2 F} :
    pick a b c d = some g ↔ g.a = a ∧ g.b = b ∧ g.c = c ∧ g.d = d := by
  cases g with
  | mk i j k l h =>
    simp only [pick]
    split <;> simp <;> grind

lemma enum (F : FinField) : (gl2Elems F).Nodup ∧ ∀ g : GL2 F, g ∈ gl2Elems F := by
  change (F.elems.flatMap fun a => F.elems.flatMap fun b =>
    F.elems.flatMap fun c => F.elems.filterMap (pick a b c)).Nodup ∧ _
  constructor
  · apply flat GL2.a F.elems_nodup
    · intro a
      apply flat GL2.b F.elems_nodup
      · intro b
        apply flat GL2.c F.elems_nodup
        · intro c
          apply F.elems_nodup.filterMap
          intro d e g hd he
          exact (picked.mp hd).2.2.2.symm.trans (picked.mp he).2.2.2
        · simp only [List.mem_filterMap, picked]; grind
      · simp only [List.mem_flatMap, List.mem_filterMap, picked]; grind
    · simp only [List.mem_flatMap, List.mem_filterMap, picked]; grind
  · intro g
    refine List.mem_flatMap.mpr ⟨_, F.elems_complete g.a, List.mem_flatMap.mpr
      ⟨_, F.elems_complete g.b, List.mem_flatMap.mpr ⟨_, F.elems_complete g.c,
      List.mem_filterMap.mpr ⟨_, F.elems_complete g.d, ?_⟩⟩⟩⟩
    exact picked.mpr ⟨rfl,rfl,rfl,rfl⟩

local instance (F : FinField) : Fintype (GL2 F) :=
  ⟨⟨gl2Elems F, (enum F).1⟩, (enum F).2⟩

lemma det (g : GL2 F) : g.a * g.d - g.b * g.c ≠ 0 := g.det_ne_zero

def matrixEquiv (F : FinField) : GL2 F ≃ Matrix.GeneralLinearGroup (Fin 2) F.Carrier where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![g.a,g.b;g.c,g.d]
    (by simpa [Matrix.det_fin_two] using det g)
  invFun m := ⟨m.val 0 0, m.val 0 1, m.val 1 0, m.val 1 1, by
    have h := m.det.ne_zero
    change m.val.det ≠ 0 at h
    rw [Matrix.det_fin_two] at h
    exact h⟩
  left_inv g := rfl
  right_inv m := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

lemma order (F : FinField) : gl2Order F =
    (q F : ℤ) * (q F - 1 : ℤ) * (q F - 1 : ℤ) * (q F + 1 : ℤ) := by
  have h : 0 < Fintype.card F.Carrier := Fintype.card_pos
  have h' : Fintype.card F.Carrier ≤ Fintype.card F.Carrier ^ 2 := by nlinarith
  change (Fintype.card (GL2 F) : ℤ) = _
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (matrixEquiv F), Matrix.card_GL_field,
    Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card F.Carrier ^ 2),
    Nat.cast_sub h', Nat.cast_pow, Nat.cast_one, show Fintype.card F.Carrier = q F from rfl]
  ring

lemma plus (x y : F.Carrier) : F.add x y = x + y := rfl
lemma times (x y : F.Carrier) : F.mul x y = x * y := rfl
lemma minus (x : F.Carrier) : F.neg x = -x := rfl
lemma z (F : FinField) : F.zero = 0 := rfl
lemma o (F : FinField) : F.one = 1 := rfl

lemma extG {g h : GL2 F} (a : g.a = h.a) (b : g.b = h.b)
    (c : g.c = h.c) (d : g.d = h.d) : g = h := by
  cases g; cases h; congr

local instance (F : FinField) : Group (GL2 F) where
  mul := gl2Mul F
  one := gl2One F
  inv := gl2Inv F
  mul_assoc g h k := by
    change gl2Mul F (gl2Mul F g h) k = gl2Mul F g (gl2Mul F h k)
    apply extG <;> simp only [gl2Mul, plus, times] <;> ring
  one_mul g := by
    change gl2Mul F (gl2One F) g = g
    apply extG <;> simp [gl2Mul, gl2One, plus, times, z, o]
  mul_one g := by
    change gl2Mul F g (gl2One F) = g
    apply extG <;> simp [gl2Mul, gl2One, plus, times, z, o]
  inv_mul_cancel g := by
    change gl2Mul F (gl2Inv F g) g = gl2One F
    have h : (g.a * g.d - g.b * g.c) * F.inv (det2 F g.a g.b g.c g.d) = 1 :=
      F.mul_inv_cancel _ g.det_ne_zero
    apply extG <;> simp only [gl2Mul, gl2One, gl2Inv, plus, times, minus, z, o]
    · linear_combination h
    · ring
    · ring
    · linear_combination h

def X : P1 F → F.Carrier
  | .pt u => u
  | .inf => 1

def Y : P1 F → F.Carrier
  | .pt _ => 1
  | .inf => 0

def A (g : GL2 F) (p : P1 F) := g.a * X p + g.b * Y p
def B (g : GL2 F) (p : P1 F) := g.c * X p + g.d * Y p

lemma nz (g : GL2 F) (p : P1 F) (h : B g p = 0) : A g p ≠ 0 := by
  intro k
  apply det g
  cases p <;> simp [A,B,X,Y] at h k
  · linear_combination g.a * h - g.c * k
  · simp [k,h]

lemma act (g : GL2 F) (p : P1 F) :
    gl2ActP1 F g p = if B g p = 0 then P1.inf else P1.pt (A g p * F.inv (B g p)) := by
  cases p <;> simp [gl2ActP1, A, B, X, Y, plus, times, z] <;>
    split <;> simp <;> assumption

lemma atInf (g : GL2 F) (p : P1 F) : gl2ActP1 F g p = .inf ↔ B g p = 0 := by
  rw [act]; split <;> simp_all

lemma atPt (g : GL2 F) (p : P1 F) (u : F.Carrier) :
    gl2ActP1 F g p = .pt u ↔ A g p = u * B g p := by
  rw [act]
  split
  next h => simp [h, nz g p h]
  next h =>
    have e : B g p * F.inv (B g p) = 1 := F.mul_inv_cancel _ h
    rw [P1.pt.injEq]
    constructor
    · intro k; rw [← k, mul_assoc, mul_comm (F.inv _), e, mul_one]
    · intro k; rw [k, mul_assoc, e, mul_one]

lemma scale (g : GL2 F) (p : P1 F) :
    ∃ t : F.Carrier, t ≠ 0 ∧ A g p = t * X (gl2ActP1 F g p) ∧
      B g p = t * Y (gl2ActP1 F g p) := by
  cases h : gl2ActP1 F g p with
  | inf =>
    have k := (atInf g p).mp h
    exact ⟨_, nz g p k, by simp [X], by simp [Y,k]⟩
  | pt u =>
    have k := (atPt g p u).mp h
    refine ⟨B g p, fun e => ?_, by simp [X,k,mul_comm], by simp [Y]⟩
    exact nz g p e (by rw [k,e,mul_zero])

lemma idAct (p : P1 F) : gl2ActP1 F (gl2One F) p = p := by
  cases p <;> simp [atPt, atInf, A, B, X, Y, gl2One, z, o]

lemma mulAct (g h : GL2 F) (p : P1 F) :
    gl2ActP1 F (gl2Mul F g h) p = gl2ActP1 F g (gl2ActP1 F h p) := by
  obtain ⟨t, ht, a, b⟩ := scale h p
  let r := gl2ActP1 F h p
  have ha : A (gl2Mul F g h) p = t * A g r := by
    simp only [A, B, gl2Mul, plus, times, r] at a b ⊢
    linear_combination g.a * a + g.b * b
  have hb : B (gl2Mul F g h) p = t * B g r := by
    simp only [A, B, gl2Mul, plus, times, r] at a b ⊢
    linear_combination g.c * a + g.d * b
  change _ = gl2ActP1 F g r
  cases k : gl2ActP1 F g r with
  | inf => rw [atInf, hb, (atInf _ _).mp k, mul_zero]
  | pt u => rw [atPt, ha, hb, (atPt _ _ _).mp k]; ring

local instance (F : FinField) : MulAction (GL2 F) (P1 F) where
  smul := gl2ActP1 F
  one_smul := idAct
  mul_smul := mulAct

lemma frame (p r : P1 F) (h : p ≠ r) :
    ∃ g : GL2 F, g • (P1.inf : P1 F) = p ∧ g • P1.pt 0 = r := by
  have k : X p * Y r - X r * Y p ≠ 0 := by
    cases p <;> cases r <;> simp_all [X,Y,sub_eq_zero]
  let g : GL2 F := ⟨X p, X r, Y p, Y r, k⟩
  refine ⟨g, ?_, ?_⟩
  · change gl2ActP1 F g .inf = p
    dsimp [g]
    cases p <;> simp [atInf, atPt, A, B, X, Y]
  · change gl2ActP1 F g (.pt 0) = r
    dsimp [g]
    cases r <;> simp [atInf, atPt, A, B, X, Y]

lemma two (p r u v : P1 F) (h : p ≠ r) (k : u ≠ v) :
    ∃ g : GL2 F, g • p = u ∧ g • r = v := by
  obtain ⟨a, ha, hb⟩ := frame p r h
  obtain ⟨b, hc, hd⟩ := frame u v k
  refine ⟨b * a⁻¹, ?_, ?_⟩
  · rw [mul_smul, ← ha, inv_smul_smul, hc]
  · rw [mul_smul, ← hb, inv_smul_smul, hd]

lemma trans (p r : P1 F) : ∃ g : GL2 F, g • p = r := by
  have aux (x : P1 F) : ∃ y, x ≠ y := by
    cases x
    · exact ⟨.inf, by simp⟩
    · exact ⟨.pt 0, by simp⟩
  obtain ⟨_, h⟩ := aux p
  obtain ⟨_, k⟩ := aux r
  obtain ⟨g, e, _⟩ := two _ _ _ _ h k
  exact ⟨g,e⟩

lemma fold {α : Type} (l : List α) (f : α → ℤ) :
    l.foldl (fun s x => s + f x) 0 = (l.map f).sum := by
  suffices ∀ i : ℤ, l.foldl (fun s x => s + f x) i = i + (l.map f).sum by
    simpa using this 0
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_assoc]

lemma count {α : Type} (l : List α) (p : α → Bool) :
    Int.ofNat (l.filter p).length = (l.map fun x => if p x then (1 : ℤ) else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    cases p a <;> simp [add_comm]

lemma fiber (g : GL2 F) (w : WeylElt) (p : P1 F → Prop) [DecidablePred p]
    (h : ∀ x, inRelPos F w x (gl2ActP1 F g x) ↔ p x) :
    lusztigFiberCount F w g = ∑ x, if p x then (1 : ℤ) else 0 := by
  rw [lusztigFiberCount, count]
  change _ = ((p1Elems F).map (fun x => if p x then (1 : ℤ) else 0)).sum
  congr 1
  apply List.map_congr_left
  intro x _
  cases inRelPosDec F w x (gl2ActP1 F g x) with
  | isTrue e => simp [(h x).mp e]
  | isFalse e => simp [mt (h x).mpr e]

lemma sumP (f : P1 F → ℤ) : (∑ p, f p) = f .inf + ∑ u, f (.pt u) := by
  change ((p1Elems F).map f).sum = f .inf + (F.elems.map _).sum
  simp [p1Elems, Function.comp_def]

lemma ps (f : P1 F → ℤ) : p1Sum F f = ∑ p, f p := by
  rw [p1Sum, fold]; rfl

def D (x y : P1 F) : ℤ := if x = y then 1 else 0

lemma ds (p : P1 F) : (∑ x, D x p) = 1 := by simp [D]
lemma sd (p : P1 F) : (∑ x, D p x) = 1 := by simp [D]

lemma fixed (g : GL2 F) :
    lusztigFiberCount F .id g = ∑ p : P1 F, D (g • p) p := by
  exact fiber g .id (fun x => g • x = x) (fun _ => eq_comm)

lemma exc (g : GL2 F) : lusztigFiberCount F .id g + lusztigFiberCount F .s g =
    (q F : ℤ) + 1 := by
  rw [fixed, fiber g .s (fun x => x ≠ g • x) (fun _ => Iff.rfl)]
  rw [← Finset.sum_add_distrib]
  have h (p : P1 F) : D (g • p) p + (if p ≠ g • p then 1 else 0) = 1 := by
    by_cases e : g • p = p
    · simp [D,e]
    · simp [D,e,Ne.symm e]
  simp only [h]
  simp [cardP]

lemma fs (g : GL2 F) : lusztigFiberCount F .s g = (q F : ℤ) - chiSt F g := by
  unfold chiSt; have := exc g; omega

lemma invariant (h g : GL2 F) :
    lusztigFiberCount F .id (gl2Conj F h g) = lusztigFiberCount F .id g := by
  rw [fixed, fixed]
  symm
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ (fun p => ?_)
  change D (g • p) p = D ((h * g * h⁻¹) • (h • p)) (h • p)
  rw [mul_smul, inv_smul_smul, mul_smul]
  simp [D]

lemma basis (u : F.Carrier) (p : P1 F) :
    steinbergBasis F u p = D p (.pt u) - D p .inf := by
  unfold steinbergBasis D
  change _ = @ite ℤ _ (p1DecEq F p (.pt u)) 1 0 - @ite ℤ _ (p1DecEq F p .inf) 1 0
  cases p1DecEq F p (.pt u) <;> cases p1DecEq F p .inf <;> rfl

lemma preserve (g : GL2 F) (f : SteinbergSpace F) : p1Sum F (gl2ActFun F g f.val) = 0 := by
  refine Eq.trans ?_ f.property
  rw [ps, ps]
  exact Equiv.sum_comp (MulAction.toPerm (g⁻¹)) f.val

lemma sumBasis (u : F.Carrier) : p1Sum F (steinbergBasis F u) = 0 := by
  simp only [ps, basis, Finset.sum_sub_distrib, ds, sub_self]

lemma trace (g : GL2 F) : steinbergTrace F g = chiSt F g := by
  let f (p : P1 F) := D (g • p) p - D (g • P1.inf) p
  have h (u : F.Carrier) : gl2ActFun F g (steinbergBasis F u) (.pt u) = f (.pt u) := by
    rw [gl2ActFun, basis]
    change D (g⁻¹ • P1.pt u) (.pt u) - D (g⁻¹ • P1.pt u) .inf = _
    unfold f D
    simp only [inv_smul_eq_iff (g := g)]
    simp only [eq_comm]
  have e : chiSt F g = ∑ p, f p := by
    simp only [chiSt, fixed, f, Finset.sum_sub_distrib, sd]
  rw [e, sumP, show f .inf = 0 from sub_self _, zero_add, steinbergTrace, fold]
  simp_rw [h]
  rfl

lemma splitSum (g : GL2 F) :
    lusztigFiberCount F .id g = (if g.c = 0 then 1 else 0) +
      ∑ u : F.Carrier, if g.a * u + g.b = u * (g.c * u + g.d) then (1 : ℤ) else 0 := by
  rw [fixed, sumP]
  change D (gl2ActP1 F g .inf) .inf + (∑ u, D (gl2ActP1 F g (.pt u)) (.pt u)) = _
  simp [D, atInf, atPt, A, B, X, Y]

lemma poly (g : GL2 F) (x : F.Carrier) :
    charPolyEval F g x = (x - g.a) * (x - g.d) - g.b * g.c := by
  simp only [charPolyEval, det2, plus, minus, times]
  ring

lemma pairSum (a b : F.Carrier) :
    (∑ x : F.Carrier, if x = a ∨ x = b then (1 : ℤ) else 0) =
      1 + (if a = b then 0 else 1) := by
  by_cases h : a = b
  · simp [h]
  have e (x : F.Carrier) : (if x = a ∨ x = b then (1 : ℤ) else 0) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    by_cases k : x = a
    · simp [k,h]
    · simp [k]
  simp only [e, Finset.sum_add_distrib]
  simp [h]

lemma roots (g : GL2 F) (ns : ¬ isScalar F g) :
    lusztigFiberCount F .id g =
      ∑ x : F.Carrier, if charPolyEval F g x = 0 then (1 : ℤ) else 0 := by
  rw [splitSum]
  by_cases hc : g.c = 0
  · have e (x : F.Carrier) : charPolyEval F g x = 0 ↔ x = g.a ∨ x = g.d := by
      simp [poly,hc,sub_eq_zero]
    simp only [e, pairSum, hc, zero_mul, zero_add, if_true]
    by_cases ha : g.a = g.d
    · have hb : g.b ≠ 0 := fun h => ns ⟨h,hc,ha⟩
      simp [ha, mul_comm g.d, hb]
    · have h : g.d - g.a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      have k (u : F.Carrier) : g.a * u + g.b = u * g.d ↔ u = g.b / (g.d - g.a) := by
        rw [eq_div_iff h]
        constructor <;> intro t <;> linear_combination -t
      simp [k,ha]
  · rw [if_neg hc, zero_add]
    let e : Equiv.Perm F.Carrier :=
      { toFun := fun u => g.c * u + g.d
        invFun := fun x => (x - g.d) / g.c
        left_inv := fun u => by simp [hc]
        right_inv := fun x => by field_simp; ring }
    refine Fintype.sum_equiv e _ _ fun u => ?_
    have k : charPolyEval F g (e u) =
        g.c * (u * (g.c * u + g.d) - (g.a * u + g.b)) := by
      rw [poly]
      change (g.c * u + g.d - g.a) * (g.c * u + g.d - g.d) - g.b * g.c = _
      ring
    simp [k, hc, sub_eq_zero, eq_comm]

lemma scalar (g : GL2 F) (h : isScalar F g) :
    lusztigFiberCount F .id g = (q F : ℤ) + 1 := by
  obtain ⟨hb,hc,ha⟩ := h
  have card : Fintype.card F.Carrier = q F := rfl
  simp [splitSum,hb,hc,ha,z,mul_comm,card,add_comm]

lemma uni (g : GL2 F) (h : isUnipotentType F g) : lusztigFiberCount F .id g = 1 := by
  obtain ⟨ns,a,ha,k⟩ := h
  have e (x : F.Carrier) : charPolyEval F g x = 0 ↔ x = a :=
    ⟨k x, fun t => t.symm ▸ ha⟩
  simp [roots g ns,e]

lemma ss (g : GL2 F) (h : isSplitRegSS F g) : lusztigFiberCount F .id g = 2 := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  rw [poly,z] at ha hb
  have ns : ¬ isScalar F g := by
    rintro ⟨_,hc,hd⟩
    rw [z] at hc
    simp [hc,hd,sub_eq_zero] at ha hb
    exact hab (ha.trans hb.symm)
  have hk : (b - a) * (b + a - g.a - g.d) = 0 := by linear_combination hb - ha
  have hs := (mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr hab.symm)
  have e (x : F.Carrier) : charPolyEval F g x = 0 ↔ x = a ∨ x = b := by
    have k : charPolyEval F g x = (x - a) * (x - b) := by
      rw [poly]
      linear_combination ha + (x - a) * hs
    simp [k,sub_eq_zero]
  rw [roots g ns]
  simp only [e,pairSum,if_neg hab]
  norm_num

lemma ell (g : GL2 F) (h : isEllipticRegSS F g) : lusztigFiberCount F .id g = 0 := by
  have ns : ¬ isScalar F g := by
    rintro ⟨_,hc,_⟩
    apply h g.a
    simp [poly,hc,z]
  have k (x : F.Carrier) : charPolyEval F g x ≠ 0 := h x
  simp [roots g ns,k]

lemma types (g : GL2 F) :
    isScalar F g ∨ isUnipotentType F g ∨ isSplitRegSS F g ∨ isEllipticRegSS F g := by
  unfold isUnipotentType isSplitRegSS isEllipticRegSS
  by_cases hs : isScalar F g
  · exact .inl hs
  by_cases h : ∃ a, charPolyEval F g a = F.zero
  · obtain ⟨a,ha⟩ := h
    by_cases k : ∀ b, charPolyEval F g b = F.zero → b = a
    · exact .inr (.inl ⟨hs,a,ha,k⟩)
    push Not at k
    obtain ⟨b,hb,hne⟩ := k
    exact .inr (.inr (.inl ⟨b,a,hne,hb,ha⟩))
  · exact .inr (.inr (.inr (fun a ha => h ⟨a,ha⟩)))

lemma ones (F : FinField) : (∑ _ : GL2 F, (1 : ℤ)) = gl2Order F := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

lemma first (F : FinField) : (∑ g : GL2 F, lusztigFiberCount F .id g) = gl2Order F := by
  let a : P1 F := .inf
  have move (x : P1 F) : (∑ g : GL2 F, D (g • x) x) =
      ∑ g : GL2 F, D (g • a) x := by
    obtain ⟨h,hh⟩ := trans a x
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    change _ = D ((g * h) • a) x
    rw [mul_smul,hh]
  simp only [fixed]
  rw [Finset.sum_comm]
  simp only [move]
  rw [Finset.sum_comm]
  simp only [sd,ones]

lemma off (x y : P1 F) :
    (∑ g : GL2 F, (D (g • x) x * D (g • y) y - D (g • x) x * D x y)) =
    ∑ g : GL2 F, D (g • P1.inf) x * D (g • P1.pt 0) y := by
  by_cases k : x = y
  · subst y
    refine Finset.sum_congr rfl fun g _ => ?_
    have h : g • (P1.inf : P1 F) ≠ g • P1.pt 0 := by simp
    unfold D
    split_ifs <;> first | ring1 | grind
  · obtain ⟨h,ha,hb⟩ := frame x y k
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    change _ = D ((g * h) • P1.inf) x * D ((g * h) • P1.pt 0) y
    rw [mul_smul, mul_smul, ha, hb]
    simp [D,k]

lemma second (F : FinField) :
    (∑ g : GL2 F, lusztigFiberCount F .id g * lusztigFiberCount F .id g) =
      2 * gl2Order F := by
  have point (g : GL2 F) :
      lusztigFiberCount F .id g * lusztigFiberCount F .id g - lusztigFiberCount F .id g =
      ∑ x : P1 F, ∑ y : P1 F, (D (g • x) x * D (g • y) y - D (g • x) x * D x y) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sd, mul_one, ← Finset.sum_mul, fixed]
  have h : (∑ g : GL2 F, (lusztigFiberCount F .id g * lusztigFiberCount F .id g -
      lusztigFiberCount F .id g)) = gl2Order F := by
    simp only [point]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
      simp only [off]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sd, mul_one]
    rw [Finset.sum_comm]
    simp only [sd, ones]
  rw [Finset.sum_sub_distrib, first] at h
  omega

lemma moments (F : FinField) :
    (∑ g : GL2 F, chiSt F g) = 0 ∧ (∑ g : GL2 F, chiSt F g * chiSt F g) = gl2Order F := by
  simp only [chiSt, sub_mul, mul_sub, one_mul, mul_one, Finset.sum_sub_distrib,
    first, second, ones]
  constructor <;> ring

def lin (F : FinField) (a b : ℤ) (g : GL2 F) := a + b * chiSt F g

lemma inner (F : FinField) (a b c d : ℤ) :
    classInner F (lin F a b) (lin F c d) = (a*c + b*d) * gl2Order F := by
  rw [classInner,fold]
  change (∑ g, lin F a b g * lin F c d g) = _
  have e (g : GL2 F) : lin F a b g * lin F c d g =
      a*c * 1 + (a*d+b*c) * chiSt F g + b*d * (chiSt F g * chiSt F g) := by
    unfold lin; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ones, (moments F).1, (moments F).2]
  ring

lemma tEq (F : FinField) : chiTriv F = lin F 1 0 := by funext g; simp [chiTriv, lin]
lemma sEq (F : FinField) : chiSt F = lin F 0 1 := by funext g; simp [lin]
lemma fEq (F : FinField) : lusztigFiberCount F .s = lin F (q F) (-1) := by
  funext g; rw [fs]; unfold lin; ring
lemma pEq (F : FinField) : dlSplit F = lin F 1 1 := by
  funext g; simp [dlSplit,chiTriv,lin]
lemma mEq (F : FinField) : dlElliptic F = lin F 1 (-1) := by
  funext g; unfold dlElliptic chiTriv lin; ring

lemma unique (a b : ℤ) (h : ∀ g : GL2 F,
    lusztigFiberCount F .s g = a * chiTriv F g + b * chiSt F g) :
    a = (q F : ℤ) ∧ b = -1 := by
  have pos : gl2Order F ≠ 0 := by
    change (Fintype.card (GL2 F) : ℤ) ≠ 0
    exact_mod_cast Fintype.card_ne_zero
  have eq : lin F a b = lin F (q F) (-1) := by
    rw [← fEq]
    funext g
    simp [h, lin, chiTriv]
  have k (c d : ℤ) : a*c + b*d = (q F : ℤ)*c + (-1)*d := by
    apply mul_right_cancel₀ pos
    rw [← inner, ← inner, eq]
  exact ⟨by simpa using k 1 0, by simpa using k 0 1⟩

end FlagCalc

open FlagCalc

theorem OMA.solution : type_of% @OMA.S_mo_346027.main := by
  intro F
  refine ⟨⟨idAct, mulAct, ⟨(enum F).1, (enum F).2, FlagCalc.order F⟩, FlagCalc.trans, two⟩,
    ⟨preserve, sumBasis, FlagCalc.trace⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨types, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, FlagCalc.unique⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro g; unfold chiSt chiTriv; omega
  · intro g; rw [fs, chiTriv, mul_one] <;> rfl
  · intro g; rw [chiTriv, mul_one]; exact exc g
  · intro w h g
    cases w
    · exact invariant h g
    · rw [fs, fs, chiSt, chiSt, invariant]
  · intro h g; rw [chiSt, chiSt, invariant]
  · intro g h; rw [fs, chiSt, scalar g h, Int.ofNat_eq_natCast]; omega
  · intro g h; rw [fs, chiSt, uni g h, Int.ofNat_eq_natCast]; omega
  · intro g h; rw [fs, chiSt, ss g h, Int.ofNat_eq_natCast]; omega
  · intro g h; rw [fs, chiSt, ell g h, Int.ofNat_eq_natCast]; omega
  all_goals
    first
    | intro g; rw [fs, dlElliptic, chiTriv, Int.ofNat_eq_natCast]; ring
    | simp only [tEq, sEq, fEq, pEq, mEq, FlagCalc.inner, Int.ofNat_eq_natCast] <;> ring
