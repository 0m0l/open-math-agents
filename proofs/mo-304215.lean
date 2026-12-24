import OMAStatements.S_mo_304215
import Mathlib.Tactic
open CategoryTheory OMA.S_mo_304215 groupCohomology
noncomputable section
namespace Ptwo

abbrev T (G : Type) [Group G] := Rep.trivial ℤ G ℤ
abbrev Z (G : Type) [Group G] := cocycles₂ (T G)

section
variable {G : Type} [Group G]

def v (f : Z G) (g h : G) : ℤ := f (g,h)

lemma coc (f : Z G) (g h j : G) :
    v f (g*h) j + v f g h = v f h j + v f g (h*j) :=
  (mem_cocycles₂_iff _).1 f.property g h j

lemma bd (f : Z G) :
    H2π (T G) f = 0 ↔ ∃ b : G → ℤ, ∀ g h, b h - b (g*h) + b g = v f g h := by
  rw [H2π_eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, fun g h => congrFun hb (g,h)⟩
  · rintro ⟨b,hb⟩
    exact ⟨b, funext fun p => hb p.1 p.2⟩

lemma finiteVan [Fintype G] (x : H2 (T G)) : (Fintype.card G : ℤ) • x = 0 := by
  induction x using H2_induction_on with
  | _ f =>
    rw [← map_zsmul]
    apply (bd _).2
    refine ⟨fun g => ∑ j : G, v f g j, fun g h => ?_⟩
    change (∑ j : G, v f h j) - (∑ j : G, v f (g*h) j) + (∑ j : G, v f g j) =
      (Fintype.card G : ℤ) • v f g h
    have a := congrArg (fun u : G → ℤ => ∑ j : G, u j) (funext (coc f g h))
    have w : (∑ j : G, v f g (h*j)) = ∑ j : G, v f g j :=
      Equiv.sum_comp (Equiv.mulLeft h) (v f g)
    simp only [Finset.sum_add_distrib, w, Finset.sum_const, Finset.card_univ,
      zsmul_eq_mul, nsmul_eq_mul] at a ⊢
    push_cast
    linarith
end

abbrev C := Multiplicative (ZMod 2)
def r : C := Multiplicative.ofAdd 1

lemma casesC (c : C) : c = 1 ∨ c = r := by
  revert c
  decide

lemma nr : r ≠ 1 := by decide
lemma rr : r * r = 1 := by decide

lemma sq {d : ℕ} (g : inversionSpaceGroup d) (hg : g.right = r) : g * g = 1 := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, hg]
    simp [inversionHom, nr]
  · rw [SemidirectProduct.mul_right, hg, rr]; rfl

lemma first (d : ℕ) : Subsingleton (groupCohomology (T (inversionSpaceGroup d)) 1) := by
  let e := (H1IsoOfIsTrivial (T (inversionSpaceGroup d))).toLinearEquiv
  have zero (f : Additive (inversionSpaceGroup d) →+ ℤ) (g : inversionSpaceGroup d) :
      f (Additive.ofMul g) = 0 := by
    have aux (a : inversionSpaceGroup d) (ha : a.right = r) : f (Additive.ofMul a) = 0 := by
      have h := congrArg (fun z => f (Additive.ofMul z)) (sq a ha)
      change f (Additive.ofMul a + Additive.ofMul a) = f 0 at h
      rw [map_add, map_zero] at h
      omega
    rcases casesC g.right with h|h
    · let s : inversionSpaceGroup d := SemidirectProduct.inr r
      have a := aux (g*s) (by rw [SemidirectProduct.mul_right, h, one_mul]; rfl)
      change f (Additive.ofMul g + Additive.ofMul s) = 0 at a
      rwa [map_add, aux s rfl, add_zero] at a
    · exact aux g h
  constructor
  intro a b
  apply e.injective
  change (e a : Additive (inversionSpaceGroup d) →+ ℤ) = e b
  apply AddMonoidHom.ext
  intro g
  exact (zero (e a) g.toMul).trans (zero (e b) g.toMul).symm

abbrev P := inversionSpaceGroup 2
def X : P := ⟨Multiplicative.ofAdd ![1, 0], 1⟩
def Y : P := ⟨Multiplicative.ofAdd ![0, 1], 1⟩
def S : P := ⟨1,r⟩

def coord (g : P) (i : Fin 2) : ℤ := g.left.toAdd i
def bit (g : P) : ℤ := if g.right = 1 then 0 else 1
def sign (g : P) : ℤ := 1 - 2 * bit g

lemma cm (g h : P) (i : Fin 2) :
    coord (g*h) i = coord g i + sign g * coord h i := by
  unfold coord sign bit
  rw [SemidirectProduct.mul_left]
  by_cases e : g.right = 1
  · simp [e]
  · simp [inversionHom, e, sub_eq_add_neg]

lemma bm (g h : P) : bit (g*h) = bit g + sign g * bit h := by
  unfold sign bit
  rw [SemidirectProduct.mul_right]
  rcases casesC g.right with a|a <;> rcases casesC h.right with b|b <;>
    norm_num [a,b,rr,nr]

lemma sm (g h : P) : sign (g*h) = sign g * sign h := by
  unfold sign
  rw [bm]
  unfold sign
  ring

lemma xy : X * Y = Y * X := by
  apply SemidirectProduct.ext
  · simp [SemidirectProduct.mul_left, X, Y, mul_comm]
  · rfl

lemma xs : (X*S).right = r := by change 1 * r = r; exact one_mul r
lemma ys : (Y*S).right = r := by change 1 * r = r; exact one_mul r

structure Cover (f : Z P) where
  base : P
  ht : ℤ

section
variable {f : Z P}

lemma constR (f : Z P) (g : P) : v f g 1 = v f 1 1 := by
  have a := coc f g 1 1
  simp only [mul_one] at a
  omega

lemma constL (f : Z P) (g : P) : v f 1 g = v f 1 1 := by
  have a := coc f 1 1 g
  simp only [one_mul] at a
  omega

lemma ceq {a b : Cover f} (h : a.base = b.base) (k : a.ht = b.ht) : a = b := by
  cases a; cases b; congr

instance coverGroup : Group (Cover f) where
  mul a b := ⟨a.base * b.base, a.ht + b.ht + v f a.base b.base⟩
  one := ⟨1, -v f 1 1⟩
  inv a := ⟨a.base⁻¹, -v f 1 1 - a.ht - v f a.base⁻¹ a.base⟩
  mul_assoc a b c := by
    apply ceq (mul_assoc a.base b.base c.base)
    change a.ht + b.ht + v f a.base b.base + c.ht + v f (a.base*b.base) c.base =
      a.ht + (b.ht + c.ht + v f b.base c.base) + v f a.base (b.base*c.base)
    linarith [coc f a.base b.base c.base]
  one_mul a := by
    apply ceq (one_mul a.base)
    change -v f 1 1 + a.ht + v f 1 a.base = a.ht
    linarith [constL f a.base]
  mul_one a := by
    apply ceq (mul_one a.base)
    change a.ht + -v f 1 1 + v f a.base 1 = a.ht
    linarith [constR f a.base]
  inv_mul_cancel a := by
    apply ceq (inv_mul_cancel a.base)
    change -v f 1 1 - a.ht - v f a.base⁻¹ a.base + a.ht + v f a.base⁻¹ a.base = -v f 1 1
    ring

def proj (f : Z P) : Cover f →* P where
  toFun := Cover.base
  map_mul' _ _ := rfl
  map_one' := rfl

lemma liftsComm (a b : Cover f) (ha : proj f a = X) (hb : proj f b = Y)
    (h : v f X Y - v f Y X = 0) : Commute a b := by
  change a.base = X at ha
  change b.base = Y at hb
  apply ceq
  · change a.base * b.base = b.base * a.base
    rw [ha,hb,xy]
  · change a.ht + b.ht + v f a.base b.base = b.ht + a.ht + v f b.base a.base
    rw [ha,hb]
    omega

end

section
variable {H : Type} [Group H]

def reflPart (s : H) (c : C) := if c = 1 then (1 : H) else s

lemma reflMul {s : H} (hs : s*s = 1) (c d : C) :
    reflPart s (c*d) = reflPart s c * reflPart s d := by
  rcases casesC c with h|h <;> rcases casesC d with k|k <;>
    simp [reflPart,h,k,nr,rr,hs]

lemma act {s a : H} (hs : s*s = 1) (ha : a*s*(a*s) = 1) (g : P) (n : ℤ) :
    reflPart s g.right * a ^ n = a ^ (sign g * n) * reflPart s g.right := by
  by_cases e : g.right = 1
  · simp [sign,bit,e,reflPart]
  have h : MulAut.conj s a = a⁻¹ := by
    rw [MulAut.conj_apply, inv_eq_of_mul_eq_one_right hs]
    apply eq_inv_of_mul_eq_one_right
    simpa only [mul_assoc] using ha
  have t := map_zpow (MulAut.conj s) a n
  rw [h, MulAut.conj_apply, inv_zpow, mul_inv_eq_iff_eq_mul] at t
  simpa [sign,bit,e,reflPart] using t

def word (a b s : H) (g : P) :=
  a ^ coord g 0 * b ^ coord g 1 * reflPart s g.right

lemma wordMul {a b s : H} (hs : s*s = 1) (ha : a*s*(a*s) = 1)
    (hb : b*s*(b*s) = 1) (hc : Commute a b) (g h : P) :
    word a b s (g*h) = word a b s g * word a b s h := by
  unfold word
  rw [cm, cm, SemidirectProduct.mul_right, reflMul hs, zpow_add, zpow_add]
  simp only [← mul_assoc]
  rw [mul_assoc _ (reflPart s g.right) (a ^ coord h 0), act hs ha, ← mul_assoc,
    mul_assoc _ (reflPart s g.right) (b ^ coord h 1), act hs hb, ← mul_assoc,
    mul_assoc _ (b ^ coord g 1) (a ^ (sign g * coord h 0)),
    (hc.symm.zpow_zpow _ _).eq]
  simp only [mul_assoc]
end

lemma normal (g : P) : word X Y S g = g := by
  let i : Multiplicative (Fin 2 → ℤ) →* P := SemidirectProduct.inl
  have a : X = i (Multiplicative.ofAdd ![1, 0]) := rfl
  have b : Y = i (Multiplicative.ofAdd ![0, 1]) := rfl
  have t : X ^ coord g 0 * Y ^ coord g 1 = i g.left := by
    rw [a,b, ← map_zpow i, ← map_zpow i, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    change coord g 0 • (![1, 0] : Fin 2 → ℤ) + coord g 1 • (![0, 1] : Fin 2 → ℤ) = g.left.toAdd
    funext j
    fin_cases j <;> simp [coord]
  unfold word
  rw [t]
  have u : reflPart S g.right = (SemidirectProduct.inr g.right : P) := by
    rcases casesC g.right with k|k
    · simp [k,reflPart]
    · rw [k,reflPart,if_neg nr]; rfl
  rw [u]
  apply SemidirectProduct.ext <;> simp [i]

abbrev D := ℤ × ZMod 2 × ZMod 2 × ZMod 2

def parity (f : Z P) (g : P) : ZMod 2 := ↑(v f g g + v f 1 1)

def measure : Z P →+ D where
  toFun f := (v f X Y - v f Y X, parity f S, parity f (X*S), parity f (Y*S))
  map_zero' := by
    have z (g h : P) : v 0 g h = 0 := rfl
    simp [parity,z, Prod.mk_zero_zero]
  map_add' f k := by
    have a (g h : P) : v (f+k) g h = v f g h + v k g h := rfl
    simp only [parity, a, Prod.mk_add_mk, Int.cast_add]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp <;> ring

lemma liftRefl (f : Z P) (g : P) (hg : g.right = r) (hz : parity f g = 0) :
    ∃ a : Cover f, proj f a = g ∧ a*a = 1 := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  refine ⟨⟨g,-k⟩, rfl, ceq (sq g hg) ?_⟩
  change -k + -k + v f g g = -v f 1 1
  norm_num at hk
  omega

lemma splitCover (f : Z P) (hz : measure f = 0) : H2π (T P) f = 0 := by
  change (v f X Y - v f Y X, parity f S, parity f (X*S), parity f (Y*S)) =
    ((0 : ℤ), (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) at hz
  simp only [Prod.mk.injEq] at hz
  obtain ⟨s, ps, hs⟩ := liftRefl f S rfl hz.2.1
  obtain ⟨u, pu, hu⟩ := liftRefl f (X*S) xs hz.2.2.1
  obtain ⟨w, pw, hw⟩ := liftRefl f (Y*S) ys hz.2.2.2
  let a := u*s
  let b := w*s
  have pa : proj f a = X := by
    rw [show a = u*s from rfl, map_mul, pu, ps, mul_assoc, sq S rfl, mul_one]
  have pb : proj f b = Y := by
    rw [show b = w*s from rfl, map_mul, pw, ps, mul_assoc, sq S rfl, mul_one]
  have ha : a*s*(a*s) = 1 := by simp [a, mul_assoc, hs, hu]
  have hb : b*s*(b*s) = 1 := by simp [b, mul_assoc, hs, hw]
  have pm (g : P) : (word a b s g).base = g := by
    change proj f (word a b s g) = g
    have h : proj f (reflPart s g.right) = reflPart S g.right := by
      unfold reflPart
      split <;> simp [ps]
    unfold word
    rw [map_mul, map_mul, map_zpow, map_zpow, pa, pb, h]
    exact normal g
  apply (bd _).2
  refine ⟨fun g => -(word a b s g).ht, fun g h => ?_⟩
  dsimp only
  rw [wordMul hs ha hb (liftsComm a b pa pb hz.1)]
  change -(word a b s h).ht - -((word a b s g).ht + (word a b s h).ht +
    v f (word a b s g).base (word a b s h).base) + -(word a b s g).ht = _
  rw [pm,pm]
  ring

lemma measure_zero (f : Z P) (hf : H2π (T P) f = 0) : measure f = 0 := by
  obtain ⟨b,hb⟩ := (bd f).mp hf
  have hz (g : P) (hg : g.right = r) : parity f g = 0 := by
    unfold parity
    rw [← hb, ← hb, sq g hg, one_mul, show b g - b 1 + b g + (b 1 - b 1 + b 1) = 2 * b g by ring]
    simp [show (2 : ZMod 2) = 0 by decide]
  change (v f X Y - v f Y X, parity f S, parity f (X*S), parity f (Y*S)) = (0 : D)
  rw [hz S rfl, hz _ xs, hz _ ys, ← hb, ← hb, xy]
  have e : b Y - b (Y*X) + b X - (b X - b (Y*X) + b Y) = 0 := by ring
  rw [e]
  rfl

def form (n l m k : ℤ) (g h : P) : ℤ :=
  n * coord g 0 * sign g * coord h 1 +
    bit g * (l * bit h + m * coord h 0 + k * coord h 1)

lemma form_coc (n l m k : ℤ) (g h j : P) :
    form n l m k (g*h) j + form n l m k g h =
      form n l m k h j + form n l m k g (h*j) := by
  simp only [form,cm,sm,bm]
  unfold sign
  have e : bit g = 0 ∨ bit g = 1 := by unfold bit; split <;> simp
  rcases e with e|e <;> rw [e] <;> ring

def rep (n l m k : ℤ) : Z P :=
  ⟨fun p => form n l m k p.1 p.2,
    (mem_cocycles₂_iff _).2 (form_coc n l m k)⟩

lemma rep_val (n l m k : ℤ) :
    measure (rep n l m k) = (n, (l : ZMod 2), ((l+m : ℤ) : ZMod 2), ((l+k : ℤ) : ZMod 2)) := by
  have ev (g h : P) : v (rep n l m k) g h = form n l m k g h := rfl
  change (v (rep n l m k) X Y - v (rep n l m k) Y X, parity (rep n l m k) S,
    parity (rep n l m k) (X*S), parity (rep n l m k) (Y*S)) = _
  simp only [parity,ev,form,cm,bm]
  simp [sign,bit,coord,X,Y,S,nr]

lemma onto : Function.Surjective measure := by
  rintro ⟨n,l,m,k⟩
  refine ⟨rep n l.val ((m.val : ℤ) - l.val) ((k.val : ℤ) - l.val), ?_⟩
  rw [rep_val]
  simp

def classify {A B E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    (p : A →+ B) (q : A →+ E)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ a, p a = 0 ↔ q a = 0) : B ≃+ E := by
  have he : p.ker = q.ker := by
    ext x
    exact h x
  exact (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq he).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq))

def second : H2 (T P) ≃+ D := by
  let p : Z P →+ H2 (T P) := (H2π (T P)).hom.toAddMonoidHom
  have hp : Function.Surjective p := by
    intro x
    exact H2_induction_on x fun f => ⟨f, rfl⟩
  exact classify p measure hp onto fun f => ⟨measure_zero f, splitCover f⟩

lemma infiniteClass : ∃ x : H2 (T P), ∀ m : ℤ, m ≠ 0 → m • x ≠ 0 := by
  refine ⟨second.symm (1,0,0,0), fun m hm h => hm ?_⟩
  have e := congrArg second h
  rw [map_zsmul, second.apply_symm_apply, map_zero] at e
  have u := congrArg Prod.fst e
  change m • (1 : ℤ) = 0 at u
  simpa using u

end Ptwo

open Ptwo

theorem OMA.solution : type_of% @OMA.S_mo_304215.main := by
  refine ⟨?_, first, ⟨second.toIntLinearEquiv.toModuleIso⟩, ?_, infiniteClass⟩
  · intro G inst n
    exact ⟨⟨groupCohomologyIsoExt (T G) n⟩, fun Q => ⟨groupCohomologyIso (T G) n Q⟩,
      ⟨H0IsoOfIsTrivial (T G)⟩, ⟨H1IsoOfIsTrivial (T G)⟩⟩
  · intro F inst fin x
    exact finiteVan x
