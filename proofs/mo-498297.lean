import OMAStatements.S_mo_498297
import Mathlib

open OMA.S_mo_498297

namespace DiagramProof

lemma dynExt {D : DynkinDiagram} {f g : DynkinAut D}
    (h : f.toFun = g.toFun) : f = g := by
  have k : f.invFun = g.invFun := by
    funext x
    symm
    exact (f.left_inv (g.invFun x)).symm.trans (by rw [h, g.right_inv])
  cases f
  cases g
  congr

lemma satExt {S : SatakeDiagram} {f g : SatakeAut S}
    (h : f.toDynkin = g.toDynkin) : f = g := by
  cases f
  cases g
  congr

abbrev plain (V : Type) : DynkinDiagram := ⟨V, fun _ _ => 0⟩

abbrev T := Fin 3

def perm (f g : T → T) (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) :
    DynkinAut (plain T) := ⟨f, g, h, k, fun _ _ => rfl⟩

def p := perm ![0,2,1] ![0,2,1] (by decide) (by decide)
def q := perm ![1,0,2] ![1,0,2] (by decide) (by decide)
def r := perm ![1,2,0] ![2,0,1] (by decide) (by decide)
def u := perm ![2,0,1] ![1,2,0] (by decide) (by decide)
def v := perm ![2,1,0] ![2,1,0] (by decide) (by decide)
abbrev e := dynkinAutId (plain T)

def triple (d : DynkinAut (plain T)) : T × T × T :=
  (d.toFun (0 : T), d.toFun (1 : T), d.toFun (2 : T))

lemma inj {d f : DynkinAut (plain T)} (h : triple d = triple f) : d = f := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun x => x.2.1) h
  have h₃ := congrArg (fun x => x.2.2) h
  apply dynExt
  funext i
  change T at i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

lemma classify (d : DynkinAut (plain T)) :
    d = e ∨ d = p ∨ d = q ∨ d = r ∨ d = u ∨ d = v := by
  have enum : ∀ a b c : T, a ≠ b → a ≠ c → b ≠ c →
      (a,b,c) = triple e ∨ (a,b,c) = triple p ∨ (a,b,c) = triple q ∨
      (a,b,c) = triple r ∨ (a,b,c) = triple u ∨ (a,b,c) = triple v := by decide
  have hi : Function.Injective d.toFun := Function.LeftInverse.injective d.left_inv
  have h := enum (d.toFun (0 : T)) (d.toFun (1 : T)) (d.toFun (2 : T))
    (hi.ne (show (0 : T) ≠ 1 by decide)) (hi.ne (show (0 : T) ≠ 2 by decide))
    (hi.ne (show (1 : T) ≠ 2 by decide))
  simp only [← show ∀ f : DynkinAut (plain T), triple d = triple f ↔ d = f from
    fun _ => ⟨inj, fun h => congrArg triple h⟩]
  exact h

abbrev black : SatakeDiagram where
  dynkin := plain T
  isBlack := fun i : T => decide (i = 0)
  tau := id
  tau_invol _ := rfl
  tau_cartan _ _ := rfl
  tau_black _ _ := rfl

def twist : SatakeDiagram where
  dynkin := plain T
  isBlack := fun _ => false
  tau := p.toFun
  tau_invol := p.left_inv
  tau_cartan := p.map_cartan
  tau_black _ h := by cases h

def b : SatakeAut black := ⟨p, by intro i; change T at i; fin_cases i <;> rfl, fun _ => rfl⟩
def t : SatakeAut twist := ⟨p, fun _ => rfl, fun _ => rfl⟩

lemma fixed (d : DynkinAut (plain T)) (h : d.toFun (0 : T) = (0 : T)) :
    d = e ∨ d = p := by
  rcases classify d with hd | hd | hd | hd | hd | hd
  · exact .inl hd
  · exact .inr hd
  all_goals subst d; first | exact absurd h (show (1 : T) ≠ 0 by decide) | exact absurd h (show (2 : T) ≠ 0 by decide)

variable (R : RealLikeRing)

lemma az (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

lemma uniqueNeg {x y : R.carrier} (h : R.add x y = R.zero) : R.neg x = y := by
  calc
    R.neg x = R.add (R.add x y) (R.neg x) := by rw [h, R.zero_add]
    _ = y := by rw [R.add_comm x, R.add_assoc, R.add_neg_cancel, az]

lemma nn (x : R.carrier) : R.neg (R.neg x) = x :=
  uniqueNeg R (by rw [R.add_comm, R.add_neg_cancel])

lemma nz : R.neg R.zero = R.zero := uniqueNeg R (R.zero_add _)

lemma na (x y : R.carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply uniqueNeg
  rw [R.add_assoc, ← R.add_assoc y, R.add_comm y, R.add_assoc (R.neg x),
    R.add_neg_cancel, az, R.add_neg_cancel]

lemma mz (x : R.carrier) : R.mul x R.zero = R.zero := by
  have h := R.left_distrib x R.zero R.zero
  rw [R.zero_add] at h
  have k := congrArg (fun y => R.add y (R.neg (R.mul x R.zero))) h
  rw [R.add_assoc, R.add_neg_cancel, az] at k
  exact k.symm

lemma mn (x y : R.carrier) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  symm
  apply uniqueNeg
  rw [← R.left_distrib, R.add_neg_cancel, mz]

lemma nm (x y : R.carrier) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, mn, R.mul_comm y]

def integers : RealLikeRing where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  two_ne_zero := by decide
  sq_ne_neg_one a := ne_of_gt (lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (mul_self_nonneg a))

end DiagramProof

open DiagramProof

theorem OMA.solution : type_of% @OMA.S_mo_498297.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨integers, show (1 : ℤ) ≠ 0 by decide⟩, ?_⟩
  · intro S
    refine ⟨fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ h => satExt h⟩
    intro f
    exact ⟨rfl, rfl, satExt (dynExt (funext f.toDynkin.right_inv)),
      satExt (dynExt (funext f.toDynkin.left_inv))⟩
  · refine ⟨black, e, p, q, r, u, v, satakeAutId black, b, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, classify, ?_, ?_⟩
    all_goals try exact fun h => absurd (congrArg triple h) (by decide)
    · exact fun h => absurd (congrArg (fun s : SatakeAut black => triple s.toDynkin) h)
        (show triple e ≠ triple p by decide)
    · intro s
      have h := s.map_black (0 : T)
      change decide ((s.toDynkin.toFun (0 : T) : T) = 0) = true at h
      exact (fixed s.toDynkin (of_decide_eq_true h)).imp satExt satExt
  · refine ⟨twist, satakeAutId twist, t, ⟨(1 : T), show (2 : T) ≠ 1 by decide⟩, ?_, ?_⟩
    · exact fun h => absurd (congrArg (fun s : SatakeAut twist => triple s.toDynkin) h)
        (show triple e ≠ triple p by decide)
    · intro s
      have h : ∀ i : T, i = (p.toFun i : T) → i = 0 := by decide
      exact (fixed s.toDynkin (h _ (s.comm_tau (0 : T)))).imp satExt satExt
  · refine ⟨⟨plain Unit, fun _ => false, id, fun _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl⟩, fun s => satExt (dynExt (funext ?_))⟩
    intro i
    exact Subsingleton.elim (α := Unit) _ _
  · intro R
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [sl2Outer, sl2Add, na]
    · intro x y
      simp only [sl2Outer, sl2Bracket, R.left_distrib, nm, mn, nn, na]
    · intro x
      simp only [sl2Outer, nn]
    · refine ⟨(R.zero, R.one, R.zero), fun h => R.two_ne_zero ?_⟩
      have k : R.neg R.one = R.one := congrArg (fun x : Sl2 R => x.2.1) h
      simpa only [k] using R.add_neg_cancel R.one
    · intro a b c d _
      refine ⟨(R.zero, R.one, R.zero), fun h => R.sq_ne_neg_one a ?_⟩
      have k := congrArg (fun x : Sl2 R => x.2.1) h
      have mo : ∀ z, R.mul z R.one = z := fun z => by rw [R.mul_comm, R.one_mul]
      simpa only [sl2Ad, sl2Outer, mz, mo, nz, R.zero_add, az] using k
