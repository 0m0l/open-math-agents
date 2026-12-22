import OMAStatements.S_mo_488063
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Computability.StateTransition
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.MinMax
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
/-
Dependency source: https://github.com/32805433/Adian-Rabin/tree/fb4a401e8fbdba36e7b35c11fde2baa15592e185
Selected declarations from the MIT-licensed source.
MIT License

Copyright (c) 2026 Qiuyu Ren

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
namespace fG
def cw {A G : Type} [Group G] (gen : A → G) : List (A × Bool) → G
  | [] => 1
  | (a, s) :: w => (if s then gen a else (gen a)⁻¹) * cw gen w
theorem eval_append {A G : Type} [Group G] (gen : A → G) (u v : List (A × Bool)) :
    cw gen (u ++ v) = cw gen u * cw gen v := by
  induction u with
  | nil => simp [cw]
  | cons x u ih => rcases x with ⟨a, s⟩; simp [cw, ih, mul_assoc]
theorem Bn {A G : Type} [Group G] (gen : A → G) (w : List (A × Bool)) :
    cw gen (w.reverse.map (fun x => (x.1, !x.2))) = (cw gen w)⁻¹ := by
  induction w with
  | nil => simp [cw]
  | cons x w ih =>
    rcases x with ⟨a,s⟩
    cases s <;> simp [cw, eval_append, ih, mul_inv_rev, -List.map_reverse]
theorem Xq {A B G H : Type} [Group G] [Group H]
    (gen : A → G) (letters : B → H) (emb : G →* H)
    (sub : A × Bool → List (B × Bool))
    (hsub : ∀ x, cw letters (sub x) =
      emb (if x.2 then gen x.1 else (gen x.1)⁻¹))
    (w : List (A × Bool)) :
    cw letters (w.flatMap sub) = emb (cw gen w) := by
  induction w with
  | nil => simp [cw]
  | cons x w ih =>
    rcases x with ⟨a,s⟩
    rw [List.flatMap_cons, eval_append, hsub, ih, cw, map_mul]
theorem YK {n : ℕ} {G : Type} [Group G] (gen : Fin n → G)
    (w : List (Fin n × Bool)) :
    OMA.S_mo_488063.evalWord gen w = cw gen w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a,s⟩
    simpa only [OMA.S_mo_488063.evalWord, List.map_cons, List.prod_cons, cw] using
      congrArg (fun g => (if s then gen a else (gen a)⁻¹) * g) ih
theorem Eb {A : Type} {n : ℕ} (e : Fin n ≃ A)
    (R : Set (FreeGroup A)) (w : List (Fin n × Bool)) :
    cw (fun a => PresentedGroup.of (rels := R) (e a)) w =
      PresentedGroup.mk R (FreeGroup.mk (w.map fun x => (e x.1, x.2))) := by
  induction w with
  | nil => simp [cw, ← FreeGroup.one_eq_mk]
  | cons x w ih =>
    rcases x with ⟨a,s⟩
    have he : FreeGroup.mk ((e a,s) :: (w.map fun x => (e x.1, x.2))) =
        FreeGroup.mk [(e a,s)] * FreeGroup.mk (w.map fun x => (e x.1, x.2)) := rfl
    rw [cw, ih, List.map_cons, he, map_mul]
    cases s
    · have he' : FreeGroup.mk [(e a, false)] = (FreeGroup.of (e a))⁻¹ := rfl
      simp only [Bool.false_eq_true, if_false, he', map_inv]
      rfl
    · rfl
theorem represented {A : Type} {n : ℕ} (e : Fin n ≃ A) (R : Set (FreeGroup A))
    (x : PresentedGroup R) :
    ∃ w : List (Fin n × Bool),
      cw (fun a => PresentedGroup.of (rels := R) (e a)) w = x := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective R x
  obtain ⟨w⟩ := x
  refine ⟨w.map fun x => (e.symm x.1, x.2), ?_⟩
  rw [Eb, List.map_map]
  simp [Function.comp_def, Prod.mk.eta]
open CategoryTheory
end fG
end
section
namespace fG
open CategoryTheory
def wN {A : Type} (w : List (A × Bool)) : List (A × Bool) :=
  w.reverse.map (fun x => (x.1, !x.2))
def vF {A : Type} (u v : List (A × Bool)) : List (A × Bool) :=
  u ++ v ++ wN u ++ wN v
theorem UN {A H : Type} [Group H] (letters : A → H)
    (u v : List (A × Bool)) :
    cw letters (vF u v) =
      cw letters u * cw letters v *
        (cw letters u)⁻¹ * (cw letters v)⁻¹ := by
  simp only [vF, wN, eval_append, Bn]
theorem Nl {m n : ℕ} {G H : Type} [Group G] [Group H]
    (gen : Fin m → G) (letters : Fin n → H) (f : FreeGroup (Fin m) →* H) (z : H)
    (hz : ∃ v : List (Fin n × Bool), cw letters v = z)
    (hr : ∀ a, ∃ w : List (Fin n × Bool), cw letters w = f (FreeGroup.of a))
    (hiff : ∀ w : List (Fin m × Bool),
      cw gen w = 1 ↔ f (FreeGroup.mk w) * z * (f (FreeGroup.mk w))⁻¹ * z⁻¹ = 1)
    (halg : ComputablePred (fun w => cw letters w = 1)) :
    ComputablePred (fun w => cw gen w = 1) := by
  classical
  obtain ⟨vz, hvz⟩ := hz
  choose words nC using hr
  let sub : Fin m × Bool → List (Fin n × Bool) := fun x =>
    if x.2 then words x.1 else wN (words x.1)
  have hs : ∀ x, cw letters (sub x) =
      f (if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹) := by
    rintro ⟨a,s⟩
    cases s <;> simp [sub, wN, nC, Bn, -List.map_reverse]
  have hfree (w : List (Fin m × Bool)) : cw FreeGroup.of w = FreeGroup.mk w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rcases x with ⟨a,s⟩
      rw [cw, ih]
      cases s <;> rfl
  have hsub : Primrec (fun w : List (Fin m × Bool) => w.flatMap sub) :=
    Primrec.list_flatMap Primrec.id ((Primrec.dom_finite sub).comp Primrec.snd)
  have hinv : Primrec (wN (A := Fin n)) := by
    unfold wN
    apply Primrec.list_map Primrec.list_reverse
    have hb : Primrec (fun x : Fin n × Bool => (x.1, !x.2)) := Primrec.dom_finite _
    exact hb.comp Primrec.snd
  have hmap : Primrec (fun w : List (Fin m × Bool) => vF (w.flatMap sub) vz) := by
    unfold vF
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hsub (Primrec.const vz))
        (hinv.comp hsub)) (Primrec.const (wN vz))
  obtain ⟨alg, ha, aek⟩ := ComputablePred.computable_iff.mp halg
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun w => alg (vF (w.flatMap sub) vz), ha.comp hmap.to_comp, ?_⟩
  funext w
  apply propext
  rw [← congrFun aek (vF (w.flatMap sub) vz), UN, hvz,
    Xq FreeGroup.of letters f sub hs, hfree]
  exact hiff w
theorem Tz {I : Type} [SmallCategory I] [Finite I]
    (hf : ∀ i j : I, Finite (i ⟶ j)) (F : I ⥤ GrpCat.{0})
    (hf' : ∀ i : I, Finite (F.obj i)) {m : ℕ} {G : Type} [Group G] (gen : Fin m → G)
    (bad : ¬ ComputablePred (fun w => cw gen w = 1))
    (f : FreeGroup (Fin m) →* PresentedGroup (OMA.S_mo_488063.diagramRelations F))
    (z : PresentedGroup (OMA.S_mo_488063.diagramRelations F))
    (hiff : ∀ w : List (Fin m × Bool),
      cw gen w = 1 ↔ f (FreeGroup.mk w) * z * (f (FreeGroup.mk w))⁻¹ * z⁻¹ = 1) :
    ¬ (type_of% @_root_.OMA.S_mo_488063.main) := by
  intro aeF
  obtain ⟨k, number, alg⟩ := aeF I hf F hf'
  let letters := fun a : Fin k =>
    PresentedGroup.of (rels := OMA.S_mo_488063.diagramRelations F) (number a)
  have ahJ : ComputablePred (fun w => cw letters w = 1) := by
    simpa only [YK] using alg
  exact bad (Nl gen letters f z
    (represented number _ z) (fun a => represented number _ (f (FreeGroup.of a))) hiff ahJ)
end fG
end
section
namespace kA
open CategoryTheory CategoryTheory.Limits
variable {O V L : Type}
def shape (name : O → V) (loc : O → L) : MultispanShape where
  L := O
  R := V ⊕ L
  fst := Sum.inl ∘ name
  snd := Sum.inr ∘ loc
theorem abh (name : O → V) (loc : O → L)
    [Finite O] [Finite V] [Finite L] : Finite (WalkingMultispan (shape name loc)) := by
  let : Finite ((shape name loc).L ⊕ (shape name loc).R) := by
    change Finite (O ⊕ (V ⊕ L))
    infer_instance
  exact Finite.of_injective (WalkingMultispan.equiv _).toFun (WalkingMultispan.equiv _).injective
theorem aeh {J : MultispanShape.{0,0}} (a b : WalkingMultispan J) :
    Finite (a ⟶ b) := by
  rcases a with l | r <;> rcases b with l' | r'
  · infer_instance
  · let T₁ := {u : Unit // J.fst l = r'}
    let T₂ := {u : Unit // J.snd l = r'}
    let f : T₁ ⊕ T₂ → (WalkingMultispan.left l ⟶ WalkingMultispan.right r') :=
      Sum.elim (fun ⟨_, h⟩ ↦ by subst h; exact WalkingMultispan.Hom.fst l)
        (fun ⟨_, h⟩ ↦ by subst h; exact WalkingMultispan.Hom.snd l)
    refine Finite.of_surjective f ?_
    rintro (_ | _)
    · exact ⟨Sum.inl ⟨⟨⟩, rfl⟩, rfl⟩
    · exact ⟨Sum.inr ⟨⟨⟩, rfl⟩, rfl⟩
  · infer_instance
  · infer_instance
variable (name : O → V) (loc : O → L)
variable (N : V → GrpCat.{0}) (G : L → GrpCat.{0})
variable (H : O → GrpCat.{0})
variable (toName : ∀ o, H o ⟶ N (name o)) (Py : ∀ o, H o ⟶ G (loc o))
def index : MultispanIndex (shape name loc) GrpCat where
  left := H
  right := Sum.elim N G
  fst := toName
  snd := Py
abbrev diagram := (index name loc N G H toName Py).multispan
theorem Yp (o : O) (x : H o) :
    let D := diagram name loc N G H toName Py
    let r := OMA.S_mo_488063.diagramRelations D
    PresentedGroup.of (rels := r) ⟨WalkingMultispan.right (Sum.inl (name o)), toName o x⟩ =
    PresentedGroup.of (rels := r) ⟨WalkingMultispan.right (Sum.inr (loc o)), Py o x⟩ := by
  dsimp only
  let D := diagram name loc N G H toName Py
  let r := OMA.S_mo_488063.diagramRelations D
  have hf : FreeGroup.of (α := Σ j, D.obj j) ⟨WalkingMultispan.left o, x⟩ *
    (FreeGroup.of ⟨WalkingMultispan.right (Sum.inl (name o)), toName o x⟩)⁻¹ ∈ r :=
    Or.inr ⟨WalkingMultispan.left o, WalkingMultispan.right (Sum.inl (name o)), (WalkingMultispan.Hom.fst (J := shape name loc) o), x, by rfl⟩
  have hs : FreeGroup.of (α := Σ j, D.obj j) ⟨WalkingMultispan.left o, x⟩ *
    (FreeGroup.of ⟨WalkingMultispan.right (Sum.inr (loc o)), Py o x⟩)⁻¹ ∈ r :=
    Or.inr ⟨WalkingMultispan.left o, WalkingMultispan.right (Sum.inr (loc o)), (WalkingMultispan.Hom.snd (J := shape name loc) o), x, by rfl⟩
  exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem hf).symm.trans
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem hs)
theorem extensions {K : Type} [Group K] (u : ∀ v, N v →* K) (v : ∀ l, G l →* K)
    (huv : ∀ o (x : H o), u (name o) (toName o x) = v (loc o) (Py o x)) :
    let D := diagram name loc N G H toName Py
    let r := OMA.S_mo_488063.diagramRelations D
    ∃ l : PresentedGroup r →* K,
      (∀ n (x : N n),
        l (PresentedGroup.of (rels := r) ⟨WalkingMultispan.right (Sum.inl n), x⟩) = u n x) ∧
      (∀ i (x : G i),
        l (PresentedGroup.of (rels := r) ⟨WalkingMultispan.right (Sum.inr i), x⟩) = v i x) := by
  dsimp only
  let D := diagram name loc N G H toName Py
  let hom : ∀ i : WalkingMultispan (shape name loc), D.obj i →* K
    | .left o => (u (name o)).comp (toName o).hom
    | .right (.inl n) => u n
    | .right (.inr i) => v i
  have hnat (i j : WalkingMultispan (shape name loc)) (a : i ⟶ j) (x : D.obj i) :
      hom i x = hom j (D.map a x) := by
    change WalkingMultispan.Hom i j at a
    cases a with
    | id i => rfl
    | fst o => rfl
    | snd o => exact huv o x
  let f : (Σ j, D.obj j) → K := fun z => hom z.1 z.2
  have Hrel : ∀ r ∈ OMA.S_mo_488063.diagramRelations D, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with ⟨i,x,y,rfl⟩ | ⟨i,j,a,x,rfl⟩
    · simp [f]
    · simp [f, hnat i j a x]
  refine ⟨PresentedGroup.toGroup Hrel, ?_, ?_⟩
  · intro n x
    exact PresentedGroup.toGroup.of Hrel
  · intro i x
    exact PresentedGroup.toGroup.of Hrel
end kA
end
section
namespace kA
def wQ {G : Type} [Group G] (g : G) (hg : g * g = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := if x.toAdd = 0 then 1 else g
  map_one' := by simp
  map_mul' := by
    intro x y
    change (if x.toAdd + y.toAdd = 0 then 1 else g) =
      (if x.toAdd = 0 then 1 else g) * (if y.toAdd = 0 then 1 else g)
    generalize x.toAdd = a
    generalize y.toAdd = b
    fin_cases a <;> fin_cases b
    · change (if (0 : ZMod 2) + 0 = 0 then 1 else g) =
        (if (0 : ZMod 2) = 0 then 1 else g) * (if (0 : ZMod 2) = 0 then 1 else g)
      simp
    · change (if (0 : ZMod 2) + 1 = 0 then 1 else g) =
        (if (0 : ZMod 2) = 0 then 1 else g) * (if (1 : ZMod 2) = 0 then 1 else g)
      simp
    · change (if (1 : ZMod 2) + 0 = 0 then 1 else g) =
        (if (1 : ZMod 2) = 0 then 1 else g) * (if (0 : ZMod 2) = 0 then 1 else g)
      simp
    · change (if (1 : ZMod 2) + 1 = 0 then 1 else g) =
        (if (1 : ZMod 2) = 0 then 1 else g) * (if (1 : ZMod 2) = 0 then 1 else g)
      simp [show (1 : ZMod 2) + 1 = 0 by decide, hg]
theorem qo {G : Type} [Group G] (g : G) (hg : g * g = 1) :
    wQ g hg (Multiplicative.ofAdd (1 : ZMod 2)) = g := by
  change (if (1 : ZMod 2) = 0 then 1 else g) = g
  rw [if_neg (by decide)]
end kA
end
section
namespace jA
variable {G : Type*} [Group G]
def cyc {n : ℕ} (x : G) (hx : x ^ n = 1) : Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
    ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
      change Additive.ofMul (x ^ (n : ℤ)) = Additive.ofMul 1
      simpa using congrArg Additive.ofMul hx⟩)
theorem aef {n : ℕ} (x : G) (hx : x ^ n = 1) (i : ℤ) :
    cyc x hx (Multiplicative.ofAdd (i : ZMod n)) = x ^ i := by
  change Additive.toMul (ZMod.lift n _ (i : ZMod n)) = _
  rw [ZMod.lift_coe]
  rfl
theorem afH {n : ℕ} (x : G) (hx : x ^ n = 1) :
    cyc x hx (Multiplicative.ofAdd (1 : ZMod n)) = x := by
  simpa using aef x hx 1
def ahk {n : ℕ} (x b : G) (hx : x ^ n = 1) (hb : b * b = 1)
    (hconj : b * x * b⁻¹ = x⁻¹) : DihedralGroup n →* G := by
  let F := fun i : ZMod n => cyc x hx (Multiplicative.ofAdd i)
  have Fa (i j : ZMod n) : F (i+j) = F i * F j := (cyc x hx).map_mul _ _
  have Fz : F 0 = 1 := (cyc x hx).map_one
  have ahG (i j : ZMod n) : F (j-i) = (F i)⁻¹ * F j := by
    rw [show j - i = -i + j by abel, Fa]
    congr 1
    exact (cyc x hx).map_inv _
  have Fbc (i : ZMod n) : b * F i * b⁻¹ = (F i)⁻¹ := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    dsimp [F]
    rw [aef]
    change MulAut.conj b (x ^ z) = _
    rw [map_zpow]
    change (b * x * b⁻¹) ^ z = _
    rw [hconj, inv_zpow]
  have agr (i : ZMod n) : F i * b = b * (F i)⁻¹ := by
    calc F i * b = b * (b * F i * b⁻¹) * b * b := by
           rw [show b * (b * F i * b⁻¹) * b * b = (b*b) * (F i * (b⁻¹*b)) * b by group]
           simp [hb]
         _ = b * (F i)⁻¹ := by rw [Fbc]; simp only [mul_assoc, hb, mul_one]
  refine { toFun := fun d => match d with | .r i => F i | .sr i => b * F i,
           map_one' := Fz, map_mul' := ?_ }
  intro d e
  cases d <;> cases e <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
    DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  · exact Fa _ _
  · rw [ahG, ← mul_assoc, ← agr, mul_assoc]
  · rw [Fa, mul_assoc]
  · rw [ahG, mul_assoc b, ← mul_assoc (F _) b, agr]
    simp only [← mul_assoc, hb, one_mul]
def ZD {n : ℕ} (a b : G) (ha : a * a = 1) (hb : b * b = 1)
    (h : (b * a) ^ n = 1) : DihedralGroup n →* G :=
  ahk (b * a) b h hb (by
    have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
    rw [mul_inv_rev, ha', hb', ← mul_assoc, hb, one_mul])
@[simp] theorem ZE {n : ℕ} (a b : G) (ha : a*a=1) (hb : b*b=1)
    (h : (b*a)^n=1) : ZD a b ha hb h (.sr 1) = a := by
  change b * cyc (b*a) h (Multiplicative.ofAdd 1) = _
  rw [afH, ← mul_assoc, hb, one_mul]
@[simp] theorem acD {n : ℕ} (a b : G) (ha : a*a=1) (hb : b*b=1)
    (h : (b*a)^n=1) : ZD a b ha hb h (.sr 0) = b := by
  change b * cyc (b*a) h (Multiplicative.ofAdd 0) = _
  rw [show Multiplicative.ofAdd (0 : ZMod n) = 1 by rfl, map_one, mul_one]
def afk (a b : G) (ha : a*a=1) (hb : b*b=1) (hab : Commute a b) :
    DihedralGroup 2 →* G :=
  ZD a b ha hb (by rw [hab.symm.mul_pow, pow_two, pow_two, ha, hb, mul_one])
end jA
end
section
namespace GW
theorem Nh {A H : Type} [Group H]
    (R : Set (FreeGroup A)) (f : FreeGroup A →* H) (z s : H)
    (hinv : s * s = 1)
    (cross : ∀ a b, Commute (f (FreeGroup.of a)) (s * f (FreeGroup.of b) * s))
    (aee : ∀ b, Commute z (s * f (FreeGroup.of b) * s))
    (rel : ∀ r ∈ R, Commute (f r) s)
    {w : FreeGroup A} (hw : PresentedGroup.mk R w = 1) : Commute (f w) z := by
  let g : FreeGroup A →* H := (MulAut.conj s).toMonoidHom.comp f
  have hg (u : FreeGroup A) : g u = s * f u * s := by
    have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right hinv
    change s * f u * s⁻¹ = _
    rw [hs]
  have hall {y : H} (hy : ∀ b, Commute y (g (FreeGroup.of b))) (u : FreeGroup A) :
      Commute y (g u) := by
    let C := (Subgroup.centralizer ({y} : Set H)).comap g
    have hc : Subgroup.closure (Set.range (FreeGroup.of : A → FreeGroup A)) ≤ C :=
      (Subgroup.closure_le _).mpr (by
        rintro _ ⟨b, rfl⟩
        change g (FreeGroup.of b) ∈ Subgroup.centralizer ({y} : Set H)
        simpa [Subgroup.mem_centralizer_iff, Commute, SemiconjBy] using hy b)
    rw [FreeGroup.closure_range_of] at hc
    have ht : u ∈ C := hc (Subgroup.mem_top u)
    change g u ∈ Subgroup.centralizer ({y} : Set H) at ht
    simpa [Subgroup.mem_centralizer_iff, Commute, SemiconjBy] using ht
  have adu (u v : FreeGroup A) : Commute (f u) (g v) := by
    let C := (Subgroup.centralizer ({g v} : Set H)).comap f
    have hc : Subgroup.closure (Set.range (FreeGroup.of : A → FreeGroup A)) ≤ C :=
      (Subgroup.closure_le _).mpr (by
        rintro _ ⟨a, rfl⟩
        change f (FreeGroup.of a) ∈ Subgroup.centralizer ({g v} : Set H)
        have h := (hall (fun b => by rw [hg]; exact cross a b) v).symm
        simpa [Subgroup.mem_centralizer_iff, Commute, SemiconjBy] using h)
    rw [FreeGroup.closure_range_of] at hc
    have ht : u ∈ C := hc (Subgroup.mem_top u)
    change f u ∈ Subgroup.centralizer ({g v} : Set H) at ht
    have h : Commute (g v) (f u) := by
      simpa [Subgroup.mem_centralizer_iff, Commute, SemiconjBy] using ht
    exact h.symm
  let C := (Subgroup.centralizer (Set.range f ∪ {z})).comap f
  have comm (u : FreeGroup A) (hu : u ∈ C) (t : H) (ht : t ∈ Set.range f ∪ {z}) :
      Commute (f u) t := by
    change f u ∈ Subgroup.centralizer (Set.range f ∪ {z}) at hu
    exact (Subgroup.mem_centralizer_iff.mp hu t ht).symm
  let : C.Normal := ⟨fun u hu v => by
    have he : f (v * u * v⁻¹) = f u := by
      simp only [map_mul, map_inv]
      rw [(comm u hu (f v) (Or.inl ⟨v, rfl⟩)).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
    change f (v * u * v⁻¹) ∈ Subgroup.centralizer _
    rw [he]
    exact hu⟩
  have hR : R ⊆ C := by
    intro r hr
    change f r ∈ Subgroup.centralizer _
    have he : g r = f r := by
      rw [hg, (rel r hr).symm.eq, mul_assoc, hinv, mul_one]
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    rw [← he]
    rcases ht with ⟨u, rfl⟩ | ht
    · exact (adu u r).eq
    · have ht' : t = z := ht
      subst t
      exact (hall (fun b => by rw [hg]; exact aee b) r).eq
  exact comm w (Subgroup.normalClosure_le_normal hR (PresentedGroup.mk_eq_one_iff.mp hw))
    z (Or.inr rfl)
end GW
end
section
namespace PS
variable {G : Type*} [Group G]
def orbit (g : G) : Setoid G where
  r x y := ∃ j : ℤ, g ^ j * x = y
  iseqv := ⟨fun x => ⟨0, by simp⟩, by
    rintro x y ⟨j, rfl⟩
    exact ⟨-j, by rw [← mul_assoc, ← zpow_add]; simp⟩, by
    rintro x y z ⟨j, rfl⟩ ⟨i, rfl⟩
    exact ⟨i+j, by rw [zpow_add, mul_assoc]⟩⟩
noncomputable def rep (g x : G) : G := (Quotient.mk (orbit g) x).out
theorem rep_spec (g x : G) : ∃ j : ℤ, g ^ j * rep g x = x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orbit g) x))
theorem afB (g x : G) (j : ℤ) : rep g (g ^ j * rep g x) = rep g x := by
  unfold rep
  apply congrArg Quotient.out
  exact (Quotient.sound (s := orbit g) (show ∃ i : ℤ,
    g ^ i * (Quotient.mk (orbit g) x).out = g ^ j * (Quotient.mk (orbit g) x).out
    from ⟨j,rfl⟩)).symm.trans (Quotient.out_eq _)
noncomputable def flip (g x : G) : G :=
  g ^ (-(Classical.choose (rep_spec g x))) * rep g x
theorem abj (g x : G) (j : ℤ) :
    flip g (g ^ j * rep g x) = g ^ (-j) * rep g x := by
  let i := Classical.choose (rep_spec g (g ^ j * rep g x))
  have he : g ^ i * rep g (g ^ j * rep g x) = g ^ j * rep g x :=
    Classical.choose_spec (rep_spec g (g ^ j * rep g x))
  rw [afB] at he
  have hv := mul_right_cancel he
  change g ^ (-i) * rep g (g ^ j * rep g x) = g ^ (-j) * rep g x
  rw [afB, zpow_neg, zpow_neg, hv]
theorem CJ (g : G) : Function.Involutive (flip g) := by
  intro x
  obtain ⟨j,h⟩ := rep_spec g x
  have f : flip g x = g ^ (-j) * rep g x :=
    (congrArg (flip g) h.symm).trans (abj g x j)
  rw [f, abj, neg_neg, h]
theorem aci (g x : G) :
    flip g (g * x) = g⁻¹ * flip g x := by
  obtain ⟨j,h⟩ := rep_spec g x
  have e : g * x = g ^ (1+j : ℤ) * rep g x := by
    rw [zpow_add, zpow_one, mul_assoc, h]
  have f : flip g x = g ^ (-j) * rep g x :=
    (congrArg (flip g) h.symm).trans (abj g x j)
  rw [e, abj, f, ← mul_assoc, ← zpow_neg_one, ← zpow_add]
  congr 2
  omega
noncomputable def aar (g : G) : Equiv.Perm G :=
  (CJ g).toPerm _
theorem acY (g : G) :
    ∃ p q : Equiv.Perm G, p * p = 1 ∧ q * q = 1 ∧
      p * q = Equiv.mulLeft g := by
  let p : Equiv.Perm G := aar g
  let q : Equiv.Perm G := p * Equiv.mulLeft g
  refine ⟨p, q, ?_, ?_, ?_⟩
  · ext x
    exact CJ g x
  · ext x
    change flip g (g * flip g (g * x)) = x
    rw [aci g (flip g (g*x)), CJ g (g*x), inv_mul_cancel_left]
  · ext x
    exact CJ g (g * x)
end PS
end
section
namespace oc
variable {X : Type*}
def first : Equiv.Perm X →* Equiv.Perm (Bool × X) where
  toFun p :=
    { toFun := fun (b,x) => (b, bif b then x else p x)
      invFun := fun (b,x) => (b, bif b then x else p.symm x)
      left_inv := by rintro ⟨b,x⟩; cases b <;> simp
      right_inv := by rintro ⟨b,x⟩; cases b <;> simp }
  map_one' := by ext ⟨b,x⟩ <;> cases b <;> rfl
  map_mul' p q := by ext ⟨b,x⟩ <;> cases b <;> rfl
def swap : Equiv.Perm (Bool × X) where
  toFun := fun (b,x) => (!b,x)
  invFun := fun (b,x) => (!b,x)
  left_inv := by rintro ⟨b,x⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,x⟩; cases b <;> rfl
def second : Equiv.Perm X →* Equiv.Perm (Bool × X) :=
  (MulAut.conj swap).toMonoidHom.comp first
theorem aei : Function.Injective (@first X) := by
  intro p q h
  ext x
  exact congrArg (fun v : Equiv.Perm (Bool × X) => (v (false,x)).2) h
theorem abM : (swap : Equiv.Perm (Bool × X)) * swap = 1 := by
  ext ⟨b,x⟩ <;> cases b <;> rfl
theorem swap_inv : (swap : Equiv.Perm (Bool × X))⁻¹ = swap :=
  inv_eq_of_mul_eq_one_right abM
theorem cross (p q : Equiv.Perm X) : Commute (first p) (second q) := by
  change first p * second q = second q * first p
  ext ⟨b,x⟩ <;> cases b <;> rfl
theorem adX (p : Equiv.Perm X) : swap * first p * swap = second p := by
  change swap * first p * swap = swap * first p * swap⁻¹
  rw [swap_inv]
theorem ace (p : Equiv.Perm X) : Commute (first p) swap ↔ p = 1 := by
  constructor
  · intro h
    ext x
    exact (congrArg (fun v : Equiv.Perm (Bool × X) => (v (false,x)).2) h.eq).symm
  · rintro rfl
    rw [map_one]
    exact Commute.one_left _
theorem adY (p q : Equiv.Perm X) :
    (first q * swap * (first q)⁻¹) * first p * (first q * swap * (first q)⁻¹)⁻¹ =
      second (q⁻¹ * p * q) := by
  have Vf : second (q⁻¹ * p * q) =
      swap * ((first q)⁻¹ * first p * first q) * swap⁻¹ := by
    change swap * first (q⁻¹*p*q) * swap⁻¹ = _
    rw [map_mul, map_mul, map_inv]
  have hc := cross q (q⁻¹ * p * q)
  rw [Vf] at hc ⊢
  calc
    _ = first q * (swap * ((first q)⁻¹ * first p * first q) * swap⁻¹) * (first q)⁻¹ := by group
    _ = _ := by rw [hc.eq]; group
theorem adA (q : Equiv.Perm X) :
    (first q * swap * (first q)⁻¹) * (first q * swap * (first q)⁻¹) = 1 := by
  calc
    _ = first q * (swap * swap) * (first q)⁻¹ := by group
    _ = _ := by rw [abM]; simp
theorem Ut (p q : Equiv.Perm X) (hp : p*p=1) :
    ((first q * swap * (first q)⁻¹) * first p) ^ 4 = 1 := by
  let t := first q * swap * (first q)⁻¹
  let a := first p
  have ha : a*a=1 := by
    change first p * first p = 1
    rw [← map_mul, hp, map_one]
  have ht : t*t=1 := adA q
  have hti : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  have hc : Commute (t*a*t) a := by
    rw [← hti]
    change Commute (t * a * t⁻¹) a
    rw [show t*a*t⁻¹=second (q⁻¹ * p * q) from adY p q]
    exact (cross p _).symm
  have hb : (t*a*t)*(t*a*t) = 1 := by
    calc
      _ = t * (a * (t*t) * a) * t := by group
      _ = 1 := by simp [ht,ha]
  change (t*a)^4 = 1
  rw [show (4:ℕ)=2*2 by decide, pow_mul, show (t*a)^2 = (t*a*t)*a by rw [pow_two, mul_assoc (t*a) t a], hc.mul_pow, pow_two, pow_two, hb, ha, mul_one]
end oc
end
section
namespace Ou
open fG
variable {A H : Type} [Group H]
def expand (w : List (A × Bool)) : List (A × Bool) :=
  w.flatMap (fun a => if a.2 then [(a.1,false),(a.1,true)] else [(a.1,true),(a.1,false)])
def product (symbol : A → H) (w : List A) : H := (w.map symbol).prod
theorem Um (symbol : A × Bool → H) (inv : ∀ a, symbol a * symbol a = 1)
    (w : List (A × Bool)) :
    product symbol (expand w) = cw (fun a => symbol (a,false) * symbol (a,true)) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a,b⟩
    have h₀ : (symbol (a,false))⁻¹ = symbol (a,false) := inv_eq_of_mul_eq_one_right (inv _)
    have h₁ : (symbol (a,true))⁻¹ = symbol (a,true) := inv_eq_of_mul_eq_one_right (inv _)
    cases b <;>
      simp [expand, cw, product, mul_inv_rev, h₀, h₁, mul_assoc,
        show ((w.flatMap fun a => if a.2 then [(a.1,false),(a.1,true)] else [(a.1,true),(a.1,false)]).map symbol).prod =
          _ from ih]
def pref (symbol : A → H) (w : List A) (i : ℕ) : H :=
  product symbol (w.take i).reverse
def step (symbol : A → H) (s : H) (w : List A) (i : ℕ) : H :=
  pref symbol w i * s * (pref symbol w i)⁻¹
@[simp] theorem step_zero (symbol : A → H) (s : H) (w : List A) : step symbol s w 0 = s :=
  by simp [step, pref, product]
theorem ZF (symbol : A → H) (w : List A) (i : ℕ) (hi : i < w.length) :
    pref symbol w (i+1) = symbol w[i] * pref symbol w i := by
  rw [pref, List.take_succ_eq_append_getElem hi, List.reverse_append]
  rfl
theorem aeI (symbol : A → H) (inv : ∀ a, symbol a * symbol a = 1)
    (s : H) (w : List A) (i : ℕ) (hi : i < w.length) :
    step symbol s w (i+1) = symbol w[i] * step symbol s w i * symbol w[i] := by
  have hx := inv_eq_of_mul_eq_one_right (inv w[i])
  simp only [step, ZF symbol w i hi, mul_inv_rev, hx]
  group
theorem adW (symbol : A → H) (s : H) (w : List A) :
    step symbol s w.reverse w.reverse.length =
      product symbol w * s * (product symbol w)⁻¹ := by
  unfold step pref
  rw [List.take_length, List.reverse_reverse]
theorem aeU (symbol : A → H) (inv : ∀ a, symbol a * symbol a = 1)
    (s : H) (w : List A) (c : ℕ → H) (h0 : c 0 = s)
    (h : ∀ i (hi : i < w.length), c (i+1) = symbol w[i] * c i * symbol w[i]) :
    ∀ i ≤ w.length, c i = step symbol s w i := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    rw [h i (by omega), ih (by omega), aeI symbol inv s w i (by omega)]
end Ou
end
section
namespace Gt
open oc
def regular (G : Type) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' a b := by ext x; exact mul_assoc a b x
theorem XG (G : Type) [Group G] : Function.Injective (regular G) := by
  intro a b h
  simpa [regular] using congrArg (fun p : Equiv.Perm G => p 1) h
theorem detects {A H : Type} [Group H]
    (R : Set (FreeGroup A)) (f : FreeGroup A →* H) (z s : H)
    (hinv : s * s = 1)
    (agw : ∀ a b, Commute (f (FreeGroup.of a)) (s * f (FreeGroup.of b) * s))
    (aee : ∀ b, Commute z (s * f (FreeGroup.of b) * s))
    (rel : ∀ r ∈ R, Commute (f r) s)
    (model : H →* Equiv.Perm (Bool × (Bool × PresentedGroup R)))
    (aeC : ∀ a, model (f (FreeGroup.of a)) =
      first (first (regular (PresentedGroup R) (PresentedGroup.of a))))
    (aeD : model z = first swap) (w : FreeGroup A) :
    PresentedGroup.mk R w = 1 ↔ Commute (f w) z := by
  refine ⟨GW.Nh R f z s hinv agw aee rel, ?_⟩
  intro hw
  have hm := hw.map model
  rw [aeD] at hm
  let m := first.comp (first.comp ((regular (PresentedGroup R)).comp (PresentedGroup.mk R)))
  have he : model.comp f = m := by
    apply FreeGroup.ext_hom
    exact aeC
  change Commute ((model.comp f) w) (first swap) at hm
  rw [he] at hm
  change Commute (first (first (regular _ (PresentedGroup.mk R w)))) (first swap) at hm
  have hm' : Commute (first (regular _ (PresentedGroup.mk R w))) swap := by
    apply aei
    rw [map_mul, map_mul]
    exact hm.eq
  apply XG (PresentedGroup R)
  rw [map_one]
  exact (ace _).mp hm'
theorem aag {H : Type} [Group H] (x y : H) :
    x * y * x⁻¹ * y⁻¹ = 1 ↔ Commute x y := by
  change _ ↔ x * y = y * x
  constructor
  · intro h
    calc
      x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by simp [h]
  · intro h
    rw [h]
    group
end Gt
end
section
namespace pU
open CategoryTheory CategoryTheory.Limits
open kA
structure Constraint (S : Type) where
  a : S
  b : S
  c : Option S
namespace Constraint
variable {S : Type}
def modulus (r : Constraint S) : ℕ := if r.c.isSome then 4 else 2
instance (r : Constraint S) : NeZero r.modulus := ⟨by unfold modulus; split <;> decide⟩
def name (r : Constraint S) (s : Fin 3) : S :=
  if s = 0 then r.a else if s = 1 then r.b else r.c.getD r.a
def point (r : Constraint S) (s : Fin 3) : DihedralGroup r.modulus :=
  .sr (if s = 0 then 1 else if s = 1 then 0 else if r.c.isSome then 2 else 1)
theorem FQ (r : Constraint S) (s : Fin 3) :
    r.point s * r.point s = 1 := DihedralGroup.sr_mul_self _
end Constraint
abbrev C2 := Multiplicative (ZMod 2)
abbrev gen : C2 := Multiplicative.ofAdd (1 : ZMod 2)
variable {S R : Type} (rs : R → Constraint S)
def selected (o : R × Fin 3) : S := (rs o.1).name o.2
abbrev indexType := WalkingMultispan (kA.shape (selected rs) (Prod.fst : R × Fin 3 → R))
def D : indexType rs ⥤ GrpCat.{0} :=
  kA.diagram (selected rs) Prod.fst
    (fun _ => GrpCat.of C2) (fun i => GrpCat.of (DihedralGroup (rs i).modulus))
    (fun _ => GrpCat.of C2) (fun _ => 𝟙 _)
    (fun o => GrpCat.ofHom (wQ ((rs o.1).point o.2) ((rs o.1).FQ o.2)))
instance [Finite R] [Finite S] : Finite (indexType rs) :=
  kA.abh _ _
instance (x y : indexType rs) : Finite (x ⟶ y) := kA.aeh x y
theorem afK (j : indexType rs) : Finite ((D rs).obj j) := by
  rcases j with o | (s | r)
  · change Finite C2; infer_instance
  · change Finite C2; infer_instance
  · change Finite (DihedralGroup (rs r).modulus); infer_instance
abbrev rels := OMA.S_mo_488063.diagramRelations (D rs)
abbrev P := PresentedGroup (rels rs)
def named (s : S) : P rs :=
  PresentedGroup.of (rels := rels rs) ⟨WalkingMultispan.right (Sum.inl s), gen⟩
def NG (r : R) (x : DihedralGroup (rs r).modulus) : P rs :=
  PresentedGroup.of (rels := rels rs) ⟨WalkingMultispan.right (Sum.inr r), x⟩
theorem OV (r : R) (s : Fin 3) :
    named rs ((rs r).name s) = NG rs r ((rs r).point s) := by
  have h := kA.Yp (selected rs) Prod.fst
    (fun _ => GrpCat.of C2) (fun i => GrpCat.of (DihedralGroup (rs i).modulus))
    (fun _ => GrpCat.of C2) (fun _ => 𝟙 _)
    (fun o => GrpCat.ofHom (wQ ((rs o.1).point o.2) ((rs o.1).FQ o.2)))
    (r,s) gen
  dsimp only at h
  change named rs ((rs r).name s) = NG rs r
    (wQ ((rs r).point s) ((rs r).FQ s) gen) at h
  simpa only [qo] using h
private theorem acL (i : indexType rs) (x y : (D rs).obj i) :
    PresentedGroup.of (rels := rels rs) ⟨i,x⟩ *
      PresentedGroup.of (rels := rels rs) ⟨i,y⟩ =
      PresentedGroup.of (rels := rels rs) ⟨i,x*y⟩ := by
  have h : FreeGroup.of (α := Σ i : indexType rs, (D rs).obj i) ⟨i,x⟩ *
      FreeGroup.of ⟨i,y⟩ * (FreeGroup.of ⟨i,x*y⟩)⁻¹ ∈ rels rs := Or.inl ⟨i,x,y,rfl⟩
  simpa only [map_mul, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem h
def table (i : indexType rs) : (D rs).obj i →* P rs where
  toFun x := PresentedGroup.of ⟨i,x⟩
  map_one' := by
    have h : PresentedGroup.of (rels := rels rs) ⟨i,1⟩ * PresentedGroup.of ⟨i,1⟩ =
        1 * PresentedGroup.of ⟨i,1⟩ := by rw [acL, one_mul]; rfl
    exact mul_right_cancel h
  map_mul' x y := (acL rs i x y).symm
theorem acA (s : S) : named rs s * named rs s = 1 := by
  let h := table rs (WalkingMultispan.right (Sum.inl s))
  change h gen * h gen = 1
  calc h gen * h gen = h (gen * gen) := (h.map_mul gen gen).symm
    _ = h 1 := congrArg h (show gen * gen = 1 by decide)
    _ = 1 := h.map_one
private theorem a_eq (r : R) :
    named rs (rs r).a = NG rs r (.sr 1) :=
  OV rs r 0
private theorem b_eq (r : R) :
    named rs (rs r).b = NG rs r (.sr 0) :=
  OV rs r 1
private theorem c_eq (r : R) (c : S) (hc : (rs r).c = some c) :
    named rs c = NG rs r (.sr 2) := by
  have h := OV rs r 2
  simpa [Constraint.name, Constraint.point, hc] using h
private theorem adU (r : Constraint S) (h : r.c = none) :
    Commute (DihedralGroup.sr (1 : ZMod r.modulus)) (.sr 0) := by
  cases r with
  | mk a b c =>
    cases h
    change DihedralGroup.sr (1 : ZMod 2) * .sr 0 = .sr 0 * .sr 1
    decide
private theorem aeH (n : ℕ) :
    DihedralGroup.sr (1 : ZMod n) * .sr 0 * .sr 1 = .sr 2 := by
  rw [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
  congr 1
  ring
theorem commutes (r : R) (h : (rs r).c = none) :
    Commute (named rs (rs r).a) (named rs (rs r).b) := by
  let f : DihedralGroup (rs r).modulus →* P rs := table rs (WalkingMultispan.right (Sum.inr r))
  have hh := (adU (rs r) h).map f
  have aa := a_eq rs r
  have bb := b_eq rs r
  change named rs (rs r).a = f (.sr 1) at aa
  change named rs (rs r).b = f (.sr 0) at bb
  exact aa.symm ▸ bb.symm ▸ hh
theorem conjugate (r : R) (c : S) (h : (rs r).c = some c) :
    named rs (rs r).a * named rs (rs r).b * named rs (rs r).a = named rs c := by
  rw [a_eq, b_eq, c_eq rs r c h]
  let f : DihedralGroup (rs r).modulus →* P rs := table rs (WalkingMultispan.right (Sum.inr r))
  change f (.sr 1) * f (.sr 0) * f (.sr 1) = f (.sr 2)
  calc f (.sr 1) * f (.sr 0) * f (.sr 1) = f (.sr 1 * .sr 0 * .sr 1) := by
         simp only [map_mul]
    _ = _ := congrArg f (aeH (rs r).modulus)
section Extension
variable {K : Type} [Group K] (u : S → K) (hu : ∀ s, u s * u s = 1)
def Satisfies (r : Constraint S) : Prop :=
  match r.c with
  | none => Commute (u r.a) (u r.b)
  | some c => (u r.b * u r.a)^4 = 1 ∧ u r.a * u r.b * u r.a = u c
def adx (r : Constraint S) (h : Satisfies u r) : DihedralGroup r.modulus →* K := by
  rcases r with ⟨a,b,c⟩
  cases c with
  | none => exact jA.afk (u a) (u b) (hu a) (hu b) h
  | some c =>
    change (u b * u a)^4 = 1 ∧ u a * u b * u a = u c at h
    exact jA.ZD (u a) (u b) (hu a) (hu b) h.1
theorem aas (r : Constraint S) (h : Satisfies u r) (s : Fin 3) :
    adx u hu r h (r.point s) = u (r.name s) := by
  rcases r with ⟨a,b,c⟩
  cases c with
  | none =>
    change Commute (u a) (u b) at h
    have hr : (u b * u a)^2 = 1 := by
      rw [h.symm.mul_pow, pow_two, pow_two, hu a, hu b, mul_one]
    fin_cases s
    · exact jA.ZE (u a) (u b) (hu a) (hu b) hr
    · exact jA.acD (u a) (u b) (hu a) (hu b) hr
    · exact jA.ZE (u a) (u b) (hu a) (hu b) hr
  | some c =>
    change (u b * u a)^4 = 1 ∧ u a * u b * u a = u c at h
    let f := jA.ZD (u a) (u b) (hu a) (hu b) h.1
    have fa : f (.sr 1) = u a := jA.ZE (u a) (u b) (hu a) (hu b) h.1
    have fb : f (.sr 0) = u b := jA.acD (u a) (u b) (hu a) (hu b) h.1
    fin_cases s
    · exact fa
    · exact fb
    · change f (.sr 2) = u c
      rw [← aeH, map_mul, map_mul, fa, fb]
      exact h.2
private theorem aeT {A : Type} [Group A] (f g : C2 →* A)
    (h : f gen = g gen) (x : C2) : f x = g x := by
  have hx : x = 1 ∨ x = gen := by
    change x.toAdd = 0 ∨ x.toAdd = 1
    generalize x.toAdd = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with h1 | h2
  · rw [h1, f.map_one, g.map_one]
  · rw [h2, h]
include hu in
theorem extend (H : ∀ r, Satisfies u (rs r)) :
    ∃ f : P rs →* K, ∀ s, f (named rs s) = u s := by
  let fN : ∀ s : S, C2 →* K := fun s => wQ (u s) (hu s)
  let fL : ∀ r : R, DihedralGroup (rs r).modulus →* K :=
    fun r => adx u hu (rs r) (H r)
  have compatible (o : R × Fin 3) (x : C2) :
      fN (selected rs o) x =
        fL o.1 (wQ ((rs o.1).point o.2) ((rs o.1).FQ o.2) x) := by
    refine aeT (fN (selected rs o)) ((fL o.1).comp _) ?_ x
    dsimp only [MonoidHom.comp_apply, fN, fL, selected]
    rw [qo, qo, aas]
  obtain ⟨f, hf, _⟩ := kA.extensions (selected rs) Prod.fst
    (fun _ => GrpCat.of C2) (fun i => GrpCat.of (DihedralGroup (rs i).modulus))
    (fun _ => GrpCat.of C2) (fun _ => 𝟙 _)
    (fun o => GrpCat.ofHom (wQ ((rs o.1).point o.2) ((rs o.1).FQ o.2)))
    fN fL compatible
  exact ⟨f, fun s => (hf s gen).trans (qo _ _)⟩
end Extension
end pU
end
section
namespace Undecidability
open Turing
open Encodable Denumerable
def oI (n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code n) 0
theorem Lj : Partrec oI :=
  Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp Computable.id)
    (Computable.const 0)
theorem Ka :
    ∃ c : ToPartrec.Code, ∀ n,
      (c.eval [n]).Dom ↔ (oI n).Dom := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr Lj)
  refine ⟨c, fun n => ?_⟩
  have h := hc (n ::ᵥ List.Vector.nil)
  have hv : (n ::ᵥ List.Vector.nil).1 = [n] := by rfl
  rw [hv] at h
  simpa using congrArg Part.Dom h
namespace Ly
abbrev State := PartrecToTM2.Λ'
abbrev Symbol := PartrecToTM2.Γ'
abbrev Stack := PartrecToTM2.K'
instance : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete k := by cases k <;> simp
noncomputable instance symbolPrimcodable : Primcodable Symbol :=
  Primcodable.ofEquiv (Fin (Fintype.card Symbol)) (Fintype.equivFin Symbol)
theorem YH (c : ToPartrec.Code) (n : ℕ) :
    letI : Inhabited State :=
      ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
    (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main
      (PartrecToTM2.trList [n])).Dom ↔
      (c.eval [n]).Dom := by
  let : Inhabited State :=
    ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  have abo :
      TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
        PartrecToTM2.init c [n] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  unfold TM2.eval
  rw [abo, PartrecToTM2.tr_eval]
  rfl
abbrev kV :=
  TM2to1.Γ' Stack (fun _ : Stack => Symbol)
abbrev Ov := Stack → Option Symbol
noncomputable instance stackColumnPrimcodable : Primcodable Ov :=
  Primcodable.ofEquiv (Fin (Fintype.card Ov)) (Fintype.equivFin Ov)
noncomputable instance tapeSymbolPrimcodable : Primcodable kV := by
  change Primcodable (Bool × Ov)
  infer_instance
abbrev jV :=
  TM2to1.Λ' Stack (fun _ : Stack => Symbol) State (Option Symbol)
def kB :
    jV → TM1.Stmt kV jV (Option Symbol) :=
  TM2to1.tr PartrecToTM2.tr
abbrev JO := TM1to0.Λ' kB
abbrev Fo (c : ToPartrec.Code) : Inhabited State :=
  ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
abbrev eW (c : ToPartrec.Code) : Inhabited jV :=
  @TM2to1.Λ'.inhabited Stack (fun _ : Stack => Symbol) State
    (Option Symbol) (Fo c)
abbrev oK (c : ToPartrec.Code) : Inhabited JO :=
  @TM1to0.instInhabitedΛ' kV jV
    (eW c) (Option Symbol) inferInstance kB
def tW (c : ToPartrec.Code) :
    @TM0.Machine kV JO (oK c) :=
  @TM1to0.tr kV jV (eW c)
    (Option Symbol) inferInstance kB
def Rz (n : ℕ) : List kV :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])
private theorem aeP (b : Bool) (n : Num)
    (h : b = true ∨ n ≠ 0) :
    PartrecToTM2.trNum (Num.bit b n) =
      (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
        PartrecToTM2.trNum n := by
  cases b
  · simp only [Bool.false_eq_true, false_or] at h
    cases n with
    | zero => exact (h rfl).elim
    | pos p => rfl
  · cases n <;> rfl
private theorem aeO (b : Bool) (n : ℕ)
    (h : b = true ∨ n ≠ 0) :
    PartrecToTM2.trNat (Nat.bit b n) =
      (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ::
        PartrecToTM2.trNat n := by
  unfold PartrecToTM2.trNat
  change PartrecToTM2.trNum (Num.ofNat' (Nat.bit b n)) =
    _ :: PartrecToTM2.trNum (Num.ofNat' n)
  rw [Num.ofNat'_bit]
  exact aeP b n <| h.imp_right fun hn hcast => hn <| by
    simpa using congrArg (fun x : Num => (x : ℕ)) hcast
theorem YI : Computable PartrecToTM2.trNat := by
  let g : Unit → List (List Symbol) → Option (List Symbol) := fun _ ih =>
    ih.length.casesOn (some []) fun k =>
      some ((if (k + 1).bodd then PartrecToTM2.Γ'.bit1
        else PartrecToTM2.Γ'.bit0) :: ih.getI (k + 1).div2)
  have hsym : Computable₂ fun (_ : Unit × List (List Symbol)) (k : ℕ) =>
      if (k + 1).bodd then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0 := by
    unfold Computable₂
    exact (Computable.cond
      (Computable.nat_bodd.comp (Computable.succ.comp
        (Computable.snd : Computable (fun p :
          (Unit × List (List Symbol)) × ℕ => p.2))))
      (Computable.const PartrecToTM2.Γ'.bit1)
      (Computable.const PartrecToTM2.Γ'.bit0)).of_eq fun p => by
        simp only [Nat.add_one, Nat.bodd_succ]
        cases p.2.bodd <;> rfl
  have hget : Computable₂ fun (p : Unit × List (List Symbol)) (k : ℕ) =>
      p.2.getI (k + 1).div2 :=
    (Primrec.list_getI.to_comp.comp
      (Computable.snd.comp Computable.fst)
      (Computable.nat_div2.comp (Computable.succ.comp Computable.snd))).to₂
  have htail : Computable₂ fun (p : Unit × List (List Symbol)) (k : ℕ) =>
      some ((if (k + 1).bodd then PartrecToTM2.Γ'.bit1
        else PartrecToTM2.Γ'.bit0) ::
          p.2.getI (k + 1).div2) :=
    Computable.option_some.comp₂ (Computable.list_cons.comp₂ hsym hget)
  have hg : Computable₂ g := by
    unfold Computable₂
    dsimp only [g]
    apply Computable.nat_casesOn
    · exact Computable.list_length.comp Computable.snd
    · exact Computable.const (some [])
    · exact htail
  have hrec := Computable.nat_strong_rec
    (fun _ n => PartrecToTM2.trNat n) hg
  have hspec : ∀ (_ : Unit) n,
      g Unit.unit ((List.range n).map PartrecToTM2.trNat) =
        some (PartrecToTM2.trNat n) := by
    intro _ n
    cases n with
    | zero => simp [g, PartrecToTM2.trNat_zero]
    | succ n =>
      have hlt : (n + 1).div2 < n + 1 :=
        Nat.div_lt_self (by omega) (by decide)
      have hb : (n + 1).bodd = true ∨ (n + 1).div2 ≠ 0 := by
        by_cases hzero : (n + 1).div2 = 0
        · left
          have hn : n = 0 := by
            rw [Nat.div2_val] at hzero
            omega
          subst n
          rfl
        · exact Or.inr hzero
      simp only [g, List.length_map, List.length_range]
      rw [List.getI_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some]
      rw [← aeO (n + 1).bodd (n + 1).div2 hb,
        Nat.bit_bodd_div2]
  exact (hrec hspec).comp (Computable.const Unit.unit) Computable.id
theorem QD :
    Computable fun n => PartrecToTM2.trList [n] :=
  (Computable.list_append.comp YI
    (Computable.const [PartrecToTM2.Γ'.cons])).of_eq fun n => by
      simp
theorem QC :
    Computable (fun L : List Symbol =>
      @TM2to1.trInit Stack (fun _ : Stack => Symbol)
        inferInstance PartrecToTM2.K'.main L) := by
  let Vz : Symbol → kV := fun a =>
    (false, Function.update (fun _ : Stack => none)
      PartrecToTM2.K'.main (some a))
  have hputMain : Computable Vz :=
    (Primrec.dom_finite Vz).to_comp
  have Sd : Computable fun L : List Symbol =>
      L.reverse.map Vz :=
    (Primrec.list_map Primrec.id
      ((Primrec.dom_finite Vz).comp₂ Primrec₂.right)).to_comp.comp
        Computable.list_reverse
  have hhead : Computable fun L : List Symbol =>
      (L.reverse.map Vz).headI.2 :=
    Computable.snd.comp (Primrec.list_headI.to_comp.comp Sd)
  have acq : Computable fun L : List Symbol =>
      (true, (L.reverse.map Vz).headI.2) :=
    (Computable.const true).pair hhead
  have htail : Computable fun L : List Symbol =>
      (L.reverse.map Vz).tail :=
    Primrec.list_tail.to_comp.comp Sd
  exact (Computable.list_cons.comp acq htail).of_eq fun L => by
    rfl
theorem Tw : Computable Rz :=
  QC.comp QD
theorem Kz :
    Computable fun p : Nat.Partrec.Code => Rz (Encodable.encode p) :=
  Tw.comp Computable.encode
theorem XD (c : ToPartrec.Code) (n : ℕ) :
    @Part.Dom (ListBlank kV)
      (@TM0.eval kV JO (oK c) inferInstance
        (tW c) (Rz n)) ↔ (c.eval [n]).Dom := by
  let : Inhabited State := Fo c
  let : Inhabited jV := eW c
  let : Inhabited JO := oK c
  rw [tW, TM1to0.tr_eval]
  exact (TM2to1.tr_eval_dom PartrecToTM2.tr
    PartrecToTM2.K'.main (PartrecToTM2.trList [n])).trans
      (YH c n)
noncomputable def pI (c : ToPartrec.Code) : Finset jV :=
  letI : Inhabited State := Fo c
  TM2to1.trSupp PartrecToTM2.tr <|
    PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt
theorem nJ (c : ToPartrec.Code) :
    @TM1.Supports kV jV (Option Symbol)
      (eW c) kB (pI c) := by
  let : Inhabited State := Fo c
  let : Inhabited jV := eW c
  apply TM2to1.tr_supports
  exact PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt
theorem KB (c : ToPartrec.Code)
    (hc : ∀ n, (c.eval [n]).Dom ↔ (oI n).Dom) :
    ¬ ComputablePred fun input : List kV =>
      (@TM0.eval kV JO (oK c) inferInstance
        (tW c) input).Dom := by
  intro abn
  have Sd : ComputablePred fun p : Nat.Partrec.Code =>
      (@TM0.eval kV JO (oK c) inferInstance
        (tW c) (Rz (Encodable.encode p))).Dom :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun p => Rz (Encodable.encode p), Kz,
        fun _ => Iff.rfl⟩ abn
  apply ComputablePred.halting_problem 0
  exact Sd.of_eq fun p => by
    rw [XD, hc]
    simp [oI]
theorem FN (c : ToPartrec.Code)
    (hc : ∀ n, (c.eval [n]).Dom ↔ (oI n).Dom) :
    ¬ ComputablePred fun input : List kV =>
      (@TM1.eval kV jV (Option Symbol)
        (eW c) inferInstance inferInstance
        kB input).Dom := by
  intro abn
  apply KB c hc
  exact abn.of_eq fun input => by
    let : Inhabited jV := eW c
    let : Inhabited JO := oK c
    rw [tW, TM1to0.tr_eval]
end Ly
end Undecidability
end
section
namespace Undecidability
open Turing
namespace rS
variable {Gamma Q : Type*} [Inhabited Gamma] [Inhabited Q]
abbrev lP (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) : Inhabited S :=
  ⟨⟨default, hS.1⟩⟩
noncomputable def ZB (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) (q : Q) : S := by
  classical
  letI : Inhabited S := lP M S hS
  exact if hq : q ∈ S then ⟨q, hq⟩ else default
omit [Inhabited Gamma] in
@[simp]
theorem abx (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) {q : Q} (hq : q ∈ S) :
    (ZB M S hS q : Q) = q := by
  classical
  simp [ZB, hq]
noncomputable def machine (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) :
    @TM0.Machine Gamma S (lP M S hS) :=
  fun q a => (M q.1 a).map fun (q', ahj) =>
    (ZB M S hS q', ahj)
def JI (S : Finset Q) : TM0.Cfg Gamma S → TM0.Cfg Gamma Q
  | ⟨q, tape⟩ => ⟨q.1, tape⟩
theorem step_map (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) (c : TM0.Cfg Gamma S) :
    Option.map (JI S)
        (@TM0.step Gamma S (lP M S hS) inferInstance
          (machine M S hS) c) =
      TM0.step M (JI S c) := by
  classical
  rcases c with ⟨q, tape⟩
  simp only [TM0.step, JI]
  cases h : M q.1 tape.head with
  | none => simp [machine, h]
  | some cmd =>
      rcases cmd with ⟨q', ahj⟩
      have hq' : q' ∈ S := hS.2 h q.2
      cases ahj <;>
        simp [machine, h, JI, abx M S hS hq']
theorem respects (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) :
    StateTransition.Respects
      (@TM0.step Gamma S (lP M S hS) inferInstance
        (machine M S hS))
      (TM0.step M)
      (fun c d => JI S c = d) := by
  rw [StateTransition.fun_respects]
  intro c
  cases h : @TM0.step Gamma S (lP M S hS) inferInstance
      (machine M S hS) c with
  | none =>
      have hm := step_map M S hS c
      simp [h] at hm
      exact hm.symm
  | some d =>
      have hm := step_map M S hS c
      rw [h] at hm
      exact Relation.TransGen.single (by simpa using hm.symm)
theorem acy (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) (input : List Gamma) :
    JI S
        (@TM0.init Gamma S (lP M S hS) inferInstance input) =
      TM0.init input := rfl
theorem FJ (M : TM0.Machine Gamma Q) (S : Finset Q)
    (hS : TM0.Supports M (S : Set Q)) (input : List Gamma) :
    (@TM0.eval Gamma S (lP M S hS) inferInstance
        (machine M S hS) input).Dom ↔
      (TM0.eval M input).Dom := by
  unfold TM0.eval
  simpa using (StateTransition.tr_eval_dom (respects M S hS)
    (acy M S hS input)).symm
end rS
end Undecidability
namespace Undecidability
open Turing
namespace dK
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
structure Code (Γ : Type*) [Inhabited Γ] where
  width : ℕ
  enc : Γ → List.Vector Bool width
  dec : List.Vector Bool width → Γ
  YZ : enc default = List.Vector.replicate width false
  afI : ∀ a, dec (enc a) = a
theorem exists_code (Γ : Type*) [Inhabited Γ] [Finite Γ] : Nonempty (Code Γ) := by
  obtain ⟨n, enc, dec, agC, hinv⟩ := TM1to1.exists_enc_dec (Γ := Γ)
  exact ⟨⟨n, enc, dec, agC, hinv⟩⟩
noncomputable def aaS (Γ : Type*) [Inhabited Γ] [Finite Γ] : Code Γ :=
  Classical.choice (exists_code Γ)
def program (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) :
    TM1to1.Λ' Γ Λ σ → TM1.Stmt Bool (TM1to1.Λ' Γ Λ σ) σ :=
  TM1to1.tr B.enc B.dec M
def machine (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) :
    TM0.Machine Bool (TM1to0.Λ' (program B M)) :=
  TM1to0.tr (program B M)
def rF (B : Code Γ) (input : List Γ) : List Bool :=
  input.flatMap fun a => (B.enc a).toList
theorem Qm [Primcodable Γ] [Finite Γ] (B : Code Γ) :
    Computable (rF B) :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite (fun a : Γ => (B.enc a).toList)).comp₂
      Primrec₂.right)).to_comp
private theorem trCfg_init (B : Code Γ) (input : List Γ) :
    TM1to1.trCfg B.enc B.YZ (TM1.init input : TM1.Cfg Γ Λ σ) =
      TM1.init (rF B input) := by
  simp [TM1to1.trCfg, TM1.init, TM1to1.trTape, TM1to1.trTape',
    Turing.Tape.mk₁, Turing.Tape.mk₂, rF]
  rfl
theorem Tx (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ)
    (input : List Γ) :
    (TM1.eval (program B M) (rF B input)).Dom ↔
      (TM1.eval M input).Dom := by
  unfold TM1.eval
  simpa [program, trCfg_init (Λ := Λ) (σ := σ) B input] using
    StateTransition.tr_eval_dom
      (TM1to1.tr_respects (enc := B.enc) B.dec M
        (enc0 := B.YZ) B.afI)
      (show TM1to1.trCfg B.enc B.YZ
          (TM1.init input : TM1.Cfg Γ Λ σ) =
          TM1.init (rF B input) from
            trCfg_init (Λ := Λ) (σ := σ) B input)
theorem FJ (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ)
    (input : List Γ) :
    (TM0.eval (machine B M) (rF B input)).Dom ↔
      (TM1.eval M input).Dom := by
  rw [machine, TM1to0.tr_eval]
  exact Tx B M input
noncomputable def support [Fintype Γ] [Fintype σ]
    (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) :
    Finset (TM1to0.Λ' (program B M)) :=
  TM1to0.trStmts (program B M) (TM1to1.trSupp M S)
theorem GA [Fintype Γ] [Fintype σ]
    (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hS : TM1.Supports M S) :
    TM0.Supports (machine B M) (support B M S : Set _) := by
  apply TM1to0.tr_supports
  exact TM1to1.tr_supports B.enc B.dec M hS
noncomputable abbrev lK [Fintype Γ] [Fintype σ]
    (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hS : TM1.Supports M S) : Inhabited (support B M S) :=
  rS.lP (machine B M) (support B M S)
    (GA B M S hS)
noncomputable def Jj [Fintype Γ] [Fintype σ]
    (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hS : TM1.Supports M S) :
    @TM0.Machine Bool (support B M S) (lK B M S hS) :=
  rS.machine (machine B M) (support B M S)
    (GA B M S hS)
theorem UR [Fintype Γ] [Fintype σ]
    (B : Code Γ) (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hS : TM1.Supports M S) (input : List Γ) :
    (@TM0.eval Bool (support B M S) (lK B M S hS)
        inferInstance (Jj B M S hS) (rF B input)).Dom ↔
      (TM1.eval M input).Dom :=
  (rS.FJ
    (machine B M) (support B M S) (GA B M S hS)
    (rF B input)).trans (FJ B M input)
end dK
end Undecidability
end
section
namespace Undecidability
abbrev QF (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (QF n)
namespace Word
def one : Word n :=
  []
def generator (i : Fin n) : Word n :=
  [(i, true)]
def inverse (w : Word n) : Word n :=
  (w.reverse.map fun x => (x.1, !x.2))
def mul (u v : Word n) : Word n :=
  u ++ v
def product (ws : List (Word n)) : Word n :=
  ws.flatten
def pow (w : Word n) (k : ℕ) : Word n :=
  (List.replicate k w).flatten
def mapGenerators (f : Fin n → Fin k) (w : Word n) : Word k :=
  w.map fun x => (f x.1, x.2)
def wA (s₁ s₂ : Word n) (w : List (Fin 2)) : Word n :=
  w.flatMap fun i => if i = 0 then s₁ else s₂
def substitute {A : Type*} (s : A → Word n) (w : List (A × Bool)) : Word n :=
  w.flatMap fun x => if x.2 then s x.1 else inverse (s x.1)
def relation (lhs rhs : Word n) : Word n :=
  mul lhs (inverse rhs)
def commutator (u v : Word n) : Word n :=
  mul (inverse u) (mul (inverse v) (mul u v))
@[simp]
theorem inverse_mul (u v : Word n) :
    inverse (mul u v) = mul (inverse v) (inverse u) := by
  simp [inverse, mul, List.reverse_append]
@[simp]
theorem inverse_inverse (w : Word n) : inverse (inverse w) = w := by
  simp [inverse, Function.comp_def]
@[simp]
theorem Oe {A : Type*} (s : A → Word n)
    (u v : List (A × Bool)) :
    substitute s (u ++ v) = mul (substitute s u) (substitute s v) := by
  simp [substitute, mul]
@[simp]
theorem substitute_invRev {A : Type*} (s : A → Word n)
    (w : List (A × Bool)) :
    substitute s (FreeGroup.invRev w) = inverse (substitute s w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rcases a with ⟨i, sign⟩
      rw [show FreeGroup.invRev ((i, sign) :: w) =
        FreeGroup.invRev w ++ [(i, !sign)] by
          simp [FreeGroup.invRev]]
      rw [Oe, ih]
      cases sign with
      | false =>
          simp only [substitute, Bool.not_false, Bool.false_eq_true,
            if_false, if_true, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          change mul (inverse (substitute s w)) (s i) =
            inverse (mul (inverse (s i)) (substitute s w))
          rw [inverse_mul, inverse_inverse]
      | true =>
          simp only [substitute, Bool.not_true,
            if_true, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          change mul (inverse (substitute s w)) (inverse (s i)) =
            inverse (mul (s i) (substitute s w))
          rw [inverse_mul]
@[simp]
theorem substitute_flatten {A : Type*} (s : A → Word n)
    (ws : List (List (A × Bool))) :
    substitute s ws.flatten = product (ws.map (substitute s)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      change substitute s (w ++ ws.flatten) =
        mul (substitute s w) (product (ws.map (substitute s)))
      rw [Oe, ih]
def eval {G : Type*} [Group G] (x : Fin n → G) (w : Word n) : G :=
  FreeGroup.lift x (FreeGroup.mk w)
@[simp]
theorem Mt {G : Type*} [Group G]
    (x : Fin n → G) (i : Fin n) :
    eval x (generator i) = x i := by
  simp [eval, generator]
@[simp]
theorem eval_mul {G : Type*} [Group G]
    (x : Fin n → G) (u v : Word n) :
    eval x (mul u v) = eval x u * eval x v :=
  map_mul (FreeGroup.lift x) (FreeGroup.mk u) (FreeGroup.mk v)
@[simp]
theorem eval_append {G : Type*} [Group G]
    (x : Fin n → G) (u v : Word n) :
    eval x (u ++ v) = eval x u * eval x v :=
  eval_mul x u v
theorem adT (w : Word n) :
    FreeGroup.mk (inverse w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]
  simp only [inverse, FreeGroup.invRev, List.map_reverse]
@[simp]
theorem Bn {G : Type*} [Group G]
    (x : Fin n → G) (w : Word n) :
    eval x (inverse w) = (eval x w)⁻¹ := by
  rw [eval, adT]
  exact map_inv (FreeGroup.lift x) (FreeGroup.mk w)
@[simp]
theorem eval_pow {G : Type*} [Group G]
    (x : Fin n → G) (w : Word n) (k : ℕ) :
    eval x (pow w k) = eval x w ^ k := by
  rw [eval, pow, ← FreeGroup.pow_mk]
  exact map_pow (FreeGroup.lift x) (FreeGroup.mk w) k
@[simp]
theorem LH {G : Type*} [Group G]
    (x : Fin n → G) (ws : List (Word n)) :
    eval x (product ws) = (ws.map (eval x)).prod := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      change eval x (mul w (product ws)) = _
      simp [ih]
@[simp]
theorem eval_mapGenerators {G : Type*} [Group G]
    (x : Fin k → G) (f : Fin n → Fin k) (w : Word n) :
    eval x (mapGenerators f w) = eval (x ∘ f) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rcases a with ⟨i, sign⟩
      cases sign <;>
        simp [eval, mapGenerators, FreeGroup.lift_mk, Function.comp_def]
theorem map_eval {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x : Fin n → G) (w : Word n) :
    f (eval x w) = eval (f ∘ x) w := by
  change (f.comp (FreeGroup.lift x)) (FreeGroup.mk w) =
    (FreeGroup.lift (f ∘ x)) (FreeGroup.mk w)
  congr 1
  apply FreeGroup.ext_hom
  intro i
  simp [Function.comp_def]
@[simp]
theorem Cv {G : Type*} [Group G]
    (x : Fin n → G) (s₁ s₂ : Word n) (w : List (Fin 2)) :
    eval x (wA s₁ s₂ w) =
      (w.map fun i => if i = 0 then eval x s₁ else eval x s₂).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      change eval x
          ((if i = 0 then s₁ else s₂) ++ wA s₁ s₂ w) =
        (if i = 0 then eval x s₁ else eval x s₂) *
          (w.map fun j => if j = 0 then eval x s₁ else eval x s₂).prod
      rw [eval_append, ih]
      split <;> rfl
@[simp]
theorem eval_substitute {G : Type*} [Group G]
    (x : Fin k → G) (s : Fin n → Word k) (w : Word n) :
    eval x (substitute s w) = eval (fun i => eval x (s i)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rcases a with ⟨i, sign⟩
      change eval x
          (mul (if sign then s i else inverse (s i)) (substitute s w)) =
        eval (fun i => eval x (s i)) ([(i, sign)] ++ w)
      rw [eval_mul, ih]
      cases sign
      · simp only [Bool.false_eq_true, if_false]
        rw [Bn]
        simp [eval, FreeGroup.lift_mk]
      · simp only [if_true]
        simp [eval, FreeGroup.lift_mk]
@[simp]
theorem aaZ {G : Type*} [Group G]
    (x : Fin n → G) (lhs rhs : Word n) :
    eval x (relation lhs rhs) = eval x lhs * (eval x rhs)⁻¹ := by
  simp [relation]
theorem cE {G : Type*} [Group G]
    (x : Fin n → G) (lhs rhs : Word n) :
    eval x (relation lhs rhs) = 1 ↔ eval x lhs = eval x rhs := by
  rw [aaZ]
  exact mul_inv_eq_one
@[simp]
theorem kQ {G : Type*} [Group G]
    (x : Fin n → G) (u v : Word n) :
    eval x (commutator u v) =
      (eval x u)⁻¹ * (eval x v)⁻¹ * eval x u * eval x v := by
  simp [commutator, mul_assoc]
end Word
structure FP (n m : ℕ) where
  relator : Fin m → Word n
namespace FP
def Qg (P : FP n m) : Set (FreeGroup (Fin n)) :=
  Set.range fun i => FreeGroup.mk (P.relator i)
abbrev Group (P : FP n m) :=
  PresentedGroup P.Qg
def oR (P : FP n m) (w : Word n) : Prop :=
  PresentedGroup.mk P.Qg (FreeGroup.mk w) = 1
def cw (P : FP n m) (w : Word n) : P.Group :=
  Word.eval (fun i => PresentedGroup.of i) w
theorem Ud (P : FP n m) (w : Word n) :
    P.cw w = PresentedGroup.mk P.Qg (FreeGroup.mk w) := by
  change (FreeGroup.lift (fun i => PresentedGroup.of i)) (FreeGroup.mk w) = _
  congr 1
  apply FreeGroup.ext_hom
  intro i
  rfl
theorem tB (P : FP n m) (w : Word n) :
    P.oR w ↔ P.cw w = 1 := by
  rw [Ud]
  rfl
theorem vG (P : FP n m) (i : Fin m) :
    P.cw (P.relator i) = 1 := by
  rw [Ud]
  apply PresentedGroup.one_of_mem
  exact ⟨i, rfl⟩
def Wm {G : Type*} [_root_.Group G] (P : FP n m) (x : Fin n → G)
    (h : ∀ i, Word.eval x (P.relator i) = 1) : P.Group →* G :=
  PresentedGroup.toGroup fun r hr => by
    obtain ⟨i, rfl⟩ := hr
    exact h i
@[simp]
theorem Yn {G : Type*} [_root_.Group G] (P : FP n m)
    (x : Fin n → G) (h : ∀ i, Word.eval x (P.relator i) = 1) (i : Fin n) :
    P.Wm x h (PresentedGroup.of i) = x i :=
  PresentedGroup.toGroup.of _
@[simp]
theorem homOfRelators_evalWord {G : Type*} [_root_.Group G] (P : FP n m)
    (x : Fin n → G) (h : ∀ i, Word.eval x (P.relator i) = 1) (w : Word n) :
    P.Wm x h (P.cw w) = Word.eval x w := by
  rw [cw, Word.map_eval]
  congr 1
  funext i
  exact P.Yn x h i
end FP
end Undecidability
end
section
namespace Undecidability
def acP (n : ℕ) (k : ℕ) : Word n :=
  (Encodable.decode k : Option (Word n)).getD []
@[simp]
theorem wordOfNat_encode (w : Word n) :
    acP n (Encodable.encode w) = w := by
  simp [acP]
theorem jF
    {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop}
    (hp : ¬ ComputablePred p) (ahO : p ≤₀ q) :
    ¬ ComputablePred q := by
  intro hq
  exact hp (ComputablePred.computable_of_manyOneReducible ahO hq)
end Undecidability
end
section
namespace Undecidability
abbrev gI (α : Type*) :=
  Set (List α × List α)
def dQ {α : Type*}
    (T : gI α) (u v : List α) : Prop :=
  ∃ l r x y : List α,
    (x, y) ∈ T ∧
      ((u = l ++ x ++ r ∧ v = l ++ y ++ r) ∨
       (u = l ++ y ++ r ∧ v = l ++ x ++ r))
def cV {α : Type*} (T : gI α) :=
  Relation.ReflTransGen (dQ T)
namespace Thue
theorem WZ {T : gI α} {X Y : List α}
    (h : dQ T X Y) : dQ T Y X := by
  rcases h with ⟨l, r, x, y, hxy, nC⟩
  rcases nC with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact ⟨l, r, x, y, hxy, Or.inr ⟨hY, hX⟩⟩
  · exact ⟨l, r, x, y, hxy, Or.inl ⟨hY, hX⟩⟩
theorem uL {T : gI α} {X Y : List α}
    (h : cV T X Y) : cV T Y X := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (WZ hstep)).trans ih
theorem YG {T : gI α} (l r : List α)
    {X Y : List α} (h : dQ T X Y) :
    dQ T (l ++ X ++ r) (l ++ Y ++ r) := by
  rcases h with ⟨l', r', x, y, hxy, nC⟩
  rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨l ++ l', r' ++ r, x, y, hxy,
      Or.inl ⟨by simp only [List.append_assoc], by simp only [List.append_assoc]⟩⟩
  · exact ⟨l ++ l', r' ++ r, x, y, hxy,
      Or.inr ⟨by simp only [List.append_assoc], by simp only [List.append_assoc]⟩⟩
theorem nF {T : gI α} (l r : List α)
    {X Y : List α} (h : cV T X Y) :
    cV T (l ++ X ++ r) (l ++ Y ++ r) :=
  h.lift (fun W ↦ l ++ W ++ r)
    (fun _ _ hstep ↦ YG l r hstep)
def qC (U₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  ![
    [(0 : Fin 2), 0, 1, 0, 1],
    [(0 : Fin 2), 0, 1, 1],
    U₃
  ]
def oN (V₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  ![
    [(1 : Fin 2), 0, 0],
    [(1 : Fin 2), 0, 0],
    V₃
  ]
def kN (U₃ V₃ : List (Fin 2)) : gI (Fin 2) :=
  Set.range fun i => (qC U₃ i, oN V₃ i)
end Thue
end Undecidability
end
section
namespace Undecidability
namespace El
def iterate {C : Type*} (step : C → Option C) : ℕ → C → Option C
  | 0, c => some c
  | n + 1, c => (step c).bind (iterate step n)
def Terminates {C : Type*} (step : C → Option C) (c : C) : Prop :=
  ∃ n, iterate step n c = none
theorem IG {C : Type*} {step : C → Option C} {c : C}
    (h : step c = none) : Terminates step c :=
  ⟨1, by simp [iterate, h]⟩
theorem LX {C : Type*} {step : C → Option C} {c d : C}
    (hcd : step c = some d) (hd : Terminates step d) : Terminates step c := by
  obtain ⟨n, hn⟩ := hd
  exact ⟨n + 1, by simp [iterate, hcd, hn]⟩
theorem RK {C : Type*} {step : C → Option C} {c d : C}
    (hcd : step c = some d) (hc : Terminates step c) : Terminates step d := by
  obtain ⟨n, hn⟩ := hc
  cases n with
  | zero => simp [iterate] at hn
  | succ n =>
      exact ⟨n, by simpa [iterate, hcd] using hn⟩
theorem KV {C : Type*} {step : C → Option C} {c : C} :
    Terminates step c ↔
      ∃ h, StateTransition.Reaches step c h ∧ step h = none := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero => simp [iterate] at hn
    | succ n ih =>
        cases hc : step c with
        | none => exact ⟨c, Relation.ReflTransGen.refl, hc⟩
        | some d =>
            have hd : iterate step n d = none := by
              simpa [iterate, hc] using hn
            obtain ⟨h, hdh, hh⟩ := ih hd
            exact ⟨h, Relation.ReflTransGen.head hc hdh, hh⟩
  · rintro ⟨h, hch, hh⟩
    induction hch using Relation.ReflTransGen.head_induction_on with
    | refl => exact IG hh
    | head hcd _ ih => exact LX hcd ih
theorem Pv {C : Type*} {step : C → Option C} {c : C} :
    Terminates step c ↔ (StateTransition.eval step c).Dom := by
  rw [KV, Part.dom_iff_mem]
  constructor
  · rintro ⟨h, hreach, Lm⟩
    exact ⟨h, StateTransition.mem_eval.mpr ⟨hreach, Lm⟩⟩
  · rintro ⟨h, heval⟩
    obtain ⟨hreach, Lm⟩ := StateTransition.mem_eval.mp heval
    exact ⟨h, hreach, Lm⟩
structure Coding (C α : Type*) where
  step : C → Option C
  system : gI α
  encode : C → List α
  target : List α
  zY : ∀ c, target ≠ encode c
  Jy :
    ∀ {c d}, step c = some d → dQ system (encode c) (encode d)
  WU :
    ∀ {c}, step c = none → cV system (encode c) target
  classify :
    ∀ {c d w}, step c = some d → dQ system (encode c) w →
      w = encode d ∨ ∃ p, w = encode p ∧ step p = some c
namespace Coding
variable {C α : Type*} (K : Coding C α)
theorem simulation {c : C} :
    Terminates K.step c → cV K.system (K.encode c) K.target := by
  rintro ⟨n, hn⟩
  induction n generalizing c with
  | zero => simp [iterate] at hn
  | succ n ih =>
      cases hstep : K.step c with
      | none => exact K.WU hstep
      | some d =>
          have hd : iterate K.step n d = none := by
            simpa [iterate, hstep] using hn
          exact (Relation.ReflTransGen.single (K.Jy hstep)).trans
            (ih hd)
theorem Wr {c : C} :
    cV K.system (K.encode c) K.target → Terminates K.step c := by
  intro h
  let motive := fun (w : List α) (_ : cV K.system w K.target) =>
    ∀ c, w = K.encode c → Terminates K.step c
  have hall : motive (K.encode c) h := by
    apply Relation.ReflTransGen.head_induction_on (motive := motive) h
    · intro c hc
      exact (K.zY c hc).elim
    · intro x y hxy hyz ih c hc
      subst x
      cases hstep : K.step c with
      | none => exact IG hstep
      | some d =>
          rcases K.classify hstep hxy with afd | ⟨p, ahl, hp⟩
          · subst afd
            exact LX hstep (ih d rfl)
          · subst ahl
            exact RK hp (ih p rfl)
  exact hall c rfl
theorem terminates_iff {c : C} :
    Terminates K.step c ↔ cV K.system (K.encode c) K.target :=
  ⟨K.simulation, K.Wr⟩
end Coding
end El
end Undecidability
end
section
namespace Undecidability
namespace bT
inductive Direction
  | left
  | right
structure Command (Q : Type*) where
  next : Q
  write : Bool
  move : Direction
abbrev Machine (Q : Type*) := Q → Bool → Option (Command Q)
structure Config (Q : Type*) where
  state : Q
  left : List Bool
  head : Bool
  right : List Bool
def step {Q : Type*} (M : Machine Q) (c : Config Q) : Option (Config Q) :=
  match M c.state c.head with
  | none => none
  | some cmd =>
      some <| match cmd.move with
      | .left =>
          match c.left with
          | [] => ⟨cmd.next, [], false, cmd.write :: c.right⟩
          | b :: left => ⟨cmd.next, left, b, cmd.write :: c.right⟩
      | .right =>
          match c.right with
          | [] => ⟨cmd.next, cmd.write :: c.left, false, []⟩
          | b :: right => ⟨cmd.next, cmd.write :: c.left, b, right⟩
inductive Symbol (Q : Type*)
  | dS
  | dV
  | tape (b : Bool)
  | state (q : Q)
instance {Q : Type*} [Finite Q] : Finite (Symbol Q) :=
  Finite.of_injective
    (fun s => match s with
      | Symbol.dS => Sum.inl false
      | Symbol.dV => Sum.inl true
      | Symbol.tape b => Sum.inr (Sum.inl b)
      | Symbol.state q => Sum.inr (Sum.inr q))
    (by intro a b h; cases a <;> cases b <;> simp_all)
def cO {Q : Type*} (w : List Bool) : List (Symbol Q) :=
  w.map Symbol.tape
def encode {Q : Type*} (c : Config Q) : List (Symbol Q) :=
  [Symbol.dS] ++ cO c.left.reverse ++
    [Symbol.tape c.head, Symbol.state c.state] ++
    cO c.right ++ [Symbol.dV]
def target {Q : Type*} : List (Symbol Q) :=
  [Symbol.dV, Symbol.dS]
inductive Rule {Q : Type*} (M : Machine Q) :
    List (Symbol Q) → List (Symbol Q) → Prop
  | halt {q a} (h : M q a = none) :
      Rule M
        [Symbol.dS, Symbol.tape a, Symbol.state q, Symbol.dV]
        [Symbol.dV, Symbol.dS]
  | eraseLeft {q a} (h : M q a = none) (b : Bool) :
      Rule M
        [Symbol.tape b, Symbol.tape a, Symbol.state q]
        [Symbol.tape a, Symbol.state q]
  | RY {q a} (h : M q a = none) (b : Bool) :
      Rule M
        [Symbol.tape a, Symbol.state q, Symbol.tape b]
        [Symbol.tape a, Symbol.state q]
  | zV {q a q' a'}
      (h : M q a = some ⟨q', a', Direction.left⟩) :
      Rule M
        [Symbol.dS, Symbol.tape a, Symbol.state q]
        [Symbol.dS, Symbol.tape false, Symbol.state q', Symbol.tape a']
  | YO {q a q' a'}
      (h : M q a = some ⟨q', a', Direction.left⟩) (b : Bool) :
      Rule M
        [Symbol.tape b, Symbol.tape a, Symbol.state q]
        [Symbol.tape b, Symbol.state q', Symbol.tape a']
  | xg {q a q' a'}
      (h : M q a = some ⟨q', a', Direction.right⟩) :
      Rule M
        [Symbol.tape a, Symbol.state q, Symbol.dV]
        [Symbol.tape a', Symbol.tape false, Symbol.state q', Symbol.dV]
  | WK {q a q' a'}
      (h : M q a = some ⟨q', a', Direction.right⟩) (b : Bool) :
      Rule M
        [Symbol.tape a, Symbol.state q, Symbol.tape b]
        [Symbol.tape a', Symbol.tape b, Symbol.state q']
def system {Q : Type*} (M : Machine Q) : gI (Symbol Q) :=
  { p | Rule M p.1 p.2 }
private def afa {Q : Type*} (i : Q × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a⟩ := i
  ([Symbol.dS, Symbol.tape a, Symbol.state q, Symbol.dV],
    [Symbol.dV, Symbol.dS])
private def aaX {Q : Type*} (i : Q × Bool × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, b⟩ := i
  ([Symbol.tape b, Symbol.tape a, Symbol.state q],
    [Symbol.tape a, Symbol.state q])
private def aaj {Q : Type*} (i : Q × Bool × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, b⟩ := i
  ([Symbol.tape a, Symbol.state q, Symbol.tape b],
    [Symbol.tape a, Symbol.state q])
private def Tk {Q : Type*}
    (i : Q × Bool × Q × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, q', a'⟩ := i
  ([Symbol.dS, Symbol.tape a, Symbol.state q],
    [Symbol.dS, Symbol.tape false, Symbol.state q', Symbol.tape a'])
private def acz {Q : Type*}
    (i : Q × Bool × Q × Bool × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, q', a', b⟩ := i
  ([Symbol.tape b, Symbol.tape a, Symbol.state q],
    [Symbol.tape b, Symbol.state q', Symbol.tape a'])
private def Rw {Q : Type*}
    (i : Q × Bool × Q × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, q', a'⟩ := i
  ([Symbol.tape a, Symbol.state q, Symbol.dV],
    [Symbol.tape a', Symbol.tape false, Symbol.state q', Symbol.dV])
private def abA {Q : Type*}
    (i : Q × Bool × Q × Bool × Bool) :
    List (Symbol Q) × List (Symbol Q) :=
  let ⟨q, a, q', a', b⟩ := i
  ([Symbol.tape a, Symbol.state q, Symbol.tape b],
    [Symbol.tape a', Symbol.tape b, Symbol.state q'])
theorem Pt {Q : Type*} [Finite Q] (M : Machine Q) :
    Set.Finite (system M) := by
  let S₀ := Set.range (@afa Q)
  let S₁ := Set.range (@aaX Q)
  let S₂ := Set.range (@aaj Q)
  let S₃ := Set.range (@Tk Q)
  let S₄ := Set.range (@acz Q)
  let S₅ := Set.range (@Rw Q)
  let S₆ := Set.range (@abA Q)
  have hf : Set.Finite (S₀ ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆) :=
    ((((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  refine hf.subset ?_
  intro p hp
  rcases p with ⟨x, y⟩
  change Rule M x y at hp
  cases hp with
  | @halt q a h =>
      have hs :
          ([Symbol.dS, Symbol.tape a, Symbol.state q, Symbol.dV],
            [Symbol.dV, Symbol.dS]) ∈ S₀ :=
        ⟨(q, a), rfl⟩
      simp only [Set.mem_union, hs, true_or]
  | @eraseLeft q a h b =>
      have hs :
          ([Symbol.tape b, Symbol.tape a, Symbol.state q],
            [Symbol.tape a, Symbol.state q]) ∈ S₁ :=
        ⟨(q, a, b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @RY q a h b =>
      have hs :
          ([Symbol.tape a, Symbol.state q, Symbol.tape b],
            [Symbol.tape a, Symbol.state q]) ∈ S₂ :=
        ⟨(q, a, b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @zV q a q' a' h =>
      have hs :
          ([Symbol.dS, Symbol.tape a, Symbol.state q],
            [Symbol.dS, Symbol.tape false, Symbol.state q', Symbol.tape a']) ∈ S₃ :=
        ⟨(q, a, q', a'), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @YO q a q' a' h b =>
      have hs :
          ([Symbol.tape b, Symbol.tape a, Symbol.state q],
            [Symbol.tape b, Symbol.state q', Symbol.tape a']) ∈ S₄ :=
        ⟨(q, a, q', a', b), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @xg q a q' a' h =>
      have hs :
          ([Symbol.tape a, Symbol.state q, Symbol.dV],
            [Symbol.tape a', Symbol.tape false, Symbol.state q', Symbol.dV]) ∈ S₅ :=
        ⟨(q, a, q', a'), rfl⟩
      simp only [Set.mem_union, hs, true_or, or_true]
  | @WK q a q' a' h b =>
      have hs :
          ([Symbol.tape a, Symbol.state q, Symbol.tape b],
            [Symbol.tape a', Symbol.tape b, Symbol.state q']) ∈ S₆ :=
        ⟨(q, a, q', a', b), rfl⟩
      simp only [Set.mem_union, hs, or_true]
theorem KO {Q : Type*} {M : Machine Q}
    {x y : List (Symbol Q)} (hxy : Rule M x y) (l r : List (Symbol Q)) :
    dQ (system M) (l ++ x ++ r) (l ++ y ++ r) :=
  ⟨l, r, x, y, hxy, Or.inl ⟨rfl, rfl⟩⟩
theorem ZP {Q : Type*} {M : Machine Q} {c d : Config Q}
    (hcd : step M c = some d) :
    dQ (system M) (encode c) (encode d) := by
  rcases c with ⟨q, left, a, right⟩
  simp only [step] at hcd
  split at hcd
  next h => contradiction
  next cmd aaK =>
    rcases cmd with ⟨q', a', move⟩
    cases move with
    | left =>
        cases left with
        | nil =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, cO, List.map_reverse] using
              KO (Rule.zV aaK) ([] : List (Symbol Q))
                (cO right ++ [Symbol.dV])
        | cons b left =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, cO, List.map_reverse, List.reverse_cons,
              List.map_append, List.append_assoc] using
              KO (Rule.YO aaK b)
                (Symbol.dS :: cO left.reverse)
                (cO right ++ [Symbol.dV])
    | right =>
        cases right with
        | nil =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, cO, List.map_reverse, List.append_assoc] using
              KO (Rule.xg aaK)
                (Symbol.dS :: cO left.reverse)
                ([] : List (Symbol Q))
        | cons b right =>
            simp only at hcd
            injection hcd with hd
            subst d
            simpa [encode, cO, List.map_reverse, List.append_assoc] using
              KO (Rule.WK aaK b)
                (Symbol.dS :: cO left.reverse)
                (cO right ++ [Symbol.dV])
private theorem erase_left {Q : Type*} (M : Machine Q)
    (q : Q) (a : Bool) (right left : List Bool) (Lm : M q a = none) :
    cV (system M) (encode ⟨q, left, a, right⟩)
      (encode ⟨q, [], a, right⟩) := by
  induction left with
  | nil => exact Relation.ReflTransGen.refl
  | cons b left ih =>
      have hs := KO (Rule.eraseLeft Lm b)
        (Symbol.dS :: cO left.reverse)
        (cO right ++ [Symbol.dV])
      have hs' : dQ (system M) (encode ⟨q, b :: left, a, right⟩)
          (encode ⟨q, left, a, right⟩) := by
        simpa [encode, cO, List.map_reverse, List.reverse_cons,
          List.map_append, List.append_assoc] using hs
      exact (Relation.ReflTransGen.single hs').trans ih
private theorem erase_right {Q : Type*} (M : Machine Q)
    (q : Q) (a : Bool) (left right : List Bool) (Lm : M q a = none) :
    cV (system M) (encode ⟨q, left, a, right⟩)
      (encode ⟨q, left, a, []⟩) := by
  induction right with
  | nil => exact Relation.ReflTransGen.refl
  | cons b right ih =>
      have hs := KO (Rule.RY Lm b)
        (Symbol.dS :: cO left.reverse)
        (cO right ++ [Symbol.dV])
      have hs' : dQ (system M) (encode ⟨q, left, a, b :: right⟩)
          (encode ⟨q, left, a, right⟩) := by
        simpa [encode, cO, List.map_reverse, List.append_assoc] using hs
      exact (Relation.ReflTransGen.single hs').trans ih
theorem ZO {Q : Type*} {M : Machine Q} {c : Config Q}
    (hc : step M c = none) :
    cV (system M) (encode c) (target : List (Symbol Q)) := by
  rcases c with ⟨q, left, a, right⟩
  have Lm : M q a = none := by
    cases h : M q a with
    | none => rfl
    | some cmd => simp [step, h] at hc
  refine (erase_left M q a right left Lm).trans
    ((erase_right M q a [] right Lm).trans ?_)
  exact Relation.ReflTransGen.single <| by
    simpa [encode, cO, target] using
      KO (Rule.halt Lm) ([] : List (Symbol Q)) []
theorem zY {Q : Type*} (c : Config Q) :
    (target : List (Symbol Q)) ≠ encode c := by
  intro h
  have := congrArg List.head? h
  simp [target, encode] at this
private theorem Od {Q : Type*} (q : Q) (w : List Bool) :
    Symbol.state q ∉ (cO w : List (Symbol Q)) := by
  simp [cO]
private def Xy {Q : Type*} : Symbol Q → Bool
  | Symbol.state _ => true
  | _ => false
private def jT {Q : Type*} (w : List (Symbol Q)) : ℕ :=
  w.countP Xy
@[simp] private theorem zo {Q : Type*}
    (b : Bool) (w : List (Symbol Q)) :
    jT (Symbol.tape b :: w) = jT w := by
  simp [jT, Xy]
@[simp] private theorem Lq {Q : Type*}
    (w : List (Symbol Q)) :
    jT (Symbol.dS :: w) = jT w := by
  simp [jT, Xy]
@[simp] private theorem KS {Q : Type*}
    (w : List (Symbol Q)) :
    jT (Symbol.dV :: w) = jT w := by
  simp [jT, Xy]
@[simp] private theorem Gk {Q : Type*}
    (q : Q) (w : List (Symbol Q)) :
    jT (Symbol.state q :: w) = jT w + 1 := by
  simp [jT, List.countP_cons, Xy]
@[simp]
private theorem RJ {Q : Type*} (w : List Bool) :
    jT (cO w : List (Symbol Q)) = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change jT (Symbol.tape b :: cO w) = 0
      simpa only [zo] using ih
@[simp]
private theorem Oc {Q : Type*} (u v : List (Symbol Q)) :
    jT (u ++ v) = jT u + jT v := by
  simp [jT, List.countP_append]
@[simp]
private theorem XJ {Q : Type*} (c : Config Q) :
    jT (encode c) = 1 := by
  have ML : jT ([] : List (Symbol Q)) = 0 := rfl
  simp only [encode, Oc, RJ,
    Lq, zo, Gk,
    KS, ML]
private theorem Uw {Q : Type*}
    {A B R S : List (Symbol Q)} {q q' : Q}
    (hA : ∀ p, Symbol.state p ∉ A)
    (hB : ∀ p, Symbol.state p ∉ B)
    (h : A ++ Symbol.state q :: R = B ++ Symbol.state q' :: S) :
    A = B ∧ q = q' ∧ R = S := by
  induction A generalizing B with
  | nil =>
      cases B with
      | nil =>
          simp only [List.nil_append] at h
          injection h with hq hRS
          injection hq with hqq
          exact ⟨rfl, hqq, hRS⟩
      | cons b B =>
          simp only [List.nil_append, List.cons_append] at h
          injection h with hb _
          have hm : Symbol.state q ∈ b :: B := by simp [← hb]
          exact (hB q hm).elim
  | cons a A ih =>
      cases B with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h
          injection h with ha _
          have hm : Symbol.state q' ∈ a :: A := by simp [ha]
          exact (hA q' hm).elim
      | cons b B =>
          simp only [List.cons_append] at h
          injection h with hab htail
          subst b
          have hAt : ∀ p, Symbol.state p ∉ A := by
            intro p hp
            exact hA p (by simp [hp])
          have hBt : ∀ p, Symbol.state p ∉ B := by
            intro p hp
            exact hB p (by simp [hp])
          obtain ⟨hAB, hqq, hRS⟩ := ih hAt hBt htail
          exact ⟨by simp [hAB], hqq, hRS⟩
private theorem gJ {Q : Type*} (c : Config Q)
    (u v : List (Symbol Q)) (a : Bool) (q : Q)
    (h : encode c = u ++ [Symbol.tape a, Symbol.state q] ++ v) :
    c.head = a ∧ c.state = q ∧
      u = Symbol.dS :: cO c.left.reverse ∧
      v = cO c.right ++ [Symbol.dV] := by
  let A : List (Symbol Q) :=
    Symbol.dS :: cO c.left.reverse ++ [Symbol.tape c.head]
  let B : List (Symbol Q) := u ++ [Symbol.tape a]
  have h' : A ++ Symbol.state c.state ::
      (cO c.right ++ [Symbol.dV]) =
      B ++ Symbol.state q :: v := by
    calc
      _ = encode c := by simp [A, encode, List.append_assoc]
      _ = u ++ [Symbol.tape a, Symbol.state q] ++ v := h
      _ = _ := by simp [B, List.append_assoc]
  have hA : ∀ p, Symbol.state p ∉ A := by
    intro p
    simp [A, Od]
  have hcount := congrArg jT h
  have hu0 : jT u = 0 := by
    have ML : jT ([] : List (Symbol Q)) = 0 := rfl
    simp only [XJ, Oc, zo,
      Gk, ML] at hcount
    omega
  have hB : ∀ p, Symbol.state p ∉ B := by
    intro p
    simp only [B, List.mem_append, List.mem_singleton]
    rintro (hp | hp)
    · have hz := (List.countP_eq_zero.mp hu0) (Symbol.state p) hp
      simp [Xy] at hz
    · simp at hp
  obtain ⟨hAB, agY, hv⟩ := Uw hA hB h'
  have htail :
      (Symbol.dS :: cO c.left.reverse) ++
          [Symbol.tape c.head] = u ++ [Symbol.tape a] := by
    simpa [A, B, List.append_assoc] using hAB
  have hlast := congrArg List.reverse htail
  have hhead : c.head = a := by
    simp only [List.reverse_append, List.reverse_singleton] at hlast
    injection hlast with adn _
    injection adn
  subst a
  have hu : u = Symbol.dS :: cO c.left.reverse := by
    apply List.append_cancel_right
    exact htail.symm
  exact ⟨rfl, agY, hu, hv.symm⟩
private theorem En {Q : Type*}
    (u : List (Symbol Q)) (w : List Bool) :
    u ++ [Symbol.dS] ≠ (cO w : List (Symbol Q)) := by
  induction w generalizing u with
  | nil => simp [cO]
  | cons b w ih =>
      cases u with
      | nil => simp [cO]
      | cons x u =>
          simp only [cO, List.map_cons, List.cons_append]
          intro h
          injection h with _ ht
          exact ih u ht
private theorem HW {Q : Type*}
    (u : List (Symbol Q)) (w : List Bool)
    (h : u ++ [Symbol.dS] =
      Symbol.dS :: (cO w : List (Symbol Q))) :
    u = [] ∧ w = [] := by
  cases w with
  | nil =>
      simp [cO] at h
      exact ⟨h, rfl⟩
  | cons b w =>
      cases u with
      | nil => simp [cO] at h
      | cons x u =>
          simp only [List.cons_append] at h
          injection h with _ ht
          exact (En u (b :: w) ht).elim
private theorem Aw {Q : Type*}
    (u : List (Symbol Q)) (left : List Bool) (b : Bool)
    (h : u ++ [Symbol.tape b] =
      Symbol.dS :: (cO left.reverse : List (Symbol Q))) :
    ∃ rest, left = b :: rest ∧
      u = Symbol.dS :: cO rest.reverse := by
  cases left with
  | nil =>
      cases u <;> simp [cO] at h
  | cons b' rest =>
      have htail : u ++ [Symbol.tape b] =
          (Symbol.dS :: cO rest.reverse) ++
            [Symbol.tape b'] := by
        simpa [cO, List.reverse_cons, List.map_append,
          List.append_assoc] using h
      have hlast := congrArg List.reverse htail
      have hb : b = b' := by
        simp only [List.reverse_append, List.reverse_singleton] at hlast
        injection hlast with adn _
        injection adn
      subst b'
      refine ⟨rest, rfl, ?_⟩
      apply List.append_cancel_right
      exact htail
private theorem KI {Q : Type*}
    (r : List (Symbol Q)) (w : List Bool)
    (h : Symbol.dV :: r =
      (cO w : List (Symbol Q)) ++ [Symbol.dV]) :
    r = [] ∧ w = [] := by
  cases w with
  | nil =>
      simp [cO] at h
      exact ⟨h, rfl⟩
  | cons b w => simp [cO] at h
private theorem Dv {Q : Type*}
    (r : List (Symbol Q)) (right : List Bool) (b : Bool)
    (h : Symbol.tape b :: r =
      (cO right : List (Symbol Q)) ++ [Symbol.dV]) :
    ∃ rest, right = b :: rest ∧
      r = cO rest ++ [Symbol.dV] := by
  cases right with
  | nil => simp [cO] at h
  | cons b' rest =>
      simp only [cO, List.map_cons, List.cons_append] at h
      injection h with hb hr
      injection hb with hbb
      exact ⟨rest, by simp [hbb], hr⟩
private def marker {Q : Type*} : Symbol Q → List Bool
  | Symbol.dS => [false]
  | Symbol.dV => [true]
  | _ => []
private def markers {Q : Type*} (w : List (Symbol Q)) : List Bool :=
  w.flatMap marker
@[simp] private theorem NU {Q : Type*}
    (b : Bool) (w : List (Symbol Q)) :
    markers (Symbol.tape b :: w) = markers w := rfl
@[simp] private theorem WB {Q : Type*}
    (q : Q) (w : List (Symbol Q)) :
    markers (Symbol.state q :: w) = markers w := rfl
@[simp] private theorem OQ {Q : Type*}
    (w : List (Symbol Q)) :
    markers (Symbol.dS :: w) = false :: markers w := rfl
@[simp] private theorem NR {Q : Type*}
    (w : List (Symbol Q)) :
    markers (Symbol.dV :: w) = true :: markers w := rfl
@[simp]
private theorem Uk {Q : Type*} (u v : List (Symbol Q)) :
    markers (u ++ v) = markers u ++ markers v := by
  simp [markers, List.flatMap_append]
@[simp]
private theorem WA {Q : Type*} (w : List Bool) :
    markers (cO w : List (Symbol Q)) = [] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      change markers (Symbol.tape b :: cO w) = []
      simpa only [NU] using ih
@[simp]
private theorem aat {Q : Type*} (c : Config Q) :
    markers (encode c) = [false, true] := by
  have adq : markers ([] : List (Symbol Q)) = [] := rfl
  simp only [encode, Uk, WA,
    OQ, NU, WB,
    NR, adq, List.append_nil]
  rfl
@[simp]
private theorem aau {Q : Type*} :
    markers (target : List (Symbol Q)) = [true, false] := rfl
private theorem XL {Q : Type*} (c : Config Q)
    (l r : List (Symbol Q)) :
    encode c ≠ l ++ (target : List (Symbol Q)) ++ r := by
  intro h
  have hm : [false, true] = markers l ++ [true, false] ++ markers r := by
    simpa only [aat, Uk, aau] using
      congrArg markers h
  have hlen := congrArg List.length hm
  have hl : (markers l).length = 0 := by
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  have hr : (markers r).length = 0 := by
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  have ahu : markers l = [] := List.length_eq_zero_iff.mp hl
  have ahA : markers r = [] := List.length_eq_zero_iff.mp hr
  simp [ahu, ahA] at hm
private theorem SZ {Q : Type*} {M : Machine Q}
    {c d : Config Q} {l r x y : List (Symbol Q)}
    (adi : Rule M x y) (hsource : encode c = l ++ x ++ r)
    (hstep : step M c = some d) :
    l ++ y ++ r = encode d := by
  cases adi with
  | @halt q a Lm =>
      have ho : encode c = (l ++ [Symbol.dS]) ++
          [Symbol.tape a, Symbol.state q] ++
          (Symbol.dV :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩ := gJ c _ _ a q ho
      have hc : M c.state c.head = none := by simpa [ha, hq] using Lm
      simp [step, hc] at hstep
  | @eraseLeft q a Lm b =>
      have ho : encode c = (l ++ [Symbol.tape b]) ++
          [Symbol.tape a, Symbol.state q] ++ r := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩ := gJ c _ _ a q ho
      have hc : M c.state c.head = none := by simpa [ha, hq] using Lm
      simp [step, hc] at hstep
  | @RY q a Lm b =>
      have ho : encode c = l ++ [Symbol.tape a, Symbol.state q] ++
          (Symbol.tape b :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, -, -⟩ := gJ c _ _ a q ho
      have hc : M c.state c.head = none := by simpa [ha, hq] using Lm
      simp [step, hc] at hstep
  | @zV q a q' a' aaK =>
      have ho : encode c = (l ++ [Symbol.dS]) ++
          [Symbol.tape a, Symbol.state q] ++ r := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ := gJ c _ _ a q ho
      obtain ⟨hl, abq⟩ := HW l c.left.reverse hp
      have hleft : c.left = [] := by simpa using abq
      have hc : M c.state c.head = some ⟨q', a', Direction.left⟩ := by
        simpa [ha, hq] using aaK
      have hd : d = ⟨q', [], false, a' :: c.right⟩ := by
        simpa [step, hc, hleft] using hstep.symm
      subst d
      rw [hl, hs]
      simp [encode, cO]
  | @YO q a q' a' aaK b =>
      have ho : encode c = (l ++ [Symbol.tape b]) ++
          [Symbol.tape a, Symbol.state q] ++ r := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ := gJ c _ _ a q ho
      obtain ⟨left, hleft, hl⟩ := Aw l c.left b hp
      have hc : M c.state c.head = some ⟨q', a', Direction.left⟩ := by
        simpa [ha, hq] using aaK
      have hd : d = ⟨q', left, b, a' :: c.right⟩ := by
        simpa [step, hc, hleft] using hstep.symm
      subst d
      rw [hl, hs]
      simp [encode, cO, List.append_assoc]
  | @xg q a q' a' aaK =>
      have ho : encode c = l ++ [Symbol.tape a, Symbol.state q] ++
          (Symbol.dV :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ := gJ c _ _ a q ho
      obtain ⟨hr, hright⟩ := KI r c.right hs
      have hc : M c.state c.head = some ⟨q', a', Direction.right⟩ := by
        simpa [ha, hq] using aaK
      have hd : d = ⟨q', a' :: c.left, false, []⟩ := by
        simpa [step, hc, hright] using hstep.symm
      subst d
      rw [hp, hr]
      simp [encode, cO, List.append_assoc]
  | @WK q a q' a' aaK b =>
      have ho : encode c = l ++ [Symbol.tape a, Symbol.state q] ++
          (Symbol.tape b :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ := gJ c _ _ a q ho
      obtain ⟨right, hright, hr⟩ := Dv r c.right b hs
      have hc : M c.state c.head = some ⟨q', a', Direction.right⟩ := by
        simpa [ha, hq] using aaK
      have hd : d = ⟨q', a' :: c.left, b, right⟩ := by
        simpa [step, hc, hright] using hstep.symm
      subst d
      rw [hp, hr]
      simp [encode, cO, List.append_assoc]
private theorem QH {Q : Type*} {M : Machine Q}
    {c d : Config Q} {l r x y : List (Symbol Q)}
    (adi : Rule M x y) (hsource : encode c = l ++ y ++ r)
    (hstep : step M c = some d) :
    ∃ p, l ++ x ++ r = encode p ∧ step M p = some c := by
  rcases c with ⟨qc, left₀, a₀, right₀⟩
  cases adi with
  | @halt q a Lm =>
      have ht : encode (⟨qc, left₀, a₀, right₀⟩ : Config Q) =
          l ++ (target : List (Symbol Q)) ++ r := by
        simpa [target, List.append_assoc] using hsource
      exact (XL ⟨qc, left₀, a₀, right₀⟩ l r ht).elim
  | @eraseLeft q a Lm b =>
      obtain ⟨ha, hq, -, -⟩ :=
        gJ (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          l r a q (by simpa [List.append_assoc] using hsource)
      change a₀ = a at ha
      change qc = q at hq
      have hc : M qc a₀ = none := by simpa [ha, hq] using Lm
      simp [step, hc] at hstep
  | @RY q a Lm b =>
      obtain ⟨ha, hq, -, -⟩ :=
        gJ (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          l r a q (by simpa [List.append_assoc] using hsource)
      change a₀ = a at ha
      change qc = q at hq
      have hc : M qc a₀ = none := by simpa [ha, hq] using Lm
      simp [step, hc] at hstep
  | @zV q a q' a' aaK =>
      have ho : encode (⟨qc, left₀, a₀, right₀⟩ : Config Q) =
          (l ++ [Symbol.dS]) ++
            [Symbol.tape false, Symbol.state q'] ++
            (Symbol.tape a' :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        gJ
          (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          _ _ false q' ho
      change a₀ = false at ha
      change qc = q' at hq
      obtain ⟨hl, abq⟩ := HW l left₀.reverse hp
      have hleft : left₀ = [] := by simpa using abq
      obtain ⟨right, hright, hr⟩ :=
        Dv r right₀ a' hs
      subst qc
      subst a₀
      subst left₀
      subst right₀
      refine ⟨⟨q, [], a, right⟩, ?_, ?_⟩
      · rw [hl, hr]
        simp [encode, cO]
      · simp [step, aaK]
  | @YO q a q' a' aaK b =>
      have ho : encode (⟨qc, left₀, a₀, right₀⟩ : Config Q) =
          l ++ [Symbol.tape b, Symbol.state q'] ++
            (Symbol.tape a' :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        gJ
          (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          _ _ b q' ho
      change a₀ = b at ha
      change qc = q' at hq
      obtain ⟨right, hright, hr⟩ :=
        Dv r right₀ a' hs
      subst qc
      subst a₀
      subst right₀
      refine ⟨⟨q, b :: left₀, a, right⟩, ?_, ?_⟩
      · rw [hp, hr]
        simp [encode, cO, List.append_assoc]
      · simp [step, aaK]
  | @xg q a q' a' aaK =>
      have ho : encode (⟨qc, left₀, a₀, right₀⟩ : Config Q) =
          (l ++ [Symbol.tape a']) ++
            [Symbol.tape false, Symbol.state q'] ++
            (Symbol.dV :: r) := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        gJ
          (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          _ _ false q' ho
      change a₀ = false at ha
      change qc = q' at hq
      obtain ⟨left, hleft, hl⟩ := Aw l left₀ a' hp
      obtain ⟨hr, hright⟩ := KI r right₀ hs
      subst qc
      subst a₀
      subst left₀
      subst right₀
      refine ⟨⟨q, left, a, []⟩, ?_, ?_⟩
      · rw [hl, hr]
        simp [encode, cO, List.append_assoc]
      · simp [step, aaK]
  | @WK q a q' a' aaK b =>
      have ho : encode (⟨qc, left₀, a₀, right₀⟩ : Config Q) =
          (l ++ [Symbol.tape a']) ++
            [Symbol.tape b, Symbol.state q'] ++ r := by
        simpa [List.append_assoc] using hsource
      obtain ⟨ha, hq, hp, hs⟩ :=
        gJ
          (⟨qc, left₀, a₀, right₀⟩ : Config Q)
          _ _ b q' ho
      change a₀ = b at ha
      change qc = q' at hq
      obtain ⟨left, hleft, hl⟩ := Aw l left₀ a' hp
      subst qc
      subst a₀
      subst left₀
      refine ⟨⟨q, left, a, b :: right₀⟩, ?_, ?_⟩
      · rw [hl, hs]
        simp [encode, cO, List.append_assoc]
      · simp [step, aaK]
theorem aaT {Q : Type*} {M : Machine Q} {c d : Config Q}
    (hstep : step M c = some d) {w : List (Symbol Q)}
    (ahz : dQ (system M) (encode c) w) :
    w = encode d ∨ ∃ p, w = encode p ∧ step M p = some c := by
  rcases ahz with ⟨l, r, x, y, adi, h⟩
  change Rule M x y at adi
  rcases h with ⟨hsource, htarget⟩ | ⟨hsource, htarget⟩
  · exact Or.inl <| htarget.trans (SZ adi hsource hstep)
  · right
    obtain ⟨p, agS, agR⟩ :=
      QH adi hsource hstep
    exact ⟨p, htarget.trans agS, agR⟩
def coding {Q : Type*} (M : Machine Q) :
    El.Coding (Config Q) (Symbol Q) where
  step := step M
  system := system M
  encode := encode
  target := target
  zY := zY
  Jy := ZP
  WU := ZO
  classify := fun hstep ahz => aaT hstep ahz
theorem terminates_iff {Q : Type*} (M : Machine Q) (c : Config Q) :
    El.Terminates (step M) c ↔
      cV (system M) (encode c) (target : List (Symbol Q)) :=
  @El.Coding.terminates_iff (Config Q) (Symbol Q) (coding M) c
end bT
end Undecidability
end
section
namespace Undecidability
open Turing
namespace jr
inductive Phase (Q : Type*)
  | normal (q : Q)
  | xP (q : Q)
instance {Q : Type*} [Finite Q] : Finite (Phase Q) :=
  Finite.of_injective
    (fun s => match s with
      | Phase.normal q => (false, q)
      | Phase.xP q => (true, q))
    (by intro a b h; cases a <;> cases b <;> simp_all)
def machine {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q) :
    bT.Machine (Phase Q)
  | Phase.normal q, a =>
      match M q a with
      | none => none
      | some (q', TM0.Stmt.move d) =>
          some ⟨Phase.normal q', a,
            match d with
            | Turing.Dir.left => bT.Direction.left
            | Turing.Dir.right => bT.Direction.right⟩
      | some (q', TM0.Stmt.write b) =>
          some ⟨Phase.xP q', b, bT.Direction.right⟩
  | Phase.xP q, a =>
      some ⟨Phase.normal q, a, bT.Direction.left⟩
def init {Q : Type*} [Inhabited Q] (input : List Bool) :
    bT.Config (Phase Q) :=
  match input with
  | [] => ⟨Phase.normal default, [], false, []⟩
  | a :: right => ⟨Phase.normal default, [], a, right⟩
def Represents {Q : Type*} [Inhabited Q]
    (c : TM0.Cfg Bool Q) (d : bT.Config (Phase Q)) : Prop :=
  ∃ q, d.state = Phase.normal q ∧ c.q = q ∧
    c.Tape = Turing.Tape.mk₂ d.left (d.head :: d.right)
private theorem Zr {Q : Type*} [Inhabited Q] (input : List Bool) :
    Represents (TM0.init input) (init input : bT.Config (Phase Q)) := by
  cases input with
  | nil =>
      exact ⟨default, rfl, rfl, rfl⟩
  | cons a right =>
      exact ⟨default, rfl, rfl, rfl⟩
theorem respects {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q) :
    StateTransition.Respects (TM0.step M) (bT.step (machine M))
      Represents := by
  intro c d hcd
  rcases hcd with ⟨q, hdq, hcq, adn⟩
  rcases c with ⟨qc, tape⟩
  rcases d with ⟨phase, left, a, right⟩
  change phase = Phase.normal q at hdq
  change qc = q at hcq
  subst phase
  subst qc
  change tape = Turing.Tape.mk₂ left (a :: right) at adn
  subst tape
  cases Wq : M q a with
  | none =>
      simp [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
        bT.step, machine, Wq]
  | some cmd =>
      rcases cmd with ⟨q', ahj⟩
      cases ahj with
      | move dir =>
          simp only [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
            Turing.ListBlank.head_mk, List.headI_cons, Wq, Option.map_some]
          cases dir with
          | left =>
              cases left with
              | nil =>
                  refine ⟨⟨Phase.normal q', [], false, a :: right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [bT.step, machine, Wq])
              | cons b left =>
                  refine ⟨⟨Phase.normal q', left, b, a :: right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [bT.step, machine, Wq])
          | right =>
              cases right with
              | nil =>
                  refine ⟨⟨Phase.normal q', a :: left, false, []⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [bT.step, machine, Wq])
              | cons b right =>
                  refine ⟨⟨Phase.normal q', a :: left, b, right⟩, ?_, ?_⟩
                  · exact ⟨q', rfl, rfl, by
                      simp [Turing.Tape.mk₂, Turing.Tape.move, Turing.Tape.mk']⟩
                  · exact Relation.TransGen.single (by
                      simp [bT.step, machine, Wq])
      | write b =>
          simp only [TM0.step, Turing.Tape.mk₂, Turing.Tape.mk',
            Turing.ListBlank.head_mk, List.headI_cons, Wq, Option.map_some]
          cases right with
          | nil =>
              refine ⟨⟨Phase.normal q', left, b, [false]⟩, ?_, ?_⟩
              · exact ⟨q', rfl, rfl, by
                  simp only [Turing.Tape.write, Turing.Tape.mk₂,
                    Turing.Tape.mk', Turing.ListBlank.head_mk,
                    Turing.ListBlank.tail_mk, List.headI_cons,
                    List.tail_cons]
                  congr 1
                  exact Quotient.sound' (Or.inl ⟨1, rfl⟩)⟩
              ·
                have h₁ :
                    ⟨Phase.xP q', b :: left, false, []⟩ ∈
                      bT.step (machine M)
                        ⟨Phase.normal q, left, a, []⟩ := by
                  simp [bT.step, machine, Wq]
                have h₂ :
                    ⟨Phase.normal q', left, b, [false]⟩ ∈
                      bT.step (machine M)
                        ⟨Phase.xP q', b :: left, false, []⟩ := by
                  simp [bT.step, machine]
                have path₁ : StateTransition.Reaches₁
                    (bT.step (machine M))
                    ⟨Phase.normal q, left, a, []⟩
                    ⟨Phase.xP q', b :: left, false, []⟩ :=
                  Relation.TransGen.single h₁
                exact path₁.tail h₂
          | cons x right =>
              refine ⟨⟨Phase.normal q', left, b, x :: right⟩, ?_, ?_⟩
              · exact ⟨q', rfl, rfl, by
                  simp [Turing.Tape.mk₂, Turing.Tape.write, Turing.Tape.mk']⟩
              ·
                have h₁ :
                    ⟨Phase.xP q', b :: left, x, right⟩ ∈
                      bT.step (machine M)
                        ⟨Phase.normal q, left, a, x :: right⟩ := by
                  simp [bT.step, machine, Wq]
                have h₂ :
                    ⟨Phase.normal q', left, b, x :: right⟩ ∈
                      bT.step (machine M)
                        ⟨Phase.xP q', b :: left, x, right⟩ := by
                  simp [bT.step, machine]
                have path₁ : StateTransition.Reaches₁
                    (bT.step (machine M))
                    ⟨Phase.normal q, left, a, x :: right⟩
                    ⟨Phase.xP q', b :: left, x, right⟩ :=
                  Relation.TransGen.single h₁
                exact path₁.tail h₂
theorem FJ {Q : Type*} [Inhabited Q]
    (M : TM0.Machine Bool Q) (input : List Bool) :
    (StateTransition.eval (bT.step (machine M)) (init input)).Dom ↔
      (TM0.eval M input).Dom := by
  rw [TM0.eval]
  simpa using StateTransition.tr_eval_dom (respects M) (Zr input)
theorem KW {Q : Type*} [Inhabited Q]
    (M : TM0.Machine Bool Q) (input : List Bool) :
    El.Terminates (bT.step (machine M)) (init input) ↔
      (TM0.eval M input).Dom :=
  El.Pv.trans (FJ M input)
theorem RP {Q : Type*} [Inhabited Q]
    (M : TM0.Machine Bool Q) (input : List Bool) :
    cV (bT.system (machine M))
        (bT.encode (init input))
        (bT.target : List (bT.Symbol (Phase Q))) ↔
      (TM0.eval M input).Dom :=
  (bT.terminates_iff (machine M) (init input)).symm.trans
    (KW M input)
theorem Xb {Q : Type*} [Inhabited Q] [Finite Q]
    (M : TM0.Machine Bool Q) :
    Set.Finite (bT.system (machine M)) :=
  bT.Pt _
end jr
end Undecidability
end
section
namespace Undecidability
open Turing
namespace nS
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
variable [Fintype Γ] [Fintype σ]
noncomputable abbrev State (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) :=
  dK.support B M S
noncomputable abbrev YL (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) :=
  bT.Symbol (jr.Phase (State B M S))
noncomputable def tW (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM1.Supports M S) :
    bT.Machine (jr.Phase (State B M S)) :=
  @jr.machine (State B M S)
    (dK.lK B M S hS)
    (dK.Jj B M S hS)
noncomputable def start (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM1.Supports M S)
    (input : List Γ) : List (YL B M S) :=
  bT.encode <|
    @jr.init (State B M S)
      (dK.lK B M S hS)
      (dK.rF B input)
private def YU {Q : Type*} [Inhabited Q] (input : List Bool) :
    List (bT.Symbol (jr.Phase Q)) :=
  bT.encode (jr.init input :
    bT.Config (jr.Phase Q))
private theorem Qk {Q : Type*} [Inhabited Q] [Finite Q]
    [Primcodable (bT.Symbol (jr.Phase Q))] :
    Computable (@YU Q inferInstance) := by
  let tape : Bool → bT.Symbol (jr.Phase Q) :=
    bT.Symbol.tape
  have adn : Computable tape :=
    (Primrec.dom_finite tape).to_comp
  have hhead : Computable fun input : List Bool => tape input.headI :=
    adn.comp Primrec.list_headI.to_comp
  have htail : Computable fun input : List Bool =>
      input.tail.map tape :=
    (Primrec.list_map Primrec.list_tail
      ((Primrec.dom_finite tape).comp₂ Primrec₂.right)).to_comp
  have hprefix : Computable fun input : List Bool =>
      [bT.Symbol.dS, tape input.headI,
        bT.Symbol.state (jr.Phase.normal (default : Q))] :=
    Computable.list_cons.comp
      (Computable.const bT.Symbol.dS)
      (Computable.list_cons.comp hhead
        (Computable.const
          [bT.Symbol.state
            (jr.Phase.normal (default : Q))]))
  have agi : Computable fun input : List Bool =>
      input.tail.map tape ++ [bT.Symbol.dV] :=
    Computable.list_append.comp htail
      (Computable.const [bT.Symbol.dV])
  exact (Computable.list_append.comp hprefix agi).of_eq fun input => by
    cases input <;>
      simp [YU, jr.init, bT.encode,
        bT.cO, tape]
theorem YD (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM1.Supports M S)
    [Primcodable Γ] [Primcodable (YL B M S)] :
    Computable (start B M S hS) := by
  let : Inhabited (State B M S) :=
    dK.lK B M S hS
  exact (Qk (Q := State B M S)).comp
    (dK.Qm B)
theorem XO (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM1.Supports M S)
    (input : List Γ) :
    cV (bT.system (tW B M S hS))
        (start B M S hS input)
        (bT.target : List (YL B M S)) ↔
      (TM1.eval M input).Dom := by
  let : Inhabited (State B M S) :=
    dK.lK B M S hS
  exact (jr.RP
    (dK.Jj B M S hS)
    (dK.rF B input)).trans
      (dK.UR B M S hS input)
theorem Pt (B : dK.Code Γ)
    (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM1.Supports M S) :
    Set.Finite (bT.system (tW B M S hS)) := by
  let : Inhabited (State B M S) :=
    dK.lK B M S hS
  exact jr.Xb
    (dK.Jj B M S hS)
end nS
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
def cP {α : Type*} {r : ℕ}
    (F E : Fin r → List α) : gI α :=
  Set.range fun i => (F i, E i)
structure Embedding {α β : Type*} [Primcodable α] [Primcodable β]
    (S : gI α) (T : gI β) where
  encode : List α → List β
  jo : Computable encode
  oM : ∀ X Y, cV S X Y ↔ cV T (encode X) (encode Y)
namespace Embedding
def comp {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {S : gI α} {T : gI β} {U : gI γ}
    (g : Embedding T U) (f : Embedding S T) : Embedding S U where
  encode := g.encode ∘ f.encode
  jo := g.jo.comp f.jo
  oM := fun X Y => (f.oM X Y).trans
    (g.oM (f.encode X) (f.encode Y))
theorem LW {α β : Type*}
    [Primcodable α] [Primcodable β]
    {S : gI α} {T : gI β}
    (f : Embedding S T) (P : List α)
    (h : ¬ ComputablePred fun Q : List α => cV S Q P) :
    ¬ ComputablePred fun Q : List β => cV T Q (f.encode P) := by
  apply jF h
  exact ⟨f.encode, f.jo, fun Q => f.oM Q P⟩
end Embedding
structure wI where
  tJ : ℕ
  fF : ℕ
  PV : 0 < tJ
  pN : 0 < fF
  F : Fin fF → List (Fin tJ)
  E : Fin fF → List (Fin tJ)
  P : List (Fin tJ)
  undecidable :
    ¬ ComputablePred fun Q : List (Fin tJ) =>
      cV (cP F E) Q P
def uO : Prop :=
  ∃ U₃ V₃ P₀ : List (Fin 2),
    U₃ ≠ [] ∧
    V₃ ≠ [] ∧
    P₀ ≠ [] ∧
    ¬ ComputablePred fun Q : List (Fin 2) =>
      cV (kN U₃ V₃) Q P₀
def vT : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
    (F E : Fin r → List (Fin n)) →
    ∃ U₃ V₃ : List (Fin 2),
      U₃ ≠ [] ∧ V₃ ≠ [] ∧
      ∃ reduction : Embedding (cP F E) (kN U₃ V₃),
        ∀ W, reduction.encode W ≠ []
theorem qP
    (aco : vT)
    (seed : wI) : uO := by
  obtain ⟨U₃, V₃, hU₃, hV₃, reduction, hnonempty⟩ :=
    aco seed.tJ seed.fF
      seed.PV seed.pN seed.F seed.E
  refine ⟨U₃, V₃, reduction.encode seed.P, hU₃, hV₃,
    hnonempty seed.P, ?_⟩
  exact reduction.LW seed.P seed.undecidable
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace VJ
noncomputable section
variable {α β : Type*}
def jR (T : gI α) (hT : T.Finite) : ℕ :=
  @Fintype.card T hT.fintype
def KM (T : gI α) (hT : T.Finite) :
    T ≃ Fin (jR T hT) := by
  letI : Fintype T := hT.fintype
  exact Fintype.equivFin T
def UJ (T : gI α) (hT : T.Finite) :
    Fin (jR T hT + 1) → List α :=
  Fin.cases [] fun i => (KM T hT).symm i |>.1.1
def UH (T : gI α) (hT : T.Finite) :
    Fin (jR T hT + 1) → List α :=
  Fin.cases [] fun i => (KM T hT).symm i |>.1.2
theorem UK (T : gI α) (hT : T.Finite) :
    cP (UJ T hT) (UH T hT) =
      insert ([], []) T := by
  ext pair
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · exact Set.mem_insert_iff.mpr (Or.inr ((KM T hT).symm j).2)
  · intro hp
    rcases Set.mem_insert_iff.mp hp with hid | agA
    · subst pair
      exact ⟨0, rfl⟩
    · let z : T := ⟨pair, agA⟩
      refine ⟨Fin.succ (KM T hT z), ?_⟩
      have hz : (KM T hT).symm (KM T hT z) = z :=
        (KM T hT).symm_apply_apply z
      exact Prod.ext (congrArg (fun w => w.1.1) hz)
        (congrArg (fun w => w.1.2) hz)
private theorem TK {T : gI α}
    {X Y : List α} (h : dQ (insert ([], []) T) X Y) :
    X = Y ∨ dQ T X Y := by
  rcases h with ⟨l, r, x, y, hxy, nC⟩
  rcases Set.mem_insert_iff.mp hxy with hid | hT
  · injection hid with hx hy
    subst x
    subst y
    rcases nC with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl (hX.trans hY.symm)
    · exact Or.inl (hX.trans hY.symm)
  · exact Or.inr ⟨l, r, x, y, hT, nC⟩
theorem Vg (T : gI α) (X Y : List α) :
    cV (insert ([], []) T) X Y ↔ cV T X Y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        rcases TK hstep with heq | hT
        · subst heq
          exact ih
        · exact ih.tail hT
  · intro h
    exact h.lift id fun _ _ hstep => by
      rcases hstep with ⟨l, r, x, y, hxy, nC⟩
      exact ⟨l, r, x, y, Set.mem_insert_iff.mpr (Or.inr hxy), nC⟩
theorem aai (T : gI α) (hT : T.Finite)
    (X Y : List α) :
    cV (cP (UJ T hT) (UH T hT)) X Y ↔
      cV T X Y := by
  rw [UK, Vg]
def kS (e : α ≃ β) (W : List α) : List β := W.map e
@[simp] theorem pH (e : α ≃ β) (X Y : List α) :
    kS e (X ++ Y) = kS e X ++ kS e Y := by
  simp [kS]
@[simp] theorem mapWord_symm_mapWord (e : α ≃ β) (W : List α) :
    kS e.symm (kS e W) = W := by
  simp [kS]
theorem Wz [Primcodable α] [Primcodable β] [Finite α]
    (e : α ≃ β) : Computable (kS e) :=
  (Primrec.list_map Primrec.id
    ((Primrec.dom_finite e).comp₂ Primrec₂.right)).to_comp
def OP {s : ℕ} (e : α ≃ β) (F : Fin s → List α) :
    Fin s → List β := fun i => kS e (F i)
def OO {s : ℕ} (e : α ≃ β) (E : Fin s → List α) :
    Fin s → List β := fun i => kS e (E i)
private theorem adp {s : ℕ} (e : α ≃ β)
    (F E : Fin s → List α) {X Y : List α}
    (h : dQ (cP F E) X Y) :
    dQ (cP (OP e F) (OO e E))
      (kS e X) (kS e Y) := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨kS e l, kS e r, OP e F i, OO e E i,
    ⟨i, rfl⟩, ?_⟩
  rcases nC with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl ⟨by simpa [OP, pH] using congrArg (kS e) hX,
      by simpa [OO, pH] using congrArg (kS e) hY⟩
  · exact Or.inr ⟨by simpa [OO, pH] using congrArg (kS e) hX,
      by simpa [OP, pH] using congrArg (kS e) hY⟩
private theorem acf {s : ℕ} (e : α ≃ β)
    (F E : Fin s → List α) {X Y : List β}
    (h : dQ (cP (OP e F) (OO e E)) X Y) :
    dQ (cP F E) (kS e.symm X) (kS e.symm Y) := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨kS e.symm l, kS e.symm r, F i, E i,
    ⟨i, rfl⟩, ?_⟩
  rcases nC with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · left
    constructor
    · simpa [OP, pH] using congrArg (kS e.symm) hX
    · simpa [OO, pH] using congrArg (kS e.symm) hY
  · right
    constructor
    · simpa [OO, pH] using congrArg (kS e.symm) hX
    · simpa [OP, pH] using congrArg (kS e.symm) hY
def Xj {s : ℕ} [Primcodable α] [Primcodable β] [Finite α]
    (e : α ≃ β) (F E : Fin s → List α) :
    Embedding (cP F E)
      (cP (OP e F) (OO e E)) where
  encode := kS e
  jo := Wz e
  oM := fun X Y => by
    constructor
    · intro h
      exact h.lift (kS e) fun _ _ hstep => adp e F E hstep
    · intro h
      have hd := h.lift (kS e.symm)
        fun _ _ hstep => acf e F E hstep
      change Relation.ReflTransGen (dQ (cP F E))
        (kS e.symm (kS e X)) (kS e.symm (kS e Y)) at hd
      change Relation.ReflTransGen (dQ (cP F E)) X Y
      simpa using hd
theorem RD [Fintype α] [Nonempty α] [Primcodable α]
    (T : gI α) (hT : T.Finite) (P : List α)
    (aha : ¬ ComputablePred fun Q : List α => cV T Q P) :
    ∃ seed : wI,
      seed.tJ = Fintype.card α ∧
      seed.fF = jR T hT + 1 := by
  let e := Fintype.equivFin α
  let Fα := UJ T hT
  let Eα := UH T hT
  let ahF := OP e Fα
  let ahE := OO e Eα
  have ahs : ¬ ComputablePred fun Q : List α =>
      cV (cP Fα Eα) Q P := by
    intro ahL
    apply aha
    exact ahL.of_eq fun Q => aai T hT Q P
  have ade : ¬ ComputablePred fun Q : List (Fin (Fintype.card α)) =>
      cV (cP ahF ahE) Q (kS e P) :=
    (Xj e Fα Eα).LW P ahs
  refine ⟨{
    tJ := Fintype.card α
    fF := jR T hT + 1
    PV := Fintype.card_pos
    pN := by omega
    F := ahF
    E := ahE
    P := kS e P
    undecidable := ade
  }, rfl, rfl⟩
end
end VJ
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Ly
open Turing
noncomputable def rH : dK.Code kV :=
  dK.aaS kV
noncomputable abbrev oD (c : ToPartrec.Code) :=
  nS.YL rH kB (pI c)
noncomputable def ZT (c : ToPartrec.Code) :
    bT.Machine
      (jr.Phase
        (nS.State rH kB
          (pI c))) := by
  letI : Inhabited jV := eW c
  exact nS.tW rH kB
    (pI c) (nJ c)
noncomputable def Sm (c : ToPartrec.Code) :
    gI (oD c) :=
  bT.system (ZT c)
noncomputable def ZU (c : ToPartrec.Code) (input : List kV) :
    List (oD c) := by
  letI : Inhabited jV := eW c
  exact nS.start rH kB
    (pI c) (nJ c) input
theorem MQ (c : ToPartrec.Code)
    (input : List kV) :
    cV (Sm c) (ZU c input)
        (bT.target : List (oD c)) ↔
      letI : Inhabited jV := eW c
      (TM1.eval kB input).Dom := by
  let : Inhabited jV := eW c
  exact nS.XO rH kB
    (pI c) (nJ c) input
theorem XM (c : ToPartrec.Code) : (Sm c).Finite := by
  let : Inhabited jV := eW c
  exact nS.Pt rH kB
    (pI c) (nJ c)
noncomputable instance thueAlphabetFintype (c : ToPartrec.Code) :
    Fintype (oD c) := Fintype.ofFinite _
instance thueAlphabetNonempty (c : ToPartrec.Code) :
    Nonempty (oD c) := ⟨bT.Symbol.dS⟩
noncomputable instance thueAlphabetPrimcodable (c : ToPartrec.Code) :
    Primcodable (oD c) :=
  Primcodable.ofEquiv (Fin (Fintype.card (oD c)))
    (Fintype.equivFin (oD c))
theorem TP (c : ToPartrec.Code) :
    Computable (ZU c) := by
  let : Inhabited jV := eW c
  exact nS.YD rH kB
    (pI c) (nJ c)
theorem Ls (c : ToPartrec.Code)
    (hc : ∀ n, (c.eval [n]).Dom ↔ (oI n).Dom) :
    ¬ ComputablePred fun Q : List (oD c) =>
      cV (Sm c) Q
        (bT.target : List (oD c)) := by
  apply jF
    (FN c hc)
  exact ⟨ZU c, TP c,
    fun input => (MQ c input).symm⟩
theorem Jg :
    Nonempty Thue.bZ.wI := by
  obtain ⟨c, hc⟩ := Ka
  obtain ⟨seed, _, _⟩ :=
    Thue.bZ.VJ.RD
      (Sm c) (XM c)
      (bT.target : List (oD c))
      (Ls c hc)
  exact ⟨seed⟩
end Ly
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
abbrev A₂ := Fin 3
private abbrev cZ : A₂ := 0
private abbrev cD : A₂ := 1
private abbrev bF : A₂ := 2
def rho₂Letter : A₂ → List (Fin 2) := ![
  [(1 : Fin 2)],
  [(1 : Fin 2), 0],
  [(0 : Fin 2), 0]
]
def rho₂ (W : List A₂) : List (Fin 2) :=
  W.flatMap rho₂Letter
@[simp] theorem rho₂_cons (x : A₂) (W : List A₂) :
    rho₂ (x :: W) = rho₂Letter x ++ rho₂ W := by
  simp [rho₂]
@[simp] theorem rho₂_append (X Y : List A₂) :
    rho₂ (X ++ Y) = rho₂ X ++ rho₂ Y := by
  simp [rho₂]
theorem rho₂_computable : Computable rho₂ :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite rho₂Letter).comp₂ Primrec₂.right)).to_comp
def phi₂Aux : List (Fin 2) → List A₂
  | [] => []
  | x :: xs =>
      if x = 1 then
        cZ :: phi₂Aux xs
      else
        match xs with
        | [] => []
        | y :: ys =>
            if y = 1 then cD :: phi₂Aux ys else bF :: phi₂Aux ys
def phi₂ (W : List (Fin 2)) : List A₂ :=
  (phi₂Aux (W.reverse)).reverse
private theorem phi₂Aux_rho₂_reverse_append (W : List A₂)
    (Z : List (Fin 2)) :
    phi₂Aux ((rho₂ W).reverse ++ Z) = W.reverse ++ phi₂Aux Z := by
  induction W generalizing Z with
  | nil => simp [rho₂]
  | cons x W ih =>
      rw [rho₂_cons, List.reverse_append, List.append_assoc, ih]
      fin_cases x
      · simp only [rho₂Letter]
        rw [phi₂Aux.eq_def]
        simp [cZ]
      · simp only [rho₂Letter]
        rw [phi₂Aux.eq_def]
        simp [cD]
      · simp only [rho₂Letter]
        rw [phi₂Aux.eq_def]
        simp [bF]
@[simp] theorem phi₂_rho₂ (W : List A₂) : phi₂ (rho₂ W) = W := by
  have h := phi₂Aux_rho₂_reverse_append W []
  simp only [List.append_nil] at h
  rw [phi₂, h]
  simp [phi₂Aux]
theorem phi₂_append_rho₂ (X : List (Fin 2)) (W : List A₂) :
    phi₂ (X ++ rho₂ W) = phi₂ X ++ W := by
  have h := phi₂Aux_rho₂_reverse_append W X.reverse
  have h' := congrArg List.reverse h
  simpa [phi₂, List.reverse_append] using h'
theorem phi₂_context_rho₂ (l : List (Fin 2)) (X Y : List A₂) :
    phi₂ (l ++ rho₂ X ++ rho₂ Y) = phi₂ l ++ X ++ Y := by
  calc
    phi₂ (l ++ rho₂ X ++ rho₂ Y) =
        phi₂ (l ++ (rho₂ X ++ rho₂ Y)) := by rw [List.append_assoc]
    _ = phi₂ (l ++ rho₂ (X ++ Y)) := by rw [rho₂_append]
    _ = phi₂ l ++ (X ++ Y) := phi₂_append_rho₂ l (X ++ Y)
    _ = phi₂ l ++ X ++ Y := by rw [List.append_assoc]
private theorem phi₂_context_of_encoded_block (l block : List (Fin 2))
    (X Y : List A₂) (afx : block = rho₂ X) :
    phi₂ (l ++ block ++ rho₂ Y) = phi₂ l ++ X ++ Y := by
  subst block
  exact phi₂_context_rho₂ l X Y
private def rho₂Reverse (W : List A₂) : List (Fin 2) :=
  (rho₂ W.reverse).reverse
private theorem rho₂Reverse_cons (x : A₂) (W : List A₂) :
    rho₂Reverse (x :: W) = (rho₂Letter x).reverse ++ rho₂Reverse W := by
  simp [rho₂Reverse, rho₂]
private theorem fin₂_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  omega
private theorem fin₃_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  omega
@[simp] private theorem phi₂Aux_c (Z : List (Fin 2)) :
    phi₂Aux ((1 : Fin 2) :: Z) = cZ :: phi₂Aux Z := by
  rw [phi₂Aux.eq_def]
  simp
@[simp] private theorem phi₂Aux_dd (Z : List (Fin 2)) :
    phi₂Aux ((0 : Fin 2) :: 0 :: Z) = bF :: phi₂Aux Z := by
  rw [phi₂Aux.eq_def]
  simp
@[simp] private theorem phi₂Aux_dc (Z : List (Fin 2)) :
    phi₂Aux ((0 : Fin 2) :: 1 :: Z) = cD :: phi₂Aux Z := by
  rw [phi₂Aux.eq_def]
  simp
@[simp] private theorem rho₂Reverse_a (W : List A₂) :
    rho₂Reverse (cZ :: W) = (1 : Fin 2) :: rho₂Reverse W := by
  simpa [rho₂Letter, cZ] using rho₂Reverse_cons cZ W
@[simp] private theorem rho₂Reverse_b (W : List A₂) :
    rho₂Reverse (cD :: W) = (0 : Fin 2) :: 1 :: rho₂Reverse W := by
  simpa [rho₂Letter, cD] using rho₂Reverse_cons cD W
@[simp] private theorem rho₂Reverse_e (W : List A₂) :
    rho₂Reverse (bF :: W) = (0 : Fin 2) :: 0 :: rho₂Reverse W := by
  simpa [rho₂Letter, bF] using rho₂Reverse_cons bF W
private theorem phi₂Aux_reconstruct (Z : List (Fin 2)) :
    Z = rho₂Reverse (phi₂Aux Z) ∨
      Z = rho₂Reverse (phi₂Aux Z) ++ [(0 : Fin 2)] := by
  induction Z using List.twoStepInduction with
  | nil => exact Or.inl (by simp [phi₂Aux, rho₂Reverse, rho₂])
  | singleton x =>
      rcases fin₂_cases x with rfl | rfl
      · exact Or.inr (by simp [phi₂Aux.eq_def, rho₂Reverse, rho₂])
      · exact Or.inl (by
          rw [phi₂Aux_c, rho₂Reverse_a]
          simp [phi₂Aux, rho₂Reverse, rho₂])
  | cons_cons x y xs ih ih₁ =>
      rcases fin₂_cases x with rfl | rfl
      · rcases fin₂_cases y with rfl | rfl
        · rcases ih with h | h
          · exact Or.inl (by
              rw [phi₂Aux_dd, rho₂Reverse_e]
              exact congrArg ((0 : Fin 2) :: 0 :: ·) h)
          · exact Or.inr (by
              rw [phi₂Aux_dd, rho₂Reverse_e]
              simpa only [List.cons_append] using
                congrArg ((0 : Fin 2) :: 0 :: ·) h)
        · rcases ih with h | h
          · exact Or.inl (by
              rw [phi₂Aux_dc, rho₂Reverse_b]
              exact congrArg ((0 : Fin 2) :: 1 :: ·) h)
          · exact Or.inr (by
              rw [phi₂Aux_dc, rho₂Reverse_b]
              simpa only [List.cons_append] using
                congrArg ((0 : Fin 2) :: 1 :: ·) h)
      · have htail := ih₁ y
        rcases htail with h | h
        · exact Or.inl (by
            rw [phi₂Aux_c, rho₂Reverse_a]
            exact congrArg ((1 : Fin 2) :: ·) h)
        · exact Or.inr (by
            rw [phi₂Aux_c, rho₂Reverse_a]
            simpa only [List.cons_append] using congrArg ((1 : Fin 2) :: ·) h)
theorem rho₂_phi₂_reconstruct (W : List (Fin 2)) :
    rho₂ (phi₂ W) = W ∨ (0 : Fin 2) :: rho₂ (phi₂ W) = W := by
  have h := phi₂Aux_reconstruct W.reverse
  rcases h with h | h
  · left
    have := congrArg List.reverse h
    simpa [phi₂, rho₂Reverse] using this.symm
  · right
    have := congrArg List.reverse h
    simpa [phi₂, rho₂Reverse] using this.symm
def stage₂F (L : List A₂) : Fin 5 → List A₂ := ![
  [bF, cZ, cZ],
  [bF, cZ, cD],
  [bF, cD, cZ],
  [bF, cD, cD],
  L
]
def stage₂E (M : List A₂) : Fin 5 → List A₂ := ![
  [cZ, bF],
  [cD, bF],
  [cZ, bF],
  [cD, bF],
  M
]
def stage₂System (L M : List A₂) : gI A₂ :=
  cP (stage₂F L) (stage₂E M)
private theorem zC (U V : List (Fin 2)) (i : Fin 3)
    (l r : List (Fin 2)) :
    dQ (kN U V)
      (l ++ qC U i ++ r) (l ++ oN V i ++ r) :=
  ⟨l, r, qC U i, oN V i, ⟨i, rfl⟩,
    Or.inl ⟨rfl, rfl⟩⟩
theorem rho₂_rule (L M : List A₂) (i : Fin 5) :
    cV (kN (rho₂ L) (rho₂ M))
      (rho₂ (stage₂F L i)) (rho₂ (stage₂E M i)) := by
  fin_cases i
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho₂Letter, stage₂F, stage₂E, qC, oN, cZ, cD, bF] using
        zC (rho₂ L) (rho₂ M) 1 [] [])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho₂Letter, stage₂F, stage₂E, qC, oN, cZ, cD, bF] using
        zC (rho₂ L) (rho₂ M) 1 [] [(0 : Fin 2)])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho₂Letter, stage₂F, stage₂E, qC, oN, cZ, cD, bF] using
        zC (rho₂ L) (rho₂ M) 0 [] [])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho₂Letter, stage₂F, stage₂E, qC, oN, cZ, cD, bF] using
        zC (rho₂ L) (rho₂ M) 0 [] [(0 : Fin 2)])
  · exact Relation.ReflTransGen.single
      (by simpa [rho₂, rho₂Letter, stage₂F, stage₂E, qC, oN, cZ, cD, bF] using
        zC (rho₂ L) (rho₂ M) 2 [] [])
theorem rho₂_step (L M : List A₂) {X Y : List A₂}
    (h : dQ (stage₂System L M) X Y) :
    cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y) := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [rho₂_append] using
      nF (rho₂ l) (rho₂ r) (rho₂_rule L M i)
  · simpa only [rho₂_append] using
      nF (rho₂ l) (rho₂ r) (uL (rho₂_rule L M i))
theorem rho₂_forward (L M : List A₂) {X Y : List A₂}
    (h : cV (stage₂System L M) X Y) :
    cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (rho₂_step L M hbc)
theorem rho₂_ne_nil {W : List A₂} (hW : W ≠ []) : rho₂ W ≠ [] := by
  cases W with
  | nil => contradiction
  | cons x W =>
      fin_cases x <;> simp [rho₂, rho₂Letter]
private theorem stage₂_rule_step (L M : List A₂) (i : Fin 5)
    (l r : List A₂) :
    dQ (stage₂System L M)
      (l ++ stage₂F L i ++ r) (l ++ stage₂E M i ++ r) :=
  ⟨l, r, stage₂F L i, stage₂E M i, ⟨i, rfl⟩,
    Or.inl ⟨rfl, rfl⟩⟩
theorem phi₂_short_rule (L M : List A₂) (i : Fin 3) (hi : i ≠ 2)
    (l r : List (Fin 2)) :
    cV (stage₂System L M)
      (phi₂ (l ++ qC (rho₂ L) i ++ r))
      (phi₂ (l ++ oN (rho₂ M) i ++ r)) := by
  rcases rho₂_phi₂_reconstruct r with hr | hr
  · rcases fin₃_cases i with hi0 | hi1 | hi2
    · have hF : qC (rho₂ L) 0 = rho₂ [bF, cD, cZ] := by
        simp [qC, rho₂, rho₂Letter, cZ, cD, bF]
      have hE : oN (rho₂ M) 0 = rho₂ [cZ, bF] := by
        simp [oN, rho₂, rho₂Letter, cZ, bF]
      subst i
      have hleft := phi₂_context_of_encoded_block l
        (qC (rho₂ L) 0) [bF, cD, cZ] (phi₂ r) hF
      have hright := phi₂_context_of_encoded_block l
        (oN (rho₂ M) 0) [cZ, bF] (phi₂ r) hE
      rw [hr] at hleft hright
      rw [hleft, hright]
      exact Relation.ReflTransGen.single
        (stage₂_rule_step L M 2 (phi₂ l) (phi₂ r))
    · have hF : qC (rho₂ L) 1 = rho₂ [bF, cZ, cZ] := by
        simp [qC, rho₂, rho₂Letter, cZ, bF]
      have hE : oN (rho₂ M) 1 = rho₂ [cZ, bF] := by
        simp [oN, rho₂, rho₂Letter, cZ, bF]
      subst i
      have hleft := phi₂_context_of_encoded_block l
        (qC (rho₂ L) 1) [bF, cZ, cZ] (phi₂ r) hF
      have hright := phi₂_context_of_encoded_block l
        (oN (rho₂ M) 1) [cZ, bF] (phi₂ r) hE
      rw [hr] at hleft hright
      rw [hleft, hright]
      exact Relation.ReflTransGen.single
        (stage₂_rule_step L M 0 (phi₂ l) (phi₂ r))
    · subst i
      exact (hi rfl).elim
  · rcases fin₃_cases i with hi0 | hi1 | hi2
    · have hF : qC (rho₂ L) 0 ++ [(0 : Fin 2)] = rho₂ [bF, cD, cD] := by
        simp [qC, rho₂, rho₂Letter, cD, bF]
      have hE : oN (rho₂ M) 0 ++ [(0 : Fin 2)] = rho₂ [cD, bF] := by
        simp [oN, rho₂, rho₂Letter, cD, bF]
      subst i
      have hleft := phi₂_context_of_encoded_block l
        (qC (rho₂ L) 0 ++ [(0 : Fin 2)]) [bF, cD, cD] (phi₂ r) hF
      have hright := phi₂_context_of_encoded_block l
        (oN (rho₂ M) 0 ++ [(0 : Fin 2)]) [cD, bF] (phi₂ r) hE
      have aeo :
          phi₂ (l ++ qC (rho₂ L) 0 ++ r) =
            phi₂ l ++ [bF, cD, cD] ++ phi₂ r := by
        calc
          phi₂ (l ++ qC (rho₂ L) 0 ++ r) =
              phi₂ (l ++ qC (rho₂ L) 0 ++
                ((0 : Fin 2) :: rho₂ (phi₂ r))) := by rw [hr]
          _ = phi₂ (l ++ (qC (rho₂ L) 0 ++ [(0 : Fin 2)]) ++
                rho₂ (phi₂ r)) := by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [bF, cD, cD] ++ phi₂ r := hleft
      have Zo :
          phi₂ (l ++ oN (rho₂ M) 0 ++ r) =
            phi₂ l ++ [cD, bF] ++ phi₂ r := by
        calc
          phi₂ (l ++ oN (rho₂ M) 0 ++ r) =
              phi₂ (l ++ oN (rho₂ M) 0 ++
                ((0 : Fin 2) :: rho₂ (phi₂ r))) := by rw [hr]
          _ = phi₂ (l ++ (oN (rho₂ M) 0 ++ [(0 : Fin 2)]) ++
                rho₂ (phi₂ r)) := by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [cD, bF] ++ phi₂ r := hright
      rw [aeo, Zo]
      exact Relation.ReflTransGen.single
        (stage₂_rule_step L M 3 (phi₂ l) (phi₂ r))
    · have hF : qC (rho₂ L) 1 ++ [(0 : Fin 2)] = rho₂ [bF, cZ, cD] := by
        simp [qC, rho₂, rho₂Letter, cZ, cD, bF]
      have hE : oN (rho₂ M) 1 ++ [(0 : Fin 2)] = rho₂ [cD, bF] := by
        simp [oN, rho₂, rho₂Letter, cD, bF]
      subst i
      have hleft := phi₂_context_of_encoded_block l
        (qC (rho₂ L) 1 ++ [(0 : Fin 2)]) [bF, cZ, cD] (phi₂ r) hF
      have hright := phi₂_context_of_encoded_block l
        (oN (rho₂ M) 1 ++ [(0 : Fin 2)]) [cD, bF] (phi₂ r) hE
      have aeo :
          phi₂ (l ++ qC (rho₂ L) 1 ++ r) =
            phi₂ l ++ [bF, cZ, cD] ++ phi₂ r := by
        calc
          phi₂ (l ++ qC (rho₂ L) 1 ++ r) =
              phi₂ (l ++ qC (rho₂ L) 1 ++
                ((0 : Fin 2) :: rho₂ (phi₂ r))) := by rw [hr]
          _ = phi₂ (l ++ (qC (rho₂ L) 1 ++ [(0 : Fin 2)]) ++
                rho₂ (phi₂ r)) := by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [bF, cZ, cD] ++ phi₂ r := hleft
      have Zo :
          phi₂ (l ++ oN (rho₂ M) 1 ++ r) =
            phi₂ l ++ [cD, bF] ++ phi₂ r := by
        calc
          phi₂ (l ++ oN (rho₂ M) 1 ++ r) =
              phi₂ (l ++ oN (rho₂ M) 1 ++
                ((0 : Fin 2) :: rho₂ (phi₂ r))) := by rw [hr]
          _ = phi₂ (l ++ (oN (rho₂ M) 1 ++ [(0 : Fin 2)]) ++
                rho₂ (phi₂ r)) := by simp only [List.append_assoc,
              List.singleton_append]
          _ = phi₂ l ++ [cD, bF] ++ phi₂ r := hright
      rw [aeo, Zo]
      exact Relation.ReflTransGen.single
        (stage₂_rule_step L M 1 (phi₂ l) (phi₂ r))
    · subst i
      exact (hi rfl).elim
theorem phi₂_long_rule_aligned (L M : List A₂)
    (l r : List (Fin 2)) (hr : rho₂ (phi₂ r) = r) :
    cV (stage₂System L M)
      (phi₂ (l ++ qC (rho₂ L) 2 ++ r))
      (phi₂ (l ++ oN (rho₂ M) 2 ++ r)) := by
  have hleft := phi₂_context_of_encoded_block l
    (qC (rho₂ L) 2) L (phi₂ r) (by simp [qC])
  have hright := phi₂_context_of_encoded_block l
    (oN (rho₂ M) 2) M (phi₂ r) (by simp [oN])
  rw [hr] at hleft hright
  rw [hleft, hright]
  exact Relation.ReflTransGen.single
    (stage₂_rule_step L M 4 (phi₂ l) (phi₂ r))
def Ao (L M X : List A₂) : Prop :=
  ∀ W, cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) W →
    ∀ l r,
      (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r
theorem phi₂_step_of_long_aligned (L M : List A₂)
    {X Y : List (Fin 2)}
    (adt : ∀ l r,
      (X = l ++ rho₂ L ++ r ∨ X = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r)
    (h : dQ (kN (rho₂ L) (rho₂ M)) X Y) :
    cV (stage₂System L M) (phi₂ X) (phi₂ Y) := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, hXY⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases fin₃_cases i with hi0 | hi1 | hi2
  · subst i
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact phi₂_short_rule L M 0 (by decide) l r
    · exact uL (phi₂_short_rule L M 0 (by decide) l r)
  · subst i
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact phi₂_short_rule L M 1 (by decide) l r
    · exact uL (phi₂_short_rule L M 1 (by decide) l r)
  · subst i
    rcases hXY with ⟨hX, rfl⟩ | ⟨hX, rfl⟩
    · have hr := adt l r (Or.inl (by simpa [qC] using hX))
      rw [hX]
      simpa [qC, oN] using phi₂_long_rule_aligned L M l r hr
    · have hr := adt l r (Or.inr (by simpa [oN] using hX))
      rw [hX]
      simpa [qC, oN] using
        uL (phi₂_long_rule_aligned L M l r hr)
theorem rho₂_reflect_of_longRuleAligned (L M X Y : List A₂)
    (agf : Ao L M X)
    (h : cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y)) :
    cV (stage₂System L M) X Y := by
  have aux : ∀ {W : List (Fin 2)},
      cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) W →
      cV (stage₂System L M) X (phi₂ W) := by
    intro W hW
    induction hW with
    | refl =>
        rw [phi₂_rho₂]
        exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
        exact ih.trans (phi₂_step_of_long_aligned L M
          (fun l r agb => agf _ hab l r agb) hbc)
  simpa using aux h
theorem rho₂_iff_of_longRuleAligned (L M X : List A₂)
    (agf : Ao L M X) (Y : List A₂) :
    cV (stage₂System L M) X Y ↔
      cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y) :=
  ⟨rho₂_forward L M,
    rho₂_reflect_of_longRuleAligned L M X Y agf⟩
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Priority
abbrev A₂ := Fin 3
def a : A₂ := 0
def b : A₂ := 1
def e : A₂ := 2
def exponent (r : ℕ) : ℕ := Nat.clog 2 r
def xB (r : ℕ) : ℕ := 2 ^ exponent r
theorem KG (r : ℕ) : r ≤ xB r :=
  (Nat.clog_le_iff_le_pow (b := 2) (by omega)).mp le_rfl
theorem aay (r : ℕ) : 0 < xB r :=
  pow_pos (by omega) _
def OW {r : ℕ} (hr : 0 < r) (i : Fin (xB r)) : Fin r :=
  if h : i.val < r then ⟨i.val, h⟩ else ⟨0, hr⟩
def NX {r : ℕ} (hr : 0 < r) {α : Type*}
    (W : Fin r → List α) (i : Fin (xB r)) : List α :=
  W (OW hr i)
def column {t : ℕ} (rows : Fin t → List (Fin 2)) (j : ℕ) : List (Fin 2) :=
  List.ofFn fun i => (rows i).getD j 0
def jN {t : ℕ} (rows : Fin t → List (Fin 2)) : ℕ → ℕ → List (Fin 2)
  | _, 0 => []
  | j, k + 1 => column rows j ++ jN rows (j + 1) k
def transpose {t : ℕ} (width : ℕ)
    (rows : Fin t → List (Fin 2)) : List (Fin 2) :=
  jN rows 0 width
@[simp] theorem PW {t : ℕ} (rows : Fin t → List (Fin 2))
    (j k : ℕ) :
    jN rows j (k + 1) =
      column rows j ++ jN rows (j + 1) k := rfl
theorem IZ {t : ℕ} (rows : Fin t → List (Fin 2)) (j : ℕ) :
    (column rows j).length = t := by
  simp [column]
theorem VT {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (start : ℕ) :
    (jN rows start width).length = width * t := by
  induction width generalizing start with
  | zero => simp [jN]
  | succ width ih =>
      simp [jN, IZ, ih, Nat.succ_mul, Nat.add_comm]
theorem jw {t width : ℕ}
    (rows : Fin t → List (Fin 2)) :
    (transpose width rows).length = width * t :=
  VT rows 0
theorem Ni {t : ℕ}
    (rows : Fin t → List (Fin 2))
    (hrows : ∀ i, ∃ tail, rows i = (0 : Fin 2) :: 0 :: tail) :
    column rows 0 = List.replicate t 0 := by
  unfold column
  have hfun :
      (fun i : Fin t => (rows i).getD 0 0) = fun _ => (0 : Fin 2) := by
    funext i
    obtain ⟨tail, hi⟩ := hrows i
    simp [hi]
  rw [hfun, List.ofFn_const]
theorem Ox {t : ℕ}
    (rows : Fin t → List (Fin 2))
    (hrows : ∀ i, ∃ tail, rows i = (0 : Fin 2) :: 0 :: tail) :
    column rows 1 = List.replicate t 0 := by
  unfold column
  have hfun :
      (fun i : Fin t => (rows i).getD 1 0) = fun _ => (0 : Fin 2) := by
    funext i
    obtain ⟨tail, hi⟩ := hrows i
    simp [hi]
  rw [hfun, List.ofFn_const]
theorem JH {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (Nz : 2 ≤ width)
    (hrows : ∀ i, ∃ tail, rows i = (0 : Fin 2) :: 0 :: tail) :
    ∃ tail,
      transpose width rows = List.replicate (2 * t) 0 ++ tail := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le Nz
  refine ⟨jN rows 2 k, ?_⟩
  simp only [transpose, Nat.add_comm 2 k, jN]
  rw [Ni rows hrows,
    Ox rows hrows]
  change List.replicate t 0 ++
      (List.replicate t 0 ++ jN rows 2 k) =
    List.replicate (2 * t) 0 ++ jN rows 2 k
  rw [← List.append_assoc]
  rw [← List.replicate_add]
  congr 2
  omega
def oW : List A₂ → List A₂
  | x :: y :: rest =>
      if x ≠ e ∧ y ≠ e then y :: oW rest else e :: x :: y :: rest
  | rest => e :: rest
def bC : List A₂ → List A₂
  | [] => []
  | x :: rest =>
      if x = e then oW (bC rest)
      else x :: bC rest
@[simp] theorem Cz (W : List A₂) :
    bC (a :: W) = a :: bC W := by
  simp [bC, a, e]
@[simp] theorem Wh (W : List A₂) :
    bC (b :: W) = b :: bC W := by
  simp [bC, b, e]
@[simp] theorem CH (W : List A₂) :
    bC (e :: W) = oW (bC W) := by
  simp [bC]
@[simp] theorem ady (W : List A₂) :
    oW (a :: a :: W) = a :: oW W := by
  simp [oW, a, e]
@[simp] theorem afm (W : List A₂) :
    oW (a :: b :: W) = b :: oW W := by
  simp [oW, a, b, e]
@[simp] theorem afn (W : List A₂) :
    oW (b :: a :: W) = a :: oW W := by
  simp [oW, a, b, e]
@[simp] theorem afo (W : List A₂) :
    oW (b :: b :: W) = b :: oW W := by
  simp [oW, b, e]
theorem Nr (l : List A₂) {X Y : List A₂}
    (h : bC X = bC Y) :
    bC (l ++ X) = bC (l ++ Y) := by
  induction l with
  | nil => simpa
  | cons x l ih =>
      rw [List.cons_append, List.cons_append]
      unfold bC
      split <;> simp_all
def iQ : Fin 4 → List A₂ := ![
  [e, a, a], [e, a, b], [e, b, a], [e, b, b]
]
def iO : Fin 4 → List A₂ := ![
  [a, e], [b, e], [a, e], [b, e]
]
theorem Bp
    (l r : List A₂) (i : Fin 4) :
    bC (l ++ iQ i ++ r) =
      bC (l ++ iO i ++ r) := by
  rw [List.append_assoc, List.append_assoc]
  apply Nr l
  fin_cases i <;> simp [iQ, iO]
def MW (X Y : List A₂) : Prop :=
  ∃ l r i,
    X = l ++ iQ i ++ r ∧
    Y = l ++ iO i ++ r
abbrev Mc := Relation.ReflTransGen MW
private theorem Fh (i : Fin 4) (l r : List A₂) :
    MW (l ++ iQ i ++ r) (l ++ iO i ++ r) :=
  ⟨l, r, i, rfl, rfl⟩
theorem Ym (l : List A₂) {X Y : List A₂}
    (h : MW X Y) : MW (l ++ X) (l ++ Y) := by
  rcases h with ⟨l', r, i, rfl, rfl⟩
  refine ⟨l ++ l', r, i, ?_, ?_⟩ <;> simp [List.append_assoc]
theorem zG (l : List A₂) {X Y : List A₂}
    (h : Mc X Y) : Mc (l ++ X) (l ++ Y) :=
  h.lift (l ++ ·) (fun _ _ hstep => Ym l hstep)
theorem ZH (W : List A₂) : Mc (e :: W) (oW W) := by
  induction W using List.twoStepInduction with
  | nil => exact Relation.ReflTransGen.refl
  | singleton x => exact Relation.ReflTransGen.refl
  | cons_cons x y rest ih _ =>
      fin_cases x <;> fin_cases y
      · exact (Relation.ReflTransGen.single
          (Fh 0 [] rest)).trans (zG [a] ih)
      · exact (Relation.ReflTransGen.single
          (Fh 1 [] rest)).trans (zG [b] ih)
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single
          (Fh 2 [] rest)).trans (zG [a] ih)
      · exact (Relation.ReflTransGen.single
          (Fh 3 [] rest)).trans (zG [b] ih)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
theorem FK (W : List A₂) : Mc W (bC W) := by
  induction W with
  | nil => exact Relation.ReflTransGen.refl
  | cons x W ih =>
      have htail : Mc (x :: W) (x :: bC W) := by
        simpa only [List.singleton_append] using zG [x] ih
      by_cases hx : x = e
      · subst x
        exact htail.trans (by simpa using ZH (bC W))
      · simpa [bC, hx] using htail
def cQ (W : List A₂) : ℕ := W.count e
@[simp] theorem aaF : cQ [] = 0 := rfl
@[simp] theorem Je (X Y : List A₂) :
    cQ (X ++ Y) = cQ X + cQ Y := by
  simp [cQ]
@[simp] theorem Wa (n : ℕ) :
    cQ (List.replicate n a) = 0 := by
  unfold cQ
  rw [List.count_eq_zero]
  simp [a, e]
@[simp] theorem aeg : cQ [a, e] = 1 := by decide
theorem Yl {X Y : List A₂} (h : MW X Y) :
    cQ X = cQ Y := by
  rcases h with ⟨l, r, i, rfl, rfl⟩
  fin_cases i <;> simp [iQ, iO, cQ, a, b, e]
theorem aan {X Y : List A₂} (h : Mc X Y) :
    cQ X = cQ Y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (Yl hstep)
theorem LL (W : List A₂) :
    cQ (bC W) = cQ W :=
  (aan (FK W)).symm
def oQ (x : Fin 2) : A₂ := Fin.castLE (by omega) x
def aZ (W : List (Fin 2)) : List A₂ := W.map oQ
@[simp] theorem Rm (x : Fin 2) (W : List (Fin 2)) :
    aZ (x :: W) = oQ x :: aZ W := rfl
@[simp] theorem pL (X Y : List (Fin 2)) :
    aZ (X ++ Y) = aZ X ++ aZ Y := by
  simp [aZ]
@[simp] theorem Xn (W : List (Fin 2)) :
    cQ (aZ W) = 0 := by
  unfold cQ
  rw [List.count_eq_zero]
  simp [aZ, oQ, e]
theorem ND : Function.Injective oQ := by
  intro x y h
  apply Fin.ext
  exact congrArg (fun z : A₂ => z.val) h
theorem zj : Function.Injective aZ :=
  ND.list_map
def encode (u : ℕ) (W : List (Fin 2)) : List A₂ :=
  aZ W ++ [a] ++ List.replicate u e
theorem jo (u : ℕ) : Computable (encode u) := by
  have hlift : Primrec aZ :=
    Primrec.list_map Primrec.id
      ((Primrec.dom_finite oQ).comp₂ Primrec₂.right)
  have ahc : Primrec fun W : List (Fin 2) => aZ W ++ [a] :=
    Primrec.list_append.comp hlift (Primrec.const [a])
  exact (Primrec.list_append.comp ahc
    (Primrec.const (List.replicate u e))).to_comp
theorem aaW (u : ℕ) (W : List (Fin 2)) : encode u W ≠ [] := by
  simp [encode]
@[simp] theorem Wf (u : ℕ) (W : List (Fin 2)) :
    cQ (encode u W) = u := by
  rw [show encode u W =
    aZ W ++ ([a] ++ List.replicate u e) by simp [encode]]
  rw [Je, Xn]
  simp [cQ, a, e]
@[simp] theorem XE (u : ℕ) :
    oW (List.replicate u e) = e :: List.replicate u e := by
  cases u with
  | zero => rfl
  | succ u =>
      cases u with
      | zero => rfl
      | succ u =>
          rw [List.replicate_succ, List.replicate_succ]
          simp [oW, e]
theorem OI (u : ℕ) :
    bC (List.replicate u e) = List.replicate u e := by
  induction u with
  | zero => rfl
  | succ u ih =>
      rw [List.replicate_succ, CH, ih]
      exact XE u
theorem mC (W : List (Fin 2)) (T : List A₂) :
    bC (aZ W ++ T) =
      aZ W ++ bC T := by
  induction W with
  | nil => rfl
  | cons x W ih =>
      rw [Rm, List.cons_append]
      fin_cases x
      · change bC (a :: (aZ W ++ T)) =
          a :: (aZ W ++ bC T)
        rw [Cz, ih]
      · change bC (b :: (aZ W ++ T)) =
          b :: (aZ W ++ bC T)
        rw [Wh, ih]
@[simp] theorem firstNormal_encode (u : ℕ) (W : List (Fin 2)) :
    bC (encode u W) = encode u W := by
  unfold encode
  rw [List.append_assoc]
  rw [mC]
  simp only [List.singleton_append, Cz,
    OI]
theorem stage₂_side_eCount (L M : List A₂)
    (hLM : cQ L = cQ M) (i : Fin 5) :
    cQ (stage₂F L i) = cQ (stage₂E M i) := by
  fin_cases i
  · change List.count (2 : Fin 3) [2, 0, 0] = List.count 2 [0, 2]
    decide
  · change List.count (2 : Fin 3) [2, 0, 1] = List.count 2 [1, 2]
    decide
  · change List.count (2 : Fin 3) [2, 1, 0] = List.count 2 [0, 2]
    decide
  · change List.count (2 : Fin 3) [2, 1, 1] = List.count 2 [1, 2]
    decide
  · change cQ L = cQ M
    exact hLM
theorem stage₂Step_eCount (L M : List A₂)
    (hLM : cQ L = cQ M) {X Y : List A₂}
    (h : dQ (stage₂System L M) X Y) : cQ X = cQ Y := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  have afz := stage₂_side_eCount L M hLM i
  rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [cQ, Nat.add_assoc] using
      congrArg (fun n => cQ l + n + cQ r) afz
  · simpa [cQ, Nat.add_assoc] using
      (congrArg (fun n => cQ l + n + cQ r) afz).symm
theorem stage₂Eq_eCount (L M : List A₂)
    (hLM : cQ L = cQ M) {X Y : List A₂}
    (h : cV (stage₂System L M) X Y) : cQ X = cQ Y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (stage₂Step_eCount L M hLM hstep)
def SD (W : List A₂) : Prop :=
  ¬ ∃ l r, W = l ++ [a, a, a] ++ r
def Ak (k : ℕ) (W : List A₂) : Prop :=
  ∃ l r, W = l ++ List.replicate k a ++ r
theorem Uh (p : List A₂) {k : ℕ} {W : List A₂}
    (h : Ak k W) : Ak k (p ++ W) := by
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨p ++ l, r, ?_⟩
  simp only [List.append_assoc]
theorem OJ {m n : ℕ} {W : List A₂} (hmn : m ≤ n)
    (h : Ak n W) : Ak m W := by
  obtain ⟨l, r, rfl⟩ := h
  refine ⟨l, List.replicate (n - m) a ++ r, ?_⟩
  calc
    l ++ List.replicate n a ++ r =
        l ++ List.replicate (m + (n - m)) a ++ r := by
          rw [Nat.add_sub_of_le hmn]
    _ = l ++ List.replicate m a ++
        (List.replicate (n - m) a ++ r) := by
          simp only [List.replicate_add, List.append_assoc]
theorem IE (k : ℕ) (W : List A₂) :
    oW (List.replicate (2 * k) a ++ W) =
      List.replicate k a ++ oW W := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega,
        List.replicate_add]
      change oW (a :: a :: (List.replicate (2 * k) a ++ W)) =
        a :: (List.replicate k a ++ oW W)
      rw [ady, ih]
theorem OZ (x : A₂) (k : ℕ) (W : List A₂) :
    Ak k (oW (x :: List.replicate (2 * k) a ++ W)) := by
  cases k with
  | zero =>
      exact ⟨[], oW (x :: W), by simp⟩
  | succ k =>
      have hrep :
          List.replicate (2 * (k + 1)) a ++ W =
            a :: (List.replicate (2 * k) a ++ (a :: W)) := by
        rw [show 2 * (k + 1) = 1 + 2 * k + 1 by omega,
          List.replicate_add, List.replicate_add]
        simp only [List.replicate_one,
          List.append_assoc, List.cons_append, List.nil_append]
      change Ak (k + 1)
        (oW (x :: (List.replicate (2 * (k + 1)) a ++ W)))
      by_cases hx : x = e
      · subst x
        apply OJ (by omega : k + 1 ≤ 2 * (k + 1))
        refine ⟨[e, e], W, ?_⟩
        calc
          oW (e :: (List.replicate (2 * (k + 1)) a ++ W)) =
              e :: e :: (List.replicate (2 * (k + 1)) a ++ W) := by
                rw [hrep]
                simp [oW, a, e]
          _ = [e, e] ++ List.replicate (2 * (k + 1)) a ++ W := by
                simp
      · rw [hrep]
        have hpush : ∀ Z : List A₂,
            oW (x :: a :: Z) = a :: oW Z := by
          intro Z
          have hxe : x ≠ (2 : A₂) := by simpa [e] using hx
          simp [oW, hxe, a, e]
        rw [hpush, IE]
        refine ⟨[], oW (a :: W), ?_⟩
        simp only [List.nil_append]
        rw [show k + 1 = Nat.succ k by omega, List.replicate_succ]
        simp only [List.cons_append]
theorem WQ {k : ℕ} {W : List A₂}
    (h : Ak (2 * k) W) : Ak k (oW W) := by
  obtain ⟨l, r, rfl⟩ := h
  induction l using List.twoStepInduction with
  | nil =>
      simp only [List.nil_append]
      rw [IE]
      exact ⟨[], oW r, by simp⟩
  | singleton x =>
      exact OZ x k r
  | cons_cons x y l ih _ =>
      by_cases hxy : x ≠ e ∧ y ≠ e
      · rw [show x :: y :: l ++ List.replicate (2 * k) a ++ r =
            x :: y :: (l ++ List.replicate (2 * k) a ++ r) by simp]
        change Ak k (if x ≠ e ∧ y ≠ e then
          y :: oW (l ++ List.replicate (2 * k) a ++ r)
          else e :: x :: y :: (l ++ List.replicate (2 * k) a ++ r))
        rw [if_pos hxy]
        exact Uh [y] ih
      · rw [show x :: y :: l ++ List.replicate (2 * k) a ++ r =
            x :: y :: (l ++ List.replicate (2 * k) a ++ r) by simp]
        change Ak k (if x ≠ e ∧ y ≠ e then
          y :: oW (l ++ List.replicate (2 * k) a ++ r)
          else e :: x :: y :: (l ++ List.replicate (2 * k) a ++ r))
        rw [if_neg hxy]
        apply OJ (by omega : k ≤ 2 * k)
        exact ⟨[e, x, y] ++ l, r, by simp [List.append_assoc]⟩
theorem FL (n : ℕ) (W : List A₂) :
    bC (List.replicate n a ++ W) =
      List.replicate n a ++ bC W := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ]
      simp only [List.cons_append, Cz, ih]
theorem Lh (X Y : List A₂) (k : ℕ) :
    Ak k (bC
      (X ++ List.replicate (2 ^ cQ X * k) a ++ Y)) := by
  induction X generalizing k with
  | nil =>
      rw [aaF, pow_zero, one_mul, List.nil_append,
        FL]
      exact ⟨[], bC Y, by simp⟩
  | cons x X ih =>
      by_cases hx : x = e
      · subst x
        change Ak k (oW (bC
          (X ++ List.replicate (2 ^ cQ (e :: X) * k) a ++ Y)))
        simpa [cQ, pow_succ, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm] using
            (WQ (ih (k := 2 * k)))
      · have hi := Uh [x] (ih (k := k))
        simpa [cQ, hx, bC] using hi
theorem OU {W : List A₂} (h : SD W) :
    ¬ Ak 3 W := by
  simpa [SD, Ak] using h
def kH (u run : ℕ) : Prop :=
  ∀ X Y,
    SD (bC (X ++ List.replicate run a ++ Y)) →
    u ≤ cQ X
theorem oY (u : ℕ) :
    kH u (2 * 2 ^ u) := by
  intro X Y hnormal
  by_contra hbound
  have hlt : cQ X < u := Nat.lt_of_not_ge hbound
  have hpow : 2 ^ (cQ X + 2) ≤ 2 ^ (u + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have agW : 2 ^ cQ X * 4 ≤ 2 * 2 ^ u := by
    calc
      2 ^ cQ X * 4 = 2 ^ (cQ X + 2) := by
        rw [pow_add]
        congr
      _ ≤ 2 ^ (u + 1) := hpow
      _ = 2 * 2 ^ u := by simp [pow_succ, Nat.mul_comm]
  have hrep :
      List.replicate (2 * 2 ^ u) a ++ Y =
        List.replicate (2 ^ cQ X * 4) a ++
          (List.replicate (2 * 2 ^ u - 2 ^ cQ X * 4) a ++ Y) := by
    calc
      List.replicate (2 * 2 ^ u) a ++ Y =
          List.replicate
            (2 ^ cQ X * 4 + (2 * 2 ^ u - 2 ^ cQ X * 4)) a ++ Y := by
              rw [Nat.add_sub_of_le agW]
      _ = List.replicate (2 ^ cQ X * 4) a ++
          (List.replicate (2 * 2 ^ u - 2 ^ cQ X * 4) a ++ Y) := by
            simp only [List.replicate_add, List.append_assoc]
  have aht : Ak 4
      (bC (X ++ List.replicate (2 * 2 ^ u) a ++ Y)) := by
    rw [List.append_assoc, hrep, ← List.append_assoc]
    exact Lh X
      (List.replicate (2 * 2 ^ u - 2 ^ cQ X * 4) a ++ Y) 4
  exact OU hnormal
    (OJ (by omega : 3 ≤ 4) aht)
def vE (L M X : List A₂) : Prop :=
  ∀ W, cV (stage₂System L M) X W → SD (bC W)
def oT (run : ℕ) (W : List A₂) : Prop :=
  ∃ middle, W = List.replicate run a ++ middle ++ [b]
theorem phi₂_residual_long_context {run : ℕ} {W : List A₂}
    (hshape : oT run W) (l : List (Fin 2)) (R : List A₂) :
    ∃ middle,
      phi₂ (l ++ rho₂ W ++ (0 : Fin 2) :: rho₂ R) =
        phi₂ l ++ List.replicate run a ++ middle ++ [a, e] ++ R := by
  obtain ⟨middle, rfl⟩ := hshape
  refine ⟨middle, ?_⟩
  have afx :
      rho₂ (List.replicate run a ++ middle ++ [b]) ++ [(0 : Fin 2)] =
      rho₂ (List.replicate run a ++ middle ++ [a, e]) := by
    simp [rho₂, rho₂Letter, a, b, e, List.append_assoc]
  calc
    phi₂ (l ++ rho₂ (List.replicate run a ++ middle ++ [b]) ++
        (0 : Fin 2) :: rho₂ R) =
        phi₂ (l ++ (rho₂ (List.replicate run a ++ middle ++ [b]) ++
          [(0 : Fin 2)]) ++ rho₂ R) := by
          simp only [List.append_assoc, List.singleton_append]
    _ = phi₂ (l ++ rho₂ (List.replicate run a ++ middle ++ [a, e]) ++
          rho₂ R) := by rw [afx]
    _ = phi₂ l ++ (List.replicate run a ++ middle ++ [a, e]) ++ R :=
      phi₂_context_rho₂ l _ R
    _ = phi₂ l ++ List.replicate run a ++ middle ++ [a, e] ++ R := by
      simp only [List.append_assoc]
theorem qQ {u run : ℕ}
    {L M X : List A₂} {W : List (Fin 2)}
    (hLM : cQ L = cQ M)
    (hX : cQ X = u)
    (XR : vE L M X)
    (afu : kH u run)
    (Rd : oT run L)
    (Rg : oT run M)
    (Mv : cV (stage₂System L M) X (phi₂ W)) :
    ∀ l r,
      (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
      rho₂ (phi₂ r) = r := by
  intro l r agb
  rcases rho₂_phi₂_reconstruct r with agE | acw
  · exact agE
  · have hnormal : SD (bC (phi₂ W)) :=
      XR (phi₂ W) Mv
    have abm : ∃ middle,
        phi₂ W = phi₂ l ++ List.replicate run a ++
          middle ++ [a, e] ++ phi₂ r := by
      rcases agb with agb | agb
      · obtain ⟨middle, Zn⟩ :=
          phi₂_residual_long_context Rd l (phi₂ r)
        refine ⟨middle, ?_⟩
        calc
          phi₂ W = phi₂ (l ++ rho₂ L ++ r) := congrArg phi₂ agb
          _ = phi₂ (l ++ rho₂ L ++
              (0 : Fin 2) :: rho₂ (phi₂ r)) := by rw [acw]
          _ = _ := Zn
      · obtain ⟨middle, Zn⟩ :=
          phi₂_residual_long_context Rg l (phi₂ r)
        refine ⟨middle, ?_⟩
        calc
          phi₂ W = phi₂ (l ++ rho₂ M ++ r) := congrArg phi₂ agb
          _ = phi₂ (l ++ rho₂ M ++
              (0 : Fin 2) :: rho₂ (phi₂ r)) := by rw [acw]
          _ = _ := Zn
    obtain ⟨middle, abm⟩ := abm
    rw [abm] at hnormal
    have hleft : u ≤ cQ (phi₂ l) := by
      apply afu (phi₂ l) (middle ++ [a, e] ++ phi₂ r)
      simpa only [List.append_assoc] using hnormal
    have hcount := stage₂Eq_eCount L M hLM Mv
    rw [hX, abm] at hcount
    simp only [Je, Wa, aeg,
      Nat.add_zero] at hcount
    omega
theorem Nq {u run : ℕ}
    {L M X : List A₂} {W : List (Fin 2)}
    (hLM : cQ L = cQ M)
    (hX : cQ X = u)
    (XR : vE L M X)
    (afu : kH u run)
    (Rd : oT run L)
    (Rg : oT run M)
    (hfinal : cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) W) :
    cV (stage₂System L M) X (phi₂ W) ∧
      ∀ l r,
        (W = l ++ rho₂ L ++ r ∨ W = l ++ rho₂ M ++ r) →
        rho₂ (phi₂ r) = r := by
  induction hfinal with
  | refl =>
      have Mv :
          cV (stage₂System L M) X (phi₂ (rho₂ X)) := by
        rw [phi₂_rho₂]
        exact Relation.ReflTransGen.refl
      exact ⟨Mv, qQ hLM hX XR
        afu Rd Rg Mv⟩
  | tail hab hbc ih =>
      have hstep : cV (stage₂System L M) (phi₂ _) (phi₂ _) :=
        phi₂_step_of_long_aligned L M ih.2 hbc
      have Mv := ih.1.trans hstep
      exact ⟨Mv, qQ hLM hX XR
        afu Rd Rg Mv⟩
theorem Da {u run : ℕ}
    {L M X : List A₂}
    (hLM : cQ L = cQ M)
    (hX : cQ X = u)
    (XR : vE L M X)
    (afu : kH u run)
    (Rd : oT run L)
    (Rg : oT run M) :
    Ao L M X := by
  intro W hfinal
  exact (Nq hLM hX XR afu
    Rd Rg hfinal).2
theorem rho₂_iff_of_priority_invariants {u run : ℕ}
    {L M X : List A₂}
    (hLM : cQ L = cQ M)
    (hX : cQ X = u)
    (XR : vE L M X)
    (afu : kH u run)
    (Rd : oT run L)
    (Rg : oT run M) (Y : List A₂) :
    cV (stage₂System L M) X Y ↔
      cV (kN (rho₂ L) (rho₂ M)) (rho₂ X) (rho₂ Y) := by
  apply rho₂_iff_of_longRuleAligned
  exact Da hLM hX XR afu
    Rd Rg
end Priority
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace jD
variable {n r : ℕ}
def pad : Fin (n + 1) := Fin.last n
def Se (x : Fin n) : Fin (n + 1) := x.castSucc
def jf (W : List (Fin n)) : List (Fin (n + 1)) :=
  W.map Se
@[simp] theorem Ro (X Y : List (Fin n)) :
    jf (X ++ Y) = jf X ++ jf Y := by
  simp [jf]
@[simp] theorem Rq (W : List (Fin n)) :
    (jf W).length = W.length := by
  simp [jf]
def Dm (x : Fin (n + 1)) : Option (Fin n) :=
  Fin.lastCases none some x
def decode (W : List (Fin (n + 1))) : List (Fin n) :=
  W.filterMap Dm
@[simp] theorem projectLetter_pad : Dm (pad (n := n)) = none := by
  simp [Dm, pad]
@[simp] theorem projectLetter_lift (x : Fin n) :
    Dm (Se x) = some x := by
  simp [Dm, Se]
@[simp] theorem lZ (X Y : List (Fin (n + 1))) :
    decode (X ++ Y) = decode X ++ decode Y := by
  simp [decode]
@[simp] theorem QS (W : List (Fin n)) :
    decode (jf W) = W := by
  induction W with
  | nil => rfl
  | cons x W ih => simp [jf, decode]
@[simp] theorem rT (k : ℕ) :
    decode (List.replicate k (pad (n := n))) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [decode]
def ZL (F E : Fin r → List (Fin n)) : ℕ :=
  (List.ofFn fun i => max (F i).length (E i).length).foldr max 0
def p (F E : Fin r → List (Fin n)) : ℕ := ZL F E + 1
def q (F E : Fin r → List (Fin n)) : ℕ := p F E + 1
theorem Ot (F E : Fin r → List (Fin n)) (i : Fin r) :
    (F i).length < p F E := by
  have hmem : max (F i).length (E i).length ∈
      List.ofFn (fun j => max (F j).length (E j).length) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle : (F i).length ≤ ZL F E :=
    List.le_max_of_le hmem (Nat.le_max_left _ _)
  simp only [p]
  omega
theorem VG (F E : Fin r → List (Fin n)) (i : Fin r) :
    (E i).length < p F E := by
  have hmem : max (F i).length (E i).length ∈
      List.ofFn (fun j => max (F j).length (E j).length) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hle : (E i).length ≤ ZL F E :=
    List.le_max_of_le hmem (Nat.le_max_right _ _)
  simp only [p]
  omega
theorem p_pos (F E : Fin r → List (Fin n)) : 0 < p F E := by
  simp [p]
theorem afA (F E : Fin r → List (Fin n)) : p F E ≤ q F E := by
  simp [q]
def stage₁F (F E : Fin r → List (Fin n)) :
    Fin (r + (n + 1)) → List (Fin (n + 1)) :=
  Fin.addCases
    (fun i => jf (F i) ++
      List.replicate (p F E - (F i).length) pad)
    (fun j => [j] ++ List.replicate (p F E - 1) pad)
def stage₁E (F E : Fin r → List (Fin n)) :
    Fin (r + (n + 1)) → List (Fin (n + 1)) :=
  Fin.addCases
    (fun i => jf (E i) ++
      List.replicate (q F E - (E i).length) pad)
    (fun j => [pad, j] ++ List.replicate (q F E - 2) pad)
def stage₁System (F E : Fin r → List (Fin n)) :
    gI (Fin (n + 1)) :=
  cP (stage₁F F E) (stage₁E F E)
def encode (F E : Fin r → List (Fin n)) (W : List (Fin n)) :
    List (Fin (n + 1)) :=
  jf W ++ List.replicate (q F E) pad
@[simp] theorem decode_encode (F E : Fin r → List (Fin n))
    (W : List (Fin n)) : decode (encode F E W) = W := by
  simp [encode]
theorem jo (F E : Fin r → List (Fin n)) :
    Computable (encode F E) := by
  have hlift : Primrec (jf : List (Fin n) → List (Fin (n + 1))) :=
    Primrec.list_map Primrec.id
      ((Primrec.dom_finite Se).comp₂ Primrec₂.right)
  exact (Primrec.list_append.comp hlift
    (Primrec.const (List.replicate (q F E) (pad (n := n))))).to_comp
@[simp] theorem stage₁F_primary (F E : Fin r → List (Fin n)) (i : Fin r) :
    stage₁F F E (Fin.castAdd (n + 1) i) =
      jf (F i) ++ List.replicate (p F E - (F i).length) pad := by
  simp [stage₁F]
@[simp] theorem stage₁E_primary (F E : Fin r → List (Fin n)) (i : Fin r) :
    stage₁E F E (Fin.castAdd (n + 1) i) =
      jf (E i) ++ List.replicate (q F E - (E i).length) pad := by
  simp [stage₁E]
@[simp] theorem stage₁F_shift (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) :
    stage₁F F E (Fin.natAdd r j) =
      [j] ++ List.replicate (p F E - 1) pad := by
  simp [stage₁F]
@[simp] theorem stage₁E_shift (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) :
    stage₁E F E (Fin.natAdd r j) =
      [pad, j] ++ List.replicate (q F E - 2) pad := by
  simp [stage₁E]
theorem stage₁F_length (F E : Fin r → List (Fin n))
    (i : Fin (r + (n + 1))) : (stage₁F F E i).length = p F E := by
  induction i using Fin.addCases with
  | left i =>
      simp only [stage₁F_primary, List.length_append, Rq,
        List.length_replicate]
      have := Ot F E i
      omega
  | right j =>
      simp only [stage₁F_shift, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      have := p_pos F E
      omega
theorem stage₁E_length (F E : Fin r → List (Fin n))
    (i : Fin (r + (n + 1))) : (stage₁E F E i).length = q F E := by
  induction i using Fin.addCases with
  | left i =>
      simp only [stage₁E_primary, List.length_append, Rq,
        List.length_replicate]
      have := VG F E i
      simp only [q]
      omega
  | right j =>
      simp only [stage₁E_shift, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      have := p_pos F E
      simp only [q]
      omega
@[simp] private theorem stage₁F_pad (F E : Fin r → List (Fin n)) :
    stage₁F F E (Fin.natAdd r (pad (n := n))) =
      List.replicate (p F E) pad := by
  rw [stage₁F_shift]
  simp only [List.singleton_append]
  rw [← List.replicate_succ]
  congr 1
@[simp] private theorem stage₁E_pad (F E : Fin r → List (Fin n)) :
    stage₁E F E (Fin.natAdd r (pad (n := n))) =
      List.replicate (q F E) pad := by
  rw [stage₁E_shift]
  simp only [List.cons_append, List.nil_append]
  rw [← List.replicate_succ, ← List.replicate_succ]
  congr 1
private theorem acC (F E : Fin r → List (Fin n)) (k : ℕ)
    (hk : p F E ≤ k) :
    dQ (stage₁System F E)
      (List.replicate k pad) (List.replicate (k + 1) pad) := by
  let rest := k - p F E
  refine ⟨[], List.replicate rest pad,
    stage₁F F E (Fin.natAdd r (pad (n := n))),
    stage₁E F E (Fin.natAdd r (pad (n := n))),
    ⟨Fin.natAdd r (pad (n := n)), rfl⟩, Or.inl ⟨?_, ?_⟩⟩
  · simp only [List.nil_append, stage₁F_pad, ← List.replicate_add]
    congr 1
    simp only [rest]
    omega
  · simp only [List.nil_append, stage₁E_pad, ← List.replicate_add]
    congr 1
    simp only [rest, q]
    omega
private theorem abC (F E : Fin r → List (Fin n)) (k t : ℕ)
    (hk : p F E ≤ k) :
    cV (stage₁System F E)
      (List.replicate k pad) (List.replicate (k + t) pad) := by
  change Relation.ReflTransGen (dQ (stage₁System F E)) _ _
  induction t with
  | zero => simp only [Nat.add_zero]; exact Relation.ReflTransGen.refl
  | succ t ih =>
      have hkt : p F E ≤ k + t := hk.trans (Nat.le_add_right k t)
      have hs := acC F E (k + t) hkt
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ih.tail hs
private theorem acF (F E : Fin r → List (Fin n)) (i : Fin r)
    (s : List (Fin (n + 1))) :
    dQ (stage₁System F E)
      (stage₁F F E (Fin.castAdd (n + 1) i) ++ s)
      (stage₁E F E (Fin.castAdd (n + 1) i) ++ s) :=
  ⟨[], s,
    stage₁F F E (Fin.castAdd (n + 1) i),
    stage₁E F E (Fin.castAdd (n + 1) i),
    ⟨Fin.castAdd (n + 1) i, rfl⟩,
    Or.inl ⟨by simp, by simp⟩⟩
private theorem RI (F E : Fin r → List (Fin n))
    (i : Fin r) :
    cV (stage₁System F E)
      (jf (F i) ++ List.replicate (q F E) pad)
      (jf (E i) ++ List.replicate (q F E) pad) := by
  let N := q F E + (E i).length
  let K := q F E + ((F i).length + 1)
  have hpq : p F E ≤ q F E := afA F E
  have h₁raw := nF (jf (F i)) []
    (abC F E (q F E) (E i).length hpq)
  have h₁ : cV (stage₁System F E)
      (jf (F i) ++ List.replicate (q F E) pad)
      (jf (F i) ++ List.replicate N pad) := by
    simpa only [List.append_nil, N] using h₁raw
  let rest := N - (p F E - (F i).length)
  have hrest : p F E - (F i).length ≤ N := by
    have := Ot F E i
    dsimp only [N]
    omega
  have hleft :
      stage₁F F E (Fin.castAdd (n + 1) i) ++
          List.replicate rest pad =
        jf (F i) ++ List.replicate N pad := by
    rw [stage₁F_primary, List.append_assoc, ← List.replicate_add]
    congr 2
    dsimp only [rest]
    omega
  have hright :
      stage₁E F E (Fin.castAdd (n + 1) i) ++
          List.replicate rest pad =
        jf (E i) ++ List.replicate K pad := by
    rw [stage₁E_primary, List.append_assoc, ← List.replicate_add]
    congr 2
    have hF := Ot F E i
    have hE := VG F E i
    dsimp only [rest, N, K, q]
    omega
  have h₂ : cV (stage₁System F E)
      (jf (F i) ++ List.replicate N pad)
      (jf (E i) ++ List.replicate K pad) := by
    change Relation.ReflTransGen (dQ (stage₁System F E)) _ _
    exact Relation.ReflTransGen.single
      (hleft ▸ hright ▸ acF F E i (List.replicate rest pad))
  have agF := abC F E (q F E) ((F i).length + 1) hpq
  have h₃raw := nF (jf (E i)) [] (uL agF)
  have h₃ : cV (stage₁System F E)
      (jf (E i) ++ List.replicate K pad)
      (jf (E i) ++ List.replicate (q F E) pad) := by
    simpa only [List.append_nil, K] using h₃raw
  exact (h₁.trans h₂).trans h₃
private theorem adV (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) (k : ℕ) :
    dQ (stage₁System F E)
      (List.replicate k pad ++ [j] ++ List.replicate (q F E) pad)
      (List.replicate (k + 1) pad ++ [j] ++
        List.replicate (q F E) pad) := by
  have aep :
      List.replicate (p F E - 1) (pad (n := n)) ++
          List.replicate 2 (pad (n := n)) =
        List.replicate (q F E) (pad (n := n)) := by
    rw [← List.replicate_add]
    congr 1
  have adO :
      List.replicate (q F E - 2) (pad (n := n)) ++
          List.replicate 2 (pad (n := n)) =
        List.replicate (q F E) (pad (n := n)) := by
    rw [← List.replicate_add]
    congr 1
  have hprefix :
      List.replicate k (pad (n := n)) ++ [pad (n := n), j] =
        List.replicate (k + 1) (pad (n := n)) ++ [j] := by
    rw [List.replicate_add]
    simp only [List.replicate_one, List.singleton_append,
      List.append_assoc]
  let idx := Fin.natAdd r j
  refine ⟨List.replicate k (pad (n := n)),
    List.replicate 2 (pad (n := n)),
    stage₁F F E idx, stage₁E F E idx, ⟨idx, rfl⟩,
    Or.inl ⟨?_, ?_⟩⟩
  · dsimp only [idx]
    rw [stage₁F_shift]
    simp only [List.append_assoc]
    rw [aep]
  · dsimp only [idx]
    rw [stage₁E_shift]
    simp only [List.append_assoc]
    rw [adO]
    simpa only [List.append_assoc] using congrArg
      (fun z => z ++ List.replicate (q F E) (pad (n := n))) hprefix.symm
private theorem YB (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) (t : ℕ) :
    cV (stage₁System F E)
      ([j] ++ List.replicate (q F E) pad)
      (List.replicate t pad ++ [j] ++ List.replicate (q F E) pad) := by
  change Relation.ReflTransGen (dQ (stage₁System F E)) _ _
  induction t with
  | zero => simpa using
      (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (dQ (stage₁System F E))
          ([j] ++ List.replicate (q F E) pad)
          ([j] ++ List.replicate (q F E) pad))
  | succ t ih =>
      have hs := adV F E j t
      simpa only [Nat.succ_eq_add_one] using ih.tail hs
private theorem acI (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) :
    cV (stage₁System F E)
      ([j] ++ List.replicate (q F E) pad)
      (List.replicate (q F E) pad ++ [j] ++
        List.replicate (q F E) pad) :=
  YB F E j (q F E)
private theorem abe (F E : Fin r → List (Fin n))
    (W : List (Fin (n + 1))) :
    ∃ W' : List (Fin (n + 1)),
      cV (stage₁System F E)
        (W ++ List.replicate (q F E) pad)
        (List.replicate (q F E) pad ++ W' ++
          List.replicate (q F E) pad) := by
  induction W with
  | nil =>
      refine ⟨[], ?_⟩
      have hg := abC F E (q F E) (q F E) (afA F E)
      simpa only [List.nil_append, List.append_nil, ← List.replicate_add] using hg
  | cons j W ih =>
      obtain ⟨W', hW⟩ := ih
      refine ⟨[j] ++ List.replicate (q F E) pad ++ W', ?_⟩
      have h₁raw := nF [j] [] hW
      have h₁ : cV (stage₁System F E)
          ((j :: W) ++ List.replicate (q F E) pad)
          ([j] ++ List.replicate (q F E) pad ++ W' ++
            List.replicate (q F E) pad) := by
        simpa only [List.cons_append, List.singleton_append, List.append_nil,
          List.nil_append, List.append_assoc] using h₁raw
      have h₂raw := nF []
        (W' ++ List.replicate (q F E) pad) (acI F E j)
      have h₂ : cV (stage₁System F E)
          ([j] ++ List.replicate (q F E) pad ++ W' ++
            List.replicate (q F E) pad)
          (List.replicate (q F E) pad ++
            ([j] ++ List.replicate (q F E) pad ++ W') ++
            List.replicate (q F E) pad) := by
        simpa only [List.nil_append, List.append_assoc] using h₂raw
      exact h₁.trans h₂
private theorem WV (F E : Fin r → List (Fin n))
    (i : Fin r) (l s : List (Fin n)) :
    cV (stage₁System F E)
      (encode F E (l ++ F i ++ s))
      (encode F E (l ++ E i ++ s)) := by
  obtain ⟨W', hW⟩ := abe F E (jf s)
  have h₁raw := nF (jf l ++ jf (F i)) [] hW
  have h₁ : cV (stage₁System F E)
      (encode F E (l ++ F i ++ s))
      (jf l ++ jf (F i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad) := by
    simpa only [encode, Ro, List.append_nil,
      List.append_assoc] using h₁raw
  have h₂raw := nF (jf l)
    (W' ++ List.replicate (q F E) pad) (RI F E i)
  have h₂ : cV (stage₁System F E)
      (jf l ++ jf (F i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad)
      (jf l ++ jf (E i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad) := by
    simpa only [List.append_assoc] using h₂raw
  have h₃raw := nF (jf l ++ jf (E i)) []
    (uL hW)
  have h₃ : cV (stage₁System F E)
      (jf l ++ jf (E i) ++ List.replicate (q F E) pad ++
        W' ++ List.replicate (q F E) pad)
      (encode F E (l ++ E i ++ s)) := by
    simpa only [encode, Ro, List.append_nil,
      List.append_assoc] using h₃raw
  exact (h₁.trans h₂).trans h₃
theorem Jy (F E : Fin r → List (Fin n))
    {X Y : List (Fin n)} (h : dQ (cP F E) X Y) :
    cV (stage₁System F E) (encode F E X) (encode F E Y) := by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact WV F E i l s
  · exact uL (WV F E i l s)
theorem simulate (F E : Fin r → List (Fin n)) {X Y : List (Fin n)}
    (h : cV (cP F E) X Y) :
    cV (stage₁System F E) (encode F E X) (encode F E Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (Jy F E hstep)
private theorem YC (F E : Fin r → List (Fin n)) (i : Fin r)
    (l s : List (Fin n)) :
    dQ (cP F E)
      (l ++ F i ++ s) (l ++ E i ++ s) :=
  ⟨l, s, F i, E i, ⟨i, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
private theorem LG (F E : Fin r → List (Fin n))
    (j : Fin (n + 1)) :
    decode (stage₁F F E (Fin.natAdd r j)) =
      decode (stage₁E F E (Fin.natAdd r j)) := by
  rw [stage₁F_shift, stage₁E_shift, lZ, lZ,
    rT, rT]
  simp [decode]
theorem UF (F E : Fin r → List (Fin n))
    {X Y : List (Fin (n + 1))}
    (h : dQ (stage₁System F E) X Y) :
    cV (cP F E) (decode X) (decode Y) := by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  induction i using Fin.addCases with
  | left i =>
      rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Relation.ReflTransGen (dQ (cP F E))
          (decode (l ++ stage₁F F E (Fin.castAdd (n + 1) i) ++ s))
          (decode (l ++ stage₁E F E (Fin.castAdd (n + 1) i) ++ s))
        simpa only [lZ, stage₁F_primary, stage₁E_primary,
          QS, rT, List.append_nil,
          List.nil_append, List.append_assoc] using Relation.ReflTransGen.single
            (YC F E i (decode l) (decode s))
      · change Relation.ReflTransGen (dQ (cP F E))
          (decode (l ++ stage₁E F E (Fin.castAdd (n + 1) i) ++ s))
          (decode (l ++ stage₁F F E (Fin.castAdd (n + 1) i) ++ s))
        have hstep : dQ (cP F E)
            (decode l ++ E i ++ decode s)
            (decode l ++ F i ++ decode s) :=
          ⟨decode l, decode s, F i, E i, ⟨i, rfl⟩,
            Or.inr ⟨rfl, rfl⟩⟩
        have ahy := Relation.ReflTransGen.single hstep
        simpa only [lZ, stage₁F_primary, stage₁E_primary,
          QS, rT, List.append_nil,
          List.nil_append, List.append_assoc] using ahy
  | right j =>
      rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Relation.ReflTransGen (dQ (cP F E)) _ _
        have heq := LG F E j
        rw [lZ, lZ, lZ, lZ, heq]
      · change Relation.ReflTransGen (dQ (cP F E)) _ _
        have heq := LG F E j
        rw [lZ, lZ, lZ, lZ, heq]
theorem Jb (F E : Fin r → List (Fin n))
    {X Y : List (Fin (n + 1))}
    (h : cV (stage₁System F E) X Y) :
    cV (cP F E) (decode X) (decode Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (UF F E hstep)
theorem reflect (F E : Fin r → List (Fin n)) {X Y : List (Fin n)}
    (h : cV (stage₁System F E) (encode F E X) (encode F E Y)) :
    cV (cP F E) X Y := by
  simpa using Jb F E h
def embedding (F E : Fin r → List (Fin n)) :
    Embedding (cP F E) (stage₁System F E) where
  encode := encode F E
  jo := jo F E
  oM := fun _ _ => ⟨simulate F E, reflect F E⟩
end jD
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Binary
variable {N r : ℕ}
private abbrev bU : Fin 2 := 0
private abbrev gd : Fin 2 := 1
def rho₁Letter (N : ℕ) (j : Fin N) : List (Fin 2) :=
  [bU, bU] ++ List.replicate (j.val + 1) gd ++
    [bU] ++ List.replicate (N - j.val) gd
def rho₁ (N : ℕ) (W : List (Fin N)) : List (Fin 2) :=
  W.flatMap (rho₁Letter N)
@[simp] theorem rho₁_cons (j : Fin N) (W : List (Fin N)) :
    rho₁ N (j :: W) = rho₁Letter N j ++ rho₁ N W := by
  simp [rho₁]
@[simp] theorem rho₁_append (X Y : List (Fin N)) :
    rho₁ N (X ++ Y) = rho₁ N X ++ rho₁ N Y := by
  simp [rho₁]
@[simp] theorem rho₁Letter_length (j : Fin N) :
    (rho₁Letter N j).length = N + 4 := by
  simp only [rho₁Letter, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  omega
@[simp] theorem rho₁_length (W : List (Fin N)) :
    (rho₁ N W).length = W.length * (N + 4) := by
  induction W with
  | nil =>
      unfold rho₁
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons j W ih => simp [ih, Nat.add_mul, Nat.add_comm]
theorem rho₁_computable (N : ℕ) : Computable (rho₁ N) :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite (rho₁Letter N)).comp₂ Primrec₂.right)).to_comp
def abr (W : List (Fin 2)) : ℕ :=
  ((W.drop 2).takeWhile fun x => x == gd).length
@[simp] theorem indexRun_rho₁Letter (j : Fin N) :
    abr (rho₁Letter N j) = j.val + 1 := by
  simp [abr, rho₁Letter, bU, gd]
theorem rho₁Letter_injective : Function.Injective (rho₁Letter N) := by
  intro i j h
  have hrun := congrArg abr h
  simp only [indexRun_rho₁Letter] at hrun
  exact Fin.ext (by omega)
theorem rho₁Letter_ends_b (j : Fin N) :
    ∃ init, rho₁Letter N j = init ++ [(1 : Fin 2)] := by
  let k := N - j.val - 1
  refine ⟨[bU, bU] ++ List.replicate (j.val + 1) gd ++
    [bU] ++ List.replicate k gd, ?_⟩
  have hm : N - j.val = k + 1 := by dsimp [k]; omega
  rw [rho₁Letter, hm]
  simp only [List.append_assoc, List.append_cancel_left_eq]
  exact List.replicate_succ'
private theorem rho₁Letter_tail_chain (j : Fin N) :
    (rho₁Letter N j).tail.IsChain
      (fun x y : Fin 2 => x ≠ bU ∨ y ≠ bU) := by
  have hba : ∀ k : ℕ,
      (gd :: List.replicate k gd ++ [bU]).IsChain
        (fun x y : Fin 2 => x ≠ bU ∨ y ≠ bU) := by
    intro k
    induction k with
    | zero => simp [bU, gd]
    | succ k ih => simpa [List.replicate_succ, bU, gd] using ih
  have hbb : ∀ k : ℕ,
      (gd :: List.replicate k gd).IsChain
        (fun x y : Fin 2 => x ≠ bU ∨ y ≠ bU) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa [List.replicate_succ, bU, gd] using ih
  have hm : N - j.val = Nat.succ (N - j.val - 1) := by omega
  simp only [rho₁Letter]
  rw [show j.val + 1 = Nat.succ j.val by omega, hm]
  simpa [List.replicate_succ, bU, gd] using
    And.intro (hba j.val) (hbb (N - j.val - 1))
private theorem rho₁Letter_getLast (j : Fin N) :
    (rho₁Letter N j).getLast? = some gd := by
  have hm : N - j.val ≠ 0 := by omega
  have hrep : List.replicate (N - j.val) gd ≠ [] := by simpa using hm
  rw [rho₁Letter, List.getLast?_append_of_ne_nil _ hrep]
  simp [List.getLast?_replicate, hm, gd]
private theorem rho₁_boundary_edge
    (j : Fin N) (l bs tail : List (Fin 2)) (W : List (Fin N))
    (hc : rho₁Letter N j = l ++ bs)
    (heq : [bU, bU] ++ tail = bs ++ rho₁ N W) :
    l = [] ∨ bs = [] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons z l =>
      cases bs with
      | nil => exact Or.inr rfl
      | cons x bs =>
          cases bs with
          | nil =>
              exfalso
              have hlast : (rho₁Letter N j).getLast? = some x := by
                rw [hc, List.getLast?_append_of_ne_nil (z :: l) (by simp)]
                simp
              rw [rho₁Letter_getLast] at hlast
              injection hlast with hbx
              have heq' : bU :: bU :: tail = x :: rho₁ N W := by
                simpa only [List.cons_append, List.nil_append] using heq
              injection heq' with hx _
              exact (by decide : gd ≠ bU) (hbx.trans hx.symm)
          | cons y bs =>
              exfalso
              have htail : (rho₁Letter N j).tail = l ++ x :: y :: bs := by
                simpa only [List.cons_append, List.tail_cons] using
                  congrArg List.tail hc
              have hchain := rho₁Letter_tail_chain j
              rw [htail, List.isChain_append_cons_cons] at hchain
              have hxy := hchain.2.1
              have heq' : bU :: bU :: tail = x :: y :: (bs ++ rho₁ N W) := by
                simpa only [List.cons_append, List.nil_append, List.append_assoc]
                  using heq
              injection heq' with hx hrest
              injection hrest with hy _
              subst x
              subst y
              simp at hxy
private theorem rho₁_marker_boundary {W : List (Fin N)}
    {l tail : List (Fin 2)}
    (h : rho₁ N W = l ++ [bU, bU] ++ tail) :
    ∃ L R, W = L ++ R ∧ l = rho₁ N L := by
  induction W generalizing l tail with
  | nil => simp [rho₁] at h
  | cons j W ih =>
      rw [rho₁_cons] at h
      have h' : rho₁Letter N j ++ rho₁ N W =
          l ++ ([bU, bU] ++ tail) := by
        simpa only [List.append_assoc] using h
      rcases List.append_eq_append_iff.mp h' with
        ⟨as, hl, hs⟩ | ⟨bs, hc, ht⟩
      · obtain ⟨L, R, hW, has⟩ := ih (by
          simpa only [List.append_assoc] using hs)
        refine ⟨j :: L, R, ?_, ?_⟩
        · simp [hW]
        · simp [hl, has]
      · have afU : l = [] ∨ bs = [] :=
          rho₁_boundary_edge j l bs tail W hc ht
        rcases afU with rfl | rfl
        · exact ⟨[], j :: W, by simp, by simp [rho₁]⟩
        · exact ⟨[j], W, by simp, by simpa [rho₁] using hc.symm⟩
private theorem rho₁_prefix {X W : List (Fin N)} {s : List (Fin 2)}
    (h : rho₁ N W = rho₁ N X ++ s) :
    ∃ R, W = X ++ R ∧ s = rho₁ N R := by
  induction X generalizing W s with
  | nil => exact ⟨W, by simp, by simpa [rho₁] using h.symm⟩
  | cons j X ih =>
      cases W with
      | nil =>
          have hlen := congrArg List.length h
          simp at hlen
          omega
      | cons k W =>
          rw [rho₁_cons, rho₁_cons, List.append_assoc] at h
          have afy := List.append_inj h
            (show (rho₁Letter N k).length = (rho₁Letter N j).length by simp)
          have hkj : k = j := rho₁Letter_injective afy.1
          subst k
          obtain ⟨R, hW, hs⟩ := ih afy.2
          exact ⟨R, by simp [hW], hs⟩
theorem rho₁_injective : Function.Injective (rho₁ N) := by
  intro X Y h
  obtain ⟨R, hY, hR⟩ :=
    rho₁_prefix (W := Y) (X := X) (s := []) (by simpa using h.symm)
  have abl : R = [] := by
    have hlen := congrArg List.length hR
    simp only [List.length_nil, rho₁_length] at hlen
    have hmul : R.length * (N + 4) = 0 := hlen.symm
    rcases Nat.mul_eq_zero.mp hmul with hzero | hzero
    · exact List.eq_nil_of_length_eq_zero hzero
    · omega
  subst R
  simpa using hY.symm
theorem rho₁_starts_aa {W : List (Fin N)} (hW : W ≠ []) :
    ∃ tail, rho₁ N W = (0 : Fin 2) :: 0 :: tail := by
  cases W with
  | nil => contradiction
  | cons j W =>
      refine ⟨List.replicate (j.val + 1) gd ++ [bU] ++
        List.replicate (N - j.val) gd ++ rho₁ N W, ?_⟩
      simp [rho₁Letter, bU, List.append_assoc]
theorem rho₁_noAAA (W : List (Fin N)) :
    ¬ ∃ l s, rho₁ N W = l ++ [(0 : Fin 2), 0, 0] ++ s := by
  rintro ⟨l, s, h⟩
  have hm : rho₁ N W = l ++ [bU, bU] ++ (bU :: s) := by
    simpa [bU, List.append_assoc] using h
  obtain ⟨L, R, hW, hl⟩ := rho₁_marker_boundary hm
  subst W
  rw [rho₁_append, hl] at h
  have hR : rho₁ N R = [bU, bU, bU] ++ s := by
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  cases R with
  | nil => simp [rho₁] at hR
  | cons j R =>
      rw [rho₁_cons] at hR
      have hk : j.val + 1 = Nat.succ j.val := by omega
      rw [rho₁Letter, hk, List.replicate_succ] at hR
      simp [bU, gd] at hR
private theorem rho₁_occurrence {W X : List (Fin N)} {l s : List (Fin 2)}
    (hX : X ≠ []) (h : rho₁ N W = l ++ rho₁ N X ++ s) :
    ∃ L R, W = L ++ X ++ R ∧ l = rho₁ N L ∧ s = rho₁ N R := by
  cases X with
  | nil => contradiction
  | cons j X =>
      rw [rho₁_cons, ← List.append_assoc] at h
      have hm : rho₁ N W = l ++ [bU, bU] ++
          ((rho₁Letter N j).drop 2 ++ rho₁ N X ++ s) := by
        simpa [rho₁Letter, List.drop, List.append_assoc] using h
      obtain ⟨L, W', hW, hl⟩ := rho₁_marker_boundary hm
      subst W
      rw [hl] at h
      have hp : rho₁ N W' = rho₁ N (j :: X) ++ s := by
        simpa only [rho₁_cons, rho₁_append, List.append_assoc,
          List.append_cancel_left_eq] using h
      obtain ⟨R, hW', hs⟩ := rho₁_prefix hp
      exact ⟨L, R, by simp [hW'], hl, hs⟩
def stage₂PrimeF (F : Fin r → List (Fin N)) (i : Fin r) : List (Fin 2) :=
  rho₁ N (F i)
def stage₂PrimeE (E : Fin r → List (Fin N)) (i : Fin r) : List (Fin 2) :=
  rho₁ N (E i)
def stage₂PrimeSystem (F E : Fin r → List (Fin N)) : gI (Fin 2) :=
  cP (stage₂PrimeF F) (stage₂PrimeE E)
@[simp] theorem stage₂PrimeF_length (F : Fin r → List (Fin N)) (i : Fin r) :
    (stage₂PrimeF F i).length = (F i).length * (N + 4) := by
  simp [stage₂PrimeF]
@[simp] theorem stage₂PrimeE_length (E : Fin r → List (Fin N)) (i : Fin r) :
    (stage₂PrimeE E i).length = (E i).length * (N + 4) := by
  simp [stage₂PrimeE]
theorem stage₂PrimeF_common_length (F : Fin r → List (Fin N)) (p : ℕ)
    (hF : ∀ i, (F i).length = p) (i : Fin r) :
    (stage₂PrimeF F i).length = p * (N + 4) := by
  simp [hF]
theorem stage₂PrimeE_common_length (E : Fin r → List (Fin N)) (q : ℕ)
    (hE : ∀ i, (E i).length = q) (i : Fin r) :
    (stage₂PrimeE E i).length = q * (N + 4) := by
  simp [hE]
private theorem KX (F E : Fin r → List (Fin N))
    {X Y : List (Fin N)}
    (h : dQ (cP F E) X Y) :
    dQ (stage₂PrimeSystem F E) (rho₁ N X) (rho₁ N Y) := by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨rho₁ N l, rho₁ N s, stage₂PrimeF F i,
    stage₂PrimeE E i, ⟨i, rfl⟩, ?_⟩
  rcases nC with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl ⟨by
      simpa [stage₂PrimeF, rho₁_append] using congrArg (rho₁ N) hX,
    by simpa [stage₂PrimeE, rho₁_append] using congrArg (rho₁ N) hY⟩
  · exact Or.inr ⟨by
      simpa [stage₂PrimeE, rho₁_append] using congrArg (rho₁ N) hX,
    by simpa [stage₂PrimeF, rho₁_append] using congrArg (rho₁ N) hY⟩
theorem UF (F E : Fin r → List (Fin N))
    (hF : ∀ i, F i ≠ []) (hE : ∀ i, E i ≠ []) {X : List (Fin N)}
    {W : List (Fin 2)}
    (h : dQ (stage₂PrimeSystem F E) (rho₁ N X) W) :
    ∃ Y, W = rho₁ N Y ∧ dQ (cP F E) X Y := by
  rcases h with ⟨l, s, x, y, ⟨i, hxy⟩, nC⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases nC with ⟨hX, hW⟩ | ⟨hX, hW⟩
  · obtain ⟨L, R, hX', hl, hs⟩ :=
      rho₁_occurrence (hF i) hX
    refine ⟨L ++ E i ++ R, ?_, ?_⟩
    · calc
        W = l ++ stage₂PrimeE E i ++ s := hW
        _ = rho₁ N (L ++ E i ++ R) := by
          simp [stage₂PrimeE, rho₁_append, hl, hs]
    · exact ⟨L, R, F i, E i, ⟨i, rfl⟩, Or.inl ⟨hX', rfl⟩⟩
  · obtain ⟨L, R, hX', hl, hs⟩ :=
      rho₁_occurrence (hE i) hX
    refine ⟨L ++ F i ++ R, ?_, ?_⟩
    · calc
        W = l ++ stage₂PrimeF F i ++ s := hW
        _ = rho₁ N (L ++ F i ++ R) := by
          simp [stage₂PrimeF, rho₁_append, hl, hs]
    · exact ⟨L, R, F i, E i, ⟨i, rfl⟩, Or.inr ⟨hX', rfl⟩⟩
theorem Jb (F E : Fin r → List (Fin N))
    (hF : ∀ i, F i ≠ []) (hE : ∀ i, E i ≠ []) {X : List (Fin N)}
    {W : List (Fin 2)}
    (h : cV (stage₂PrimeSystem F E) (rho₁ N X) W) :
    ∃ Y, W = rho₁ N Y ∧ cV (cP F E) X Y := by
  induction h with
  | refl => exact ⟨X, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
      obtain ⟨Y, rfl, hXY⟩ := ih
      obtain ⟨Z, rfl, hYZ⟩ := UF F E hF hE hstep
      exact ⟨Z, rfl, hXY.tail hYZ⟩
theorem oM (F E : Fin r → List (Fin N))
    (hF : ∀ i, F i ≠ []) (hE : ∀ i, E i ≠ []) (X Y : List (Fin N)) :
    cV (cP F E) X Y ↔
      cV (stage₂PrimeSystem F E) (rho₁ N X) (rho₁ N Y) := by
  constructor
  · intro h
    exact h.lift (rho₁ N) (fun _ _ hstep => KX F E hstep)
  · intro h
    obtain ⟨Z, hYZ, hXZ⟩ := Jb F E hF hE h
    have : Y = Z := rho₁_injective hYZ
    simpa [this] using hXZ
def embedding (F E : Fin r → List (Fin N)) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hF : ∀ i, (F i).length = p) (hE : ∀ i, (E i).length = q) :
    Embedding (cP F E) (stage₂PrimeSystem F E) where
  encode := rho₁ N
  jo := rho₁_computable N
  oM := fun X Y => oM F E
    (fun i hnil => by have := hF i; simp [hnil] at this; omega)
    (fun i hnil => by have := hE i; simp [hnil] at this; omega) X Y
end Binary
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace XQ
open Priority
variable {r : ℕ} {A : Type*}
def Ri (i : Fin r) : Fin (xB r) :=
  Fin.castLE (KG r) i
@[simp] theorem Vw (hr : 0 < r) (i : Fin r) :
    OW hr (Ri i) = i := by
  apply Fin.ext
  simp [OW, Ri, i.isLt]
theorem OH (hr : 0 < r)
    (F E : Fin r → List A) :
    cP (NX hr F) (NX hr E) =
      cP F E := by
  ext relation
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨OW hr i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Ri i, ?_⟩
    simp only [NX, Vw]
end XQ
end bZ
end Thue
end Undecidability
namespace Undecidability
namespace Thue
namespace bZ
namespace aW
open jD Binary Priority
variable {n r : ℕ}
def fF (n r : ℕ) : ℕ := r + (n + 1)
def ju (F E : Fin r → List (Fin n)) :
    Fin (fF n r) → List (Fin 2) :=
  Binary.stage₂PrimeF (jD.stage₁F F E)
def iG (F E : Fin r → List (Fin n)) :
    Fin (fF n r) → List (Fin 2) :=
  Binary.stage₂PrimeE (jD.stage₁E F E)
def tj (F E : Fin r → List (Fin n)) : ℕ :=
  jD.p F E * (n + 5)
def oq (F E : Fin r → List (Fin n)) : ℕ :=
  jD.q F E * (n + 5)
theorem pN (n r : ℕ) : 0 < fF n r := by
  simp [fF]
private theorem RA (k : ℕ) (hk : 0 < k) :
    0 < k * (n + 5) :=
  Nat.mul_pos hk (by omega)
theorem abu (F E : Fin r → List (Fin n)) :
    0 < tj F E :=
  RA _ (jD.p_pos F E)
theorem aaA (F E : Fin r → List (Fin n)) :
    0 < oq F E := by
  unfold oq jD.q
  exact RA _ (Nat.succ_pos _)
@[simp] theorem Zz (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    (ju F E i).length = tj F E := by
  simpa [ju, tj, fF, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
    Binary.stage₂PrimeF_common_length (jD.stage₁F F E)
      (jD.p F E) (jD.stage₁F_length F E) i
@[simp] theorem YA (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    (iG F E i).length = oq F E := by
  simpa [iG, oq, fF, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
    Binary.stage₂PrimeE_common_length (jD.stage₁E F E)
      (jD.q F E) (jD.stage₁E_length F E) i
theorem stage₁F_nonempty (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) : jD.stage₁F F E i ≠ [] := by
  rw [← List.length_pos_iff, jD.stage₁F_length F E i]
  exact jD.p_pos F E
theorem stage₁E_nonempty (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) : jD.stage₁E F E i ≠ [] := by
  rw [← List.length_pos_iff, jD.stage₁E_length F E i]
  simp [jD.q]
theorem Ww (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    ∃ tail, ju F E i = (0 : Fin 2) :: 0 :: tail :=
  Binary.rho₁_starts_aa (stage₁F_nonempty F E i)
theorem VB (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    ∃ tail, iG F E i = (0 : Fin 2) :: 0 :: tail :=
  Binary.rho₁_starts_aa (stage₁E_nonempty F E i)
theorem rho₁_ends_b {N : ℕ} (W : List (Fin N)) (hW : W ≠ []) :
    ∃ init, Binary.rho₁ N W = init ++ [(1 : Fin 2)] := by
  induction W with
  | nil => exact (hW rfl).elim
  | cons j W ih =>
      cases W with
      | nil =>
          simpa [Binary.rho₁] using Binary.rho₁Letter_ends_b j
      | cons k W =>
          obtain ⟨init, abo⟩ := ih (by simp)
          refine ⟨Binary.rho₁Letter N j ++ init, ?_⟩
          rw [Binary.rho₁_cons, abo, List.append_assoc]
theorem Zy (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    ∃ init, ju F E i = init ++ [(1 : Fin 2)] :=
  rho₁_ends_b (jD.stage₁F F E i) (stage₁F_nonempty F E i)
theorem Yz (F E : Fin r → List (Fin n))
    (i : Fin (fF n r)) :
    ∃ init, iG F E i = init ++ [(1 : Fin 2)] :=
  rho₁_ends_b (jD.stage₁E F E i) (stage₁E_nonempty F E i)
def embedding (F E : Fin r → List (Fin n)) :
    Embedding (cP F E)
      (cP (ju F E) (iG F E)) :=
  Embedding.comp
    (Binary.embedding (jD.stage₁F F E) (jD.stage₁E F E)
      (jD.p F E) (jD.q F E)
      (jD.p_pos F E)
      (by simp [jD.q])
      (jD.stage₁F_length F E)
      (jD.stage₁E_length F E))
    (jD.embedding F E)
end aW
end bZ
end Thue
end Undecidability
namespace Undecidability
namespace Thue
namespace bZ
namespace Compression
open jD Binary Priority aW
theorem Ku {W : List Priority.A₂} :
    SD W ↔ ¬ [a, a, a] <:+: W := by
  constructor
  · intro h acs
    obtain ⟨l, r, zK⟩ := acs
    exact h ⟨l, r, zK.symm⟩
  · intro h ⟨l, r, zK⟩
    exact h ⟨l, r, zK.symm⟩
theorem Yq {W : List (Fin 2)}
    (h : ¬ ∃ l r, W = l ++ [(0 : Fin 2), 0, 0] ++ r) :
    SD (aZ W) := by
  rw [Ku]
  intro acs
  obtain ⟨Z, hZW, hmap⟩ := (List.infix_map_iff).mp acs
  have hZ : Z = [(0 : Fin 2), 0, 0] := by
    apply zj
    simpa [aZ, oQ, a] using hmap.symm
  subst Z
  obtain ⟨l, r, zK⟩ := hZW
  exact h ⟨l, r, zK.symm⟩
private theorem DB (u : ℕ) :
    ¬ [a, a, a] <:+: ([a] ++ List.replicate u e) := by
  intro acs
  have hcount := List.IsInfix.count_le a acs
  simp [a, e] at hcount
  have hzero : List.count a (List.replicate u e) = 0 := by
    rw [List.count_eq_zero]
    simp [a, e]
  have hzero' : List.count (0 : Priority.A₂)
      (List.replicate u 2) = 0 := by
    simpa [a, e] using hzero
  rw [hzero'] at hcount
  omega
theorem Vv {W : List Priority.A₂}
    (hno : SD W)
    (afc : W = [] ∨ ∃ init, W = init ++ [b]) (u : ℕ) :
    SD (W ++ [a] ++ List.replicate u e) := by
  rw [Ku] at hno ⊢
  rw [List.append_assoc, List.infix_append_iff]
  rintro (ahM | aem | ⟨l₁, l₂, hsplit, hl₁, hl₂⟩)
  · exact hno ahM
  · exact DB u aem
  · by_cases hl₁nil : l₁ = []
    · subst l₁
      simp only [List.nil_append] at hsplit
      subst l₂
      exact DB u hl₂.isInfix
    · have hl₁prefix : l₁ <+: List.replicate 3 a := by
        refine ⟨l₂, ?_⟩
        simpa using hsplit.symm
      have hl₁rep : l₁ = List.replicate l₁.length a :=
        (List.prefix_replicate_iff.mp hl₁prefix).2
      have hl₁pos : 1 ≤ l₁.length :=
        List.length_pos_iff.mpr hl₁nil
      have aeZ : [a] <:+ l₁ := by
        rw [hl₁rep]
        exact List.suffix_replicate_iff.mpr
          ⟨by simpa using hl₁pos, by simp⟩
      have haW : [a] <:+ W := aeZ.trans hl₁
      rcases afc with rfl | ⟨init, rfl⟩
      · simp at haW
      · have hab : a = b :=
          List.singleton_suffix_append_singleton_iff.mp haW
        exact (by decide : a ≠ b) hab
theorem noAAA_encode_rho₁ {N u : ℕ} (W : List (Fin N)) :
    SD (Priority.encode u (Binary.rho₁ N W)) := by
  apply Vv
  · exact Yq (Binary.rho₁_noAAA W)
  · cases W with
    | nil => exact Or.inl rfl
    | cons x W =>
        right
        obtain ⟨init, abo⟩ := aW.rho₁_ends_b (x :: W) (by simp)
        refine ⟨aZ init, ?_⟩
        rw [abo, pL]
        simp [aZ, oQ, b]
variable {n r : ℕ}
def u (n r : ℕ) : ℕ := exponent (aW.fF n r)
def t (n r : ℕ) : ℕ := xB (aW.fF n r)
theorem t_pos (n r : ℕ) : 0 < t n r :=
  aay (aW.fF n r)
def gN (F E : Fin r → List (Fin n)) :
    Fin (t n r) → List (Fin 2) :=
  NX (aW.pN n r)
    (aW.ju F E)
def fq (F E : Fin r → List (Fin n)) :
    Fin (t n r) → List (Fin 2) :=
  NX (aW.pN n r)
    (aW.iG F E)
def kD (F E : Fin r → List (Fin n)) : gI (Fin 2) :=
  cP (gN F E) (fq F E)
theorem Bk (F E : Fin r → List (Fin n)) :
    kD F E =
      cP (aW.ju F E)
        (aW.iG F E) := by
  unfold kD gN fq
  exact XQ.OH
    (aW.pN n r)
    (aW.ju F E) (aW.iG F E)
@[simp] theorem qV (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    (gN F E i).length = aW.tj F E :=
  aW.Zz F E _
@[simp] theorem qu (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    (fq F E i).length = aW.oq F E :=
  aW.YA F E _
theorem NW (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    ∃ tail, gN F E i = (0 : Fin 2) :: 0 :: tail :=
  aW.Ww F E _
theorem ME (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    ∃ tail, fq F E i = (0 : Fin 2) :: 0 :: tail :=
  aW.VB F E _
theorem wR (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    ∃ init, gN F E i = init ++ [(1 : Fin 2)] :=
  aW.Zy F E _
theorem vI (F E : Fin r → List (Fin n))
    (i : Fin (t n r)) :
    ∃ init, fq F E i = init ++ [(1 : Fin 2)] :=
  aW.Yz F E _
theorem Oy (F E : Fin r → List (Fin n))
    (X : List (Fin n)) {W : List (Fin 2)}
    (h : cV (kD F E)
      ((aW.embedding F E).encode X) W) :
    ∃ Z : List (Fin (n + 1)),
      W = Binary.rho₁ (n + 1) Z ∧
      cV (jD.stage₁System F E) (jD.encode F E X) Z := by
  have h' : cV
      (cP (aW.ju F E)
        (aW.iG F E))
      (Binary.rho₁ (n + 1) (jD.encode F E X)) W := by
    rw [Bk] at h
    have afV :
        (aW.embedding F E).encode X =
          Binary.rho₁ (n + 1) (jD.encode F E X) := rfl
    simpa only [afV] using h
  simpa [aW.ju, aW.iG,
    Binary.stage₂PrimeSystem, jD.stage₁System] using
    (Binary.Jb (jD.stage₁F F E) (jD.stage₁E F E)
      (aW.stage₁F_nonempty F E)
      (aW.stage₁E_nonempty F E) h')
theorem zO (F E : Fin r → List (Fin n))
    (X : List (Fin n)) {W : List (Fin 2)}
    (h : cV (kD F E)
      ((aW.embedding F E).encode X) W) :
    SD (Priority.encode (u n r) W) := by
  obtain ⟨Z, rfl, _⟩ := Oy F E X h
  exact noAAA_encode_rho₁ Z
def mD (F E : Fin r → List (Fin n)) : List Priority.A₂ :=
  aZ (transpose (aW.tj F E)
    (gN F E))
def ko (F E : Fin r → List (Fin n)) : List Priority.A₂ :=
  aZ (transpose (aW.oq F E)
    (fq F E))
@[simp] theorem Zu (F E : Fin r → List (Fin n)) :
    cQ (mD F E) = 0 := by
  simp [mD]
@[simp] theorem Yv (F E : Fin r → List (Fin n)) :
    cQ (ko F E) = 0 := by
  simp [ko]
theorem Zv (F E : Fin r → List (Fin n)) :
    (mD F E).length = aW.tj F E * t n r := by
  simp [mD, aZ, jw]
theorem Yw (F E : Fin r → List (Fin n)) :
    (ko F E).length = aW.oq F E * t n r := by
  simp [ko, aZ, jw]
theorem Zw (F E : Fin r → List (Fin n)) :
    mD F E ≠ [] := by
  rw [← List.length_pos_iff, Zv]
  exact Nat.mul_pos (aW.abu F E) (t_pos n r)
theorem Yx (F E : Fin r → List (Fin n)) :
    ko F E ≠ [] := by
  rw [← List.length_pos_iff, Yw]
  exact Nat.mul_pos (aW.aaA F E) (t_pos n r)
def U₃ (F E : Fin r → List (Fin n)) : List (Fin 2) := rho₂ (mD F E)
def V₃ (F E : Fin r → List (Fin n)) : List (Fin 2) := rho₂ (ko F E)
theorem U₃_ne_nil (F E : Fin r → List (Fin n)) : U₃ F E ≠ [] :=
  rho₂_ne_nil (Zw F E)
theorem V₃_ne_nil (F E : Fin r → List (Fin n)) : V₃ F E ≠ [] :=
  rho₂_ne_nil (Yx F E)
def jU (F E : Fin r → List (Fin n))
    (W : List (Fin n)) : List Priority.A₂ :=
  Priority.encode (u n r) ((aW.embedding F E).encode W)
def Sb (F E : Fin r → List (Fin n))
    (W : List (Fin n)) : List (Fin 2) :=
  rho₂ (jU F E W)
theorem QX (F E : Fin r → List (Fin n)) :
    Computable (Sb F E) :=
  rho₂_computable.comp
    ((Priority.jo (u n r)).comp
      (aW.embedding F E).jo)
theorem Xv (F E : Fin r → List (Fin n))
    (W : List (Fin n)) : Sb F E W ≠ [] := by
  apply rho₂_ne_nil
  exact Priority.aaW _ _
structure Md (F E : Fin r → List (Fin n)) : Prop where
  Rj : oT (2 * t n r) (mD F E)
  NZ : oT (2 * t n r) (ko F E)
  oM : ∀ X Y : List (Fin n),
    cV (cP F E) X Y ↔
      cV (stage₂System (mD F E) (ko F E))
        (jU F E X) (jU F E Y)
  Uq : ∀ X : List (Fin n),
    vE (mD F E) (ko F E)
      (jU F E X)
def Xo (F E : Fin r → List (Fin n))
    (bridge : Md F E) :
    Embedding (cP F E) (kN (U₃ F E) (V₃ F E)) where
  encode := Sb F E
  jo := QX F E
  oM := by
    intro X Y
    apply (bridge.oM X Y).trans
    have hcount : cQ (jU F E X) = u n r :=
      Priority.Wf _ _
    have hrun : kH (u n r) (2 * t n r) := by
      simpa [t, u, xB] using oY (u n r)
    have hfinal := rho₂_iff_of_priority_invariants
      (u := u n r) (run := 2 * t n r)
      (L := mD F E) (M := ko F E)
      (X := jU F E X)
      (hLM := by simp)
      (hX := hcount)
      (bridge.Uq X)
      hrun
      bridge.Rj bridge.NZ (jU F E Y)
    simpa [U₃, V₃, Sb] using hfinal
theorem yJ
    (bridges : ∀ (n r : ℕ), 0 < n → 0 < r →
      (F E : Fin r → List (Fin n)) → Md F E) :
    vT := by
  intro n r hn hr F E
  refine ⟨U₃ F E, V₃ F E, U₃_ne_nil F E, V₃_ne_nil F E,
    Xo F E (bridges n r hn hr F E), ?_⟩
  exact Xv F E
end Compression
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Priority
namespace Bj
def gT {α : Type*} : List α → List α
  | _ :: y :: rest => y :: gT rest
  | _ => []
def thin {α : Type*} : ℕ → List α → List α
  | 0, W => W
  | u + 1, W => gT (thin u W)
@[simp] theorem abI {α : Type*} : gT ([] : List α) = [] := rfl
@[simp] theorem AS {α : Type*} (x y : α) (W : List α) :
    gT (x :: y :: W) = y :: gT W := rfl
@[simp] theorem Dz {α : Type*} (u : ℕ) (W : List α) :
    thin (u + 1) W = gT (thin u W) := rfl
@[simp] theorem afr {α : Type*} (u : ℕ) : thin u ([] : List α) = [] := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Dz, ih, abI]
theorem GK {α : Type*} (W : List α) :
    (gT W).length = W.length / 2 := by
  induction W using List.twoStepInduction with
  | nil => simp [gT]
  | singleton x => simp [gT]
  | cons_cons x y W ih _ =>
      simp only [AS, List.length_cons, ih]
      omega
theorem aaC {α : Type*} (W : List α) (i : ℕ) (d : α) :
    (gT W).getD i d = W.getD (2 * i + 1) d := by
  induction W using List.twoStepInduction generalizing i with
  | nil => simp [gT]
  | singleton x =>
      cases i <;> simp [gT]
  | cons_cons x y W ih _ =>
      cases i with
      | zero => simp [gT]
      | succ i =>
          simpa [gT, Nat.mul_succ, Nat.add_assoc] using ih (i := i)
theorem Pw {α : Type*} (u : ℕ) (W : List α) :
    (thin u W).length = W.length / 2 ^ u := by
  induction u with
  | zero => simp [thin]
  | succ u ih =>
      rw [Dz, GK, ih, Nat.div_div_eq_div_mul]
      simp [pow_succ, Nat.mul_comm]
theorem acM {α : Type*} (u : ℕ) (W : List α) (i : ℕ) (d : α) :
    (thin u W).getD i d = W.getD (2 ^ u * (i + 1) - 1) d := by
  induction u generalizing i with
  | zero => simp [thin]
  | succ u ih =>
      rw [Dz, aaC, ih]
      congr 1
      simp only [pow_succ]
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      simp [Nat.mul_assoc]
theorem Oa {α : Type*} (X Y : List α)
    (heven : 2 ∣ X.length) :
    gT (X ++ Y) = gT X ++ gT Y := by
  induction X using List.twoStepInduction with
  | nil => rfl
  | singleton x =>
      obtain ⟨k, hk⟩ := heven
      simp at hk
      omega
  | cons_cons x y X ih _ =>
      have htail : 2 ∣ X.length := by
        obtain ⟨k, hk⟩ := heven
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      simp [gT, ih htail]
theorem Dx {α : Type*} (u : ℕ) (X Y : List α)
    (hdiv : 2 ^ u ∣ X.length) :
    thin u (X ++ Y) = thin u X ++ thin u Y := by
  induction u generalizing X with
  | zero => rfl
  | succ u ih =>
      obtain ⟨k, hk⟩ := hdiv
      have afS : 2 ^ u ∣ X.length := by
        refine ⟨2 * k, ?_⟩
        rw [hk, pow_succ]
        simp [Nat.mul_assoc]
      have heven : 2 ∣ (thin u X).length := by
        refine ⟨k, ?_⟩
        rw [Pw, hk, pow_succ]
        simp [Nat.mul_assoc]
      simp only [Dz]
      rw [ih X afS]
      exact Oa (thin u X) (thin u Y) heven
theorem aaD {α : Type*} (u : ℕ) (W : List α) :
    thin (u + 1) W = thin u (gT W) := by
  induction u with
  | zero => rfl
  | succ u ih =>
      rw [Dz, ih, Dz]
def expand (u : ℕ) : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: W => List.replicate (2 ^ u - 1) 0 ++ x :: expand u W
@[simp] theorem Za (u : ℕ) (x : Fin 2) (W : List (Fin 2)) :
    expand u (x :: W) =
      List.replicate (2 ^ u - 1) 0 ++ x :: expand u W := rfl
theorem abd (u : ℕ) (W : List (Fin 2)) :
    (expand u W).length = W.length * 2 ^ u := by
  induction W with
  | nil => simp [expand]
  | cons x W ih =>
      simp only [Za, List.length_append, List.length_replicate,
        List.length_cons, ih]
      have hpow : 0 < 2 ^ u := pow_pos (by omega) u
      rw [Nat.succ_mul]
      omega
theorem Xr (u : ℕ) (W : List (Fin 2)) :
    2 ^ u ∣ (expand u W).length := by
  refine ⟨W.length, ?_⟩
  rw [abd, Nat.mul_comm]
theorem RG (k : ℕ) (x : Fin 2) :
    gT (List.replicate (2 * k + 1) 0 ++ [x]) =
      List.replicate k 0 ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega,
        List.replicate_add]
      change gT
          ((0 : Fin 2) :: 0 :: (List.replicate (2 * k + 1) 0 ++ [x])) =
        0 :: (List.replicate k 0 ++ [x])
      rw [AS, ih]
theorem Qj (u : ℕ) (x : Fin 2) :
    thin u (List.replicate (2 ^ u - 1) 0 ++ [x]) = [x] := by
  induction u with
  | zero => rfl
  | succ u ih =>
      rw [aaD]
      have hpow : 0 < 2 ^ u := pow_pos (by omega) u
      rw [show 2 ^ (u + 1) - 1 = 2 * (2 ^ u - 1) + 1 by
        rw [pow_succ]
        omega]
      rw [RG, ih]
@[simp] theorem ads (u : ℕ) (W : List (Fin 2)) :
    thin u (expand u W) = W := by
  induction W with
  | nil => exact afr u
  | cons x W ih =>
      rw [Za]
      change thin u
        (List.replicate (2 ^ u - 1) 0 ++ ([x] ++ expand u W)) = x :: W
      rw [← List.append_assoc]
      rw [Dx]
      · rw [Qj, ih]
        rfl
      · simp only [List.length_append, List.length_replicate,
          List.length_singleton]
        rw [Nat.sub_add_cancel (by
          exact pow_pos (by decide : 0 < (2 : ℕ)) u)]
theorem acS {t : ℕ} (rows : Fin t → List (Fin 2))
    (col : ℕ) (i : Fin t) :
    (column rows col).getD i.val 0 = (rows i).getD col 0 := by
  simp [column, i.isLt]
theorem Yh {t : ℕ} (rows : Fin t → List (Fin 2))
    (start width col : ℕ) (i : Fin t) (hcol : col < width) :
    (jN rows start width).getD (col * t + i.val) 0 =
      (rows i).getD (start + col) 0 := by
  induction width generalizing start col with
  | zero => omega
  | succ width ih =>
      cases col with
      | zero =>
          rw [PW]
          simp only [zero_mul, zero_add]
          rw [List.getD_append (column rows start)
            (jN rows (start + 1) width) 0 i.val]
          · simpa using acS rows start i
          · rw [IZ]
            exact i.isLt
      | succ col =>
          rw [PW]
          rw [List.getD_append_right (column rows start)
            (jN rows (start + 1) width) 0
            ((col + 1) * t + i.val)]
          · have ahn : col < width := by omega
            have h := ih (start := start + 1) (col := col) ahn
            simpa [IZ, Nat.succ_mul, Nat.add_assoc,
              Nat.add_comm, Nat.add_left_comm] using h
          · rw [IZ]
            rw [Nat.succ_mul]
            omega
theorem Ur {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (col : ℕ) (i : Fin t)
    (hcol : col < width) :
    (transpose width rows).getD (col * t + i.val) 0 =
      (rows i).getD col 0 := by
  simpa [transpose] using Yh rows 0 width col i hcol
def dD {t : ℕ} (width : ℕ)
    (rows : Fin t → List (Fin 2)) (j : Fin t) (z : Fin 2) : List (Fin 2) :=
  List.replicate (t - 1 - j.val) 0 ++
    transpose width rows ++ List.replicate j.val 0 ++ [z]
theorem yD {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (j : Fin t) (z : Fin 2) :
    (dD width rows j z).length = (width + 1) * t := by
  simp only [dD, List.length_append, List.length_replicate,
    List.length_singleton, jw]
  have hj : j.val < t := j.isLt
  rw [Nat.add_mul]
  omega
theorem Ju {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (j : Fin t) (z : Fin 2) (ht : 0 < t)
    (col : ℕ) (hcol : col < width) :
    (dD width rows j z).getD (t * (col + 1) - 1) 0 =
      (rows j).getD col 0 := by
  have hmul : t * (col + 1) = t * col + t := by
    simp [Nat.mul_add]
  have hleft : t - 1 - j.val ≤ t * (col + 1) - 1 := by
    rw [hmul]
    omega
  have hshift :
      t * (col + 1) - 1 - (t - 1 - j.val) = col * t + j.val := by
    rw [hmul, Nat.mul_comm t col]
    omega
  rw [show dD width rows j z =
      List.replicate (t - 1 - j.val) 0 ++
        (transpose width rows ++ (List.replicate j.val 0 ++ [z])) by
    simp [dD, List.append_assoc]]
  rw [List.getD_append_right
    (List.replicate (t - 1 - j.val) 0)
    (transpose width rows ++ (List.replicate j.val 0 ++ [z])) 0
    (t * (col + 1) - 1)]
  · rw [List.length_replicate, hshift]
    rw [List.getD_append (transpose width rows)
      (List.replicate j.val 0 ++ [z]) 0 (col * t + j.val)]
    · exact Ur rows col j hcol
    · rw [jw]
      have hstep : col * t + j.val < (col + 1) * t := by
        rw [Nat.succ_mul]
        omega
      have hbound : (col + 1) * t ≤ width * t :=
        Nat.mul_le_mul_right t (Nat.succ_le_iff.mpr hcol)
      exact hstep.trans_le hbound
  · simpa using hleft
theorem GD {t width : ℕ}
    (rows : Fin t → List (Fin 2)) (j : Fin t) (z : Fin 2) (ht : 0 < t) :
    (dD width rows j z).getD
      (t * (width + 1) - 1) 0 = z := by
  have hmul : t * (width + 1) = t * width + t := by
    simp [Nat.mul_add]
  have hleft : t - 1 - j.val ≤ t * (width + 1) - 1 := by
    rw [hmul]
    omega
  have hshift :
      t * (width + 1) - 1 - (t - 1 - j.val) = width * t + j.val := by
    rw [hmul, Nat.mul_comm t width]
    omega
  rw [show dD width rows j z =
      List.replicate (t - 1 - j.val) 0 ++
        (transpose width rows ++ (List.replicate j.val 0 ++ [z])) by
    simp [dD, List.append_assoc]]
  rw [List.getD_append_right
    (List.replicate (t - 1 - j.val) 0)
    (transpose width rows ++ (List.replicate j.val 0 ++ [z])) 0
    (t * (width + 1) - 1)]
  · rw [List.length_replicate, hshift]
    rw [List.getD_append_right (transpose width rows)
      (List.replicate j.val 0 ++ [z]) 0 (width * t + j.val)]
    · rw [jw, Nat.add_sub_cancel_left]
      rw [List.getD_append_right (List.replicate j.val 0) [z] 0 j.val]
      · simp
      · simp
    · rw [jw]
      omega
  · simpa using hleft
theorem MO (u width : ℕ)
    (rows : Fin (2 ^ u) → List (Fin 2)) (j : Fin (2 ^ u))
    (z : Fin 2) (hlen : ∀ i, (rows i).length = width) :
    thin u (dD width rows j z) = rows j ++ [z] := by
  apply List.ext_getElem
  · rw [Pw, yD]
    simp [hlen j]
  · intro n agj htarget
    have afW :
        (thin u (dD width rows j z)).getD n 0 =
          (rows j ++ [z]).getD n 0 := by
      rw [acM]
      by_cases hn : n < width
      · calc
          (dD width rows j z).getD
              (2 ^ u * (n + 1) - 1) 0 =
              (rows j).getD n 0 :=
            Ju rows j z
              (pow_pos (by omega) u) n hn
          _ = (rows j ++ [z]).getD n 0 := by
            rw [List.getD_append (rows j) [z] 0 n (by
              simpa [hlen j] using hn)]
      · have hnle : n ≤ width := by
          have : n < width + 1 := by simpa [hlen j] using htarget
          omega
        have hnwidth : n = width := by omega
        subst n
        calc
          (dD width rows j z).getD
              (2 ^ u * (width + 1) - 1) 0 = z :=
            GD rows j z (pow_pos (by omega) u)
          _ = (rows j ++ [z]).getD width 0 := by
            rw [List.getD_append_right (rows j) [z] 0 width (by
              simp [hlen j])]
            simp [hlen j]
    exact (List.getD_eq_getElem _ _ agj).symm.trans
      (afW.trans (List.getD_eq_getElem _ _ htarget))
theorem FU (W : List (Fin 2)) (v : ℕ)
    (heven : 2 ∣ W.length) :
    oW (aZ W ++ List.replicate v e) =
      aZ (gT W) ++ List.replicate (v + 1) e := by
  induction W using List.twoStepInduction with
  | nil =>
      simp [aZ, gT, List.replicate_succ]
  | singleton x =>
      obtain ⟨k, hk⟩ := heven
      simp at hk
      omega
  | cons_cons x y W ih _ =>
      have htail : 2 ∣ W.length := by
        obtain ⟨k, hk⟩ := heven
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      have hih := ih htail
      fin_cases x <;> fin_cases y
      · change oW (a :: a ::
            (aZ W ++ List.replicate v e)) =
          a :: (aZ (gT W) ++ List.replicate (v + 1) e)
        rw [ady, hih]
      · change oW (a :: b ::
            (aZ W ++ List.replicate v e)) =
          b :: (aZ (gT W) ++ List.replicate (v + 1) e)
        rw [afm, hih]
      · change oW (b :: a ::
            (aZ W ++ List.replicate v e)) =
          a :: (aZ (gT W) ++ List.replicate (v + 1) e)
        rw [afn, hih]
      · change oW (b :: b ::
            (aZ W ++ List.replicate v e)) =
          b :: (aZ (gT W) ++ List.replicate (v + 1) e)
        rw [afo, hih]
theorem BK (u : ℕ) (W : List (Fin 2))
    (hdiv : 2 ^ u ∣ W.length) :
    bC (List.replicate u e ++ aZ W) =
      aZ (thin u W) ++ List.replicate u e := by
  induction u generalizing W with
  | zero =>
      simpa [thin, bC] using mC W []
  | succ u ih =>
      obtain ⟨k, hk⟩ := hdiv
      have afS : 2 ^ u ∣ W.length := by
        refine ⟨2 * k, ?_⟩
        rw [hk, pow_succ]
        simp [Nat.mul_assoc]
      have heven : 2 ∣ (thin u W).length := by
        refine ⟨k, ?_⟩
        rw [Pw, hk, pow_succ]
        simp [Nat.mul_assoc]
      rw [List.replicate_succ, List.cons_append, CH,
        ih W afS, Dz]
      exact FU (thin u W) u heven
theorem Yj {t : ℕ}
    (rows : Fin t → List (Fin 2)) (start k : ℕ) :
    jN rows start (k + 1) =
      jN rows start k ++ column rows (start + k) := by
  induction k generalizing start with
  | zero => simp [jN]
  | succ k ih =>
      change column rows start ++ jN rows (start + 1) (k + 1) =
        (column rows start ++ jN rows (start + 1) k) ++
          column rows (start + (k + 1))
      rw [ih, List.append_assoc]
      congr 2
      congr 1
      omega
theorem acT {t width : ℕ}
    (rows : Fin t → List (Fin 2))
    (Nz : 0 < width)
    (hlen : ∀ i, (rows i).length = width)
    (afc : ∀ i, ∃ init, rows i = init ++ [(1 : Fin 2)]) :
    column rows (width - 1) = List.replicate t 1 := by
  unfold column
  have hfun :
      (fun i : Fin t => (rows i).getD (width - 1) 0) =
        fun _ => (1 : Fin 2) := by
    funext i
    obtain ⟨init, hi⟩ := afc i
    have abo : init.length = width - 1 := by
      have h := hlen i
      rw [hi] at h
      simp only [List.length_append, List.length_singleton] at h
      omega
    rw [hi, ← abo]
    simp
  rw [hfun, List.ofFn_const]
theorem YJ {t width : ℕ}
    (rows : Fin t → List (Fin 2))
    (ht : 0 < t) (Nz : 0 < width)
    (hlen : ∀ i, (rows i).length = width)
    (afc : ∀ i, ∃ init, rows i = init ++ [(1 : Fin 2)]) :
    ∃ init, transpose width rows = init ++ [(1 : Fin 2)] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  obtain ⟨width, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt Nz)
  rw [transpose, Yj]
  have hcol : column rows width = List.replicate (t + 1) 1 := by
    simpa using acT rows (by omega) hlen afc
  simp only [Nat.zero_add]
  rw [hcol, List.replicate_succ']
  refine ⟨jN rows 0 width ++ List.replicate t 1, ?_⟩
  simp only [List.append_assoc]
theorem Kt {t width : ℕ}
    (rows : Fin t → List (Fin 2))
    (ht : 0 < t) (Nz : 0 < width)
    (hlen : ∀ i, (rows i).length = width)
    (afc : ∀ i, ∃ init, rows i = init ++ [(1 : Fin 2)]) :
    ∃ init, aZ (transpose width rows) = init ++ [b] := by
  obtain ⟨init, abo⟩ := YJ rows ht Nz hlen afc
  refine ⟨aZ init, ?_⟩
  rw [abo, pL]
  simp [aZ, oQ, b]
end Bj
end Priority
end bZ
end Thue
end Undecidability
namespace Undecidability
namespace Thue
namespace bZ
namespace Priority
namespace Bj
def gY (u : ℕ) (j : Fin (2 ^ u)) (W : List (Fin 2)) :
    List (Fin 2) :=
  thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W)
theorem JQ (u : ℕ) (j : Fin (2 ^ u))
    (W : List (Fin 2)) :
    (gY u j W).length =
      (2 ^ u - 1 - j.val + W.length) / 2 ^ u := by
  rw [gY, Pw]
  simp only [List.length_append, List.length_replicate]
theorem Nb (u : ℕ) (j : Fin (2 ^ u))
    (W : List (Fin 2)) (k : ℕ) :
    (gY u j W).getD k 0 =
      W.getD (2 ^ u * k + j.val) 0 := by
  rw [gY, acM]
  have hpow : 0 < 2 ^ u := pow_pos (by omega) u
  have hj : j.val < 2 ^ u := j.isLt
  have ahN : j.val ≤ 2 ^ u - 1 := by omega
  have adK : 2 ^ u - 1 - j.val ≤ 2 ^ u - 1 :=
    Nat.sub_le _ _
  have adJ : 2 ^ u ≤ 2 ^ u * (k + 1) := by
    calc
      2 ^ u = 2 ^ u * 1 := by simp
      _ ≤ 2 ^ u * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  have hprefix :
      2 ^ u - 1 - j.val ≤ 2 ^ u * (k + 1) - 1 :=
    adK.trans (Nat.sub_le_sub_right adJ 1)
  rw [List.getD_append_right
    (List.replicate (2 ^ u - 1 - j.val) 0) W 0
    (2 ^ u * (k + 1) - 1)]
  · simp only [List.length_replicate]
    rw [show 2 ^ u * (k + 1) - 1 - (2 ^ u - 1 - j.val) =
        2 ^ u * k + j.val by
      rw [Nat.mul_succ]
      have hcancel : 2 ^ u - 1 - j.val + j.val = 2 ^ u - 1 :=
        Nat.sub_add_cancel ahN
      omega]
  · simpa using hprefix
theorem uY
    (u width : ℕ) (rows : Fin (2 ^ u) → List (Fin 2))
    (j : Fin (2 ^ u)) (R : List (Fin 2))
    (hlen : ∀ i, (rows i).length = width) :
    gY u j (transpose width rows ++ R) =
      rows j ++ gY u j R := by
  apply List.ext_getElem
  · rw [JQ, List.length_append, jw,
      List.length_append, hlen, JQ]
    have hpow : 0 < 2 ^ u := pow_pos (by omega) u
    have agB :
        2 ^ u - 1 - j.val + (width * 2 ^ u + R.length) =
          (2 ^ u - 1 - j.val + R.length) + width * 2 ^ u := by
      omega
    rw [agB, Nat.add_mul_div_right _ _ hpow]
    omega
  · intro k agI afY
    have afW :
        (gY u j (transpose width rows ++ R)).getD k 0 =
          (rows j ++ gY u j R).getD k 0 := by
      rw [Nb]
      by_cases hk : k < width
      · rw [List.getD_append (transpose width rows) R 0
            (2 ^ u * k + j.val)]
        · rw [show 2 ^ u * k + j.val = k * 2 ^ u + j.val by
              rw [Nat.mul_comm]]
          rw [Ur rows k j hk]
          rw [List.getD_append (rows j) (gY u j R) 0 k
            (by simpa [hlen j] using hk)]
        · rw [jw]
          calc
            2 ^ u * k + j.val < 2 ^ u * k + 2 ^ u :=
              Nat.add_lt_add_left j.isLt _
            _ = (k + 1) * 2 ^ u := by
              rw [Nat.add_mul, one_mul, Nat.mul_comm (2 ^ u) k]
            _ ≤ width * 2 ^ u :=
              Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr hk)
      · have Nz : width ≤ k := by omega
        rw [List.getD_append_right (transpose width rows) R 0
            (2 ^ u * k + j.val)]
        · rw [jw]
          have hshift :
              2 ^ u * k + j.val - width * 2 ^ u =
                2 ^ u * (k - width) + j.val := by
            have afe : width + (k - width) = k :=
              Nat.add_sub_of_le Nz
            have hmul :
                2 ^ u * k =
                  2 ^ u * width + 2 ^ u * (k - width) := by
              calc
                2 ^ u * k = 2 ^ u * (width + (k - width)) := by
                  rw [afe]
                _ = 2 ^ u * width + 2 ^ u * (k - width) :=
                  Nat.mul_add _ _ _
            calc
              2 ^ u * k + j.val - width * 2 ^ u =
                  (width * 2 ^ u +
                    (2 ^ u * (k - width) + j.val)) - width * 2 ^ u := by
                      rw [hmul, Nat.mul_comm (2 ^ u) width]
                      omega
              _ = 2 ^ u * (k - width) + j.val := by
                omega
          rw [hshift, ← Nb]
          rw [List.getD_append_right (rows j) (gY u j R) 0 k
            (by simpa [hlen j] using Nz)]
          congr 2
          rw [hlen j]
        · rw [jw]
          calc
            width * 2 ^ u ≤ k * 2 ^ u :=
              Nat.mul_le_mul_right _ Nz
            _ = 2 ^ u * k := Nat.mul_comm _ _
            _ ≤ 2 ^ u * k + j.val := Nat.le_add_right _ _
    exact (List.getD_eq_getElem _ _ agI).symm.trans
      (afW.trans (List.getD_eq_getElem _ _ afY))
private def Zl (u : ℕ) (j : Fin (2 ^ u)) : Fin (2 ^ (u + 1)) :=
  ⟨j.val + 2 ^ u, by
    rw [pow_succ]
    have := j.isLt
    omega⟩
private def YN (u : ℕ) (j : Fin (2 ^ u)) : Fin (2 ^ (u + 1)) :=
  ⟨j.val, by
    rw [pow_succ]
    have := j.isLt
    have hpow : 0 < 2 ^ u := pow_pos (by omega) u
    omega⟩
private theorem KQ
    (u : ℕ) (j : Fin (2 ^ u)) (W : List (Fin 2)) :
    gT (gY u j W) =
      gY (u + 1) (Zl u j) W := by
  have hprefix :
      2 ^ (u + 1) - 1 - (Zl u j).val =
        2 ^ u - 1 - j.val := by
    change 2 ^ (u + 1) - 1 - (j.val + 2 ^ u) =
      2 ^ u - 1 - j.val
    rw [pow_succ]
    have := j.isLt
    omega
  unfold gY
  rw [hprefix, Dz]
private theorem EI
    (u : ℕ) (x : Fin 2) (j : Fin (2 ^ u)) (W : List (Fin 2)) :
    gT (x :: gY u j W) =
      gY (u + 1) (YN u j) W := by
  have hprefix :
      2 ^ (u + 1) - 1 - (YN u j).val =
        2 ^ u + (2 ^ u - 1 - j.val) := by
    change 2 ^ (u + 1) - 1 - j.val =
      2 ^ u + (2 ^ u - 1 - j.val)
    rw [pow_succ]
    have := j.isLt
    omega
  have adM :
      List.replicate
          (2 ^ (u + 1) - 1 - (YN u j).val) (0 : Fin 2) =
        List.replicate (2 ^ u) 0 ++
          List.replicate (2 ^ u - 1 - j.val) 0 := by
    rw [hprefix, List.replicate_add]
  have agc :
      thin u (List.replicate (2 ^ u) (0 : Fin 2)) = [0] := by
    have zK :
        List.replicate (2 ^ u) (0 : Fin 2) =
          List.replicate (2 ^ u - 1) 0 ++ [0] := by
      have hpow : 0 < 2 ^ u := pow_pos (by omega) u
      calc
        List.replicate (2 ^ u) (0 : Fin 2) =
            List.replicate ((2 ^ u - 1) + 1) 0 := by
              congr 2
              omega
        _ = List.replicate (2 ^ u - 1) 0 ++ [0] := by
          rw [List.replicate_add]
          rfl
    rw [zK]
    exact Qj u 0
  unfold gY
  rw [Dz, adM, List.append_assoc,
    Dx u (List.replicate (2 ^ u) 0)
      (List.replicate (2 ^ u - 1 - j.val) 0 ++ W) (by simp),
    agc]
  change gT
      (x :: thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W)) =
    gT
      (0 :: thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W))
  cases thin u (List.replicate (2 ^ u - 1 - j.val) 0 ++ W) <;> rfl
theorem GO (u : ℕ)
    (P : List (Fin 2)) (j : Fin (2 ^ u)) :
    ∃ P' : List (Fin 2), ∃ j' : Fin (2 ^ (u + 1)), ∀ W,
      gT (P ++ gY u j W) =
        P' ++ gY (u + 1) j' W := by
  induction P using List.twoStepInduction with
  | nil =>
      refine ⟨[], Zl u j, ?_⟩
      intro W
      simpa using KQ u j W
  | singleton x =>
      refine ⟨[], YN u j, ?_⟩
      intro W
      simpa using EI u x j W
  | cons_cons x y P ih _ =>
      obtain ⟨P', j', hP'⟩ := ih
      refine ⟨y :: P', j', ?_⟩
      intro W
      rw [show (x :: y :: P) ++ gY u j W =
          x :: y :: (P ++ gY u j W) by rfl,
        AS, hP' W]
      rfl
end Bj
end Priority
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Compression
open Priority Priority.Bj aW
variable {n r : ℕ}
private theorem Yc (F E : Fin r → List (Fin n)) :
    2 < aW.tj F E ∧
      2 < aW.oq F E := by
  have hp := jD.p_pos F E
  have hmul (k : ℕ) (hk : 0 < k) : 2 < k * (n + 5) := by
    calc
      2 < n + 5 := by omega
      _ = 1 * (n + 5) := by simp
      _ ≤ k * (n + 5) := Nat.mul_le_mul_right _ hk
  constructor
  · exact hmul _ hp
  · simpa [aW.oq, jD.q] using
      hmul (jD.p F E + 1) (Nat.succ_pos _)
private theorem Jq
    {W : List Priority.A₂} {run : ℕ}
    (hprefix : ∃ tail, W = List.replicate run a ++ tail)
    (QZ : run < W.length)
    (hlast : ∃ init, W = init ++ [b]) : oT run W := by
  obtain ⟨tail, htail⟩ := hprefix
  have afi : tail ≠ [] := by
    intro hempty
    subst tail
    rw [htail] at QZ
    simp at QZ
  have agL : W.getLast? = some b := by
    obtain ⟨init, rfl⟩ := hlast
    simp
  have aen : tail.getLast? = some b := by
    calc
      tail.getLast? = (List.replicate run a ++ tail).getLast? :=
        (List.getLast?_append_of_ne_nil _ afi).symm
      _ = W.getLast? := congrArg List.getLast? htail.symm
      _ = some b := agL
  obtain ⟨middle, Zn⟩ := List.getLast?_eq_some_iff.mp aen
  exact ⟨middle, by rw [htail, Zn, List.append_assoc]⟩
private theorem RU
    (rows : Fin (t n r) → List (Fin 2)) (width : ℕ)
    (Nz : 2 < width)
    (QZ : ∀ i, (rows i).length = width)
    (agh : ∀ i, ∃ tail, rows i = (0 : Fin 2) :: 0 :: tail)
    (ahr : ∀ i, ∃ init, rows i = init ++ [(1 : Fin 2)]) :
    oT (2 * t n r) (aZ (transpose width rows)) := by
  apply Jq
  · obtain ⟨tail, htail⟩ := JH rows
      (Nat.le_of_lt Nz) agh
    refine ⟨aZ tail, ?_⟩
    rw [htail, pL]
    simp [aZ, oQ, a]
  · simp only [aZ, List.length_map, jw]
    exact Nat.mul_lt_mul_of_pos_right Nz (t_pos n r)
  · exact Kt rows (t_pos n r) (by omega)
      QZ ahr
theorem Rj (F E : Fin r → List (Fin n)) :
    oT (2 * t n r) (mD F E) := by
  simpa [mD] using RU (gN F E)
    (aW.tj F E) (Yc F E).1
    (qV F E) (NW F E)
    (wR F E)
theorem NZ (F E : Fin r → List (Fin n)) :
    oT (2 * t n r) (ko F E) := by
  simpa [ko] using RU (fq F E)
    (aW.oq F E) (Yc F E).2
    (qu F E) (ME F E)
    (vI F E)
def sK (i : Fin 4) : Fin 5 := Fin.castLE (by omega) i
@[simp] theorem stage₂F_housekeepingIndex (L : List Priority.A₂)
    (i : Fin 4) :
    stage₂F L (sK i) = iQ i := by
  fin_cases i <;> simp [stage₂F, iQ, sK] <;> decide
@[simp] theorem stage₂E_housekeepingIndex (M : List Priority.A₂)
    (i : Fin 4) :
    stage₂E M (sK i) = iO i := by
  fin_cases i <;> simp [stage₂E, iO, sK] <;> decide
theorem QW (L M : List Priority.A₂)
    {X Y : List Priority.A₂} (h : MW X Y) :
    dQ (stage₂System L M) X Y := by
  rcases h with ⟨l, s, i, rfl, rfl⟩
  exact ⟨l, s, iQ i, iO i,
    ⟨sK i, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
theorem firstEq_to_stage₂Eq (L M : List Priority.A₂)
    {X Y : List Priority.A₂} (h : Mc X Y) :
    cV (stage₂System L M) X Y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (QW L M hstep)
end Compression
end bZ
end Thue
end Undecidability
namespace Undecidability
namespace Thue
namespace bZ
namespace Compression
open Priority Priority.Bj aW
variable {n r : ℕ}
private theorem qB
    (u width : ℕ) (rows : Fin (2 ^ u) → List (Fin 2))
    (j : Fin (2 ^ u)) (z : Fin 2) (tail : List (Fin 2))
    (hlen : ∀ i, (rows i).length = width) :
    Mc
      (List.replicate u e ++
        aZ (dD width rows j z ++ expand u tail))
      (aZ (rows j ++ z :: tail) ++ List.replicate u e) := by
  have ahI : 2 ^ u ∣ (dD width rows j z).length := by
    refine ⟨width + 1, ?_⟩
    simpa [Nat.mul_comm] using yD rows j z
  have agZ : 2 ^ u ∣
      (dD width rows j z ++ expand u tail).length := by
    rw [List.length_append]
    exact Nat.dvd_add ahI (Xr u tail)
  have agj :
      thin u (dD width rows j z ++ expand u tail) =
        rows j ++ z :: tail := by
    rw [Dx u _ _ ahI,
      MO u width rows j z hlen, ads]
    simp
  have h := FK
    (List.replicate u e ++
      aZ (dD width rows j z ++ expand u tail))
  rw [BK u _ agZ, agj] at h
  exact h
private theorem Uz (right : List (Fin 2)) :
    ∃ z tail, right ++ [0] = z :: tail := by
  cases right with
  | nil => exact ⟨0, [], rfl⟩
  | cons z tail => exact ⟨z, tail ++ [0], rfl⟩
private theorem Yk (u : ℕ) (X Y : List (Fin 2)) :
    encode u (X ++ Y) = aZ X ++ encode u Y := by
  simp [encode, List.append_assoc]
private theorem Yb (F E : Fin r → List (Fin n))
    (j : Fin (t n r)) (left right : List (Fin 2)) :
    cV (stage₂System (mD F E) (ko F E))
      (encode (u n r) (left ++ gN F E j ++ right))
      (encode (u n r) (left ++ fq F E j ++ right)) := by
  obtain ⟨z, tail, hright⟩ := Uz right
  let Wv := dD
    (aW.tj F E) (gN F E) j z ++
      expand (u n r) tail
  let Sh := dD
    (aW.oq F E) (fq F E) j z ++
      expand (u n r) tail
  have Uj : aZ [] = [] := rfl
  have hleft : Mc
      (List.replicate (u n r) e ++ aZ Wv)
      (encode (u n r) (gN F E j ++ right)) := by
    have h := qB
      (u n r) (aW.tj F E)
      (gN F E) j z tail (qV F E)
    have hrow : gN F E j ++ z :: tail =
        (gN F E j ++ right) ++ [0] := by
      rw [← hright]
      simp
    rw [hrow] at h
    convert h using 1 <;>
      (simp [Wv, encode, pL, oQ, a,
        Uj, List.append_assoc]; try rfl)
  have Zo : Mc
      (List.replicate (u n r) e ++ aZ Sh)
      (encode (u n r) (fq F E j ++ right)) := by
    have h := qB
      (u n r) (aW.oq F E)
      (fq F E) j z tail (qu F E)
    have hrow : fq F E j ++ z :: tail =
        (fq F E j ++ right) ++ [0] := by
      rw [← hright]
      simp
    rw [hrow] at h
    convert h using 1 <;>
      (simp [Sh, encode, pL, oQ, a,
        Uj, List.append_assoc]; try rfl)
  have ahv : cV (stage₂System (mD F E) (ko F E))
      (List.replicate (u n r) e ++ aZ Wv)
      (List.replicate (u n r) e ++ aZ Sh) := by
    apply Relation.ReflTransGen.single
    refine ⟨List.replicate (u n r) e ++
        aZ (List.replicate (t n r - 1 - j.val) 0),
      aZ (List.replicate j.val 0 ++ [z] ++ expand (u n r) tail),
      mD F E, ko F E, ⟨4, by simp [stage₂F, stage₂E]⟩, ?_⟩
    left
    constructor <;>
      simp [Wv, Sh, dD,
        mD, ko, pL, List.append_assoc]
  have hinner : cV (stage₂System (mD F E) (ko F E))
      (encode (u n r) (gN F E j ++ right))
      (encode (u n r) (fq F E j ++ right)) :=
    (uL (firstEq_to_stage₂Eq _ _ hleft)).trans
      (ahv.trans (firstEq_to_stage₂Eq _ _ Zo))
  simpa [Yk, List.append_assoc] using
    nF (aZ left) [] hinner
theorem ZM (F E : Fin r → List (Fin n))
    {X Y : List (Fin 2)} (h : cV (kD F E) X Y) :
    cV (stage₂System (mD F E) (ko F E))
      (encode (u n r) X) (encode (u n r) Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨left, right, x, y, ⟨j, hrow⟩, nC⟩
      injection hrow with hx hy
      subst x
      subst y
      rcases nC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans (Yb F E j left right)
      · exact ih.trans (uL (Yb F E j left right))
end Compression
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Priority
namespace JM
open Bj
def Fk (x : A₂) : Fin 2 :=
  if x = a then 0 else 1
theorem zU {x : A₂} (hx : x ≠ e) :
    oQ (Fk x) = x := by
  fin_cases x
  · rfl
  · rfl
  · exact (hx rfl).elim
theorem Yo (x : Fin 2) : Fk (oQ x) = x := by
  fin_cases x <;> simp [Fk, oQ, a]
theorem ZG (W : List A₂) (B : List (Fin 2)) (v : ℕ)
    (hcount : cQ W = v)
    (rO : oW W = aZ B ++ List.replicate (v + 1) e) :
    ∃ C : List (Fin 2),
      W = aZ C ++ List.replicate v e ∧
      2 ∣ C.length ∧ gT C = B := by
  induction W using List.twoStepInduction generalizing B v with
  | nil =>
      simp [oW, cQ] at hcount rO
      subst v
      have hB : B = [] := by
        cases B with
        | nil => rfl
        | cons x B =>
            fin_cases x <;> simp [aZ, oQ, e] at rO
      subst B
      exact ⟨[], by simp [aZ], by simp, rfl⟩
  | singleton x =>
      have hB : B = [] := by
        cases B with
        | nil => rfl
        | cons z B =>
            have hz := congrArg List.head? rO
            fin_cases z <;> simp [oW, aZ, oQ, e] at hz
      subst B
      fin_cases x
      · have hv : v = 0 := by simpa [cQ, e] using hcount.symm
        rw [hv] at rO
        simp [oW, aZ, e] at rO
      · have hv : v = 0 := by simpa [cQ, e] using hcount.symm
        rw [hv] at rO
        simp [oW, aZ, e] at rO
      · have hv : v = 1 := by simpa [cQ, e] using hcount.symm
        refine ⟨[], ?_, by simp, rfl⟩
        rw [hv]
        simp [aZ, e]
  | cons_cons x y W ih _ =>
      by_cases hxy : x ≠ e ∧ y ≠ e
      · let xb : Fin 2 := Fk x
        let yb : Fin 2 := Fk y
        have hx : oQ xb = x := zU hxy.1
        have hy : oQ yb = y := zU hxy.2
        have afQ : cQ W = v := by
          simpa [cQ, hxy.1, hxy.2] using hcount
        rw [oW, if_pos hxy] at rO
        cases B with
        | nil =>
            have : y = e := by
              simpa [aZ, List.replicate_succ, e] using
                congrArg List.head? rO
            exact (hxy.2 this).elim
        | cons z B =>
            have hz : oQ z = y := by
              simpa [aZ] using (congrArg List.head? rO).symm
            have htail :
                oW W = aZ B ++ List.replicate (v + 1) e := by
              simpa [aZ, hz] using rO
            obtain ⟨C, hW, heven, rG⟩ := ih B v afQ htail
            have hzy : z = yb := by
              apply ND
              rw [hz, hy]
            subst z
            refine ⟨xb :: yb :: C, ?_, ?_, ?_⟩
            · simp only [Rm, List.cons_append]
              rw [hx, hy, hW]
            · obtain ⟨k, hk⟩ := heven
              refine ⟨k + 1, ?_⟩
              simp [hk, Nat.mul_add]
            · simp [gT, rG]
      · rw [oW, if_neg hxy] at rO
        have hB : B = [] := by
          cases B with
          | nil => rfl
          | cons z B =>
              have : e = oQ z := by
                simpa [aZ] using congrArg List.head? rO
              fin_cases z <;> simp [oQ, e] at this
        subst B
        have hW : x :: y :: W = List.replicate v e := by
          simpa using List.cons.inj rO |>.2
        exact ⟨[], by simpa [aZ] using hW, by simp, rfl⟩
def process : List A₂ → List (Fin 2) → List (Fin 2)
  | [], W => W
  | x :: l, W =>
      if x = e then gT (process l W)
      else Fk x :: process l W
def lH : List A₂ → List (Fin 2) → Prop
  | [], _ => True
  | x :: l, W =>
      lH l W ∧ (x = e → 2 ∣ (process l W).length)
@[simp] theorem Fn (l : List A₂) (W : List (Fin 2)) :
    process (e :: l) W = gT (process l W) := by
  simp [process]
theorem Dk (x : A₂) (l : List A₂) (W : List (Fin 2))
    (hx : x ≠ e) :
    process (x :: l) W = Fk x :: process l W := by
  simp [process, hx]
theorem qv (l : List A₂) (W : List (Fin 2)) :
    lH (e :: l) W ↔
      lH l W ∧ 2 ∣ (process l W).length := by
  simp [lH]
theorem Dl (x : A₂) (l : List A₂)
    (W : List (Fin 2)) (hx : x ≠ e) :
    lH (x :: l) W ↔ lH l W := by
  simp [lH, hx]
@[simp] theorem aaU (l : List A₂) :
    cQ (e :: l) = cQ l + 1 := by
  simp [cQ]
theorem aah (x : A₂) (l : List A₂) (hx : x ≠ e) :
    cQ (x :: l) = cQ l := by
  simp [cQ, hx]
theorem Qr (l : List A₂) (W : List (Fin 2))
    (hvalid : lH l W) :
    bC (l ++ aZ W) =
      aZ (process l W) ++ List.replicate (cQ l) e := by
  induction l with
  | nil =>
      simpa [process, bC] using mC W []
  | cons x l ih =>
      by_cases hx : x = e
      · subst x
        have hv := (qv l W).mp hvalid
        rw [List.cons_append, CH, ih hv.1]
        rw [FU (process l W) (cQ l) hv.2]
        simp [process, cQ, List.replicate_succ]
      · have hv := (Dl x l W hx).mp hvalid
        rw [List.cons_append]
        unfold bC
        rw [if_neg hx, ih hv]
        have ahe : oQ (Fk x) = x := zU hx
        simp [process, hx, cQ, ahe]
theorem DN (l : List A₂) (W B : List (Fin 2))
    (rO : bC (l ++ aZ W) =
      aZ B ++ List.replicate (cQ l) e) :
    lH l W ∧ process l W = B := by
  induction l generalizing B with
  | nil =>
      simp only [List.nil_append, aaF, List.replicate_zero,
        List.append_nil] at rO
      have hnormal : bC (aZ W) = aZ W := by
        simpa [bC] using mC W []
      rw [hnormal] at rO
      have hBW : W = B := zj rO
      exact ⟨trivial, hBW⟩
  | cons x l ih =>
      by_cases hx : x = e
      · subst x
        have hcount : cQ (bC (l ++ aZ W)) = cQ l := by
          rw [LL]
          simp
        have hpush : oW (bC (l ++ aZ W)) =
            aZ B ++ List.replicate (cQ l + 1) e := by
          simpa [cQ, List.replicate_succ] using rO
        obtain ⟨C, htail, heven, rG⟩ :=
          ZG (bC (l ++ aZ W)) B
            (cQ l) hcount hpush
        obtain ⟨hvalid, Fj⟩ := ih C htail
        constructor
        · exact (qv l W).mpr ⟨hvalid, by
            simpa [Fj] using heven⟩
        · rw [Fn, Fj, rG]
      · have abm :
            x :: bC (l ++ aZ W) =
              aZ B ++ List.replicate (cQ l) e := by
          simpa [bC, hx, cQ] using rO
        cases B with
        | nil =>
            cases hcount : cQ l with
            | zero => simp [hcount, aZ] at abm
            | succ v =>
                have hxe : x = e := by
                  simpa [hcount, List.replicate_succ, aZ, e] using
                    congrArg List.head? abm
                exact (hx hxe).elim
        | cons z B =>
            have hxz : x = oQ z := by
              simpa [aZ] using congrArg List.head? abm
            have htail : bC (l ++ aZ W) =
                aZ B ++ List.replicate (cQ l) e := by
              simpa [aZ, hxz] using abm
            obtain ⟨hvalid, Fj⟩ := ih B htail
            constructor
            · exact (Dl x l W hx).mpr hvalid
            · rw [Dk x l W hx, Fj, hxz,
                Yo]
theorem Eh (l : List A₂)
    (W₁ W₂ : List (Fin 2)) (k : ℕ)
    (hlen : W₂.length = W₁.length + k * 2 ^ cQ l) :
    (lH l W₁ ↔ lH l W₂) ∧
      (process l W₂).length = (process l W₁).length + k := by
  induction l generalizing W₁ W₂ k with
  | nil =>
      constructor
      · simp [lH]
      · simpa [process] using hlen
  | cons x l ih =>
      by_cases hx : x = e
      · subst x
        have hlen' : W₂.length =
            W₁.length + (2 * k) * 2 ^ cQ l := by
          rw [show cQ (e :: l) = cQ l + 1 by simp [cQ],
            pow_succ] at hlen
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hlen
        obtain ⟨hvalid, hout⟩ := ih W₁ W₂ (2 * k) hlen'
        constructor
        · rw [qv, qv, hvalid]
          constructor
          · rintro ⟨agd, m, hm⟩
            refine ⟨agd, m + k, ?_⟩
            rw [hout, hm]
            omega
          · rintro ⟨agd, m, hm⟩
            have hle : 2 * k ≤ (process l W₂).length := by
              rw [hout]
              omega
            refine ⟨agd, m - k, ?_⟩
            rw [hout] at hm
            omega
        · rw [Fn, Fn,
            GK, GK, hout]
          omega
      · have hrec := ih W₁ W₂ k (by
            simpa [cQ, hx] using hlen)
        constructor
        · simpa [lH, hx] using hrec.1
        · rw [Dk x l W₂ hx,
            Dk x l W₁ hx]
          simp only [List.length_cons]
          omega
theorem aaz (l : List A₂) :
    ∃ P : List (Fin 2), ∃ j : Fin (2 ^ cQ l), ∀ W,
      process l W = P ++ gY (cQ l) j W := by
  induction l with
  | nil =>
      refine ⟨[], ⟨0, by simp⟩, ?_⟩
      intro W
      simp [process, gY, thin]
  | cons x l ih =>
      obtain ⟨P, j, Fj⟩ := ih
      by_cases hx : x = e
      · subst x
        rw [aaU]
        obtain ⟨P', j', agg⟩ :=
          GO (cQ l) P j
        refine ⟨P', j', ?_⟩
        intro W
        rw [Fn, Fj]
        exact agg W
      · rw [aah x l hx]
        refine ⟨Fk x :: P, j, ?_⟩
        intro W
        rw [Dk x l W hx, Fj]
        rfl
theorem MH (l : List A₂) (p q : ℕ)
    (ju iG : Fin (2 ^ cQ l) → List (Fin 2))
    (R : List (Fin 2))
    (hp : ∀ i, (ju i).length = p)
    (hq : ∀ i, (iG i).length = q) :
    ∃ P : List (Fin 2), ∃ j : Fin (2 ^ cQ l), ∃ S : List (Fin 2),
      process l (transpose p ju ++ R) =
          P ++ ju j ++ S ∧
        process l (transpose q iG ++ R) =
          P ++ iG j ++ S := by
  obtain ⟨P, j, Fj⟩ := aaz l
  refine ⟨P, j, gY (cQ l) j R, ?_, ?_⟩
  · rw [Fj, uY _ p ju j R hp]
    simp only [List.append_assoc]
  · rw [Fj, uY _ q iG j R hq]
    simp only [List.append_assoc]
theorem GI (l : List A₂) (p q : ℕ)
    (ju : Fin (2 ^ cQ l) → List (Fin 2))
    (iG : Fin (2 ^ cQ l) → List (Fin 2))
    (R : List (Fin 2)) :
    lH l (transpose p ju ++ R) ↔
      lH l (transpose q iG ++ R) := by
  by_cases hpq : p ≤ q
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    apply (Eh l
      (transpose p ju ++ R)
      (transpose (p + d) iG ++ R) d ?_).1
    simp [jw, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
  · have hqp : q ≤ p := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    exact (Eh l
      (transpose q iG ++ R)
      (transpose (q + d) ju ++ R) d (by
        simp [jw, Nat.add_mul, Nat.add_assoc,
          Nat.add_comm])).1.symm
theorem DJ {W : List A₂}
    (hW : cQ W = 0) :
    ∃ B : List (Fin 2), W = aZ B := by
  induction W with
  | nil => exact ⟨[], rfl⟩
  | cons x W ih =>
      have hx : x ≠ e := by
        intro hx
        subst x
        simp [cQ] at hW
      have ht : cQ W = 0 := by
        simpa [cQ, hx] using hW
      obtain ⟨B, rfl⟩ := ih ht
      refine ⟨Fk x :: B, ?_⟩
      simp [zU hx]
theorem Ln
    {P L S B : List (Fin 2)}
    (afc : ∃ init, L = init ++ [(1 : Fin 2)])
    (zK : P ++ L ++ S = B ++ [(0 : Fin 2)]) :
    ∃ S₀ : List (Fin 2),
      S = S₀ ++ [(0 : Fin 2)] ∧ B = P ++ L ++ S₀ := by
  have hS : S ≠ [] := by
    intro hnil
    subst S
    obtain ⟨init, rfl⟩ := afc
    have hlast := congrArg List.getLast? zK
    simp at hlast
  have agK : S.getLast? = some (0 : Fin 2) := by
    calc
      S.getLast? = (P ++ L ++ S).getLast? :=
        (List.getLast?_append_of_ne_nil (P ++ L) hS).symm
      _ = (B ++ [(0 : Fin 2)]).getLast? := congrArg List.getLast? zK
      _ = some 0 := by simp
  obtain ⟨S₀, hS₀⟩ := List.getLast?_eq_some_iff.mp agK
  refine ⟨S₀, hS₀, ?_⟩
  have hcancel : (P ++ L ++ S₀) ++ [(0 : Fin 2)] =
      B ++ [(0 : Fin 2)] := by
    simpa [hS₀, List.append_assoc] using zK
  exact (List.append_cancel_right hcancel).symm
theorem Pk (u p q : ℕ)
    (ju iG : Fin (2 ^ u) → List (Fin 2))
    (hp : ∀ i, (ju i).length = p)
    (hq : ∀ i, (iG i).length = q)
    (abp : ∀ i, ∃ init, ju i = init ++ [(1 : Fin 2)])
    (_hrightEnd : ∀ i, ∃ init, iG i = init ++ [(1 : Fin 2)])
    {l r : List A₂} {B : List (Fin 2)}
    (hl : cQ l = u) (hr : cQ r = 0)
    (rO : bC
      (l ++ aZ (transpose p ju) ++ r) = encode u B) :
    ∃ j : Fin (2 ^ u), ∃ left right : List (Fin 2),
      B = left ++ ju j ++ right ∧
        bC (l ++ aZ (transpose q iG) ++ r) =
          encode u (left ++ iG j ++ right) := by
  subst u
  obtain ⟨R, hr⟩ := DJ hr
  subst r
  have afP :
      bC
          (l ++ aZ (transpose p ju ++ R)) =
        aZ (B ++ [(0 : Fin 2)]) ++
          List.replicate (cQ l) e := by
    simpa [encode, aZ, oQ, a, List.append_assoc] using rO
  obtain ⟨adS, acv⟩ :=
    DN l
      (transpose p ju ++ R) (B ++ [(0 : Fin 2)]) afP
  obtain ⟨P, j, S, hleft, hright⟩ :=
    MH l p q ju iG R hp hq
  have zK : P ++ ju j ++ S = B ++ [(0 : Fin 2)] :=
    hleft.symm.trans acv
  obtain ⟨S₀, hS₀, hB⟩ :=
    Ln (abp j) zK
  have ado :
      lH l (transpose q iG ++ R) :=
    (GI l p q ju iG R).mp adS
  have XV := Qr l
    (transpose q iG ++ R) ado
  refine ⟨j, P, S₀, hB, ?_⟩
  rw [hright, hS₀] at XV
  simpa [encode, aZ, oQ, a, List.append_assoc] using XV
end JM
end Priority
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
namespace bZ
namespace Compression
open jD Binary Priority aW
variable {n r : ℕ}
theorem MG (u₀ : ℕ) :
    Function.Injective (Priority.encode u₀) := by
  intro X Y h
  have afZ : aZ X ++ [Priority.a] = aZ Y ++ [Priority.a] :=
    List.append_left_injective (List.replicate u₀ Priority.e)
      (by simpa [Priority.encode, List.append_assoc] using h)
  exact zj
    (List.append_left_injective [Priority.a] afZ)
theorem Ob (F E : Fin r → List (Fin n))
    (X Y : List (Fin n)) :
    cV (cP F E) X Y ↔
      cV (kD F E)
        ((aW.embedding F E).encode X)
        ((aW.embedding F E).encode Y) := by
  rw [Bk]
  exact (aW.embedding F E).oM X Y
private theorem DZ
    {u₀ run : ℕ} {L W left right : List Priority.A₂}
    (hshape : oT run L)
    (Wn : kH u₀ run)
    (hnormal : SD (bC W))
    (hcount : cQ W = u₀)
    (zK : W = left ++ L ++ right)
    (hL : cQ L = 0) :
    cQ left = u₀ ∧ cQ right = 0 := by
  obtain ⟨middle, hshape⟩ := hshape
  have afg : SD (bC
      (left ++ List.replicate run Priority.a ++ (middle ++ [Priority.b] ++ right))) := by
    simpa only [zK, hshape, List.append_assoc] using hnormal
  have hleft : u₀ ≤ cQ left := Wn left _ afg
  have hsum : cQ left + cQ right = u₀ := by
    calc
      cQ left + cQ right = cQ W := by
        rw [zK, Je, Je, hL]
        omega
      _ = u₀ := hcount
  omega
def jz : Prop :=
  ∀ (u₀ p q : ℕ)
    (ju iG : Fin (2 ^ u₀) → List (Fin 2))
    (_hp : ∀ i, (ju i).length = p)
    (_hq : ∀ i, (iG i).length = q)
    (_hleftEnd : ∀ i, ∃ init, ju i = init ++ [(1 : Fin 2)])
    (_hrightEnd : ∀ i, ∃ init, iG i = init ++ [(1 : Fin 2)])
    {left right : List Priority.A₂} {B : List (Fin 2)},
    cQ left = u₀ →
    cQ right = 0 →
    bC
        (left ++ aZ (transpose p ju) ++ right) =
      encode u₀ B →
    ∃ j before after,
      B = before ++ ju j ++ after ∧
      bC
          (left ++ aZ (transpose q iG) ++ right) =
        encode u₀ (before ++ iG j ++ after)
private theorem oB
    (left right : List Priority.A₂) (i : Fin 4)
    {W W' N : List Priority.A₂}
    (nC :
      (W = left ++ iQ i ++ right ∧
        W' = left ++ iO i ++ right) ∨
      (W = left ++ iO i ++ right ∧
        W' = left ++ iQ i ++ right))
    (hnormal : bC W = N) :
    bC W' = N := by
  rcases nC with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
  · calc
      bC W' =
          bC (left ++ iO i ++ right) :=
        congrArg bC hW'
      _ = bC (left ++ iQ i ++ right) :=
        (Bp left right i).symm
      _ = bC W := congrArg bC hW.symm
      _ = N := hnormal
  · calc
      bC W' =
          bC (left ++ iQ i ++ right) :=
        congrArg bC hW'
      _ = bC (left ++ iO i ++ right) :=
        Bp left right i
      _ = bC W := congrArg bC hW.symm
      _ = N := hnormal
private theorem QJ (F E : Fin r → List (Fin n))
    (j : Fin (t n r)) (before after : List (Fin 2)) :
    dQ (kD F E)
      (before ++ gN F E j ++ after)
      (before ++ fq F E j ++ after) :=
  ⟨before, after, gN F E j, fq F E j,
    ⟨j, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
private theorem UC
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X : List (Fin n))
    (B : List (Fin 2))
    {W W' left right : List Priority.A₂}
    (hreachable : cV (kD F E)
      ((aW.embedding F E).encode X) B)
    (hnormal : bC W = encode (u n r) B)
    (hno : SD (bC W))
    (hcount : cQ W = u n r)
    (hW : W = left ++ mD F E ++ right)
    (hW' : W' = left ++ ko F E ++ right) :
    ∃ B',
      cV (kD F E)
        ((aW.embedding F E).encode X) B' ∧
      bC W' = encode (u n r) B' := by
  have Wn : kH (u n r) (2 * t n r) := by
    simpa [t, u, xB] using
      oY (u n r)
  obtain ⟨hleft, hright⟩ := DZ
    (Rj F E) Wn hno hcount hW (Zu F E)
  have rO :
      bC
          (left ++ aZ (transpose (aW.tj F E)
            (gN F E)) ++ right) =
        encode (u n r) B := by
    rw [← mD, ← hW]
    exact hnormal
  obtain ⟨j, before, after, hB, hnew⟩ :=
    rG (u n r)
      (aW.tj F E) (aW.oq F E)
      (gN F E) (fq F E)
      (qV F E) (qu F E)
      (wR F E) (vI F E)
      hleft hright rO
  let B' := before ++ fq F E j ++ after
  have Vd : dQ (kD F E) B B' := by
    rw [hB]
    exact QJ F E j before after
  refine ⟨B', hreachable.tail Vd, ?_⟩
  rw [hW']
  exact hnew
private theorem UE
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X : List (Fin n))
    (B : List (Fin 2))
    {W W' left right : List Priority.A₂}
    (hreachable : cV (kD F E)
      ((aW.embedding F E).encode X) B)
    (hnormal : bC W = encode (u n r) B)
    (hno : SD (bC W))
    (hcount : cQ W = u n r)
    (hW : W = left ++ ko F E ++ right)
    (hW' : W' = left ++ mD F E ++ right) :
    ∃ B',
      cV (kD F E)
        ((aW.embedding F E).encode X) B' ∧
      bC W' = encode (u n r) B' := by
  have Wn : kH (u n r) (2 * t n r) := by
    simpa [t, u, xB] using
      oY (u n r)
  obtain ⟨hleft, hright⟩ := DZ
    (NZ F E) Wn hno hcount hW (Yv F E)
  have rO :
      bC
          (left ++ aZ (transpose (aW.oq F E)
            (fq F E)) ++ right) =
        encode (u n r) B := by
    rw [← ko, ← hW]
    exact hnormal
  obtain ⟨j, before, after, hB, hnew⟩ :=
    rG (u n r)
      (aW.oq F E) (aW.tj F E)
      (fq F E) (gN F E)
      (qu F E) (qV F E)
      (vI F E) (wR F E)
      hleft hright rO
  let B' := before ++ gN F E j ++ after
  have Vd : dQ (kD F E) B B' := by
    rw [hB]
    exact WZ (QJ F E j before after)
  refine ⟨B', hreachable.tail Vd, ?_⟩
  rw [hW']
  exact hnew
private theorem Mj
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X : List (Fin n))
    {W W' : List Priority.A₂}
    (Mv : ∃ B,
      cV (kD F E)
          ((aW.embedding F E).encode X) B ∧
        bC W = encode (u n r) B)
    (hstep : dQ
      (stage₂System (mD F E) (ko F E)) W W') :
    ∃ B,
      cV (kD F E)
          ((aW.embedding F E).encode X) B ∧
        bC W' = encode (u n r) B := by
  obtain ⟨B, hreachable, hnormal⟩ := Mv
  have hno : SD (bC W) := by
    rw [hnormal]
    exact zO F E X hreachable
  have hcount : cQ W = u n r := by
    have h := congrArg cQ hnormal
    simpa only [LL, Wf] using h
  rcases hstep with ⟨left, right, x, y, ⟨i, hi⟩, nC⟩
  injection hi with hx hy
  subst x
  subst y
  fin_cases i
  · refine ⟨B, hreachable, oB left right 0 ?_ hnormal⟩
    change
      (W = left ++ iQ 0 ++ right ∧
        W' = left ++ iO 0 ++ right) ∨
      (W = left ++ iO 0 ++ right ∧
        W' = left ++ iQ 0 ++ right) at nC
    exact nC
  · refine ⟨B, hreachable, oB left right 1 ?_ hnormal⟩
    change
      (W = left ++ iQ 1 ++ right ∧
        W' = left ++ iO 1 ++ right) ∨
      (W = left ++ iO 1 ++ right ∧
        W' = left ++ iQ 1 ++ right) at nC
    exact nC
  · refine ⟨B, hreachable, oB left right 2 ?_ hnormal⟩
    change
      (W = left ++ iQ 2 ++ right ∧
        W' = left ++ iO 2 ++ right) ∨
      (W = left ++ iO 2 ++ right ∧
        W' = left ++ iQ 2 ++ right) at nC
    exact nC
  · refine ⟨B, hreachable, oB left right 3 ?_ hnormal⟩
    change
      (W = left ++ iQ 3 ++ right ∧
        W' = left ++ iO 3 ++ right) ∨
      (W = left ++ iO 3 ++ right ∧
        W' = left ++ iQ 3 ++ right) at nC
    exact nC
  · simp only [stage₂F, stage₂E] at nC
    rcases nC with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
    · exact UC rG F E X B hreachable hnormal hno
        hcount hW hW'
    · exact UE rG F E X B hreachable hnormal hno
        hcount hW hW'
theorem tK
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X : List (Fin n))
    {W : List Priority.A₂}
    (h : cV (stage₂System (mD F E) (ko F E))
      (jU F E X) W) :
    ∃ B,
      cV (kD F E)
          ((aW.embedding F E).encode X) B ∧
        bC W = encode (u n r) B := by
  induction h with
  | refl =>
      exact ⟨(aW.embedding F E).encode X,
        Relation.ReflTransGen.refl,
        by simp [jU]⟩
  | tail _ hstep ih =>
      exact Mj rG F E X ih hstep
theorem Jw
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X : List (Fin n)) :
    vE (mD F E) (ko F E)
      (jU F E X) := by
  intro W hW
  obtain ⟨B, Xw, hnormal⟩ :=
    tK rG F E X hW
  rw [hnormal]
  exact zO F E X Xw
theorem Dj
    (rG : jz)
    (F E : Fin r → List (Fin n)) (X Y : List (Fin n)) :
    cV (cP F E) X Y ↔
      cV (stage₂System (mD F E) (ko F E))
        (jU F E X) (jU F E Y) := by
  constructor
  · intro hXY
    have Xw := (Ob F E X Y).mp hXY
    simpa [jU] using ZM F E Xw
  · intro hXY
    obtain ⟨B, Xw, hnormal⟩ :=
      tK rG F E X hXY
    have Sd :
        encode (u n r) ((aW.embedding F E).encode Y) =
          encode (u n r) B := by
      simpa [jU] using hnormal
    have hB : (aW.embedding F E).encode Y = B :=
      MG (u n r) Sd
    rw [← hB] at Xw
    exact (Ob F E X Y).mpr Xw
theorem Jv
    (rG : jz)
    (F E : Fin r → List (Fin n)) : Md F E where
  Rj := Rj F E
  NZ := NZ F E
  oM := Dj rG F E
  Uq := Jw rG F E
theorem DH
    (rG : jz) : vT := by
  apply yJ
  intro n r _hn _hr F E
  exact Jv rG F E
theorem QO : jz := by
  intro u p q ju iG hp hq abp aey
    left right B hleft hright rO
  exact Priority.JM.Pk
    u p q ju iG hp hq abp aey
      hleft hright rO
theorem VY : vT :=
  DH QO
end Compression
end bZ
end Thue
end Undecidability
end
section
namespace Undecidability
namespace Thue
theorem CX :
    bZ.uO := by
  obtain ⟨seed⟩ := Ly.Jg
  exact bZ.qP
    bZ.Compression.VY seed
end Thue
end Undecidability
namespace Undecidability
namespace Thue
def jZ (a : Fin 2) : List (Fin 2) :=
  if a = 0 then
    [(0 : Fin 2), 1, 1, 0]
  else
    [(0 : Fin 2), 1, 1, 1, 0]
def eta (w : List (Fin 2)) : List (Fin 2) :=
  w.flatMap jZ
def OC (U₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  fun i => eta (qC U₃ i)
def Oz (V₃ : List (Fin 2)) : Fin 3 → List (Fin 2) :=
  fun i => eta (oN V₃ i)
def lQ
    (F E : Fin 3 → List (Fin 2)) : gI (Fin 2) :=
  Set.range fun i => (F i, E i)
def wY (U₃ V₃ : List (Fin 2)) : gI (Fin 2) :=
  lQ (OC U₃) (Oz V₃)
def wD (w : List (Fin 2)) : Prop :=
  (0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w
theorem JT {w : List (Fin 2)} (h : wD w) :
    w ≠ [] := by
  intro hw
  subst w
  simp [wD] at h
def bD {G : Type*} [Group G]
    (s₁ s₂ : G) (w : List (Fin 2)) : G :=
  (w.map fun i => if i = 0 then s₁ else s₂).prod
structure aF where
  F : Fin 3 → List (Fin 2)
  E : Fin 3 → List (Fin 2)
  P : List (Fin 2)
  F_nonempty : ∀ i, F i ≠ []
  MU : ∀ i, E i ≠ []
  aeb : ∀ i, wD (F i)
  aea : ∀ i, wD (E i)
  aec : wD P
  undecidable :
    ¬ ComputablePred fun Q : List (Fin 2) =>
      cV (lQ F E) Q P
  kill :
    ∀ {G : Type} [Group G] (s₁ s₂ : G),
      s₂ = s₁⁻¹ →
      bD s₁ s₂ (F 1) = bD s₁ s₂ (E 1) →
      s₁ = 1 ∧ s₂ = 1
theorem aak : Computable eta :=
  (Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite jZ).comp₂ Primrec₂.right)).to_comp
@[simp]
theorem YM (a : Fin 2) (w : List (Fin 2)) :
    eta (a :: w) = jZ a ++ eta w := by
  simp [eta]
private theorem Xp
    (a : Fin 2) (l bs tail w : List (Fin 2))
    (hc : jZ a = l ++ bs)
    (heq : [(0 : Fin 2), 1, 1] ++ tail = bs ++ eta w) :
    l = [] ∨ bs = [] := by
  fin_cases a
  · rcases l with _ | ⟨x, l⟩
    · simp
    · rcases l with _ | ⟨y, l⟩
      · simp [jZ] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp at heq
      · rcases l with _ | ⟨z, l⟩
        · simp [jZ] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          simp at heq
        · rcases l with _ | ⟨q, l⟩
          · simp [jZ] at hc
            rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            cases w with
            | nil => simp [eta] at heq
            | cons b w => fin_cases b <;> simp [eta, jZ] at heq
          · rcases l with _ | ⟨p, l⟩
            · simp [jZ] at hc
              exact Or.inr hc.2.2.2.2
            · simp [jZ] at hc
  · rcases l with _ | ⟨x, l⟩
    · simp
    · rcases l with _ | ⟨y, l⟩
      · simp [jZ] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp at heq
      · rcases l with _ | ⟨z, l⟩
        · simp [jZ] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          simp at heq
        · rcases l with _ | ⟨q, l⟩
          · simp [jZ] at hc
            rcases hc with ⟨rfl, rfl, rfl, rfl⟩
            simp at heq
          · rcases l with _ | ⟨p, l⟩
            · simp [jZ] at hc
              rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩
              cases w with
              | nil => simp [eta] at heq
              | cons b w => fin_cases b <;> simp [eta, jZ] at heq
            · rcases l with _ | ⟨r, l⟩
              · simp [jZ] at hc
                exact Or.inr hc.2.2.2.2.2
              · simp [jZ] at hc
private theorem UL {W l tail : List (Fin 2)}
    (h : eta W = l ++ [(0 : Fin 2), 1, 1] ++ tail) :
    ∃ L R, W = L ++ R ∧ l = eta L := by
  induction W generalizing l tail with
  | nil => simp [eta] at h
  | cons a W ih =>
      rw [YM] at h
      have h' : jZ a ++ eta W =
          l ++ ([(0 : Fin 2), 1, 1] ++ tail) := by
        simpa only [List.append_assoc] using h
      rcases List.append_eq_append_iff.mp h' with
        ⟨as, hl, hs⟩ | ⟨bs, hc, ht⟩
      · obtain ⟨L, R, hW, has⟩ := ih (by
          simpa only [List.append_assoc] using hs)
        refine ⟨a :: L, R, ?_, ?_⟩
        · simp [hW]
        · simp [hl, has]
      · have afU : l = [] ∨ bs = [] :=
          Xp a l bs tail W hc ht
        rcases afU with rfl | rfl
        · exact ⟨[], a :: W, by simp, by simp [eta]⟩
        · exact ⟨[a], W, by simp, by simpa [eta] using hc.symm⟩
private theorem aaG {X W r : List (Fin 2)}
    (h : eta W = eta X ++ r) :
    ∃ R, W = X ++ R ∧ r = eta R := by
  induction X generalizing W r with
  | nil => exact ⟨W, by simp, by simpa [eta] using h.symm⟩
  | cons a X ih =>
      cases W with
      | nil =>
          fin_cases a <;> simp [eta, jZ] at h
      | cons b W =>
          rw [YM, YM, List.append_assoc] at h
          fin_cases a <;> fin_cases b <;> simp [jZ] at h
          · obtain ⟨R, hW, hr⟩ := ih h
            exact ⟨R, by simp [hW], hr⟩
          · obtain ⟨R, hW, hr⟩ := ih h
            exact ⟨R, by simp [hW], hr⟩
private theorem TY {W X l r : List (Fin 2)} (hX : X ≠ [])
    (h : eta W = l ++ eta X ++ r) :
    ∃ L R, W = L ++ X ++ R ∧ l = eta L ∧ r = eta R := by
  cases X with
  | nil => contradiction
  | cons a X =>
      rw [YM, ← List.append_assoc] at h
      have hm : eta W = l ++ [(0 : Fin 2), 1, 1] ++
          ((jZ a).drop 3 ++ eta X ++ r) := by
        fin_cases a <;> simpa [jZ, List.drop] using h
      obtain ⟨L, W', hW, hl⟩ := UL hm
      subst W
      rw [hl] at h
      have hp : eta W' = eta (a :: X) ++ r := by
        simpa only [eta, List.flatMap_cons, List.flatMap_append,
          List.append_assoc, List.append_cancel_left_eq] using h
      obtain ⟨R, hW', hr⟩ := aaG hp
      exact ⟨L, R, by simp [hW'], hl, hr⟩
private theorem aaY : Function.Injective eta := by
  intro X Y h
  obtain ⟨R, hY, hR⟩ :=
    aaG (W := Y) (X := X) (r := []) (by simpa using h.symm)
  have : R = [] := by
    cases R with
    | nil => rfl
    | cons a R => fin_cases a <;> simp [eta, jZ] at hR
  subst R
  simpa using hY.symm
private theorem TV (U₃ : List (Fin 2)) (hU₃ : U₃ ≠ []) :
    ∀ i, qC U₃ i ≠ [] := by
  intro i
  fin_cases i <;> simp [qC, hU₃]
private theorem TU (V₃ : List (Fin 2)) (hV₃ : V₃ ≠ []) :
    ∀ i, oN V₃ i ≠ [] := by
  intro i
  fin_cases i <;> simp [oN, hV₃]
private theorem KX (U₃ V₃ : List (Fin 2))
    {X Y : List (Fin 2)} :
    dQ (kN U₃ V₃) X Y →
      dQ (wY U₃ V₃) (eta X) (eta Y) := by
  rintro ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  injection hxy with hx hy
  subst x
  subst y
  refine ⟨eta l, eta r, eta (qC U₃ i), eta (oN V₃ i), ?_, ?_⟩
  · exact ⟨i, rfl⟩
  · rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl ⟨by simpa [eta] using congrArg eta hX,
        by simpa [eta] using congrArg eta hY⟩
    · exact Or.inr ⟨by simpa [eta] using congrArg eta hX,
        by simpa [eta] using congrArg eta hY⟩
private theorem ZV (U₃ V₃ : List (Fin 2))
    (hU₃ : U₃ ≠ []) (hV₃ : V₃ ≠ []) {X W : List (Fin 2)}
    (h : dQ (wY U₃ V₃) (eta X) W) :
    ∃ Y, W = eta Y ∧ dQ (kN U₃ V₃) X Y := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, h⟩
  simp only [OC, Oz] at hxy
  injection hxy with hx hy
  subst x
  subst y
  rcases h with ⟨hX, hW⟩ | ⟨hX, hW⟩
  · obtain ⟨L, R, hX', hl, hr⟩ :=
      TY (TV U₃ hU₃ i) hX
    refine ⟨L ++ oN V₃ i ++ R, ?_, ?_⟩
    · calc
        W = l ++ eta (oN V₃ i) ++ r := hW
        _ = eta (L ++ oN V₃ i ++ R) := by simp [eta, hl, hr]
    · exact ⟨L, R, qC U₃ i, oN V₃ i, ⟨i, rfl⟩,
        Or.inl ⟨hX', rfl⟩⟩
  · obtain ⟨L, R, hX', hl, hr⟩ :=
      TY (TU V₃ hV₃ i) hX
    refine ⟨L ++ qC U₃ i ++ R, ?_, ?_⟩
    · calc
        W = l ++ eta (qC U₃ i) ++ r := hW
        _ = eta (L ++ qC U₃ i ++ R) := by simp [eta, hl, hr]
    · exact ⟨L, R, qC U₃ i, oN V₃ i, ⟨i, rfl⟩,
        Or.inr ⟨hX', rfl⟩⟩
private theorem abN (U₃ V₃ : List (Fin 2))
    (hU₃ : U₃ ≠ []) (hV₃ : V₃ ≠ []) {X W : List (Fin 2)}
    (h : cV (wY U₃ V₃) (eta X) W) :
    ∃ Y, W = eta Y ∧ cV (kN U₃ V₃) X Y := by
  induction h with
  | refl => exact ⟨X, rfl, Relation.ReflTransGen.refl⟩
  | tail hab hbc ih =>
      obtain ⟨Y, rfl, hXY⟩ := ih
      obtain ⟨Z, rfl, hYZ⟩ := ZV U₃ V₃ hU₃ hV₃ hbc
      exact ⟨Z, rfl, hXY.tail hYZ⟩
theorem synchronization (U₃ V₃ X Y : List (Fin 2))
    (hU₃ : U₃ ≠ []) (hV₃ : V₃ ≠ []) :
    cV (kN U₃ V₃) X Y ↔
      cV (wY U₃ V₃) (eta X) (eta Y) := by
  constructor
  · intro h
    exact h.lift eta (fun _ _ hstep => KX U₃ V₃ hstep)
  · intro h
    obtain ⟨Z, hYZ, hXZ⟩ := abN U₃ V₃ hU₃ hV₃ h
    have : Y = Z := aaY hYZ
    simpa [this] using hXZ
theorem uZ {w : List (Fin 2)} (hw : w ≠ []) :
    wD (eta w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      fin_cases a <;> simp [eta, jZ, wD]
theorem Mr
    (U₃ V₃ : List (Fin 2))
    {G : Type} [Group G] (s₁ s₂ : G)
    (hinv : s₂ = s₁⁻¹)
    (hrel :
      bD s₁ s₂ (OC U₃ 1) =
        bD s₁ s₂ (Oz V₃ 1)) :
    s₁ = 1 ∧ s₂ = 1 := by
  subst s₂
  simp [OC, Oz, qC, oN, eta, jZ,
    bD] at hrel
  exact ⟨hrel, by simp [hrel]⟩
theorem UG
    {U₃ V₃ P₀ : List (Fin 2)}
    (hU₃ : U₃ ≠ []) (hV₃ : V₃ ≠ [])
    (h : ¬ ComputablePred fun Q : List (Fin 2) =>
      cV (kN U₃ V₃) Q P₀) :
    ¬ ComputablePred fun Q : List (Fin 2) =>
      cV (wY U₃ V₃) Q (eta P₀) := by
  apply jF h
  exact ⟨eta, aak, fun Q =>
    synchronization U₃ V₃ Q P₀ hU₃ hV₃⟩
noncomputable def acg
    (U₃ V₃ P₀ : List (Fin 2))
    (hU₃ : U₃ ≠ []) (hV₃ : V₃ ≠ []) (hP₀ : P₀ ≠ [])
    (aha : ¬ ComputablePred fun Q : List (Fin 2) =>
      cV (kN U₃ V₃) Q P₀) :
    aF := by
  have afw := TV U₃ hU₃
  have afv := TU V₃ hV₃
  refine
    { F := OC U₃
      E := Oz V₃
      P := eta P₀
      F_nonempty := fun i =>
        JT (by
          simpa [OC] using uZ (afw i))
      MU := fun i =>
        JT (by
          simpa [Oz] using uZ (afv i))
      aeb := fun i => by
        simpa [OC] using uZ (afw i)
      aea := fun i => by
        simpa [Oz] using uZ (afv i)
      aec := uZ hP₀
      undecidable := by
        simpa [wY] using UG hU₃ hV₃ aha
      kill := fun s₁ s₂ hinv hrel =>
        Mr U₃ V₃ s₁ s₂ hinv hrel }
theorem SN : Nonempty aF := by
  obtain ⟨U₃, V₃, P₀, hU₃, hV₃, hP₀, aha⟩ :=
    CX
  exact ⟨acg U₃ V₃ P₀ hU₃ hV₃ hP₀ aha⟩
end Thue
end Undecidability
end
section
end
section
namespace Undecidability
namespace dG
private theorem vk {G : Type*} [Group G]
    (a b : G) :
    a⁻¹ * b⁻¹ * a * b = 1 ↔ a * b = b * a := by
  constructor
  · intro h
    have h' : a⁻¹ * b⁻¹ = (a * b)⁻¹ :=
      mul_eq_one_iff_eq_inv.mp (by simpa [mul_assoc] using h)
    have hi := congrArg Inv.inv h'
    simpa only [mul_inv_rev, inv_inv] using hi.symm
  · intro h
    rw [mul_assoc, mul_assoc, h]
    simp
private theorem dY {G : Type*} [Group G]
    {a b : G} (h : a⁻¹ * b⁻¹ * a * b = 1) :
    Commute a b :=
  (vk a b).mp h
private theorem wc {G : Type*} [Group G]
    {a b c : G} (h : a * b = b * c) (n : ℕ) :
    a ^ n * b = b * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, ← pow_succ']
private theorem JY {G : Type*} [Group G]
    (s₁ s₂ : G) (u v : List (Fin 2)) :
    Thue.bD s₁ s₂ (u ++ v) =
      Thue.bD s₁ s₂ u * Thue.bD s₁ s₂ v := by
  simp [Thue.bD]
private theorem Ij {G : Type*} [Group G]
    (s₁ s₂ c : G) (h₁ : Commute s₁ c) (h₂ : Commute s₂ c)
    (w : List (Fin 2)) :
    Commute (Thue.bD s₁ s₂ w) c := by
  induction w with
  | nil => simp [Thue.bD]
  | cons a w ih =>
      change Commute
        ((if a = 0 then s₁ else s₂) * Thue.bD s₁ s₂ w) c
      apply Commute.mul_left
      · by_cases ha : a = 0 <;> simp [ha, h₁, h₂]
      · exact ih
private theorem acU {G : Type*} [Group G]
    (d s₁ s₂ : G)
    (hd : ∀ s ∈ ({s₁, s₂} : Set G), d ^ 4 * s = s * d)
    (u : List (Fin 2)) (i : ℕ) :
    d ^ (i * 4 ^ u.length) * Thue.bD s₁ s₂ u =
      Thue.bD s₁ s₂ u * d ^ i := by
  induction u with
  | nil => simp [Thue.bD]
  | cons a u ih =>
      have hs : d ^ 4 * (if a = 0 then s₁ else s₂) =
          (if a = 0 then s₁ else s₂) * d := by
        by_cases ha : a = 0
        · simpa [ha] using hd s₁ (by simp)
        · simpa [ha] using hd s₂ (by simp)
      have hexp : i * 4 ^ (a :: u).length = 4 * (i * 4 ^ u.length) := by
        simp only [List.length_cons, pow_succ]
        ac_rfl
      calc
        d ^ (i * 4 ^ (a :: u).length) *
              Thue.bD s₁ s₂ (a :: u) =
            (d ^ 4) ^ (i * 4 ^ u.length) *
              ((if a = 0 then s₁ else s₂) *
                Thue.bD s₁ s₂ u) := by
          rw [hexp, pow_mul]
          rfl
        _ = ((d ^ 4) ^ (i * 4 ^ u.length) *
              (if a = 0 then s₁ else s₂)) *
                Thue.bD s₁ s₂ u := by rw [← mul_assoc]
        _ = ((if a = 0 then s₁ else s₂) *
              d ^ (i * 4 ^ u.length)) *
                Thue.bD s₁ s₂ u := by
          rw [wc hs]
        _ = (if a = 0 then s₁ else s₂) *
              (d ^ (i * 4 ^ u.length) *
                Thue.bD s₁ s₂ u) := by rw [mul_assoc]
        _ = (if a = 0 then s₁ else s₂) *
              (Thue.bD s₁ s₂ u * d ^ i) := by rw [ih]
        _ = Thue.bD s₁ s₂ (a :: u) * d ^ i := by
          simp only [Thue.bD, List.map_cons, List.prod_cons, mul_assoc]
private theorem acV {G : Type*} [Group G]
    (e s₁ s₂ : G)
    (he : ∀ s ∈ ({s₁, s₂} : Set G), e * s = s * e ^ 4)
    (u : List (Fin 2)) (i : ℕ) :
    e ^ i * Thue.bD s₁ s₂ u =
      Thue.bD s₁ s₂ u * e ^ (i * 4 ^ u.length) := by
  induction u generalizing i with
  | nil => simp [Thue.bD]
  | cons a u ih =>
      have hs : e * (if a = 0 then s₁ else s₂) =
          (if a = 0 then s₁ else s₂) * e ^ 4 := by
        by_cases ha : a = 0
        · simpa [ha] using he s₁ (by simp)
        · simpa [ha] using he s₂ (by simp)
      have hexp : 4 * i * 4 ^ u.length = i * 4 ^ (a :: u).length := by
        simp only [List.length_cons, pow_succ]
        ac_rfl
      calc
        e ^ i * Thue.bD s₁ s₂ (a :: u) =
            (e ^ i * (if a = 0 then s₁ else s₂)) *
              Thue.bD s₁ s₂ u := by
          simp only [Thue.bD, List.map_cons, List.prod_cons, mul_assoc]
        _ = ((if a = 0 then s₁ else s₂) * (e ^ 4) ^ i) *
              Thue.bD s₁ s₂ u := by
          rw [wc hs]
        _ = (if a = 0 then s₁ else s₂) *
              (e ^ (4 * i) * Thue.bD s₁ s₂ u) := by
          rw [pow_mul, mul_assoc]
        _ = (if a = 0 then s₁ else s₂) *
              (Thue.bD s₁ s₂ u *
                e ^ (4 * i * 4 ^ u.length)) := by rw [ih]
        _ = Thue.bD s₁ s₂ (a :: u) *
              e ^ (i * 4 ^ (a :: u).length) := by
          rw [hexp]
          simp only [Thue.bD, List.map_cons, List.prod_cons, mul_assoc]
private theorem rJ {G : Type*} [Group G]
    {g x k : G} (hgk : Commute g k) :
    Commute (g * x * g⁻¹) k ↔ Commute x k := by
  simpa only [hgk.mul_inv_cancel] using
    (Commute.conj_iff (a := x) (b := k) g)
private theorem RM {G : Type*} [Group G]
    (d e t q : G) (I J : ℕ) (htd : Commute t d) :
    e ^ J * ((d ^ I * q * e ^ J)⁻¹ * t * (d ^ I * q * e ^ J)) *
          (e ^ J)⁻¹ =
      q⁻¹ * t * q := by
  have hdt : (d ^ I)⁻¹ * t * d ^ I = t :=
    (htd.pow_right I).symm.inv_mul_cancel
  simp [mul_inv_rev, mul_assoc]
  simpa only [mul_assoc] using congrArg (fun x => x * q) hdt
private theorem Dw {G : Type*} [Group G]
    (d e t k q : G) (I J : ℕ) (htd : Commute t d)
    (hke : Commute k e) :
    Commute (q⁻¹ * t * q) k ↔
      Commute ((d ^ I * q * e ^ J)⁻¹ * t * (d ^ I * q * e ^ J)) k := by
  rw [← RM d e t q I J htd]
  exact rJ (hke.symm.pow_left J)
private theorem TB {G : Type*} [Group G]
    (c t A B : G) (hAB : c⁻¹ * A * c = B) (htc : Commute t c) :
    B⁻¹ * t * B = c⁻¹ * (A⁻¹ * t * A) * c := by
  rw [← hAB]
  have hct : c * t * c⁻¹ = t := htc.symm.mul_inv_cancel
  have hh := congrArg (fun x => c⁻¹ * A⁻¹ * x * A * c) hct
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using hh
private theorem JE {G : Type*} [Group G]
    (c t k A B : G) (hAB : c⁻¹ * A * c = B)
    (htc : Commute t c) (hkc : Commute k c) :
    Commute (A⁻¹ * t * A) k ↔ Commute (B⁻¹ * t * B) k := by
  have hck : Commute c⁻¹ k := Commute.inv_left_iff.mpr hkc.symm
  rw [TB c t A B hAB htc]
  simpa only [inv_inv] using
    (rJ
      (g := c⁻¹) (x := A⁻¹ * t * A) (k := k) hck).symm
private theorem Ya {G : Type*} [Group G]
    (dI dn en L X R eJ : G) (hd : dI * L = L * dn)
    (he : en * R = R * eJ) :
    dI * (L * X * R) * eJ = L * (dn * X * en) * R := by
  calc
    dI * (L * X * R) * eJ = (dI * L) * X * (R * eJ) := by
      simp only [mul_assoc]
    _ = (L * dn) * X * (en * R) := by rw [hd, ← he]
    _ = L * (dn * X * en) * R := by simp only [mul_assoc]
private theorem Xl {G : Type*} [Group G]
    (c L X Y R : G) (hL : Commute L c) (hR : Commute R c)
    (hXY : c⁻¹ * X * c = Y) :
    c⁻¹ * (L * X * R) * c = L * Y * R := by
  have hcL : c⁻¹ * L = L * c⁻¹ :=
    (Commute.inv_left_iff.mpr hL.symm).eq
  calc
    c⁻¹ * (L * X * R) * c = (c⁻¹ * L) * X * (R * c) := by
      simp only [mul_assoc]
    _ = (L * c⁻¹) * X * (c * R) := by rw [hcL, hR.eq]
    _ = L * (c⁻¹ * X * c) * R := by simp only [mul_assoc]
    _ = L * Y * R := by rw [hXY]
abbrev kG := Word 7
def rD : kG := Word.generator 0
def rE : kG := Word.generator 1
def nP : kG := Word.generator 2
def nD : kG := Word.generator 3
def FI : kG := Word.generator 4
def XK : kG := Word.generator 5
def Tj : kG := Word.generator 6
def fO (w : List (Fin 2)) : kG :=
  Word.wA nP nD w
def wT (s : kG) : kG :=
  Word.relation
    (Word.product [Word.inverse s, Word.pow rD 4, s])
    rD
def wW (s : kG) : kG :=
  Word.relation
    (Word.product [Word.inverse s, rE, s])
    (Word.pow rE 4)
def jv
    (datum : Thue.aF) (i : Fin 3) : kG :=
  let exponent := i.val + 1
  Word.relation
    (Word.product
      [Word.inverse FI, Word.pow rD exponent,
       fO (datum.F i), Word.pow rE exponent, FI])
    (Word.product
      [Word.pow rD exponent, fO (datum.E i),
       Word.pow rE exponent])
def acB (datum : Thue.aF) : kG :=
  let P := fO datum.P
  Word.product [Word.inverse P, XK, P]
def presentation (datum : Thue.aF) : FP 7 14 where
  relator := ![
    wT nP,
    wW nP,
    wT nD,
    wW nD,
    Word.commutator nP FI,
    Word.commutator nD FI,
    jv datum 0,
    jv datum 1,
    jv datum 2,
    Word.commutator XK FI,
    Word.commutator XK rD,
    Word.commutator Tj FI,
    Word.commutator Tj rE,
    Word.commutator Tj (acB datum)
  ]
def qw (Q : List (Fin 2)) : kG :=
  let q := fO Q
  Word.commutator
    (Word.product [Word.inverse q, XK, q])
    Tj
private theorem VA (P : FP n m) (i : Fin m)
    (lhs rhs : Word n) (hi : P.relator i = Word.relation lhs rhs) :
    P.cw lhs = P.cw rhs := by
  have h := P.vG i
  rw [hi] at h
  change Word.eval (fun j => PresentedGroup.of j) (Word.relation lhs rhs) = 1 at h
  exact (Word.cE _ lhs rhs).mp h
@[simp]
private theorem sw {G : Type*} [Group G]
    (x : Fin 7 → G) (w : List (Fin 2)) :
    Word.eval x (fO w) = Thue.bD (x 2) (x 3) w := by
  simp [fO, Thue.bD, nP, nD]
private abbrev gen (datum : Thue.aF) (i : Fin 7) :
    (presentation datum).Group :=
  PresentedGroup.of i
private theorem nL (datum : Thue.aF) (i : Fin 14)
    (lhs rhs : kG)
    (hi : (presentation datum).relator i = Word.relation lhs rhs) :
    Word.eval (gen datum) lhs = Word.eval (gen datum) rhs := by
  simpa [FP.cw] using
    VA (presentation datum) i lhs rhs hi
private theorem VZ (datum : Thue.aF) :
    let d := gen datum 0
    let s₁ := gen datum 2
    let s₂ := gen datum 3
    d ^ 4 * s₁ = s₁ * d ∧ d ^ 4 * s₂ = s₂ * d := by
  dsimp only
  have h₁ := nL datum 0
    (Word.product [Word.inverse nP, Word.pow rD 4, nP]) rD
    (by simp [presentation, wT])
  have h₂ := nL datum 2
    (Word.product [Word.inverse nD, Word.pow rD 4, nD]) rD
    (by simp [presentation, wT])
  have h₁' : (gen datum 2)⁻¹ * (gen datum 0) ^ 4 * gen datum 2 = gen datum 0 := by
    simpa [rD, nP, mul_assoc] using h₁
  have h₂' : (gen datum 3)⁻¹ * (gen datum 0) ^ 4 * gen datum 3 = gen datum 0 := by
    simpa [rD, nD, mul_assoc] using h₂
  constructor
  · calc
      (gen datum 0) ^ 4 * gen datum 2 =
          gen datum 2 * ((gen datum 2)⁻¹ * (gen datum 0) ^ 4 * gen datum 2) := by
            simp [mul_assoc]
      _ = gen datum 2 * gen datum 0 := by rw [h₁']
  · calc
      (gen datum 0) ^ 4 * gen datum 3 =
          gen datum 3 * ((gen datum 3)⁻¹ * (gen datum 0) ^ 4 * gen datum 3) := by
            simp [mul_assoc]
      _ = gen datum 3 * gen datum 0 := by rw [h₂']
private theorem Wb (datum : Thue.aF) :
    let e := gen datum 1
    let s₁ := gen datum 2
    let s₂ := gen datum 3
    e * s₁ = s₁ * e ^ 4 ∧ e * s₂ = s₂ * e ^ 4 := by
  dsimp only
  have h₁ := nL datum 1
    (Word.product [Word.inverse nP, rE, nP]) (Word.pow rE 4)
    (by simp [presentation, wW])
  have h₂ := nL datum 3
    (Word.product [Word.inverse nD, rE, nD]) (Word.pow rE 4)
    (by simp [presentation, wW])
  have h₁' : (gen datum 2)⁻¹ * gen datum 1 * gen datum 2 =
      (gen datum 1) ^ 4 := by
    simpa [rE, nP, mul_assoc] using h₁
  have h₂' : (gen datum 3)⁻¹ * gen datum 1 * gen datum 3 =
      (gen datum 1) ^ 4 := by
    simpa [rE, nD, mul_assoc] using h₂
  constructor
  · calc
      gen datum 1 * gen datum 2 =
          gen datum 2 * ((gen datum 2)⁻¹ * gen datum 1 * gen datum 2) := by
            simp [mul_assoc]
      _ = gen datum 2 * (gen datum 1) ^ 4 := by rw [h₁']
  · calc
      gen datum 1 * gen datum 3 =
          gen datum 3 * ((gen datum 3)⁻¹ * gen datum 1 * gen datum 3) := by
            simp [mul_assoc]
      _ = gen datum 3 * (gen datum 1) ^ 4 := by rw [h₂']
private theorem jQ (datum : Thue.aF)
    (i : Fin 14) :
    Word.eval (gen datum) ((presentation datum).relator i) = 1 := by
  simpa [FP.cw] using (presentation datum).vG i
private theorem VO (datum : Thue.aF) :
    Commute (gen datum 2) (gen datum 4) ∧
      Commute (gen datum 3) (gen datum 4) := by
  have h₁ := jQ datum 4
  have h₂ := jQ datum 5
  have hr₁ : (presentation datum).relator 4 =
      Word.commutator nP FI := by simp [presentation]
  have hr₂ : (presentation datum).relator 5 =
      Word.commutator nD FI := by simp [presentation]
  rw [hr₁] at h₁
  rw [hr₂] at h₂
  have h₁' : (gen datum 2)⁻¹ * (gen datum 4)⁻¹ *
      gen datum 2 * gen datum 4 = 1 := by
    simpa only [Word.kQ, nP, FI,
      Word.Mt, ← mul_assoc] using h₁
  have h₂' : (gen datum 3)⁻¹ * (gen datum 4)⁻¹ *
      gen datum 3 * gen datum 4 = 1 := by
    simpa only [Word.kQ, nD, FI,
      Word.Mt, ← mul_assoc] using h₂
  exact ⟨dY h₁',
    dY h₂'⟩
private theorem Wi (datum : Thue.aF) :
    Commute (gen datum 5) (gen datum 4) ∧
    Commute (gen datum 5) (gen datum 0) ∧
    Commute (gen datum 6) (gen datum 4) ∧
    Commute (gen datum 6) (gen datum 1) := by
  have htc := jQ datum 9
  have htd := jQ datum 10
  have hkc := jQ datum 11
  have hke := jQ datum 12
  simp only [presentation] at htc htd hkc hke
  simp only [XK, FI, rD, Tj, rE] at htc htd hkc hke
  exact ⟨dY htc,
    dY htd,
    dY hkc,
    dY hke⟩
private theorem JG (datum : Thue.aF)
    (i : Fin 3) :
    let exponent := i.val + 1
    let d := gen datum 0
    let e := gen datum 1
    let s₁ := gen datum 2
    let s₂ := gen datum 3
    let c := gen datum 4
    c⁻¹ * d ^ exponent * Thue.bD s₁ s₂ (datum.F i) *
        e ^ exponent * c =
      d ^ exponent * Thue.bD s₁ s₂ (datum.E i) *
        e ^ exponent := by
  dsimp only
  fin_cases i
  · have h := nL datum 6
      (Word.product [Word.inverse FI, Word.pow rD 1,
        fO (datum.F 0), Word.pow rE 1, FI])
      (Word.product [Word.pow rD 1, fO (datum.E 0),
        Word.pow rE 1])
      (by simp [presentation, jv])
    simpa [rD, rE, FI, mul_assoc] using h
  · have h := nL datum 7
      (Word.product [Word.inverse FI, Word.pow rD 2,
        fO (datum.F 1), Word.pow rE 2, FI])
      (Word.product [Word.pow rD 2, fO (datum.E 1),
        Word.pow rE 2])
      (by simp [presentation, jv])
    simpa [rD, rE, FI, mul_assoc] using h
  · have h := nL datum 8
      (Word.product [Word.inverse FI, Word.pow rD 3,
        fO (datum.F 2), Word.pow rE 3, FI])
      (Word.product [Word.pow rD 3, fO (datum.E 2),
        Word.pow rE 3])
      (by simp [presentation, jv])
    simpa [rD, rE, FI, mul_assoc] using h
private theorem ZS (datum : Thue.aF) :
    Commute
      ((Thue.bD (gen datum 2) (gen datum 3) datum.P)⁻¹ *
        gen datum 5 * Thue.bD (gen datum 2) (gen datum 3) datum.P)
      (gen datum 6) := by
  have h := jQ datum 13
  have hr : (presentation datum).relator 13 =
      Word.commutator Tj (acB datum) := by simp [presentation]
  rw [hr] at h
  have h' : (gen datum 6)⁻¹ *
      (Word.eval (gen datum) (acB datum))⁻¹ * gen datum 6 *
      Word.eval (gen datum) (acB datum) = 1 := by
    simpa only [Word.kQ, Tj, Word.Mt,
      ← mul_assoc] using h
  have hc := (dY h').symm
  simpa [acB, XK, mul_assoc] using hc
private def tL (datum : Thue.aF)
    (Q : List (Fin 2)) : Prop :=
  Commute
    ((Thue.bD (gen datum 2) (gen datum 3) Q)⁻¹ *
      gen datum 5 * Thue.bD (gen datum 2) (gen datum 3) Q)
    (gen datum 6)
private theorem wS (datum : Thue.aF)
    (l r : List (Fin 2)) (i : Fin 3) :
    tL datum (l ++ datum.F i ++ r) ↔
      tL datum (l ++ datum.E i ++ r) := by
  let d := gen datum 0
  let e := gen datum 1
  let s₁ := gen datum 2
  let s₂ := gen datum 3
  let c := gen datum 4
  let t := gen datum 5
  let k := gen datum 6
  let exponent := i.val + 1
  let L := Thue.bD s₁ s₂ l
  let R := Thue.bD s₁ s₂ r
  let F := Thue.bD s₁ s₂ (datum.F i)
  let E := Thue.bD s₁ s₂ (datum.E i)
  let qF := L * F * R
  let qE := L * E * R
  let I := exponent * 4 ^ l.length
  let J := exponent * 4 ^ r.length
  obtain ⟨hd₁, hd₂⟩ := VZ datum
  obtain ⟨he₁, he₂⟩ := Wb datum
  obtain ⟨hc₁, hc₂⟩ := VO datum
  obtain ⟨htc, htd, hkc, hke⟩ := Wi datum
  have hd : ∀ s ∈ ({s₁, s₂} : Set (presentation datum).Group),
      d ^ 4 * s = s * d := by
    intro s hs
    rcases hs with (rfl | hs)
    · exact hd₁
    · simpa only [Set.mem_singleton_iff] using hs ▸ hd₂
  have he : ∀ s ∈ ({s₁, s₂} : Set (presentation datum).Group),
      e * s = s * e ^ 4 := by
    intro s hs
    rcases hs with (rfl | hs)
    · exact he₁
    · simpa only [Set.mem_singleton_iff] using hs ▸ he₂
  have hDL : d ^ I * L = L * d ^ exponent :=
    acU d s₁ s₂ hd l exponent
  have hER : e ^ exponent * R = R * e ^ J :=
    acV e s₁ s₂ he r exponent
  have agO : d ^ I * qF * e ^ J =
      L * (d ^ exponent * F * e ^ exponent) * R :=
    Ya (d ^ I) (d ^ exponent) (e ^ exponent)
      L F R (e ^ J) hDL hER
  have agN : d ^ I * qE * e ^ J =
      L * (d ^ exponent * E * e ^ exponent) * R :=
    Ya (d ^ I) (d ^ exponent) (e ^ exponent)
      L E R (e ^ J) hDL hER
  have ahP : c⁻¹ * (d ^ exponent * F * e ^ exponent) * c =
      d ^ exponent * E * e ^ exponent := by
    simpa [exponent, d, e, s₁, s₂, c, F, E, mul_assoc] using
      JG datum i
  have hAB : c⁻¹ * (d ^ I * qF * e ^ J) * c = d ^ I * qE * e ^ J := by
    rw [agO, agN]
    exact Xl c L
      (d ^ exponent * F * e ^ exponent)
      (d ^ exponent * E * e ^ exponent) R
      (Ij s₁ s₂ c hc₁ hc₂ l)
      (Ij s₁ s₂ c hc₁ hc₂ r) ahP
  have hqF : Thue.bD s₁ s₂ (l ++ datum.F i ++ r) = qF := by
    simp [qF, L, F, R, JY, mul_assoc]
  have hqE : Thue.bD s₁ s₂ (l ++ datum.E i ++ r) = qE := by
    simp [qE, L, E, R, JY, mul_assoc]
  change Commute
      ((Thue.bD s₁ s₂ (l ++ datum.F i ++ r))⁻¹ * t *
        Thue.bD s₁ s₂ (l ++ datum.F i ++ r)) k ↔
    Commute
      ((Thue.bD s₁ s₂ (l ++ datum.E i ++ r))⁻¹ * t *
        Thue.bD s₁ s₂ (l ++ datum.E i ++ r)) k
  rw [hqF, hqE]
  rw [Dw d e t k qF I J htd hke,
    Dw d e t k qE I J htd hke]
  exact JE c t k
    (d ^ I * qF * e ^ J) (d ^ I * qE * e ^ J) hAB htc hkc
private theorem EZ (datum : Thue.aF)
    {u v : List (Fin 2)}
    (h : dQ (Thue.lQ datum.F datum.E) u v) :
    tL datum u ↔ tL datum v := by
  rcases h with ⟨l, r, x, y, ⟨i, hxy⟩, huv⟩
  injection hxy with hx hy
  subst x
  subst y
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact wS datum l r i
  · exact (wS datum l r i).symm
private theorem GR (datum : Thue.aF)
    {u v : List (Fin 2)}
    (h : cV (Thue.lQ datum.F datum.E) u v) :
    tL datum u ↔ tL datum v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (EZ datum hstep)
theorem Xm
    (datum : Thue.aF) (Q : List (Fin 2)) :
    cV (Thue.lQ datum.F datum.E) Q datum.P →
      (presentation datum).oR (qw Q) := by
  intro hQP
  have hcomm : tL datum Q :=
    (GR datum hQP).mpr (ZS datum)
  let q := Thue.bD (gen datum 2) (gen datum 3) Q
  let a := q⁻¹ * gen datum 5 * q
  have hcomm' : Commute a (gen datum 6) := by
    simpa [tL, q, a] using hcomm
  have hone : a⁻¹ * (gen datum 6)⁻¹ * a * gen datum 6 = 1 :=
    (vk a (gen datum 6)).mpr hcomm'
  rw [(presentation datum).tB]
  change Word.eval (gen datum) (qw Q) = 1
  simpa [qw, XK, Tj, q, a, mul_assoc] using hone
end dG
end Undecidability
end
section
open Function
namespace Undecidability
namespace aO
noncomputable section
variable {G : Type*} [Group G]
variable (A B : Subgroup G) (phi : A ≃* B)
abbrev IT := HNNExtension G A B phi
def kC : G →* IT A B phi :=
  HNNExtension.of
abbrev yF : Subgroup (IT A B phi) :=
  A.map (kC A B phi)
abbrev yI : Subgroup (IT A B phi) :=
  B.map (kC A B phi)
def tQ : yF A B phi ≃* yI A B phi :=
  (A.equivMapOfInjective (kC A B phi)
      (HNNExtension.of_injective phi)).symm.trans
    (phi.trans
      (B.equivMapOfInjective (kC A B phi)
        (HNNExtension.of_injective phi)))
abbrev Extension :=
  HNNExtension (IT A B phi) (yF A B phi) (yI A B phi)
    (tQ A B phi)
def jS : IT A B phi →* Extension A B phi :=
  HNNExtension.of
def baseEmbedding : G →* Extension A B phi :=
  (jS A B phi).comp (kC A B phi)
def kR : Extension A B phi :=
  jS A B phi (HNNExtension.t : IT A B phi)
def mL : Extension A B phi :=
  HNNExtension.t
abbrev qJ := HNNExtension.NormalWord.ReducedWord G A B
abbrev Fe := ℤˣ × qJ A B
structure ReducedWord where
  head : qJ A B
  toList : List (Fe A B)
  chain :
    (toList.map (fun p ↦ (p.1, p.2.prod phi))).IsChain
      (fun a b ↦
        a.2 ∈ HNNExtension.toSubgroup
          (yF A B phi) (yI A B phi) a.1 → a.1 = b.1)
namespace ReducedWord
def AY (w : ReducedWord A B phi) :
    HNNExtension.NormalWord.ReducedWord
      (IT A B phi) (yF A B phi) (yI A B phi) where
  head := w.head.prod phi
  toList := w.toList.map (fun p ↦ (p.1, p.2.prod phi))
  chain := w.chain
def eval (w : ReducedWord A B phi) : Extension A B phi :=
  w.AY.prod (tQ A B phi)
def vw (w : ReducedWord A B phi) : Prop :=
  w.toList ≠ []
def Ac (w : ReducedWord A B phi) : Prop :=
  w.head.toList ≠ []
def Mb (w : ReducedWord A B phi) : Prop :=
  w.vw ∨ w.Ac
theorem QV (w : ReducedWord A B phi)
    (Vf : w.vw) :
    w.eval ∉ MonoidHom.range (jS A B phi) := by
  intro hbase
  have hnil :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
      (tQ A B phi) w.AY hbase
  have : w.toList = [] := by
    simpa [AY] using hnil
  exact Vf this
theorem wZ (w : ReducedWord A B phi)
    (sO : w.Mb) :
    w.eval ∉ MonoidHom.range (baseEmbedding A B phi) := by
  intro hbase
  rcases hbase with ⟨g, hg⟩
  have aez : w.eval ∈ MonoidHom.range (jS A B phi) :=
    ⟨kC A B phi g, by simpa [baseEmbedding] using hg⟩
  by_cases Vf : w.vw
  · exact QV (A := A) (B := B) (phi := phi) w
      Vf aez
  · have acq : w.Ac := sO.resolve_left Vf
    have aes : w.toList = [] := not_ne_iff.mp Vf
    have heq :
        jS A B phi (w.head.prod phi) =
          jS A B phi (kC A B phi g) := by
      simpa [eval, AY, aes, baseEmbedding,
        jS, kC,
        HNNExtension.NormalWord.ReducedWord.prod] using hg.symm
    have hinner : w.head.prod phi = kC A B phi g :=
      (HNNExtension.of_injective (tQ A B phi)) heq
    have adI :
        w.head.prod phi ∈ MonoidHom.range (kC A B phi) :=
      ⟨g, hinner.symm⟩
    have hnil :=
      HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        phi w.head adI
    exact acq hnil
theorem JZ (w : ReducedWord A B phi)
    (sO : w.Mb) :
    w.eval ≠ 1 := by
  intro agy
  apply wZ (A := A) (B := B) (phi := phi) w sO
  refine ⟨1, ?_⟩
  simp [agy]
end ReducedWord
end
end aO
end Undecidability
end
section
namespace Undecidability
namespace aV
open Function
noncomputable section
variable {G : Type*} [Group G]
variable (A B : Subgroup G) (phi : A ≃* B)
structure Fe where
  color : Fin 2
  sign : ℤˣ
  coeff : G
def Rel (x y : Fe (G := G)) : Prop :=
  x.color = y.color →
    x.coeff ∈ HNNExtension.toSubgroup A B x.sign →
      x.sign = y.sign
structure ReducedWord where
  head : G
  toList : List (Fe (G := G))
  chain : toList.IsChain (Rel A B)
def signature (w : ReducedWord A B) : List (Fin 2 × ℤˣ) :=
  w.toList.map fun s ↦ (s.color, s.sign)
def iF (w : aO.ReducedWord A B phi) :
    List (Fin 2 × ℤˣ) :=
  w.head.toList.map (fun p ↦ (0, p.1)) ++
    w.toList.flatMap fun p ↦
      (1, p.1) :: p.2.toList.map (fun q ↦ (0, q.1))
def jK : Fin 2 → aO.Extension A B phi
  | 0 => aO.kR A B phi
  | 1 => aO.mL A B phi
def eval (w : ReducedWord A B) : aO.Extension A B phi :=
  aO.baseEmbedding A B phi w.head *
    (w.toList.map fun s ↦
      jK A B phi s.color ^ (s.sign : ℤ) *
        aO.baseEmbedding A B phi s.coeff).prod
private def ED (g : G) : aO.qJ A B where
  head := g
  toList := []
  chain := List.isChain_nil
private def Yf (l : List (Fe (G := G)))
    (w : aO.ReducedWord A B phi) : Prop :=
  match l with
  | [] => w.head.toList = [] ∧ w.toList = []
  | s :: _ =>
      if s.color = 0 then
        ∃ a tail, w.head.toList = (s.sign, a) :: tail
      else
        w.head.toList = [] ∧
          ∃ a tail, w.toList = (s.sign, a) :: tail
private structure Collapse (g : G) (l : List (Fe (G := G))) where
  word : aO.ReducedWord A B phi
  acp : word.head.head = g
  front : Yf A B phi l word
  RH : iF A B phi word =
    l.map fun s ↦ (s.color, s.sign)
  eval_eq : word.eval =
    aO.baseEmbedding A B phi g *
      (l.map fun s ↦
        jK A B phi s.color ^ (s.sign : ℤ) *
          aO.baseEmbedding A B phi s.coeff).prod
  aaB :
    (∃ s ∈ l, s.color = 1) → word.vw
private theorem Mw (u : ℤˣ) (g : G) :
    aO.kC A B phi g ∈
        HNNExtension.toSubgroup
          (aO.yF A B phi) (aO.yI A B phi) u ↔
      g ∈ HNNExtension.toSubgroup A B u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · constructor
    · rintro ⟨x, hx, heq⟩
      have h : x = g := HNNExtension.of_injective phi heq
      simpa [h] using hx
    · intro hg
      exact ⟨g, hg, rfl⟩
  · constructor
    · rintro ⟨x, hx, heq⟩
      have h : x = g := HNNExtension.of_injective phi heq
      simpa [h] using hx
    · intro hg
      exact ⟨g, hg, rfl⟩
private theorem yW
    (w : aO.qJ A B) (u : ℤˣ)
    (hne : w.toList ≠ []) :
    w.prod phi ∉ HNNExtension.toSubgroup
      (aO.yF A B phi) (aO.yI A B phi) u := by
  intro hmem
  have hbase : w.prod phi ∈
      MonoidHom.range (aO.kC A B phi) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rcases hmem with ⟨g, hg, heq⟩
      exact ⟨g, heq⟩
    · rcases hmem with ⟨g, hg, heq⟩
      exact ⟨g, heq⟩
  exact hne (HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
    phi w hbase)
private theorem QN (g : G) (l : List (Fe (G := G)))
    (hchain : l.IsChain (Rel A B)) :
    Nonempty (Collapse (A := A) (B := B) (phi := phi) g l) := by
  induction l generalizing g with
  | nil =>
      refine ⟨⟨⟨ED A B g, [], List.isChain_nil⟩, rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩⟩
      · simp [iF, ED]
      · simp [aO.ReducedWord.eval, aO.ReducedWord.AY,
          ED, aO.baseEmbedding, aO.jS,
          aO.kC, HNNExtension.NormalWord.ReducedWord.prod]
      · rintro ⟨s, hs, _⟩
        simp at hs
  | cons s rest ih =>
      have hrest : rest.IsChain (Rel A B) := (List.isChain_cons.1 hchain).2
      rcases ih s.coeff hrest with ⟨c⟩
      by_cases hs : s.color = 0
      · have adb :
            ((s.sign, c.word.head.head) :: c.word.head.toList).IsChain
              (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1) := by
          cases rest with
          | nil =>
              have hc := c.front
              simp only [Yf] at hc
              rw [hc.1]
              simp
          | cons t tail =>
              by_cases ht : t.color = 0
              · rcases (show ∃ a tail',
                    c.word.head.toList = (t.sign, a) :: tail' by
                    simpa [Yf, ht] using c.front) with ⟨a, tail', ha⟩
                rw [ha]
                have acZ :
                    ((t.sign, a) :: tail').IsChain
                      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 →
                        a.1 = b.1) := by
                  simpa [ha] using c.word.head.chain
                apply List.IsChain.cons acZ
                intro y hy hmem
                have hy' : (t.sign, a) = y := by simpa using hy
                subst y
                have hp := (List.isChain_cons.1 hchain).1 t (by simp)
                apply hp
                · simp [hs, ht]
                · simpa [c.acp] using hmem
              · have hc := c.front
                simp only [Yf, ht] at hc
                rw [hc.1]
                simp
        let iw : aO.qJ A B :=
          { head := g
            toList := (s.sign, c.word.head.head) :: c.word.head.toList
            chain := adb }
        let nw : aO.ReducedWord A B phi :=
          { head := iw
            toList := c.word.toList
            chain := c.word.chain }
        refine ⟨⟨nw, rfl, ?_, ?_, ?_, ?_⟩⟩
        · simp [Yf, hs, nw, iw]
        · simp only [iF, nw, iw, List.map_cons]
          change (0, s.sign) :: iF A B phi c.word =
            (s.color, s.sign) :: rest.map (fun z ↦ (z.color, z.sign))
          rw [c.RH]
          simp [hs]
        · have sO : jK A B phi s.color =
              aO.kR A B phi := by
            rw [hs]
            rfl
          have adf : nw.eval =
              aO.baseEmbedding A B phi g *
                aO.kR A B phi ^ (s.sign : ℤ) * c.word.eval := by
            simp [aO.ReducedWord.eval,
              aO.ReducedWord.AY,
              HNNExtension.NormalWord.ReducedWord.prod, nw, iw,
              aO.baseEmbedding, aO.kR,
              aO.jS, aO.kC, mul_assoc]
          rw [adf, c.eval_eq]
          simp only [List.map_cons, List.prod_cons, mul_assoc]
          congr 2
          exact congrArg (fun x ↦ x ^ (s.sign : ℤ)) sO.symm
        · intro hex
          apply c.aaB
          rcases hex with ⟨z, hz, agk⟩
          have ahh : z ∈ rest := by
            have hz' : z = s ∨ z ∈ rest := by simpa using hz
            rcases hz' with hzs | hz
            · subst z
              omega
            · exact hz
          exact ⟨z, ahh, agk⟩
      · have hs1 : s.color = 1 := by
          omega
        have adg :
            (((s.sign, c.word.head) :: c.word.toList).map
              (fun p ↦ (p.1, p.2.prod phi))).IsChain
              (fun a b ↦
                a.2 ∈ HNNExtension.toSubgroup
                  (aO.yF A B phi)
                  (aO.yI A B phi) a.1 → a.1 = b.1) := by
          cases rest with
          | nil =>
              have hc := c.front
              simp only [Yf] at hc
              rw [hc.2]
              simp
          | cons t tail =>
              by_cases ht : t.color = 0
              · rcases (show ∃ a tail',
                    c.word.head.toList = (t.sign, a) :: tail' by
                    simpa [Yf, ht] using c.front) with ⟨a, tail', ha⟩
                simp only [List.map_cons]
                apply List.IsChain.cons c.word.chain
                intro y hy hmem
                exact False.elim
                  (yW
                    (A := A) (B := B) (phi := phi) c.word.head s.sign
                    (by simp [ha]) hmem)
              · have ht1 : t.color = 1 := by
                  omega
                rcases (show c.word.head.toList = [] ∧
                    ∃ a tail', c.word.toList = (t.sign, a) :: tail' by
                    simpa [Yf, ht] using c.front) with ⟨hhead, a, tail', htail⟩
                rw [htail]
                simp only [List.map_cons]
                have acZ :
                    ((t.sign, a.prod phi) ::
                      tail'.map (fun p ↦ (p.1, p.2.prod phi))).IsChain
                      (fun a b ↦
                        a.2 ∈ HNNExtension.toSubgroup
                          (aO.yF A B phi)
                          (aO.yI A B phi) a.1 → a.1 = b.1) := by
                  simpa [htail] using c.word.chain
                apply List.IsChain.cons acZ
                intro y hy hmem
                have hy' : (t.sign, a.prod phi) = y := by simpa using hy
                subst y
                have hp := (List.isChain_cons.1 hchain).1 t (by simp)
                apply hp
                · simp [hs1, ht1]
                · have ahm := (Mw
                      (A := A) (B := B) (phi := phi)
                      s.sign c.word.head.head).1
                    (by simpa [hhead,
                        HNNExtension.NormalWord.ReducedWord.prod,
                        aO.kC] using hmem)
                  simpa [c.acp] using ahm
        let iw : aO.qJ A B := ED A B g
        let nw : aO.ReducedWord A B phi :=
          { head := iw
            toList := (s.sign, c.word.head) :: c.word.toList
            chain := adg }
        refine ⟨⟨nw, rfl, ?_, ?_, ?_, ?_⟩⟩
        · simp [Yf, hs, nw, iw, ED]
        · simp only [iF, nw, iw, ED, List.map_nil,
            List.nil_append, List.flatMap_cons]
          change (1, s.sign) :: iF A B phi c.word =
            (s :: rest).map (fun z ↦ (z.color, z.sign))
          rw [c.RH]
          simp [hs1]
        · have adf : nw.eval =
              aO.baseEmbedding A B phi g *
                aO.mL A B phi ^ (s.sign : ℤ) * c.word.eval := by
            simp [aO.ReducedWord.eval,
              aO.ReducedWord.AY,
              HNNExtension.NormalWord.ReducedWord.prod, nw, iw, ED,
              aO.baseEmbedding, aO.mL,
              aO.jS, aO.kC, mul_assoc]
          rw [adf, c.eval_eq]
          simp only [List.map_cons, List.prod_cons, mul_assoc]
          congr 2
          have sO : jK A B phi s.color =
              aO.mL A B phi := by
            rw [hs1]
            rfl
          exact congrArg (fun x ↦ x ^ (s.sign : ℤ)) sO.symm
        · intro _
          simp [nw, aO.ReducedWord.vw]
theorem vW (w : ReducedWord A B) :
    ∃ v : aO.ReducedWord A B phi,
      v.eval = eval A B phi w ∧
        iF A B phi v = signature A B w := by
  rcases QN (A := A) (B := B) (phi := phi)
    w.head w.toList w.chain with ⟨c⟩
  exact ⟨c.word, by simpa [eval] using c.eval_eq, by
    simpa [signature] using c.RH⟩
theorem JZ (w : ReducedWord A B) (hne : w.toList ≠ []) :
    eval A B phi w ≠ 1 := by
  rcases QN (A := A) (B := B) (phi := phi)
    w.head w.toList w.chain with ⟨c⟩
  have sO : c.word.Mb := by
    obtain ⟨s, rest, hl⟩ := List.exists_cons_of_ne_nil hne
    have hc : Yf A B phi (s :: rest) c.word := by
      simpa only [hl] using c.front
    by_cases hs : s.color = 0
    · right
      rcases (by simpa only [Yf, hs, if_pos] using hc) with ⟨a, tail, ha⟩
      simp [aO.ReducedWord.Ac, ha]
    · left
      rcases (by simpa only [Yf, hs, if_neg] using hc) with ⟨hhead, a, tail, ha⟩
      simp [aO.ReducedWord.vw, ha]
  have hcne := aO.ReducedWord.JZ
    (A := A) (B := B) (phi := phi) c.word sO
  have heval : c.word.eval = eval A B phi w := by
    simpa [eval] using c.eval_eq
  exact heval ▸ hcne
end
end aV
end Undecidability
namespace Undecidability
namespace aV
noncomputable section
variable {G : Type*} [Group G]
variable (A B : Subgroup G) (phi : A ≃* B)
theorem wZ (w : ReducedWord A B) (hne : w.toList ≠ []) :
    eval A B phi w ∉
      MonoidHom.range (aO.baseEmbedding A B phi) := by
  rintro ⟨g, hg⟩
  let shifted : ReducedWord A B :=
    { head := g⁻¹ * w.head
      toList := w.toList
      chain := w.chain }
  have afh : eval A B phi shifted =
      aO.baseEmbedding A B phi g⁻¹ * eval A B phi w := by
    simp only [shifted, eval, map_mul, mul_assoc]
  have hone : eval A B phi shifted = 1 := by
    rw [afh, ← hg]
    simp
  exact JZ A B phi shifted hne hone
end
end aV
end Undecidability
end
section
namespace Undecidability
namespace zB
open Function
noncomputable section
variable {G : Type*} [Group G]
variable (A B : Subgroup G) (phi : A ≃* B)
abbrev JN := HNNExtension.NormalWord.ReducedWord G A B
def nU : List (ℤˣ × G) → G → List (ℤˣ × G)
  | [], _ => []
  | [x], g => [(x.1, x.2 * g)]
  | x :: y :: rest, g => x :: nU (y :: rest) g
theorem TA (l : List (ℤˣ × G)) (g : G) :
    (nU l g).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [nU, List.map_cons]
          exact congrArg (List.cons x.1) ih
theorem WR
    (l : List (ℤˣ × G))
    (hchain : l.IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1))
    (g : G) :
    (nU l g).IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup A B a.1 → a.1 = b.1) := by
  induction l with
  | nil =>
      change List.IsChain _ []
      exact List.isChain_nil
  | cons x xs ih =>
      cases xs with
      | nil => simp [nU]
      | cons y ys =>
          cases ys with
          | nil => simpa [nU] using hchain
          | cons z zs =>
              simp only [nU]
              rw [List.isChain_cons_cons]
              refine ⟨?_, ih (List.IsChain.tail hchain)⟩
              exact (List.isChain_cons.1 hchain).1 y (by simp)
def rightMul (w : JN A B) (g : G) : JN A B where
  head := if w.toList = [] then w.head * g else w.head
  toList := nU w.toList g
  chain := WR A B w.toList w.chain g
theorem Yy (w : JN A B) (g : G) :
    (rightMul A B w g).toList.map Prod.fst = w.toList.map Prod.fst :=
  TA w.toList g
theorem XH
    (l : List (ℤˣ × G)) (g : G) (hne : l ≠ []) :
    ((nU l g).map (fun x ↦
        (HNNExtension.t : HNNExtension G A B phi) ^ (x.1 : ℤ) *
          HNNExtension.of x.2)).prod =
      (l.map (fun x ↦
        (HNNExtension.t : HNNExtension G A B phi) ^ (x.1 : ℤ) *
          HNNExtension.of x.2)).prod * HNNExtension.of g := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      cases xs with
      | nil => simp [nU, map_mul, mul_assoc]
      | cons y ys =>
          simp only [nU, List.map_cons, List.prod_cons]
          rw [ih (by simp)]
          simp [mul_assoc]
theorem abH (w : JN A B) (g : G) :
    (rightMul A B w g).prod phi =
      w.prod phi * HNNExtension.of g := by
  unfold HNNExtension.NormalWord.ReducedWord.prod rightMul
  by_cases hnil : w.toList = []
  · simp [hnil, nU, map_mul]
  · simp only [hnil, ↓reduceIte]
    rw [XH (A := A) (B := B) (phi := phi)
      w.toList g hnil]
    simp [mul_assoc]
theorem AH
    (w₁ w₂ : JN A B)
    (hmem : (w₁.prod phi)⁻¹ * w₂.prod phi ∈
      MonoidHom.range (HNNExtension.of : G →* HNNExtension G A B phi)) :
    w₁.toList.map Prod.fst = w₂.toList.map Prod.fst := by
  rcases hmem with ⟨g, hg⟩
  have heq : (rightMul A B w₁ g).prod phi = w₂.prod phi := by
    rw [abH]
    calc
      w₁.prod phi * HNNExtension.of g =
          w₁.prod phi * ((w₁.prod phi)⁻¹ * w₂.prod phi) := by rw [hg]
      _ = w₂.prod phi := by group
  rw [← Yy A B w₁ g]
  exact (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq phi heq).1
def XZ (g : G) (w : JN A B) : JN A B where
  head := g * w.head
  toList := w.toList
  chain := w.chain
theorem qd (u : ℤˣ) :
    HNNExtension.toSubgroup
        (aO.yF A B phi) (aO.yI A B phi) u ≤
      MonoidHom.range (aO.kC A B phi) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rintro x ⟨a, ha, rfl⟩
    exact ⟨a, rfl⟩
  · rintro x ⟨b, hb, rfl⟩
    exact ⟨b, rfl⟩
theorem Qv
    {K : Type*} [Group K] (C D : Subgroup K) (psi : C ≃* D)
    (u : ℤˣ) (a : HNNExtension.toSubgroup C D (-u)) :
    HNNExtension.of (a : K) *
        (HNNExtension.t : HNNExtension K C D psi) ^ (u : ℤ) =
      HNNExtension.t ^ (u : ℤ) *
        HNNExtension.of
          (HNNExtension.toSubgroupEquiv psi (-u) a : K) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · let b : D := ⟨a, a.property⟩
    have h := HNNExtension.of_mul_t (φ := psi) b
    change HNNExtension.of (b : K) * HNNExtension.t =
      HNNExtension.t * HNNExtension.of (psi.symm b : K)
    exact h
  · let c : C := ⟨a, a.property⟩
    have h := HNNExtension.of_mul_inv_t (φ := psi) c
    change HNNExtension.of (c : K) * HNNExtension.t⁻¹ =
      HNNExtension.t⁻¹ * HNNExtension.of (psi c : K)
    exact h
def WL (p : aO.Fe A B)
    (rest : List (aO.Fe A B))
    (hchain : ((p :: rest).map (fun q ↦ (q.1, q.2.prod phi))).IsChain
      (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
        (aO.yF A B phi) (aO.yI A B phi) a.1 →
          a.1 = b.1)) : aO.ReducedWord A B phi where
  head := p.2
  toList := rest
  chain := List.IsChain.tail hchain
def zL (g : G) (w : aO.ReducedWord A B phi) :
    aO.ReducedWord A B phi where
  head := XZ A B g w.head
  toList := w.toList
  chain := w.chain
@[simp] theorem NV
    (g : G) (w : aO.ReducedWord A B phi) :
    aV.iF A B phi
        (zL A B phi g w) =
      aV.iF A B phi w := rfl
theorem Vt
    (g : G) (w : aO.ReducedWord A B phi) :
    aO.ReducedWord.eval A B phi
        (zL A B phi g w) =
      aO.baseEmbedding A B phi g *
        aO.ReducedWord.eval A B phi w := by
  simp [zL, aO.ReducedWord.eval,
    aO.ReducedWord.AY, XZ,
    HNNExtension.NormalWord.ReducedWord.prod,
    aO.baseEmbedding, aO.jS,
    aO.kC, map_mul, mul_assoc]
theorem GC
    (w₁ w₂ : aO.ReducedWord A B phi)
    (heval : aO.ReducedWord.eval A B phi w₁ =
      aO.ReducedWord.eval A B phi w₂) :
    aV.iF A B phi w₁ =
      aV.iF A B phi w₂ := by
  induction hlist₁ : w₁.toList generalizing w₁ w₂ with
  | nil =>
      have hout := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (aO.tQ A B phi) heval
      have hlist₂ : w₂.toList = [] := by
        have hs := hout.1
        simpa [aO.ReducedWord.AY, hlist₁] using hs.symm
      have agG : w₁.head.prod phi = w₂.head.prod phi := by
        apply HNNExtension.of_injective (aO.tQ A B phi)
        simpa [aO.ReducedWord.eval,
          aO.ReducedWord.AY, hlist₁, hlist₂,
          HNNExtension.NormalWord.ReducedWord.prod] using heval
      have hinner :=
        (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq phi agG).1
      simpa [aV.iF, hlist₁, hlist₂,
        List.map_map, Function.comp_def] using
        congrArg (List.map (fun u : ℤˣ ↦ ((0 : Fin 2), u))) hinner
  | cons p₁ rest₁ ih =>
      rcases p₁ with ⟨u₁, c₁⟩
      have hout := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (aO.tQ A B phi) heval
      cases hlist₂ : w₂.toList with
      | nil =>
          have hs := hout.1
          simp [aO.ReducedWord.AY, hlist₁, hlist₂] at hs
      | cons p₂ rest₂ =>
          rcases p₂ with ⟨u₂, c₂⟩
          have agX := hout.1
          have hu : u₁ = u₂ := by
            simpa [aO.ReducedWord.AY, hlist₁, hlist₂] using
              congrArg List.head? agX
          subst u₂
          have adv :
              (w₁.head.prod phi)⁻¹ * w₂.head.prod phi ∈
                HNNExtension.toSubgroup
                  (aO.yF A B phi)
                  (aO.yI A B phi) (-u₁) := by
            apply hout.2 u₁
            simp [aO.ReducedWord.AY, hlist₁]
          have adG :
              (w₁.head.prod phi)⁻¹ * w₂.head.prod phi ∈
                MonoidHom.range (aO.kC A B phi) :=
            qd A B phi (-u₁) adv
          have adH := AH
            A B phi w₁.head w₂.head adG
          let k : HNNExtension.toSubgroup
              (aO.yF A B phi)
              (aO.yI A B phi) (-u₁) :=
            ⟨(w₁.head.prod phi)⁻¹ * w₂.head.prod phi, adv⟩
          let k' := HNNExtension.toSubgroupEquiv
            (aO.tQ A B phi) (-u₁) k
          have agH : (k' : aO.IT A B phi) ∈
              HNNExtension.toSubgroup
                (aO.yF A B phi)
                (aO.yI A B phi) u₁ := by
            simpa using k'.property
          have afX : (k' : aO.IT A B phi) ∈
              MonoidHom.range (aO.kC A B phi) :=
            qd A B phi u₁ agH
          rcases afX with ⟨g, hg⟩
          have hchain₁ :
              (((u₁, c₁) :: rest₁).map
                (fun q ↦ (q.1, q.2.prod phi))).IsChain
                (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
                  (aO.yF A B phi)
                  (aO.yI A B phi) a.1 → a.1 = b.1) := by
            simpa [hlist₁] using w₁.chain
          have hchain₂ :
              (((u₁, c₂) :: rest₂).map
                (fun q ↦ (q.1, q.2.prod phi))).IsChain
                (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup
                  (aO.yF A B phi)
                  (aO.yI A B phi) a.1 → a.1 = b.1) := by
            simpa [hlist₂] using w₂.chain
          let t₁ := WL A B phi (u₁, c₁) rest₁ hchain₁
          let t₂ := WL A B phi (u₁, c₂) rest₂ hchain₂
          have hw₁eval : aO.ReducedWord.eval A B phi w₁ =
              aO.jS A B phi (w₁.head.prod phi) *
                aO.mL A B phi ^ (u₁ : ℤ) *
                  aO.ReducedWord.eval A B phi t₁ := by
            simp [aO.ReducedWord.eval,
              aO.ReducedWord.AY, hlist₁, t₁, WL,
              HNNExtension.NormalWord.ReducedWord.prod,
              aO.jS, aO.mL, mul_assoc]
          have hw₂eval : aO.ReducedWord.eval A B phi w₂ =
              aO.jS A B phi (w₂.head.prod phi) *
                aO.mL A B phi ^ (u₁ : ℤ) *
                  aO.ReducedWord.eval A B phi t₂ := by
            simp [aO.ReducedWord.eval,
              aO.ReducedWord.AY, hlist₂, t₂, WL,
              HNNExtension.NormalWord.ReducedWord.prod,
              aO.jS, aO.mL, mul_assoc]
          have agJ : w₂.head.prod phi = w₁.head.prod phi * (k : _) := by
            change w₂.head.prod phi = w₁.head.prod phi *
              ((w₁.head.prod phi)⁻¹ * w₂.head.prod phi)
            group
          have ahw :
              aO.jS A B phi (k : _) *
                  aO.mL A B phi ^ (u₁ : ℤ) =
                aO.mL A B phi ^ (u₁ : ℤ) *
                  aO.jS A B phi (k' : _) :=
            Qv
              (aO.yF A B phi)
              (aO.yI A B phi)
              (aO.tQ A B phi) u₁ k
          have htail :
              aO.ReducedWord.eval A B phi t₁ =
                aO.baseEmbedding A B phi g *
                  aO.ReducedWord.eval A B phi t₂ := by
            change aO.ReducedWord.eval A B phi t₁ =
              aO.jS A B phi
                  (aO.kC A B phi g) *
                aO.ReducedWord.eval A B phi t₂
            rw [hg]
            have hall := heval
            rw [hw₁eval, hw₂eval, agJ, map_mul] at hall
            rw [mul_assoc
              (aO.jS A B phi (w₁.head.prod phi))
              (aO.jS A B phi (k : _))
              (aO.mL A B phi ^ (u₁ : ℤ))] at hall
            rw [ahw] at hall
            have hcancel :
                (aO.jS A B phi (w₁.head.prod phi) *
                    aO.mL A B phi ^ (u₁ : ℤ)) *
                    aO.ReducedWord.eval A B phi t₁ =
                  (aO.jS A B phi (w₁.head.prod phi) *
                    aO.mL A B phi ^ (u₁ : ℤ)) *
                    (aO.jS A B phi (k' : _) *
                      aO.ReducedWord.eval A B phi t₂) := by
              simpa only [mul_assoc] using hall
            exact mul_left_cancel hcancel
          have adQ :
              aO.ReducedWord.eval A B phi t₁ =
                aO.ReducedWord.eval A B phi
                  (zL A B phi g t₂) := by
            rw [Vt]
            exact htail
          have hsTail := ih t₁ (zL A B phi g t₂)
            adQ (by rfl)
          rw [NV] at hsTail
          have acr :
              w₁.head.toList.map (fun p ↦ ((0 : Fin 2), p.1)) =
                w₂.head.toList.map (fun p ↦ ((0 : Fin 2), p.1)) := by
            simpa [List.map_map, Function.comp_def] using
              congrArg (List.map (fun u : ℤˣ ↦ ((0 : Fin 2), u)))
                adH
          simp only [aV.iF, hlist₁, hlist₂,
            List.flatMap_cons]
          rw [acr]
          change _ ++ (1, u₁) ::
              aV.iF A B phi t₁ =
            _ ++ (1, u₁) ::
              aV.iF A B phi t₂
          rw [hsTail]
theorem Dr
    (w₁ w₂ : aV.ReducedWord A B)
    (heval : aV.eval A B phi w₁ =
      aV.eval A B phi w₂) :
    aV.signature A B w₁ =
      aV.signature A B w₂ := by
  rcases aV.vW A B phi w₁ with
    ⟨v₁, hv₁eval, hv₁sig⟩
  rcases aV.vW A B phi w₂ with
    ⟨v₂, hv₂eval, hv₂sig⟩
  have hv : aO.ReducedWord.eval A B phi v₁ =
      aO.ReducedWord.eval A B phi v₂ := by
    rw [hv₁eval, hv₂eval, heval]
  calc
    aV.signature A B w₁ =
        aV.iF A B phi v₁ := hv₁sig.symm
    _ = aV.iF A B phi v₂ :=
      GC A B phi v₁ v₂ hv
    _ = aV.signature A B w₂ := hv₂sig
end
end zB
end Undecidability
end
section
open Function
namespace Monoid.CoprodI
variable {ι : Type*} {M N : ι → Type*}
variable [∀ i, Group (M i)] [∀ i, Group (N i)]
private def NC (f : ∀ i, M i →* N i) : (Σ i, M i) → (Σ i, N i)
  | ⟨i, x⟩ => ⟨i, f i x⟩
private theorem Vh (f : ∀ i, M i →* N i)
    (hf : ∀ i, Injective (f i)) : Injective (NC f) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  refine Sigma.ext (x := ⟨i, x⟩) (y := ⟨i, y⟩) rfl ?_
  exact heq_of_eq (hf i (eq_of_heq (Sigma.ext_iff.mp h).2))
private def aae (f : ∀ i, M i →* N i) (hf : ∀ i, Injective (f i))
    (w : Word M) : Word N where
  toList := w.toList.map (NC f)
  ne_one := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨l', hl', rfl⟩
    rcases l' with ⟨i, x⟩
    simp only [NC]
    intro hx
    exact w.ne_one ⟨i, x⟩ hl' (hf i (hx.trans (f i).map_one.symm))
  chain_ne := by
    rw [List.isChain_map]
    exact w.chain_ne.imp fun a b hab h => hab (by simpa [NC] using h)
private theorem XP (f : ∀ i, M i →* N i)
    (hf : ∀ i, Injective (f i)) : Injective (aae f hf) := by
  intro u v huv
  apply Word.ext
  have h := congrArg Word.toList huv
  change u.toList.map (NC f) = v.toList.map (NC f) at h
  exact (List.map_injective_iff.mpr (Vh f hf))
    h
def Kj (f : ∀ i, M i →* N i) : CoprodI M →* CoprodI N :=
  lift fun i => (of : N i →* CoprodI N).comp (f i)
private theorem Yd (f : ∀ i, M i →* N i)
    (hf : ∀ i, Injective (f i)) (w : Word M) :
    (aae f hf w).prod = Kj f w.prod := by
  simp only [Word.prod, aae, List.map_map, map_list_prod]
  congr 1
theorem Kk (f : ∀ i, M i →* N i)
    [DecidableEq ι] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (N i)]
    (hf : ∀ i, Injective (f i)) : Injective (Kj f) := by
  intro x y hxy
  apply Word.equiv.injective
  apply XP f hf
  apply Word.equiv.symm.injective
  change (aae f hf (Word.equiv x)).prod =
    (aae f hf (Word.equiv y)).prod
  rw [Yd, Yd]
  have hx : (Word.equiv x).prod = x := Word.equiv.symm_apply_apply x
  have hy : (Word.equiv y).prod = y := Word.equiv.symm_apply_apply y
  simpa [hx, hy] using hxy
namespace NeWord
variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
def merge {i j l : I} (u : NeWord H i j) (v : NeWord H j l)
    (h : u.last * v.head ≠ 1) : NeWord H i l :=
  match u with
  | .singleton x hx => v.mulHead x (by simpa using h)
  | .append front hne tail =>
      .append front hne (merge tail v (by simpa using h))
@[simp] theorem merge_prod {i j l : I} (u : NeWord H i j)
    (v : NeWord H j l) (h : u.last * v.head ≠ 1) :
    (merge u v h).prod = u.prod * v.prod := by
  induction u with
  | singleton x hx => simp [merge]
  | append front hne tail _ ahi =>
      simp only [merge, append_prod, ahi, mul_assoc]
end NeWord
end Monoid.CoprodI
namespace FreeGroup
end FreeGroup
end
section
open Function
open Monoid
namespace Undecidability.aD
noncomputable section
abbrev Base := FreeGroup (Fin 2)
def d : Base := FreeGroup.of 0
def e : Base := FreeGroup.of 1
private def abt : Multiplicative ℤ →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (4 * Multiplicative.toAdd z)
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]
private theorem Xx : Injective abt := by
  intro x y h
  apply Multiplicative.toAdd.injective
  have h' := congrArg Multiplicative.toAdd h
  simp only [abt] at h'
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h'
private def Nm : FreeGroup Unit →* FreeGroup Unit :=
  FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom.comp
    (abt.comp FreeGroup.mulEquivIntOfUnique.toMonoidHom)
private theorem Ih : Injective Nm :=
  FreeGroup.mulEquivIntOfUnique.symm.injective.comp
    (Xx.comp FreeGroup.mulEquivIntOfUnique.injective)
private theorem Ie :
    Nm (FreeGroup.of ()) = FreeGroup.of () ^ 4 := by
  apply FreeGroup.mulEquivIntOfUnique.injective
  simp [Nm, abt, FreeGroup.mulEquivIntOfUnique,
    FreeGroup.equivIntOfUnique]
private def Nj : (i : Fin 2) → FreeGroup Unit →* FreeGroup Unit
  | 0 => MonoidHom.id _
  | 1 => Nm
private def Nk : (i : Fin 2) → FreeGroup Unit →* FreeGroup Unit
  | 0 => Nm
  | 1 => MonoidHom.id _
private theorem SI (i : Fin 2) : Injective (Nj i) := by
  fin_cases i
  · exact Function.injective_id
  · exact Ih
private theorem SJ (i : Fin 2) : Injective (Nk i) := by
  fin_cases i
  · exact Ih
  · exact Function.injective_id
private def kZ
    (f : (i : Fin 2) → FreeGroup Unit →* FreeGroup Unit) : Base →* Base :=
  freeGroupEquivCoprodI.symm.toMonoidHom.comp
    ((CoprodI.Kj f).comp freeGroupEquivCoprodI.toMonoidHom)
def alpha : Base →* Base := kZ Nj
def beta : Base →* Base := kZ Nk
theorem QG : Injective alpha :=
  freeGroupEquivCoprodI.symm.injective.comp
    ((CoprodI.Kk Nj SI).comp
      freeGroupEquivCoprodI.injective)
theorem TW : Injective beta :=
  freeGroupEquivCoprodI.symm.injective.comp
    ((CoprodI.Kk Nk SJ).comp
      freeGroupEquivCoprodI.injective)
@[simp] theorem afF : alpha d = d := by
  simp [alpha, d, kZ, Nj, CoprodI.Kj]
@[simp] theorem afG : alpha e = e ^ 4 := by
  simp [alpha, e, kZ, Nj, Ie,
    CoprodI.Kj]
@[simp] theorem agu : beta d = d ^ 4 := by
  simp [beta, d, kZ, Nk, Ie,
    CoprodI.Kj]
@[simp] theorem agv : beta e = e := by
  simp [beta, e, kZ, Nk, CoprodI.Kj]
theorem aaN : alpha = FreeGroup.lift ![d, e ^ 4] := by
  ext i
  fin_cases i
  · simpa [d] using afF
  · simpa [e] using afG
theorem abX : beta = FreeGroup.lift ![d ^ 4, e] := by
  ext i
  fin_cases i
  · simpa [d] using agu
  · simpa [e] using agv
abbrev A0 : Subgroup Base := alpha.range
abbrev B0 : Subgroup Base := beta.range
noncomputable def aeB : Base ≃* A0 := MonoidHom.ofInjective QG
noncomputable def ahC : Base ≃* B0 := MonoidHom.ofInjective TW
noncomputable def wX : A0 ≃* B0 :=
  aeB.symm.trans ahC
@[simp] theorem phi0_inA0 (x : Base) : wX (aeB x) = ahC x := by
  simp [wX]
@[simp] theorem coe_inA0 (x : Base) : (aeB x : Base) = alpha x :=
  MonoidHom.ofInjective_apply QG
@[simp] theorem coe_inB0 (x : Base) : (ahC x : Base) = beta x :=
  MonoidHom.ofInjective_apply TW
abbrev Lz := HNNExtension Base A0 B0 wX
def of0 : Base →* Lz := HNNExtension.of
def s1 : Lz := HNNExtension.t
theorem Jt : Injective of0 := HNNExtension.of_injective wX
theorem ZR : s1 * of0 d = of0 (d ^ 4) * s1 := by
  simpa [s1, of0] using
    (HNNExtension.t_mul_of (φ := wX) (aeB d))
theorem TJ : s1 * of0 (e ^ 4) = of0 e * s1 := by
  simpa [s1, of0] using
    (HNNExtension.t_mul_of (φ := wX) (aeB e))
theorem TI : of0 (d ^ 4) * s1 = s1 * of0 d :=
  ZR.symm
theorem ZQ : of0 e * s1 = s1 * of0 (e ^ 4) :=
  TJ.symm
abbrev A1 : Subgroup Lz := A0.map of0
abbrev B1 : Subgroup Lz := B0.map of0
noncomputable def aeS : A0 ≃* A1 :=
  A0.equivMapOfInjective of0 Jt
noncomputable def ahD : B0 ≃* B1 :=
  B0.equivMapOfInjective of0 Jt
noncomputable def agn : A1 ≃* B1 :=
  aeS.symm.trans (wX.trans ahD)
@[simp] theorem aeE (a : A0) : agn (aeS a) = ahD (wX a) := by
  simp [agn]
@[simp] theorem aeV (a : A0) : (aeS a : Lz) = of0 a :=
  Subgroup.coe_equivMapOfInjective_apply A0 of0 Jt a
@[simp] theorem aeW (b : B0) : (ahD b : Lz) = of0 b :=
  Subgroup.coe_equivMapOfInjective_apply B0 of0 Jt b
abbrev dL := HNNExtension Lz A1 B1 agn
def of1 : Lz →* dL := HNNExtension.of
def d3 : dL := of1 (of0 d)
def e3 : dL := of1 (of0 e)
def abT : dL := of1 s1
def ZK : dL := HNNExtension.t
theorem yT : d3 ^ 4 * abT = abT * d3 := by
  simpa [d3, abT, map_pow] using congrArg of1 TI
theorem Km : e3 * abT = abT * e3 ^ 4 := by
  simpa [e3, abT, map_pow] using congrArg of1 ZQ
theorem QY : ZK * d3 = d3 ^ 4 * ZK := by
  simpa [ZK, d3, of1] using
    (HNNExtension.t_mul_of (φ := agn) (aeS (aeB d)))
theorem Tf : ZK * e3 ^ 4 = e3 * ZK := by
  simpa [ZK, e3, of1, map_pow] using
    (HNNExtension.t_mul_of (φ := agn) (aeS (aeB e)))
theorem Iv : d3 ^ 4 * ZK = ZK * d3 :=
  QY.symm
theorem Kp : e3 * ZK = ZK * e3 ^ 4 :=
  Tf.symm
end
end Undecidability.aD
end
section
open Set
namespace Undecidability
namespace MZ
variable {G : Type*} [Group G]
variable {A B : Subgroup G} {phi : A ≃* B}
noncomputable def equivRangeOfInjective
    {H : Type*} [Group H] (f : H →* G) (hf : Function.Injective f) :
    H ≃* MonoidHom.range f :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hf,
      f.rangeRestrict_surjective⟩
noncomputable def aaM
    {H : Type*} [Group H] (f g : H →* G)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    MonoidHom.range f ≃* MonoidHom.range g :=
  (equivRangeOfInjective f hf).symm.trans (equivRangeOfInjective g hg)
@[simp]
theorem rangeEquiv_apply_range
    {H : Type*} [Group H] (f g : H →* G)
    (hf : Function.Injective f) (hg : Function.Injective g) (x : H) :
    ((aaM f g hf hg ⟨f x, ⟨x, rfl⟩⟩ : MonoidHom.range g) : G) =
      g x := by
  change g ((equivRangeOfInjective f hf).symm ⟨f x, ⟨x, rfl⟩⟩) = g x
  have hy : (equivRangeOfInjective f hf).symm ⟨f x, ⟨x, rfl⟩⟩ = x := by
    apply hf
    exact congrArg Subtype.val
      ((equivRangeOfInjective f hf).apply_symm_apply ⟨f x, ⟨x, rfl⟩⟩)
  exact congrArg g hy
def eo (H : Subgroup G) :
    Subgroup (HNNExtension G A B phi) :=
  Subgroup.closure
    ((↑(H.map (HNNExtension.of (A := A) (B := B) (φ := phi))) :
        Set (HNNExtension G A B phi)) ∪
      {HNNExtension.t (A := A) (B := B) (φ := phi)})
def congrHom
    {G' : Type*} [Group G'] {A' B' : Subgroup G'} {φ' : A' ≃* B'}
    (e : G ≃* G') (eA : A ≃* A') (eB : B ≃* B')
    (hA : ∀ a : A, (eA a : G') = e (a : G))
    (hB : ∀ b : B, (eB b : G') = e (b : G))
    (hφ : ∀ a : A, eB (phi a) = φ' (eA a)) :
    HNNExtension G A B phi →* HNNExtension G' A' B' φ' :=
  HNNExtension.lift
    ((HNNExtension.of (A := A') (B := B') (φ := φ')).comp e.toMonoidHom)
    (HNNExtension.t (A := A') (B := B') (φ := φ')) (by
      intro a
      have ht := HNNExtension.t_mul_of (φ := φ') (eA a)
      change
        HNNExtension.t * HNNExtension.of (e (a : G)) =
          HNNExtension.of (e (phi a : G)) * HNNExtension.t
      rw [← hA a, ← hB (phi a)]
      simpa [hφ a] using ht)
@[simp]
theorem congrHom_of
    {G' : Type*} [Group G'] {A' B' : Subgroup G'} {φ' : A' ≃* B'}
    (e : G ≃* G') (eA : A ≃* A') (eB : B ≃* B')
    (hA : ∀ a : A, (eA a : G') = e (a : G))
    (hB : ∀ b : B, (eB b : G') = e (b : G))
    (hφ : ∀ a : A, eB (phi a) = φ' (eA a)) (g : G) :
    congrHom e eA eB hA hB hφ
        (HNNExtension.of (A := A) (B := B) (φ := phi) g) =
      HNNExtension.of (A := A') (B := B') (φ := φ') (e g) := by
  simp [congrHom]
@[simp]
theorem congrHom_t
    {G' : Type*} [Group G'] {A' B' : Subgroup G'} {φ' : A' ≃* B'}
    (e : G ≃* G') (eA : A ≃* A') (eB : B ≃* B')
    (hA : ∀ a : A, (eA a : G') = e (a : G))
    (hB : ∀ b : B, (eB b : G') = e (b : G))
    (hφ : ∀ a : A, eB (phi a) = φ' (eA a)) :
    congrHom e eA eB hA hB hφ
        (HNNExtension.t (A := A) (B := B) (φ := phi)) =
      HNNExtension.t (A := A') (B := B') (φ := φ') := by
  simp [congrHom]
noncomputable def congr
    {G' : Type*} [Group G'] {A' B' : Subgroup G'} {φ' : A' ≃* B'}
    (e : G ≃* G') (eA : A ≃* A') (eB : B ≃* B')
    (hA : ∀ a : A, (eA a : G') = e (a : G))
    (hB : ∀ b : B, (eB b : G') = e (b : G))
    (hφ : ∀ a : A, eB (phi a) = φ' (eA a)) :
    HNNExtension G A B phi ≃* HNNExtension G' A' B' φ' := by
  let hA' : ∀ a' : A', (eA.symm a' : G) = e.symm (a' : G') := by
    intro a'
    apply e.injective
    rw [e.apply_symm_apply, ← hA (eA.symm a'), eA.apply_symm_apply]
  let hB' : ∀ b' : B', (eB.symm b' : G) = e.symm (b' : G') := by
    intro b'
    apply e.injective
    rw [e.apply_symm_apply, ← hB (eB.symm b'), eB.apply_symm_apply]
  let hφ' : ∀ a' : A', eB.symm (φ' a') = phi (eA.symm a') := by
    intro a'
    apply eB.injective
    rw [eB.apply_symm_apply, hφ (eA.symm a'), eA.apply_symm_apply]
  let f := congrHom e eA eB hA hB hφ
  let g := congrHom e.symm eA.symm eB.symm hA' hB' hφ'
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul f }
  · intro x
    have hgf : g.comp f = MonoidHom.id _ := by
      apply HNNExtension.hom_ext
      · ext z
        simp [f, g]
      · simp [f, g]
    exact DFunLike.congr_fun hgf x
  · intro x
    have hfg : f.comp g = MonoidHom.id _ := by
      apply HNNExtension.hom_ext
      · ext z
        simp [f, g]
      · simp [f, g]
    exact DFunLike.congr_fun hfg x
def og (H : Subgroup G) : Subgroup H :=
  A.comap H.subtype
def nO (H : Subgroup G) : Subgroup H :=
  B.comap H.subtype
def oC (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    og (A := A) H ≃* nO (B := B) H where
  toFun a :=
    ⟨⟨phi ⟨((a : H) : G), a.property⟩,
        (Qt ⟨((a : H) : G), a.property⟩).mp (a : H).property⟩,
      (phi ⟨((a : H) : G), a.property⟩).property⟩
  invFun b :=
    let bb : B := ⟨((b : H) : G), b.property⟩
    let aa : A := phi.symm bb
    ⟨⟨(aa : G), (Qt aa).mpr (by simp [bb, aa, (b : H).property])⟩,
      aa.property⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : A ↦ (x : G)) (phi.symm_apply_apply ⟨((a : H) : G), a.property⟩)
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : B ↦ (x : G)) (phi.apply_symm_apply ⟨((b : H) : G), b.property⟩)
  map_mul' a b := by
    refine Subtype.ext (Subtype.ext ?_)
    change
      (phi
          (⟨((a : H) : G) * ((b : H) : G),
            A.mul_mem a.property b.property⟩ : A) : G) = _
    let aa : A := ⟨((a : H) : G), a.property⟩
    let bb : A := ⟨((b : H) : G), b.property⟩
    exact congrArg (fun x : B ↦ (x : G)) (map_mul phi aa bb)
def gR (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    HNNExtension H (og (A := A) H) (nO (B := B) H)
        (oC H Qt) →*
      HNNExtension G A B phi :=
  HNNExtension.lift
    ((HNNExtension.of (A := A) (B := B) (φ := phi)).comp H.subtype)
    (HNNExtension.t (A := A) (B := B) (φ := phi)) (by
      intro a
      change HNNExtension.t * HNNExtension.of (((a : H) : G)) =
        HNNExtension.of
            ((((oC H Qt) a : nO (B := B) H) : H) : G) *
          HNNExtension.t
      simpa [oC] using HNNExtension.t_mul_of
        (φ := phi) (⟨((a : H) : G), a.property⟩ : A))
@[simp]
theorem Qy (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) (h : H) :
    gR H Qt (HNNExtension.of h) =
      HNNExtension.of (h : G) := by
  simp [gR]
@[simp]
theorem restrictedEmbedding_t (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    gR H Qt HNNExtension.t = HNNExtension.t := by
  simp [gR]
theorem zQ (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    MonoidHom.range (gR H Qt) =
      eo (A := A) (B := B) (phi := phi) H := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    induction y using HNNExtension.induction_on with
    | of h =>
        apply Subgroup.subset_closure
        left
        exact ⟨h, h.property, by simp⟩
    | t =>
        apply Subgroup.subset_closure
        exact Or.inr (Set.mem_singleton _)
    | mul x y hx hy => simpa using Subgroup.mul_mem _ hx hy
    | inv x hx => simpa using Subgroup.inv_mem _ hx
  · unfold eo
    rw [Subgroup.closure_le]
    rintro x (hx | rfl)
    · rcases hx with ⟨h, hh, rfl⟩
      exact ⟨HNNExtension.of (⟨h, hh⟩ : H), by simp⟩
    · exact ⟨HNNExtension.t, by simp⟩
private lemma Mx (H : Subgroup G) (u : ℤˣ) (h : H)
    (hh : (h : G) ∈ HNNExtension.toSubgroup A B u) :
    h ∈ HNNExtension.toSubgroup
      (og (A := A) H) (nO (B := B) H) u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · change ((h : G) ∈ A)
    simpa using hh
  · change ((h : G) ∈ B)
    simpa using hh
private def jP (H : Subgroup G)
    (w : HNNExtension.NormalWord.ReducedWord H
      (og (A := A) H) (nO (B := B) H)) :
    HNNExtension.NormalWord.ReducedWord G A B where
  head := (w.head : G)
  toList := w.toList.map (fun x ↦ (x.1, (x.2 : G)))
  chain := by
    rw [List.isChain_map]
    apply w.chain.imp
    intro a b hab hmem
    exact hab (Mx H a.1 a.2 hmem)
private lemma vq (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H)
    (w : HNNExtension.NormalWord.ReducedWord H
      (og (A := A) H) (nO (B := B) H)) :
    (jP (A := A) (B := B) H w).prod phi =
      gR H Qt (w.prod (oC H Qt)) := by
  simp only [HNNExtension.NormalWord.ReducedWord.prod,
    jP, List.map_map, map_mul, map_list_prod]
  congr 1
  induction w.toList with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp [gR]
private theorem Dq (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H)
    (y : HNNExtension H (og (A := A) H) (nO (B := B) H)
      (oC H Qt))
    (hy : gR H Qt y ∈
      MonoidHom.range (HNNExtension.of (A := A) (B := B) (φ := phi))) :
    ∃ h : H, y = HNNExtension.of h := by
  let psi := oC H Qt
  let : Nonempty (HNNExtension.NormalWord.TransversalPair H
      (og (A := A) H) (nO (B := B) H)) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d : HNNExtension.NormalWord.TransversalPair H
      (og (A := A) H) (nO (B := B) H) :=
    Classical.choice inferInstance
  let w : HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv psi d) y
  have hwy : w.toReducedWord.prod psi = y :=
    (HNNExtension.NormalWord.equiv psi d).symm_apply_apply y
  have ade :
      (jP (A := A) (B := B) H w.toReducedWord).prod phi ∈
        MonoidHom.range (HNNExtension.of (A := A) (B := B) (φ := phi)) := by
    rw [vq H Qt, hwy]
    exact hy
  have aga :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range phi
      (jP (A := A) (B := B) H w.toReducedWord) ade
  have hnil : w.toList = [] := by
    simpa [jP] using aga
  refine ⟨w.head, ?_⟩
  rw [← hwy]
  simp [HNNExtension.NormalWord.ReducedWord.prod, hnil]
theorem GJ (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    Function.Injective (gR H Qt) := by
  apply (injective_iff_map_eq_one (gR H Qt)).mpr
  intro y hy
  have aeA : gR H Qt y ∈
      MonoidHom.range
        (HNNExtension.of (A := A) (B := B) (φ := phi)) := by
    refine ⟨1, ?_⟩
    simpa using hy.symm
  rcases Dq H Qt y aeA with ⟨h, rfl⟩
  rw [Qy] at hy
  have hh : (h : G) = 1 := by
    apply HNNExtension.of_injective phi
    simpa using hy
  have hH : h = 1 := by
    apply Subtype.ext
    exact hh
  simp [hH]
noncomputable def jt (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H) :
    HNNExtension H (og (A := A) H) (nO (B := B) H)
        (oC H Qt) ≃*
      eo (A := A) (B := B) (phi := phi) H :=
  (MonoidHom.ofInjective (GJ H Qt)).trans
    (MulEquiv.subgroupCongr (zQ H Qt))
@[simp]
theorem oL (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H)
    (x : HNNExtension H (og (A := A) H)
      (nO (B := B) H) (oC H Qt)) :
    ((jt H Qt x :
        eo (A := A) (B := B) (phi := phi) H) :
      HNNExtension G A B phi) = gR H Qt x := by
  simp [jt,
    MonoidHom.ofInjective_apply, MulEquiv.subgroupCongr_apply]
theorem mK
    (H : Subgroup G)
    (Qt : ∀ a : A, (a : G) ∈ H ↔ (phi a : G) ∈ H)
    {x : HNNExtension G A B phi}
    (hx : x ∈ eo (A := A) (B := B) (phi := phi) H) :
    ∃ w : HNNExtension.NormalWord.ReducedWord G A B,
      w.prod phi = x ∧ w.head ∈ H ∧ ∀ p ∈ w.toList, p.2 ∈ H := by
  rw [← zQ H Qt] at hx
  rcases hx with ⟨y, rfl⟩
  let psi := oC H Qt
  let : Nonempty (HNNExtension.NormalWord.TransversalPair H
      (og (A := A) H) (nO (B := B) H)) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d : HNNExtension.NormalWord.TransversalPair H
      (og (A := A) H) (nO (B := B) H) :=
    Classical.choice inferInstance
  let w : HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv psi d) y
  let wm := jP (A := A) (B := B) H w.toReducedWord
  refine ⟨wm, ?_, ?_, ?_⟩
  · rw [vq H Qt]
    exact congrArg (gR H Qt)
      ((HNNExtension.NormalWord.equiv psi d).symm_apply_apply y)
  · exact w.head.property
  · intro p hp
    dsimp [wm, jP] at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact q.2.property
abbrev oZ (G : Type*) [Group G] (C : Subgroup G) :=
  HNNExtension G C C (MulEquiv.refl C)
def aR (C : Subgroup G) : G →* oZ G C :=
  HNNExtension.of
def bR (C : Subgroup G) : oZ G C :=
  HNNExtension.t
theorem jg (C : Subgroup G) (g : G) :
    Commute (aR C g) (bR C) ↔ g ∈ C := by
  constructor
  · intro hcomm
    let w₁ : HNNExtension.NormalWord.ReducedWord G C C :=
      { head := g
        toList := [(1, 1)]
        chain := List.isChain_singleton _ }
    let w₂ : HNNExtension.NormalWord.ReducedWord G C C :=
      { head := 1
        toList := [(1, g)]
        chain := List.isChain_singleton _ }
    have hprod : w₁.prod (MulEquiv.refl C) = w₂.prod (MulEquiv.refl C) := by
      simpa [w₁, w₂, HNNExtension.NormalWord.ReducedWord.prod,
        aR, bR] using hcomm.eq
    have agD :=
      (HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
        (MulEquiv.refl C) hprod).2 (1 : ℤˣ) (by simp [w₁])
    have hinv : g⁻¹ ∈ C := by simpa [w₁, w₂] using agD
    simpa using C.inv_mem hinv
  · intro hg
    let c : C := ⟨g, hg⟩
    have h := HNNExtension.t_mul_of (φ := MulEquiv.refl C) c
    show aR C g * bR C =
      bR C * aR C g
    simpa [aR, bR, c] using h.symm
def cW (C : Subgroup G) (P : G) : oZ G C :=
  aR C P⁻¹ * bR C * aR C P
def nI
    {E : Type*} [Group E] (H : Subgroup E) (u : E) : Subgroup E :=
  Subgroup.closure ((H : Set E) ∪ {u})
private def iJ (A C : Subgroup G) (P : G) : Subgroup A :=
  C.comap ((MulAut.conj P).toMonoidHom.comp A.subtype)
private def gP (A C : Subgroup G) (P : G) :
    oZ A (iJ A C P) →* oZ G C :=
  HNNExtension.lift
    ((aR C).comp A.subtype) (cW C P) (by
      intro a
      let c : C := ⟨P * ((a : iJ A C P) : A) * P⁻¹, a.property⟩
      have hc : (aR C (c : G)) * bR C =
          bR C * aR C (c : G) := by
        simpa [aR, bR] using
          HNNExtension.of_mul_t (φ := MulEquiv.refl C) c
      let aG : G := (((a : iJ A C P) : A) : G)
      change
        (aR C P⁻¹ * bR C * aR C P) *
            aR C aG =
          aR C aG *
            (aR C P⁻¹ * bR C * aR C P)
      have hPa : P * aG = (c : G) * P := by
        dsimp [aG, c]
        simp
      have agz : P⁻¹ * (c : G) = aG * P⁻¹ := by
        dsimp [aG, c]
        simp [mul_assoc]
      calc
        _ = aR C P⁻¹ * bR C *
              (aR C P * aR C aG) := by simp [mul_assoc]
        _ = aR C P⁻¹ * bR C *
              aR C (P * aG) := by
                rw [map_mul (aR C) P aG]
        _ = aR C P⁻¹ * bR C *
              aR C ((c : G) * P) := by rw [hPa]
        _ = aR C P⁻¹ * bR C *
              (aR C (c : G) * aR C P) := by
                rw [map_mul (aR C) (c : G) P]
        _ = aR C P⁻¹ *
              (bR C * aR C (c : G)) *
                aR C P := by simp [mul_assoc]
        _ = aR C P⁻¹ *
              (aR C (c : G) * bR C) *
                aR C P := by rw [hc]
        _ = (aR C P⁻¹ * aR C (c : G)) *
              bR C * aR C P := by simp [mul_assoc]
        _ = aR C (P⁻¹ * (c : G)) *
              bR C * aR C P := by
                rw [map_mul (aR C) P⁻¹ (c : G)]
        _ = aR C (aG * P⁻¹) *
              bR C * aR C P := by rw [agz]
        _ = (aR C aG * aR C P⁻¹) *
              bR C * aR C P := by
                rw [map_mul (aR C) aG P⁻¹]
        _ = aR C aG *
              (aR C P⁻¹ * bR C *
                aR C P) := by simp [mul_assoc])
@[simp]
private theorem Ql (A C : Subgroup G) (P : G) (a : A) :
    gP A C P (HNNExtension.of a) = aR C (a : G) := by
  simp [gP]
@[simp]
private theorem conjugatedEmbedding_t (A C : Subgroup G) (P : G) :
    gP A C P HNNExtension.t = cW C P := by
  simp [gP]
private theorem Me (A C : Subgroup G) (P : G) :
    MonoidHom.range (gP A C P) =
      nI (A.map (aR C)) (cW C P) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    induction y using HNNExtension.induction_on with
    | of a =>
        apply Subgroup.subset_closure
        exact Or.inl ⟨a, a.property, by simp⟩
    | t =>
        apply Subgroup.subset_closure
        exact Or.inr (Set.mem_singleton _)
    | mul x y hx hy => simpa using Subgroup.mul_mem _ hx hy
    | inv x hx => simpa using Subgroup.inv_mem _ hx
  · unfold nI
    rw [Subgroup.closure_le]
    rintro x (hx | rfl)
    · rcases hx with ⟨a, ha, rfl⟩
      exact ⟨HNNExtension.of (⟨a, ha⟩ : A), by simp⟩
    · exact ⟨HNNExtension.t, by simp⟩
private def oA (P : G) : List (ℤˣ × A) → List (ℤˣ × G)
  | [] => []
  | [x] => [(x.1, P * (x.2 : G))]
  | x :: y :: xs =>
      (x.1, P * (x.2 : G) * P⁻¹) :: oA P (y :: xs)
private lemma xZ (C : Subgroup G) (P : G) (u : ℤˣ) :
    cW C P ^ (u : ℤ) =
      aR C P⁻¹ * bR C ^ (u : ℤ) *
        aR C P := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [cW, mul_assoc]
private lemma UA (A C : Subgroup G) (P : G)
    (l : List (ℤˣ × A)) (hl : l ≠ []) :
    ((oA P l).map
        (fun p => bR C ^ (p.1 : ℤ) * aR C p.2)).prod =
      aR C P * gP A C P
        ((l.map (fun p => HNNExtension.t ^ (p.1 : ℤ) * HNNExtension.of p.2)).prod) := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [oA, gP, xZ,
            map_mul, mul_assoc]
      | cons y ys =>
          have htail : y :: ys ≠ [] := by simp
          simp only [oA, List.map_cons, List.prod_cons]
          rw [ih htail]
          simp [gP, xZ, map_mul, mul_assoc]
private lemma qH {E : Type*} [Group E]
    (K : Subgroup E) (u : ℤˣ) :
    HNNExtension.toSubgroup K K u = K := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
private lemma SK (A C : Subgroup G) (P : G)
    (l : List (ℤˣ × A))
    (hchain : l.IsChain (fun a b =>
      a.2 ∈ HNNExtension.toSubgroup (iJ A C P)
        (iJ A C P) a.1 → a.1 = b.1)) :
    (oA P l).IsChain (fun a b =>
      a.2 ∈ HNNExtension.toSubgroup C C a.1 → a.1 = b.1) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons x xs ih =>
      cases xs with
      | nil =>
          change [(x.1, P * (x.2 : G))].IsChain (fun a b =>
            a.2 ∈ HNNExtension.toSubgroup C C a.1 → a.1 = b.1)
          exact List.isChain_singleton _
      | cons y ys =>
          apply List.IsChain.cons
          · exact ih (List.isChain_cons.1 hchain).2
          · intro z hz hmem
            have ahB : z.1 = y.1 := by
              cases ys <;> simp [oA] at hz
              · exact (congrArg Prod.fst hz).symm
              · exact (congrArg Prod.fst hz).symm
            have hxmem : x.2 ∈ iJ A C P := by
              change P * (x.2 : G) * P⁻¹ ∈ C
              rw [← qH C x.1]
              exact hmem
            have ahf : x.2 ∈ HNNExtension.toSubgroup
                (iJ A C P) (iJ A C P) x.1 := by
              simpa [qH] using hxmem
            have hxy := (List.isChain_cons.1 hchain).1 y (by simp) ahf
            exact hxy.trans ahB.symm
private def qO (A C : Subgroup G) (P : G)
    (w : HNNExtension.NormalWord.ReducedWord A
      (iJ A C P) (iJ A C P)) :
    HNNExtension.NormalWord.ReducedWord G C C where
  head := ((w.head : A) : G) * P⁻¹
  toList := oA P w.toList
  chain := SK A C P w.toList w.chain
private lemma Ld (A C : Subgroup G) (P : G)
    (w : HNNExtension.NormalWord.ReducedWord A
      (iJ A C P) (iJ A C P))
    (hne : w.toList ≠ []) :
    (qO A C P w).prod (MulEquiv.refl C) =
      gP A C P (w.prod (MulEquiv.refl (iJ A C P))) := by
  change
    aR C (((w.head : A) : G) * P⁻¹) *
        ((oA P w.toList).map
          (fun p => bR C ^ (p.1 : ℤ) * aR C p.2)).prod =
      gP A C P
        (HNNExtension.of w.head *
          (w.toList.map
            (fun p => HNNExtension.t ^ (p.1 : ℤ) * HNNExtension.of p.2)).prod)
  rw [UA A C P w.toList hne]
  simp [gP, aR, map_mul, mul_assoc]
theorem Gv (C : Subgroup G) (q : G) :
    cW C q ∉ MonoidHom.range (aR C) := by
  intro hbase
  let w : HNNExtension.NormalWord.ReducedWord G C C :=
    { head := q⁻¹
      toList := [(1, q)]
      chain := List.isChain_singleton _ }
  have ahd : w.prod (MulEquiv.refl C) = cW C q := by
    simp [w, HNNExtension.NormalWord.ReducedWord.prod, cW,
      aR, bR, mul_assoc]
  have ahb : w.prod (MulEquiv.refl C) ∈
      MonoidHom.range (aR C) := by
    rwa [ahd]
  have hnil :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
      (MulEquiv.refl C) w ahb
  simp [w] at hnil
theorem qz
    (A C : Subgroup G) (P Q : G)
    (hQ : cW C Q ∈
      nI (A.map (aR C)) (cW C P)) :
    ∃ c : C, ∃ a : A, P = (c : G) * Q * (a : G) := by
  rw [← Me A C P] at hQ
  rcases hQ with ⟨y, hy⟩
  let K := iJ A C P
  let : Nonempty (HNNExtension.NormalWord.TransversalPair A K K) :=
    HNNExtension.NormalWord.TransversalPair.nonempty _ _ _
  let d : HNNExtension.NormalWord.TransversalPair A K K :=
    Classical.choice inferInstance
  let w : HNNExtension.NormalWord d :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d) y
  have hwy : w.toReducedWord.prod (MulEquiv.refl K) = y :=
    (HNNExtension.NormalWord.equiv (MulEquiv.refl K) d).symm_apply_apply y
  have hne : w.toList ≠ [] := by
    intro hnil
    have aeA : gP A C P y ∈
        MonoidHom.range (aR C) := by
      refine ⟨(w.head : A), ?_⟩
      rw [← hwy]
      simp only [HNNExtension.NormalWord.ReducedWord.prod, hnil,
        List.map_nil, List.prod_nil, mul_one]
      exact (Ql A C P w.head).symm
    exact Gv C Q (hy ▸ aeA)
  let wm := qO A C P w.toReducedWord
  let afq : HNNExtension.NormalWord.ReducedWord G C C :=
    { head := Q⁻¹
      toList := [(1, Q)]
      chain := List.isChain_singleton _ }
  have hwm : wm.prod (MulEquiv.refl C) =
      gP A C P y := by
    dsimp [wm]
    rw [Ld A C P w.toReducedWord hne, hwy]
  have agT : afq.prod (MulEquiv.refl C) = cW C Q := by
    simp [afq, HNNExtension.NormalWord.ReducedWord.prod,
      cW, aR, bR, mul_assoc]
  have hprod : wm.prod (MulEquiv.refl C) =
      afq.prod (MulEquiv.refl C) := hwm.trans (hy.trans agT.symm)
  have afb := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq
    (MulEquiv.refl C) hprod
  cases hlist : w.toList with
  | nil => exact (hne hlist).elim
  | cons p xs =>
      rcases p with ⟨u, aTail⟩
      have hu : u ∈ Option.map Prod.fst wm.toList.head? := by
        dsimp [wm, qO]
        rw [hlist]
        cases xs <;> simp [oA]
      have afR := afb.2 u hu
      have hdelta : (((w.head : A) : G) * P⁻¹)⁻¹ * Q⁻¹ ∈ C := by
        simpa [afq, wm, qO, qH]
          using afR
      let c : C := ⟨(((w.head : A) : G) * P⁻¹)⁻¹ * Q⁻¹, hdelta⟩
      refine ⟨c, w.head, ?_⟩
      dsimp [c]
      simp [mul_assoc]
end MZ
end Undecidability
end
section
open Function
namespace Undecidability
namespace bY
noncomputable section
open aD
open MZ
abbrev lB := Fin 2 ⊕ Fin 3
def dM (beta : Fin 2) : dL :=
  if beta = 0 then abT else ZK
def aP (w : List (Fin 2)) : dL :=
  Thue.bD abT ZK w
def a3 (datum : Thue.aF) (i : Fin 3) : dL :=
  d3 ^ (i.val + 1) * aP (datum.F i) * e3 ^ (i.val + 1)
def b3 (datum : Thue.aF) (i : Fin 3) : dL :=
  d3 ^ (i.val + 1) * aP (datum.E i) * e3 ^ (i.val + 1)
def mO (datum : Thue.aF) : lB → dL
  | .inl beta => dM beta
  | .inr i => a3 datum i
def nQ (datum : Thue.aF) : lB → dL
  | .inl beta => dM beta
  | .inr i => b3 datum i
def uLift (datum : Thue.aF) : FreeGroup lB →* dL :=
  FreeGroup.lift (mO datum)
def zR (datum : Thue.aF) : FreeGroup lB →* dL :=
  FreeGroup.lift (nQ datum)
structure aY (datum : Thue.aF) : Prop where
  u_injective : Function.Injective (uLift datum)
  aad : Function.Injective (zR datum)
abbrev U (datum : Thue.aF) : Subgroup dL :=
  MonoidHom.range (uLift datum)
abbrev V (datum : Thue.aF) : Subgroup dL :=
  MonoidHom.range (zR datum)
def jC (datum : Thue.aF) (hfree : aY datum) :
    U datum ≃* V datum :=
  aaM (uLift datum) (zR datum)
    hfree.u_injective hfree.aad
@[simp]
theorem QK (datum : Thue.aF)
    (hfree : aY datum) (q : lB) :
    ((jC datum hfree
        ⟨mO datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩ : V datum) : dL) =
      nQ datum q := by
  let source : U datum :=
    ⟨mO datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩
  let canonical : U datum :=
    ⟨uLift datum (FreeGroup.of q), ⟨FreeGroup.of q, rfl⟩⟩
  have hsource : source = canonical := by
    apply Subtype.ext
    simp [source, canonical, uLift]
  change ((jC datum hfree source : V datum) : dL) = _
  rw [hsource]
  change zR datum
      ((equivRangeOfInjective (uLift datum) hfree.u_injective).symm canonical) =
    nQ datum q
  have hy :
      (equivRangeOfInjective (uLift datum) hfree.u_injective).symm canonical =
        FreeGroup.of q := by
    apply hfree.u_injective
    exact congrArg Subtype.val
      ((equivRangeOfInjective (uLift datum) hfree.u_injective).apply_symm_apply
        canonical)
  rw [hy]
  simp [zR]
abbrev oH (datum : Thue.aF) (hfree : aY datum) :=
  HNNExtension dL (U datum) (V datum) (jC datum hfree)
def of3 (datum : Thue.aF) (hfree : aY datum) :
    dL →* oH datum hfree :=
  HNNExtension.of
def c (datum : Thue.aF) (hfree : aY datum) :
    oH datum hfree :=
  (HNNExtension.t : oH datum hfree)⁻¹
theorem abB (datum : Thue.aF)
    (hfree : aY datum) :
    Function.Injective (of3 datum hfree) :=
  HNNExtension.of_injective (jC datum hfree)
theorem LD (datum : Thue.aF)
    (hfree : aY datum) (q : lB) :
    (c datum hfree)⁻¹ * of3 datum hfree (mO datum q) * c datum hfree =
      of3 datum hfree (nQ datum q) := by
  let uq : U datum :=
    ⟨mO datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩
  have ht := HNNExtension.t_mul_of (φ := jC datum hfree) uq
  change HNNExtension.t * HNNExtension.of (mO datum q) * HNNExtension.t⁻¹ =
    HNNExtension.of (nQ datum q)
  rw [ht]
  simp [uq, QK]
theorem Nd (datum : Thue.aF)
    (hfree : aY datum) (beta : Fin 2) :
    Commute (of3 datum hfree (dM beta)) (c datum hfree) := by
  rw [commute_iff_eq]
  have h := LD datum hfree (Sum.inl beta)
  change (c datum hfree)⁻¹ * of3 datum hfree (dM beta) * c datum hfree =
    of3 datum hfree (dM beta) at h
  have hc := congrArg (fun x => c datum hfree * x) h
  simpa [mul_assoc] using hc
theorem acd (datum : Thue.aF)
    (hfree : aY datum) (i : Fin 3) :
    (c datum hfree)⁻¹ * of3 datum hfree (a3 datum i) * c datum hfree =
      of3 datum hfree (b3 datum i) := by
  simpa [mO, nQ] using
    LD datum hfree (Sum.inr i)
def pO : Lz →* FreeGroup (Fin 2) :=
  HNNExtension.lift (1 : Base →* FreeGroup (Fin 2)) (FreeGroup.of 0) (by
    intro a
    simp)
@[simp]
theorem stableProjection1_of0 (x : Base) :
    pO (of0 x) = 1 := by
  simp [pO, of0]
@[simp]
theorem stableProjection1_s1 :
    pO s1 = FreeGroup.of (0 : Fin 2) := by
  simp [pO, s1]
def fD : dL →* FreeGroup (Fin 2) :=
  HNNExtension.lift pO (FreeGroup.of 1) (by
    intro a
    let a0 : A0 := aeS.symm a
    have ha : a = aeS a0 := (aeS.apply_symm_apply a).symm
    rw [ha, aeE]
    simp [pO, of0, aeV, aeW])
@[simp]
theorem stableProjection3_d : fD d3 = 1 := by
  simp [fD, d3, of1]
@[simp]
theorem VF : fD e3 = 1 := by
  simp [fD, e3, of1]
@[simp]
theorem stableProjection3_s1 :
    fD abT = FreeGroup.of (0 : Fin 2) := by
  simp [fD, abT, of1]
@[simp]
theorem stableProjection3_s2 :
    fD ZK = FreeGroup.of (1 : Fin 2) := by
  simp [fD, ZK]
def kF (w : List (Fin 2)) : FreeGroup (Fin 2) :=
  FreeGroup.mk (w.map fun i => (i, true))
theorem Iz (w : List (Fin 2)) :
    kF w =
      Thue.bD (FreeGroup.of 0) (FreeGroup.of 1) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      calc
        kF (i :: w) = FreeGroup.of i * kF w := by
          simp only [kF, List.map_cons]
          change FreeGroup.mk ((i, true) :: w.map fun k => (k, true)) =
            FreeGroup.mk [(i, true)] * FreeGroup.mk (w.map fun k => (k, true))
          rw [FreeGroup.mul_mk]
          rfl
        _ = FreeGroup.of i *
              Thue.bD (FreeGroup.of 0) (FreeGroup.of 1) w := by
          rw [ih]
        _ = Thue.bD (FreeGroup.of 0) (FreeGroup.of 1) (i :: w) := by
          fin_cases i <;> simp [Thue.bD]
theorem lC (w : List (Fin 2)) :
    fD (aP w) = kF w := by
  induction w with
  | nil => exact FreeGroup.one_eq_mk
  | cons i w ih =>
      have hcons : aP (i :: w) =
          (if i = 0 then abT else ZK) * aP w := by
        simp [aP, Thue.bD]
      rw [hcons, map_mul, ih]
      rw [Iz, Iz]
      fin_cases i <;> simp [Thue.bD]
private theorem Dh (w : List (Fin 2)) :
    FreeGroup.IsReduced (w.map fun i => (i, true)) := by
  induction w with
  | nil => simp [FreeGroup.IsReduced]
  | cons i w ih =>
      cases w with
      | nil => simp [FreeGroup.IsReduced]
      | cons j w =>
          change List.IsChain (fun a b : Fin 2 × Bool =>
            a.1 = b.1 → a.2 = b.2)
              ((i, true) :: (j, true) :: w.map fun k => (k, true))
          rw [List.isChain_cons]
          exact ⟨by simp, ih⟩
theorem oa : Function.Injective kF := by
  intro u v huv
  have aex := FreeGroup.reduce.sound huv
  have hu := (Dh u).reduce_eq
  have hv := (Dh v).reduce_eq
  rw [hu, hv] at aex
  have hinj : Function.Injective (fun i : Fin 2 => (i, true)) := by
    intro i j h
    exact congrArg Prod.fst h
  exact hinj.list_map aex
def DE3 : Subgroup dL :=
  Subgroup.closure ({d3, e3} : Set dL)
theorem Fv :
    DE3 ≤ MonoidHom.ker fD := by
  rw [DE3, Subgroup.closure_le]
  intro x hx
  rcases hx with (rfl | hx)
  · simp
  · simpa only [Set.mem_singleton_iff] using hx ▸ VF
theorem abw
    (P Q : List (Fin 2)) (L R : dL)
    (hL : L ∈ DE3) (hR : R ∈ DE3)
    (heq : (aP P)⁻¹ * L * aP Q * R = 1) :
    P = Q := by
  have hmap := congrArg fD heq
  have hL1 : fD L = 1 := Fv hL
  have hR1 : fD R = 1 := Fv hR
  simp only [map_mul, map_inv, map_one, lC,
    hL1, hR1, mul_one] at hmap
  have hpq : kF P = kF Q :=
    inv_mul_eq_one.mp hmap
  exact oa hpq
def kL : Subgroup dL :=
  Subgroup.closure ({d3} : Set dL)
def wJ : Subgroup dL :=
  Subgroup.closure ({e3} : Set dL)
theorem Mh : kL ≤ DE3 := by
  rw [kL, Subgroup.closure_le, Set.singleton_subset_iff]
  exact Subgroup.subset_closure (by simp)
theorem Ml : wJ ≤ DE3 := by
  rw [wJ, Subgroup.closure_le, Set.singleton_subset_iff]
  exact Subgroup.subset_closure (by simp)
abbrev Fp (datum : Thue.aF)
    (_hfree : aY datum) :=
  HNNExtension.NormalWord.ReducedWord dL (U datum) (V datum)
structure jM (datum : Thue.aF)
    (hfree : aY datum) where
  word : Fp datum hfree
  head_mem : word.head ∈ kL
  coeff_mem : ∀ p ∈ word.toList, p.2 ∈ kL
structure jW (datum : Thue.aF)
    (hfree : aY datum) where
  word : Fp datum hfree
  head_mem : word.head ∈ wJ
  coeff_mem : ∀ p ∈ word.toList, p.2 ∈ wJ
def sW (datum : Thue.aF) (hfree : aY datum)
    (L : jM datum hfree) : oH datum hfree :=
  L.word.prod (jC datum hfree)
def qM (datum : Thue.aF) (hfree : aY datum)
    (R : jW datum hfree) : oH datum hfree :=
  R.word.prod (jC datum hfree)
def kd (datum : Thue.aF) (hfree : aY datum)
    (w : List (Fin 2)) : oH datum hfree :=
  of3 datum hfree (aP w)
def jd (datum : Thue.aF)
    (hfree : aY datum) (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree) : Prop :=
  (kd datum hfree P)⁻¹ * sW datum hfree L *
      kd datum hfree Q * qM datum hfree R = 1
def Cc (datum : Thue.aF)
    (hfree : aY datum) : Prop :=
  ∀ (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree),
    jd datum hfree P Q L R →
      cV (Thue.lQ datum.F datum.E) Q P
theorem Kr
    (datum : Thue.aF) (hfree : aY datum)
    (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree)
    (adC : L.word.toList = []) (abl : R.word.toList = [])
    (heq : jd datum hfree P Q L R) :
    cV (Thue.lQ datum.F datum.E) Q P := by
  have hbase :
      (aP P)⁻¹ * L.word.head * aP Q * R.word.head = 1 := by
    apply abB datum hfree
    simpa [jd, kd, sW, qM,
      HNNExtension.NormalWord.ReducedWord.prod, adC, abl,
      map_mul, map_inv, of3] using heq
  have hPQ : P = Q :=
    abw P Q L.word.head R.word.head
      (Mh L.head_mem) (Ml R.head_mem) hbase
  subst P
  exact Relation.ReflTransGen.refl
def CD (datum : Thue.aF) (hfree : aY datum) :
    Subgroup (oH datum hfree) :=
  Subgroup.closure
    ({c datum hfree, of3 datum hfree d3} : Set (oH datum hfree))
def CE (datum : Thue.aF) (hfree : aY datum) :
    Subgroup (oH datum hfree) :=
  Subgroup.closure
    ({c datum hfree, of3 datum hfree e3} : Set (oH datum hfree))
theorem Lg
    {G : Type*} [Group G] (P L Q R : G) :
    P⁻¹ * L * Q * R = 1 ↔ P = L * Q * R := by
  constructor
  · intro h
    apply inv_mul_eq_one.mp
    simpa only [mul_assoc] using h
  · intro h
    rw [h]
    group
theorem RO
    (datum : Thue.aF) (l r : List (Fin 2)) (i : Fin 3) :
    dQ (Thue.lQ datum.F datum.E)
      (l ++ datum.F i ++ r) (l ++ datum.E i ++ r) := by
  refine ⟨l, r, datum.F i, datum.E i, ⟨i, rfl⟩, ?_⟩
  exact Or.inl ⟨rfl, rfl⟩
theorem Qz
    (datum : Thue.aF) (l r : List (Fin 2)) (i : Fin 3) :
    dQ (Thue.lQ datum.F datum.E)
      (l ++ datum.E i ++ r) (l ++ datum.F i ++ r) := by
  refine ⟨l, r, datum.F i, datum.E i, ⟨i, rfl⟩, ?_⟩
  exact Or.inr ⟨rfl, rfl⟩
def eO
    (datum : Thue.aF) (hfree : aY datum)
    (L : jM datum hfree) (R : jW datum hfree) : ℕ :=
  L.word.toList.length + R.word.toList.length
def TQ (datum : Thue.aF)
    (hfree : aY datum) : Prop :=
  ∀ (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree),
    jd datum hfree P Q L R →
      eO datum hfree L R = 0 ∨
        ∃ (Q' : List (Fin 2))
          (L' : jM datum hfree) (R' : jW datum hfree),
          cV (Thue.lQ datum.F datum.E) Q Q' ∧
          jd datum hfree P Q' L' R' ∧
          eO datum hfree L' R' <
            eO datum hfree L R
theorem Ep
    (datum : Thue.aF) (hfree : aY datum)
    (agQ : TQ datum hfree) :
    Cc datum hfree := by
  intro P Q L R heq
  generalize hn : eO datum hfree L R = n
  induction n using Nat.strong_induction_on generalizing Q L R with
  | h n ih =>
      rcases agQ P Q L R heq with hzero | hstep
      · have hsum : L.word.toList.length + R.word.toList.length = 0 := by
          simpa [eO] using hzero
        have agM := Nat.add_eq_zero_iff.mp hsum
        have adC : L.word.toList = [] :=
          List.eq_nil_of_length_eq_zero agM.1
        have abl : R.word.toList = [] :=
          List.eq_nil_of_length_eq_zero agM.2
        exact Kr datum hfree P Q L R adC abl heq
      · rcases hstep with ⟨Q', L', R', hQQ', heq', hlt⟩
        apply hQQ'.trans
        have hlt' : eO datum hfree L' R' < n := by
          simpa [hn] using hlt
        exact ih (eO datum hfree L' R') hlt'
          Q' L' R' heq' rfl
def abZ (datum : Thue.aF) (hfree : aY datum) :
    oH datum hfree →* Multiplicative ℤ :=
  HNNExtension.lift (1 : dL →* Multiplicative ℤ)
    (Multiplicative.ofAdd 1) (by intro a; simp)
@[simp]
theorem cExponent_c
    (datum : Thue.aF) (hfree : aY datum) :
    abZ datum hfree (c datum hfree) =
      Multiplicative.ofAdd (-1) := by
  simp [c, abZ]
end
end bY
end Undecidability
end
section
namespace Undecidability
namespace vQ
open bY
noncomputable section
private abbrev IQ (datum : Thue.aF)
    (_hfree : aY datum) :=
  fun a b : ℤˣ × aD.dL =>
    a.2 ∈ HNNExtension.toSubgroup (U datum) (V datum) a.1 → a.1 = b.1
private theorem oE
    (datum : Thue.aF) (hfree : aY datum)
    (pre : List (ℤˣ × aD.dL))
    (u : ℤˣ) (a x : aD.dL)
    (hchain : (pre ++ [(u, a)]).IsChain (IQ datum hfree)) :
    (pre ++ [(u, x)]).IsChain (IQ datum hfree) := by
  rw [List.isChain_append] at hchain ⊢
  refine ⟨hchain.1, by simp, ?_⟩
  intro p hp q hq
  have hq' : q = (u, x) := by simpa using hq.symm
  subst q
  have hold := hchain.2.2 p hp (u, a) (by simp)
  exact hold
private theorem aaf
    (datum : Thue.aF) (hfree : aY datum)
    (pre : List (ℤˣ × aD.dL))
    (u : ℤˣ) (a x : aD.dL)
    (v : ℤˣ) (b : aD.dL)
    (tail : List (ℤˣ × aD.dL))
    (hleft : (pre ++ [(u, a)]).IsChain (IQ datum hfree))
    (hright : ((v, b) :: tail).IsChain (IQ datum hfree))
    (Zk : x ∈ HNNExtension.toSubgroup (U datum) (V datum) u → u = v) :
    (pre ++ (u, x) :: (v, b) :: tail).IsChain (IQ datum hfree) := by
  rw [show pre ++ (u, x) :: (v, b) :: tail =
      (pre ++ [(u, x)]) ++ ((v, b) :: tail) by simp]
  apply List.IsChain.append
  · exact oE datum hfree pre u a x hleft
  · exact hright
  · intro p hp q hq
    have hp' : p = (u, x) := by simpa using hp.symm
    have hq' : q = (v, b) := by simpa using hq.symm
    subst p
    subst q
    exact Zk
theorem Rk
    (datum : Thue.aF) (hfree : aY datum)
    (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree)
    (heq : jd datum hfree P Q L R)
    (jO : eO datum hfree L R ≠ 0) :
    ∃ (pre : List (ℤˣ × aD.dL))
      (u : ℤˣ) (a : aD.dL)
      (v : ℤˣ) (b : aD.dL)
      (tail : List (ℤˣ × aD.dL)),
      L.word.toList = pre ++ [(u, a)] ∧
      R.word.toList = (v, b) :: tail ∧
      a * aP Q * R.word.head ∈
        HNNExtension.toSubgroup (U datum) (V datum) u ∧
      v = -u := by
  have ahH : L.word.toList ≠ [] := by
    intro adC
    by_cases abl : R.word.toList = []
    · apply jO
      simp [eO, adC, abl]
    · let combined : Fp datum hfree :=
        { head := (aP P)⁻¹ * L.word.head * aP Q * R.word.head
          toList := R.word.toList
          chain := R.word.chain }
      have hprod : combined.prod (jC datum hfree) = 1 := by
        simpa [combined, jd, kd, sW, qM,
          HNNExtension.NormalWord.ReducedWord.prod, adC, of3, map_mul,
          map_inv, mul_assoc] using heq
      have hbase : combined.prod (jC datum hfree) ∈
          MonoidHom.range (of3 datum hfree) := ⟨1, by simp [hprod, of3]⟩
      have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        (jC datum hfree) combined hbase
      exact abl (by simpa [combined] using hnil)
  have ahK : R.word.toList ≠ [] := by
    intro abl
    cases hrev : L.word.toList.reverse with
    | nil =>
      apply ahH
      exact List.reverse_eq_nil_iff.mp hrev
    | cons last aeG =>
      let pre := aeG.reverse
      have aaI : L.word.toList = pre ++ [last] := by
        dsimp [pre]
        rw [← List.reverse_inj]
        simp [hrev]
      let combined : Fp datum hfree :=
        { head := (aP P)⁻¹ * L.word.head
          toList := pre ++
            [(last.1, last.2 * aP Q * R.word.head)]
          chain := oE datum hfree pre last.1
            last.2 (last.2 * aP Q * R.word.head) (by
              simpa [aaI] using L.word.chain) }
      have hprod : combined.prod (jC datum hfree) = 1 := by
        simpa [combined, pre, jd, kd, sW, qM,
          HNNExtension.NormalWord.ReducedWord.prod, aaI, abl, of3,
          List.map_append, map_mul, map_inv, mul_assoc] using heq
      have hbase : combined.prod (jC datum hfree) ∈
          MonoidHom.range (of3 datum hfree) := ⟨1, by simp [hprod, of3]⟩
      have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
        (jC datum hfree) combined hbase
      have : combined.toList ≠ [] := by simp [combined]
      exact this hnil
  cases agx : L.word.toList.reverse with
  | nil =>
    apply (ahH ?_).elim
    exact List.reverse_eq_nil_iff.mp agx
  | cons last aeG =>
    rcases last with ⟨u, a⟩
    let pre := aeG.reverse
    have aaI : L.word.toList = pre ++ [(u, a)] := by
      dsimp [pre]
      rw [← List.reverse_inj]
      simp [agx]
    cases aej : R.word.toList with
    | nil => exact (ahK aej).elim
    | cons first tail =>
      rcases first with ⟨v, b⟩
      let middle := a * aP Q * R.word.head
      have hcontra
          (Zk : middle ∈ HNNExtension.toSubgroup
            (U datum) (V datum) u → u = v) : False := by
        let combined : Fp datum hfree :=
          { head := (aP P)⁻¹ * L.word.head
            toList := pre ++ (u, middle) :: (v, b) :: tail
            chain := aaf datum hfree pre u a middle v b tail
              (by simpa [aaI] using L.word.chain)
              (by simpa [aej] using R.word.chain) Zk }
        have hprod : combined.prod (jC datum hfree) = 1 := by
          simpa [combined, middle, jd, kd, sW,
            qM, HNNExtension.NormalWord.ReducedWord.prod, aaI,
            aej, of3, List.map_append, map_mul, map_inv, mul_assoc] using heq
        have hbase : combined.prod (jC datum hfree) ∈
            MonoidHom.range (of3 datum hfree) := ⟨1, by simp [hprod, of3]⟩
        have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
          (jC datum hfree) combined hbase
        have : combined.toList ≠ [] := by simp [combined]
        exact this hnil
      have hmem : middle ∈
          HNNExtension.toSubgroup (U datum) (V datum) u := by
        by_contra hm
        exact hcontra (fun hx => (hm hx).elim)
      have hne : u ≠ v := by
        intro huv
        exact hcontra (fun _ => huv)
      refine ⟨pre, u, a, v, b, tail, aaI, by simp, hmem, ?_⟩
      exact Int.units_ne_iff_eq_neg.mp hne.symm
theorem DK
    (datum : Thue.aF) (hfree : aY datum)
    (P Q : List (Fin 2))
    (L : jM datum hfree) (R : jW datum hfree)
    (heq : jd datum hfree P Q L R)
    (jO : eO datum hfree L R ≠ 0) :
    ∃ (f r : ℤ)
      (pre : List (ℤˣ × aD.dL))
      (b : aD.dL)
      (tail : List (ℤˣ × aD.dL)),
      (L.word.toList = pre ++ [(1, aD.d3 ^ f)] ∧
        R.word.toList = (-1, b) :: tail ∧
        R.word.head = aD.e3 ^ r ∧
        aD.d3 ^ f * aP Q *
            aD.e3 ^ r ∈ U datum) ∨
      (L.word.toList = pre ++ [(-1, aD.d3 ^ f)] ∧
        R.word.toList = (1, b) :: tail ∧
        R.word.head = aD.e3 ^ r ∧
        aD.d3 ^ f * aP Q *
            aD.e3 ^ r ∈ V datum) := by
  rcases Rk datum hfree P Q L R heq jO with
    ⟨pre, u, a, v, b, tail, hL, hR, hmem, hv⟩
  have ha : a ∈ kL := L.coeff_mem (u, a) (by simp [hL])
  have hr : R.word.head ∈ wJ := R.head_mem
  rcases Subgroup.mem_closure_singleton.mp ha with ⟨f, hf⟩
  rcases Subgroup.mem_closure_singleton.mp hr with ⟨r, hr⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨f, r, pre, b, tail, Or.inl ⟨?_, ?_, hr.symm, ?_⟩⟩
    · simpa [hf] using hL
    · simpa [hv] using hR
    · simpa [hf, hr, HNNExtension.toSubgroup_one] using hmem
  · refine ⟨f, r, pre, b, tail, Or.inr ⟨?_, ?_, hr.symm, ?_⟩⟩
    · simpa [hf] using hL
    · simpa [hv] using hR
    · simpa [hf, hr, HNNExtension.toSubgroup_neg_one] using hmem
private def CZ
    (datum : Thue.aF) (hfree : aY datum)
    (l : List (ℤˣ × aD.dL)) :
    oH datum hfree :=
  (l.map fun p =>
    (HNNExtension.t : oH datum hfree) ^ (p.1 : ℤ) *
      of3 datum hfree p.2).prod
private def AQ
    (datum : Thue.aF) (hfree : aY datum)
    (head : aD.dL)
    (l : List (ℤˣ × aD.dL)) :
    oH datum hfree :=
  of3 datum hfree head * CZ datum hfree l
private theorem acE
    (datum : Thue.aF) (hfree : aY datum)
    (L : jM datum hfree)
    (pre : List (ℤˣ × aD.dL))
    (u : ℤˣ) (a : aD.dL)
    (hlist : L.word.toList = pre ++ [(u, a)]) :
    pre.IsChain (IQ datum hfree) := by
  have hchain : (pre ++ [(u, a)]).IsChain (IQ datum hfree) := by
    simpa [hlist] using L.word.chain
  exact (List.isChain_append.mp hchain).1
private theorem Yr
    (datum : Thue.aF) (hfree : aY datum)
    (L : jM datum hfree)
    (pre : List (ℤˣ × aD.dL))
    (u : ℤˣ) (a : aD.dL)
    (hlist : L.word.toList = pre ++ [(u, a)]) :
    ∀ p ∈ pre, p.2 ∈ kL := by
  intro p hp
  exact L.coeff_mem p (by rw [hlist]; exact List.mem_append_left _ hp)
private theorem LI
    (datum : Thue.aF) (hfree : aY datum)
    (L : jM datum hfree)
    (pre : List (ℤˣ × aD.dL))
    (u : ℤˣ) (a x : aD.dL)
    (hlist : L.word.toList = pre ++ [(u, a)]) (hx : x ∈ kL) :
    ∃ L' : jM datum hfree,
      L'.word.toList.length = pre.length ∧
      sW datum hfree L' =
        AQ datum hfree L.word.head pre * of3 datum hfree x := by
  have aev := acE datum hfree L pre u a hlist
  have aew := Yr datum hfree L pre u a hlist
  cases hrev : pre.reverse with
  | nil =>
      have hpre : pre = [] := List.reverse_eq_nil_iff.mp hrev
      subst pre
      let L' : jM datum hfree :=
        { word :=
            { head := L.word.head * x
              toList := []
              chain := List.isChain_nil }
          head_mem := kL.mul_mem L.head_mem hx
          coeff_mem := by simp }
      refine ⟨L', by simp [L'], ?_⟩
      simp [L', sW, AQ, CZ,
        HNNExtension.NormalWord.ReducedWord.prod, of3, map_mul]
  | cons last agp =>
      rcases last with ⟨w, z⟩
      let rest := agp.reverse
      have hpre : pre = rest ++ [(w, z)] := by
        dsimp [rest]
        rw [← List.reverse_inj]
        simp [hrev]
      have adN : (rest ++ [(w, z)]).IsChain
          (IQ datum hfree) := by simpa [hpre] using aev
      let L' : jM datum hfree :=
        { word :=
            { head := L.word.head
              toList := rest ++ [(w, z * x)]
              chain := oE datum hfree rest w z
                (z * x) adN }
          head_mem := L.head_mem
          coeff_mem := by
            intro p hp
            rw [List.mem_append] at hp
            rcases hp with hp | hp
            · exact aew p (by rw [hpre]; exact List.mem_append_left _ hp)
            · have hp' : p = (w, z * x) := by simpa using hp
              subst p
              apply kL.mul_mem
              · exact aew (w, z) (by simp [hpre])
              · exact hx }
      refine ⟨L', by simp [L', hpre], ?_⟩
      simp [L', sW, AQ, CZ,
        HNNExtension.NormalWord.ReducedWord.prod, hpre, List.map_append,
        of3, map_mul, mul_assoc]
private theorem Kd
    (datum : Thue.aF) (hfree : aY datum)
    (R : jW datum hfree)
    (v : ℤˣ) (b y : aD.dL)
    (tail : List (ℤˣ × aD.dL))
    (hlist : R.word.toList = (v, b) :: tail) (hy : y ∈ wJ) :
    ∃ R' : jW datum hfree,
      R'.word.toList.length = tail.length ∧
      qM datum hfree R' =
        of3 datum hfree y * of3 datum hfree b *
          CZ datum hfree tail := by
  have adR : tail.IsChain (IQ datum hfree) := by
    have := R.word.chain
    rw [hlist, List.isChain_cons] at this
    exact this.2
  let R' : jW datum hfree :=
    { word :=
        { head := y * b
          toList := tail
          chain := adR }
      head_mem := wJ.mul_mem hy
        (R.coeff_mem (v, b) (by simp [hlist]))
      coeff_mem := by
        intro p hp
        exact R.coeff_mem p (by rw [hlist]; exact List.mem_cons_of_mem _ hp) }
  refine ⟨R', rfl, ?_⟩
  simp [R', qM, CZ,
    HNNExtension.NormalWord.ReducedWord.prod, of3, map_mul, mul_assoc]
structure tM (datum : Thue.aF)
    (hfree : aY datum) : Prop where
  source : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (hmem : aD.d3 ^ f * aP Q *
        aD.e3 ^ r ∈ U datum),
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      ((jC datum hfree
        ⟨aD.d3 ^ f * aP Q *
          aD.e3 ^ r, hmem⟩ : V datum) :
            aD.dL) =
        aD.d3 ^ f' * aP Q' *
          aD.e3 ^ r'
  target : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (hmem : aD.d3 ^ f * aP Q *
        aD.e3 ^ r ∈ V datum),
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      (((jC datum hfree).symm
        ⟨aD.d3 ^ f * aP Q *
          aD.e3 ^ r, hmem⟩ : U datum) :
            aD.dL) =
        aD.d3 ^ f' * aP Q' *
          aD.e3 ^ r'
private theorem TD
    (datum : Thue.aF) (hfree : aY datum)
    (P Q Q' : List (Fin 2)) (f r f' r' : ℤ)
    (L : jM datum hfree) (R : jW datum hfree)
    (pre : List (ℤˣ × aD.dL))
    (b : aD.dL)
    (tail : List (ℤˣ × aD.dL))
    (hL : L.word.toList =
      pre ++ [(1, aD.d3 ^ f)])
    (hR : R.word.toList = (-1, b) :: tail)
    (Zj : R.word.head = aD.e3 ^ r)
    (hmem : aD.d3 ^ f * aP Q *
      aD.e3 ^ r ∈ U datum)
    (Ez :
      ((jC datum hfree
        ⟨aD.d3 ^ f * aP Q *
          aD.e3 ^ r, hmem⟩ : V datum) :
            aD.dL) =
        aD.d3 ^ f' * aP Q' *
          aD.e3 ^ r')
    (heq : jd datum hfree P Q L R) :
    ∃ (L' : jM datum hfree) (R' : jW datum hfree),
      jd datum hfree P Q' L' R' ∧
      eO datum hfree L' R' <
        eO datum hfree L R := by
  have hdf : aD.d3 ^ f' ∈ kL := by
    rw [kL, Subgroup.mem_closure_singleton]
    exact ⟨f', rfl⟩
  have her : aD.e3 ^ r' ∈ wJ := by
    rw [wJ, Subgroup.mem_closure_singleton]
    exact ⟨r', rfl⟩
  rcases LI datum hfree L pre 1
      (aD.d3 ^ f)
      (aD.d3 ^ f') hL hdf with
    ⟨L', afL, afM⟩
  rcases Kd datum hfree R (-1) b
      (aD.e3 ^ r') tail hR her with
    ⟨R', afN, afO⟩
  refine ⟨L', R', ?_, ?_⟩
  · let middle := aD.d3 ^ f * aP Q *
        aD.e3 ^ r
    have hconj :
        (HNNExtension.t : oH datum hfree) *
            of3 datum hfree middle * HNNExtension.t⁻¹ =
          of3 datum hfree
            (aD.d3 ^ f' * aP Q' *
              aD.e3 ^ r') := by
      have h := (HNNExtension.equiv_eq_conj
        (φ := jC datum hfree) ⟨middle, hmem⟩).symm
      simpa [middle, Ez, of3] using h
    have hnorm :
        (kd datum hfree P)⁻¹ *
            AQ datum hfree L.word.head pre *
            ((HNNExtension.t : oH datum hfree) *
              of3 datum hfree middle * HNNExtension.t⁻¹) *
            of3 datum hfree b * CZ datum hfree tail = 1 := by
      simpa [middle, jd, kd, sW, qM, AQ,
        CZ, HNNExtension.NormalWord.ReducedWord.prod, hL, hR,
        List.map_append, Zj, of3, map_mul, map_inv, mul_assoc] using heq
    rw [hconj] at hnorm
    change (kd datum hfree P)⁻¹ * sW datum hfree L' *
      kd datum hfree Q' * qM datum hfree R' = 1
    rw [afM, afO]
    simpa [jd, kd, of3, map_mul, mul_assoc] using hnorm
  · simp only [eO, afL, afN]
    have aeX : L.word.toList.length = pre.length + 1 := by simp [hL]
    have aeY : R.word.toList.length = tail.length + 1 := by simp [hR]
    omega
private theorem TN
    (datum : Thue.aF) (hfree : aY datum)
    (P Q Q' : List (Fin 2)) (f r f' r' : ℤ)
    (L : jM datum hfree) (R : jW datum hfree)
    (pre : List (ℤˣ × aD.dL))
    (b : aD.dL)
    (tail : List (ℤˣ × aD.dL))
    (hL : L.word.toList =
      pre ++ [(-1, aD.d3 ^ f)])
    (hR : R.word.toList = (1, b) :: tail)
    (Zj : R.word.head = aD.e3 ^ r)
    (hmem : aD.d3 ^ f * aP Q *
      aD.e3 ^ r ∈ V datum)
    (Ez :
      (((jC datum hfree).symm
        ⟨aD.d3 ^ f * aP Q *
          aD.e3 ^ r, hmem⟩ : U datum) :
            aD.dL) =
        aD.d3 ^ f' * aP Q' *
          aD.e3 ^ r')
    (heq : jd datum hfree P Q L R) :
    ∃ (L' : jM datum hfree) (R' : jW datum hfree),
      jd datum hfree P Q' L' R' ∧
      eO datum hfree L' R' <
        eO datum hfree L R := by
  have hdf : aD.d3 ^ f' ∈ kL := by
    rw [kL, Subgroup.mem_closure_singleton]
    exact ⟨f', rfl⟩
  have her : aD.e3 ^ r' ∈ wJ := by
    rw [wJ, Subgroup.mem_closure_singleton]
    exact ⟨r', rfl⟩
  rcases LI datum hfree L pre (-1)
      (aD.d3 ^ f)
      (aD.d3 ^ f') hL hdf with
    ⟨L', afL, afM⟩
  rcases Kd datum hfree R 1 b
      (aD.e3 ^ r') tail hR her with
    ⟨R', afN, afO⟩
  refine ⟨L', R', ?_, ?_⟩
  · let middle := aD.d3 ^ f * aP Q *
        aD.e3 ^ r
    have hconj :
        (HNNExtension.t : oH datum hfree)⁻¹ *
            of3 datum hfree middle * HNNExtension.t =
          of3 datum hfree
            (aD.d3 ^ f' * aP Q' *
              aD.e3 ^ r') := by
      have h := (HNNExtension.equiv_symm_eq_conj
        (φ := jC datum hfree) ⟨middle, hmem⟩).symm
      simpa [middle, Ez, of3] using h
    have hnorm :
        (kd datum hfree P)⁻¹ *
            AQ datum hfree L.word.head pre *
            ((HNNExtension.t : oH datum hfree)⁻¹ *
              of3 datum hfree middle * HNNExtension.t) *
            of3 datum hfree b * CZ datum hfree tail = 1 := by
      simpa [middle, jd, kd, sW, qM,
        AQ, CZ, HNNExtension.NormalWord.ReducedWord.prod,
        hL, hR, List.map_append, Zj, of3, map_mul, map_inv,
        mul_assoc] using heq
    rw [hconj] at hnorm
    change (kd datum hfree P)⁻¹ * sW datum hfree L' *
      kd datum hfree Q' * qM datum hfree R' = 1
    rw [afM, afO]
    simpa [jd, kd, of3, map_mul, mul_assoc] using hnorm
  · simp only [eO, afL, afN]
    have aeX : L.word.toList.length = pre.length + 1 := by simp [hL]
    have aeY : R.word.toList.length = tail.length + 1 := by simp [hR]
    omega
theorem DM
    (datum : Thue.aF) (hfree : aY datum)
    (aaJ : tM datum hfree) :
    TQ datum hfree := by
  intro P Q L R heq
  by_cases hzero : eO datum hfree L R = 0
  · exact Or.inl hzero
  · right
    rcases DK datum hfree P Q L R heq hzero with
      ⟨f, r, pre, b, tail, hsource | htarget⟩
    · rcases hsource with ⟨hL, hR, Zj, hmem⟩
      rcases aaJ.source Q f r hmem with
        ⟨Q', f', r', hQQ', Ez⟩
      rcases TD datum hfree P Q Q' f r f' r' L R
          pre b tail hL hR Zj hmem Ez heq with
        ⟨L', R', heq', hlt⟩
      exact ⟨Q', L', R', hQQ', heq', hlt⟩
    · rcases htarget with ⟨hL, hR, Zj, hmem⟩
      rcases aaJ.target Q f r hmem with
        ⟨Q', f', r', hQQ', Ez⟩
      rcases TN datum hfree P Q Q' f r f' r' L R
          pre b tail hL hR Zj hmem Ez heq with
        ⟨L', R', heq', hlt⟩
      exact ⟨Q', L', R', hQQ', heq', hlt⟩
theorem Eo
    (datum : Thue.aF) (hfree : aY datum)
    (aaJ : tM datum hfree) :
    Cc datum hfree :=
  Ep datum hfree
    (DM datum hfree aaJ)
end
end vQ
end Undecidability
end
section
namespace Undecidability
namespace aE
abbrev MY := Word 4
def rD : MY := Word.generator 0
def rE : MY := Word.generator 1
def nP : MY := Word.generator 2
def nD : MY := Word.generator 3
def Sl (beta : Fin 2) : MY :=
  if beta = 0 then nP else nD
def fO (w : List (Fin 2)) : MY :=
  Word.wA nP nD w
def FZ (s : MY) : MY :=
  Word.relation (Word.product [Word.inverse s, Word.pow rD 4, s]) rD
def Ga (s : MY) : MY :=
  Word.relation (Word.product [Word.inverse s, rE, s]) (Word.pow rE 4)
def presentation : FP 4 4 where
  relator := ![
    FZ nP,
    Ga nP,
    FZ nD,
    Ga nD
  ]
abbrev G0 := presentation.Group
def cw (w : MY) : G0 := presentation.cw w
def d : G0 := cw rD
def e : G0 := cw rE
def stable (beta : Fin 2) : G0 := cw (Sl beta)
def ags (datum : Thue.aF) (i : Fin 3) : MY :=
  let exponent := i.val + 1
  Word.product
    [Word.pow rD exponent, fO (datum.F i), Word.pow rE exponent]
def agt (datum : Thue.aF) (i : Fin 3) : MY :=
  let exponent := i.val + 1
  Word.product
    [Word.pow rD exponent, fO (datum.E i), Word.pow rE exponent]
def a (datum : Thue.aF) (i : Fin 3) : G0 :=
  cw (ags datum i)
def b (datum : Thue.aF) (i : Fin 3) : G0 :=
  cw (agt datum i)
abbrev Basis := Fin 2 ⊕ Fin 3
def mO (datum : Thue.aF) : Basis → G0
  | .inl beta => stable beta
  | .inr i => a datum i
def nQ (datum : Thue.aF) : Basis → G0
  | .inl beta => stable beta
  | .inr i => b datum i
def J (beta : Fin 2) : Subgroup G0 :=
  Subgroup.closure ({d, e, stable beta} : Set G0)
def Uc (datum : Thue.aF) : Subgroup G0 :=
  Subgroup.closure (Set.range (mO datum))
def Vc (datum : Thue.aF) : Subgroup G0 :=
  Subgroup.closure (Set.range (nQ datum))
theorem PI (datum : Thue.aF) (q : Basis) :
    mO datum q ∈ Uc datum :=
  Subgroup.subset_closure ⟨q, rfl⟩
theorem abQ (datum : Thue.aF) (q : Basis) :
    nQ datum q ∈ Vc datum :=
  Subgroup.subset_closure ⟨q, rfl⟩
structure YS (datum : Thue.aF) : Prop where
  afC : Function.Injective (FreeGroup.lift (mO datum))
  afE : Function.Injective (FreeGroup.lift (nQ datum))
  correspondence : ∃ equiv : Uc datum ≃* Vc datum,
    ∀ q : Basis,
      (equiv ⟨mO datum q, PI datum q⟩ : G0) = nQ datum q
end aE
end Undecidability
end
section
namespace Undecidability
namespace DX
open Function
open aD
noncomputable section
def Cm : Base →* Multiplicative ℤ :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
def Cr : Base →* Multiplicative ℤ :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]
@[simp] theorem dExponent_d :
    Multiplicative.toAdd (Cm d) = 1 := by
  simp [Cm, d]
@[simp] theorem eExponent_e :
    Multiplicative.toAdd (Cr e) = 1 := by
  simp [Cr, e]
private def WT : Multiplicative ℤ →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (4 * Multiplicative.toAdd z)
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]
@[simp] theorem eExponent_alpha (x : Base) :
    Multiplicative.toAdd (Cr (alpha x)) =
      4 * Multiplicative.toAdd (Cr x) := by
  have hhom : Cr.comp alpha = WT.comp Cr := by
    rw [aaN]
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [WT, Cr, d, e]
    all_goals apply Multiplicative.toAdd.injective
    all_goals norm_num
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)
@[simp] theorem dExponent_beta (x : Base) :
    Multiplicative.toAdd (Cm (beta x)) =
      4 * Multiplicative.toAdd (Cm x) := by
  have hhom : Cm.comp beta = WT.comp Cm := by
    rw [abX]
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [WT, Cm, d, e]
    all_goals apply Multiplicative.toAdd.injective
    all_goals norm_num
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)
theorem PY (n : ℤ) (h : e ^ n ∈ A0) : (4 : ℤ) ∣ n := by
  rcases h with ⟨x, hx⟩
  have hm := congrArg (fun z => Multiplicative.toAdd (Cr z)) hx
  refine ⟨Multiplicative.toAdd (Cr x), ?_⟩
  simpa using hm.symm
theorem PX (n : ℤ) (h : d ^ n ∈ B0) : (4 : ℤ) ∣ n := by
  rcases h with ⟨x, hx⟩
  have hm := congrArg (fun z => Multiplicative.toAdd (Cm z)) hx
  refine ⟨Multiplicative.toAdd (Cm x), ?_⟩
  simpa using hm.symm
theorem sI
    (i j : Fin 3)
    (hdiv : (4 : ℤ) ∣ ((i.val : ℤ) + 1 - ((j.val : ℤ) + 1))) :
    i = j := by
  rcases hdiv with ⟨k, hk⟩
  apply Fin.ext
  omega
theorem Ew (i j : Fin 3)
    (hmem : e ^ ((i.val : ℤ) + 1 - ((j.val : ℤ) + 1)) ∈ A0) :
    i = j :=
  sI i j (PY _ hmem)
theorem Et (i j : Fin 3)
    (hmem : d ^ ((i.val : ℤ) + 1 - ((j.val : ℤ) + 1)) ∈ B0) :
    i = j :=
  sI i j (PX _ hmem)
theorem Cu (i : Fin 3) :
    e ^ ((i.val : ℤ) + 1) ∉ A0 := by
  intro hmem
  rcases PY _ hmem with ⟨k, hk⟩
  omega
theorem Cn (i : Fin 3) :
    d ^ ((i.val : ℤ) + 1) ∉ B0 := by
  intro hmem
  rcases PX _ hmem with ⟨k, hk⟩
  omega
end
end DX
end Undecidability
namespace Undecidability
namespace nV
open aD
open aE
open DX
noncomputable section
def iW (i : Fin 3) : ℤ := (i.val : ℤ) + 1
def WS (rules : Fin 3 → List (Fin 2))
    (hne : ∀ i, rules i ≠ []) (i : Fin 3) : Fin 2 :=
  (rules i).head (hne i)
def YP (rules : Fin 3 → List (Fin 2))
    (hne : ∀ i, rules i ≠ []) (i : Fin 3) : Fin 2 :=
  (rules i).getLast (hne i)
def kR (rules : Fin 3 → List (Fin 2))
    (hne : ∀ i, rules i ≠ []) : Basis × Bool → Fin 2
  | (.inl beta, _) => beta
  | (.inr i, true) => WS rules hne i
  | (.inr i, false) => YP rules hne i
def qK (rules : Fin 3 → List (Fin 2))
    (hne : ∀ i, rules i ≠ []) : Basis × Bool → Fin 2
  | (.inl beta, _) => beta
  | (.inr i, true) => YP rules hne i
  | (.inr i, false) => WS rules hne i
def lO : Basis × Bool → Base
  | (.inl _, _) => 1
  | (.inr i, true) => aD.d ^ iW i
  | (.inr i, false) => aD.e ^ (-iW i)
def suffix : Basis × Bool → Base
  | (.inl _, _) => 1
  | (.inr i, true) => aD.e ^ iW i
  | (.inr i, false) => aD.d ^ (-iW i)
def dN (x y : Basis × Bool) : Base :=
  suffix x * lO y
def rV (positive : Bool) : Subgroup Base :=
  if positive then A0 else B0
private theorem XC
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (qx qy : Basis)
    (sO :
      qK rules hne (qx, true) = kR rules hne (qy, false))
    (hmem : dN (qx, true) (qy, false) ∈ A0) :
    qx = qy := by
  cases qx with
  | inl beta =>
      cases qy with
      | inl gamma =>
          simpa [qK, kR] using sO
      | inr j =>
          have ahq : aD.e ^ (-iW j) ∈ A0 := by
            simpa [dN, suffix, lO] using hmem
          have afT : aD.e ^ iW j ∈ A0 := by
            have := A0.inv_mem ahq
            simpa using this
          exact (Cu j (by simpa [iW] using afT)).elim
  | inr i =>
      cases qy with
      | inl gamma =>
          have afT : aD.e ^ iW i ∈ A0 := by
            simpa [dN, suffix, lO] using hmem
          exact (Cu i (by simpa [iW] using afT)).elim
      | inr j =>
          have hdiff :
              aD.e ^ (iW i - iW j) ∈ A0 := by
            simpa [dN, suffix, lO, zpow_sub] using hmem
          have hij := Ew i j
            (by simpa [iW] using hdiff)
          exact congrArg Sum.inr hij
private theorem XB
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (qx qy : Basis)
    (sO :
      qK rules hne (qx, false) = kR rules hne (qy, true))
    (hmem : dN (qx, false) (qy, true) ∈ B0) :
    qx = qy := by
  cases qx with
  | inl beta =>
      cases qy with
      | inl gamma =>
          simpa [qK, kR] using sO
      | inr j =>
          have hdPos : aD.d ^ iW j ∈ B0 := by
            simpa [dN, suffix, lO] using hmem
          exact (Cn j (by simpa [iW] using hdPos)).elim
  | inr i =>
      cases qy with
      | inl gamma =>
          have aho : aD.d ^ (-iW i) ∈ B0 := by
            simpa [dN, suffix, lO] using hmem
          have hdPos : aD.d ^ iW i ∈ B0 := by
            have := B0.inv_mem aho
            simpa using this
          exact (Cn i (by simpa [iW] using hdPos)).elim
      | inr j =>
          have hsum :
              aD.d ^
                (-iW i + iW j) ∈ B0 := by
            rw [zpow_add]
            simpa [dN, suffix, lO] using hmem
          have hdiff :
              aD.d ^ (iW j - iW i) ∈ B0 := by
            simpa [sub_eq_add_neg, add_comm] using hsum
          have hji := Et j i
            (by simpa [iW] using hdiff)
          exact congrArg Sum.inr hji.symm
theorem Ci
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x y : Basis × Bool)
    (hsign : x.2 ≠ y.2)
    (sO : qK rules hne x = kR rules hne y)
    (hmem : dN x y ∈ rV x.2) :
    x.1 = y.1 := by
  rcases x with ⟨qx, sx⟩
  rcases y with ⟨qy, sy⟩
  cases sx <;> cases sy
  · exact (hsign rfl).elim
  · apply XB rules hne qx qy sO
    simpa [rV] using hmem
  · apply XC rules hne qx qy sO
    simpa [rV] using hmem
  · exact (hsign rfl).elim
theorem Dd
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x y : Basis × Bool)
    (xd : x.1 = y.1 → x.2 = y.2)
    (hsign : x.2 ≠ y.2)
    (sO : qK rules hne x = kR rules hne y) :
    dN x y ∉ rV x.2 := by
  intro hmem
  exact hsign (xd
    (Ci rules hne x y hsign sO hmem))
end
end nV
end Undecidability
end
section
namespace Undecidability
namespace lG
open bY
open aD
noncomputable section
private theorem abJ (beta : Fin 2) :
    dM beta * d3 = d3 ^ 4 * dM beta := by
  fin_cases beta
  · simpa [dM] using yT.symm
  · simpa [dM] using QY
private theorem aaV (beta : Fin 2) :
    e3 * dM beta = dM beta * e3 ^ 4 := by
  fin_cases beta
  · simpa [dM] using Km
  · simpa [dM] using Kp
theorem WX (beta : Fin 2) (n : ℤ) :
    dM beta * d3 ^ n = d3 ^ (4 * n) * dM beta := by
  have hconj :
      dM beta * d3 * (dM beta)⁻¹ = d3 ^ 4 := by
    calc
      dM beta * d3 * (dM beta)⁻¹ =
          (d3 ^ 4 * dM beta) * (dM beta)⁻¹ := by
            rw [abJ]
      _ = d3 ^ 4 := by simp
  have agl :
      dM beta * d3 ^ n * (dM beta)⁻¹ =
        (dM beta * d3 * (dM beta)⁻¹) ^ n := by
    simp
  calc
    dM beta * d3 ^ n =
        (dM beta * d3 ^ n * (dM beta)⁻¹) * dM beta := by
          group
    _ = (dM beta * d3 * (dM beta)⁻¹) ^ n * dM beta := by
          rw [agl]
    _ = (d3 ^ 4) ^ n * dM beta := by rw [hconj]
    _ = d3 ^ (4 * n) * dM beta :=
      congrArg (fun x => x * dM beta) (zpow_mul d3 4 n).symm
theorem Wd (beta : Fin 2) (n : ℤ) :
    e3 ^ n * dM beta = dM beta * e3 ^ (4 * n) := by
  have hconj :
      (dM beta)⁻¹ * e3 * dM beta = e3 ^ 4 := by
    calc
      (dM beta)⁻¹ * e3 * dM beta =
          (dM beta)⁻¹ * (dM beta * e3 ^ 4) := by
            simp only [mul_assoc]
            rw [← aaV]
      _ = e3 ^ 4 := by simp
  have agl :
      (dM beta)⁻¹ * e3 ^ n * dM beta =
        ((dM beta)⁻¹ * e3 * dM beta) ^ n := by
    simpa [MulAut.conj_apply] using
      (map_zpow (MulAut.conj (dM beta)⁻¹) e3 n)
  calc
    e3 ^ n * dM beta = dM beta *
        ((dM beta)⁻¹ * e3 ^ n * dM beta) := by
          group
    _ = dM beta *
        (((dM beta)⁻¹ * e3 * dM beta) ^ n) := by
          rw [agl]
    _ = dM beta * (e3 ^ 4) ^ n := by rw [hconj]
    _ = dM beta * e3 ^ (4 * n) :=
      congrArg (fun x => dM beta * x) (zpow_mul e3 4 n).symm
theorem Tv (w : List (Fin 2)) (n : ℤ) :
    aP w * d3 ^ n =
      d3 ^ ((4 : ℤ) ^ w.length * n) * aP w := by
  induction w generalizing n with
  | nil => simp [aP, Thue.bD]
  | cons beta w ih =>
      have hcons : aP (beta :: w) = dM beta * aP w := by
        fin_cases beta <;> simp [aP, dM, Thue.bD]
      rw [hcons, mul_assoc, ih, ← mul_assoc,
        WX, mul_assoc]
      congr 2
      simp only [List.length_cons, pow_succ]
      ring
theorem SM (w : List (Fin 2)) (n : ℤ) :
    e3 ^ n * aP w =
      aP w * e3 ^ ((4 : ℤ) ^ w.length * n) := by
  induction w generalizing n with
  | nil => simp [aP, Thue.bD]
  | cons beta w ih =>
      have hcons : aP (beta :: w) = dM beta * aP w := by
        fin_cases beta <;> simp [aP, dM, Thue.bD]
      rw [hcons, ← mul_assoc, Wd, mul_assoc, ih (4 * n),
        ← mul_assoc]
      congr 2
      simp only [List.length_cons, pow_succ]
      ring
theorem Kw (w : List (Fin 2)) (n : ℕ) :
    aP w * d3 ^ n =
      d3 ^ ((4 : ℤ) ^ w.length * (n : ℤ)) * aP w := by
  simpa only [zpow_natCast] using
    Tv w (n : ℤ)
theorem JX (w : List (Fin 2)) (n : ℕ) :
    e3 ^ n * aP w =
      aP w * e3 ^ ((4 : ℤ) ^ w.length * (n : ℤ)) := by
  simpa only [zpow_natCast] using
    SM w (n : ℤ)
def ow (datum : Thue.aF) (q : lB) : U datum :=
  ⟨mO datum q, ⟨FreeGroup.of q, by simp [uLift]⟩⟩
def oz (datum : Thue.aF) (q : lB) : V datum :=
  ⟨nQ datum q, ⟨FreeGroup.of q, by simp [zR]⟩⟩
def lX (datum : Thue.aF) (w : List (Fin 2)) :
    U datum :=
  Thue.bD (ow datum (.inl 0))
    (ow datum (.inl 1)) w
def lY (datum : Thue.aF) (w : List (Fin 2)) :
    V datum :=
  Thue.bD (oz datum (.inl 0))
    (oz datum (.inl 1)) w
@[simp] theorem YV (datum : Thue.aF)
    (q : lB) :
    ((ow datum q : U datum) : dL) = mO datum q := rfl
@[simp] theorem YW (datum : Thue.aF)
    (q : lB) :
    ((oz datum q : V datum) : dL) = nQ datum q := rfl
@[simp] theorem VQ (datum : Thue.aF)
    (w : List (Fin 2)) :
    ((lX datum w : U datum) : dL) = aP w := by
  induction w with
  | nil => rfl
  | cons beta w ih =>
      change
        (((if beta = 0 then ow datum (.inl 0)
            else ow datum (.inl 1)) * lX datum w : U datum) :
          dL) =
        (if beta = 0 then abT else ZK) * aP w
      rw [Subgroup.coe_mul, ih]
      fin_cases beta <;> simp [ow, mO, dM]
@[simp] theorem VR (datum : Thue.aF)
    (w : List (Fin 2)) :
    ((lY datum w : V datum) : dL) = aP w := by
  induction w with
  | nil => rfl
  | cons beta w ih =>
      change
        (((if beta = 0 then oz datum (.inl 0)
            else oz datum (.inl 1)) * lY datum w : V datum) :
          dL) =
        (if beta = 0 then abT else ZK) * aP w
      rw [Subgroup.coe_mul, ih]
      fin_cases beta <;> simp [oz, nQ, dM]
theorem Cj (datum : Thue.aF)
    (hfree : aY datum) (q : lB) :
    jC datum hfree (ow datum q) = oz datum q := by
  apply Subtype.ext
  simp [ow, oz]
theorem qN (datum : Thue.aF)
    (hfree : aY datum) (w : List (Fin 2)) :
    jC datum hfree (lX datum w) = lY datum w := by
  induction w with
  | nil => simp [lX, lY, Thue.bD]
  | cons beta w ih =>
      change jC datum hfree
          ((if beta = 0 then ow datum (.inl 0)
            else ow datum (.inl 1)) * lX datum w) =
        (if beta = 0 then oz datum (.inl 0)
          else oz datum (.inl 1)) * lY datum w
      rw [map_mul, ih]
      fin_cases beta <;> simp [Cj]
theorem qG (datum : Thue.aF)
    (hfree : aY datum) (w : List (Fin 2)) :
    (jC datum hfree).symm (lY datum w) =
      lX datum w := by
  rw [← qN datum hfree w]
  simp
theorem Ow (datum : Thue.aF)
    (hfree : aY datum) (q : lB) :
    (jC datum hfree).symm (oz datum q) =
      ow datum q := by
  rw [← Cj datum hfree q]
  simp
@[simp] theorem Qe (u v : List (Fin 2)) :
    aP (u ++ v) = aP u * aP v := by
  simp [aP, Thue.bD, List.map_append]
@[simp] theorem Ky (u v : List (Fin 2)) :
    kF (u ++ v) = kF u * kF v := by
  simp [kF, List.map_append, FreeGroup.mul_mk]
theorem AN
    (datum : Thue.aF) (Q left right : List (Fin 2))
    (f r : ℤ) (i : Fin 3)
    (hshape :
      d3 ^ f * aP Q * e3 ^ r =
        aP left * a3 datum i * aP right) :
    Q = left ++ datum.F i ++ right := by
  have adh := congrArg fD hshape
  have hfree : kF Q =
      kF (left ++ datum.F i ++ right) := by
    simpa [a3, Ky, lC,
      mul_assoc] using adh
  exact oa hfree
theorem AO
    (datum : Thue.aF) (Q left right : List (Fin 2))
    (f r : ℤ) (i : Fin 3)
    (hshape :
      d3 ^ f * aP Q * e3 ^ r =
        aP left * b3 datum i * aP right) :
    Q = left ++ datum.E i ++ right := by
  have adh := congrArg fD hshape
  have hfree : kF Q =
      kF (left ++ datum.E i ++ right) := by
    simpa [b3, Ky, lC,
      mul_assoc] using adh
  exact oa hfree
theorem EK
    (datum : Thue.aF) (hfree : aY datum)
    (left right : List (Fin 2)) (i : Fin 3) :
    ((jC datum hfree
      (lX datum left * ow datum (.inr i) *
        lX datum right) : V datum) : dL) =
      d3 ^ ((4 : ℤ) ^ left.length * ((i.val : ℤ) + 1)) *
        aP (left ++ datum.E i ++ right) *
          e3 ^ ((4 : ℤ) ^ right.length * ((i.val : ℤ) + 1)) := by
  rw [map_mul, map_mul, qN, Cj,
    qN]
  simp only [Subgroup.coe_mul, VR, YW]
  simp only [nQ]
  rw [b3]
  calc
    aP left *
          (d3 ^ (i.val + 1) * aP (datum.E i) * e3 ^ (i.val + 1)) *
        aP right =
      (aP left * d3 ^ (i.val + 1)) * aP (datum.E i) *
        (e3 ^ (i.val + 1) * aP right) := by group
    _ =
      (d3 ^ ((4 : ℤ) ^ left.length * ((i.val + 1 : ℕ) : ℤ)) *
          aP left) * aP (datum.E i) *
        (aP right *
          e3 ^ ((4 : ℤ) ^ right.length * ((i.val + 1 : ℕ) : ℤ))) := by
            rw [Kw, JX]
    _ = _ := by
      simp only [Qe, Int.natCast_add, Int.natCast_one]
      group
theorem EW
    (datum : Thue.aF) (hfree : aY datum)
    (left right : List (Fin 2)) (i : Fin 3) :
    (((jC datum hfree).symm
      (lY datum left * oz datum (.inr i) *
        lY datum right) : U datum) : dL) =
      d3 ^ ((4 : ℤ) ^ left.length * ((i.val : ℤ) + 1)) *
        aP (left ++ datum.F i ++ right) *
          e3 ^ ((4 : ℤ) ^ right.length * ((i.val : ℤ) + 1)) := by
  rw [map_mul, map_mul, qG,
    Ow, qG]
  simp only [Subgroup.coe_mul, VQ, YV]
  simp only [mO]
  rw [a3]
  calc
    aP left *
          (d3 ^ (i.val + 1) * aP (datum.F i) * e3 ^ (i.val + 1)) *
        aP right =
      (aP left * d3 ^ (i.val + 1)) * aP (datum.F i) *
        (e3 ^ (i.val + 1) * aP right) := by group
    _ =
      (d3 ^ ((4 : ℤ) ^ left.length * ((i.val + 1 : ℕ) : ℤ)) *
          aP left) * aP (datum.F i) *
        (aP right *
          e3 ^ ((4 : ℤ) ^ right.length * ((i.val + 1 : ℕ) : ℤ))) := by
            rw [Kw, JX]
    _ = _ := by
      simp only [Qe, Int.natCast_add, Int.natCast_one]
      group
theorem Gb
    (datum : Thue.aF) (hfree : aY datum)
    (Q : List (Fin 2)) (f r : ℤ)
    (left right : List (Fin 2)) (i : Fin 3)
    (hmem : d3 ^ f * aP Q * e3 ^ r ∈ U datum)
    (hshape :
      d3 ^ f * aP Q * e3 ^ r =
        aP left * a3 datum i * aP right) :
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      ((jC datum hfree
        ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩ : V datum) : dL) =
        d3 ^ f' * aP Q' * e3 ^ r' := by
  have hQ : Q = left ++ datum.F i ++ right :=
    AN datum Q left right f r i hshape
  let f' : ℤ := (4 : ℤ) ^ left.length * ((i.val : ℤ) + 1)
  let r' : ℤ := (4 : ℤ) ^ right.length * ((i.val : ℤ) + 1)
  refine ⟨left ++ datum.E i ++ right, f', r', ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.single
      (RO datum left right i)
  · let coefficient : U datum :=
      ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩
    have wM : coefficient =
        lX datum left * ow datum (.inr i) *
          lX datum right := by
      apply Subtype.ext
      simpa [coefficient, mO] using hshape
    change ((jC datum hfree coefficient : V datum) : dL) = _
    rw [wM]
    exact EK datum hfree left right i
theorem Gm
    (datum : Thue.aF) (hfree : aY datum)
    (Q : List (Fin 2)) (f r : ℤ)
    (left right : List (Fin 2)) (i : Fin 3)
    (hmem : d3 ^ f * aP Q * e3 ^ r ∈ V datum)
    (hshape :
      d3 ^ f * aP Q * e3 ^ r =
        aP left * b3 datum i * aP right) :
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      (((jC datum hfree).symm
        ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩ : U datum) : dL) =
        d3 ^ f' * aP Q' * e3 ^ r' := by
  have hQ : Q = left ++ datum.E i ++ right :=
    AO datum Q left right f r i hshape
  let f' : ℤ := (4 : ℤ) ^ left.length * ((i.val : ℤ) + 1)
  let r' : ℤ := (4 : ℤ) ^ right.length * ((i.val : ℤ) + 1)
  refine ⟨left ++ datum.F i ++ right, f', r', ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.single
      (Qz datum left right i)
  · let coefficient : V datum :=
      ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩
    have wM : coefficient =
        lY datum left * oz datum (.inr i) *
          lY datum right := by
      apply Subtype.ext
      simpa [coefficient, nQ] using hshape
    change (((jC datum hfree).symm coefficient : U datum) : dL) = _
    rw [wM]
    exact EW datum hfree left right i
theorem BW
    (datum : Thue.aF) (hfree : aY datum)
    (Q : List (Fin 2)) (f r : ℤ) (w : List (Fin 2))
    (hmem : d3 ^ f * aP Q * e3 ^ r ∈ U datum)
    (hshape : d3 ^ f * aP Q * e3 ^ r = aP w) :
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      ((jC datum hfree
        ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩ : V datum) : dL) =
        d3 ^ f' * aP Q' * e3 ^ r' := by
  have adh := congrArg fD hshape
  have hQ : Q = w := oa (by
    simpa [lC] using adh)
  refine ⟨w, 0, 0, ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.refl
  · let coefficient : U datum :=
      ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩
    have wM : coefficient = lX datum w := by
      apply Subtype.ext
      simpa [coefficient] using hshape
    change ((jC datum hfree coefficient : V datum) : dL) = _
    rw [wM, qN]
    simp
theorem BZ
    (datum : Thue.aF) (hfree : aY datum)
    (Q : List (Fin 2)) (f r : ℤ) (w : List (Fin 2))
    (hmem : d3 ^ f * aP Q * e3 ^ r ∈ V datum)
    (hshape : d3 ^ f * aP Q * e3 ^ r = aP w) :
    ∃ (Q' : List (Fin 2)) (f' r' : ℤ),
      cV (Thue.lQ datum.F datum.E) Q Q' ∧
      (((jC datum hfree).symm
        ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩ : U datum) : dL) =
        d3 ^ f' * aP Q' * e3 ^ r' := by
  have adh := congrArg fD hshape
  have hQ : Q = w := oa (by
    simpa [lC] using adh)
  refine ⟨w, 0, 0, ?_, ?_⟩
  · rw [hQ]
    exact Relation.ReflTransGen.refl
  · let coefficient : V datum :=
      ⟨d3 ^ f * aP Q * e3 ^ r, hmem⟩
    have wM : coefficient = lY datum w := by
      apply Subtype.ext
      simpa [coefficient] using hshape
    change (((jC datum hfree).symm coefficient : U datum) : dL) = _
    rw [wM, qG]
    simp
def nW (datum : Thue.aF)
    (Q : List (Fin 2)) (f r : ℤ) : Prop :=
  (∃ w : List (Fin 2),
      d3 ^ f * aP Q * e3 ^ r = aP w) ∨
    ∃ (left right : List (Fin 2)) (i : Fin 3),
      d3 ^ f * aP Q * e3 ^ r =
        aP left * a3 datum i * aP right
def nY (datum : Thue.aF)
    (Q : List (Fin 2)) (f r : ℤ) : Prop :=
  (∃ w : List (Fin 2),
      d3 ^ f * aP Q * e3 ^ r = aP w) ∨
    ∃ (left right : List (Fin 2)) (i : Fin 3),
      d3 ^ f * aP Q * e3 ^ r =
        aP left * b3 datum i * aP right
theorem GF
    (datum : Thue.aF) (hfree : aY datum)
    (hsource : ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ U datum →
        nW datum Q f r)
    (htarget : ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ V datum →
        nY datum Q f r) :
    vQ.tM datum hfree := by
  constructor
  · intro Q f r hmem
    rcases hsource Q f r hmem with ⟨w, hshape⟩ | ⟨left, right, i, hshape⟩
    · exact BW
        datum hfree Q f r w hmem hshape
    · exact Gb
        datum hfree Q f r left right i hmem hshape
  · intro Q f r hmem
    rcases htarget Q f r hmem with ⟨w, hshape⟩ | ⟨left, right, i, hshape⟩
    · exact BZ
        datum hfree Q f r w hmem hshape
    · exact Gm
        datum hfree Q f r left right i hmem hshape
end
end lG
end Undecidability
end
section
namespace Undecidability
namespace mJ
open bY
open aD
open lG
noncomputable section
abbrev Basis := bY.lB
def jc (w : List (Fin 2)) : List (Basis × Bool) :=
  w.map fun beta ↦ (.inl beta, true)
def lW (left right : List (Fin 2)) (i : Fin 3) :
    List (Basis × Bool) :=
  jc left ++ [(.inr i, true)] ++ jc right
def lD : List (Basis × Bool) → Prop
  | [] => True
  | (_, sign) :: rest => sign = true ∧ lD rest
def jR : List (Basis × Bool) → ℕ
  | [] => 0
  | (.inl _, _) :: rest => jR rest
  | (.inr _, _) :: rest => jR rest + 1
theorem BJ
    (letters : List (Basis × Bool))
    (jO : lD letters) (hzero : jR letters = 0) :
    ∃ stable : List (Fin 2), letters = jc stable := by
  induction letters with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      rcases x with ⟨q, sign⟩
      have hsign : sign = true := jO.1
      subst sign
      cases q with
      | inl beta =>
          rcases ih jO.2 (by simpa [jR] using hzero) with
            ⟨stable, rfl⟩
          exact ⟨beta :: stable, rfl⟩
      | inr i => simp [jR] at hzero
theorem Jp
    (letters : List (Basis × Bool))
    (jO : lD letters) (Rh : jR letters ≤ 1) :
    (∃ stable : List (Fin 2), letters = jc stable) ∨
      ∃ (left right : List (Fin 2)) (i : Fin 3),
        letters = lW left right i := by
  induction letters with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons x rest ih =>
      rcases x with ⟨q, sign⟩
      have hsign : sign = true := jO.1
      subst sign
      cases q with
      | inl beta =>
          have adk : jR rest ≤ 1 := by
            simpa [jR] using Rh
          rcases ih jO.2 adk with
            ⟨stable, rfl⟩ | ⟨left, right, i, rfl⟩
          · exact Or.inl ⟨beta :: stable, rfl⟩
          · exact Or.inr ⟨beta :: left, right, i, by
              simp [lW, jc]⟩
      | inr i =>
          have hzero : jR rest = 0 := by
            simp only [jR] at Rh
            omega
          rcases BJ rest jO.2 hzero with
            ⟨right, rfl⟩
          exact Or.inr ⟨[], right, i, rfl⟩
@[simp] theorem vN
    (datum : Thue.aF) (w : List (Fin 2)) :
    uLift datum (FreeGroup.mk (jc w)) = aP w := by
  rw [uLift, FreeGroup.lift_mk]
  unfold aP Thue.bD jc
  rw [List.map_map]
  congr 1
@[simp] theorem vO
    (datum : Thue.aF) (w : List (Fin 2)) :
    zR datum (FreeGroup.mk (jc w)) = aP w := by
  rw [zR, FreeGroup.lift_mk]
  unfold aP Thue.bD jc
  rw [List.map_map]
  congr 1
@[simp] theorem PL
    (datum : Thue.aF) (left right : List (Fin 2)) (i : Fin 3) :
    uLift datum (FreeGroup.mk (lW left right i)) =
      aP left * a3 datum i * aP right := by
  rw [show lW left right i =
      jc left ++ ((.inr i, true) :: jc right) by
        simp [lW]]
  rw [← FreeGroup.mul_mk, map_mul, vN]
  rw [show ((.inr i, true) :: jc right) =
      [(.inr i, true)] ++ jc right by rfl]
  rw [← FreeGroup.mul_mk, map_mul, vN]
  simp [uLift, mO, mul_assoc]
@[simp] theorem PN
    (datum : Thue.aF) (left right : List (Fin 2)) (i : Fin 3) :
    zR datum (FreeGroup.mk (lW left right i)) =
      aP left * b3 datum i * aP right := by
  rw [show lW left right i =
      jc left ++ ((.inr i, true) :: jc right) by
        simp [lW]]
  rw [← FreeGroup.mul_mk, map_mul, vO]
  rw [show ((.inr i, true) :: jc right) =
      [(.inr i, true)] ++ jc right by rfl]
  rw [← FreeGroup.mul_mk, map_mul, vO]
  simp [zR, nQ, mul_assoc]
def jY (w : FreeGroup Basis) : Prop :=
  (∃ stable : List (Fin 2), w.toWord = jc stable) ∨
    ∃ (left right : List (Fin 2)) (i : Fin 3),
      w.toWord = lW left right i
theorem lN
    (w : FreeGroup Basis) (jO : lD w.toWord)
    (Rh : jR w.toWord ≤ 1) :
    jY w :=
  Jp w.toWord jO Rh
theorem BU
    (datum : Thue.aF) (Q : List (Fin 2)) (f r : ℤ)
    (w : FreeGroup Basis)
    (heval : uLift datum w = d3 ^ f * aP Q * e3 ^ r)
    (hshape : jY w) :
    nW datum Q f r := by
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  rcases hshape with ⟨stable, zK⟩ | ⟨left, right, i, zK⟩
  · left
    refine ⟨stable, ?_⟩
    calc
      d3 ^ f * aP Q * e3 ^ r = uLift datum w := heval.symm
      _ = uLift datum (FreeGroup.mk w.toWord) := by rw [hmk]
      _ = uLift datum (FreeGroup.mk (jc stable)) := by rw [zK]
      _ = aP stable := vN datum stable
  · right
    refine ⟨left, right, i, ?_⟩
    calc
      d3 ^ f * aP Q * e3 ^ r = uLift datum w := heval.symm
      _ = uLift datum (FreeGroup.mk w.toWord) := by rw [hmk]
      _ = uLift datum (FreeGroup.mk (lW left right i)) := by
        rw [zK]
      _ = aP left * a3 datum i * aP right :=
        PL datum left right i
theorem BX
    (datum : Thue.aF) (Q : List (Fin 2)) (f r : ℤ)
    (w : FreeGroup Basis)
    (heval : zR datum w = d3 ^ f * aP Q * e3 ^ r)
    (hshape : jY w) :
    nY datum Q f r := by
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  rcases hshape with ⟨stable, zK⟩ | ⟨left, right, i, zK⟩
  · left
    refine ⟨stable, ?_⟩
    calc
      d3 ^ f * aP Q * e3 ^ r = zR datum w := heval.symm
      _ = zR datum (FreeGroup.mk w.toWord) := by rw [hmk]
      _ = zR datum (FreeGroup.mk (jc stable)) := by rw [zK]
      _ = aP stable := vO datum stable
  · right
    refine ⟨left, right, i, ?_⟩
    calc
      d3 ^ f * aP Q * e3 ^ r = zR datum w := heval.symm
      _ = zR datum (FreeGroup.mk w.toWord) := by rw [hmk]
      _ = zR datum (FreeGroup.mk (lW left right i)) := by
        rw [zK]
      _ = aP left * b3 datum i * aP right :=
        PN datum left right i
theorem DQ
    (datum : Thue.aF)
    (aeu : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        jY w) :
    ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ U datum →
        nW datum Q f r := by
  intro Q f r hmem
  rcases hmem with ⟨w, heval⟩
  exact BU datum Q f r w heval
    (aeu Q f r w heval)
theorem DS
    (datum : Thue.aF)
    (aeu : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        jY w) :
    ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ V datum →
        nY datum Q f r := by
  intro Q f r hmem
  rcases hmem with ⟨w, heval⟩
  exact BX datum Q f r w heval
    (aeu Q f r w heval)
theorem qZ
    (datum : Thue.aF)
    (jO : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        lD w.toWord)
    (Rh : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1) :
    ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ U datum →
        nW datum Q f r := by
  apply DQ datum
  intro Q f r w heval
  exact lN w
    (jO Q f r w heval) (Rh Q f r w heval)
theorem ro
    (datum : Thue.aF)
    (jO : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        lD w.toWord)
    (Rh : ∀ (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1) :
    ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ V datum →
        nY datum Q f r := by
  apply DS datum
  intro Q f r w heval
  exact lN w
    (jO Q f r w heval) (Rh Q f r w heval)
end
end mJ
end Undecidability
end
section
namespace Undecidability
namespace tD
open Function
noncomputable section
abbrev Base := aD.Base
def aed : Base := aD.d
def oN : Base := aD.e
def tZ : Base →* Base := aD.alpha
def Bq : Base →* Base := aD.beta
abbrev G1 := aD.Lz
abbrev Sz := aD.dL
def IU : Base →* G1 := aD.of0
def vh : G1 →* Sz := aD.of1
def Az : Base →* Sz := vh.comp IU
def Nu : Sz := aD.d3
def Nv : Sz := aD.e3
def BL : Sz := aD.abT
def zH : Sz := aD.ZK
theorem Nw : Nu ^ 4 * BL = BL * Nu :=
  aD.yT
theorem XS : Nv * BL = BL * Nv ^ 4 :=
  aD.Km
theorem Ny : Nu ^ 4 * zH = zH * Nu :=
  aD.Iv
theorem XT : Nv * zH = zH * Nv ^ 4 :=
  aD.Kp
def nT : Fin 4 → Sz := ![Nu, Nv, BL, zH]
private theorem Ra (s : Sz)
    (h : Nu ^ 4 * s = s * Nu) :
    s⁻¹ * Nu ^ 4 * s = Nu := by
  calc
    s⁻¹ * Nu ^ 4 * s = s⁻¹ * (Nu ^ 4 * s) := by
      simp only [mul_assoc]
    _ = s⁻¹ * (s * Nu) := by rw [h]
    _ = Nu := by simp
private theorem Rb (s : Sz)
    (h : Nv * s = s * Nv ^ 4) :
    s⁻¹ * Nv * s = Nv ^ 4 := by
  calc
    s⁻¹ * Nv * s = s⁻¹ * (Nv * s) := by
      simp only [mul_assoc]
    _ = s⁻¹ * (s * Nv ^ 4) := by rw [h]
    _ = Nv ^ 4 := by simp
private theorem XU :
    ∀ r ∈ aE.presentation.Qg,
      FreeGroup.lift nT r = 1 := by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.cE nT _ _).2
    simpa [aE.presentation,
      aE.FZ, aE.rD,
      aE.nP, nT, mul_assoc] using
      Ra BL Nw
  · apply (Word.cE nT _ _).2
    simpa [aE.presentation,
      aE.Ga, aE.rE,
      aE.nP, nT, mul_assoc] using
      Rb BL XS
  · apply (Word.cE nT _ _).2
    simpa [aE.presentation,
      aE.FZ, aE.rD,
      aE.nD, nT, mul_assoc] using
      Ra zH Ny
  · apply (Word.cE nT _ _).2
    simpa [aE.presentation,
      aE.Ga, aE.rE,
      aE.nD, nT, mul_assoc] using
      Rb zH XT
def rP : aE.G0 →* Sz :=
  PresentedGroup.toGroup XU
@[simp] theorem YQ (i : Fin 4) :
    rP (PresentedGroup.of i) = nT i :=
  PresentedGroup.toGroup.of XU
def gW : aE.G0 := aE.d
def gX : aE.G0 := aE.e
def gG : aE.G0 :=
  aE.cw aE.nP
def gQ : aE.G0 :=
  aE.cw aE.nD
@[simp] theorem zW :
    gW = PresentedGroup.of (0 : Fin 4) := by
  simp [gW, aE.d, aE.cw,
    aE.rD, FP.cw]
@[simp] theorem zX :
    gX = PresentedGroup.of (1 : Fin 4) := by
  simp [gX, aE.e, aE.cw,
    aE.rE, FP.cw]
@[simp] theorem xG :
    gG = PresentedGroup.of (2 : Fin 4) := by
  simp [gG, aE.cw,
    aE.nP, FP.cw]
@[simp] theorem xO :
    gQ = PresentedGroup.of (3 : Fin 4) := by
  simp [gQ, aE.cw,
    aE.nD, FP.cw]
private theorem abD :
    gG⁻¹ * gW ^ 4 * gG = gW := by
  have h := aE.presentation.vG (0 : Fin 4)
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
    (aE.presentation.relator 0) = 1 at h
  have h' : Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (aE.FZ aE.nP) = 1 := by
    simpa [aE.presentation] using h
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (Word.relation
        (Word.product [Word.inverse aE.nP,
          Word.pow aE.rD 4,
          aE.nP])
        aE.rD) = 1 at h'
  rw [Word.cE] at h'
  rw [zW, xG]
  simpa [aE.rD, aE.nP,
    mul_assoc] using h'
private theorem abE :
    gG⁻¹ * gX * gG = gX ^ 4 := by
  have h := aE.presentation.vG (1 : Fin 4)
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
    (aE.presentation.relator 1) = 1 at h
  have h' : Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (aE.Ga aE.nP) = 1 := by
    simpa [aE.presentation] using h
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (Word.relation
        (Word.product [Word.inverse aE.nP,
          aE.rE, aE.nP])
        (Word.pow aE.rE 4)) = 1 at h'
  rw [Word.cE] at h'
  rw [zX, xG]
  simpa [aE.rE, aE.nP,
    mul_assoc] using h'
private theorem abF :
    gQ⁻¹ * gW ^ 4 * gQ = gW := by
  have h := aE.presentation.vG (2 : Fin 4)
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
    (aE.presentation.relator 2) = 1 at h
  have h' : Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (aE.FZ aE.nD) = 1 := by
    simpa [aE.presentation] using h
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (Word.relation
        (Word.product [Word.inverse aE.nD,
          Word.pow aE.rD 4,
          aE.nD])
        aE.rD) = 1 at h'
  rw [Word.cE] at h'
  rw [zW, xO]
  simpa [aE.rD, aE.nD,
    mul_assoc] using h'
private theorem abG :
    gQ⁻¹ * gX * gQ = gX ^ 4 := by
  have h := aE.presentation.vG (3 : Fin 4)
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
    (aE.presentation.relator 3) = 1 at h
  have h' : Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (aE.Ga aE.nD) = 1 := by
    simpa [aE.presentation] using h
  change Word.eval (fun i : Fin 4 =>
      (PresentedGroup.of i : aE.G0))
      (Word.relation
        (Word.product [Word.inverse aE.nD,
          aE.rE, aE.nD])
        (Word.pow aE.rE 4)) = 1 at h'
  rw [Word.cE] at h'
  rw [zX, xO]
  simpa [aE.rE, aE.nD,
    mul_assoc] using h'
private theorem WM :
    gG * gW = gW ^ 4 * gG := by
  calc
    gG * gW =
        gG * (gG⁻¹ * gW ^ 4 * gG) := by
          rw [abD]
    _ = gW ^ 4 * gG := by group
private theorem OX :
    gG * gX ^ 4 = gX * gG := by
  calc
    gG * gX ^ 4 =
        gG * (gG⁻¹ * gX * gG) := by
          rw [abE]
    _ = gX * gG := by group
private theorem WO :
    gQ * gW = gW ^ 4 * gQ := by
  calc
    gQ * gW =
        gQ * (gQ⁻¹ * gW ^ 4 * gQ) := by
          rw [abF]
    _ = gW ^ 4 * gQ := by group
private theorem OY :
    gQ * gX ^ 4 = gX * gQ := by
  calc
    gQ * gX ^ 4 =
        gQ * (gQ⁻¹ * gX * gQ) := by
          rw [abG]
    _ = gX * gQ := by group
def iE : Base →* aE.G0 :=
  FreeGroup.lift ![gW, gX]
@[simp] theorem Fy :
    iE aed = gW := by
  simp [iE, aed, aD.d]
@[simp] theorem FH :
    iE oN = gX := by
  simp [iE, oN, aD.e]
private theorem Br
    (s : aE.G0)
    (hd : s * gW = gW ^ 4 * s)
    (he : s * gX ^ 4 = gX * s) (x : Base) :
    s * iE (tZ x) =
      iE (Bq x) * s := by
  have hconj :
      (MulAut.conj s).toMonoidHom.comp
          (iE.comp tZ) =
        iE.comp Bq := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change s * gW * s⁻¹ = gW ^ 4
      calc
        s * gW * s⁻¹ = (gW ^ 4 * s) * s⁻¹ := by
          rw [hd]
        _ = gW ^ 4 := by simp
    · change s * gX ^ 4 * s⁻¹ = gX
      calc
        s * gX ^ 4 * s⁻¹ = (gX * s) * s⁻¹ := by
          rw [he]
        _ = gX := by simp
  have hx := DFunLike.congr_fun hconj x
  change s * iE (tZ x) * s⁻¹ =
    iE (Bq x) at hx
  calc
    s * iE (tZ x) =
        (s * iE (tZ x) * s⁻¹) * s := by
          group
    _ = iE (Bq x) * s := by rw [hx]
private theorem SY
    (a : aD.A0) :
    gG * iE (a : Base) =
      iE (aD.wX a : Base) * gG := by
  obtain ⟨x, rfl⟩ := aD.aeB.surjective a
  simpa [tZ, Bq] using
    Br gG WM
    OX x
def lA : G1 →* aE.G0 :=
  HNNExtension.lift iE gG SY
@[simp] theorem zS (x : Base) :
    lA (IU x) = iE x := by
  simp [lA, IU, aD.of0]
@[simp] theorem Qb :
    lA aD.s1 = gG := by
  simp [lA, aD.s1]
private theorem RB
    (a : aD.A1) :
    gQ * lA (a : G1) =
      lA (aD.agn a : G1) * gQ := by
  obtain ⟨a0, rfl⟩ := aD.aeS.surjective a
  obtain ⟨x, rfl⟩ := aD.aeB.surjective a0
  simpa [tZ, Bq, lA,
    aD.of0] using
    Br gQ WO
    OY x
def qI : Sz →* aE.G0 :=
  HNNExtension.lift lA gQ RB
@[simp] theorem RZ (x : G1) :
    qI (vh x) = lA x := by
  simp [qI, vh, aD.of1]
@[simp] theorem acj : qI Nu = gW := by
  change qI (vh (IU aed)) = gW
  rw [RZ, zS, Fy]
@[simp] theorem acn : qI Nv = gX := by
  change qI (vh (IU oN)) = gX
  rw [RZ, zS, FH]
@[simp] theorem abk : qI BL = gG := by
  change qI (vh aD.s1) = gG
  rw [RZ, Qb]
@[simp] theorem Wj : qI zH = gQ := by
  simp [qI, zH, aD.ZK]
@[simp] theorem GS : rP gW = Nu := by
  rw [zW, YQ]
  rfl
@[simp] theorem GU : rP gX = Nv := by
  rw [zX, YQ]
  rfl
@[simp] theorem Ol : rP gG = BL := by
  rw [xG, YQ]
  rfl
@[simp] theorem Om : rP gQ = zH := by
  rw [xO, YQ]
  rfl
theorem LQ :
    qI.comp rP = MonoidHom.id aE.G0 := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp [nT]
private theorem Oj :
    rP.comp lA = vh := by
  apply HNNExtension.hom_ext
  · apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change rP (lA (IU aed)) =
        vh (IU aed)
      rw [zS, Fy, GS]
      rfl
    · change rP (lA (IU oN)) =
        vh (IU oN)
      rw [zS, FH, GU]
      rfl
  · change rP (lA aD.s1) =
      vh aD.s1
    rw [Qb, Ol]
    rfl
theorem Xc :
    rP.comp qI = MonoidHom.id Sz := by
  apply HNNExtension.hom_ext
  · apply MonoidHom.ext
    intro x
    change rP (qI (vh x)) = vh x
    rw [RZ]
    exact DFunLike.congr_fun Oj x
  · change rP (qI zH) = zH
    rw [Wj, Om]
noncomputable def CQ : aE.G0 ≃* Sz :=
  MonoidHom.toMulEquiv rP qI
    LQ Xc
@[simp] theorem tP (x : aE.G0) :
    CQ x = rP x := rfl
end
end tD
end Undecidability
end
section
namespace Undecidability
namespace pQ
open Function
open tD
open aE
noncomputable section
def kq : Fin 4 → Sz := ![Nu, Nv, zH, BL]
private theorem YF :
    ∀ r ∈ presentation.Qg, FreeGroup.lift kq r = 1 := by
  rintro r ⟨i, rfl⟩
  fin_cases i
  · apply (Word.cE kq _ _).2
    have h : zH⁻¹ * Nu ^ 4 * zH = Nu := by
      calc
        _ = zH⁻¹ * (Nu ^ 4 * zH) := by simp [mul_assoc]
        _ = zH⁻¹ * (zH * Nu) := by rw [Ny]
        _ = Nu := by simp
    simpa [presentation, FZ, rD, nP, kq,
      mul_assoc] using h
  · apply (Word.cE kq _ _).2
    have h : zH⁻¹ * Nv * zH = Nv ^ 4 := by
      calc
        _ = zH⁻¹ * (Nv * zH) := by simp [mul_assoc]
        _ = zH⁻¹ * (zH * Nv ^ 4) := by rw [XT]
        _ = Nv ^ 4 := by simp
    simpa [presentation, Ga, rE, nP, kq,
      mul_assoc] using h
  · apply (Word.cE kq _ _).2
    have h : BL⁻¹ * Nu ^ 4 * BL = Nu := by
      calc
        _ = BL⁻¹ * (Nu ^ 4 * BL) := by simp [mul_assoc]
        _ = BL⁻¹ * (BL * Nu) := by rw [Nw]
        _ = Nu := by simp
    simpa [presentation, FZ, rD, nD, kq,
      mul_assoc] using h
  · apply (Word.cE kq _ _).2
    have h : BL⁻¹ * Nv * BL = Nv ^ 4 := by
      calc
        _ = BL⁻¹ * (Nv * BL) := by simp [mul_assoc]
        _ = BL⁻¹ * (BL * Nv ^ 4) := by rw [XS]
        _ = Nv ^ 4 := by simp
    simpa [presentation, Ga, rE, nD, kq,
      mul_assoc] using h
def oF : G0 →* Sz :=
  PresentedGroup.toGroup YF
@[simp] theorem Dt (i : Fin 4) :
    oF (PresentedGroup.of i) = kq i := by
  simp [oF]
@[simp] theorem swappedToHNN_stable_one :
    oF (stable 1) = BL := by
  simp [stable, aE.cw, Sl, nD,
    FP.cw, kq]
def qU (w : List (Fin 2)) : Sz :=
  Thue.bD BL zH w
@[simp] theorem LZ (w : List (Fin 2)) :
    rP (cw (fO w)) = qU w := by
  simp only [aE.cw, FP.cw, fO,
    Word.Cv, qU, Thue.bD]
  rw [map_list_prod]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  fin_cases i <;> simp [nT, nP, nD]
@[simp] theorem aeM : rP aE.d = Nu := by
  simpa [gW] using GS
@[simp] theorem aeN : rP aE.e = Nv := by
  simpa [gX] using GU
@[simp] theorem toHNN_stable_zero : rP (stable 0) = BL := by
  simpa [gG, stable, Sl] using Ol
@[simp] theorem toHNN_stable_one : rP (stable 1) = zH := by
  simpa [gQ, stable, Sl] using Om
private theorem abV (datum : Thue.aF) (i : Fin 3) :
    a datum i = aE.d ^ (i.val + 1) *
      cw (fO (datum.F i)) *
        aE.e ^ (i.val + 1) := by
  simp [a, ags, cw, FP.cw, Word.LH,
    aE.d, aE.e, rD, rE, mul_assoc]
private theorem abW (datum : Thue.aF) (i : Fin 3) :
    b datum i = aE.d ^ (i.val + 1) *
      cw (fO (datum.E i)) *
        aE.e ^ (i.val + 1) := by
  simp [b, agt, cw, FP.cw, Word.LH,
    aE.d, aE.e, rD, rE, mul_assoc]
@[simp] theorem aeK (datum : Thue.aF) (i : Fin 3) :
    rP (a datum i) =
      Nu ^ (i.val + 1) * qU (datum.F i) *
        Nv ^ (i.val + 1) := by
  rw [abV, map_mul, map_mul, map_pow, map_pow,
    aeM, aeN, LZ]
@[simp] theorem aeL (datum : Thue.aF) (i : Fin 3) :
    rP (b datum i) =
      Nu ^ (i.val + 1) * qU (datum.E i) *
        Nv ^ (i.val + 1) := by
  rw [abW, map_mul, map_mul, map_pow, map_pow,
    aeM, aeN, LZ]
end
end pQ
end Undecidability
end
section
namespace Undecidability
namespace Gq
open bY
open aD
noncomputable section
theorem QI :
    of1.comp of0 = FreeGroup.lift ![d3, e3] := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> rfl
theorem xW :
    DE3 = MonoidHom.range (of1.comp of0) := by
  have hset : Set.range ![d3, e3] = ({d3, e3} : Set dL) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      rcases hx with rfl | hx
      · exact ⟨0, rfl⟩
      · have hx' : x = e3 := by simpa using hx
        exact ⟨1, hx'.symm⟩
  rw [DE3, QI, FreeGroup.range_lift_eq_closure, hset]
end
end Gq
end Undecidability
namespace Undecidability
namespace vP
open aD
open aE
open tD
open pQ
open nV
noncomputable section
abbrev Fw :=
  aV.Fe (G := aD.Base)
abbrev VK := aV.ReducedWord A0 B0
def tq : Bool → ℤˣ
  | true => 1
  | false => -1
@[simp] theorem Ds : tq true = 1 := rfl
def jI (rules : Fin 3 → List (Fin 2)) : Basis × Bool → List (Fin 2)
  | (.inl beta, _) => [beta]
  | (.inr i, true) => rules i
  | (.inr i, false) => (rules i).reverse
theorem AG
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) : jI rules x ≠ [] := by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta => simp [jI]
  | inr i =>
      cases sign <;> simp [jI, hne i]
def run (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) : List Fw :=
  colors.dropLast.map (fun color ↦
      { color := color, sign := u, coeff := 1 }) ++
    [{ color := colors.getLast hne, sign := u, coeff := dH }]
@[simp] theorem Sj (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    run colors hne u dH ≠ [] := by
  simp [run]
private theorem NA
    (u : ℤˣ) (l : List Fw)
    (hsign : ∀ s ∈ l, s.sign = u) :
    l.IsChain (aV.Rel A0 B0) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
          rw [List.isChain_cons_cons]
          constructor
          · intro _ _
            rw [hsign x (by simp), hsign y (by simp)]
          · apply ih
            intro z hz
            exact hsign z (by simp [hz])
theorem acH (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    (run colors hne u dH).IsChain (aV.Rel A0 B0) := by
  apply NA u
  intro s hs
  simp only [run, List.mem_append, List.mem_map, List.mem_singleton] at hs
  rcases hs with ⟨color, ael, rfl⟩ | rfl <;> rfl
@[simp] theorem run_getLast (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    (run colors hne u dH).getLast (Sj colors hne u dH) =
      { color := colors.getLast hne, sign := u, coeff := dH } := by
  simp [run]
@[simp] theorem run_head_color (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    ((run colors hne u dH).head
      (Sj colors hne u dH)).color = colors.head hne := by
  cases colors with
  | nil => exact (hne rfl).elim
  | cons c cs =>
      cases cs with
      | nil => simp [run]
      | cons d ds => simp [run]
@[simp] theorem run_head_sign (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    ((run colors hne u dH).head
      (Sj colors hne u dH)).sign = u := by
  cases colors with
  | nil => exact (hne rfl).elim
  | cons c cs =>
      cases cs with
      | nil => simp [run]
      | cons d ds => simp [run]
def lV (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    List Fw :=
  run (jI rules x) (AG rules hne x)
    (tq x.2) dH
@[simp] theorem je
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    lV rules hne x dH ≠ [] :=
  Sj _ _ _ _
theorem Ze
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    (lV rules hne x dH).IsChain
      (aV.Rel A0 B0) :=
  acH _ _ _ _
theorem Xt
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) :
    (jI rules x).head (AG rules hne x) =
      kR rules hne x := by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta => cases sign <;> simp [jI, kR]
  | inr i =>
      cases sign
      · simp [jI, kR, YP]
      · simp [jI, kR, WS]
theorem SO
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) :
    (jI rules x).getLast (AG rules hne x) =
      qK rules hne x := by
  rcases x with ⟨q, sign⟩
  cases q with
  | inl beta => cases sign <;> simp [jI, qK]
  | inr i =>
      cases sign
      · simp [jI, qK, WS]
      · simp [jI, qK, YP]
theorem SX
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).head
      (je rules hne x dH)).color =
        kR rules hne x := by
  simp [lV, Xt rules hne x]
theorem Kh
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).head
      (je rules hne x dH)).sign = tq x.2 := by
  simp [lV]
theorem OE
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).getLast
      (je rules hne x dH)).color =
        qK rules hne x := by
  simp [lV, SO rules hne x]
theorem Ee
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).getLast
      (je rules hne x dH)).sign = tq x.2 := by
  simp [lV]
theorem OD
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).getLast
      (je rules hne x dH)).coeff = dH := by
  simp [lV]
def qL : List (Basis × Bool) → aD.Base
  | [] => 1
  | y :: _ => lO y
def kW (rules : Fin 3 → List (Fin 2))
    (hne : ∀ i, rules i ≠ []) : List (Basis × Bool) → List Fw
  | [] => []
  | x :: xs =>
      lV rules hne x (suffix x * qL xs) ++
        kW rules hne xs
def Cw : List (Basis × Bool) → aD.Base
  | [] => 1
  | x :: _ => lO x
private theorem UQ
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x y : Basis × Bool)
    (xd : x.1 = y.1 → x.2 = y.2)
    (OT : aD.Base) :
    aV.Rel A0 B0
      ((lV rules hne x (dN x y)).getLast
        (je rules hne x (dN x y)))
      ((lV rules hne y OT).head
        (je rules hne y OT)) := by
  intro ael hmem
  rw [Ee, Kh]
  by_cases hsign : x.2 = y.2
  · rw [hsign]
  · exfalso
    have sO : qK rules hne x = kR rules hne y := by
      rw [← OE rules hne x (dN x y),
        ← SX rules hne y OT]
      exact ael
    have hnot := Dd
      rules hne x y xd hsign sO
    apply hnot
    have hmem' : dN x y ∈
        HNNExtension.toSubgroup A0 B0 (tq x.2) := by
      simpa only [OD, Ee] using hmem
    cases hx : x.2 <;>
      simpa [rV, tq, hx] using hmem'
theorem UO
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool))
    (xd : letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    (kW rules hne letters).IsChain
      (aV.Rel A0 B0) := by
  induction letters with
  | nil => simp [kW]
  | cons x xs ih =>
      have hxs : xs.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2) :=
        (List.isChain_cons.1 xd).2
      apply List.IsChain.append
        (Ze rules hne x (suffix x * qL xs))
        (ih hxs)
      cases xs with
      | nil => simp [kW]
      | cons y ys =>
          intro a ha b hb
          have haeq : a =
              (lV rules hne x (dN x y)).getLast
                (je rules hne x (dN x y)) := by
            rw [List.getLast?_eq_getLast_of_ne_nil
              (je rules hne x (suffix x * qL (y :: ys)))] at ha
            simpa [qL, dN] using ha.symm
          have hbeq : b =
              (lV rules hne y (suffix y * qL ys)).head
                (je rules hne y (suffix y * qL ys)) := by
            rw [kW] at hb
            rw [List.head?_append_of_ne_nil
              (lV rules hne y (suffix y * qL ys))
              (je rules hne y (suffix y * qL ys))] at hb
            rw [List.head?_eq_some_head
              (je rules hne y (suffix y * qL ys))] at hb
            simpa using hb.symm
          subst a
          subst b
          apply UQ rules hne x y
          exact (List.isChain_cons.1 xd).1 y (by simp)
def jh (colors : List (Fin 2)) (u : ℤˣ) :
    aO.Extension A0 B0 wX :=
  (colors.map fun color ↦
    aV.jK A0 B0 wX color ^ (u : ℤ)).prod
@[simp] theorem LO (g : aD.Base) :
    aO.baseEmbedding A0 B0 wX g = Az g := rfl
@[simp] theorem nZ :
    aO.baseEmbedding A0 B0 wX
      (1 : aD.Base) = 1 :=
  map_one _
@[simp] theorem aaO :
    Az aD.d = Nu := rfl
@[simp] theorem aaP :
    Az aD.e = Nv := rfl
theorem PZ (i : Fin 3) :
    aO.baseEmbedding A0 B0 wX
        (aD.d ^ iW i) = Nu ^ (i.val + 1) := by
  rw [LO, map_zpow, aaO]
  change Nu ^ iW i = Nu ^ (i.val + 1)
  rw [show iW i = ((i.val + 1 : ℕ) : ℤ) by simp [iW]]
  exact zpow_natCast _ _
theorem Qa (i : Fin 3) :
    aO.baseEmbedding A0 B0 wX
        (aD.e ^ iW i) = Nv ^ (i.val + 1) := by
  rw [LO, map_zpow, aaP]
  change Nv ^ iW i = Nv ^ (i.val + 1)
  rw [show iW i = ((i.val + 1 : ℕ) : ℤ) by simp [iW]]
  exact zpow_natCast _ _
theorem adz (colors : List (Fin 2)) (hne : colors ≠ [])
    (u : ℤˣ) (dH : aD.Base) :
    ((run colors hne u dH).map fun s ↦
      aV.jK A0 B0 wX s.color ^ (s.sign : ℤ) *
        aO.baseEmbedding A0 B0 wX s.coeff).prod =
      jh colors u *
        aO.baseEmbedding A0 B0 wX dH := by
  let letter : Fin 2 → aO.Extension A0 B0 wX := fun color ↦
    aV.jK A0 B0 wX color ^ (u : ℤ)
  have Wk :
      (colors.dropLast.map letter).prod * letter (colors.getLast hne) =
        jh colors u := by
    unfold jh
    change (colors.dropLast.map letter).prod * letter (colors.getLast hne) =
      (colors.map letter).prod
    calc
      _ = (colors.dropLast.map letter ++
          [letter (colors.getLast hne)]).prod := by
        rw [List.prod_append]
        simp
      _ = (colors.map letter).prod := by
        apply congrArg List.prod
        rw [← List.map_singleton, ← List.map_append,
          List.dropLast_append_getLast hne]
  rw [show run colors hne u dH =
      colors.dropLast.map (fun color ↦
        { color := color, sign := u, coeff := 1 }) ++
      [{ color := colors.getLast hne, sign := u, coeff := dH }] from rfl]
  rw [List.map_append, List.prod_append]
  simp only [List.map_map, List.map_singleton, List.prod_singleton]
  have ahp :
      colors.dropLast.map
          ((fun s ↦
            aV.jK A0 B0 wX s.color ^ (s.sign : ℤ) *
              aO.baseEmbedding A0 B0 wX s.coeff) ∘
            fun color ↦ ({ color := color, sign := u, coeff := 1 } : Fw)) =
        colors.dropLast.map letter := by
    apply List.map_congr_left
    intro color _
    change aV.jK A0 B0 wX color ^ (u : ℤ) *
        aO.baseEmbedding A0 B0 wX 1 = letter color
    rw [nZ, mul_one]
  rw [ahp]
  change (colors.dropLast.map letter).prod *
      (letter (colors.getLast hne) *
        aO.baseEmbedding A0 B0 wX dH) =
    jh colors u *
      aO.baseEmbedding A0 B0 wX dH
  rw [← mul_assoc, Wk]
theorem EO (colors : List (Fin 2)) :
    jh colors 1 = qU colors := by
  simp only [jh, qU, Thue.bD]
  congr 1
  apply List.map_congr_left
  intro color ael
  fin_cases color <;> rfl
theorem GQ (colors : List (Fin 2)) :
    jh colors.reverse (-1) = (jh colors 1)⁻¹ := by
  have hneg : ((-1 : ℤˣ) : ℤ) = -1 := by norm_num
  have hone : ((1 : ℤˣ) : ℤ) = 1 := by norm_num
  simp only [jh, hneg, hone, zpow_neg, zpow_one]
  rw [List.prod_inv_reverse]
  rw [List.map_reverse]
  have hmap :
      colors.map (fun color ↦
          (aV.jK A0 B0 wX color)⁻¹) =
        (colors.map fun color ↦
          aV.jK A0 B0 wX color).map (fun x ↦ x⁻¹) := by
    rw [List.map_map]
    rfl
  rw [hmap]
theorem qg (color : Fin 2) :
    jh [color] 1 =
      aV.jK A0 B0 wX color := by
  simp [jh]
theorem EU (color : Fin 2) :
    jh [color] (-1) =
      (aV.jK A0 B0 wX color)⁻¹ := by
  have hneg : ((-1 : ℤˣ) : ℤ) = -1 := by norm_num
  simp [jh, hneg]
theorem Oo (beta : Fin 2) :
    rP (stable beta) =
      aV.jK A0 B0 wX beta := by
  fin_cases beta <;> rfl
def lJ (rules : Fin 3 → List (Fin 2)) (x : Basis × Bool) :
    aO.Extension A0 B0 wX :=
  aO.baseEmbedding A0 B0 wX (lO x) *
    jh (jI rules x) (tq x.2) *
      aO.baseEmbedding A0 B0 wX (suffix x)
theorem Ec (datum : Thue.aF) (q : Basis) :
    lJ datum.F (q, true) = rP (mO datum q) := by
  cases q with
  | inl beta =>
      rw [lJ, lO, suffix, jI, Ds,
        qg, mO, Oo]
      simp only [nZ, one_mul, mul_one]
  | inr i =>
      rw [lJ, lO, suffix, jI, Ds,
        EO, PZ, Qa]
      change _ = rP (a datum i)
      exact (aeK datum i).symm
theorem Ed (datum : Thue.aF) (q : Basis) :
    lJ datum.E (q, true) = rP (nQ datum q) := by
  cases q with
  | inl beta =>
      rw [lJ, lO, suffix, jI, Ds,
        qg, nQ, Oo]
      simp only [nZ, one_mul, mul_one]
  | inr i =>
      rw [lJ, lO, suffix, jI, Ds,
        EO, PZ, Qa]
      change _ = rP (b datum i)
      exact (aeL datum i).symm
theorem Iq
    (rules : Fin 3 → List (Fin 2)) (q : Basis) :
    lJ rules (q, false) = (lJ rules (q, true))⁻¹ := by
  cases q with
  | inl beta =>
      change
        aO.baseEmbedding A0 B0 wX 1 *
            jh [beta] (-1) *
              aO.baseEmbedding A0 B0 wX 1 =
          (aO.baseEmbedding A0 B0 wX 1 *
              jh [beta] 1 *
                aO.baseEmbedding A0 B0 wX 1)⁻¹
      rw [EU, qg]
      simp only [nZ]
      group
  | inr i =>
      change
        aO.baseEmbedding A0 B0 wX
              (aD.e ^ (-iW i)) *
            jh (rules i).reverse (-1) *
              aO.baseEmbedding A0 B0 wX
                (aD.d ^ (-iW i)) =
          (aO.baseEmbedding A0 B0 wX
                (aD.d ^ iW i) *
              jh (rules i) 1 *
                aO.baseEmbedding A0 B0 wX
                  (aD.e ^ iW i))⁻¹
      rw [GQ]
      simp only [map_zpow, zpow_neg, map_inv]
      group
theorem abf (datum : Thue.aF) (x : Basis × Bool) :
    lJ datum.F x =
      if x.2 then rP (mO datum x.1)
      else (rP (mO datum x.1))⁻¹ := by
  rcases x with ⟨q, sign⟩
  cases sign
  · rw [Iq, Ec]
    rfl
  · simpa using Ec datum q
theorem abg (datum : Thue.aF) (x : Basis × Bool) :
    lJ datum.E x =
      if x.2 then rP (nQ datum x.1)
      else (rP (nQ datum x.1))⁻¹ := by
  rcases x with ⟨q, sign⟩
  cases sign
  · rw [Iq, Ed]
    rfl
  · simpa using Ed datum q
theorem aam
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool) (dH : aD.Base) :
    ((lV rules hne x dH).map fun s ↦
      aV.jK A0 B0 wX s.color ^ (s.sign : ℤ) *
        aO.baseEmbedding A0 B0 wX s.coeff).prod =
      jh (jI rules x) (tq x.2) *
        aO.baseEmbedding A0 B0 wX dH :=
  adz _ _ _ _
theorem aal
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool)) :
    aO.baseEmbedding A0 B0 wX (Cw letters) *
        ((kW rules hne letters).map fun s ↦
          aV.jK A0 B0 wX s.color ^ (s.sign : ℤ) *
            aO.baseEmbedding A0 B0 wX s.coeff).prod =
      (letters.map (lJ rules)).prod := by
  induction letters with
  | nil =>
      simp only [Cw, kW, List.map_nil, List.prod_nil,
        nZ, one_mul]
  | cons x xs ih =>
      rw [Cw, kW, List.map_append, List.prod_append,
        aam]
      cases xs with
      | nil =>
          simp only [qL, lJ, kW, List.map_nil,
            List.prod_nil, List.map_singleton, List.prod_singleton, mul_one]
          exact (mul_assoc _ _ _).symm
      | cons y ys =>
          simp only [Cw, List.map_cons, List.prod_cons] at ih ⊢
          rw [map_mul]
          rw [← ih]
          simp only [qL, lJ]
          group
theorem Ip
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool)) (Wk : letters ≠ []) :
    kW rules hne letters ≠ [] := by
  cases letters with
  | nil => exact (Wk rfl).elim
  | cons x xs =>
      intro happ
      have acq := (List.append_eq_nil_iff.mp happ).1
      exact je rules hne x _ acq
def tO
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool))
    (xd : letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    VK where
  head := Cw letters
  toList := kW rules hne letters
  chain := UO rules hne letters xd
theorem LJ
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool))
    (xd : letters.IsChain (fun x y ↦ x.1 = y.1 → x.2 = y.2)) :
    aV.eval A0 B0 wX
        (tO rules hne letters xd) =
      (letters.map (lJ rules)).prod := by
  simpa [aV.eval, tO] using
    aal rules hne letters
theorem Zb (datum : Thue.aF)
    (letters : List (Basis × Bool)) :
    (letters.map (lJ datum.F)).prod =
      rP (FreeGroup.lift (mO datum) (FreeGroup.mk letters)) := by
  rw [FreeGroup.lift_mk, map_list_prod]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q, sign⟩ _
  rw [abf]
  cases sign <;> simp <;> rfl
theorem Zd (datum : Thue.aF)
    (letters : List (Basis × Bool)) :
    (letters.map (lJ datum.E)).prod =
      rP (FreeGroup.lift (nQ datum) (FreeGroup.mk letters)) := by
  rw [FreeGroup.lift_mk, map_list_prod]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨q, sign⟩ _
  rw [abg]
  cases sign <;> simp <;> rfl
def Bw (datum : Thue.aF) (w : FreeGroup Basis) : VK :=
  tO datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x := w))
def BG (datum : Thue.aF) (w : FreeGroup Basis) : VK :=
  tO datum.E datum.MU w.toWord
    (FreeGroup.isReduced_toWord (x := w))
theorem KZ (datum : Thue.aF) (w : FreeGroup Basis) :
    aV.eval A0 B0 wX (Bw datum w) =
      rP (FreeGroup.lift (mO datum) w) := by
  unfold Bw
  rw [LJ datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x := w)), Zb, FreeGroup.mk_toWord]
theorem Lb (datum : Thue.aF) (w : FreeGroup Basis) :
    aV.eval A0 B0 wX (BG datum w) =
      rP (FreeGroup.lift (nQ datum) w) := by
  unfold BG
  rw [LJ datum.E datum.MU w.toWord
    (FreeGroup.isReduced_toWord (x := w)), Zd, FreeGroup.mk_toWord]
private theorem DA {w : FreeGroup Basis} (hw : w ≠ 1) :
    w.toWord ≠ [] := by
  intro hnil
  apply hw
  rw [← FreeGroup.mk_toWord (x := w), hnil]
  rfl
theorem Bz (datum : Thue.aF)
    {w : FreeGroup Basis} (hw : w ≠ 1) :
    (Bw datum w).toList ≠ [] :=
  Ip datum.F datum.F_nonempty w.toWord
    (DA hw)
theorem BH (datum : Thue.aF)
    {w : FreeGroup Basis} (hw : w ≠ 1) :
    (BG datum w).toList ≠ [] :=
  Ip datum.E datum.MU w.toWord
    (DA hw)
theorem acN (datum : Thue.aF) {w : FreeGroup Basis}
    (hw : w ≠ 1) : FreeGroup.lift (mO datum) w ≠ 1 := by
  have hflat := aV.JZ A0 B0 wX
    (Bw datum w) (Bz datum hw)
  intro agy
  apply hflat
  rw [KZ, agy, map_one]
  rfl
theorem acO (datum : Thue.aF) {w : FreeGroup Basis}
    (hw : w ≠ 1) : FreeGroup.lift (nQ datum) w ≠ 1 := by
  have hflat := aV.JZ A0 B0 wX
    (BG datum w) (BH datum hw)
  intro agy
  apply hflat
  rw [Lb, agy, map_one]
  rfl
theorem RV (datum : Thue.aF) :
    Function.Injective (FreeGroup.lift (mO datum)) := by
  apply (injective_iff_map_eq_one _).2
  intro w hw
  by_contra hne
  exact acN datum hne hw
theorem RW (datum : Thue.aF) :
    Function.Injective (FreeGroup.lift (nQ datum)) := by
  apply (injective_iff_map_eq_one _).2
  intro w hw
  by_contra hne
  exact acO datum hne hw
theorem La (datum : Thue.aF)
    {w : FreeGroup Basis} (hw : w ≠ 1) :
    rP (FreeGroup.lift (mO datum) w) ∉
      bY.DE3 := by
  intro hmem
  have hflat := aV.wZ A0 B0 wX
    (Bw datum w) (Bz datum hw)
  apply hflat
  rw [KZ]
  rw [Gq.xW] at hmem
  exact hmem
theorem Lc (datum : Thue.aF)
    {w : FreeGroup Basis} (hw : w ≠ 1) :
    rP (FreeGroup.lift (nQ datum) w) ∉
      bY.DE3 := by
  intro hmem
  have hflat := aV.wZ A0 B0 wX
    (BG datum w) (BH datum hw)
  apply hflat
  rw [Lb]
  rw [Gq.xW] at hmem
  exact hmem
theorem Xh (datum : Thue.aF) :
    Uc datum = MonoidHom.range (FreeGroup.lift (mO datum)) := by
  unfold Uc
  rw [FreeGroup.range_lift_eq_closure]
theorem Xi (datum : Thue.aF) :
    Vc datum = MonoidHom.range (FreeGroup.lift (nQ datum)) := by
  unfold Vc
  rw [FreeGroup.range_lift_eq_closure]
theorem acR (datum : Thue.aF) : YS datum := by
  refine
    { afC := RV datum
      afE := RW datum
      correspondence := ?_ }
  let aeQ : FreeGroup Basis ≃*
      MonoidHom.range (FreeGroup.lift (mO datum)) :=
    MonoidHom.ofInjective (RV datum)
  let afD : FreeGroup Basis ≃*
      MonoidHom.range (FreeGroup.lift (nQ datum)) :=
    MonoidHom.ofInjective (RW datum)
  let agq : Uc datum ≃*
      MonoidHom.range (FreeGroup.lift (mO datum)) :=
    MulEquiv.subgroupCongr (Xh datum)
  let afs : Vc datum ≃*
      MonoidHom.range (FreeGroup.lift (nQ datum)) :=
    MulEquiv.subgroupCongr (Xi datum)
  let equiv : Uc datum ≃* Vc datum :=
    agq.trans (aeQ.symm.trans (afD.trans afs.symm))
  refine ⟨equiv, ?_⟩
  intro q
  have hu : agq ⟨mO datum q, PI datum q⟩ =
      aeQ (FreeGroup.of q) := by
    ext
    rw [MonoidHom.ofInjective_apply]
    simp [agq]
  have hv : afs ⟨nQ datum q, abQ datum q⟩ =
      afD (FreeGroup.of q) := by
    ext
    rw [MonoidHom.ofInjective_apply]
    simp [afs]
  change ((equiv ⟨mO datum q, PI datum q⟩ : Vc datum) : G0) =
    nQ datum q
  simp only [equiv, MulEquiv.trans_apply, hu, aeQ.symm_apply_apply,
    ← hv, afs.symm_apply_apply]
end
end vP
end Undecidability
end
section
namespace Undecidability
namespace kM
open MZ
open bY
open aD
noncomputable section
structure eD (datum : Thue.aF) : Prop where
  abP : U datum ⊓ DE3 = ⊥
  abR : V datum ⊓ DE3 = ⊥
private theorem mo
    {G : Type*} [Group G] {H K : Subgroup G}
    (hinter : H ⊓ K = ⊥) {x : G} (hxH : x ∈ H) (hxK : x ∈ K) :
    x = 1 := by
  have hx : x ∈ (⊥ : Subgroup G) := by
    rw [← hinter]
    exact ⟨hxH, hxK⟩
  simpa using hx
private theorem Bl
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) (a : U datum) :
    (a : dL) ∈ kL ↔
      (jC datum hfree a : dL) ∈ kL := by
  constructor
  · intro ha
    have ha1 : (a : dL) = 1 :=
      mo hinter.abP a.property
        (Mh ha)
    have ha' : a = 1 := Subtype.ext ha1
    subst a
    simp
  · intro hpa
    have ahx : (jC datum hfree a : dL) = 1 :=
      mo hinter.abR
        (jC datum hfree a).property (Mh hpa)
    have hpa' : jC datum hfree a = 1 := Subtype.ext ahx
    have ha' : a = 1 := (jC datum hfree).injective (by simpa using hpa')
    subst a
    simp
theorem lT
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) (a : U datum) :
    (a : dL) ∈ kL ↔
      (jC datum hfree a : dL) ∈ kL :=
  Bl datum hfree hinter a
private theorem Nc
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) (a : U datum) :
    (a : dL) ∈ wJ ↔
      (jC datum hfree a : dL) ∈ wJ := by
  constructor
  · intro ha
    have ha1 : (a : dL) = 1 :=
      mo hinter.abP a.property
        (Ml ha)
    have ha' : a = 1 := Subtype.ext ha1
    subst a
    simp
  · intro hpa
    have ahx : (jC datum hfree a : dL) = 1 :=
      mo hinter.abR
        (jC datum hfree a).property (Ml hpa)
    have hpa' : jC datum hfree a = 1 := Subtype.ext ahx
    have ha' : a = 1 := (jC datum hfree).injective (by simpa using hpa')
    subst a
    simp
private theorem wC
    (datum : Thue.aF) (hfree : aY datum) :
    CD datum hfree ≤
      eo
        (A := U datum) (B := V datum) (phi := jC datum hfree) kL := by
  rw [CD, Subgroup.closure_le]
  intro x hx
  rcases hx with hx | hx
  · have hc : x = c datum hfree := by simpa using hx
    subst x
    have ht : (HNNExtension.t : oH datum hfree) ∈
        eo
          (A := U datum) (B := V datum) (phi := jC datum hfree) kL := by
      apply Subgroup.subset_closure
      exact Or.inr rfl
    simpa [c] using
      (eo
        (A := U datum) (B := V datum) (phi := jC datum hfree) kL).inv_mem ht
  · have hd : x = of3 datum hfree d3 := by simpa using hx
    subst x
    apply Subgroup.subset_closure
    apply Or.inl
    exact ⟨d3, Subgroup.subset_closure (by simp), rfl⟩
theorem JK
    (datum : Thue.aF) (hfree : aY datum)
    (_hinter : eD datum) :
    CD datum hfree =
      eo
        (A := U datum) (B := V datum) (phi := jC datum hfree)
        kL := by
  apply le_antisymm
  · exact wC datum hfree
  · rw [eo, Subgroup.closure_le]
    intro x hx
    rcases hx with hx | hx
    · rcases hx with ⟨a, ha, rfl⟩
      let K : Subgroup dL := (CD datum hfree).comap (of3 datum hfree)
      have hdK : kL ≤ K := by
        rw [kL, Subgroup.closure_le, Set.singleton_subset_iff]
        change of3 datum hfree d3 ∈ CD datum hfree
        apply Subgroup.subset_closure
        simp
      exact hdK ha
    · rw [Set.mem_singleton_iff] at hx
      subst x
      have hc : c datum hfree ∈ CD datum hfree := by
        apply Subgroup.subset_closure
        simp
      simpa [c] using (CD datum hfree).inv_mem hc
abbrev Ek
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) :=
  HNNExtension kL
    (og (A := U datum) kL)
    (nO (B := V datum) kL)
    (oC kL (lT datum hfree hinter))
def vV
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) :
    Ek datum hfree hinter ≃* CD datum hfree :=
  (jt kL
      (lT datum hfree hinter)).trans
    (MulEquiv.subgroupCongr
      (JK datum hfree hinter).symm)
@[simp] theorem dRestrictedEquivCD_of_coe
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) (x : kL) :
    ((vV datum hfree hinter (HNNExtension.of x) :
        CD datum hfree) : oH datum hfree) =
      of3 datum hfree (x : dL) := by
  change
    ((jt kL
        (lT datum hfree hinter)
        (HNNExtension.of x) :
      eo
        (A := U datum) (B := V datum) (phi := jC datum hfree)
        kL) : oH datum hfree) = _
  exact oL kL
    (lT datum hfree hinter) (HNNExtension.of x)
@[simp] theorem Np
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) :
    ((vV datum hfree hinter
        (HNNExtension.t : Ek datum hfree hinter) :
      CD datum hfree) : oH datum hfree) = HNNExtension.t := by
  change
    ((jt kL
        (lT datum hfree hinter)
        (HNNExtension.t : Ek datum hfree hinter) :
      eo
        (A := U datum) (B := V datum) (phi := jC datum hfree)
        kL) : oH datum hfree) = _
  exact oL kL
    (lT datum hfree hinter)
      (HNNExtension.t : Ek datum hfree hinter)
@[simp] theorem dRestrictedEquivCD_inv_t_coe
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) :
    ((vV datum hfree hinter
        ((HNNExtension.t : Ek datum hfree hinter)⁻¹) :
      CD datum hfree) : oH datum hfree) = c datum hfree := by
  rw [map_inv]
  change
    (((vV datum hfree hinter
        (HNNExtension.t : Ek datum hfree hinter) :
      CD datum hfree) : oH datum hfree))⁻¹ = _
  rw [Np]
  rfl
private theorem JL
    (datum : Thue.aF) (hfree : aY datum) :
    CE datum hfree ≤
      eo
        (A := U datum) (B := V datum) (phi := jC datum hfree) wJ := by
  rw [CE, Subgroup.closure_le]
  intro x hx
  rcases hx with hx | hx
  · have hc : x = c datum hfree := by simpa using hx
    subst x
    have ht : (HNNExtension.t : oH datum hfree) ∈
        eo
          (A := U datum) (B := V datum) (phi := jC datum hfree) wJ := by
      apply Subgroup.subset_closure
      exact Or.inr rfl
    simpa [c] using
      (eo
        (A := U datum) (B := V datum) (phi := jC datum hfree) wJ).inv_mem ht
  · have he : x = of3 datum hfree e3 := by simpa using hx
    subst x
    apply Subgroup.subset_closure
    apply Or.inl
    exact ⟨e3, Subgroup.subset_closure (by simp), rfl⟩
theorem Jh
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) {x : oH datum hfree}
    (hx : x ∈ CD datum hfree) :
    ∃ L : jM datum hfree, sW datum hfree L = x := by
  have hx' := wC datum hfree hx
  rcases mK kL
      (Bl datum hfree hinter) hx' with
    ⟨w, hw, hhead, hcoeff⟩
  exact ⟨⟨w, hhead, hcoeff⟩, hw⟩
theorem Gw
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum) {x : oH datum hfree}
    (hx : x ∈ CE datum hfree) :
    ∃ R : jW datum hfree, qM datum hfree R = x := by
  have hx' := JL datum hfree hx
  rcases mK wJ
      (Nc datum hfree hinter) hx' with
    ⟨w, hw, hhead, hcoeff⟩
  exact ⟨⟨w, hhead, hcoeff⟩, hw⟩
end
end kM
end Undecidability
end
section
namespace Undecidability
namespace Xg
open aD
open aE
open tD
open pQ
open vP
open nV
noncomputable section
def KT : aO.Extension A0 B0 wX →*
    aO.Extension A0 B0 wX :=
  oF.comp qI
@[simp] theorem swapHNN_toHNN (x : G0) :
    KT (rP x) = oF x := by
  have h := DFunLike.congr_fun LQ x
  change qI (rP x) = x at h
  change oF (qI (rP x)) = oF x
  rw [h]
@[simp] theorem acJ : KT Nu = Nu := by
  change oF (qI Nu) = Nu
  rw [acj, zW, Dt]
  rfl
@[simp] theorem acK : KT Nv = Nv := by
  change oF (qI Nv) = Nv
  rw [acn, zX, Dt]
  rfl
@[simp] theorem abK : KT BL = zH := by
  change oF (qI BL) = zH
  rw [abk, xG, Dt]
  rfl
@[simp] theorem abL : KT zH = BL := by
  change oF (qI zH) = BL
  rw [Wj, xO, Dt]
  rfl
private theorem Oi :
    KT.comp Az = Az := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change KT Nu = Nu
    exact acJ
  · change KT Nv = Nv
    exact acK
@[simp] theorem swapHNN_baseEmbedding (g : aD.Base) :
    KT (aO.baseEmbedding A0 B0 wX g) =
      aO.baseEmbedding A0 B0 wX g := by
  change KT (Az g) = Az g
  exact DFunLike.congr_fun Oi g
def aeJ : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0
@[simp] theorem swapHNN_stableLetter (color : Fin 2) :
    KT (aV.jK A0 B0 wX color) =
      aV.jK A0 B0 wX (aeJ color) := by
  fin_cases color
  · exact abK
  · exact abL
end
end Xg
end Undecidability
namespace Undecidability
namespace Uv
open aE
end Uv
end Undecidability
end
section
namespace Undecidability
namespace Aa
open aE
open tD
open pQ
open aD
open bY
open kM
open vP
noncomputable section
@[simp] theorem Ue
    (beta : Fin 2) :
    CQ (aE.stable beta) =
      bY.dM beta := by
  rw [tP]
  fin_cases beta <;>
    simp [bY.dM, tD.BL,
      tD.zH]
@[simp] theorem aao
    (datum : Thue.aF) (q : Basis) :
    CQ (aE.mO datum q) =
      bY.mO datum q := by
  cases q with
  | inl beta =>
      exact Ue beta
  | inr i =>
      change CQ (aE.a datum i) =
        bY.a3 datum i
      rw [tP, aeK]
      rfl
@[simp] theorem aap
    (datum : Thue.aF) (q : Basis) :
    CQ (aE.nQ datum q) =
      bY.nQ datum q := by
  cases q with
  | inl beta =>
      exact Ue beta
  | inr i =>
      change CQ (aE.b datum i) =
        bY.b3 datum i
      rw [tP, aeL]
      rfl
theorem Jk
    (datum : Thue.aF) (w : FreeGroup Basis) :
    CQ (FreeGroup.lift (aE.mO datum) w) =
      bY.uLift datum w := by
  let f : FreeGroup Basis →* aD.dL :=
    CQ.toMonoidHom.comp
      (FreeGroup.lift (aE.mO datum))
  have hf : f = bY.uLift datum := by
    apply FreeGroup.ext_hom
    intro q
    simpa [f, bY.uLift] using aao datum q
  exact DFunLike.congr_fun hf w
theorem Jm
    (datum : Thue.aF) (w : FreeGroup Basis) :
    CQ (FreeGroup.lift (aE.nQ datum) w) =
      bY.zR datum w := by
  let f : FreeGroup Basis →* aD.dL :=
    CQ.toMonoidHom.comp
      (FreeGroup.lift (aE.nQ datum))
  have hf : f = bY.zR datum := by
    apply FreeGroup.ext_hom
    intro q
    simpa [f, bY.zR] using aap datum q
  exact DFunLike.congr_fun hf w
theorem KE
    (datum : Thue.aF) (hIV : YS datum) :
    aY datum where
  u_injective := by
    intro x y hxy
    apply hIV.afC
    apply CQ.injective
    rw [Jk, Jk]
    exact hxy
  aad := by
    intro x y hxy
    apply hIV.afE
    apply CQ.injective
    rw [Jm, Jm]
    exact hxy
theorem acG (datum : Thue.aF) : aY datum :=
  KE datum (acR datum)
theorem Xk (datum : Thue.aF) :
    eD datum where
  abP := by
    apply le_antisymm
    · intro x hx
      rcases hx.1 with ⟨w, rfl⟩
      by_cases hw : w = 1
      · subst w
        simp
      · exfalso
        apply La datum hw
        rw [← tP, Jk]
        exact hx.2
    · exact bot_le
  abR := by
    apply le_antisymm
    · intro x hx
      rcases hx.1 with ⟨w, rfl⟩
      by_cases hw : w = 1
      · subst w
        simp
      · exfalso
        apply Lc datum hw
        rw [← tP, Jm]
        exact hx.2
    · exact bot_le
@[simp] theorem g0Equiv_d :
    CQ aE.d = d3 := by
  change rP gW = Nu
  exact GS
@[simp] theorem g0Equiv_e :
    CQ aE.e = e3 := by
  change rP gX = Nv
  exact GU
def aeR (datum : Thue.aF) (beta : Fin 2) : U datum :=
  ⟨bY.dM beta,
    ⟨FreeGroup.of (Sum.inl beta), by
      simp [bY.uLift, bY.mO]⟩⟩
@[simp] theorem cEquiv_uStable
    (datum : Thue.aF) (hfree : aY datum)
    (beta : Fin 2) :
    ((jC datum hfree (aeR datum beta) : V datum) :
        aD.dL) =
      bY.dM beta := by
  simpa [aeR, bY.mO,
    bY.nQ] using
    QK datum hfree (Sum.inl beta)
end
end Aa
end Undecidability
end
section
namespace Undecidability
namespace kO
open aD
open bY
open vP
open nV
open tD
open pQ
open Aa
open zB
open mJ
noncomputable section
abbrev VK := aV.ReducedWord A0 B0
def gC (Q : List (Fin 2)) (f r : ℤ) : VK :=
  if hQ : Q = [] then
    { head := d ^ f * e ^ r
      toList := []
      chain := List.isChain_nil }
  else
    { head := d ^ f
      toList := run Q hQ 1 (e ^ r)
      chain := acH Q hQ 1 (e ^ r) }
@[simp] theorem qW
    (Q : List (Fin 2)) (f r : ℤ) :
    aV.signature A0 B0 (gC Q f r) =
      Q.map (fun beta ↦ (beta, (1 : ℤˣ))) := by
  by_cases hQ : Q = []
  · simp [gC, hQ, aV.signature]
  · simp only [gC, hQ, ↓reduceDIte,
      aV.signature]
    unfold run
    rw [List.map_append, List.map_map, List.map_singleton]
    change Q.dropLast.map (fun beta ↦ (beta, (1 : ℤˣ))) ++
        [(Q.getLast hQ, (1 : ℤˣ))] =
      Q.map (fun beta ↦ (beta, (1 : ℤˣ)))
    have hsplit := congrArg
      (List.map (fun beta ↦ (beta, (1 : ℤˣ))))
      (List.dropLast_append_getLast hQ)
    simpa [List.map_append] using hsplit
theorem vZ
    (Q : List (Fin 2)) (f r : ℤ) :
    aV.eval A0 B0 wX (gC Q f r) =
      d3 ^ f * aP Q * e3 ^ r := by
  change aV.eval A0 B0 wX
      (gC Q f r) =
    Nu ^ f * qU Q * Nv ^ r
  by_cases hQ : Q = []
  · subst Q
    simp [gC, aV.eval, map_mul, map_zpow,
      qU, Thue.bD]
    rfl
  · simp only [gC, hQ, ↓reduceDIte,
      aV.eval]
    rw [adz Q hQ 1 (e ^ r), EO]
    simp [map_zpow, mul_assoc]
    rfl
theorem pW (letters : List (Basis × Bool)) :
    lD letters ↔ ∀ x ∈ letters, x.2 = true := by
  induction letters with
  | nil => simp [lD]
  | cons x xs ih => simp [lD, ih]
theorem Qn
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (x : Basis × Bool)
    (dH : aD.Base) :
    ∃ s ∈ lV rules hne x dH,
      s.sign = tq x.2 := by
  let s := (lV rules hne x dH).head
    (je rules hne x dH)
  refine ⟨s, List.head_mem (je rules hne x dH), ?_⟩
  exact Kh rules hne x dH
theorem Gz
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool))
    (x : Basis × Bool) (hx : x ∈ letters) :
    ∃ s ∈ kW rules hne letters,
      s.sign = tq x.2 := by
  induction letters with
  | nil => simp at hx
  | cons y ys ih =>
      rw [List.mem_cons] at hx
      rw [kW]
      rcases hx with rfl | hx
      · rcases Qn rules hne x
          (suffix x * qL ys) with ⟨s, hs, hsign⟩
        exact ⟨s, List.mem_append_left _ hs, hsign⟩
      · rcases ih hx with ⟨s, hs, hsign⟩
        exact ⟨s, List.mem_append_right _ hs, hsign⟩
theorem qA
    (rules : Fin 3 → List (Fin 2)) (hne : ∀ i, rules i ≠ [])
    (letters : List (Basis × Bool))
    (xd : letters.IsChain
      (fun x y ↦ x.1 = y.1 → x.2 = y.2))
    (Q : List (Fin 2))
    (adP :
      aV.signature A0 B0
          (tO rules hne letters xd) =
        Q.map (fun beta ↦ (beta, (1 : ℤˣ)))) :
    lD letters := by
  rw [pW]
  intro x hx
  rcases Gz rules hne letters x hx with
    ⟨s, hs, agV⟩
  have agP : (s.color, s.sign) ∈
      aV.signature A0 B0
        (tO rules hne letters xd) :=
    List.mem_map.2 ⟨s, by simpa [tO] using hs, rfl⟩
  rw [adP] at agP
  rcases List.mem_map.1 agP with ⟨beta, _, hp⟩
  have agU : s.sign = 1 := (congrArg Prod.snd hp).symm
  rw [agV] at agU
  cases ahg : x.2
  · simp [tq, ahg] at agU
  · rfl
theorem tw
    (datum : Thue.aF) (Q : List (Fin 2)) (f r : ℤ)
    (w : FreeGroup Basis)
    (heval : uLift datum w = d3 ^ f * aP Q * e3 ^ r) :
    lD w.toWord := by
  have hflat : aV.eval A0 B0 wX (Bw datum w) =
      aV.eval A0 B0 wX (gC Q f r) := by
    rw [KZ, vZ,
      ← tP, Jk, heval]
  have hsig := Dr A0 B0 wX
    (Bw datum w) (gC Q f r) hflat
  rw [qW] at hsig
  exact qA datum.F datum.F_nonempty w.toWord
    (FreeGroup.isReduced_toWord (x := w)) Q (by
      simpa [Bw] using hsig)
theorem tA
    (datum : Thue.aF) (Q : List (Fin 2)) (f r : ℤ)
    (w : FreeGroup Basis)
    (heval : zR datum w = d3 ^ f * aP Q * e3 ^ r) :
    lD w.toWord := by
  have hflat : aV.eval A0 B0 wX (BG datum w) =
      aV.eval A0 B0 wX (gC Q f r) := by
    rw [Lb, vZ,
      ← tP, Jm, heval]
  have hsig := Dr A0 B0 wX
    (BG datum w) (gC Q f r) hflat
  rw [qW] at hsig
  exact qA datum.E datum.MU w.toWord
    (FreeGroup.isReduced_toWord (x := w)) Q (by
      simpa [BG] using hsig)
end
end kO
end Undecidability
end
section
namespace Undecidability
namespace jG
open aD
noncomputable section
abbrev C5 := Multiplicative (ZMod 5)
abbrev jq := Monoid.CoprodI (fun _ : Fin 2 ↦ C5)
def kP : C5 := Multiplicative.ofAdd 1
def acQ : jq :=
  Monoid.CoprodI.of (i := (0 : Fin 2)) kP
def abS : jq :=
  Monoid.CoprodI.of (i := (1 : Fin 2)) kP
def abY : C5 →* C5 where
  toFun x := x⁻¹
  map_one' := inv_one
  map_mul' x y := by simp [mul_comm]
def oP : jq →* jq :=
  Monoid.CoprodI.lift fun i ↦
    ((Monoid.CoprodI.of (M := fun _ : Fin 2 ↦ C5) (i := i)) :
      C5 →* jq).comp abY
@[simp] theorem invertFactorsHom_of (i : Fin 2) (x : C5) :
    oP (Monoid.CoprodI.of (i := i) x) =
      Monoid.CoprodI.of (i := i) x⁻¹ := by
  simp [oP, abY]
theorem wP (x : jq) :
    oP (oP x) = x := by
  induction x using Monoid.CoprodI.induction_on with
  | one => simp
  | of i x => simp
  | mul x y hx hy => simp [hx, hy]
def gO : MulAut jq where
  toFun := oP
  invFun := oP
  left_inv := wP
  right_inv := wP
  map_mul' := map_mul oP
@[simp] theorem Ws : gO acQ = acQ⁻¹ := by
  simp [gO, acQ]
@[simp] theorem Wt : gO abS = abS⁻¹ := by
  simp [gO, abS]
def wO : Multiplicative ℤ →* MulAut jq where
  toFun n := gO ^ Multiplicative.toAdd n
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]
abbrev QuotientGroup :=
  jq ⋊[wO] Multiplicative ℤ
def jX : jq →* QuotientGroup :=
  SemidirectProduct.inl
def dO : QuotientGroup :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)
@[simp] theorem inversionAction_one :
    wO (Multiplicative.ofAdd 1) = gO := by
  simp [wO]
@[simp] theorem Ph (x : jq) :
    dO * jX x =
      jX (gO x) * dO := by
  apply SemidirectProduct.ext <;> simp [dO, jX]
def pZ : Base →* jq :=
  FreeGroup.lift ![acQ, abS]
@[simp] theorem baseModFive_d : pZ d = acQ := by
  simp [pZ, d]
@[simp] theorem baseModFive_e : pZ e = abS := by
  simp [pZ, e]
theorem aby : acQ ^ 4 = acQ⁻¹ := by
  rw [show acQ = Monoid.CoprodI.of (i := (0 : Fin 2)) kP by rfl,
    ← map_pow, ← map_inv]
  apply congrArg (Monoid.CoprodI.of (i := (0 : Fin 2)))
  apply Multiplicative.toAdd.injective
  change (4 : ZMod 5) = -1
  decide
theorem abz : abS ^ 4 = abS⁻¹ := by
  rw [show abS = Monoid.CoprodI.of (i := (1 : Fin 2)) kP by rfl,
    ← map_pow, ← map_inv]
  apply congrArg (Monoid.CoprodI.of (i := (1 : Fin 2)))
  apply Multiplicative.toAdd.injective
  change (4 : ZMod 5) = -1
  decide
theorem DG (x : Base) :
    pZ (beta x) = gO (pZ (alpha x)) := by
  let lhs : Base →* jq := pZ.comp beta
  let rhs : Base →* jq :=
    gO.toMonoidHom.comp (pZ.comp alpha)
  have h : lhs = rhs := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change acQ ^ 4 = gO acQ
      rw [aby, Ws]
    · change abS = gO (abS ^ 4)
      rw [map_pow, Wt, inv_pow, abz, inv_inv]
  exact DFunLike.congr_fun h x
def pC : Base →* QuotientGroup :=
  jX.comp pZ
theorem Gh (x : Base) :
    dO * pC (alpha x) =
      pC (beta x) * dO := by
  change dO * jX (pZ (alpha x)) =
    jX (pZ (beta x)) * dO
  rw [Ph, DG]
private theorem Wg (a : A0) :
    dO * pC (a : Base) =
      pC (wX a : Base) * dO := by
  obtain ⟨x, rfl⟩ := aeB.surjective a
  simpa using Gh x
def kJ : Lz →* QuotientGroup :=
  HNNExtension.lift pC dO Wg
@[simp] theorem stageOneToQuotient_of0 (x : Base) :
    kJ (of0 x) = pC x := by
  simp [kJ, of0]
@[simp] theorem stageOneToQuotient_s1 :
    kJ s1 = dO := by
  simp [kJ, s1]
private theorem VE (a : A1) :
    dO * kJ (a : Lz) =
      kJ (agn a : Lz) * dO := by
  obtain ⟨a0, rfl⟩ := aeS.surjective a
  obtain ⟨x, rfl⟩ := aeB.surjective a0
  simpa [kJ, of0] using Gh x
def dW : dL →* QuotientGroup :=
  HNNExtension.lift kJ dO VE
@[simp] theorem gamma3ToQuotient_of1 (x : Lz) :
    dW (of1 x) = kJ x := by
  simp [dW, of1]
@[simp] theorem UU :
    dW d3 = jX acQ := by
  simp [d3, pC, jX]
@[simp] theorem UZ :
    dW e3 = jX abS := by
  simp [e3, pC, jX]
@[simp] theorem gamma3ToQuotient_s1 :
    dW abT = dO := by
  simp [abT]
@[simp] theorem gamma3ToQuotient_s2 :
    dW ZK = dO := by
  simp [dW, ZK]
end
end jG
end Undecidability
end
section
namespace Undecidability
namespace oX
open Monoid
open aD
open bY
open jG
noncomputable section
abbrev Basis := bY.lB
abbrev vH (_ : Fin 2) := C5
abbrev pJ := Σ i : Fin 2, vH i
def CY : MulAut C5 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by simp [mul_comm]
@[simp] theorem Iw (n : ℕ) (i : Fin 2) (x : C5) :
    (gO ^ n) (CoprodI.of (M := vH) (i := i) x) =
      CoprodI.of (M := vH) (i := i) ((CY ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      change (gO ^ n)
          (gO (CoprodI.of (M := vH) (i := i) x)) =
        CoprodI.of (M := vH) (i := i) ((CY ^ n) (CY x))
      rw [show gO (CoprodI.of (M := vH) (i := i) x) =
        CoprodI.of (M := vH) (i := i) x⁻¹ by simp [gO]]
      rw [ih (x⁻¹)]
      rfl
def Fd (n : ℕ) : pJ → pJ
  | ⟨i, x⟩ => ⟨i, (CY ^ n) x⟩
@[simp] theorem aac (n : ℕ) (x : pJ) :
    (Fd n x).1 = x.1 := by cases x; rfl
theorem DE (n : ℕ) (x : pJ) (hx : x.2 ≠ 1) :
    (Fd n x).2 ≠ 1 := by
  rcases x with ⟨i, x⟩
  change (CY ^ n) x ≠ 1
  intro h
  apply hx
  apply (CY ^ n).injective
  simpa using h
def lU (letters : List pJ) : jq :=
  (letters.map fun x => CoprodI.of (M := vH) (i := x.1) x.2).prod
@[simp] theorem ZA (x : pJ) (xs : List pJ) :
    lU (x :: xs) =
      CoprodI.of (M := vH) (i := x.1) x.2 * lU xs := by
  simp [lU]
@[simp] theorem Xz (xs ys : List pJ) :
    lU (xs ++ ys) = lU xs * lU ys := by
  simp [lU, List.map_append]
@[simp] theorem vX (n : ℕ)
    (letters : List pJ) :
    (gO ^ n) (lU letters) =
      lU (letters.map (Fd n)) := by
  induction letters with
  | nil => simp [lU]
  | cons x xs ih =>
      rcases x with ⟨i, x⟩
      rw [ZA, map_mul, Iw, ih]
      simp [lU]
      rfl
def Gd (rules : Fin 3 → List (Fin 2)) : Basis → ℕ
  | .inl _ => 1
  | .inr i => (rules i).length
def pD : List Basis → ℕ
  | [] => 0
  | .inl _ :: rest => pD rest
  | .inr _ :: rest => pD rest + 1
def Jx (rules : Fin 3 → List (Fin 2)) (i : Fin 3) :
    List pJ :=
  [⟨0, kP ^ (i.val + 1)⟩,
    ⟨1, (CY ^ (rules i).length) (kP ^ (i.val + 1))⟩]
def iz (rules : Fin 3 → List (Fin 2)) : List Basis → List pJ
  | [] => []
  | .inl _ :: rest =>
      (iz rules rest).map (Fd 1)
  | .inr i :: rest =>
      Jx rules i ++
        (iz rules rest).map (Fd (rules i).length)
@[simp] theorem VL (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    (iz rules letters).length = 2 * pD letters := by
  induction letters with
  | nil => rfl
  | cons q rest ih =>
      cases q with
      | inl beta => simp [iz, pD, ih]
      | inr i => simp [iz, pD, Jx, ih, Nat.mul_add]
def jL (rules : Fin 3 → List (Fin 2)) : Basis → QuotientGroup
  | .inl _ => dO
  | .inr i =>
      jX (acQ ^ (i.val + 1)) *
        dO ^ (rules i).length *
        jX (abS ^ (i.val + 1))
def qX (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) : QuotientGroup :=
  (letters.map (jL rules)).prod
@[simp] theorem Dp (n : ℕ) :
    (dO ^ n).left = 1 := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hp : (SemidirectProduct.inr g : QuotientGroup) ^ n =
      SemidirectProduct.inr (g ^ n) :=
    (map_pow (SemidirectProduct.inr : Multiplicative ℤ →* QuotientGroup) g n).symm
  change ((SemidirectProduct.inr g : QuotientGroup) ^ n).left = 1
  rw [hp]
  rfl
@[simp] theorem Bv (n : ℕ) :
    (dO ^ n).right = Multiplicative.ofAdd (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, SemidirectProduct.mul_right, ih]
      apply Multiplicative.toAdd.injective
      simp [dO]
@[simp] theorem XF (x : jq) :
    (jX x).left = x := rfl
@[simp] theorem LV (x : jq) :
    (jX x).right = 1 := rfl
@[simp] theorem quotientBase_pow_right (x : jq) (n : ℕ) :
    (jX x ^ n).right = 1 := by
  have hp : (SemidirectProduct.inl x : QuotientGroup) ^ n =
      SemidirectProduct.inl (x ^ n) :=
    (map_pow (SemidirectProduct.inl : jq →* QuotientGroup) x n).symm
  change ((SemidirectProduct.inl x : QuotientGroup) ^ n).right = _
  rw [hp]
  rfl
@[simp] theorem Kq (n : ℕ) :
    wO (Multiplicative.ofAdd (n : ℤ)) = gO ^ n := by
  simp [wO]
@[simp] theorem Qu (n : ℕ) :
    (gO ^ n) abS =
      CoprodI.of (M := vH) (i := (1 : Fin 2))
        ((CY ^ n) kP) := by
  simp [abS]
@[simp] theorem KD
    (rules : Fin 3 → List (Fin 2)) (q : Basis) :
    (jL rules q).right =
      Multiplicative.ofAdd (Gd rules q : ℤ) := by
  cases q with
  | inl beta => simp [jL, Gd, dO]
  | inr i =>
      simp only [jL, SemidirectProduct.mul_right,
        LV, Bv,
        one_mul, mul_one, Gd]
@[simp] theorem MJ
    (rules : Fin 3 → List (Fin 2)) (beta : Fin 2) :
    (jL rules (.inl beta)).left = 1 := by
  simp [jL, dO]
@[simp] theorem Pe
    (rules : Fin 3 → List (Fin 2)) (i : Fin 3) :
    (jL rules (.inr i)).left = lU (Jx rules i) := by
  simp only [jL, SemidirectProduct.mul_left,
    XF, LV,
    Dp]
  simp [Jx, lU, Qu, acQ, map_pow]
@[simp] theorem NY
    (rules : Fin 3 → List (Fin 2)) (letters : List Basis) :
    (qX rules letters).left = lU (iz rules letters) := by
  induction letters with
  | nil => rfl
  | cons q rest ih =>
      cases q with
      | inl beta =>
          change (jL rules (.inl beta) *
            qX rules rest).left = _
          rw [SemidirectProduct.mul_left, MJ,
            KD, ih, one_mul]
          simp only [Gd, iz]
          simpa using (vX 1 (iz rules rest))
      | inr i =>
          change (jL rules (.inr i) *
            qX rules rest).left = _
          rw [SemidirectProduct.mul_left, Pe,
            KD, ih]
          simp only [Gd, Kq,
            iz, Xz]
          rw [vX]
end
end oX
end Undecidability
end
section
namespace Undecidability
open Monoid
namespace Ej
variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
  [DecidableEq ι] [∀ i, DecidableEq (M i)]
private def uj {i : ι} (m : M i) (hm : m ≠ 1) :
    CoprodI.Word M :=
  CoprodI.Word.cons m CoprodI.Word.empty
    (by simp [CoprodI.Word.fstIdx, CoprodI.Word.empty]) hm
omit [DecidableEq ι] [(i : ι) → DecidableEq (M i)] in
@[simp] private theorem singletonWord_prod {i : ι} (m : M i)
    (hm : m ≠ 1) :
    (uj m hm : CoprodI.Word M).prod = CoprodI.of m := by
  change CoprodI.of m * 1 = CoprodI.of m
  exact mul_one _
private def abO {i j : ι} (hij : i ≠ j) (d : M i) (e : M j)
    (hd : d ≠ 1) (he : e ≠ 1) : CoprodI.Word M :=
  CoprodI.Word.cons d (uj e he) (by
    simpa [uj, CoprodI.Word.fstIdx, CoprodI.Word.empty] using hij.symm) hd
omit [DecidableEq ι] [(i : ι) → DecidableEq (M i)] in
@[simp] private theorem twoWord_prod {i j : ι} (hij : i ≠ j)
    (d : M i) (e : M j) (hd : d ≠ 1) (he : e ≠ 1) :
    (abO hij d e hd he : CoprodI.Word M).prod =
      CoprodI.of d * CoprodI.of e := by
  simp [abO, CoprodI.Word.prod_cons]
theorem BT {i j : ι} (hij : i ≠ j)
    (d : M i) (e : M j) :
    (CoprodI.Word.equiv (CoprodI.of d * CoprodI.of e)).toList.length ≤ 2 := by
  by_cases hd : d = 1
  · subst d
    by_cases he : e = 1
    · subst e
      simp [CoprodI.Word.equiv, CoprodI.Word.empty]
    · have zK :
          CoprodI.Word.equiv (CoprodI.of (1 : M i) * CoprodI.of e) =
            uj e he := by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (uj e he).prod
        simp
      rw [zK]
      change 1 ≤ 2
      decide
  · by_cases he : e = 1
    · subst e
      have zK :
          CoprodI.Word.equiv (CoprodI.of d * CoprodI.of (1 : M j)) =
            uj d hd := by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (uj d hd).prod
        simp
      rw [zK]
      change 1 ≤ 2
      decide
    · have zK :
          CoprodI.Word.equiv (CoprodI.of d * CoprodI.of e) =
            abO hij d e hd he := by
        apply CoprodI.Word.equiv.symm.injective
        change _ = (abO hij d e hd he).prod
        simp
      rw [zK]
      change 2 ≤ 2
      exact le_rfl
end Ej
namespace Bh
open oX
open jG
noncomputable section
private theorem Oq (n : ℕ) {letters : List pJ}
    (Wk : letters.IsChain fun x y ↦ x.1 ≠ y.1) :
    (letters.map (Fd n)).IsChain fun x y ↦ x.1 ≠ y.1 := by
  rw [List.isChain_map]
  exact Wk.imp fun x y hxy ↦ by simpa using hxy
private theorem JR (i : Fin 3) :
    jG.kP ^ (i.val + 1) ≠ 1 := by
  fin_cases i <;> decide
private theorem ZJ (rules : Fin 3 → List (Fin 2)) (i : Fin 3) :
    ∀ x ∈ Jx rules i, x.2 ≠ 1 := by
  intro x hx
  simp only [Jx, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact JR i
  · exact DE (rules i).length
      ⟨1, jG.kP ^ (i.val + 1)⟩
      (JR i)
theorem VN (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    ∀ x ∈ iz rules letters, x.2 ≠ 1 := by
  induction letters with
  | nil => simp [iz]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          simp only [iz, List.mem_map]
          rintro x ⟨y, hy, rfl⟩
          exact DE 1 y (ih y hy)
      | inr i =>
          intro x hx
          rw [iz, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ZJ rules i x hx
          · rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
            exact DE (rules i).length y (ih y hy)
private theorem SH (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    ∀ x ∈ (iz rules letters).head?, x.1 = 0 := by
  induction letters with
  | nil => simp [iz]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          rw [iz, List.head?_map]
          intro x hx
          rcases Option.mem_map.1 hx with ⟨y, hy, rfl⟩
          simpa using ih y hy
      | inr i => simp [iz, Jx]
theorem SF (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    (iz rules letters).IsChain fun x y ↦ x.1 ≠ y.1 := by
  induction letters with
  | nil => simp [iz]
  | cons q rest ih =>
      cases q with
      | inl beta =>
          simpa [iz] using Oq 1 ih
      | inr i =>
          rw [iz]
          apply List.IsChain.append
          · simp [Jx]
          · exact Oq (rules i).length ih
          · intro x hx y hy
            have hxeq :
                (⟨1, (CY ^ (rules i).length)
                  (jG.kP ^ (i.val + 1))⟩ :
                    pJ) = x := by
              simpa [Jx] using hx
            have hx1 : x.1 = 1 := by
              rw [← hxeq]
            rw [List.head?_map] at hy
            rcases Option.mem_map.1 hy with ⟨z, hz, rfl⟩
            have hz0 : z.1 = 0 := SH rules rest z hz
            simp only [aac, hx1, hz0]
            decide
def aaQ (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) : CoprodI.Word vH where
  toList := iz rules letters
  ne_one := VN rules letters
  chain_ne := SF rules letters
@[simp] theorem aaR (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    (aaQ rules letters).prod = lU (iz rules letters) := rfl
theorem Ry (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    CoprodI.Word.equiv (lU (iz rules letters)) =
      aaQ rules letters := by
  apply CoprodI.Word.equiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change lU (iz rules letters) =
    (aaQ rules letters).prod
  exact (aaR rules letters).symm
theorem vY (rules : Fin 3 → List (Fin 2))
    (letters : List Basis) :
    (CoprodI.Word.equiv
      (lU (iz rules letters))).toList.length =
        2 * pD letters := by
  rw [Ry]
  exact VL rules letters
theorem wB (d e : C5) :
    (CoprodI.Word.equiv
      (CoprodI.of (M := vH) (i := (0 : Fin 2)) d *
        CoprodI.of (M := vH) (i := (1 : Fin 2)) e)).toList.length ≤ 2 :=
  Ej.BT
    (M := vH) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) d e
end
end Bh
end Undecidability
end
section
namespace Undecidability
namespace Bc
open MZ
variable {G : Type*} [Group G]
private theorem yZ (a b : G) :
    a⁻¹ * b⁻¹ * a * b = 1 ↔ Commute a b := by
  simpa only [commutatorElement_def, inv_inv, Commute.inv_inv_iff] using
    (commutatorElement_eq_one_iff_commute (g₁ := a⁻¹) (g₂ := b⁻¹))
theorem EH
    (A C : Subgroup G) (P Q : G)
    (hcomm : Commute
      (aR
        (nI (A.map (aR C)) (cW C P))
        (cW C Q))
      (bR
        (nI (A.map (aR C)) (cW C P)))) :
    ∃ c : C, ∃ a : A, P = (c : G) * Q * (a : G) := by
  let K : Subgroup (oZ G C) :=
    nI (A.map (aR C)) (cW C P)
  have hmem : cW C Q ∈ K :=
    (jg K (cW C Q)).mp (by
      simpa [K] using hcomm)
  exact qz A C P Q hmem
theorem sP
    (A C : Subgroup G) (P Q : G)
    (Ve :
      (aR
          (nI (A.map (aR C)) (cW C P))
          (cW C Q))⁻¹ *
        (bR
          (nI (A.map (aR C)) (cW C P)))⁻¹ *
        aR
          (nI (A.map (aR C)) (cW C P))
          (cW C Q) *
        bR
          (nI (A.map (aR C)) (cW C P)) = 1) :
    ∃ c : C, ∃ a : A, P = (c : G) * Q * (a : G) := by
  apply EH A C P Q
  exact (yZ _ _).mp Ve
end Bc
end Undecidability
namespace Undecidability
namespace JJ
open MZ
open bY
open kM
open Bc
noncomputable section
abbrev aaE (datum : Thue.aF) (hfree : aY datum) :=
  oZ (oH datum hfree) (CD datum hfree)
def Pz (datum : Thue.aF) (hfree : aY datum) :
    oH datum hfree →* aaE datum hfree :=
  aR (CD datum hfree)
def adr (datum : Thue.aF) (hfree : aY datum) :
    aaE datum hfree :=
  bR (CD datum hfree)
def Er (datum : Thue.aF) (hfree : aY datum)
    (w : List (Fin 2)) : aaE datum hfree :=
  cW (CD datum hfree) (kd datum hfree w)
def uW (datum : Thue.aF) (hfree : aY datum) :
    Subgroup (aaE datum hfree) :=
  nI
    ((CE datum hfree).map (Pz datum hfree))
    (Er datum hfree datum.P)
abbrev oG (datum : Thue.aF) (hfree : aY datum) :=
  oZ (aaE datum hfree) (uW datum hfree)
def Gp (datum : Thue.aF) (hfree : aY datum) :
    aaE datum hfree →* oG datum hfree :=
  aR (uW datum hfree)
def kT (datum : Thue.aF)
    (hfree : aY datum) (w : List (Fin 2)) :
    oG datum hfree :=
  Gp datum hfree (Er datum hfree w)
def Zt (datum : Thue.aF) (hfree : aY datum) :
    oG datum hfree :=
  bR (uW datum hfree)
theorem EY
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum)
    (Zm : Cc datum hfree)
    (Q : List (Fin 2))
    (ada : ∃ l : CD datum hfree, ∃ r : CE datum hfree,
      kd datum hfree datum.P =
        (l : oH datum hfree) * kd datum hfree Q *
          (r : oH datum hfree)) :
    cV (Thue.lQ datum.F datum.E) Q datum.P := by
  rcases ada with ⟨l, r, ada⟩
  rcases Jh datum hfree hinter l.property with
    ⟨L, hL⟩
  rcases Gw datum hfree hinter r.property with
    ⟨R, hR⟩
  apply Zm datum.P Q L R
  apply (Lg _ _ _ _).mpr
  simpa [hL, hR] using ada
theorem Jr
    (datum : Thue.aF) (hfree : aY datum)
    (hinter : eD datum)
    (Zm : Cc datum hfree)
    (Q : List (Fin 2))
    (afj :
      (kT datum hfree Q)⁻¹ *
          (Zt datum hfree)⁻¹ *
          kT datum hfree Q * Zt datum hfree = 1) :
    cV (Thue.lQ datum.F datum.E) Q datum.P := by
  apply EY datum hfree hinter Zm Q
  exact sP
    (CE datum hfree) (CD datum hfree)
    (kd datum hfree datum.P) (kd datum hfree Q) (by
      change
        (aR (uW datum hfree)
          (cW (CD datum hfree)
            (kd datum hfree Q)))⁻¹ *
          (bR (uW datum hfree))⁻¹ *
          aR (uW datum hfree)
            (cW (CD datum hfree)
              (kd datum hfree Q)) *
          bR (uW datum hfree) = 1 at afj
      exact afj)
end
end JJ
end Undecidability
end
section
namespace Undecidability
namespace MS
open bY
open kM
open JJ
open aD
open MZ
noncomputable section
variable (datum : Thue.aF) (hfree : aY datum)
def jB : oH datum hfree →* oG datum hfree :=
  (Gp datum hfree).comp (Pz datum hfree)
def Qc : oG datum hfree :=
  jB datum hfree (of3 datum hfree d3)
def Qd : oG datum hfree :=
  jB datum hfree (of3 datum hfree e3)
def Mz : oG datum hfree :=
  jB datum hfree (of3 datum hfree abT)
def MA : oG datum hfree :=
  jB datum hfree (of3 datum hfree ZK)
def WC : oG datum hfree :=
  jB datum hfree (c datum hfree)
def aaL : oG datum hfree :=
  Gp datum hfree (adr datum hfree)
def WD : oG datum hfree :=
  Zt datum hfree
def cI : Fin 7 → oG datum hfree :=
  ![Qc datum hfree, Qd datum hfree,
    Mz datum hfree, MA datum hfree,
    WC datum hfree, aaL datum hfree, WD datum hfree]
@[simp] theorem eval_dWord :
    Word.eval (cI datum hfree) dG.rD = Qc datum hfree := by
  simp [dG.rD, cI]
@[simp] theorem eval_eWord :
    Word.eval (cI datum hfree) dG.rE = Qd datum hfree := by
  simp [dG.rE, cI]
@[simp] theorem acW :
    Word.eval (cI datum hfree) dG.nP = Mz datum hfree := by
  simp [dG.nP, cI]
@[simp] theorem acX :
    Word.eval (cI datum hfree) dG.nD = MA datum hfree := by
  simp [dG.nD, cI]
@[simp] theorem eval_cWord :
    Word.eval (cI datum hfree) dG.FI = WC datum hfree := by
  simp [dG.FI, cI]
@[simp] theorem aaH :
    Word.eval (cI datum hfree) dG.XK = aaL datum hfree := by
  simp [dG.XK, cI]
@[simp] theorem adB :
    Word.eval (cI datum hfree) dG.Tj = WD datum hfree := by
  simp [dG.Tj, cI]
@[simp] theorem sw (w : List (Fin 2)) :
    Word.eval (cI datum hfree) (dG.fO w) =
      jB datum hfree (kd datum hfree w) := by
  simp only [dG.fO, Word.Cv,
    acW, acX]
  change
    (w.map fun i => if i = 0 then Mz datum hfree else MA datum hfree).prod =
      jB datum hfree
        (of3 datum hfree
          ((w.map fun i => if i = 0 then abT else ZK).prod))
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [ih]
      fin_cases i <;> rfl
private theorem jE {G : Type*} [Group G]
    {a b : G} (h : Commute a b) : a⁻¹ * b⁻¹ * a * b = 1 := by
  rw [mul_assoc, mul_assoc, h.eq]
  simp
private theorem Vq :
    Qc datum hfree ^ 4 * Mz datum hfree =
      Mz datum hfree * Qc datum hfree := by
  simpa [Qc, Mz, map_mul, map_pow] using
    congrArg (jB datum hfree)
      (congrArg (of3 datum hfree) yT)
private theorem aav :
    Qd datum hfree * Mz datum hfree =
      Mz datum hfree * Qd datum hfree ^ 4 := by
  simpa [Qd, Mz, map_mul, map_pow] using
    congrArg (jB datum hfree)
      (congrArg (of3 datum hfree) Km)
private theorem Vr :
    Qc datum hfree ^ 4 * MA datum hfree =
      MA datum hfree * Qc datum hfree := by
  simpa [Qc, MA, map_mul, map_pow] using
    congrArg (jB datum hfree)
      (congrArg (of3 datum hfree) Iv)
private theorem aaw :
    Qd datum hfree * MA datum hfree =
      MA datum hfree * Qd datum hfree ^ 4 := by
  simpa [Qd, MA, map_mul, map_pow] using
    congrArg (jB datum hfree)
      (congrArg (of3 datum hfree) Kp)
private theorem Bm {G : Type*} [Group G]
    (d s : G) (h : d ^ 4 * s = s * d) :
    s⁻¹ * d ^ 4 * s = d := by
  calc
    s⁻¹ * d ^ 4 * s = s⁻¹ * (d ^ 4 * s) := by simp [mul_assoc]
    _ = s⁻¹ * (s * d) := by rw [h]
    _ = d := by simp
private theorem yA {G : Type*} [Group G]
    (e s : G) (h : e * s = s * e ^ 4) :
    s⁻¹ * e * s = e ^ 4 := by
  calc
    s⁻¹ * e * s = s⁻¹ * (e * s) := by simp [mul_assoc]
    _ = s⁻¹ * (s * e ^ 4) := by rw [h]
    _ = e ^ 4 := by simp
private theorem Vk :
    Commute (Mz datum hfree) (WC datum hfree) :=
  (Nd datum hfree 0).map (jB datum hfree)
private theorem Vm :
    Commute (MA datum hfree) (WC datum hfree) :=
  (Nd datum hfree 1).map (jB datum hfree)
private theorem Db (i : Fin 3) :
    (WC datum hfree)⁻¹ *
        Qc datum hfree ^ (i.val + 1) *
        Word.eval (cI datum hfree)
          (dG.fO (datum.F i)) *
        Qd datum hfree ^ (i.val + 1) * WC datum hfree =
      Qc datum hfree ^ (i.val + 1) *
        Word.eval (cI datum hfree)
          (dG.fO (datum.E i)) *
        Qd datum hfree ^ (i.val + 1) := by
  have h := congrArg (jB datum hfree)
    (acd datum hfree i)
  rw [sw, sw]
  simpa [a3, b3, kd, WC, Qc, Qd,
    jB, map_mul, map_inv, map_pow, mul_assoc] using h
private theorem WI :
    Commute (aaL datum hfree) (WC datum hfree) := by
  have hc : c datum hfree ∈ CD datum hfree :=
    Subgroup.subset_closure (by simp)
  have h := (jg
    (CD datum hfree) (c datum hfree)).2 hc
  exact h.symm.map (Gp datum hfree)
private theorem WJ :
    Commute (aaL datum hfree) (Qc datum hfree) := by
  have hd : of3 datum hfree d3 ∈ CD datum hfree :=
    Subgroup.subset_closure (by simp)
  have h := (jg
    (CD datum hfree) (of3 datum hfree d3)).2 hd
  exact h.symm.map (Gp datum hfree)
private theorem Ru {x : oH datum hfree}
    (hx : x ∈ CE datum hfree) :
    Pz datum hfree x ∈ uW datum hfree := by
  apply Subgroup.subset_closure
  exact Or.inl ⟨x, hx, rfl⟩
private theorem WE :
    Commute (WD datum hfree) (WC datum hfree) := by
  have hc : c datum hfree ∈ CE datum hfree :=
    Subgroup.subset_closure (by simp)
  have hmem := Ru datum hfree hc
  exact ((jg
    (uW datum hfree) (Pz datum hfree (c datum hfree))).2 hmem).symm
private theorem WG :
    Commute (WD datum hfree) (Qd datum hfree) := by
  have he : of3 datum hfree e3 ∈ CE datum hfree :=
    Subgroup.subset_closure (by simp)
  have hmem := Ru datum hfree he
  exact ((jg
    (uW datum hfree)
      (Pz datum hfree (of3 datum hfree e3))).2 hmem).symm
private theorem WH :
    Commute (WD datum hfree)
      (kT datum hfree datum.P) := by
  have hmem : Er datum hfree datum.P ∈ uW datum hfree := by
    apply Subgroup.subset_closure
    exact Or.inr rfl
  exact ((jg
    (uW datum hfree) (Er datum hfree datum.P)).2 hmem).symm
private theorem aax :
    ∀ r ∈ (dG.presentation datum).Qg,
      FreeGroup.lift (cI datum hfree) r = 1 := by
  rintro r ⟨i, rfl⟩
  change Word.eval (cI datum hfree)
    ((dG.presentation datum).relator i) = 1
  fin_cases i
  · change Word.eval (cI datum hfree)
      (dG.wT dG.nP) = 1
    rw [dG.wT, Word.cE]
    simpa [mul_assoc] using
      Bm _ _ (Vq datum hfree)
  · change Word.eval (cI datum hfree)
      (dG.wW dG.nP) = 1
    rw [dG.wW, Word.cE]
    simpa [mul_assoc] using
      yA _ _ (aav datum hfree)
  · change Word.eval (cI datum hfree)
      (dG.wT dG.nD) = 1
    rw [dG.wT, Word.cE]
    simpa [mul_assoc] using
      Bm _ _ (Vr datum hfree)
  · change Word.eval (cI datum hfree)
      (dG.wW dG.nD) = 1
    rw [dG.wW, Word.cE]
    simpa [mul_assoc] using
      yA _ _ (aaw datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.nP dG.FI) = 1
    simp only [Word.kQ]
    exact jE (Vk datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.nD dG.FI) = 1
    simp only [Word.kQ]
    exact jE (Vm datum hfree)
  · change Word.eval (cI datum hfree)
      (dG.jv datum 0) = 1
    rw [dG.jv, Word.cE]
    simpa [mul_assoc] using Db datum hfree 0
  · change Word.eval (cI datum hfree)
      (dG.jv datum 1) = 1
    rw [dG.jv, Word.cE]
    simpa [mul_assoc] using Db datum hfree 1
  · change Word.eval (cI datum hfree)
      (dG.jv datum 2) = 1
    rw [dG.jv, Word.cE]
    simpa [mul_assoc] using Db datum hfree 2
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.XK dG.FI) = 1
    simp only [Word.kQ]
    exact jE (WI datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.XK dG.rD) = 1
    simp only [Word.kQ]
    exact jE (WJ datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.Tj dG.FI) = 1
    simp only [Word.kQ]
    exact jE (WE datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.Tj dG.rE) = 1
    simp only [Word.kQ]
    exact jE (WG datum hfree)
  · change Word.eval (cI datum hfree)
      (Word.commutator dG.Tj (dG.acB datum)) = 1
    simp only [Word.kQ]
    have hp : Word.eval (cI datum hfree) (dG.acB datum) =
        kT datum hfree datum.P := by
      rw [dG.acB, Word.LH]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Word.Bn, sw, aaH, mul_one]
      simp [aaL, kT, Er, cW,
        aR, Pz, adr, jB, map_mul, map_inv,
        mul_assoc]
    simpa [hp] using jE (WH datum hfree)
def LY : (dG.presentation datum).Group →* oG datum hfree :=
  PresentedGroup.toGroup (aax datum hfree)
@[simp] theorem ZW (i : Fin 7) :
    LY datum hfree (PresentedGroup.of i) = cI datum hfree i := by
  simp [LY]
theorem RQ (w : dG.kG) :
    LY datum hfree ((dG.presentation datum).cw w) =
      Word.eval (cI datum hfree) w := by
  rw [FP.cw, Word.map_eval]
  apply congrArg (fun q : Fin 7 → oG datum hfree => Word.eval q w)
  funext i
  exact ZW datum hfree i
theorem abb :
    Word.eval (cI datum hfree) (dG.qw Q) =
      (kT datum hfree Q)⁻¹ * (WD datum hfree)⁻¹ *
        kT datum hfree Q * WD datum hfree := by
  rw [dG.qw, Word.kQ]
  simp only [Word.LH, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Word.Bn, sw, aaH,
    adB, mul_one]
  simp [kT, Er, cW, aR,
    Pz, adr, aaL, WD, jB, map_mul, map_inv,
    mul_assoc]
theorem zD
    (hinter : eD datum)
    (Zm : Cc datum hfree)
    (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P := by
  intro zK
  have adL : (dG.presentation datum).cw
      (dG.qw Q) = 1 :=
    ((dG.presentation datum).tB
      (dG.qw Q)).mp zK
  have acu := congrArg (LY datum hfree) adL
  have aer : Word.eval (cI datum hfree)
      (dG.qw Q) = 1 := by
    rw [← RQ datum hfree]
    simpa using acu
  have afj :
      (kT datum hfree Q)⁻¹ * (Zt datum hfree)⁻¹ *
          kT datum hfree Q * Zt datum hfree = 1 := by
    rw [abb] at aer
    simpa [WD] using aer
  exact Jr datum hfree hinter Zm Q afj
end
end MS
end Undecidability
end
section
namespace Undecidability
namespace zA
open bY
open kM
open MS
open vQ
noncomputable section
theorem zE
    (datum : Thue.aF)
    (hfree : aY datum)
    (hinter : eD datum)
    (aaJ : tM datum hfree)
    (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  zD datum hfree hinter
    (Eo datum hfree aaJ) Q
end
end zA
end Undecidability
namespace Undecidability
namespace xT
open bY
open zA
open Aa
open aE
open vQ
open aD
open lG
open mJ
open kO
noncomputable section
theorem Ja
    (datum : Thue.aF)
    (hfree : aY datum)
    (hinter : kM.eD datum)
    (hsource : ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ U datum →
        nW datum Q f r)
    (htarget : ∀ (Q : List (Fin 2)) (f r : ℤ),
      d3 ^ f * aP Q * e3 ^ r ∈ V datum →
        nY datum Q f r)
    (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  zE datum hfree hinter
    (GF datum hfree hsource htarget) Q
theorem rW
    (datum : Thue.aF)
    (Zp : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        lD w.toWord)
    (OL : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1)
    (Zq : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        lD w.toWord)
    (OM : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1)
    (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  Ja datum (acG datum)
    (Xk datum)
    (qZ datum
      Zp OL)
    (ro datum
      Zq OM) Q
theorem zF
    (datum : Thue.aF)
    (OL : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      uLift datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1)
    (OM : ∀ (Q : List (Fin 2)) (f r : ℤ)
      (w : FreeGroup bY.lB),
      zR datum w = d3 ^ f * aP Q * e3 ^ r →
        jR w.toWord ≤ 1)
    (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  rW datum
    (tw datum) OL
    (tA datum) OM Q
end
end xT
end Undecidability
end
section
namespace Undecidability
namespace Bd
open aD
open bY
open mJ
open kO
open jG
open oX
noncomputable section
abbrev Basis := bY.lB
@[simp] theorem Nt (beta : Fin 2) :
    dW (dM beta) = dO := by
  fin_cases beta <;> simp [dM]
@[simp] theorem Lk (word : List (Fin 2)) :
    dW (aP word) = dO ^ word.length := by
  induction word with
  | nil => simp [aP, Thue.bD]
  | cons beta word ih =>
      have hcons : aP (beta :: word) =
          dM beta * aP word := by
        simp [aP, Thue.bD, dM]
      rw [hcons, map_mul, Nt, ih,
        List.length_cons, pow_succ']
@[simp] theorem gamma3ToQuotient_uBasis
    (datum : Thue.aF) (q : Basis) :
    dW (mO datum q) = jL datum.F q := by
  cases q with
  | inl beta => simp [mO, jL]
  | inr i =>
      simp [mO, a3, jL, map_mul, map_pow]
@[simp] theorem gamma3ToQuotient_vBasis
    (datum : Thue.aF) (q : Basis) :
    dW (nQ datum q) = jL datum.E q := by
  cases q with
  | inl beta => simp [nQ, jL]
  | inr i =>
      simp [nQ, b3, jL, map_mul, map_pow]
theorem yP
    (datum : Thue.aF) (w : FreeGroup Basis)
    (jO : lD w.toWord) :
    dW (uLift datum w) =
      qX datum.F (w.toWord.map Prod.fst) := by
  calc
    dW (uLift datum w) =
        dW (uLift datum (FreeGroup.mk w.toWord)) := by
      rw [FreeGroup.mk_toWord]
    _ = qX datum.F (w.toWord.map Prod.fst) := by
      simp only [uLift, FreeGroup.lift_mk, map_list_prod, List.map_map,
        qX]
      apply congrArg List.prod
      apply List.map_congr_left
      rintro ⟨q, sign⟩ hmem
      have hsign : sign = true :=
        (pW w.toWord).mp jO
          (q, sign) hmem
      subst sign
      simp
theorem yQ
    (datum : Thue.aF) (w : FreeGroup Basis)
    (jO : lD w.toWord) :
    dW (zR datum w) =
      qX datum.E (w.toWord.map Prod.fst) := by
  calc
    dW (zR datum w) =
        dW (zR datum (FreeGroup.mk w.toWord)) := by
      rw [FreeGroup.mk_toWord]
    _ = qX datum.E (w.toWord.map Prod.fst) := by
      simp only [zR, FreeGroup.lift_mk, map_list_prod, List.map_map,
        qX]
      apply congrArg List.prod
      apply List.map_congr_left
      rintro ⟨q, sign⟩ hmem
      have hsign : sign = true :=
        (pW w.toWord).mp jO
          (q, sign) hmem
      subst sign
      simp
end
end Bd
end Undecidability
namespace Undecidability
namespace DU
open Monoid
open aD
open bY
open mJ
open kO
open jG
open oX
open Bd
open Bh
open Ej
noncomputable section
abbrev Basis := bY.lB
@[simp] theorem DY
    (letters : List (Basis × Bool)) :
    pD (letters.map Prod.fst) = jR letters := by
  induction letters with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨q, sign⟩
      cases q <;> simp [pD, jR, ih]
@[simp] theorem Qw (x : jq) (n : ℤ) :
    (jX x ^ n).left = x ^ n := by
  rw [← map_zpow]
  rfl
@[simp] theorem Pd (x : jq) (n : ℤ) :
    (jX x ^ n).right = 1 := by
  rw [← map_zpow]
  rfl
theorem zP
    (Q : List (Fin 2)) (f r : ℤ) :
    (dW (d3 ^ f * aP Q * e3 ^ r)).left =
      acQ ^ f * (gO ^ Q.length) (abS ^ r) := by
  simp only [map_mul, map_zpow, UU,
    Lk, UZ,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    Qw, Pd,
    Dp, Bv,
    Kq, one_mul]
  simp
theorem Vi (f : ℤ) :
    acQ ^ f =
      CoprodI.of (M := vH) (i := (0 : Fin 2)) (kP ^ f) := by
  change (CoprodI.of (M := vH) (i := (0 : Fin 2))
      kP) ^ f = _
  rw [← map_zpow]
theorem KY (n : ℕ) (r : ℤ) :
    (gO ^ n) (abS ^ r) =
      CoprodI.of (M := vH) (i := (1 : Fin 2))
        ((CY ^ n) (kP ^ r)) := by
  rw [show abS = CoprodI.of (M := vH) (i := (1 : Fin 2))
    kP by rfl, ← map_zpow]
  exact Iw n (1 : Fin 2) (kP ^ r)
theorem pG
    (Q : List (Fin 2)) (f r : ℤ) :
    (CoprodI.Word.equiv
      (acQ ^ f * (gO ^ Q.length) (abS ^ r))).toList.length ≤ 2 := by
  rw [Vi, KY]
  exact wB
    (kP ^ f) ((CY ^ Q.length) (kP ^ r))
theorem Xd
    (datum : Thue.aF)
    (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis)
    (heval : uLift datum w = d3 ^ f * aP Q * e3 ^ r) :
    jR w.toWord ≤ 1 := by
  have jO :=
    tw datum Q f r w heval
  have hquot := congrArg dW heval
  rw [yP datum w jO] at hquot
  have hleft := congrArg SemidirectProduct.left hquot
  rw [NY, zP] at hleft
  have QZ := congrArg
    (fun x : jq ↦
      (CoprodI.Word.equiv x).toList.length) hleft
  rw [vY, DY] at QZ
  have hright := pG Q f r
  omega
theorem Xf
    (datum : Thue.aF)
    (Q : List (Fin 2)) (f r : ℤ) (w : FreeGroup Basis)
    (heval : zR datum w = d3 ^ f * aP Q * e3 ^ r) :
    jR w.toWord ≤ 1 := by
  have jO :=
    tA datum Q f r w heval
  have hquot := congrArg dW heval
  rw [yQ datum w jO] at hquot
  have hleft := congrArg SemidirectProduct.left hquot
  rw [NY, zP] at hleft
  have QZ := congrArg
    (fun x : jq ↦
      (CoprodI.Word.equiv x).toList.length) hleft
  rw [vY, DY] at QZ
  have hright := pG Q f r
  omega
theorem Ck
    (datum : Thue.aF) (Q : List (Fin 2)) :
    (dG.presentation datum).oR (dG.qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  xT.zF datum
    (Xd datum) (Xf datum) Q
end
end DU
end Undecidability
end
section
namespace Undecidability
namespace dG
theorem Ck
    (datum : Thue.aF) (Q : List (Fin 2)) :
    (presentation datum).oR (qw Q) →
      cV (Thue.lQ datum.F datum.E) Q datum.P :=
  DU.Ck datum Q
theorem criterion
    (datum : Thue.aF) (Q : List (Fin 2)) :
    cV (Thue.lQ datum.F datum.E) Q datum.P ↔
      (presentation datum).oR (qw Q) :=
  ⟨Xm datum Q, Ck datum Q⟩
end dG
end Undecidability
end
section
namespace PO
open Undecidability Undecidability.dG
theorem XI : Computable qw := by
  have jO : Primrec fO := by
    apply Primrec.of_eq
      (Primrec.list_flatMap Primrec.id
        ((Primrec.dom_finite
          (fun i : Fin 2 => if i = 0 then nP else nD)).comp
            Primrec.snd).to₂)
    intro Q
    rfl
  have aaq : Primrec fun x : QF 7 =>
      (x.1, !x.2) :=
    Primrec.pair Primrec.fst (Primrec.not.comp Primrec.snd)
  have adw : Primrec (@Word.inverse 7) := by
    apply Primrec.of_eq
      (Primrec.list_map Primrec.list_reverse
        (aaq.comp Primrec.snd).to₂)
    intro w
    rfl
  have adD : Primrec fun Q =>
      Word.product [Word.inverse (fO Q), XK, fO Q] := by
    apply Primrec.of_eq
      (Primrec.list_append.comp (adw.comp jO)
        (Primrec.list_append.comp (Primrec.const XK) jO))
    intro Q
    simp [Word.product]
  have Ve : Primrec fun u : kG =>
      Word.commutator u Tj := by
    apply Primrec.of_eq
      (Primrec.list_append.comp adw
        (Primrec.list_append.comp (Primrec.const (Word.inverse Tj))
          (Primrec.list_append.comp Primrec.id (Primrec.const Tj))))
    intro u
    rfl
  exact (Ve.comp adD).to_comp
theorem Qo :
    ∃ (r : Fin 14 → List (Fin 7 × Bool)),
      ¬ ComputablePred (fun w => fG.cw
        (PresentedGroup.of (rels := Set.range (fun j => FreeGroup.mk (r j)))) w = 1) := by
  obtain ⟨datum⟩ := Thue.SN
  let P := presentation datum
  have h : ¬ ComputablePred P.oR :=
    jF datum.undecidable ⟨qw, XI, criterion datum⟩
  refine ⟨P.relator, ?_⟩
  have he (w : List (Fin 7 × Bool)) :
      fG.cw (PresentedGroup.of (rels := P.Qg)) w =
        PresentedGroup.mk P.Qg (FreeGroup.mk w) := by
    simpa using fG.Eb (Equiv.refl (Fin 7)) P.Qg w
  change ¬ ComputablePred (fun w => fG.cw (PresentedGroup.of (rels := P.Qg)) w = 1)
  intro hAlg
  apply h
  have heq : P.oR = (fun w => fG.cw (PresentedGroup.of (rels := P.Qg)) w = 1) := by
    funext w
    change (PresentedGroup.mk P.Qg (FreeGroup.mk w) = 1) = _
    rw [he w]
  rwa [heq]
end PO
end
section
namespace Cd
variable {A B : Type} (r : B → List (A × Bool))
open Ou fG
abbrev Letters := Option (A × Bool)
def chain (j : B) : List (A × Bool) := (expand (r j)).reverse
abbrev IL (j : B) := (chain r j).length
abbrev Names := (Letters (A := A) × Bool) ⊕ (Option (Σ j : B, Fin (IL r j + 1)))
def left (a : Letters (A := A)) : Names r := .inl (a,false)
def right (a : Letters (A := A)) : Names r := .inl (a,true)
def Pq : Names r := .inr none
def mark (j : B) (i : ℕ) : Names r :=
  if h : 0 < i ∧ i < IL r j then
    .inr (some ⟨j, ⟨i, by omega⟩⟩)
  else Pq r
@[simp] theorem mark_zero (j : B) : mark r j 0 = Pq r := by simp [mark]
@[simp] theorem afl (j : B) : mark r j (IL r j) = Pq r := by simp [mark]
abbrev QE := Letters (A := A) ⊕ (Σ j : B, Fin (IL r j))
abbrev adZ := Letters (A := A) × Letters (A := A)
def conjugating : QE r → Names r
  | .inl _ => Pq r
  | .inr ⟨j,i⟩ => left r (some ((chain r j)[i.val]'i.isLt))
def conjugated : QE r → Names r
  | .inl a => left r a
  | .inr ⟨j,i⟩ => mark r j i
def conjugate : QE r → Names r
  | .inl a => right r a
  | .inr ⟨j,i⟩ => mark r j (i.val+1)
section Abstract
variable {H : Type} [Group H] (x : Names r → H)
def s : H := x (Pq r)
def z : H := x (left r none)
def p (a : A × Bool) : H := x (left r (some a))
def liftLeft : FreeGroup A →* H :=
  FreeGroup.lift (fun a => p r x (a,false) * p r x (a,true))
theorem Rr {G : Type} [Group G] (gen : A → G) (w : List (A × Bool)) :
    FreeGroup.lift gen (FreeGroup.mk w) = cw gen w := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨a,b⟩
    cases b <;> simp [cw, ih]
theorem Yt (hx : ∀ a, x a * x a = 1)
    (hc : ∀ t, x (conjugate r t) = x (conjugating r t) * x (conjugated r t) * x (conjugating r t))
    (j : B) : Commute (liftLeft r x (FreeGroup.mk (r j))) (s r x) := by
  have h :=
    aeU (p r x) (fun a => hx _) (s r x) (chain r j) (fun i => x (mark r j i))
      (by simp [s]) (fun i hi => hc (.inr ⟨j,⟨i,hi⟩⟩))
  have hfinal := h _ (le_refl _)
  rw [afl] at hfinal
  change s r x = step (p r x) (s r x) ((expand (r j)).reverse) ((expand (r j)).reverse.length) at hfinal
  rw [adW, Um (p r x) (fun a => hx _)] at hfinal
  change liftLeft r x (FreeGroup.mk (r j)) * s r x = s r x * liftLeft r x (FreeGroup.mk (r j))
  unfold liftLeft
  rw [Rr]
  have hh := congrArg (fun h => h * cw (fun a => p r x (a,false) * p r x (a,true)) (r j)) hfinal
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh.symm
theorem Zi (hx : ∀ a, x a * x a = 1)
    (hc : ∀ t, x (conjugate r t) = x (conjugating r t) * x (conjugated r t) * x (conjugating r t))
    (hab : ∀ a b, Commute (x (left r a)) (x (right r b))) :
    (∀ a b, Commute (liftLeft r x (FreeGroup.of a)) (s r x * liftLeft r x (FreeGroup.of b) * s r x)) ∧
      (∀ b, Commute (z r x) (s r x * liftLeft r x (FreeGroup.of b) * s r x)) := by
  have hright (b : A) : s r x * liftLeft r x (FreeGroup.of b) * s r x =
      x (right r (some (b,false))) * x (right r (some (b,true))) := by
    have e (d : Bool) : x (right r (some (b,d))) = s r x * p r x (b,d) * s r x :=
      hc (.inl (some (b,d)))
    rw [e false, e true]
    unfold liftLeft
    rw [FreeGroup.lift_apply_of]
    change _ = (s r x * p r x (b,false) * s r x) * (s r x * p r x (b,true) * s r x)
    have ee : s r x * s r x = 1 := hx _
    calc
      _ = s r x * p r x (b,false) * (s r x * s r x) * p r x (b,true) * s r x := by simp only [ee, mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  constructor
  · intro a b
    rw [hright, liftLeft, FreeGroup.lift_apply_of]
    exact ((hab _ _).mul_right (hab _ _)).mul_left ((hab _ _).mul_right (hab _ _))
  · intro b
    rw [hright]
    exact (hab _ _).mul_right (hab _ _)
end Abstract
end Cd
end
section
namespace Cd
open Ou fG pU oc Gt
variable {A B : Type} (r : B → List (A × Bool))
abbrev Rules := QE r ⊕ adZ (A := A)
def constraints : Rules r → Constraint (Names r)
  | .inl t => ⟨conjugating r t, conjugated r t, some (conjugate r t)⟩
  | .inr (a,b) => ⟨left r a, right r b, none⟩
def R : Set (FreeGroup A) := Set.range (fun j => FreeGroup.mk (r j))
abbrev G := PresentedGroup (R r)
abbrev X := Bool × G r
abbrev K := Equiv.Perm (Bool × X r)
section Model
variable (u : A × Bool → Equiv.Perm (G r))
def single : Letters (A := A) → Equiv.Perm (X r)
  | none => swap
  | some a => first (u a)
variable (hu : ∀ a, u a * u a = 1)
variable (hp : ∀ a, u (a,false) * u (a,true) = regular _ (PresentedGroup.of a))
include hu in
theorem KR (a : Letters (A := A)) :
    single r u a * single r u a = 1 := by
  cases a with
  | none => exact abM
  | some a => simp only [single, ← map_mul, hu, map_one]
def KJ (j : B) (i : ℕ) : Equiv.Perm (X r) :=
  pref (fun a => single r u (some a)) (chain r j) i
def wL : Names r → K r
  | .inl (a,false) => first (single r u a)
  | .inl (a,true) => second (single r u a)
  | .inr none => swap
  | .inr (some ⟨j,i⟩) => first (KJ r u j i) * swap * (first (KJ r u j i))⁻¹
include hu in
theorem afJ (a : Names r) : wL r u a * wL r u a = 1 := by
  rcases a with ⟨a,b⟩ | (⟨j,i⟩ | _)
  · cases b
    · exact (map_mul first _ _).symm.trans (by rw [KR r u hu a, map_one])
    · exact (map_mul second _ _).symm.trans (by rw [KR r u hu a, map_one])
  · exact abM
  · exact adA _
include hu hp in
theorem ZI (j : B) : KJ r u j (IL r j) = 1 := by
  change product (fun a => first (u a))
    (((expand (r j)).reverse.take (expand (r j)).reverse.length).reverse) = 1
  rw [List.take_length, List.reverse_reverse]
  change product (fun a => single r u (some a)) (expand (r j)) = 1
  rw [Um _ (fun a => KR r u hu (some a))]
  have he (a : A) : first (u (a,false)) * first (u (a,true)) =
      (first.comp (regular (G r))) (PresentedGroup.of a) := by
    rw [← map_mul, hp]; rfl
  simp_rw [single, he]
  rw [← Rr]
  have hm : FreeGroup.lift (fun a => (first.comp (regular (G r))) (PresentedGroup.of a)) =
      (first.comp (regular (G r))).comp (PresentedGroup.mk (R r)) := by
    apply FreeGroup.ext_hom; intro a; simp [PresentedGroup.of]
  have ho : PresentedGroup.mk (R r) (FreeGroup.mk (r j)) = 1 :=
    PresentedGroup.one_of_mem (⟨j,rfl⟩ : FreeGroup.mk (r j) ∈ R r)
  rw [hm, MonoidHom.comp_apply, ho, map_one]
include hu hp in
theorem ach (j : B) (i : ℕ) (hi : i ≤ IL r j) :
    wL r u (mark r j i) =
      first (KJ r u j i) * swap * (first (KJ r u j i))⁻¹ := by
  unfold mark
  split
  · rfl
  · rename_i hn
    have hh : i = 0 ∨ i = IL r j := by omega
    rcases hh with rfl | rfl
    · have hz : KJ r u j 0 = 1 := rfl
      simp [hz, wL, Pq]
    · simp [ZI r u hu hp, wL, Pq]
include hu hp in
theorem ZC (t : Rules r) : Satisfies (wL r u) (constraints r t) := by
  rcases t with (a | ⟨j,i⟩) | ⟨a,b⟩
  · change (first (single r u a) * swap)^4 = 1 ∧
      swap * first (single r u a) * swap = second (single r u a)
    refine ⟨?_, adX _⟩
    have ht := Ut (single r u a) 1 (KR r u hu a)
    have hk : (first (single r u a) * (swap : Equiv.Perm (Bool × X r)))⁻¹ =
        swap * first (single r u a) := by
      have h : first (single r u a) * first (single r u a) = 1 := by
        rw [← map_mul, KR r u hu a, map_one]
      rw [mul_inv_rev, swap_inv, inv_eq_of_mul_eq_one_right h]
    have hpow : (swap * first (single r u a))^4 = 1 := by simpa using ht
    rw [← hk, inv_pow, inv_eq_one] at hpow
    exact hpow
  · change (wL r u (mark r j i.val) * first (single r u (some ((chain r j)[i.val]'i.isLt))))^4 = 1 ∧
      first (single r u (some ((chain r j)[i.val]'i.isLt))) * wL r u (mark r j i.val) *
        first (single r u (some ((chain r j)[i.val]'i.isLt))) = wL r u (mark r j (i.val+1))
    have h₁ : i.val ≤ IL r j := i.isLt.le
    have h₂ : i.val+1 ≤ IL r j := i.isLt
    rw [ach r u hu hp j i h₁, ach r u hu hp j (i.val+1) h₂]
    refine ⟨Ut _ _ (KR r u hu _), ?_⟩
    unfold KJ
    rw [ZF _ _ _ i.isLt, map_mul, mul_inv_rev]
    rw [inv_eq_of_mul_eq_one_right (show first (single r u _) * first (single r u _) = 1 by
      rw [← map_mul, KR r u hu, map_one])]
    group
  · exact cross _ _
end Model
end Cd
end
section
namespace OMA.GZ
open Cd pU Gt fG
theorem Tm {m n : ℕ} (r : Fin n → List (Fin m × Bool))
    (bad : ¬ ComputablePred (fun w => cw (PresentedGroup.of (rels := R r)) w = 1)) :
    ¬ (type_of% @_root_.OMA.S_mo_488063.main) := by
  classical
  let rs := constraints r
  let x := named rs
  have adl (a : Names r) : x a * x a = 1 := acA rs a
  have hconj (a : QE r) :
      x (Cd.conjugate r a) = x (conjugating r a) * x (conjugated r a) * x (conjugating r a) :=
    (pU.conjugate rs (.inl a) _ rfl).symm
  have hcomm (a b : Letters (A := Fin m)) : Commute (x (left r a)) (x (right r b)) :=
    pU.commutes rs (.inr (a,b)) rfl
  have adu := Zi r x adl hconj hcomm
  have hrel (q : FreeGroup (Fin m)) (hq : q ∈ R r) : Commute (liftLeft r x q) (s r x) := by
    obtain ⟨j, rfl⟩ := hq
    exact Yt r x adl hconj j
  have fac (a : Fin m) := PS.acY (PresentedGroup.of (rels := R r) a)
  choose u₀ u₁ h₀ h₁ hprod using fac
  let u : Fin m × Bool → Equiv.Perm (G r) := fun (a,b) => if b then u₁ a else u₀ a
  have hu (a : Fin m × Bool) : u a * u a = 1 := by
    rcases a with ⟨a,b⟩
    cases b <;> simp [u, h₀, h₁]
  have hp (a : Fin m) : u (a,false) * u (a,true) = regular _ (PresentedGroup.of a) := by
    simpa [u, regular] using hprod a
  obtain ⟨model, acu⟩ := pU.extend rs (wL r u)
    (afJ r u hu) (ZC r u hu hp)
  have aeC (a : Fin m) :
      model (liftLeft r x (FreeGroup.of a)) =
        oc.first (oc.first (regular (G r) (PresentedGroup.of a))) := by
    rw [liftLeft, FreeGroup.lift_apply_of, map_mul]
    change model (named rs (left r (some (a,false)))) *
      model (named rs (left r (some (a,true)))) = _
    rw [acu, acu]
    simp only [wL, left, single, ← map_mul, hp]
  have aeD : model (z r x) = oc.first oc.swap :=
    acu (left r none)
  apply Tz (I := indexType rs) (fun _ _ => inferInstance)
    (pU.D rs) (afK rs) (PresentedGroup.of (rels := R r)) bad
    (liftLeft r x) (z r x)
  intro w
  rw [← Rr]
  have hfree : FreeGroup.lift (PresentedGroup.of (rels := R r)) = PresentedGroup.mk (R r) := by
    apply FreeGroup.ext_hom; intro a; simp [PresentedGroup.of]
  rw [hfree, aag]
  exact detects (R r) (liftLeft r x) (z r x) (s r x) (adl _) adu.1 adu.2
    hrel model aeC aeD (FreeGroup.mk w)
theorem disproof : ¬ (type_of% @_root_.OMA.S_mo_488063.main) := by
  obtain ⟨r,h⟩ := PO.Qo
  exact Tm r h
end OMA.GZ
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488063.main) := by
  exact OMA.GZ.disproof
