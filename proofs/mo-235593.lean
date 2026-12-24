import OMAStatements.S_mo_235593
import Mathlib

-- Problem: mo-235593
-- Upstream: https://mathoverflow.net/questions/235593
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_235593
namespace OMA.Aux_mo_235593

variable {K : Type} (F : KField K)

lemma mz (x : K) : F.mul x F.zero = F.zero := by
  have ha : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
  have hb := congrArg (F.add (F.neg (F.mul x F.zero))) ha
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at hb
  exact hb

lemma zm (x : K) : F.mul F.zero x = F.zero := (F.mul_comm _ _).trans (mz F x)
lemma az (x : K) : F.add x F.zero = x := (F.add_comm _ _).trans (F.zero_add x)
lemma mo (x : K) : F.mul x F.one = x := (F.mul_comm _ _).trans (F.one_mul x)

lemma uniqueOne (x : GL2Elem F) (h : x.mat = mat2One F) : x = (gl2Grp F).one := by
  have hi := x.inv_mul_eq
  rw [h] at hi
  have e : x.invMat = mat2One F := by
    simpa only [mat2Mul, mat2One, mo, mz, az, F.zero_add] using hi
  cases x
  dsimp only at h e
  subst h
  subst e
  rfl

lemma gext {x y : GL2Elem F} (h : x.mat = y.mat) : x = y := by
  let G := gl2Grp F
  have e : G.mul x (G.inv y) = G.one := by
    apply uniqueOne F
    change mat2Mul F x.mat y.invMat = mat2One F
    rw [h, y.mul_inv_eq]
  have t := congrArg (fun z => G.mul z y) e
  change G.mul (G.mul x (G.inv y)) y = G.mul G.one y at t
  have cancel : ∀ a b : G.Car, G.mul (G.mul a (G.inv b)) b = a := by
    intro a b
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  exact (cancel x y).symm.trans (t.trans (G.one_mul y))

lemma cancelUnit (u x : K) (hu : u ≠ F.one) (h : F.mul u x = x) : x = F.zero := by
  by_contra hx
  apply hu
  rw [← mo F u, ← F.mul_inv x hx, ← F.mul_assoc, h, F.mul_inv x hx]

abbrev Tor := prodGrp (unitGrp F) (unitGrp F)
abbrev Cent := centralizerGrp (diagIncl F)

def diagonal (x : (Tor F).Car) : GL2Elem F where
  mat := ⟨x.1.1, F.zero, F.zero, x.2.1⟩
  invMat := ⟨F.inv x.1.1, F.zero, F.zero, F.inv x.2.1⟩
  mul_inv_eq := by
    simp only [mat2Mul, mat2One, mz, zm, az, F.zero_add, F.mul_inv _ x.1.2, F.mul_inv _ x.2.2]
  inv_mul_eq := by
    simp only [mat2Mul, mat2One, mz, zm, az, F.zero_add, F.mul_comm (F.inv _) _,
      F.mul_inv _ x.1.2, F.mul_inv _ x.2.2]

def embed : GrpHom (Tor F) (Cent F) where
  fn := fun x => ⟨diagonal F x, by
    intro z
    apply gext F
    change mat2Mul F (diagonal F x).mat ⟨z.1, F.zero, F.zero, F.one⟩ =
      mat2Mul F ⟨z.1, F.zero, F.zero, F.one⟩ (diagonal F x).mat
    simp only [mat2Mul, diagonal, mz, zm, az, mo, F.one_mul, F.mul_comm x.1.1 z.1]⟩
  map_mul := by
    intro x y
    apply Subtype.ext
    apply gext F
    change Mat2.mk (F.mul x.1.1 y.1.1) F.zero F.zero (F.mul x.2.1 y.2.1) =
      mat2Mul F (diagonal F x).mat (diagonal F y).mat
    simp only [mat2Mul, diagonal, mz, zm, az, F.zero_add]

lemma bij (u : K) (hu : u ≠ F.zero) (hne : u ≠ F.one) :
    Function.Bijective (embed F).fn := by
  constructor
  · intro x y e
    exact Prod.ext (Subtype.ext (congrArg (fun z : (Cent F).Car => z.1.mat.a) e))
      (Subtype.ext (congrArg (fun z : (Cent F).Car => z.1.mat.d) e))
  intro x
  let M := x.1.mat
  have eq := congrArg GL2Elem.mat (x.2 ⟨u, hu⟩)
  change mat2Mul F M ⟨u, F.zero, F.zero, F.one⟩ =
    mat2Mul F ⟨u, F.zero, F.zero, F.one⟩ M at eq
  have hb := congrArg Mat2.b eq
  have hc := congrArg Mat2.c eq
  simp only [mat2Mul, mz, zm, mo, F.one_mul, az, F.zero_add] at hb hc
  have b := cancelUnit F u M.b hne hb.symm
  have c := cancelUnit F u M.c hne ((F.mul_comm _ _).trans hc)
  have inv : mat2Mul F M x.1.invMat = mat2One F := x.1.mul_inv_eq
  have a : M.a ≠ F.zero := by
    intro h
    apply F.zero_ne_one
    simpa only [mat2Mul, mat2One, h, b, zm, az] using congrArg Mat2.a inv
  have d : M.d ≠ F.zero := by
    intro h
    apply F.zero_ne_one
    simpa only [mat2Mul, mat2One, h, c, zm, az] using congrArg Mat2.d inv
  refine ⟨(⟨M.a, a⟩, ⟨M.d, d⟩), ?_⟩
  apply Subtype.ext
  apply gext F
  change Mat2.mk M.a F.zero F.zero M.d = M
  exact congr (congr (congrArg (Mat2.mk M.a) b.symm) c.symm) rfl

lemma reverseIso {A B : Grp} (f : GrpHom A B) (hf : Function.Bijective f.fn) :
    Nonempty (GrpIso B A) := by
  let e := Equiv.ofBijective f.fn hf
  have r : ∀ y, f.fn (e.symm y) = y := e.apply_symm_apply
  refine ⟨⟨⟨e.symm, ?_⟩, f, r, e.symm_apply_apply⟩⟩
  intro x y
  apply hf.1
  rw [r, f.map_mul, r, r]

lemma transfer {A B : Grp} (e : GrpIso A B) (h : IsAbelian A) : IsAbelian B := by
  intro x y
  have t := congrArg e.toHom.fn (h (e.invHom.fn x) (e.invHom.fn y))
  rwa [e.toHom.map_mul, e.toHom.map_mul, e.right_inv, e.right_inv] at t

def trivialIso : GrpIso (centralizerGrp (trivIncl F)) (gl2Grp F) where
  toHom := ⟨fun x => x.1, fun _ _ => rfl⟩
  invHom := ⟨fun x => ⟨x, fun _ =>
    ((gl2Grp F).mul_one x).trans ((gl2Grp F).one_mul x).symm⟩, fun _ _ => rfl⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma noncomm (u : K) (hu : u ≠ F.zero) (hne : u ≠ F.one) :
    ¬ IsAbelian (gl2Grp F) := by
  let s := Mat2.mk F.zero F.one F.one F.zero
  have sq : mat2Mul F s s = mat2One F := by
    simp only [s, mat2Mul, mat2One, zm, F.one_mul, az, F.zero_add]
  let X : GL2Elem F := ⟨s, s, sq, sq⟩
  intro h
  obtain ⟨y, hy⟩ := (bij F u hu hne).2 ⟨X, fun z => h X ((diagIncl F).fn z)⟩
  exact F.zero_ne_one (congrArg (fun z : (Cent F).Car => z.1.mat.b) hy)

lemma totalSingle (n k : Nat) : sumPos (thomSingleDim n) (2 * k) = min k n := by
  induction k with
  | zero => simp [sumPos]
  | succ k ih =>
    rw [Nat.mul_succ, sumPos, sumPos, ih]
    unfold thomSingleDim bs1CohDim
    split_ifs <;> omega

lemma total (ns : List Nat) (k : Nat) (hk : maxList ns ≤ k) :
    sumPos (thomDim ns) (2*k) = sumList ns := by
  induction ns with
  | nil =>
    suffices ∀ d, sumPos (thomDim []) d = 0 from this _
    intro d
    induction d <;> simp_all [sumPos, thomDim]
  | cons n ns ih =>
    have add : ∀ d, sumPos (thomDim (n :: ns)) d =
        sumPos (thomSingleDim n) d + sumPos (thomDim ns) d := by
      intro d
      induction d with
      | zero => rfl
      | succ d hd =>
        rw [sumPos, hd, sumPos, sumPos, thomDim]
        omega
    rw [maxList, max_le_iff] at hk
    rw [add, totalSingle, min_eq_right hk.1, ih hk.2, sumList]

end OMA.Aux_mo_235593
open OMA.Aux_mo_235593

theorem OMA.solution : type_of% @OMA.S_mo_235593.main := by
  refine ⟨?_, ⟨?_, ⟨2, by decide, by decide⟩⟩, ?_, ?_, fun ns => total ns _ le_rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  · intro H G ρ
    refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => rfl, ?_, ?_⟩
    · intro X Y f g h
      exact Subtype.ext (congrArg (fun z : (mapGpd H G).Hom ρ ρ => z.1) h)
    · intro X Y k
      exact ⟨⟨k.1, fun h => (k.2 h).symm⟩, rfl⟩
    · intro Y
      exact ⟨PUnit.unit, Y.2⟩
    · exact ⟨⟨⟨fun x => ⟨x.1, fun h => (x.2 h).symm⟩, fun _ _ => rfl⟩,
        ⟨fun x => ⟨x.1, fun h => (x.2 h).symm⟩, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl⟩⟩
    · intro φ ψ
      exact ⟨fun ⟨x⟩ => ⟨x.1, x.2⟩, fun ⟨g, h⟩ => ⟨⟨g, h⟩⟩⟩
  · intro K F h
    obtain ⟨u, hu, hn⟩ := h
    have bijF := bij F u hu hn
    have ab : IsAbelian (Cent F) := by
      intro x y
      obtain ⟨a, rfl⟩ := bijF.2 x
      obtain ⟨b, rfl⟩ := bijF.2 y
      rw [← (embed F).map_mul, ← (embed F).map_mul]
      exact congrArg (embed F).fn (Prod.ext (Subtype.ext (F.mul_comm a.1.1 b.1.1))
        (Subtype.ext (F.mul_comm a.2.1 b.2.1)))
    have na : ¬ IsAbelian (centralizerGrp (trivIncl F)) :=
      fun ha => noncomm F u hu hn (transfer (trivialIso F) ha)
    exact ⟨reverseIso _ bijF, ab, ⟨trivialIso F⟩, na, fun ⟨e⟩ => na (transfer e ab)⟩
  · intro ns d hd
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [thomDim, ih]
      unfold thomSingleDim bs1CohDim
      split_ifs <;> omega
  · intro ns m hm
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [thomDim, countGe, ih]
      unfold thomSingleDim bs1CohDim
      split_ifs <;> omega
  · intro e
    have h : (1 : Nat) = 0 := congrFun e 4
    contradiction
