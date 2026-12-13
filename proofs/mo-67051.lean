import OMAStatements.S_mo_67051
import Mathlib

open OMA.S_mo_67051

namespace OMA.P_mo_67051

instance (A : AbData) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add x)
  add_comm := A.add_comm
  neg_add_cancel x := (A.add_comm _ _).trans (A.add_neg x)
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  nsmul_zero := by intro; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intro; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

def hom {A B : AbData} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[local simp] theorem az (A : AbData) (x : A.Carrier) : A.add x A.zero = x :=
  add_zero (M := A.Carrier) x
@[local simp] theorem nz (A : AbData) : A.neg A.zero = A.zero :=
  neg_zero (G := A.Carrier)
@[local simp] theorem fz {A B : AbData} (f : AbHom A B) : f.toFun A.zero = B.zero :=
  (hom f).map_zero

theorem diff {A B : AbData} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y)) :=
  (hom f).map_sub x y

theorem subE (A : AbData) (x y z : A.Carrier) :
    A.add x (A.neg y) = z ↔ A.add z y = x :=
  sub_eq_iff_eq_add.trans eq_comm
theorem negE (A : AbData) (x y : A.Carrier) : A.add x y = A.zero ↔ x = A.neg y :=
  eq_neg_iff_add_eq_zero.symm

theorem fn {A B : AbData} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := (hom f).map_neg x

theorem nn (A : AbData) (x : A.Carrier) : A.neg (A.neg x) = x :=
  neg_neg (G := A.Carrier) x

theorem shuffle (A : AbData) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add b c) (A.add a d) := by
  change (a + b) + (c + d) = (b + c) + (a + d)
  abel

theorem sq {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 2)) :
    totD D n (totD D (n + 1) x) = totZero D n := by
  funext ⟨k, hk⟩
  by_cases h : k < N
  · by_cases h' : k + 1 < N
    · simp only [totD, dif_pos h, dif_pos h', AbHom.map_add, totZero]
      have hm (u v : (D.obj ⟨k+1, by omega⟩ (n+1)).Carrier) :
          (D.dh ⟨k, h⟩ n).toFun ((D.obj ⟨k+1, by omega⟩ (n+1)).add u v) =
            (D.obj ⟨k, hk⟩ n).add ((D.dh ⟨k, h⟩ n).toFun u) ((D.dh ⟨k, h⟩ n).toFun v) :=
        (D.dh ⟨k, h⟩ n).map_add u v
      have ha := D.anticomm ⟨k, h⟩ n (x ⟨k+1, by omega⟩)
      simp only [Fin.succ_mk, Fin.castSucc_mk] at ha
      have hh := D.dh_comp k (by omega) n (x ⟨k+2, by omega⟩)
      rw [hm, shuffle]
      rw [(D.obj ⟨k, hk⟩ n).add_comm
        ((D.dv ⟨k, hk⟩ n).toFun ((D.dh ⟨k, h⟩ (n + 1)).toFun (x ⟨k+1, by omega⟩)))]
      rw [ha, D.dv_comp, hh, AbData.zero_add, az]
    · simp only [totD, dif_pos h, dif_neg h', AbHom.map_add, D.dv_comp, AbData.zero_add, totZero]
      rw [AbData.add_comm]
      exact D.anticomm ⟨k, h⟩ n _
  · simp only [totD, dif_neg h, D.dv_comp, totZero]

theorem splitCx {N : Nat} (D : BoundedDoubleCx N)
    (h : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero) (n : Nat) (x : TotCarrier D (n + 1)) :
    (IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α)) ∧
    (IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α)) := by
  classical
  have e (m) (y : TotCarrier D (m + 1)) (a : Fin (N + 1)) :
      totD D m y a = (D.dv a m).toFun (y a) := by
    rcases a with ⟨k, hk⟩
    by_cases ha : k < N
    · simp only [totD, dif_pos ha, h ⟨k, ha⟩]
      exact az _ _
    · simp only [totD, dif_neg ha]
  constructor
  · simp only [IsTotCycle, funext_iff, e, totZero, IsVertCycle]
  · simp only [IsTotBoundary, funext_iff, e, IsVertBoundary]
    constructor
    · rintro ⟨y, hy⟩ a
      exact ⟨y a, hy a⟩
    · intro hy
      exact ⟨fun a => (hy a).choose, fun a => (hy a).choose_spec⟩

def pair (D : BoundedDoubleCx 1) {n : Nat} (u : (D.obj 0 n).Carrier)
    (v : (D.obj 1 n).Carrier) : TotCarrier D n :=
  fun
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => v

@[local simp] theorem d0 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n+1)) :
    totD D n x 0 = (D.obj 0 n).add ((D.dv 0 n).toFun (x 0)) ((D.dh 0 n).toFun (x 1)) := rfl
@[local simp] theorem d1 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n+1)) :
    totD D n x 1 = (D.dv 1 n).toFun (x 1) := rfl
theorem ext2 (D : BoundedDoubleCx 1) {n} {x y : TotCarrier D n}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext a
  fin_cases a
  · exact h0
  · exact h1

theorem firstExact (D : BoundedDoubleCx 1) (n : Nat) (c : (D.obj 0 (n+1)).Carrier) :
    IsTotBoundary D n (col0Incl D (n+1) c) ↔
      ∃ b, IsVertCycle D 1 (n+1) b ∧ VertHomologous D 0 n c ((D.dh 0 (n+1)).toFun b) := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y 1, congrFun hy 1, y 0, ((subE _ _ _ _).2 (congrFun hy 0)).symm⟩
  · rintro ⟨b, hb, a, ha⟩
    exact ⟨pair D a b, ext2 D ((subE _ _ _ _).1 ha.symm) hb⟩

theorem midExact (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n+1))
    (hx : IsTotCycle D n x) :
    IsVertBoundary D 1 n (x 1) ↔
      ∃ a, IsVertCycle D 0 n a ∧ TotHomologous D n x (col0Incl D (n+1) a) := by
  constructor
  · rintro ⟨b, hb⟩
    let y := pair D (D.obj 0 (n+2)).zero b
    let z := totD D (n+1) y
    have hz : z 1 = x 1 := by simpa only [z, d1, y, pair] using hb
    have hdz := congrFun (sq D n y) 0
    have hdx := congrFun hx 0
    change (D.obj 0 n).add ((D.dv 0 n).toFun (z 0)) ((D.dh 0 n).toFun (z 1)) = _ at hdz
    change (D.obj 0 n).add ((D.dv 0 n).toFun (x 0)) ((D.dh 0 n).toFun (x 1)) = _ at hdx
    rw [hz] at hdz
    let a := (D.obj 0 (n+1)).add (x 0) ((D.obj 0 (n+1)).neg (z 0))
    refine ⟨a, ?_, y, ext2 D ?_ ?_⟩
    · unfold IsVertCycle a
      rw [diff, (negE _ _ _).1 hdx, (negE _ _ _).1 hdz]
      exact (D.obj 0 n).add_neg _
    · change z 0 = (D.obj 0 (n+1)).add (x 0) ((D.obj 0 (n+1)).neg a)
      apply ((subE _ _ _ _).2 ?_).symm
      exact ((D.obj 0 (n+1)).add_comm _ _).trans ((subE _ _ _ _).1 (show a = a from rfl))
    · change z 1 = (D.obj 1 (n+1)).add (x 1) ((D.obj 1 (n+1)).neg (D.obj 1 (n+1)).zero)
      simpa only [nz, az] using hz
  · rintro ⟨a, _, y, hy⟩
    refine ⟨y 1, ?_⟩
    have he := congrFun hy 1
    change (D.dv 1 (n+1)).toFun (y 1) =
      (D.obj 1 (n+1)).add (x 1) ((D.obj 1 (n+1)).neg (D.obj 1 (n+1)).zero) at he
    simpa only [nz, az] using he

theorem lastExact (D : BoundedDoubleCx 1) (n : Nat) (b : (D.obj 1 (n+2)).Carrier)
    (hb : IsVertCycle D 1 (n+1) b) :
    (∃ x : TotCarrier D (n+2), IsTotCycle D (n+1) x ∧ x 1 = b) ↔
      IsVertBoundary D 0 n ((D.dh 0 (n+1)).toFun b) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(D.obj 0 (n+2)).neg (x 0), ?_⟩
    have h : (D.dv 0 (n+1)).toFun (x 0) =
        (D.obj 0 (n+1)).neg ((D.dh 0 (n+1)).toFun (x 1)) :=
      (negE _ _ _).1 (congrFun hx 0)
    rw [fn, h, nn]
  · rintro ⟨a, ha⟩
    refine ⟨pair D ((D.obj 0 (n+2)).neg a) b, ?_, by rfl⟩
    apply ext2 D
    · change (D.obj 0 (n+1)).add ((D.dv 0 (n+1)).toFun ((D.obj 0 (n+2)).neg a))
        ((D.dh 0 (n+1)).toFun b) = (D.obj 0 (n+1)).zero
      rw [fn, ha, AbData.add_comm, AbData.add_neg]
    · exact hb

theorem snake (S : ShortExactSeq) (c : S.C.Carrier) (hc : S.C.add c c = S.C.zero) :
    (∃ a, SnakeDeltaRel S c a) ∧
    (∀ a₁ a₂, SnakeDeltaRel S c a₁ → SnakeDeltaRel S c a₂ →
      ∃ u, S.A.add a₁ (S.A.neg a₂) = S.A.add u u) := by
  constructor
  · obtain ⟨b, hb⟩ := S.p_surj c
    obtain ⟨a, ha⟩ := (S.exact _).1 (by rw [AbHom.map_add, hb, hc])
    exact ⟨a, b, hb, ha⟩
  · rintro a₁ a₂ ⟨b₁, hp₁, hi₁⟩ ⟨b₂, hp₂, hi₂⟩
    obtain ⟨u, hu⟩ := (S.exact (S.B.add b₁ (S.B.neg b₂))).1
      (by rw [diff, hp₁, hp₂, S.C.add_neg])
    refine ⟨u, S.i_inj _ _ ?_⟩
    rw [diff, AbHom.map_add, hi₁, hi₂, hu]
    change (b₁ + b₁) + -(b₂ + b₂) = (b₁ + -b₂) + (b₁ + -b₂)
    abel

abbrev ab (T : Type) [AddCommGroup T] : AbData :=
  ⟨T, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩

abbrev abUnit : AbData := ⟨Unit, (), fun _ _ => (), fun _ => (), by intros; rfl,
  by intro x; cases x; rfl, by intros; rfl, by intros; rfl⟩
def idH (A : AbData) : AbHom A A := ⟨id, fun _ _ => rfl⟩
def zeroH (A B : AbData) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩

def iNS : AbHom (ab (Fin 2)) (ab (Fin 4)) :=
  ⟨fun a => ⟨2 * a.val, by have := a.isLt; omega⟩,
    by intro a b; fin_cases a <;> fin_cases b <;> rfl⟩
def pNS : AbHom (ab (Fin 4)) (ab (Fin 2)) :=
  ⟨fun b => ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩,
    by intro a b; fin_cases a <;> fin_cases b <;> rfl⟩
def ns : ShortExactSeq where
  A := ab (Fin 2)
  B := ab (Fin 4)
  C := ab (Fin 2)
  i := iNS
  p := pNS
  i_inj := by change ∀ a b : Fin 2, iNS.toFun a = iNS.toFun b → a = b; decide +kernel
  p_surj := by change ∀ a : Fin 2, ∃ b : Fin 4, pNS.toFun b = a; decide +kernel
  exact := by
    change ∀ b : Fin 4, pNS.toFun b = 0 ↔ ∃ a : Fin 2, iNS.toFun a = b
    decide +kernel

def sp : ShortExactSeq where
  A := ab (Fin 2)
  B := ab (Fin 2 × Fin 2)
  C := ab (Fin 2)
  i := ⟨fun a => (a, 0), fun _ _ => rfl⟩
  p := ⟨Prod.snd, fun _ _ => rfl⟩
  i_inj := fun _ _ h => congrArg Prod.fst h
  p_surj := fun c => ⟨(0, c), rfl⟩
  exact := by
    rintro ⟨a,b⟩
    change b = 0 ↔ ∃ x : Fin 2, (x, 0) = (a, b)
    exact ⟨fun h => ⟨a, by rw [h]⟩, by rintro ⟨x, h⟩; exact (congrArg Prod.snd h).symm⟩

def tr : ShortExactSeq where
  A := ab (Fin 4)
  B := ab (Fin 4)
  C := abUnit
  i := idH _
  p := zeroH _ _
  i_inj := fun _ _ h => h
  p_surj := by intro c; cases c; exact ⟨0, rfl⟩
  exact := fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

abbrev leftObj (A : AbData) : Nat → AbData
  | 1 => A
  | _ => abUnit
abbrev rightObj (B : AbData) : Nat → AbData
  | 2 => B
  | _ => abUnit
abbrev objs (A B : AbData) : Fin 2 → Nat → AbData :=
  fun
    | ⟨0, _⟩ => leftObj A
    | ⟨1, _⟩ => rightObj B

def edge {A B : AbData} (f : AbHom B A) : (n : Nat) →
    AbHom (rightObj B (n+1)) (leftObj A n)
  | 0 => zeroH _ _
  | 1 => f
  | _+2 => zeroH _ _

def allEdges {A B : AbData} (f : AbHom B A) (a : Fin 1) (n : Nat) :
    AbHom (objs A B a.succ (n+1)) (objs A B a.castSucc n) :=
  Fin.cases (edge f) (fun a => Fin.elim0 a) a n

abbrev shape {A B : AbData} (f : AbHom B A) : BoundedDoubleCx 1 where
  obj := objs A B
  dv := fun _ _ => zeroH _ _
  dh := allEdges f
  dv_comp := by intros; rfl
  dh_comp := by intros; omega
  anticomm := by
    intro a n x
    change (objs A B a.castSucc n).add ((allEdges f a n).toFun (objs A B a.succ (n+1)).zero)
      (objs A B a.castSucc n).zero = _
    rw [fz, az]

theorem nsTrivial (n : Nat) : TotHomologyTrivial (shape (idH (ab (Fin 2)))) n := by
  let D := shape (idH (ab (Fin 2)))
  intro x hx
  rcases n with _ | _ | n
  · refine ⟨pair D () (x 0), ext2 D ?_ ?_⟩
    · change (0 : Fin 2) + x 0 = x 0
      exact zero_add _
    · exact Subsingleton.elim () (x 1 : Unit)
  · refine ⟨pair D () (), ext2 D ?_ ?_⟩
    · exact Subsingleton.elim () (x 0 : Unit)
    · have h := congrFun hx 0
      change (0 : Fin 2) + x 1 = 0 at h
      change (0 : Fin 2) = x 1
      simpa only [zero_add] using h.symm
  · exact ⟨pair D () (), ext2 D (Subsingleton.elim () (x 0 : Unit))
      (Subsingleton.elim () (x 1 : Unit))⟩

theorem nontrivLeft (B : AbData) : ¬ TotHomologyTrivial (shape (zeroH B (ab (Fin 2)))) 0 := by
  let D := shape (zeroH B (ab (Fin 2)))
  intro ht
  obtain ⟨y, hy⟩ := ht (pair D (1 : Fin 2) ()) (ext2 D (by rfl) (by rfl))
  have h := congrFun hy 0
  change (0 : Fin 2) = 1 at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

theorem nontrivRight : ¬ TotHomologyTrivial (shape (zeroH (ab (Fin 2)) (ab (Fin 2)))) 1 := by
  let D := shape (zeroH (ab (Fin 2)) (ab (Fin 2)))
  intro ht
  obtain ⟨y, hy⟩ := ht (pair D () (1 : Fin 2)) (ext2 D (by rfl) (by rfl))
  have h := congrFun hy 1
  change (0 : Fin 2) = 1 at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

end OMA.P_mo_67051

open OMA.P_mo_67051

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_67051.main := by
  refine ⟨fun _ D => ⟨sq D, splitCx D⟩, fun D n =>
    ⟨fun c _ => firstExact D n c, midExact D n, lastExact D n⟩, snake, ?_⟩
  refine ⟨ns, sp, tr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    shape (idH (ab (Fin 2))), shape (zeroH (ab (Fin 2)) (ab (Fin 2))),
    shape (zeroH abUnit (ab (Fin 2))), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    nsTrivial, ⟨nontrivLeft _, nontrivRight⟩, nontrivLeft _⟩
  · change ∀ x : Fin 2, ∃ b : Fin 4, pNS.toFun b = x ∧ iNS.toFun x = b + b
    decide +kernel
  · intro x
    change Fin 2 at x
    exact ⟨(0, x), rfl, by change (0, 0) = (0, x + x); fin_cases x <;> rfl⟩
  · intro x
    cases x
    exact ⟨0, ⟨0, rfl, rfl⟩, rfl⟩
