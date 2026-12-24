import OMAStatements.S_mo_67051
import Mathlib

open OMA.S_mo_67051
namespace ConeProof

variable {A B : AbData}

lemma az (G : AbData) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

lemma drop (G : AbData) (x y : G.Carrier) : G.add (G.add x y) (G.neg y) = x := by
  rw [G.add_assoc, G.add_neg, az]

lemma cancel {x y z : A.Carrier} (h : A.add x z = A.add y z) : x = y := by
  rw [← drop A x z, h, drop]

lemma solve {x y z : A.Carrier} (h : A.add x y = z) : x = A.add z (A.neg y) := by
  rw [← h, drop]

lemma back {x y z : A.Carrier} (h : x = A.add z (A.neg y)) : A.add x y = z := by
  rw [h, A.add_assoc, A.add_comm (A.neg y), A.add_neg, az]

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply cancel (z := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.zero_add]

lemma mn (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply cancel (z := f.toFun x)
  rw [← f.map_add, A.add_comm, A.add_neg, mz, B.add_comm, B.add_neg]

lemma opposite {x y : A.Carrier} (h : A.add x y = A.zero) : x = A.neg y :=
  (solve h).trans (A.zero_add _)

lemma diff (G : AbData) (x y : G.Carrier) :
    G.add x (G.neg (G.add x (G.neg y))) = y := by
  symm
  apply solve
  rw [G.add_comm, G.add_assoc, G.add_comm (G.neg y), G.add_neg, az]

lemma nz (G : AbData) : G.neg G.zero = G.zero :=
  (opposite (G.zero_add G.zero)).symm

lemma square {N} (D : BoundedDoubleCx N) (n) (x : TotCarrier D (n+2)) :
    totD D n (totD D (n+1) x) = totZero D n := by
  funext a
  unfold totD totZero
  by_cases h : a.val < N
  · rw [dif_pos h, dif_pos h, AbHom.map_add, D.dv_comp, AbData.zero_add]
    rw [AbData.add_comm]
    have ha := D.anticomm ⟨a.val,h⟩ n (x ⟨a.val+1, Nat.succ_lt_succ h⟩)
    split
    · next hh =>
      erw [(D.dh ⟨a.val,h⟩ n).map_add, D.dh_comp a.val (Nat.succ_lt_succ hh), az]
      exact ha
    · exact ha
  · rw [dif_neg h, dif_neg h, D.dv_comp]

variable (D : BoundedDoubleCx 1)

def pair {n} (x : (D.obj 0 n).Carrier) (y : (D.obj 1 n).Carrier) : TotCarrier D n
  | ⟨0,_⟩ => x
  | ⟨1,_⟩ => y

lemma ext2 {n} {x y : TotCarrier D n} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact a
  · exact b

lemma components {n} {x : TotCarrier D (n+1)} {y : TotCarrier D n} :
    totD D n x = y ↔
    (D.obj 0 n).add ((D.dv 0 n).toFun (x 0)) ((D.dh 0 n).toFun (x 1)) = y 0 ∧
    (D.dv 1 n).toFun (x 1) = y 1 :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => ext2 D h.1 h.2⟩

lemma snake (S : ShortExactSeq) (c : S.C.Carrier) (hc : S.C.add c c = S.C.zero) :
    (∃ a, SnakeDeltaRel S c a) ∧
    (∀ a b, SnakeDeltaRel S c a → SnakeDeltaRel S c b →
      ∃ u, S.A.add a (S.A.neg b) = S.A.add u u) := by
  constructor
  · obtain ⟨x,hx⟩ := S.p_surj c
    obtain ⟨a,ha⟩ := (S.exact (S.B.add x x)).mp (by rw [S.p.map_add,hx,hc])
    exact ⟨a,x,hx,ha⟩
  · rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    obtain ⟨u,hu⟩ := (S.exact (S.B.add x (S.B.neg y))).mp
      (by rw [S.p.map_add,mn,hx,hy,S.C.add_neg])
    refine ⟨u, ?_⟩
    apply cancel (z := b)
    apply S.i_inj
    have e := back hu
    rw [S.i.map_add, S.i.map_add, mn, ha, hb, S.i.map_add,
      S.B.add_assoc, S.B.add_comm (S.B.neg _), S.B.add_neg, az]
    conv_lhs => rw [← e]
    rw [S.B.add_assoc, ← S.B.add_assoc y, S.B.add_comm y (S.i.toFun u),
      S.B.add_assoc, S.i.map_add, hb, S.B.add_assoc]

abbrev grp (T : Type) [AddCommGroup T] : AbData :=
  ⟨T, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩

abbrev two := grp (Fin 2)
abbrev four := grp (Fin 4)
abbrev one : AbData := ⟨Unit, (), fun _ _ => (), fun _ => (),
  by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

def ns : ShortExactSeq where
  A := two
  B := four
  C := two
  i := ⟨fun x => (⟨2*x.val, by omega⟩ : Fin 4), by decide⟩
  p := ⟨fun x => (⟨x.val%2, by omega⟩ : Fin 2), by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

def sp : ShortExactSeq where
  A := two
  B := grp (Fin 2 × Fin 2)
  C := two
  i := ⟨fun x => (x,0), by decide⟩
  p := ⟨Prod.snd, by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

def tr : ShortExactSeq where
  A := four
  B := four
  C := one
  i := ⟨id, by intros; rfl⟩
  p := ⟨fun _ => (), by intros; rfl⟩
  i_inj := fun _ _ h => h
  p_surj := fun _ => ⟨0,rfl⟩
  exact := fun b => ⟨fun _ => ⟨b,rfl⟩,fun _ => rfl⟩

def zeroHom (G H : AbData) : AbHom G H :=
  ⟨fun _ => H.zero, fun _ _ => (H.zero_add _).symm⟩

def cols (G : AbData) : Fin 2 → AbData
  | ⟨0,_⟩ => two
  | ⟨1,_⟩ => G

def model (G : AbData) (f : AbHom G two) : BoundedDoubleCx 1 where
  obj i _ := cols G i
  dv _ _ := zeroHom _ _
  dh
    | ⟨0,_⟩, _ => f
  dv_comp := by intros; rfl
  dh_comp := by intros; omega
  anticomm := by
    intro i n x
    fin_cases i
    exact (az two (f.toFun G.zero)).trans (mz f)

def iso : AbHom two two := ⟨id, by intros; rfl⟩

lemma acyclic (n : Nat) : TotHomologyTrivial (model two iso) n := by
  intro x hx
  have h := ((components _).mp hx).1
  change two.add two.zero (x 1) = two.zero at h
  erw [two.zero_add] at h
  refine ⟨pair (model two iso) (n := n+2) two.zero (x 0), (components _).mpr ⟨?_,?_⟩⟩
  · exact two.zero_add (x 0)
  · exact h.symm

lemma survives (G : AbData) (n : Nat) :
    ¬ TotHomologyTrivial (model G (zeroHom G two)) n := by
  intro h
  let E := model G (zeroHom G two)
  obtain ⟨y,hy⟩ := h (pair E (n := n+1) (1 : Fin 2) G.zero)
    ((components E).mpr ⟨two.zero_add _, rfl⟩)
  have he : (0 : Fin 2) = 1 := ((components E).mp hy).1
  exact absurd he (by decide)

end ConeProof
open ConeProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_67051.main := by
  refine ⟨?_, ?_, snake, ?_⟩
  · intro N D
    refine ⟨square D, ?_⟩
    intro h n x
    have e (m : Nat) (y : TotCarrier D (m+1)) (a : Fin (N+1)) :
        totD D m y a = (D.dv a m).toFun (y a) := by
      unfold totD
      split
      · next ha =>
        erw [h ⟨a.val,ha⟩ m, az]
      · rfl
    constructor
    · unfold IsTotCycle IsVertCycle totZero
      rw [funext_iff]
      simp only [e]
    · constructor
      · rintro ⟨y,rfl⟩ a
        exact ⟨y a,(e _ y a).symm⟩
      · intro hx
        unfold IsVertBoundary at hx
        choose y hy using hx
        exact ⟨y,funext fun a => (e _ y a).trans (hy a)⟩
  · intro D n
    refine ⟨?_, ?_, ?_⟩
    · intro c _
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨a,b⟩ := (components D).mp hy
        exact ⟨y 1,b,y 0,solve a⟩
      · rintro ⟨b,hb,a,ha⟩
        exact ⟨pair D (n := n+2) a b,(components D).mpr ⟨back ha,hb⟩⟩
    · intro x hx
      have h := ((components D).mp hx).1
      change (D.obj 0 n).add ((D.dv 0 n).toFun (x 0))
        ((D.dh 0 n).toFun (x 1)) = (D.obj 0 n).zero at h
      constructor
      · rintro ⟨b,hb⟩
        change (D.dv 1 (n+1)).toFun b = x 1 at hb
        let t := (D.dh 0 (n+1)).toFun b
        let c := (D.obj 0 (n+1)).add (x 0) ((D.obj 0 (n+1)).neg t)
        refine ⟨c, ?_, pair D (n := n+2) (D.obj 0 (n+2)).zero b,
          (components D).mpr ⟨?_,?_⟩⟩
        · have k := D.anticomm 0 n b
          change (D.obj 0 n).add ((D.dh 0 n).toFun ((D.dv 1 (n+1)).toFun b))
            ((D.dv 0 n).toFun t) = (D.obj 0 n).zero at k
          rw [hb, AbData.add_comm] at k
          change (D.dv 0 n).toFun ((D.obj 0 (n+1)).add (x 0)
            ((D.obj 0 (n+1)).neg t)) = (D.obj 0 n).zero
          rw [AbHom.map_add, mn, cancel (h.trans k.symm), AbData.add_neg]
        · exact (congrArg (fun z => (D.obj 0 (n+1)).add z t) (mz (D.dv 0 (n+1)))).trans
            (((D.obj 0 (n+1)).zero_add t).trans (diff _ (x 0) t).symm)
        · change (D.dv 1 (n+1)).toFun b = (D.obj 1 (n+1)).add (x 1)
            ((D.obj 1 (n+1)).neg (D.obj 1 (n+1)).zero)
          rw [nz, az, hb]
      · rintro ⟨c,_,y,hy⟩
        have k := ((components D).mp hy).2
        change (D.dv 1 (n+1)).toFun (y 1) = (D.obj 1 (n+1)).add (x 1)
          ((D.obj 1 (n+1)).neg (D.obj 1 (n+1)).zero) at k
        rw [nz, az] at k
        exact ⟨y 1,k⟩
    · intro c hc
      constructor
      · rintro ⟨x,hx,rfl⟩
        have h := ((components D).mp hx).1
        refine ⟨(D.obj 0 (n+2)).neg (x 0), ?_⟩
        change (D.dv 0 (n+1)).toFun ((D.obj 0 (n+2)).neg (x 0)) =
          (D.dh 0 (n+1)).toFun (x 1)
        rw [mn]
        exact (opposite ((D.obj 0 (n+1)).add_comm _ _ |>.trans h)).symm
      · rintro ⟨a,ha⟩
        refine ⟨pair D (n := n+2) ((D.obj 0 (n+2)).neg a) c,
          (components D).mpr ⟨?_,hc⟩,rfl⟩
        change (D.obj 0 (n+1)).add ((D.dv 0 (n+1)).toFun ((D.obj 0 (n+2)).neg a))
          ((D.dh 0 (n+1)).toFun c) = (D.obj 0 (n+1)).zero
        erw [mn, ha, AbData.add_comm, AbData.add_neg]
  · refine ⟨ns, sp, tr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      model two iso, model two (zeroHom two two), model one (zeroHom one two),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl,rfl,?_⟩, ⟨rfl,rfl,?_⟩,
      ⟨rfl,rfl,?_⟩, acyclic, ⟨survives two 0, survives two 1⟩, survives one 0⟩
    all_goals try (intros; rfl)
    · change ∀ x : Fin 2, ∃ b : Fin 4, ns.p.toFun b = x ∧ ns.i.toFun x = b + b
      intro x
      fin_cases x
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨1,rfl,rfl⟩
    · change ∀ x : Fin 2, SnakeDeltaRel sp x (0 : Fin 2)
      intro x
      fin_cases x
      · exact ⟨((0 : Fin 2), (0 : Fin 2)), rfl, rfl⟩
      · exact ⟨((0 : Fin 2), (1 : Fin 2)), rfl, rfl⟩
    · intro x
      exact ⟨(0 : Fin 4), ⟨(0 : Fin 4), rfl, rfl⟩, rfl⟩
