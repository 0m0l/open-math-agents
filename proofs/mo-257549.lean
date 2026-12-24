import OMAStatements.S_mo_257549
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open OMA.S_mo_257549

namespace LocalCM

variable (B : WittBase)

local instance baseRing : CommRing B.W :=
  letI : Add B.W := ⟨B.add⟩
  letI : Mul B.W := ⟨B.mul⟩
  letI : Neg B.W := ⟨B.neg⟩
  letI : Zero B.W := ⟨B.zero⟩
  letI : One B.W := ⟨B.one⟩
  CommRing.ofMinimalAxioms B.add_assoc B.zero_add B.add_left_neg B.mul_assoc
    B.mul_comm B.one_mul B.left_distrib

lemma plus (x y : B.W) : B.add x y = x + y := rfl
lemma times (x y : B.W) : B.mul x y = x * y := rfl
lemma minus (x : B.W) : B.neg x = -x := rfl

def inert : CMQuarticLocalData :=
  ⟨.V4, (true,false), by change (_ : Bool × Bool) ≠ (false,false); decide, rfl⟩

def ram : CMQuarticLocalData :=
  ⟨.V4, (false,true), by change (_ : Bool × Bool) ≠ (false,false); decide, rfl⟩

lemma mod3 (a : Int) (h : a % 3 = 2) : isInertAt3 a := by
  refine ⟨by omega, ?_⟩
  rintro ⟨x,hx⟩
  rw [h] at hx
  exact (by decide : ∀ i : Fin 3, ((i.val * i.val : Nat) : Int) % 3 ≠ 2) x hx

lemma cyclic : ∀ j : Fin 4, j ≠ GaloisGroup4.C4.one →
    GaloisGroup4.C4.mul j j = GaloisGroup4.C4.one → j = GaloisGroup4.C4.conj := by
  change ∀ j : Fin 4, j ≠ 0 → (⟨(j.val+j.val)%4, by omega⟩ : Fin 4) = 0 → j = 2
  decide

lemma vfour (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) : D.G = .V4 := by
  rcases D with ⟨g,i,n,s⟩
  cases g
  · exact (h (cyclic i n s)).elim
  · rfl

lemma paired (D : CMQuarticLocalData) (P : CMType D.G) (a b c d : D.G.Elem)
    (l : D.G.allElems = [a,b,c,d])
    (u : P.mem a ≠ P.mem c) (v : P.mem b ≠ P.mem d)
    (h : D.pInertInKPlus → D.inInertiaCoset a = true ∧ D.inInertiaCoset b = false ∧
      D.inInertiaCoset c = true ∧ D.inInertiaCoset d = false) :
    P.card = 2 ∧ (D.pInertInKPlus → D.unramSignature P = (1,1)) := by
  simp only [CMType.card, CMQuarticLocalData.unramSignature, l,
    List.filter_cons, List.filter_nil]
  cases ha : P.mem a <;> cases hb : P.mem b <;> cases hc : P.mem c <;> cases hd : P.mem d <;>
    first
    | exact (u (ha.trans hc.symm)).elim
    | exact (v (hb.trans hd.symm)).elim
    | refine ⟨rfl, fun e => ?_⟩
      obtain ⟨p,q,r,s⟩ := h e
      rw [p,q,r,s]
      rfl

lemma counts (D : CMQuarticLocalData) (P : CMType D.G) :
    P.card = 2 ∧ (D.pInertInKPlus → D.unramSignature P = (1,1)) := by
  rcases D with ⟨g,i,n,s⟩
  cases g
  · refine paired _ P (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) rfl
      (P.partition (0 : Fin 4)) (P.partition (1 : Fin 4)) ?_
    change i = GaloisGroup4.C4.conj → _
    rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  · refine paired _ P (false,false) (false,true) (true,false) (true,true) rfl
      (P.partition (false,false)) (P.partition (false,true)) ?_
    change i = GaloisGroup4.V4.conj → _
    rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩

def pick (f : Bool → Bool) : CMType .V4 where
  mem := fun (x,y) => x == f y
  partition := by
    rintro ⟨x,y⟩
    change (x == f y) ≠ ((true ^^ x) == f (false ^^ y))
    cases x <;> cases y <;> simp

lemma both (D : CMQuarticLocalData) (h : D.pRamifiedInKPlus) :
    (∃ P : CMType D.G, D.unramSignature P = (1,1)) ∧
    (∃ P : CMType D.G, D.unramSignature P = (2,0)) := by
  have g := vfour D h
  rcases D with ⟨G,i,n,s⟩
  change G = .V4 at g
  subst G
  rcases i with ⟨x,y⟩
  cases x <;> cases y
  · exact (n rfl).elim
  · exact ⟨⟨pick id,rfl⟩, ⟨pick (fun _ => false),rfl⟩⟩
  · exact (h rfl).elim
  · exact ⟨⟨pick (fun _ => false),rfl⟩, ⟨pick id,rfl⟩⟩

lemma ramNe : ram.pRamifiedInKPlus := by
  change ((false,true) : Bool × Bool) ≠ (true,false)
  decide

def w1 : BiquadraticCMWitnessAt3 :=
  ⟨2,3,by decide,by decide,inert,rfl,Or.inl ⟨rfl,mod3 _ rfl,rfl⟩⟩

def w2 : BiquadraticCMWitnessAt3 :=
  ⟨3,1,by decide,by decide,ram,rfl,Or.inr ⟨ramNe,rfl,mod3 _ rfl⟩⟩

lemma invAlpha : B.σInv B.α = B.σ B.α := by
  exact (congrArg B.σInv B.σ_σ_α).symm.trans (B.σInv_σ _)

lemma unitDiff : B.diffInv * (B.σ B.α - B.α) = 1 := by
  rw [sub_eq_add_neg]
  exact B.diffInv_mul

variable {B} {r : Nat}

lemma leftC (x y : Fin r → B.W) : vecLeft (vecConcat x y) = x := by
  funext i
  simp [vecLeft, vecConcat, i.isLt]

lemma rightC (x y : Fin r → B.W) : vecRight (vecConcat x y) = y := by
  funext i
  simp [vecRight, vecConcat, Nat.not_lt.mpr (Nat.le_add_right r i.val)]

lemma joinC (x : Fin (r+r) → B.W) :
    vecConcat (vecLeft (r1 := r) x) (vecRight (r2 := r) x) = x := by
  funext i
  simp only [vecConcat, vecLeft, vecRight]
  split
  · rfl
  · rename_i h
    simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]

lemma blocks {x y : Fin (r+r) → B.W}
    (l : vecLeft (r1 := r) x = vecLeft (r1 := r) y)
    (h : vecRight (r2 := r) x = vecRight (r2 := r) y) : x = y :=
  (joinC x).symm.trans ((congrArg₂ vecConcat l h).trans (joinC y))

def mix (x : Fin (r+r) → B.W) : Fin (r+r) → B.W :=
  vecConcat (vecAdd (vecLeft x) (vecRight x))
    (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x)))

def unmix (x : Fin (r+r) → B.W) : Fin (r+r) → B.W :=
  let y := vecSmul B.diffInv (vecAdd (vecRight x) (vecNeg (vecSmul B.α (vecLeft x))))
  vecConcat (vecAdd (vecLeft x) (vecNeg y)) y

lemma solve (a b d x y : B.W) (h : d * (b-a) = 1) :
    d * (a*x + b*y + -(a*(x+y))) = y := by
  calc
    _ = d * (b-a) * y := by ring
    _ = y := by rw [h, one_mul]

lemma recover (a b d x y : B.W) (h : d * (b-a) = 1) :
    a * (x + -(d * (y + -(a*x)))) + b * (d * (y + -(a*x))) = y := by
  calc
    _ = a*x + d * (b-a) * (y-a*x) := by ring
    _ = y := by rw [h]; ring

set_option maxHeartbeats 1500000 in
def tensorIso {N : DieudonneModule B} (A : RamifiedQuadAction N) :
    RamifiedEquivIso (serreTensorRamifiedAction A) (ramifiedActionDirectSum A A) where
  iso := {
    toFun := mix (r := N.rank)
    invFun := unmix (r := N.rank)
    left_inv := by
      intro x
      apply blocks (r := N.rank) <;>
        simp only [mix, unmix, leftC, rightC] <;> funext i <;>
        simp only [vecSmul, vecAdd, vecNeg, plus, minus, times,
          solve _ _ _ _ _ (unitDiff B)]
      ring
    right_inv := by
      intro x
      apply blocks (r := N.rank) <;>
        simp only [mix, unmix, leftC, rightC] <;> funext i <;>
        simp only [vecSmul, vecAdd, vecNeg, plus, minus, times,
          recover _ _ _ _ _ (unitDiff B)]
      ring
    map_add := by
      intro x y
      funext i
      simp only [mix, vecAdd, vecConcat, vecLeft, vecRight, vecSmul, plus, times]
      split <;> ring
    map_smul := by
      intro w x
      funext i
      simp only [mix, vecAdd, vecConcat, vecLeft, vecRight, vecSmul, plus, times]
      split <;> ring
    map_F := by
      intro x
      simp only [mix, serreTensorUnram, dmDirectSum, leftC, rightC, N.F_add,
        N.F_smul, B.σ_σ_α]
      apply congrArg₂ vecConcat <;> funext i <;> exact B.add_comm _ _
    map_V := by
      intro x
      simp only [mix, serreTensorUnram, dmDirectSum, leftC, rightC, N.V_add,
        N.V_smul, invAlpha, B.σInv_σ]
      apply congrArg₂ vecConcat <;> funext i <;> exact B.add_comm _ _
  }
  map_pi := by
    intro x
    simp only [mix, serreTensorRamifiedAction, ramifiedActionDirectSum,
      leftC, rightC, A.pi_add, A.pi_smul]
    rfl

variable {M N : DieudonneModule B}

def weight (A : UnramifiedQuadAction M) (a : B.W) : Prop :=
  ∀ x, ∃ y, M.V y = vecAdd (A.alphaAct x) (vecNeg (vecSmul a x))

lemma negMap (e : DieudonneIso M N) (x : Fin M.rank → B.W) :
    e.toFun (vecNeg x) = vecNeg (e.toFun x) := by
  have negS : ∀ {n} (v : Fin n → B.W), vecSmul (-1 : B.W) v = vecNeg v := by
    intro n v
    funext i
    simp [vecSmul, vecNeg, times, minus]
  simpa only [negS] using e.map_smul (-1) x

lemma pullV (e : DieudonneIso M N) (x : Fin M.rank → B.W)
    (h : ∃ y, N.V y = e.toFun x) : ∃ y, M.V y = x := by
  obtain ⟨y,hy⟩ := h
  refine ⟨e.invFun y, Function.LeftInverse.injective e.left_inv ?_⟩
  rw [e.map_V, e.right_inv, hy]

lemma pullWeight {A : UnramifiedQuadAction M} {C : UnramifiedQuadAction N}
    (e : UnramifiedEquivIso A C) {a : B.W} (h : weight C a) : weight A a := by
  intro x
  apply pullV e.iso
  rw [e.iso.map_add, negMap, e.iso.map_smul, e.map_alpha]
  exact h _

lemma doubleWeight {A : UnramifiedQuadAction N} {a : B.W} (h : weight A a) :
    weight (unramifiedActionDirectSum A A) a := by
  intro x
  obtain ⟨y,hy⟩ := h (vecLeft (r1 := N.rank) x)
  obtain ⟨z,hz⟩ := h (vecRight (r2 := N.rank) x)
  refine ⟨vecConcat y z, ?_⟩
  simp only [dmDirectSum, unramifiedActionDirectSum, leftC, rightC, hy, hz]
  funext i
  simp only [vecAdd, vecSmul, vecNeg, vecConcat, vecLeft, vecRight]
  split
  · rfl
  · rename_i h'
    simp [Nat.add_sub_of_le (Nat.le_of_not_lt h')]

lemma noOne (x : B.W) (h : B.p * x = 1) : False := by
  apply B.kOne_ne_kZero
  change B.mul B.p x = B.one at h
  rw [← B.red_one, ← h, B.red_mul, B.red_p, B.kZero_mul]

lemma noDiff (x : B.W) (h : B.p * x = B.σ B.α - B.α) : False := by
  apply noOne (B.diffInv * x)
  rw [mul_left_comm, h, unitDiff]

lemma noRev (x : B.W) (h : B.p * x = B.α - B.σ B.α) : False := by
  apply noDiff (-x)
  rw [mul_neg, h, neg_sub]

lemma ramBlock (A : RamifiedQuadAction N) (h : A.killsLie)
    (e : RamifiedEquivIso (case2Sig20RamifiedAction B) (ramifiedActionDirectSum A A)) :
    False := by
  let x : Fin (case2Sig20Model B).rank → B.W := fun _ => 1
  have hv : ∃ y, (case2Sig20Model B).V y = (case2Sig20RamifiedAction B).piAct x := by
    apply pullV e.iso
    rw [e.map_pi]
    obtain ⟨y,hy⟩ := h (vecLeft (r1 := N.rank) (e.iso.toFun x))
    obtain ⟨z,hz⟩ := h (vecRight (r2 := N.rank) (e.iso.toFun x))
    refine ⟨vecConcat y z, ?_⟩
    simp only [dmDirectSum, ramifiedActionDirectSum, leftC, rightC, hy, hz]
  obtain ⟨y,hy⟩ := hv
  exact noOne (B.σInv (y (3 : Fin 4))) (congrFun hy (1 : Fin 4))

lemma unramBlock (A : UnramifiedQuadAction N) (h : A.hasPureLieWeight)
    (e : UnramifiedEquivIso (case1UnramifiedAction B) (unramifiedActionDirectSum A A)) :
    False := by
  rcases h with h | h
  · obtain ⟨y,hy⟩ := pullWeight e (doubleWeight (A := A) (a := B.α) h) (fun _ => 1)
    have q := congrFun hy (2 : Fin 4)
    change B.p * B.σInv (y (1 : Fin 4)) = B.σ B.α * 1 + -(B.α * 1) at q
    exact noDiff _ (by simpa only [mul_one, sub_eq_add_neg] using q)
  · obtain ⟨y,hy⟩ := pullWeight e (doubleWeight (A := A) (a := B.σ B.α) h) (fun _ => 1)
    have q := congrFun hy (0 : Fin 4)
    change B.p * B.σInv (y (3 : Fin 4)) = B.α * 1 + -(B.σ B.α * 1) at q
    exact noRev _ (by simpa only [mul_one, sub_eq_add_neg] using q)

variable (B)

lemma invMul (x y : B.W) : B.σInv (B.mul x y) = B.mul (B.σInv x) (B.σInv y) := by
  apply Function.LeftInverse.injective B.σInv_σ
  rw [B.σ_σInv, B.σ_mul, B.σ_σInv, B.σ_σInv]

def piAction : RamifiedQuadAction (supersingularRank2 B) where
  piAct x i := if i.val = 0 then B.mul B.p (x (1 : Fin 2)) else x (0 : Fin 2)
  pi_add := by
    intro x y
    funext i
    match i with
    | ⟨0,_⟩ => exact B.left_distrib _ _ _
    | ⟨1,_⟩ => rfl
  pi_smul := by
    intro w x
    funext i
    match i with
    | ⟨0,_⟩ => exact mul_left_comm B.p w (x (1 : Fin 2))
    | ⟨1,_⟩ => rfl
  pi_sq := by
    intro x
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  pi_comm_F := by
    intro x
    funext i
    match i with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ =>
      change B.σ (B.mul B.p _) = B.mul B.p (B.σ _)
      rw [B.σ_mul, B.σ_p]
      rfl
  pi_comm_V := by
    intro x
    funext i
    match i with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ =>
      change B.σInv (B.mul B.p _) = B.mul B.p (B.σInv _)
      rw [invMul, (congrArg B.σInv B.σ_p).symm.trans (B.σInv_σ _)]
      rfl

lemma piKills : (piAction B).killsLie := by
  intro x
  refine ⟨fun i => B.σ (x i), ?_⟩
  funext i
  match i with
  | ⟨0,_⟩ => exact congrArg (B.mul B.p) (B.σInv_σ _)
  | ⟨1,_⟩ => exact B.σInv_σ _

def diag (a b : B.W) (ha : B.σ a = b) (hb : B.σ b = a)
    (hs : B.α + B.σ B.α = a+b) (hp : B.α * B.σ B.α = a*b) :
    UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct x i := B.mul (if i.val = 0 then a else b) (x i)
  alpha_add := by intro x y; funext i; exact B.left_distrib _ _ _
  alpha_smul := by
    intro w x
    funext i
    exact mul_left_comm (if i.val = 0 then a else b) w (x i)
  alpha_quad := by
    intro x
    funext i
    simp only [vecAdd, vecSmul, vecNeg, plus, minus, times, hs, hp]
    split <;> ring
  alpha_comm_F := by
    intro x
    funext i
    match i with
    | ⟨0,_⟩ =>
      change B.mul B.p (B.σ (B.mul b _)) = B.mul a (B.mul B.p (B.σ _))
      rw [B.σ_mul, hb]
      exact mul_left_comm _ _ _
    | ⟨1,_⟩ =>
      change B.σ (B.mul a _) = B.mul b (B.σ _)
      rw [B.σ_mul, ha]
  alpha_comm_V := by
    intro x
    funext i
    match i with
    | ⟨0,_⟩ =>
      change B.mul B.p (B.σInv (B.mul b _)) = B.mul a (B.mul B.p (B.σInv _))
      rw [invMul, (congrArg B.σInv ha).symm.trans (B.σInv_σ _)]
      exact mul_left_comm _ _ _
    | ⟨1,_⟩ =>
      change B.σInv (B.mul a _) = B.mul b (B.σInv _)
      rw [invMul, (congrArg B.σInv hb).symm.trans (B.σInv_σ _)]

def tau0 := diag B B.α (B.σ B.α) rfl B.σ_σ_α rfl rfl
def tau1 := diag B (B.σ B.α) B.α B.σ_σ_α rfl (add_comm _ _) (mul_comm _ _)

lemma distinct (e : UnramifiedEquivIso (tau0 B) (tau1 B)) : False := by
  have hw : weight (tau1 B) (B.σ B.α) := by
    intro x
    let t := vecAdd ((tau1 B).alphaAct x) (vecNeg (vecSmul (B.σ B.α) x))
    refine ⟨fun i => B.σ (if i.val = 0 then t (1 : Fin 2) else 0), ?_⟩
    funext i
    match i with
    | ⟨0,_⟩ =>
      change B.p * B.σInv (B.σ 0) = B.σ B.α * x (0 : Fin 2) + -(B.σ B.α * x (0 : Fin 2))
      rw [B.σInv_σ, mul_zero, add_neg_cancel]
    | ⟨1,_⟩ => exact B.σInv_σ (t (1 : Fin 2))
  obtain ⟨y,hy⟩ := pullWeight e hw (fun _ => 1)
  have q := congrFun hy (0 : Fin 2)
  change B.p * B.σInv (y (1 : Fin 2)) = B.α * 1 + -(B.σ B.α * 1) at q
  exact noRev _ (by simpa only [mul_one, sub_eq_add_neg] using q)

def swap13 (i : Fin 4) : Fin 4 :=
  if i.val = 1 then 3 else if i.val = 3 then 1 else i

def swap12 (i : Fin 4) : Fin 4 :=
  if i.val = 1 then 2 else if i.val = 2 then 1 else i

def iso0 : DieudonneIso (case1Model B)
    (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun x i := x (swap13 i)
  invFun x i := x (swap13 i)
  left_inv := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  right_inv := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  map_add := by intros; rfl
  map_smul := by intros; rfl
  map_F := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  map_V := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

def iso1 := (tensorIso (piAction B)).iso

def iso2 : DieudonneIso (case2Sig20Model B)
    (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun x i := x (swap12 i)
  invFun x i := x (swap12 i)
  left_inv := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  right_inv := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  map_add := by intros; rfl
  map_smul := by intros; rfl
  map_F := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  map_V := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

def splitIso : UnramifiedEquivIso (case1UnramifiedAction B)
    (unramifiedActionDirectSum (tau0 B) (tau1 B)) where
  iso := iso0 B
  map_alpha := by
    intro x; funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

lemma special {D : DieudonneModule B}
    (e : DieudonneIso D (dmDirectSum (supersingularRank2 B) (supersingularRank2 B))) :
    D.isSuperspecial := by
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    apply pullV e
    rw [e.map_F]
    refine ⟨fun i => B.σ (B.σ (e.toFun x i)), ?_⟩
    funext i
    match i with
    | ⟨0,_⟩ | ⟨2,_⟩ => exact congrArg (B.mul B.p) (B.σInv_σ _)
    | ⟨1,_⟩ | ⟨3,_⟩ => exact B.σInv_σ _
  · rintro ⟨x,rfl⟩
    refine ⟨e.invFun (fun i => B.σInv (B.σInv (e.toFun x i))),
      Function.LeftInverse.injective e.left_inv ?_⟩
    rw [e.map_F, e.right_inv, e.map_V]
    funext i
    match i with
    | ⟨0,_⟩ | ⟨2,_⟩ => exact congrArg (B.mul B.p) (B.σ_σInv _)
    | ⟨1,_⟩ | ⟨3,_⟩ => exact B.σ_σInv _

end LocalCM

open LocalCM

theorem OMA.solution : type_of% @OMA.S_mo_257549.main := by
  refine ⟨⟨w1,rfl⟩, ⟨w2,ramNe⟩, vfour, ?_, fun D h P => (counts D P).2 h,
    both, ?_, fun _ _ A => ⟨tensorIso A⟩, fun B => ⟨piAction B, piKills B⟩,
    fun _ _ A => ramBlock A, fun _ _ A => unramBlock A,
    fun B => ⟨tau0 B, tau1 B, ⟨splitIso B⟩, distinct B⟩⟩
  · intro D P
    rw [(counts D P).1]
    unfold ShimuraTaniyamaSlopeIsHalf
    decide
  · intro B
    exact ⟨special B (iso0 B), special B (iso1 B), special B (iso2 B),
      ⟨iso0 B⟩, ⟨iso1 B⟩, ⟨iso2 B⟩⟩
