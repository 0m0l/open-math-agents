import OMAStatements.S_mo_313069
import Mathlib

open OMA.S_mo_313069

namespace OMA.P_mo_313069

def acg {R : Type} {cR : CommRingData R} (M : RModule cR) : AddCommGroup M.Carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  sub := fun x y => M.add x (M.neg y)
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem map_neg' {R : Type} {cR : CommRingData R} (M N : RModule cR) (f : M.Carrier → N.Carrier)
    (h : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.Carrier) :
    f (M.neg x) = N.neg (f x) := by
  letI := acg M
  letI := acg N
  exact (AddMonoidHom.mk' f h).map_neg x

theorem map_zero' {R : Type} {cR : CommRingData R} (M N : RModule cR) (f : M.Carrier → N.Carrier)
    (h : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero := by
  letI := acg M
  letI := acg N
  exact (AddMonoidHom.mk' f h).map_zero

section
variable {R : Type} {cR : CommRingData R} (A : A3Alg cR)
theorem n2l (x y : A.mod.Carrier) : A.mu2 (A.mod.neg x) y = A.mod.neg (A.mu2 x y) :=
  map_neg' _ _ (fun x => A.mu2 x y) (fun a b => A.mu2_add_left a b y) x
theorem n2r (x y : A.mod.Carrier) : A.mu2 x (A.mod.neg y) = A.mod.neg (A.mu2 x y) :=
  map_neg' _ _ (fun y => A.mu2 x y) (fun a b => A.mu2_add_right x a b) y
theorem n31 (x y z : A.mod.Carrier) : A.mu3 (A.mod.neg x) y z = A.mod.neg (A.mu3 x y z) :=
  map_neg' _ _ (fun x => A.mu3 x y z) (fun a b => A.mu3_add_1 a b y z) x
theorem n32 (x y z : A.mod.Carrier) : A.mu3 x (A.mod.neg y) z = A.mod.neg (A.mu3 x y z) :=
  map_neg' _ _ (fun y => A.mu3 x y z) (fun a b => A.mu3_add_2 x a b z) y
theorem n33 (x y z : A.mod.Carrier) : A.mu3 x y (A.mod.neg z) = A.mod.neg (A.mu3 x y z) :=
  map_neg' _ _ (fun z => A.mu3 x y z) (fun a b => A.mu3_add_3 x y a b) z
theorem nsm (r : R) (x : A.mod.Carrier) : A.mod.smul r (A.mod.neg x) = A.mod.neg (A.mod.smul r x) :=
  map_neg' _ _ (A.mod.smul r) (A.mod.smul_add r) x
end

theorem part1 {R : Type} (cR : CommRingData R) (A : A3Alg cR) :
    IsL3Structure A.mod (symL2 A) (symL3 A) := by
  letI := acg A.mod
  have hadd : ∀ x y : A.mod.Carrier, A.mod.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : A.mod.Carrier, A.mod.neg x = -x := fun _ => rfl
  have hzero : A.mod.zero = (0 : A.mod.Carrier) := rfl
  have st := A.stasheff4
  simp only [RModule.sub, A.mu2_add_left, A.mu2_add_right, A.mu3_add_1, A.mu3_add_2,
    A.mu3_add_3, n2l, n2r, n31, n32, n33] at st
  simp only [hadd, hneg, hzero] at st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp only [symL2, symL3, RModule.sub, A.mu2_add_left, A.mu2_add_right, A.mu3_add_1,
    A.mu3_add_2, A.mu3_add_3, n2l, n2r, n31, n32, n33, A.mu2_smul_left, A.mu2_smul_right,
    A.mu3_smul_1, A.mu3_smul_2, A.mu3_smul_3, A.mod.smul_add, nsm]
  case refine_6 =>
    simp only [A.mu2_assoc]
    simp only [hadd, hneg, hzero]
    abel
  case refine_15 =>
    simp only [hadd, hneg, hzero]
    rename_i a b c d
    linear_combination (norm := abel) st a b c d - st a b d c - st a c b d + st a c d b + st a d b c - st a d c b - st b a c d + st b a d c + st b c a d - st b c d a - st b d a c + st b d c a + st c a b d - st c a d b - st c b a d + st c b d a + st c d a b - st c d b a - st d a b c + st d a c b + st d b a c - st d b c a - st d c a b + st d c b a
  all_goals simp only [hadd, hneg, hzero]
  all_goals abel

theorem part1b {R : Type} {cR : CommRingData R} (A B : A3Alg cR) (f : A3Hom A B) :
    (∀ x y, f.toLinear.toFun (symL2 A x y) = symL2 B (f.toLinear.toFun x) (f.toLinear.toFun y)) ∧
    (∀ x y z, f.toLinear.toFun (symL3 A x y z) =
      symL3 B (f.toLinear.toFun x) (f.toLinear.toFun y) (f.toLinear.toFun z)) := by
  have hn : ∀ x, f.toLinear.toFun (A.mod.neg x) = B.mod.neg (f.toLinear.toFun x) :=
    map_neg' _ _ _ f.toLinear.map_add
  constructor <;> intros <;>
    simp only [symL2, symL3, RModule.sub, f.toLinear.map_add, hn, f.map_mu2, f.map_mu3]


def compL {R : Type} {cR : CommRingData R} {L : L3Alg cR} {A B : A3Alg cR} (k : A3Hom A B)
    (e : RLinearMap L.mod A.mod) : RLinearMap L.mod B.mod where
  toFun x := k.toLinear.toFun (e.toFun x)
  map_add x y := by rw [e.map_add, k.toLinear.map_add]
  map_smul r x := by rw [e.map_smul, k.toLinear.map_smul]

theorem compL_hom {R : Type} {cR : CommRingData R} {L : L3Alg cR} {A B : A3Alg cR}
    (k : A3Hom A B) (e : RLinearMap L.mod A.mod) (h : IsL3HomToSym L A e) :
    IsL3HomToSym L B (compL k e) := by
  obtain ⟨h2, h3⟩ := part1b A B k
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · show k.toLinear.toFun (e.toFun (L.l2 x y)) = _
    rw [h.1, h2]; rfl
  · show k.toLinear.toFun (e.toFun (L.l3 x y z)) = _
    rw [h.2, h3]; rfl

def sumMap {R : Type} {cR : CommRingData R} {L : L3Alg cR} {U P : A3Alg cR}
    (eta : RLinearMap L.mod U.mod) (i1 i2 : A3Hom U P) : RLinearMap L.mod P.mod where
  toFun x := P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))
  map_add x y := by
    let _ := acg P.mod
    rw [eta.map_add, i1.toLinear.map_add, i2.toLinear.map_add]
    show ((_ : P.mod.Carrier) + _) + (_ + _) = ((_ : P.mod.Carrier) + _) + (_ + _)
    abel
  map_smul r x := by
    rw [eta.map_smul, i1.toLinear.map_smul, i2.toLinear.map_smul, P.mod.smul_add]

theorem sumMap_hom {R : Type} {cR : CommRingData R} {L : L3Alg cR} {U P : A3Alg cR}
    (eta : RLinearMap L.mod U.mod) (i1 i2 : A3Hom U P) (he : IsL3HomToSym L U eta)
    (hm : SatisfiesMixedRelations i1 i2) : IsL3HomToSym L P (sumMap eta i1 i2) := by
  let _ := acg P.mod
  have hadd : ∀ x y : P.mod.Carrier, P.mod.add x y = x + y := fun _ _ => rfl
  have hneg : ∀ x : P.mod.Carrier, P.mod.neg x = -x := fun _ => rfl
  have hzero : P.mod.zero = (0 : P.mod.Carrier) := rfl
  obtain ⟨m2, m31, m32⟩ := hm
  have p1 := part1b U P i1
  have p2 := part1b U P i2
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · show P.mod.add (i1.toLinear.toFun (eta.toFun (L.l2 x y)))
      (i2.toLinear.toFun (eta.toFun (L.l2 x y))) = symL2 P
      (P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x)))
      (P.mod.add (i1.toLinear.toFun (eta.toFun y)) (i2.toLinear.toFun (eta.toFun y)))
    rw [he.1, p1.1, p2.1]
    have h1 := m2 (eta.toFun x) (eta.toFun y)
    have h2 := m2 (eta.toFun y) (eta.toFun x)
    simp only [symL2, RModule.sub, P.mu2_add_left, P.mu2_add_right, n2l, n2r] at h1 h2 ⊢
    simp only [hadd, hneg, hzero] at h1 h2 ⊢
    linear_combination (norm := abel) -h1 + h2
  · show P.mod.add (i1.toLinear.toFun (eta.toFun (L.l3 x y z)))
      (i2.toLinear.toFun (eta.toFun (L.l3 x y z))) = symL3 P
      (P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x)))
      (P.mod.add (i1.toLinear.toFun (eta.toFun y)) (i2.toLinear.toFun (eta.toFun y)))
      (P.mod.add (i1.toLinear.toFun (eta.toFun z)) (i2.toLinear.toFun (eta.toFun z)))
    rw [he.2, p1.2, p2.2]
    have r1 := m31 (eta.toFun x) (eta.toFun y) (eta.toFun z)
    have r2 := m31 (eta.toFun x) (eta.toFun z) (eta.toFun y)
    have r3 := m31 (eta.toFun y) (eta.toFun z) (eta.toFun x)
    have r4 := m32 (eta.toFun x) (eta.toFun y) (eta.toFun z)
    have r5 := m32 (eta.toFun y) (eta.toFun x) (eta.toFun z)
    have r6 := m32 (eta.toFun z) (eta.toFun x) (eta.toFun y)
    simp only [symL3, RModule.sub, P.mu3_add_1, P.mu3_add_2, P.mu3_add_3, n31, n32, n33]
      at r1 r2 r3 r4 r5 r6 ⊢
    simp only [hadd, hneg, hzero] at r1 r2 r3 r4 r5 r6 ⊢
    linear_combination (norm := abel) -r1 + r2 - r3 - r4 + r5 - r6

theorem part2 {R : Type} (cR : CommRingData R)
      (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
      (P : A3Alg cR) (i1 i2 : A3Hom U P)
      (hU : IsUniversalEnvelopingA3 L U eta) (hP : IsBoxProduct U U P i1 i2) :
      ∃ Delta : A3Hom U P,
        (∀ x,
          Delta.toLinear.toFun (eta.toFun x) =
            P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) ∧
        (∀ Delta' : A3Hom U P,
          (∀ x,
            Delta'.toLinear.toFun (eta.toFun x) =
              P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) →
          ∀ u, Delta'.toLinear.toFun u = Delta.toLinear.toFun u) ∧
        (∀ (tau : A3Hom P P),
          (∀ u, tau.toLinear.toFun (i1.toLinear.toFun u) = i2.toLinear.toFun u) →
          (∀ u, tau.toLinear.toFun (i2.toLinear.toFun u) = i1.toLinear.toFun u) →
          ∀ u, (A3Hom.comp tau Delta).toLinear.toFun u = Delta.toLinear.toFun u) ∧
        (∀ (pi1 pi2 : A3Hom P U),
          (∀ u, pi1.toLinear.toFun (i1.toLinear.toFun u) = u) →
          (∀ u, pi1.toLinear.toFun (i2.toLinear.toFun u) = U.mod.zero) →
          (∀ u, pi2.toLinear.toFun (i1.toLinear.toFun u) = U.mod.zero) →
          (∀ u, pi2.toLinear.toFun (i2.toLinear.toFun u) = u) →
          (∀ u, (A3Hom.comp pi1 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u) ∧
          (∀ u, (A3Hom.comp pi2 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u)) := by
  obtain ⟨g, hg1, hg2⟩ := hU.2 P (sumMap eta i1 i2) (sumMap_hom eta i1 i2 hU.1 hP.1)
  refine ⟨g, hg1, hg2, ?_, ?_⟩
  · intro tau ht1 ht2 u
    apply hg2 (A3Hom.comp tau g) _ u
    intro x
    show tau.toLinear.toFun (g.toLinear.toFun (eta.toFun x)) = _
    rw [hg1 x]
    show tau.toLinear.toFun (P.mod.add _ _) = _
    rw [tau.toLinear.map_add, ht1, ht2]
    exact P.mod.add_comm _ _
  · intro pi1 pi2 a1 a2 a3 a4
    obtain ⟨g0, _, hg02⟩ := hU.2 U eta hU.1
    constructor
    · intro u
      rw [hg02 (A3Hom.comp pi1 g) ?_ u, hg02 (A3Hom.id U) (fun _ => rfl) u]
      intro x
      show pi1.toLinear.toFun (g.toLinear.toFun (eta.toFun x)) = eta.toFun x
      rw [hg1 x]
      show pi1.toLinear.toFun (P.mod.add _ _) = _
      rw [pi1.toLinear.map_add, a1, a2]
      exact (U.mod.add_comm _ _).trans (U.mod.zero_add _)
    · intro u
      rw [hg02 (A3Hom.comp pi2 g) ?_ u, hg02 (A3Hom.id U) (fun _ => rfl) u]
      intro x
      show pi2.toLinear.toFun (g.toLinear.toFun (eta.toFun x)) = eta.toFun x
      rw [hg1 x]
      show pi2.toLinear.toFun (P.mod.add _ _) = _
      rw [pi2.toLinear.map_add, a3, a4]
      exact U.mod.zero_add _

theorem part3 {R : Type} (cR : CommRingData R)
      (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
      (P : A3Alg cR) (i1 i2 : A3Hom U P)
      (P3 : A3Alg cR) (j1 j2 j3 : A3Hom U P3)
      (Delta : A3Hom U P) (j12 j23 dLeft dRight : A3Hom P P3) :
      IsUniversalEnvelopingA3 L U eta →
      IsBoxProduct U U P i1 i2 →
      IsTripleBoxProduct U U U P3 j1 j2 j3 →
      (∀ x,
        Delta.toLinear.toFun (eta.toFun x) =
          P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) →
      (∀ u, j12.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u) →
      (∀ u, j12.toLinear.toFun (i2.toLinear.toFun u) = j2.toLinear.toFun u) →
      (∀ u, j23.toLinear.toFun (i1.toLinear.toFun u) = j2.toLinear.toFun u) →
      (∀ u, j23.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u) →
      (∀ u, dLeft.toLinear.toFun (i1.toLinear.toFun u) =
        (A3Hom.comp j12 Delta).toLinear.toFun u) →
      (∀ u, dLeft.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u) →
      (∀ u, dRight.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u) →
      (∀ u, dRight.toLinear.toFun (i2.toLinear.toFun u) =
        (A3Hom.comp j23 Delta).toLinear.toFun u) →
      ∀ u, (A3Hom.comp dLeft Delta).toLinear.toFun u =
           (A3Hom.comp dRight Delta).toLinear.toFun u := by
  intro hU _ _ hD h12a h12b h23a h23b hLa hLb hRa hRb u
  obtain ⟨g0, _, hg02⟩ :=
    hU.2 P3 (compL (A3Hom.comp dLeft Delta) eta) (compL_hom _ _ hU.1)
  rw [hg02 (A3Hom.comp dLeft Delta) (fun _ => rfl) u, hg02 (A3Hom.comp dRight Delta) ?_ u]
  intro x
  show dRight.toLinear.toFun (Delta.toLinear.toFun (eta.toFun x)) =
    dLeft.toLinear.toFun (Delta.toLinear.toFun (eta.toFun x))
  rw [hD x, dRight.toLinear.map_add, dLeft.toLinear.map_add, hRa, hRb, hLa, hLb]
  show P3.mod.add _ (j23.toLinear.toFun (Delta.toLinear.toFun _)) =
    P3.mod.add (j12.toLinear.toFun (Delta.toLinear.toFun _)) _
  rw [hD x, j23.toLinear.map_add, j12.toLinear.map_add, h12a, h12b, h23a, h23b]
  exact (P3.mod.add_assoc _ _ _).symm


abbrev c5Mod : RModule ringInt where
  Carrier := Fin 5 → Int
  zero := fun _ => 0
  add := (· + ·)
  neg := (- ·)
  smul := fun r v => r • v
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  smul_add := fun r x y => smul_add r x y
  add_smul := fun r s x => add_smul r s x
  mul_smul := fun r s x => mul_smul r s x
  one_smul := fun x => one_smul ℤ x

def t3 (u v w : Fin 5 → Int) : Fin 5 → Int :=
  ![0, 0, u 0 * v 0 * w 1, u 0 * v 1 * w 0, u 1 * v 0 * w 0]

abbrev c5Alg : A3Alg ringInt where
  mod := c5Mod
  mu2 := fun _ _ => fun _ => 0
  mu3 := t3
  mu2_add_left := by intros; funext i; simp
  mu2_add_right := by intros; funext i; simp
  mu2_smul_left := by intros; funext i; simp
  mu2_smul_right := by intros; funext i; simp
  mu3_add_1 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu3_add_2 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu3_add_3 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu3_smul_1 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu3_smul_2 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu3_smul_3 := by intros; funext i; fin_cases i <;> simp [t3] <;> ring
  mu2_assoc := fun _ _ _ => rfl
  stasheff4 := by intros; funext i; fin_cases i <;> simp [t3, RModule.sub, Matrix.vecHead, Matrix.vecTail]

def fA : A3Hom trivA3Z c5Alg where
  toLinear :=
    { toFun := fun n => ![n, 0, 0, 0, 0]
      map_add := by intros; funext i; fin_cases i <;> simp
      map_smul := by intros; funext i; fin_cases i <;> simp }
  map_mu2 := by intros; funext i; fin_cases i <;> simp [Pi.zero_apply]
  map_mu3 := by intros; funext i; fin_cases i <;> simp [t3]

def fB : A3Hom trivA3Z c5Alg where
  toLinear :=
    { toFun := fun n => ![0, n, 0, 0, 0]
      map_add := by intros; funext i; fin_cases i <;> simp
      map_smul := by intros; funext i; fin_cases i <;> simp }
  map_mu2 := by intros; funext i; fin_cases i <;> simp [Pi.zero_apply]
  map_mu3 := by intros; funext i; fin_cases i <;> simp [t3]

theorem mixAB : SatisfiesMixedRelations fA fB := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> funext i <;> fin_cases i <;>
    simp [symL2, symL3, RModule.sub, t3, fA, fB, Pi.zero_apply] <;> ring

theorem part4 : ∀ (P : A3Alg ringInt) (i1 i2 : A3Hom trivA3Z P),
      IsBoxProduct trivA3Z trivA3Z P i1 i2 →
      (∀ c1 c2 c3 c4 c5 : Int,
        P.mod.add
          (P.mod.add
            (P.mod.add
              (P.mod.add
                (P.mod.smul c1 (i1.toLinear.toFun 1))
                (P.mod.smul c2 (i2.toLinear.toFun 1)))
              (P.mod.smul c3 (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1))))
            (P.mod.smul c4 (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1))))
          (P.mod.smul c5 (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1)))
          = P.mod.zero →
        c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∧
      (¬ ∃ (emb : RLinearMap P.mod z4Mod),
        ∀ x y, emb.toFun x = emb.toFun y → x = y) := by
  intro P i1 i2 hP
  obtain ⟨h, ⟨hh1, hh2⟩, _⟩ := hP.2 c5Alg fA fB mixAB
  have hz := map_zero' P.mod c5Mod h.toLinear.toFun h.toLinear.map_add
  have indep : ∀ c1 c2 c3 c4 c5 : Int,
        P.mod.add
          (P.mod.add
            (P.mod.add
              (P.mod.add
                (P.mod.smul c1 (i1.toLinear.toFun 1))
                (P.mod.smul c2 (i2.toLinear.toFun 1)))
              (P.mod.smul c3 (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1))))
            (P.mod.smul c4 (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1))))
          (P.mod.smul c5 (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1)))
          = P.mod.zero →
        c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
    intro c1 c2 c3 c4 c5 hc
    have e := congrArg h.toLinear.toFun hc
    simp only [h.toLinear.map_add, h.toLinear.map_smul, h.map_mu3, hh1, hh2, hz] at e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    have e4 := congrFun e 4
    simp [fA, fB, t3] at e0 e1 e2 e3 e4
    exact ⟨e0, e1, e2, e3, e4⟩
  refine ⟨indep, ?_⟩
  rintro ⟨emb, hinj⟩
  have ez := map_zero' P.mod z4Mod emb.toFun emb.map_add
  let w : Fin 5 → ℤ × ℤ × ℤ × ℤ := ![emb.toFun (i1.toLinear.toFun 1), emb.toFun (i2.toLinear.toFun 1),
    emb.toFun (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1)),
    emb.toFun (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1)),
    emb.toFun (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1))]
  have hw : ¬ LinearIndependent ℤ w := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [Module.finrank_prod] at this
  rw [Fintype.not_linearIndependent_iff] at hw
  obtain ⟨c, hc, k, hk⟩ := hw
  have hz4add : ∀ u v : ℤ × ℤ × ℤ × ℤ, z4Mod.add u v = u + v := fun _ _ => rfl
  have hz4smul : ∀ (r : ℤ) (u : ℤ × ℤ × ℤ × ℤ), z4Mod.smul r u = r • u := fun _ _ => rfl
  have hz4zero : z4Mod.zero = 0 := rfl
  simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] at hc
  have key := indep (c 0) (c 1) (c 2) (c 3) (c 4) (hinj _ _ (by
    simp only [emb.map_add, emb.map_smul, ez]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hc ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩))
  obtain ⟨k0, k1, k2, k3, k4⟩ := key
  fin_cases k
  · exact hk k0
  · exact hk k1
  · exact hk k2
  · exact hk k3
  · exact hk k4

theorem binom_eq : ∀ n k, binom n k = (n.choose k : ℤ)
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]; push_cast; ring

theorem sumFin_eq : ∀ (n : Nat) (f : Nat → Int), sumFin n f = ∑ i ∈ Finset.range (n + 1), f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq n, Finset.sum_range_succ _ (n + 1)]

theorem part5 : ∀ (p q : Nat → Int),
      (∀ i j k,
        binom (i + j) i * polyDelta p (i + j) k =
        binom (j + k) j * polyDelta p i (j + k)) ∧
      (∀ i j, polyDelta p i j = polyDelta p j i) ∧
      (∀ i, polyDelta p i 0 = p i ∧ polyDelta p 0 i = p i ∧ polyCounit p = p 0) ∧
      (∀ i j, polyDelta (polyMul p q) i j =
        polyTensorMul (polyDelta p) (polyDelta q) i j) := by
  intro p q
  refine ⟨fun i j k => ?_, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · have hc : (i+j+k).choose (i+j) * (i+j).choose i = (i+j+k).choose i * (j+k).choose j := by
      have := Nat.choose_mul (n := i+j+k) (k := i+j) (s := i) (by omega)
      rwa [show i+j+k-i = j+k by omega, show i+j-i = j by omega] at this
    simp only [polyDelta, binom_eq]
    rw [show i + (j+k) = i+j+k by omega]
    have hc' := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hc'
    linear_combination p (i+j+k) * hc'
  · simp only [polyDelta, binom_eq]
    rw [Nat.add_comm j i, Nat.choose_symm_add]
  · simp [polyDelta, binom_eq, polyCounit]
  · simp only [polyDelta, polyMul, polyTensorMul, sumFin_eq, binom_eq]
    rw [Finset.mul_sum]
    have hv : ∀ k ∈ Finset.range (i+j+1), ((i+j).choose i : ℤ) * (p k * q (i+j-k)) =
        ∑ a ∈ Finset.range (i+1), (k.choose a : ℤ) * ((i+j-k).choose (i-a) : ℤ) *
          (p k * q (i+j-k)) := by
      intro k hk
      have hk' : k ≤ i + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have := Nat.add_choose_eq k (i+j-k) i
      rw [show k + (i+j-k) = i+j by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        at this
      rw [this, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros
      push_cast
      ring
    rw [Finset.sum_congr rfl hv, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show i + j + 1 = (a + (j+1)) + (i - a) by omega, Finset.sum_range_add,
      Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range a), Finset.sum_eq_zero (s := Finset.range (i - a)),
      zero_add, add_zero]
    · apply Finset.sum_congr rfl
      intro b hb
      have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [show i + j - (a + b) = i - a + (j - b) by omega]
      ring
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [Nat.choose_eq_zero_of_lt (n := i + j - (a + (j+1) + x)) (k := i - a) (by omega)]
      simp
    · intro x hx
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)]
      simp

end OMA.P_mo_313069

theorem OMA.solution : type_of% @OMA.S_mo_313069.main := by
  refine ⟨fun cR A => ⟨OMA.P_mo_313069.part1 cR A, fun B f => OMA.P_mo_313069.part1b A B f⟩,
    fun cR L U eta P i1 i2 hU hP => OMA.P_mo_313069.part2 cR L U eta P i1 i2 hU hP,
    fun cR => OMA.P_mo_313069.part3 cR, OMA.P_mo_313069.part4, OMA.P_mo_313069.part5⟩
