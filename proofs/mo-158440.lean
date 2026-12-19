import OMAStatements.S_mo_158440
import Mathlib.Tactic

open OMA.S_mo_158440
namespace OMA.P_mo_158440

lemma neg_eq (G : AbGroup) {a b : G.A} (h : G.add a b = G.zero) : b = G.neg a := by
  have hh := congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at hh

lemma negneg (G : AbGroup) (a : G.A) : G.neg (G.neg a) = a :=
  (neg_eq G (G.add_left_neg a)).symm

lemma negadd (G : AbGroup) (a b : G.A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply neg_eq G
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
    G.add_assoc (G.neg a), G.add_comm b (G.neg b), G.add_left_neg,
    G.add_zero, G.add_comm a (G.neg a), G.add_left_neg]

lemma addneg {G H : AbGroup} (f : G.A → H.A)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.A) :
    f (G.neg a) = H.neg (f a) := by
  have h := hf G.zero G.zero
  rw [G.zero_add] at h
  have hh := congrArg (H.add (H.neg (f G.zero))) h
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at hh
  apply neg_eq H
  rw [← hf, G.add_comm, G.add_left_neg, ← hh]

lemma pa (a b : Int) : parity (a + b) = Bool.xor (parity a) (parity b) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold parity
  rw [Int.add_emod]
  rcases ha with h|h <;> rcases hb with k|k <;> simp [h,k,Bool.xor]

lemma pm (a b : Int) : parity (a * b) = (parity a && parity b) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold parity
  rw [Int.mul_emod]
  rcases ha with h|h <;> rcases hb with k|k <;> simp [h,k]

lemma pn (n : Int) : parity (n + 1) = !(parity n) := by
  rw [pa]
  cases parity n <;> rfl

abbrev ZG : AbGroup where
  A := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := by intros; omega
  zero_add := by intros; omega
  add_zero := by intros; omega
  add_left_neg := by intros; omega
  add_comm := by intros; omega

abbrev PG : AbGroup where
  A := Int × Int
  zero := (0,0)
  add x y := (x.1+y.1,x.2+y.2)
  neg x := (-x.1,-x.2)
  add_assoc := by intros; ext <;> omega
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_left_neg := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp [Int.add_comm]

abbrev PC : Cochain where
  G := PG
  d _ x := (0,x.1)
  d_add := by intros; rfl
  d_sq := by intros; rfl

abbrev ZA : DGAlg where
  G := ZG
  d _ _ := 0
  d_add := by intros; rfl
  d_sq := by intros; rfl
  one := 1
  mul := (· * ·)
  mul_assoc := by intros; apply Int.mul_assoc
  one_mul := by intros; apply Int.one_mul
  mul_one := by intros; apply Int.mul_one
  mul_add_left := by intros; apply Int.add_mul
  mul_add_right := by intros; apply Int.mul_add
  d_mul := by intro n p a b; cases parity n <;> simp [ZG,sact]

abbrev PM : RightDGMod ZA PC where
  act x a := (x.1*a,x.2*a)
  act_one := by intros; ext <;> simp [PC,PG,ZA,ZG]
  act_mul := by intros; ext <;> simp [PC,PG,ZA,ZG,Int.mul_assoc]
  act_add_left := by intros; ext <;> simp [PC,PG,ZA,ZG,Int.add_mul]
  act_add_right := by intros; ext <;> simp [PC,PG,ZA,ZG,Int.mul_add]
  d_act := by intro m n x a; cases parity m <;> simp [PC,PG,ZA,ZG,sact]

abbrev PF : HomMap PC PC 1 where
  fn _ x := x
  map_add := by intros; rfl

end OMA.P_mo_158440
open OMA.P_mo_158440

theorem OMA.solution : type_of% @OMA.S_mo_158440.main := by
  have h1 : ∀ (C D E : Cochain) (n p : Int) (g : HomMap D E p) (f : HomMap C D n) (m : Int) (x : C.G.A),
      (phiOP (compHom g f)).fn m x = (compHom (phiOP g) (phiOP f)).fn m x := by
    intro C D E n p g f m x
    simp only [phiOP, compHom, pa]
    rw [show m + 1 + n = m + n + 1 by omega]
    cases parity p <;> cases parity n <;> simp [sact, Bool.xor, addneg _ (g.map_add _), negneg] <;> rfl
  have h2 : ∀ (C D : Cochain) (n : Int) (f : HomMap C D n) (m : Int) (x : C.G.A),
      dHomFn (phiOP f) m x = sact D.G (parity (n + 1)) (dHomFn f (m + 1) x) := by
    intro C D n f m x
    simp only [dHomFn, phiOP, shiftC, AbGroup.sub, pn]
    rw [show m + n + 1 = m + 1 + n by omega]
    cases parity n <;> simp [sact, addneg _ (f.map_add _), addneg _ (D.d_add _), negadd, negneg]
  refine ⟨?_, h1, h2, ?_, ?_, ?_, ?_, ⟨ZA, PC, PM, 0, (1,0), by decide⟩⟩
  · intros; rfl
  · intro A C M
    have hn : ∀ a x, M.act (C.G.neg x) a = C.G.neg (M.act x a) :=
      fun a x => addneg (fun y => M.act y a) (fun y z => M.act_add_left y z a) x
    let M1 : RightDGMod A (shiftC C) := {
      act := M.act, act_one := M.act_one, act_mul := M.act_mul
      act_add_left := M.act_add_left, act_add_right := M.act_add_right
      d_act := by
        intro m n x a
        change C.G.A at x
        simp only [shiftC]
        rw [show m + n + 1 = m + 1 + n by omega, M.d_act, negadd, hn, pn]
        cases parity m <;> simp [sact, negneg] }
    refine ⟨M1, fun _ _ => rfl, ?_, ?_⟩
    · intro n a m x
      simp only [toDGFunctorFn, M1, shiftC, pm, pn]
      cases parity m <;> cases parity n <;> simp [sact,negneg]
    · intro n p a b m x
      simp only [toDGFunctorFn, pm, pa]
      cases parity m <;> cases parity n <;> cases parity p <;>
        simp [sact,Bool.xor,hn,negneg,M.act_mul]
  · intro C D n f m x
    simp only [dHomFn, phiNaive, shiftC, AbGroup.sub]
    rw [show m+n+1 = m+1+n by omega]
    cases parity n <;> simp [sact,addneg _ (f.map_add _),negadd,negneg]
  · intro C D E n p g f m x
    simp only [psiPaperFn, compHom, pm, pa]
    rw [show m+n+1 = m+1+n by omega]
    cases parity m <;> cases parity n <;> cases parity p <;>
      simp [sact,Bool.xor,addneg _ (g.map_add _),negneg]
  · exact ⟨PC, PF, 0, (1,0), by change ((0,-2) : Int × Int) ≠ (0,2); decide, by decide, h2 PC PC 1 PF 0 (1,0), h1 PC PC PC 1 1 PF PF 0 (1,0)⟩
