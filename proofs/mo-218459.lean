import OMAStatements.S_mo_218459
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Int.Defs

open OMA.S_mo_218459

namespace OMA.P_mo_218459

variable {G H : Type} (A : AbGroup G) {B : AbGroup H}

theorem add_zero (x : G) : A.add x A.zero = x := by
  rw [A.add_comm x, A.zero_add]

theorem add_sub_cancel (x y : G) : A.add (A.sub x y) y = x := by
  rw [AbGroup.sub, A.add_assoc, A.add_left_neg, add_zero]

theorem sub_self (x : G) : A.sub x x = A.zero := by
  rw [AbGroup.sub, A.add_comm x, A.add_left_neg]

theorem sub_eq_zero {x y : G} (h : A.sub x y = A.zero) : x = y := by
  have e := add_sub_cancel A x y
  rw [h, A.zero_add] at e
  exact e.symm

theorem map_zero (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have e := f.map_add A.zero A.zero
  rw [A.zero_add] at e
  have h := congrArg (B.add (B.neg (f.toFun A.zero))) e
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h
  exact h.symm

theorem map_neg (f : AbHom A B) (x : G) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have e := f.map_add (A.neg x) x
  rw [A.add_left_neg, map_zero] at e
  calc
    f.toFun (A.neg x) = B.add (f.toFun (A.neg x)) B.zero := (add_zero B _).symm
    _ = B.add (f.toFun (A.neg x)) (B.add (f.toFun x) (B.neg (f.toFun x))) := by
      rw [B.add_comm (f.toFun x), B.add_left_neg]
    _ = B.neg (f.toFun x) := by rw [← B.add_assoc, ← e, B.zero_add]

theorem map_sub (f : AbHom A B) (x y : G) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  rw [AbGroup.sub, f.map_add, map_neg, AbGroup.sub]


theorem filtered {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
    (P : MerkurjevFiltration M D F) (n : Nat) :
    (∀ x, (P.Mfilt n).mem x → (P.boundary.toFun x = D.zero ↔ (P.Mfilt 0).mem x)) ∧
    (∀ y, (P.Dfilt n).mem y →
      (P.norm.toFun y = F.zero ↔ ∃ x, (P.Mfilt n).mem x ∧ P.boundary.toFun x = y)) := by
  induction n with
  | zero =>
    refine ⟨fun x hx => ⟨fun _ => hx, P.boundary_zero_M0 x⟩, ?_⟩
    intro y hy
    refine ⟨fun h => ⟨M.zero, (P.Mfilt 0).zero_mem, ?_⟩, ?_⟩
    · rw [map_zero, P.D0_exact y hy h]
    · rintro ⟨x, _, rfl⟩
      exact P.weil_recip x
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      refine ⟨fun h => ?_, P.boundary_zero_M0 x⟩
      apply (ih.1 x (P.prop46_4_inj n x hx (h.symm ▸ (P.Dfilt n).zero_mem))).mp h
    · intro y hy
      constructor
      · intro h
        obtain ⟨x, hx, hr⟩ := P.prop46_4_surj n y hy
        obtain ⟨z, hz, he⟩ := (ih.2 _ hr).mp (by
          rw [map_sub, h, P.weil_recip, sub_self])
        refine ⟨M.add z x, (P.Mfilt (n + 1)).add_mem (P.M_mono n z hz) hx, ?_⟩
        rw [P.boundary.map_add, he, add_sub_cancel]
      · rintro ⟨x, _, rfl⟩
        exact P.weil_recip x

def fromAddCommGroup (T : Type) [AddCommGroup T] : AbGroup T where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_left_neg := neg_add_cancel
  add_comm := _root_.add_comm

end OMA.P_mo_218459

open OMA.P_mo_218459

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  refine ⟨?_, filtered, ?_, ?_⟩
  · intro At' At At'' Bt' Bt Bt'' Ct A' A A'' B' B B'' C E
    have lift (hs : ∀ z, ∃ w, E.dGrad.toFun w = z) (y : Bt) :
        ∃ x : At, ∃ y' : Bt', E.bot.incl.toFun y' = B.sub y (E.dCurr.toFun x) := by
      obtain ⟨w, hw⟩ := hs (E.bot.proj.toFun y)
      obtain ⟨x, hx⟩ := E.top.proj_surj w
      refine ⟨x, (E.bot.exact_mid _).mp ?_⟩
      rw [map_sub, E.comm_right, hx, hw, sub_self]
    have pull (hi : ∀ w₁ w₂, E.dGrad.toFun w₁ = E.dGrad.toFun w₂ → w₁ = w₂)
        (x : At) (h : E.bot.proj.toFun (E.dCurr.toFun x) = B''.zero) :
        ∃ z, E.top.incl.toFun z = x := by
      apply (E.top.exact_mid x).mp
      apply hi
      rw [← E.comm_right, h, map_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp hs y
      constructor
      · intro hy
        obtain ⟨x, y', hy'⟩ := lift hs y
        obtain ⟨z, hz⟩ := (hp y').mp (by
          change E.norm.toFun (E.bot.incl.toFun y') = C.zero
          rw [hy', map_sub, hy, E.weil_recip, sub_self])
        refine ⟨A.add (E.top.incl.toFun z) x, ?_⟩
        rw [E.dCurr.map_add, E.comm_left, hz, hy', add_sub_cancel]
      · rintro ⟨x, rfl⟩
        exact E.weil_recip x
    · intro hp hi x y h
      have hsub : E.dCurr.toFun (A.sub x y) = B.zero := by rw [map_sub, h, sub_self]
      obtain ⟨z, hz⟩ := pull hi (A.sub x y) (by rw [hsub, map_zero])
      have he := E.comm_left z
      rw [hz, hsub, ← map_zero B' E.bot.incl] at he
      have hd := E.bot.incl_inj _ _ he.symm
      rw [← map_zero A' E.dPrev] at hd
      rw [hp _ _ hd, map_zero] at hz
      exact sub_eq_zero A hz.symm
    · intro hs y
      obtain ⟨x, y', hy'⟩ := lift hs y
      refine ⟨y', x, ?_⟩
      rw [← add_sub_cancel B y (E.dCurr.toFun x), ← hy', AbGroup.sub,
        B.add_comm (E.bot.incl.toFun y') (E.dCurr.toFun x), B.add_assoc, ← AbGroup.sub,
        sub_self, add_zero]
    · intro hi y'
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨z, hz⟩ := pull hi x (hx ▸ (E.bot.exact_mid _).mpr ⟨y', rfl⟩)
        refine ⟨z, E.bot.incl_inj _ _ ?_⟩
        rw [← E.comm_left, hz, hx]
      · rintro ⟨z, rfl⟩
        exact ⟨E.top.incl.toFun z, E.comm_left z⟩
  · intro Mt Dt Ft M D F P hM hD
    constructor
    · intro x
      obtain ⟨n, hn⟩ := hM x
      exact (filtered P n).1 x hn
    · intro y
      obtain ⟨n, hn⟩ := hD y
      exact ⟨fun h => let ⟨x, _, hx⟩ := ((filtered P n).2 y hn).mp h; ⟨x, hx⟩,
        fun ⟨x, hx⟩ => hx ▸ P.weil_recip x⟩
  · let G := fromAddCommGroup (Int × (Nat → Int))
    let F := fromAddCommGroup Int
    let Q : MerkurjevFiltration G G F :=
      { Mfilt := fun _ => ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
        Dfilt := fun _ => ⟨fun y => y = G.zero, rfl, by rintro _ _ rfl rfl; rfl,
          by rintro _ rfl; rfl⟩
        M_mono := fun _ _ _ => trivial
        D_mono := fun _ _ h => h
        boundary := ⟨fun _ => G.zero, fun _ _ => rfl⟩
        norm := ⟨Prod.fst, fun _ _ => rfl⟩
        boundary_preserves := fun _ _ _ => rfl
        boundary_zero_M0 := fun _ _ => rfl
        weil_recip := fun _ => rfl
        D0_exact := fun _ h _ => h
        prop46_4_inj := fun _ _ _ _ => trivial
        prop46_4_surj := by rintro _ _ rfl; exact ⟨G.zero, trivial, rfl⟩ }
    exact ⟨G, G, F, Q, ⟨(1, fun _ => 0), by decide⟩,
      ⟨(1, fun _ => 0), trivial, fun h => (by decide : (1 : Int) ≠ 0) (congrArg Prod.fst h)⟩⟩
