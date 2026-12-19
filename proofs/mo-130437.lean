import OMAStatements.S_mo_130437
import Mathlib

namespace H8P

inductive X : Type
  | a | q | c | r | t0 | b1 | t1 | b2 | t2
  | vq (n : ℕ) | vc (n : ℕ) | vr (n : ℕ)

open X

def cov : X → X → Prop
  | .c, .q => True
  | .c, .r => True
  | .b1, .t0 => True
  | .b1, .t1 => True
  | .b2, .t1 => True
  | .b2, .t2 => True
  | .vc n, .vq m => n = m
  | .vc n, .vr m => n = m
  | _, _ => False

def isT : X → Prop
  | .q | .r | .t0 | .t1 | .t2 | .vq _ | .vr _ => True
  | _ => False

def le (x y : X) : Prop := x = y ∨ x = X.a ∨ cov x y

def u : X → X
  | .a => .a
  | .q => .t0
  | .c => .b1
  | .r => .t1
  | .t0 => .q
  | .b1 => .c
  | .t1 => .c
  | .b2 => .c
  | .t2 => .r
  | .vq 0 => .t1
  | .vc 0 => .b2
  | .vr 0 => .t2
  | .vq (n+1) => .vq n
  | .vc (n+1) => .vc n
  | .vr (n+1) => .vr n

def f : X → X
  | .a => .c
  | .q => .r
  | .c => .r
  | .r => .r
  | .vq 0 => .q
  | .vc 0 => .q
  | .vr 0 => .q
  | _ => .c

theorem cov_isT (x y : X) (h : cov x y) : isT y := by
  cases x <;> cases y <;> simp_all [cov, isT]

theorem isT_not_cov (y z : X) (h : isT y) : ¬ cov y z := by
  cases y <;> cases z <;> simp_all [cov, isT]

theorem isT_ne_a (y : X) (h : isT y) : y ≠ X.a := by
  cases y <;> simp_all [isT]

theorem topc (x y : X) (hx : isT x) (h : le x y) : y = x := by
  rcases h with h | h | h
  · exact h.symm
  · exact absurd h (isT_ne_a x hx)
  · exact absurd h (isT_not_cov x y hx)

theorem le_tr (x y z : X) (h1 : le x y) (h2 : le y z) : le x z := by
  rcases h1 with h1 | h1 | h1
  · rw [h1]; exact h2
  · exact Or.inr (Or.inl h1)
  · have hy := cov_isT x y h1
    have := topc y z hy h2
    rw [this]; exact Or.inr (Or.inr h1)

def tX : TopologicalSpace X where
  IsOpen s := ∀ x y, le x y → x ∈ s → y ∈ s
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun s t hs ht x y h hx => ⟨hs x y h hx.1, ht x y h hx.2⟩
  isOpen_sUnion := fun S hS x y h hx => by
    obtain ⟨t, ht, hxt⟩ := hx
    exact ⟨t, ht, hS t ht x y h hxt⟩

theorem cont_of_mono (g : X → X) (hg : ∀ x y, le x y → le (g x) (g y)) :
    @Continuous X X tX tX g := by
  refine @Continuous.mk X X tX tX g ?_
  intro s hs x y h hx
  exact hs _ _ (hg x y h) hx

theorem mono_of_cont (g : X → X) (hg : @Continuous X X tX tX g) (x y : X) (h : le x y) :
    le (g x) (g y) := by
  have ho : @IsOpen X tX {z | le (g x) z} := fun z w hzw hz => le_tr _ _ _ hz hzw
  have h2 := @Continuous.isOpen_preimage X X tX tX g hg _ ho
  exact h2 x y h (Or.inl rfl)

theorem u_mono (x y : X) (h : le x y) : le (u x) (u y) := by
  rcases h with h | h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr (Or.inl rfl)
  · cases x <;> cases y <;> simp [cov] at h <;>
      first
        | (simp [u, le, cov]; done)
        | (subst h; rename_i n; cases n <;> simp [u, le, cov])

theorem f_mono (x y : X) (h : le x y) : le (f x) (f y) := by
  rcases h with h | h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; cases y <;> try (simp [f, le, cov]; done)
    all_goals (rename_i n; cases n <;> simp [f, le, cov])
  · cases x <;> cases y <;> simp [cov] at h <;>
      first
        | (simp [f, le, cov]; done)
        | (subst h; rename_i n; cases n <;> simp [f, le, cov])

theorem f_avoid (p : X) : f p ≠ u (u p) := by
  cases p <;> try (simp [f, u]; done)
  all_goals (rename_i n; rcases n with _ | _ | n <;> simp [f, u])

theorem up_c (y : X) (h : le X.c y) : y = X.c ∨ y = X.q ∨ y = X.r := by
  cases y <;> simp_all [le, cov]

theorem up_b1 (y : X) (h : le X.b1 y) : y = X.b1 ∨ y = X.t0 ∨ y = X.t1 := by
  cases y <;> simp_all [le, cov]

theorem up_b2 (y : X) (h : le X.b2 y) : y = X.b2 ∨ y = X.t1 ∨ y = X.t2 := by
  cases y <;> simp_all [le, cov]

theorem up_vc (n : ℕ) (y : X) (h : le (X.vc n) y) :
    y = X.vc n ∨ y = X.vq n ∨ y = X.vr n := by
  cases y <;> simp_all [le, cov]

theorem caseV (bot T1 T2 : X) (up : ∀ y, le bot y → y = bot ∨ y = T1 ∨ y = T2)
    (hT1 : isT T1) (hT2 : isT T2) (y0 y1 y2 : X) (h1 : le bot y1)
    (m1 : le y1 y0) (m2 : le y1 y2) (n0 : y0 ≠ T1) (n1 : y1 ≠ bot) (n2 : y2 ≠ T2) : False := by
  rcases up y1 h1 with e | e | e
  · exact n1 e
  · rw [e] at m1; exact n0 (topc _ _ hT1 m1)
  · rw [e] at m2; exact n2 (topc _ _ hT2 m2)

theorem caseC (y0 y1 y2 y3 y4 : X) (h1 : le X.c y1) (h3 : le X.c y3)
    (m1 : le y1 y0) (m2 : le y1 y2) (m3 : le y3 y2) (m4 : le y3 y4)
    (n0 : y0 ≠ X.q) (n1 : y1 ≠ X.c) (n3 : y3 ≠ X.c) (n4 : y4 ≠ X.r) : False := by
  rcases up_c y1 h1 with e | e | e
  · exact n1 e
  · rw [e] at m1; exact n0 (topc X.q _ trivial m1)
  · rw [e] at m2
    have e2 : y2 = X.r := topc X.r _ trivial m2
    rcases up_c y3 h3 with e3 | e3 | e3
    · exact n3 e3
    · rw [e3, e2] at m3
      have := topc X.q X.r trivial m3
      cases this
    · rw [e3] at m4; exact n4 (topc X.r _ trivial m4)

theorem univ_u (g : X → X) (hg : @Continuous X X tX tX g) : ∃ p, g p = u p := by
  by_contra hne
  have hn : ∀ p, g p ≠ u p := fun p hp => hne ⟨p, hp⟩
  have m := mono_of_cont g hg
  have hb : ∀ y, le (g X.a) (g y) := fun y => m X.a y (Or.inr (Or.inl rfl))
  rcases hx : g X.a with _ | _ | _ | _ | _ | _ | _ | _ | _ | n | n | n <;> rw [hx] at hb
  · exact hn X.a hx
  · exact hn X.t0 (topc X.q _ trivial (hb _))
  · exact caseC (g X.t0) (g X.b1) (g X.t1) (g X.b2) (g X.t2) (hb _) (hb _)
      (m _ _ (Or.inr (Or.inr trivial))) (m _ _ (Or.inr (Or.inr trivial)))
      (m _ _ (Or.inr (Or.inr trivial))) (m _ _ (Or.inr (Or.inr trivial)))
      (hn _) (hn _) (hn _) (hn _)
  · exact hn X.t2 (topc X.r _ trivial (hb _))
  · exact hn X.q (topc X.t0 _ trivial (hb _))
  · exact caseV X.b1 X.t0 X.t1 up_b1 trivial trivial (g X.q) (g X.c) (g X.r) (hb _)
      (m _ _ (Or.inr (Or.inr trivial))) (m _ _ (Or.inr (Or.inr trivial)))
      (hn _) (hn _) (hn _)
  · exact hn X.r (topc X.t1 _ trivial (hb _))
  · exact caseV X.b2 X.t1 X.t2 up_b2 trivial trivial (g (X.vq 0)) (g (X.vc 0)) (g (X.vr 0)) (hb _)
      (m _ _ (Or.inr (Or.inr rfl))) (m _ _ (Or.inr (Or.inr rfl)))
      (hn _) (hn _) (hn _)
  · exact hn (X.vr 0) (topc X.t2 _ trivial (hb _))
  · exact hn (X.vq (n+1)) (topc (X.vq n) _ trivial (hb _))
  · exact caseV (X.vc n) (X.vq n) (X.vr n) (up_vc n) trivial trivial
      (g (X.vq (n+1))) (g (X.vc (n+1))) (g (X.vr (n+1))) (hb _)
      (m _ _ (Or.inr (Or.inr rfl))) (m _ _ (Or.inr (Or.inr rfl)))
      (hn _) (hn _) (hn _)
  · exact hn (X.vr (n+1)) (topc (X.vr n) _ trivial (hb _))

end H8P

theorem OMA.solution : type_of% @OMA.S_mo_130437.main := by
  refine ⟨H8P.X, H8P.tX, H8P.u, ⟨H8P.cont_of_mono H8P.u H8P.u_mono, H8P.univ_u⟩, ?_⟩
  intro h
  obtain ⟨p, hp⟩ := h.2 H8P.f (H8P.cont_of_mono H8P.f H8P.f_mono)
  exact H8P.f_avoid p hp
