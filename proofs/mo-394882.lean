import OMAStatements.S_mo_394882
import Mathlib

namespace OMA.MO394882

open OMA.S_mo_394882

open OMA.S_mo_394882

theorem main' : 
    (∀ a b x y : Int,
        hilbBiPoly (chLine (a, b)) x y = (a + x + 1) * (b + y + 1) ∧
        hilbBiPoly (chIdealCurve (a, b)) x y = b * x + a * y + (a + b - a * b) ∧
        1 - hrrChi (chIdealCurve (a, b)) = (a - 1) * (b - 1) ∧
        interQ (a, b) (1, 0) = b ∧
        interQ (a, b) (0, 1) = a) ∧
    (∀ (r c20 c21 : Int) (c10 c11 : PicQ),
        let uF := chSub (chBundle r c10 c20) (chBundle r c11 c21)
        let CF := picSub c10 c11
        (∀ x y : Int, hilbBiPoly uF x y = CF.2 * x + CF.1 * y + hrrChi uF) ∧
        (∀ m n t : Int, (∀ x y : Int, hilbBiPoly uF x y = m * x + n * y + t) →
          CF = (n, m) ∧ hrrChi uF = t) ∧
        CF.2 = hilbBiPoly uF 1 0 - hilbBiPoly uF 0 0 ∧
        CF.1 = hilbBiPoly uF 0 1 - hilbBiPoly uF 0 0) ∧
    (∀ (cy : List (Nat × PicQ)) (len : Int),
        let u := chAdd (chCycle cy) (chZeroDim len)
        let D := cycleClass cy
        u.rk = 0 ∧
        u.c1 = D ∧
        (∀ x y : Int, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u) ∧
        (∀ m n t : Int, (∀ x y : Int, hilbBiPoly u x y = m * x + n * y + t) →
          D = (n, m) ∧
          ((∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) → 0 ≤ n ∧ 0 ≤ m))) ∧
    ((∀ u v : ChQ, chMul u v = chMul v u) ∧
     (∀ u v w : ChQ, chMul (chMul u v) w = chMul u (chMul v w)) ∧
     (∀ u : ChQ, chMul u (chLine (0, 0)) = u) ∧
     (∀ D E : PicQ, chMul (chLine D) (chLine E) = chLine (picAdd D E)) ∧
     (∀ (u : ChQ) (x1 y1 x2 y2 : Int),
        hilbBiPoly (chMul u (chLine (x1, y1))) x2 y2 = hilbBiPoly u (x1 + x2) (y1 + y2)) ∧
     (∀ D E : PicQ, interQ D E = interQ E D) ∧
     (∀ D : PicQ, interQ D D = 2 * (D.1 * D.2)) ∧
     (∀ D : PicQ, (∀ E : PicQ, interQ D E = 0) → D = (0, 0)) ∧
     (∀ D : PicQ, 2 * hilbBiPoly (chLine D) 0 0 = 2 + interQ D (picSub D canonicalQ)))
    := by
  have T2 : ∀ (a b a' b' : Int), a = a' → b = b' → ((a, b) : Int × Int) = (a', b') := by
    intro a b a' b' h1 h2
    rw [h1, h2]
  have EXT : ∀ u v : OMA.S_mo_394882.ChQ, u.rk = v.rk → u.c1.1 = v.c1.1 → u.c1.2 = v.c1.2 →
      u.ch2 = v.ch2 → u = v := by
    rintro ⟨a, ⟨b, c⟩, d⟩ ⟨a', ⟨b', c'⟩, d'⟩ h1 h2 h3 h4
    have e1 : a = a' := h1
    have e2 : b = b' := h2
    have e3 : c = c' := h3
    have e4 : d = d' := h4
    rw [e1, e2, e3, e4]
  have H : ∀ (r p q s x y : Int), OMA.S_mo_394882.hilbBiPoly ⟨r, (p, q), s⟩ x y
      = r * (x + 1) * (y + 1) + p * (y + 1) + q * (x + 1) + s := by
    intro r p q s x y
    show (r * 1) * 1 + ((r * x + 1 * p) * 1 + (r * y + 1 * q) * 1)
        + 1 * (r * (x * y) + (p * y + q * x) + 1 * s) = _
    ring
  have HC : ∀ (r p q s : Int), OMA.S_mo_394882.hrrChi ⟨r, (p, q), s⟩ = r + p + q + s := by
    intro r p q s
    show r * 1 + (p * 1 + q * 1) + 1 * s = _
    ring
  have G : ∀ u : OMA.S_mo_394882.ChQ, u.rk = 0 → ∀ x y : Int,
      OMA.S_mo_394882.hilbBiPoly u x y = u.c1.2 * x + u.c1.1 * y + OMA.S_mo_394882.hrrChi u := by
    rintro ⟨r, ⟨p, q⟩, s⟩ h x y
    have h' : r = 0 := h
    show OMA.S_mo_394882.hilbBiPoly ⟨r, (p, q), s⟩ x y = q * x + p * y + OMA.S_mo_394882.hrrChi ⟨r, (p, q), s⟩
    rw [H, HC, h']
    ring
  have CY : ∀ cy : List (Nat × OMA.S_mo_394882.PicQ),
      (OMA.S_mo_394882.chCycle cy).rk = 0 ∧ (OMA.S_mo_394882.chCycle cy).c1 = OMA.S_mo_394882.cycleClass cy := by
    intro cy
    induction cy with
    | nil => exact ⟨rfl, rfl⟩
    | cons hd tl ih =>
      obtain ⟨r, E⟩ := hd
      constructor
      · show (r : Int) * (1 - 1) + (OMA.S_mo_394882.chCycle tl).rk = 0
        rw [ih.1]
        ring
      · show ((((r : Int) * (0 - (0 - E.1)) + (OMA.S_mo_394882.chCycle tl).c1.1,
            (r : Int) * (0 - (0 - E.2)) + (OMA.S_mo_394882.chCycle tl).c1.2)) : Int × Int)
            = ((r : Int) * E.1 + (OMA.S_mo_394882.cycleClass tl).1, (r : Int) * E.2 + (OMA.S_mo_394882.cycleClass tl).2)
        rw [ih.2]
        exact T2 _ _ _ _ (by ring) (by ring)
  have POS : ∀ cy : List (Nat × OMA.S_mo_394882.PicQ), (∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
      0 ≤ (OMA.S_mo_394882.cycleClass cy).1 ∧ 0 ≤ (OMA.S_mo_394882.cycleClass cy).2 := by
    intro cy
    induction cy with
    | nil =>
      intro _
      exact ⟨le_refl _, le_refl _⟩
    | cons hd tl ih =>
      intro h
      obtain ⟨r, E⟩ := hd
      have h1 : 0 ≤ E.1 ∧ 0 ≤ E.2 := h (r, E) (List.mem_cons.mpr (Or.inl rfl))
      have h2 := ih (fun p hp => h p (List.mem_cons.mpr (Or.inr hp)))
      have hr : (0 : Int) ≤ (r : Int) := by omega
      constructor
      · show 0 ≤ (r : Int) * E.1 + (OMA.S_mo_394882.cycleClass tl).1
        have h3 := mul_nonneg hr h1.1
        linarith [h2.1]
      · show 0 ≤ (r : Int) * E.2 + (OMA.S_mo_394882.cycleClass tl).2
        have h3 := mul_nonneg hr h1.2
        linarith [h2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show OMA.S_mo_394882.hilbBiPoly ⟨1, (a, b), a * b⟩ x y = (a + x + 1) * (b + y + 1)
      rw [H]
      ring
    · show OMA.S_mo_394882.hilbBiPoly ⟨1 - 1, (0 - (0 - a), 0 - (0 - b)), 0 * 0 - (0 - a) * (0 - b)⟩ x y
          = b * x + a * y + (a + b - a * b)
      rw [H]
      ring
    · show 1 - OMA.S_mo_394882.hrrChi ⟨1 - 1, (0 - (0 - a), 0 - (0 - b)), 0 * 0 - (0 - a) * (0 - b)⟩
          = (a - 1) * (b - 1)
      rw [HC]
      ring
    · show a * 0 + b * 1 = b
      ring
    · show a * 1 + b * 0 = a
      ring
  · intro r _ _ _ _ uF CF
    have hU : ∀ x y : Int, OMA.S_mo_394882.hilbBiPoly uF x y = CF.2 * x + CF.1 * y + OMA.S_mo_394882.hrrChi uF :=
      fun x y => G uF (sub_self r) x y
    refine ⟨hU, ?_, ?_, ?_⟩
    · intro m n t h
      have a1 : CF.1 = n := by linarith [h 0 0, h 1 0, h 0 1, hU 0 0, hU 1 0, hU 0 1]
      have a2 : CF.2 = m := by linarith [h 0 0, h 1 0, h 0 1, hU 0 0, hU 1 0, hU 0 1]
      have a3 : OMA.S_mo_394882.hrrChi uF = t := by linarith [h 0 0, hU 0 0]
      exact ⟨Prod.ext a1 a2, a3⟩
    · linarith [hU 1 0, hU 0 0]
    · linarith [hU 0 1, hU 0 0]
  · intro cy _ u D
    have hrk : u.rk = 0 := by
      show (OMA.S_mo_394882.chCycle cy).rk + 0 = 0
      linarith [(CY cy).1]
    have hc1 : u.c1 = D := by
      show (((OMA.S_mo_394882.chCycle cy).c1.1 + 0, (OMA.S_mo_394882.chCycle cy).c1.2 + 0) : Int × Int)
          = OMA.S_mo_394882.cycleClass cy
      rw [(CY cy).2]
      exact Prod.ext (add_zero _) (add_zero _)
    have hU : ∀ x y : Int, OMA.S_mo_394882.hilbBiPoly u x y = D.2 * x + D.1 * y + OMA.S_mo_394882.hrrChi u := by
      intro x y
      have g := G u hrk x y
      rw [hc1] at g
      exact g
    refine ⟨hrk, hc1, hU, ?_⟩
    intro m n t h
    have a1 : D.1 = n := by linarith [h 0 0, h 1 0, h 0 1, hU 0 0, hU 1 0, hU 0 1]
    have a2 : D.2 = m := by linarith [h 0 0, h 1 0, h 0 1, hU 0 0, hU 1 0, hU 0 1]
    refine ⟨Prod.ext a1 a2, ?_⟩
    intro hp
    have q : 0 ≤ D.1 ∧ 0 ≤ D.2 := POS cy hp
    constructor
    · linarith [q.1]
    · linarith [q.2]
  · rintro ⟨r1, ⟨p1, q1⟩, s1⟩ ⟨r2, ⟨p2, q2⟩, s2⟩
    apply EXT
    · show (r1 * r2) = (r2 * r1)
      ring
    · show (r1 * p2 + r2 * p1) = (r2 * p1 + r1 * p2)
      ring
    · show (r1 * q2 + r2 * q1) = (r2 * q1 + r1 * q2)
      ring
    · show (r1 * s2 + (p1 * q2 + q1 * p2) + r2 * s1) = (r2 * s1 + (p2 * q1 + q2 * p1) + r1 * s2)
      ring
  · rintro ⟨r1, ⟨p1, q1⟩, s1⟩ ⟨r2, ⟨p2, q2⟩, s2⟩ ⟨r3, ⟨p3, q3⟩, s3⟩
    apply EXT
    · show ((r1 * r2) * r3) = (r1 * (r2 * r3))
      ring
    · show ((r1 * r2) * p3 + r3 * (r1 * p2 + r2 * p1)) = (r1 * (r2 * p3 + r3 * p2) + (r2 * r3) * p1)
      ring
    · show ((r1 * r2) * q3 + r3 * (r1 * q2 + r2 * q1)) = (r1 * (r2 * q3 + r3 * q2) + (r2 * r3) * q1)
      ring
    · show ((r1 * r2) * s3 + ((r1 * p2 + r2 * p1) * q3 + (r1 * q2 + r2 * q1) * p3) + r3 * (r1 * s2 + (p1 * q2 + q1 * p2) + r2 * s1)) = (r1 * (r2 * s3 + (p2 * q3 + q2 * p3) + r3 * s2) + (p1 * (r2 * q3 + r3 * q2) + q1 * (r2 * p3 + r3 * p2)) + (r2 * r3) * s1)
      ring
  · rintro ⟨r1, ⟨p1, q1⟩, s1⟩
    apply EXT
    · show (r1 * 1) = r1
      ring
    · show (r1 * 0 + 1 * p1) = p1
      ring
    · show (r1 * 0 + 1 * q1) = q1
      ring
    · show (r1 * (0 * 0) + (p1 * 0 + q1 * 0) + 1 * s1) = s1
      ring
  · rintro ⟨a, b⟩ ⟨c, d⟩
    apply EXT
    · show (1 * 1) = 1
      ring
    · show (1 * c + 1 * a) = (a + c)
      ring
    · show (1 * d + 1 * b) = (b + d)
      ring
    · show (1 * (c * d) + (a * d + b * c) + 1 * (a * b)) = ((a + c) * (b + d))
      ring
  · rintro ⟨r, ⟨p, q⟩, s⟩ x1 y1 x2 y2
    show OMA.S_mo_394882.hilbBiPoly ⟨r * 1, (r * x1 + 1 * p, r * y1 + 1 * q),
        r * (x1 * y1) + (p * y1 + q * x1) + 1 * s⟩ x2 y2
        = OMA.S_mo_394882.hilbBiPoly ⟨r, (p, q), s⟩ (x1 + x2) (y1 + y2)
    rw [H, H]
    ring
  · rintro ⟨a, b⟩ ⟨c, d⟩
    show a * d + b * c = c * b + d * a
    ring
  · rintro ⟨a, b⟩
    show a * b + b * a = 2 * (a * b)
    ring
  · rintro ⟨a, b⟩ h
    have h1 : a * 0 + b * 1 = 0 := h (1, 0)
    have h2 : a * 1 + b * 0 = 0 := h (0, 1)
    have hb : b = 0 := by linarith
    have ha : a = 0 := by linarith
    subst hb
    subst ha
    rfl
  · rintro ⟨a, b⟩
    show 2 * OMA.S_mo_394882.hilbBiPoly ⟨1, (a, b), a * b⟩ 0 0 = 2 + (a * (b - -2) + b * (a - -2))
    rw [H]
    ring

end OMA.MO394882

theorem OMA.solution : type_of% @OMA.S_mo_394882.main := by
  exact OMA.MO394882.main'
