import OMAReductions.R_oeis_a069198_R1_H1_R1_H2_R1
import Mathlib

namespace A069198Audit

/-- Conditions necessary for reachability from a common odd multiple of (1,6). -/
structure Backward (R : ℤ → ℤ → Prop) : Prop where
  valid : ∀ {x y}, R x y → 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ (x%2 = 1 ∨ y%2 = 1)
  prev : ∀ {x y}, R x y →
    (x%2 = 1 ∧ y = 6*x) ∨
    (y%2 = 1 ∧ y%3 ≠ 0 ∧ R (y-x) x) ∨
    (y%3 ≠ 0 ∧ R (2*y-x) x) ∨ R (3*y-x) x

variable {R : ℤ → ℤ → Prop} (h : Backward R) {W e d : ℤ}

include h

private theorem first (hw : 0 < W) (ho : W%2 = 1) (he : e%2 = 1)
    (lo : 2754*e ≥ 152*W) (hi : 24786*e ≤ 1378*W)
    (a0 : R (15*e) (2*W-9*e)) : False := by
  rcases h.prev a0 with b | ⟨_,_,a1⟩ | ⟨_,a1⟩ | a1
  · omega
  · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
    · omega
    · have := h.valid a2
      omega
    · have := h.valid a2
      omega
    · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
      · omega
      · have := h.valid a3
        omega
      · have := h.valid a3
        omega
      · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
        · omega
        · have := h.valid a4
          omega
        · have := h.valid a4
          omega
        · have := h.valid a4
          omega
  · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
    · omega
    · have := h.valid a2
      omega
    · have := h.valid a2
      omega
    · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
      · omega
      · have := h.valid a3
        omega
      · have := h.valid a3
        omega
      · have := h.valid a3
        omega
  · have := h.valid a1
    omega

private theorem second (hw : 0 < W) (ho : W%2 = 1) (he : e%2 = 1)
    (lo : 2754*e ≥ 161*W) (hi : 17*e ≤ W)
    (a0 : R (15*e) (2*W-9*e)) : False := by
  rcases h.prev a0 with b | ⟨_,_,a1⟩ | ⟨_,a1⟩ | a1
  · omega
  · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
    · omega
    · have := h.valid a2
      omega
    · have := h.valid a2
      omega
    · have := h.valid a2
      omega
  · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
    · omega
    · have := h.valid a2
      omega
    · have := h.valid a2
      omega
    · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
      · omega
      · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
        · omega
        · have := h.valid a4
          omega
        · have := h.valid a4
          omega
        · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
          · omega
          · have := h.valid a5
            omega
          · have := h.valid a5
            omega
          · have := h.valid a5
            omega
      · have := h.valid a3
        omega
      · have := h.valid a3
        omega
  · have := h.valid a1
    omega

theorem excludeQ2 (hw : 0 < W) (ho : W%2 = 1) (he : e%2 = 1)
    (link : W+d = 18*e) (src : (-W ≤ 153*d ∧ 1377*d ≤ W) ∨ (8*W ≤ 153*d ∧ 17*d ≤ W))
    (a : R (15*e) (2*W-9*e)) : False := by
  rcases src with u | u
  · exact first h hw ho he (by omega) (by omega) a
  · exact second h hw ho he (by omega) (by omega) a

set_option maxHeartbeats 800000 in
theorem excludeQ3_after_Q {X : ℤ} (hw : 0 < W) (ho : W%2 = 1) (he : e%2 = 1)
    (link : W+d = 18*e) (src : (152*W ≤ 2754*d ∧ 2754*d ≤ 154*W) ∨
      (161*W ≤ 2754*d ∧ 17*d ≤ W))
    (hx : 2*X = 5*(W-d)) (a0 : R X (2*W+d)) : False := by
  rcases src with hcase | hcase
  · rcases h.prev a0 with b | ⟨_,_,a1⟩ | ⟨_,a1⟩ | a1
    · omega
    · have := h.valid a1
      omega
    · have := h.valid a1
      omega
    · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
      · omega
      · have := h.valid a2
        omega
      · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
        · omega
        · have := h.valid a3
          omega
        · have := h.valid a3
          omega
        · have := h.valid a3
          omega
      · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
        · omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · rcases h.prev a5 with b | ⟨_,_,a6⟩ | ⟨_,a6⟩ | a6
              · omega
              · have := h.valid a6
                omega
              · have := h.valid a6
                omega
              · rcases h.prev a6 with b | ⟨_,_,a7⟩ | ⟨_,a7⟩ | a7
                · omega
                · have := h.valid a7
                  omega
                · have := h.valid a7
                  omega
                · rcases h.prev a7 with b | ⟨_,_,a8⟩ | ⟨_,a8⟩ | a8
                  · omega
                  · have := h.valid a8
                    omega
                  · have := h.valid a8
                    omega
                  · rcases h.prev a8 with b | ⟨_,_,a9⟩ | ⟨_,a9⟩ | a9
                    · omega
                    · have := h.valid a9
                      omega
                    · have := h.valid a9
                      omega
                    · rcases h.prev a9 with b | ⟨_,_,a10⟩ | ⟨_,a10⟩ | a10
                      · omega
                      · have := h.valid a10
                        omega
                      · have := h.valid a10
                        omega
                      · rcases h.prev a10 with b | ⟨_,_,a11⟩ | ⟨_,a11⟩ | a11
                        · omega
                        · have := h.valid a11
                          omega
                        · have := h.valid a11
                          omega
                        · have := h.valid a11
                          omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
  · rcases h.prev a0 with b | ⟨_,_,a1⟩ | ⟨_,a1⟩ | a1
    · omega
    · have := h.valid a1
      omega
    · have := h.valid a1
      omega
    · rcases h.prev a1 with b | ⟨_,_,a2⟩ | ⟨_,a2⟩ | a2
      · omega
      · have := h.valid a2
        omega
      · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
        · omega
        · have := h.valid a3
          omega
        · have := h.valid a3
          omega
        · have := h.valid a3
          omega
      · rcases h.prev a2 with b | ⟨_,_,a3⟩ | ⟨_,a3⟩ | a3
        · omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · rcases h.prev a5 with b | ⟨_,_,a6⟩ | ⟨_,a6⟩ | a6
              · omega
              · have := h.valid a6
                omega
              · have := h.valid a6
                omega
              · rcases h.prev a6 with b | ⟨_,_,a7⟩ | ⟨_,a7⟩ | a7
                · omega
                · have := h.valid a7
                  omega
                · have := h.valid a7
                  omega
                · rcases h.prev a7 with b | ⟨_,_,a8⟩ | ⟨_,a8⟩ | a8
                  · omega
                  · have := h.valid a8
                    omega
                  · have := h.valid a8
                    omega
                  · rcases h.prev a8 with b | ⟨_,_,a9⟩ | ⟨_,a9⟩ | a9
                    · omega
                    · have := h.valid a9
                      omega
                    · have := h.valid a9
                      omega
                    · have := h.valid a9
                      omega
        · rcases h.prev a3 with b | ⟨_,_,a4⟩ | ⟨_,a4⟩ | a4
          · omega
          · have := h.valid a4
            omega
          · have := h.valid a4
            omega
          · rcases h.prev a4 with b | ⟨_,_,a5⟩ | ⟨_,a5⟩ | a5
            · omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega
            · have := h.valid a5
              omega


end A069198Audit

open A069198Audit

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a069198_R1_H1_R1_H2_R1.H1 := by
  intro R valid prev W d hw ho _hu hd hs
  let h : Backward R := ⟨@valid, @prev⟩
  dsimp only
  have hb : (-W ≤ 153*d ∧ 1377*d ≤ W) ∨ (8*W ≤ 153*d ∧ 17*d ≤ W) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have va := h.valid a
    rcases h.prev a with b | ⟨_,_,b⟩ | ⟨_,b⟩ | b
    · omega
    · omega
    · have := h.valid b
      omega
    · have := h.valid b
      omega
  · intro a
    have := h.valid a
    omega
  · intro a
    have va := h.valid a
    rcases h.prev a with b | ⟨_,_,b⟩ | ⟨_,b⟩ | b
    · omega
    · have := h.valid b
      omega
    · have := h.valid b
      omega
    · rcases h.prev b with c | ⟨_,_,c⟩ | ⟨_,c⟩ | c
      · omega
      · have := h.valid c
        omega
      · have := h.valid c
        omega
      · have := h.valid c
        omega
  · intro a
    have := h.valid a
    omega
  · intro V hv
    constructor
    · intro a
      have := h.valid a
      omega
    · intro a
      have va := h.valid a
      rcases h.prev a with b | ⟨_,_,b⟩ | ⟨_,b⟩ | b
      · omega
      · have := h.valid b
        omega
      · have := h.valid b
        omega
      · have := h.valid b
        omega
  · intro e link he
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have := h.valid a
      omega
    · intro a
      rw [show 2*(W+3*e)-(2*W-9*e)=15*e by omega] at a
      exact excludeQ2 h hw ho he link hb a
    · intro a
      rcases hs with u | u
      · exact u
      · exact False.elim (excludeQ3_after_Q h hw ho he link u (by omega) a)
