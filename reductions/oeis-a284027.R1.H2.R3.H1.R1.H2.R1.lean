import OMAReductions.R_oeis_a284027_R1_H2_R3_H1_R1

-- Reduction oeis-a284027.R1.H2.R3.H1.R1.H2.R1 of step oeis-a284027.R1.H2.R3.H1.R1.H2
-- Credit: @Rakushiroii
/-!
# Rule 782. Phase and recovery of a simultaneous outage

Write A = (4,3), B = (5,2), Z = (6,1), and T = (3,2). Observe A and B at
odd times from 29 onward. A simultaneous outage means that both are off.
H1 restricts the phase and the auxiliary cell Z at these events. H2 is a
local return condition. Neither hypothesis requires observations of T.

The paired updates and reflection argument adapt the checkerboard method
in reductions/oeis-a284027.R1.H2.R3.lean. The moving axis band and the
time-22 certificate come from R1. The proof below advances by two rounds
normally and by six across an outage. It permits T to light off-sample.
-/

namespace OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R1

open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R1 (cell_succ cell_eq_gridVal cell_swap cell_neg_i cell_neg_j
  mid_base mid_step inv_base inv_step)

/-- A simultaneous outage can start only on the sampled phase, with Z on. -/
def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
  cell 782 t 4 3 = false → cell 782 t 5 2 = false →
  t % 4 = 1 ∧ cell 782 t 6 1 = true

/-- A and B both return two rounds later, and A is still on after four. -/
def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t % 4 = 1 →
  cell 782 t 4 3 = false → cell 782 t 5 2 = false → cell 782 t 6 1 = true →
  cell 782 (t + 2) 4 3 = true ∧ cell 782 (t + 2) 5 2 = true ∧
  cell 782 (t + 4) 4 3 = true

section

private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let u (a b c d e : Bool) := (782 : ℕ).testBit
    (a.toNat + 2 * (b.toNat + c.toNat + d.toNat + e.toNat))
  have step (n : ℕ) (x y : ℤ) :
      cell 782 (n + 1) x y = u (cell 782 n x y) (cell 782 n (x+1) y)
        (cell 782 n (x-1) y) (cell 782 n x (y+1)) (cell 782 n x (y-1)) := rfl
  have fixed (a b c d e : Bool) : u (u a b c d e) b c d e = u a b c d e := by
    unfold u
    revert a b c d e
    decide +kernel
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [step, dead (i+1) j (by omega), dead (i-1) j (by omega),
      dead i (j+1) (by omega), dead i (j-1) (by omega)]
    unfold u
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [step (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), step t i j, fixed]

private theorem center (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [cell_succ]
    norm_num only
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

private theorem bandStep (t : ℕ) (ht : 22 ≤ t)
    (h : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false)
    (h2 : cell 782 t 2 0 = false) :
    ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 2 → cell 782 (t+1) x 0 = false := by
  apply mid_step t _ h h2
  clear h h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

-- Only the first seven updates after the certified grid are needed.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
private theorem initial :
    cell 782 25 3 2 = false ∧
    (cell 782 22 2 0 = false ∧ cell 782 23 2 0 = false ∧ cell 782 24 2 0 = false ∧
     cell 782 25 2 0 = false ∧ cell 782 26 2 0 = false ∧ cell 782 27 2 0 = false ∧
     cell 782 28 2 0 = false) ∧
    (cell 782 29 1 0,
     cell 782 29 1 1,
     cell 782 29 2 0,
     cell 782 29 2 1,
     cell 782 29 2 2,
     cell 782 29 3 1,
     cell 782 29 3 2,
     cell 782 29 3 3,
     cell 782 29 4 1,
     cell 782 29 4 2,
     cell 782 29 5 1) =
      (true, false, false, true, false, false, false, false, true, false, false) := by
  simp only [cell_succ 28, cell_succ 27, cell_succ 26, cell_succ 25, cell_succ 24, cell_succ 23, cell_succ 22,
    cell_eq_gridVal 22 le_rfl, Int.reduceAdd, Int.reduceSub]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals rfl

end

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R3_H1_R1.H2 := by
  intro phase recovery
  -- Keep the dark axis strip together with the finite state.
  let band (t : ℕ) := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  have band29 : band 29 := by
    obtain ⟨a,b,d,e,f,g,h⟩ := initial.2.1
    exact bandStep 28 (by decide) (bandStep 27 (by decide) (bandStep 26 (by decide)
      (bandStep 25 (by decide) (bandStep 24 (by decide) (bandStep 23 (by decide)
        (bandStep 22 le_rfl mid_base a) b) d) e) f) g) h
  let c := cell 782
  let u (a b d e f : Bool) := (782 : ℕ).testBit
    (a.toNat + 2 * (b.toNat + d.toNat + e.toNat + f.toNat))
  -- Subscripts give coordinates. Only the three external signals A,B,Z
  -- enter the transition from one odd time to the next.
  let view (t : ℕ) := (c t 1 0, c t 1 1, c t 2 0, c t 2 1, c t 2 2, c t 3 1,
    c t 3 2, c t 3 3, c t 4 1, c t 4 2, c t 5 1)
  let hop (p : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool)
      (a b z : Bool) :=
    let (v10,v11,v20,v21,v22,v31,v32,v33,v41,v42,v51) := p
    let n11 := u v11 v21 v10 v21 v10
    let n20 := u v20 false v10 v21 v21
    let n22 := u v22 v32 v21 v32 v21
    let n31 := u v31 v41 v21 v32 false
    let n33 := u v33 a v32 a v32
    let n42 := u v42 b v32 a v41
    let n51 := u v51 z v41 b false
    (u v10 n20 true n11 n11, n11, n20, u v21 n31 n11 n22 n20, n22, n31,
     u v32 n42 n22 n33 n31, n33, u v41 n51 n31 n42 false, n42, n51)
  let stable (f y : Bool) := (!f, f, false, true, false, false, false, false, true, false, y)
  let lit := (false, true, false, true, false, false, true, false, true, true, false)
  let back := (true, false, false, true, true, false, false, true, true, true, false)
  have step (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1)
      (mid : band t) (off : c t 2 0 = false) :
      view (t+2) = hop (view t) (c t 4 3) (c t 5 2) (c t 6 1) ∧
      (c (t+2) 2 0 = false → band (t+2)) := by
    have mid' : band (t+1) := bandStep t (by omega) mid off
    have u30 : c t 3 0 = false := mid 3 (by decide) (by omega)
    have u50 : c t 5 0 = false := mid 5 (by decide) (by omega)
    have u40 : c (t+1) 4 0 = false := mid' 4 (by decide) (by omega)
    have u00 : c (t+1) 0 0 = true := center _
    have s01 : c t 0 1 = c t 1 0 := cell_swap t 1 0
    have s12 : c t 1 2 = c t 2 1 := cell_swap t 2 1
    have s23 : c t 2 3 = c t 3 2 := cell_swap t 3 2
    have s34 : c t 3 4 = c t 4 3 := cell_swap t 4 3
    have s2m : c t 2 (-1) = c t 2 1 := cell_neg_j t 2 1
    have s1m : c (t+1) 1 (-1) = c (t+1) 1 1 := cell_neg_j (t+1) 1 1
    have e20 : c (t+2) 2 0 = c (t+1) 2 0 := paired (t+1) 2 0 (by omega)
    refine ⟨?_, fun hn => bandStep (t+1) (by omega) mid' (e20.symm.trans hn)⟩
    have f10 : c (t+1) 1 0 = c t 1 0 := paired t 1 0 (by omega)
    have f11 : c (t+1) 1 1 =
        u (c t 1 1) (c t 2 1) (c t 0 1) (c t 1 2) (c t 1 0) := rfl
    have f20 : c (t+1) 2 0 =
        u (c t 2 0) (c t 3 0) (c t 1 0) (c t 2 1) (c t 2 (-1)) := rfl
    have f21 : c (t+1) 2 1 = c t 2 1 := paired t 2 1 (by omega)
    have f22 : c (t+1) 2 2 =
        u (c t 2 2) (c t 3 2) (c t 1 2) (c t 2 3) (c t 2 1) := rfl
    have f31 : c (t+1) 3 1 =
        u (c t 3 1) (c t 4 1) (c t 2 1) (c t 3 2) (c t 3 0) := rfl
    have f32 : c (t+1) 3 2 = c t 3 2 := paired t 3 2 (by omega)
    have f33 : c (t+1) 3 3 =
        u (c t 3 3) (c t 4 3) (c t 2 3) (c t 3 4) (c t 3 2) := rfl
    have f41 : c (t+1) 4 1 = c t 4 1 := paired t 4 1 (by omega)
    have f42 : c (t+1) 4 2 =
        u (c t 4 2) (c t 5 2) (c t 3 2) (c t 4 3) (c t 4 1) := rfl
    have f51 : c (t+1) 5 1 =
        u (c t 5 1) (c t 6 1) (c t 4 1) (c t 5 2) (c t 5 0) := rfl
    have g10 : c (t+2) 1 0 =
        u (c (t+1) 1 0) (c (t+1) 2 0) (c (t+1) 0 0) (c (t+1) 1 1) (c (t+1) 1 (-1)) := rfl
    have g11 : c (t+2) 1 1 = c (t+1) 1 1 := paired (t+1) 1 1 (by omega)
    have g21 : c (t+2) 2 1 =
        u (c (t+1) 2 1) (c (t+1) 3 1) (c (t+1) 1 1) (c (t+1) 2 2) (c (t+1) 2 0) := rfl
    have g22 : c (t+2) 2 2 = c (t+1) 2 2 := paired (t+1) 2 2 (by omega)
    have g31 : c (t+2) 3 1 = c (t+1) 3 1 := paired (t+1) 3 1 (by omega)
    have g32 : c (t+2) 3 2 =
        u (c (t+1) 3 2) (c (t+1) 4 2) (c (t+1) 2 2) (c (t+1) 3 3) (c (t+1) 3 1) := rfl
    have g33 : c (t+2) 3 3 = c (t+1) 3 3 := paired (t+1) 3 3 (by omega)
    have g41 : c (t+2) 4 1 =
        u (c (t+1) 4 1) (c (t+1) 5 1) (c (t+1) 3 1) (c (t+1) 4 2) (c (t+1) 4 0) := rfl
    have g42 : c (t+2) 4 2 = c (t+1) 4 2 := paired (t+1) 4 2 (by omega)
    have g51 : c (t+2) 5 1 = c (t+1) 5 1 := paired (t+1) 5 1 (by omega)
    unfold view
    rw [g10,g11,e20,g21,g22,g31,g32,g33,g41,g42,g51,s1m,u00,u40,
        f10,f11,f20,f21,f22,f31,f32,f33,f41,f42,f51,s01,s12,s23,s34,s2m,u30,u50]
  -- Four finite transition checks. In an ordinary step the last bit
  -- is free. During a pulse the two intermediate states are fixed.
  have ordinary : ∀ f y a b z : Bool, (a || b) = true →
      let r := hop (stable f y) a b z
      r = stable (!f) r.2.2.2.2.2.2.2.2.2.2 := by
    intro f y a b z h
    cases a <;> cases b <;> first | contradiction | skip
    all_goals cases f <;> cases y <;> cases z <;> unfold hop stable u <;> rfl
  have first : ∀ y : Bool, hop (stable false y) false false true = lit := by
    intro y
    cases y <;> unfold hop stable lit u <;> rfl
  have second : ∀ z : Bool, hop lit true true z = back := by
    intro z
    cases z <;> unfold hop lit back u <;> rfl
  have third : ∀ b z : Bool,
      let r := hop back true b z
      r = stable true r.2.2.2.2.2.2.2.2.2.2 := by
    intro b z
    cases b <;> cases z <;> unfold hop back stable u <;> rfl
  -- The induction variable bounds the distance to an arbitrary sampling time.
  have reach (n : ℕ) :
      ∀ t : ℕ, 29 ≤ t → t % 2 = 1 → band t →
      ∀ y : Bool, view t = stable (decide (t % 4 = 3)) y →
      ∀ j : ℕ, t ≤ j → j ≤ t+n → j % 4 = 1 → c j 3 2 = false := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht ho mid y st j lo hi hj
      by_cases now : j = t
      · subst j
        exact congrArg (fun p => p.2.2.2.2.2.2.1) st
      have off : c t 2 0 = false := congrArg (fun p => p.2.2.1) st
      obtain ⟨tr,carry⟩ := step t ht ho mid off
      rw [st] at tr
      by_cases active : (c t 4 3 || c t 5 2) = true
      · have flip : decide ((t+2) % 4 = 3) = (!(decide (t % 4 = 3))) := by
          by_cases p : t%4 = 3
          · simp [p, show (t+2)%4 ≠ 3 by omega]
          · simp [p, show (t+2)%4 = 3 by omega]
        have st' : view (t+2) = stable (decide ((t+2)%4=3)) (c (t+2) 5 1) := by
          change view (t+2) = stable _ (view (t+2)).2.2.2.2.2.2.2.2.2.2
          rw [tr,flip]
          exact ordinary _ _ _ _ _ active
        have off' : c (t+2) 2 0 = false := congrArg (fun p => p.2.2.1) st'
        exact ih (n-2) (by omega) (t+2) (by omega) (by omega) (carry off') _ st'
          j (by omega) (by omega) hj
      · have ha : c t 4 3 = false := by
          cases hh : c t 4 3 with
          | false => rfl
          | true => simp [hh] at active
        have hb : c t 5 2 = false := by simpa [ha] using active
        obtain ⟨hp,hz⟩ := phase t ht ho ha hb
        obtain ⟨ra,rb,ra'⟩ := recovery t ht hp ha hb hz
        change c t 6 1 = true at hz
        change c (t+2) 4 3 = true at ra
        change c (t+2) 5 2 = true at rb
        change c (t+4) 4 3 = true at ra'
        have ph : decide (t%4=3) = false := by simp [hp]
        rw [ph,ha,hb,hz,first] at tr
        have off2 : c (t+2) 2 0 = false := congrArg (fun p => p.2.2.1) tr
        obtain ⟨tr4,carry4⟩ := step (t+2) (by omega) (by omega) (carry off2) off2
        rw [tr,ra,rb,second] at tr4
        by_cases here : j = t+4
        · rw [here]
          exact congrArg (fun p => p.2.2.2.2.2.2.1) tr4
        have off4 : c (t+4) 2 0 = false := congrArg (fun p => p.2.2.1) tr4
        obtain ⟨tr6,carry6⟩ := step (t+4) (by omega) (by omega) (carry4 off4) off4
        rw [tr4,ra'] at tr6
        have st6 : view (t+6) = stable (decide ((t+6)%4=3)) (c (t+6) 5 1) := by
          change view (t+6) = stable _ (view (t+6)).2.2.2.2.2.2.2.2.2.2
          rw [tr6, show decide ((t+6)%4=3) = true by simp [show (t+6)%4=3 by omega]]
          exact third _ _
        have off6 : c (t+6) 2 0 = false := congrArg (fun p => p.2.2.1) st6
        exact ih (n-6) (by omega) (t+6) (by omega) (by omega) (carry6 off6) _ st6
          j (by omega) (by omega) hj
  have dark (t : ℕ) (ht : 22 ≤ t) (hp : t % 4 = 1) : c t 3 2 = false := by
    by_cases h : t = 25
    · subst t
      exact initial.1
    exact reach t 29 (by decide) (by decide) band29 false initial.2.2 t (by omega) (by omega) hp
  intro t ht hp
  exact (dark (t+4) (by omega) (by omega)).trans (dark t ht hp).symm

end OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R1
