import OMAReductions.R_oeis_a261671_R2_H2_R1
import Mathlib

/-!
For a nonempty parity word of length at most 24, the two affine coefficients
give an upper bound on its positive integral fixed points. Oddness of the
multiplicative coefficient forces the next parity at every step, so each
candidate can be checked along a single deterministic orbit.
-/

private theorem parityFoldEstimate (w : List Bool) :
    let c := w.foldr (fun b (s : ℕ × ℕ) =>
      if b then (3*s.1, s.1+2*s.2) else (s.1, 2*s.2)) (1,0)
    ∃ f t : ℕ, f + t = w.length ∧ c.1 = 3^t ∧ c.2 + 2^w.length ≤ 2^f * 3^t := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl,by decide⟩
  | cons b w ih =>
    obtain ⟨f,t,hlen,hA,hB⟩ := ih
    cases b with
    | false =>
      refine ⟨f+1,t,by simp only [List.length_cons]; omega,hA,?_⟩
      simp only [List.foldr_cons, Bool.false_eq_true, if_false, List.length_cons, pow_succ]
      nlinarith only [hB]
    | true =>
      refine ⟨f,t+1,by simp only [List.length_cons]; omega,?_,?_⟩
      · simp only [List.foldr_cons, if_true, pow_succ]
        rw [hA, Nat.mul_comm]
      · simp only [List.foldr_cons, if_true, List.length_cons, pow_succ]
        rw [hA]
        have hprod : 1 * 3^t ≤ 2^f * 3^t :=
          Nat.mul_le_mul_right _ (Nat.one_le_pow f 2 (by decide))
        nlinarith only [hB, hprod]

private theorem parityExpWindow : ∀ f t : Fin 25,
    0 < f.val + t.val → f.val + t.val ≤ 24 →
    3^t.val < 2^(f.val+t.val) ∨
      (2^(f.val+t.val) < 3^t.val ∧
       2^f.val * 3^t.val < 2^(f.val+t.val) + (3^t.val-2^(f.val+t.val))*9437) := by
  decide

private theorem parityWordBound (w : List Bool) (hne : w ≠ []) (h24 : w.length ≤ 24)
    (x : ℕ) (hx : 0 < x)
    (heq : 2 ^ w.length * x +
      (w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)).2 =
      (w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)).1 * x) :
    x ≤ 9436 := by
  obtain ⟨f,t,hlen,hA,hB⟩ := parityFoldEstimate w
  have hw : 0 < w.length := by cases w <;> simp_all
  rw [hA] at heq
  have hc := parityExpWindow ⟨f,by omega⟩ ⟨t,by omega⟩ (by simpa [hlen]) (by simpa [hlen])
  simp only [hlen] at hc
  rcases hc with hlt | ⟨_, hcap⟩
  · have := Nat.mul_lt_mul_of_pos_right hlt hx
    omega
  · by_contra! hlarge
    have hcross := Nat.mul_le_mul_left (3^t - 2^w.length) (show 9437 ≤ x by omega)
    have hcut : (3^t - 2^w.length)*x =
        (w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)).2 := by
      rw [Nat.sub_mul, ← heq]; omega
    rw [hcut] at hcross
    omega

private def pc (w : List Bool) : ℕ × ℕ :=
  w.foldr (fun b s => if b then (3*s.1, s.1+2*s.2) else (s.1, 2*s.2)) (1,0)

private def parityStep (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else (3*x-1)/2

private theorem pcOdd (w : List Bool) : ∃ a : ℕ, (pc w).1 = 2*a+1 := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨a,ha⟩ := ih
    cases b with
    | false => exact ⟨a,ha⟩
    | true =>
      refine ⟨3*a+1, ?_⟩
      change 3*(pc w).1 = 2*(3*a+1)+1
      rw [ha]
      omega

/-- An integral endpoint for the affine parity word is its actual iterated endpoint. -/
private theorem parityOrbit (w : List Bool) (x y : ℕ)
    (he : 2^w.length*y + (pc w).2 = (pc w).1*x) :
    (parityStep^[w.length]) x = y := by
  induction w generalizing x y with
  | nil => simpa [pc] using he.symm
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    apply ih
    obtain ⟨a,ha⟩ := pcOdd w
    let t := x/2
    cases b with
    | false =>
      change 2^(w.length+1)*y + 2*(pc w).2 = (pc w).1*x at he
      rw [pow_succ] at he
      have hzero : x % 2 = 0 := by
        by_contra h
        have hx : x = 2*t+1 := by dsimp [t]; omega
        rw [ha, hx] at he
        ring_nf at he
        omega
      have hx : x = 2*t := by dsimp [t]; omega
      change 2^w.length*y+(pc w).2 = (pc w).1*(if x%2=0 then t else (3*x-1)/2)
      rw [if_pos hzero]
      rw [hx] at he
      ring_nf at he ⊢
      omega
    | true =>
      change 2^(w.length+1)*y + ((pc w).1+2*(pc w).2) = 3*(pc w).1*x at he
      rw [pow_succ] at he
      have hone : x % 2 = 1 := by
        by_contra h
        have hx : x = 2*t := by dsimp [t]; omega
        rw [ha, hx] at he
        ring_nf at he
        omega
      have hx : x = 2*t+1 := by dsimp [t]; omega
      have hstep : (3*x-1)/2 = 3*t+1 := by omega
      change 2^w.length*y+(pc w).2 = (pc w).1*(if x%2=0 then t else (3*x-1)/2)
      rw [if_neg (by omega), hstep]
      rw [hx] at he
      ring_nf at he ⊢
      omega

/-- Test that the next `length` iterates starting from `current` all avoid `target`. -/
private def parityAvoid (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | length + 1, current =>
      let next := parityStep current
      decide (next ≠ target) && parityAvoid target length next

private theorem parityAvoid_spec (target length : ℕ) :
    ∀ current k, parityAvoid target length current = true →
      1 ≤ k → k ≤ length → (parityStep^[k]) current ≠ target := by
  induction length with
  | zero => intros; omega
  | succ length ih =>
    intro current k checked pos limit
    obtain ⟨hne, tail⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    cases j with
    | zero => exact of_decide_eq_true hne
    | succ j => exact ih (parityStep current) (j + 1) tail (by omega) (by omega)

-- Each of the 36 blocks covers 256 consecutive possible starting values.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem parityBlock (b : ℕ) (hb : b < 36) :
    (List.range 256).all (fun i =>
      let x := 273 + 256 * b + i
      parityAvoid x 24 x) = true := by
  interval_cases b <;> decide +kernel

private theorem parityFinite {x k : ℕ} (hx : 273 ≤ x) (hx' : x ≤ 9436)
    (hk : 1 ≤ k) (hk' : k ≤ 24) : (parityStep^[k]) x ≠ x := by
  let b := (x - 273) / 256
  let i := (x - 273) % 256
  have hb : b < 36 := by dsimp [b]; omega
  have hi : i < 256 := Nat.mod_lt _ (by decide)
  have he : 273 + 256 * b + i = x := by dsimp [b, i]; omega
  have h := List.all_eq_true.mp (parityBlock b hb) i (List.mem_range.mpr hi)
  change parityAvoid (273 + 256 * b + i) 24 (273 + 256 * b + i) = true at h
  rw [he] at h
  exact parityAvoid_spec x 24 x k h hk hk'

theorem OMA.solution : OMA.R_oeis_a261671_R2_H2_R1.H1 := by
  intro w hne hlen x hx c he
  by_contra! hlarge
  have upper := parityWordBound w hne hlen x hx he
  have cycle := parityOrbit w x x he
  have length_pos : 1 ≤ w.length := List.length_pos_iff.mpr hne
  exact parityFinite (by omega) upper length_pos hlen cycle
