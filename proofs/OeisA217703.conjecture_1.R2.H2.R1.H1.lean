import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R1

-- Step OeisA217703.conjecture_1.R2.H2.R1.H1: hypothesis H1 of reduction OeisA217703.conjecture_1.R2.H2.R1
-- Credit: @elisemory

/-!
# Lucas congruence modulo every prime `p` for `OeisA217703.polyS`

Over `ZMod p`, the three-term recurrence
`v (k + 2) = (x + 2 * (k + 1) * (k + 2)) * v (k + 1) - (k + 1) ^ 4 * v k`
has `p`-periodic coefficients, and the `(k + 1) ^ 4` term vanishes whenever `p ∣ k + 1`.
Hence for every `m ≥ 1`, `v (m * p + 1) = x * v (m * p) = v (m * p) * v 1`, and two-step
induction on `r` gives `v (m * p + r) = v (m * p) * v r` for all `r : ℕ`. Taking `r = p`
yields `v (m * p) = v p ^ m` by induction on `m`, proving the congruence.
-/

namespace OeisA217703Lucas

private lemma eval_polyS_mod_zero (p : ℕ) (x : ZMod p) :
    ((OeisA217703.polyS 0).map (Int.castRingHom (ZMod p))).eval x = 1 := by
  simp [OeisA217703.polyS]

private lemma eval_polyS_mod_one (p : ℕ) (x : ZMod p) :
    ((OeisA217703.polyS 1).map (Int.castRingHom (ZMod p))).eval x = x := by
  simp [OeisA217703.polyS]

private lemma eval_polyS_mod_rec (p : ℕ) (x : ZMod p) (k : ℕ) :
    ((OeisA217703.polyS (k + 2)).map (Int.castRingHom (ZMod p))).eval x =
      (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 2)) *
        ((OeisA217703.polyS (k + 1)).map (Int.castRingHom (ZMod p))).eval x -
      ((k : ZMod p) + 1) ^ 4 *
        ((OeisA217703.polyS k).map (Int.castRingHom (ZMod p))).eval x := by
  rw [OeisA217703.polyS]
  simp
  ring

private lemma eval_polyS_mod_mul_add (p : ℕ) (hp : p.Prime) (x : ZMod p) (m : ℕ) :
    ∀ r : ℕ,
      ((OeisA217703.polyS (m * p + r)).map (Int.castRingHom (ZMod p))).eval x =
        ((OeisA217703.polyS (m * p)).map (Int.castRingHom (ZMod p))).eval x *
          ((OeisA217703.polyS r).map (Int.castRingHom (ZMod p))).eval x := by
  let v : ℕ → ZMod p := fun n =>
    ((OeisA217703.polyS n).map (Int.castRingHom (ZMod p))).eval x
  have hv0 : v 0 = 1 := eval_polyS_mod_zero p x
  have hv1 : v 1 = x := eval_polyS_mod_one p x
  have hrec : ∀ k : ℕ,
      v (k + 2) = (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 2)) * v (k + 1) -
        ((k : ZMod p) + 1) ^ 4 * v k :=
    eval_polyS_mod_rec p x
  have hmp_cast : ((m * p : ℕ) : ZMod p) = 0 := by
    simp
  have hbase1 : v (m * p + 1) = v (m * p) * v 1 := by
    rcases m with _ | m
    · simp [hv0]
    · have hpos : 1 ≤ (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) hp.pos
      have hsub : (m + 1) * p - 1 + 1 = (m + 1) * p := Nat.sub_add_cancel hpos
      have hsub2 : (m + 1) * p - 1 + 2 = (m + 1) * p + 1 := by omega
      have hk_cast : ((((m + 1) * p - 1 : ℕ) : ZMod p) + 1) = 0 := by
        have : ((((m + 1) * p - 1 : ℕ) : ZMod p) + 1) = ((((m + 1) * p - 1 + 1 : ℕ) : ZMod p)) := by
          push_cast; rfl
        rw [this, hsub, hmp_cast]
      have h := hrec ((m + 1) * p - 1)
      rw [hsub2, hsub, hk_cast] at h
      rw [h, hv1]
      ring
  intro r
  change v (m * p + r) = v (m * p) * v r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · simp [hv0]
    · exact hbase1
    · have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      have hshift : m * p + (r + 2) = (m * p + r) + 2 := by omega
      have hshift1 : m * p + (r + 1) = (m * p + r) + 1 := by omega
      rw [hshift, hrec (m * p + r), ← hshift1, h1, h0, hrec r]
      have hcast : (((m * p + r : ℕ) : ZMod p)) = (r : ZMod p) := by
        push_cast
        simp
      rw [hcast]
      ring

private lemma eval_polyS_mod_mul (p : ℕ) (hp : p.Prime) (x : ZMod p) :
    ∀ m : ℕ,
      ((OeisA217703.polyS (m * p)).map (Int.castRingHom (ZMod p))).eval x =
        (((OeisA217703.polyS p).map (Int.castRingHom (ZMod p))).eval x) ^ m := by
  intro m
  induction m with
  | zero => simp [eval_polyS_mod_zero]
  | succ m ih =>
    rw [Nat.succ_mul, eval_polyS_mod_mul_add p hp x m p, ih, pow_succ]

end OeisA217703Lucas

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2_H2_R1.H1 := by
  intro p hp m r _hr x
  rw [OeisA217703Lucas.eval_polyS_mod_mul_add p hp x m r,
    OeisA217703Lucas.eval_polyS_mod_mul p hp x m]
