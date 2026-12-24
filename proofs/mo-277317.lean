import OMAStatements.S_mo_277317
import Mathlib

-- Problem: mo-277317
-- Upstream: https://mathoverflow.net/questions/277317
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_277317
open OMA.S_mo_277317

variable (R : CommRingF2)

lemma rightZero (x : R.Carrier) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

lemma shift (f : Nat → R.Carrier) (n : Nat) :
    sumUpToR R f (n+1) = R.add (f 0) (sumUpToR R (fun j => f (j+1)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumUpToR, ih, R.add_assoc, sumUpToR]

lemma peel (p : Nat → R.Carrier) (n : Nat) :
    polyMul R p p (n+2) = polyMul R (fun j => p (j+1)) (fun j => p (j+1)) n := by
  unfold polyMul
  rw [sumUpToR, shift, Nat.sub_zero, Nat.sub_self, R.mul_comm (p (n+2)),
    R.add_assoc, R.add_comm _ (R.mul (p 0) (p (n+2))), ← R.add_assoc,
    R.add_self, R.zero_add]
  suffices h : ∀ (f g : Nat → R.Carrier) (m : Nat), (∀ j ≤ m, f j = g j) →
      sumUpToR R f m = sumUpToR R g m by
    apply h
    intro j hj
    dsimp
    rw [show n + 2 - (j + 1) = n - j + 1 by omega]
  intro f g m
  induction m with
  | zero => exact fun h => h 0 le_rfl
  | succ m ih =>
    intro h
    rw [sumUpToR, sumUpToR, ih (fun j hj => h j (by omega)), h _ le_rfl]

lemma square (p : Nat → R.Carrier) (k : Nat) :
    polyMul R p p (2*k+1) = R.zero ∧ polyMul R p p (2*k) = R.mul (p k) (p k) := by
  induction k generalizing p with
  | zero =>
    refine ⟨?_, rfl⟩
    change R.add (R.mul (p 0) (p 1)) (R.mul (p 1) (p 0)) = R.zero
    rw [R.mul_comm (p 1), R.add_self]
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = 2*k+1+2 by omega, peel, Nat.mul_succ, peel]
    exact ih (fun j => p (j+1))

lemma support (xs : List R.Carrier) (d : Nat) (hd : ¬ IsPow2 d) :
    moorePoly R xs d = R.zero := by
  induction xs generalizing d with
  | nil =>
    have h : d ≠ 1 := fun e => hd ⟨0,e⟩
    simp [moorePoly, h]
  | cons a xs ih =>
    simp only [moorePoly, polyAdd, polyScale, ih d hd, rightZero, R.add_zero]
    obtain ⟨k, hk⟩ : ∃ k, d = 2*k ∨ d = 2*k+1 := ⟨d/2, by omega⟩
    rcases hk with rfl | rfl
    · have h : ¬ IsPow2 k := by
        rintro ⟨j,rfl⟩
        exact hd ⟨j+1, by rw [pow_succ, Nat.mul_comm]⟩
      rw [(square R _ k).2, ih k h, R.zero_mul]
    · exact (square R _ k).1

lemma between (r d : Nat) (lo : 2^r < d) (hi : d < 2^(r+1)) : ¬ IsPow2 d := by
  rintro ⟨j,rfl⟩
  rcases le_or_gt j r with h | h
  · exact lo.not_ge (Nat.pow_le_pow_right (by decide) h)
  · exact hi.not_ge (Nat.pow_le_pow_right (by decide) h)

lemma low (r : Nat) (xs : List R.Carrier) (len : xs.length = r+1)
    (i : Nat) (pos : 0 < i) (hi : i < 2^r) : swBlock R xs i = R.zero := by
  unfold swBlock
  rw [len]
  apply support
  apply between r <;> rw [pow_succ] <;> omega

lemma gap (r : Nat) (xs : List R.Carrier) (len : xs.length = r+1)
    (hr : 2 ≤ r) (i : Nat) (lo : 2^r < i) (hi : i < 2^r + 2^(r-1)) :
    swBlock R xs i = R.zero := by
  unfold swBlock
  rw [len, pow_succ]
  have e : 2^(r-1+1) = 2^r := by rw [Nat.sub_add_cancel (by omega)]
  have e' := e
  rw [pow_succ] at e'
  apply support
  apply between (r-1) <;> omega

lemma vanish (f : Nat → R.Carrier) (n : Nat) (h : ∀ j ≤ n, f j = R.zero) :
    sumUpToR R f n = R.zero := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [sumUpToR, ih (fun j hj => h j (by omega)), h _ le_rfl, R.add_zero]

lemma productGap (r : Nat) (hr : 2 ≤ r) (blocks : List (List R.Carrier))
    (len : ∀ xs ∈ blocks, xs.length = r+1) (i : Nat) (pos : 0 < i)
    (ne : i ≠ 2^r) (hi : i < 2^r + 2^(r-1)) :
    whitneyProd R (blocks.map (swBlock R)) i = R.zero := by
  induction blocks generalizing i with
  | nil => simp [whitneyProd, pos.ne']
  | cons xs bs ih =>
    have hx := len xs (by simp)
    have hb := fun ys (hy : ys ∈ bs) => len ys (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, whitneyProd, polyMul]
    apply vanish
    intro j hj
    by_cases hz : j = 0
    · subst j
      rw [Nat.sub_zero, ih hb i pos ne hi, rightZero]
    rcases lt_trichotomy j (2^r) with h | h | h
    · rw [low R r xs hx j (by omega) h, R.zero_mul]
    · have hle : 2^(r-1) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
      rw [ih hb (i-j) (by omega) (by omega) (by omega), rightZero]
    · rw [gap R r xs hx hr j h (by omega), R.zero_mul]

end OMA.Aux_mo_277317

open OMA.Aux_mo_277317 in
theorem OMA.solution : type_of% @OMA.S_mo_277317.main := by
  refine ⟨square, support, fun R r xs len => ⟨low R r xs len, gap R r xs len⟩, ?_⟩
  intro R r hr blocks len i lo hi
  have h := productGap R r hr blocks len i (Nat.zero_lt_of_lt lo) lo.ne' hi
  refine ⟨h, ?_⟩
  intro HX zX fstar inj hz wE hw
  exact inj _ _ (hw.trans (h.trans hz.symm))
