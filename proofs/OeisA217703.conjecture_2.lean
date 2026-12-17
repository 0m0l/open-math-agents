import FormalConjectures.OEIS.«217703»

/-!
An integer interval certificate for Mishra and Senthilkumar's counterexample at 81935.
Dividing the recurrence by a factorial square keeps the computed numbers small.
The bounds enclose the scaled normalized term and its weighted first difference,
rounding each integer division outwards.
-/

open OeisA217703

private structure Bounds where
  lo : ℤ
  hi : ℤ
  dlo : ℤ
  dhi : ℤ

private def scale : ℤ := 10^18

private def step (n : ℕ) (b : Bounds) : Bounds :=
  let dl := b.dlo - b.hi
  let dh := b.dhi - b.lo
  let m := (n + 2 : ℤ)^2
  ⟨b.lo + dl / m, b.hi - (-dh) / m, dl, dh⟩

private def bounds : ℕ → Bounds
  | 0 => ⟨0, 0, -scale, -scale⟩
  | n + 1 => step n (bounds n)

private def factSq (n : ℕ) : ℤ := (n.factorial : ℤ)^2
private def scaledTerm (n : ℕ) := scale * a (n + 1)
private def scaledDiff (n : ℕ) := (n + 1 : ℤ)^2 * (scaledTerm n - (n + 1 : ℤ)^2 * (scale * a n))

private lemma stepA (n : ℕ) : scaledTerm (n + 1) = (n + 2 : ℤ)^2 * scaledTerm n + (scaledDiff n - scaledTerm n) := by
  unfold scaledTerm scaledDiff scaledTerm
  rw [a]
  ring

private lemma stepD (n : ℕ) : scaledDiff (n + 1) = (n + 2 : ℤ)^2 * (scaledDiff n - scaledTerm n) := by
  conv_lhs => unfold scaledDiff
  rw [stepA]
  simp only [scaledTerm, Nat.cast_add_one]
  ring

private lemma stepF (n : ℕ) : factSq (n + 2) = (n + 2 : ℤ)^2 * factSq (n + 1) := by
  unfold factSq
  rw [Nat.factorial_succ (n + 1)]
  push_cast
  ring

private lemma enclosure (n : ℕ) :
    let b := bounds n
    let F := factSq (n + 1)
    b.lo * F ≤ scaledTerm n ∧ scaledTerm n ≤ b.hi * F ∧ b.dlo * F ≤ scaledDiff n ∧ scaledDiff n ≤ b.dhi * F := by
  induction n with
  | zero => norm_num [bounds, factSq, scaledTerm, scaledDiff, a_0, a_1, scale]
  | succ n ih =>
    let b := bounds n
    let F := factSq (n + 1)
    let M := (n + 2 : ℤ)^2
    let dl := b.dlo - b.hi
    let dh := b.dhi - b.lo
    obtain ⟨hlo, hhi, hdlo, hdhi⟩ := ih
    have hF : 0 ≤ F := sq_nonneg _
    have hM' : 0 < M := by dsimp [M]; positivity
    have hM := hM'.le
    have lower : dl * F ≤ scaledDiff n - scaledTerm n := by dsimp [dl]; nlinarith only [hdlo, hhi]
    have upper : scaledDiff n - scaledTerm n ≤ dh * F := by dsimp [dh]; nlinarith only [hdhi, hlo]
    have roundLo := mul_le_mul_of_nonneg_right (Int.ediv_mul_le dl hM'.ne') hF
    have roundHi := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (-dh) hM'.ne') hF
    change (b.lo + dl / M) * factSq (n + 2) ≤ scaledTerm (n + 1) ∧
      scaledTerm (n + 1) ≤ (b.hi - (-dh) / M) * factSq (n + 2) ∧
      dl * factSq (n + 2) ≤ scaledDiff (n + 1) ∧ scaledDiff (n + 1) ≤ dh * factSq (n + 2)
    rw [stepA, stepD, stepF]
    change (b.lo + dl / M) * (M * F) ≤ M * scaledTerm n + (scaledDiff n - scaledTerm n) ∧
      M * scaledTerm n + (scaledDiff n - scaledTerm n) ≤ (b.hi - (-dh) / M) * (M * F) ∧
      dl * (M * F) ≤ M * (scaledDiff n - scaledTerm n) ∧ M * (scaledDiff n - scaledTerm n) ≤ dh * (M * F)
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [roundLo, lower, mul_le_mul_of_nonneg_left hlo hM]
    · nlinarith only [roundHi, upper, mul_le_mul_of_nonneg_left hhi hM]
    · simpa only [mul_left_comm dl M F] using mul_le_mul_of_nonneg_left lower hM
    · simpa only [mul_left_comm dh M F] using mul_le_mul_of_nonneg_left upper hM

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private lemma endpoint : 0 < (bounds 81934).lo := by
  decide +kernel

theorem OMA.solution : type_of% @OeisA217703.conjecture_2 := by
  intro h
  have posF : 0 < factSq 81935 := pow_pos (by exact_mod_cast Nat.factorial_pos 81935) _
  have positive := (mul_pos endpoint posF).trans_le (enclosure 81934).1
  have neg := (h 81935).2 (Or.inr (by decide))
  exact (not_lt_of_ge positive.le) (mul_neg_of_pos_of_neg (by norm_num [scale]) neg)
