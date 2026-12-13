import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @DTitovAI
namespace OMA.Erdos1052.Blocks

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def bound (b : Row) : ℕ := b.2.1 * b.2.2.1

private def coefficient (b : Row) (i : ℕ) : ℕ :=
  if b.2.2.2.testBit (i % b.2.1) then 2048 else 128

private def nextResidue (b : Row) (i r : ℕ) : ℕ :=
  (coefficient b i * r + (b.1 - 1)) % b.1

private def visitsZero (b : Row) : ℕ → ℕ → ℕ → Bool
  | _, 0, r => decide (r = 0)
  | i, fuel + 1, r =>
    if r = 0 then true else visitsZero b (i + 1) fuel (nextResidue b i r)

private def rows : List Row :=
  [(127, 1, 126, 0), (23, 1, 22, 1), (31, 11, 8, 1964), (61, 17, 8, 122780),
   (37, 31, 5, 1972491840), (37, 51, 3, 1646295689406656),
   (37, 65, 3, 24799947569261965408), (37, 73, 2, 8558981252857752947776),
   (37, 117, 2, 123282114449161147100559742522585600)]

private def RowChecked (b : Row) : Prop :=
  0 < b.1 ∧ ∀ r : Fin b.1, visitsZero b 0 (bound b) r.val = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem checkRow (b : Row) (hb : b ∈ rows) : RowChecked b := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold RowChecked
    decide +kernel

private theorem residueStep (b : Row) (x : ℕ → ℕ) (i : ℕ) (hp : 0 < b.1)
    (h : x (i + 1) + 1 ≡ coefficient b i * x i [MOD b.1]) :
    x (i + 1) % b.1 = nextResidue b i (x i % b.1) := by
  have hs := h.add_right (b.1 - 1)
  change (x (i + 1) + 1 + (b.1 - 1)) % b.1 =
    (coefficient b i * x i + (b.1 - 1)) % b.1 at hs
  rw [show x (i + 1) + 1 + (b.1 - 1) = x (i + 1) + b.1 by omega,
    Nat.add_mod_right] at hs
  have hr := ((Nat.mod_modEq (x i) b.1).mul_left (coefficient b i)).add_right (b.1 - 1)
  exact hs.trans hr.symm

private theorem noVisit (b : Row) (x : ℕ → ℕ) (hp : 0 < b.1)
    (hnz : ∀ j ≤ bound b, x j % b.1 ≠ 0)
    (hstep : ∀ j < bound b, x (j + 1) + 1 ≡ coefficient b j * x j [MOD b.1])
    (i fuel : ℕ) (hi : i + fuel ≤ bound b) :
    visitsZero b i fuel (x i % b.1) = false := by
  induction fuel generalizing i with
  | zero =>
    simp [visitsZero, hnz i (by omega)]
  | succ fuel ih =>
    have hlt : i < bound b := by omega
    simp only [visitsZero, if_neg (hnz i hlt.le),
      ← residueStep b x i hp (hstep i hlt)]
    exact ih (i + 1) (by omega)

private theorem blocked (b : Row) (hb : b ∈ rows) (x : ℕ → ℕ)
    (hnz : ∀ j ≤ bound b, x j % b.1 ≠ 0)
    (hstep : ∀ j < bound b, x (j + 1) + 1 ≡ coefficient b j * x j [MOD b.1]) :
    False := by
  obtain ⟨hp, hit⟩ := checkRow b hb
  have htrue := hit ⟨x 0 % b.1, Nat.mod_lt _ hp⟩
  have hfalse := noVisit b x hp hnz hstep 0 (bound b) (by simp)
  change visitsZero b 0 (bound b) (x 0 % b.1) = true at htrue
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end OMA.Erdos1052.Blocks

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2.H2 :=
  OMA.Erdos1052.Blocks.blocked
