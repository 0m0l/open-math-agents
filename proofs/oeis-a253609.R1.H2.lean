import OMAReductions.R_oeis_a253609_R1
import Mathlib

/-!
# Consecutive powers of one prime in the Yellowstone permutation

For positive exponents, the tests involving the last two entries depend only
on the prime. Whenever the larger power is selected, the smaller power must
already have been used, or it would be a smaller eligible candidate.

This proves the conditional ordering in H2 independently of the occurrence
question in H1. See https://oeis.org/A253609 and https://oeis.org/A098550.
-/

namespace YellowstoneOrder
open OMA.S_oeis_a253609

def eligible (l : List ℕ) (m : ℕ) : Prop :=
  m ∉ l ∧ 1 < Nat.gcd m (l.getD (l.length - 2) 0) ∧
    Nat.gcd m (l.getD (l.length - 1) 0) = 1

lemma choose {l : List ℕ} (hl : 3 ≤ l.length) (hp : 0 < nextY l) :
    eligible l (nextY l) ∧ ∀ m, eligible l m → nextY l ≤ m := by
  let S := {m : ℕ | eligible l m}
  have eq : nextY l = sInf S := by
    rw [nextY, if_neg (not_lt.mpr hl)]
    rfl
  rw [eq] at hp ⊢
  have hn : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    omega
  exact ⟨Nat.sInf_mem hn, fun m hm => Nat.sInf_le (show m ∈ S from hm)⟩

lemma history {u v : ℕ} (h : u ≤ v) : yl u ⊆ yl v := by
  induction v, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ v _ ih =>
    intro n hn
    rw [yl]
    exact List.mem_append_left _ (ih hn)

lemma smaller {x i : ℕ} (hx : 2 ≤ x) (hi : 0 < i) {l : List ℕ}
    (h : eligible l (x^(i+1))) (hu : x^i ∉ l) : eligible l (x^i) := by
  refine ⟨hu, ?_, ?_⟩
  · have hpos := Nat.gcd_pos_of_pos_left (l.getD (l.length - 2) 0)
      (pow_pos (by omega : 0 < x) i)
    have hne : Nat.gcd (x^i) (l.getD (l.length - 2) 0) ≠ 1 := by
      intro he
      have he' := (Nat.coprime_pow_left_iff (Nat.succ_pos i) x _).mpr
        ((Nat.coprime_pow_left_iff hi x _).mp he)
      exact (ne_of_gt h.2.1) he'
    omega
  · exact (Nat.coprime_pow_left_iff hi x _).mpr
      ((Nat.coprime_pow_left_iff (Nat.succ_pos i) x _).mp h.2.2)

lemma order {x i p q : ℕ} (hx : 2 ≤ x) (hi : 0 < i)
    (hp : a p = x^i) (hq : a q = x^(i+1)) : p < q := by
  unfold a at hp hq
  have hi' : 2 ≤ x^i := hx.trans (Nat.le_self_pow (by omega) x)
  have hbig : 4 ≤ x^(i+1) := by rw [pow_succ]; nlinarith
  have hlt : x^i < x^(i+1) := by rw [pow_succ]; nlinarith
  have long : 3 ≤ (yl (q-1)).length := by
    by_contra! short
    rw [nextY, if_pos short] at hq
    omega
  by_contra! hle
  have sub := history (Nat.sub_le_sub_right hle 1)
  have longer : 3 ≤ (yl (p-1)).length := by
    have len (n : ℕ) : (yl n).length = n := by
      induction n with
      | zero => rfl
      | succ n ih => simp [yl, ih]
    rw [len] at long ⊢
    omega
  have P := (choose longer (by omega)).1.1
  rw [hp] at P
  obtain ⟨Q, least⟩ := choose long (by omega)
  rw [hq] at Q least
  exact (not_le.mpr hlt) (least _ (smaller hx hi Q (fun h => P (sub h))))

end YellowstoneOrder

theorem OMA.solution : OMA.R_oeis_a253609_R1.H2 := by
  intro i k p q hi _ _ _ hp hq
  have prime : (OMA.S_oeis_a253609.pr k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  exact YellowstoneOrder.order prime.two_le hi hp hq
