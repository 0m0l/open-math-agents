import OMAStatements.S_mo_284006
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

open OMA.S_mo_284006

namespace OMA.P_mo_284006

variable {A : Type*} (E : ElemAlg A) (j k : A)

def odd (n : Nat) : A := fibTerm E.op (2*n+1) j k
def even (n : Nat) : A := fibTerm E.op (2*(n+1)) j k

lemma odd_zero : odd E j k 0 = k := by rfl
lemma even_zero : even E j k 0 = j := by rfl

lemma odd_step (n : Nat) :
    odd E j k (n+1) = E.op (even E j k n) (odd E j k n) := by
  unfold odd even
  rw [show 2*(n+1)+1 = 2*n+3 by omega, show 2*(n+1) = 2*n+2 by omega]
  rw [fibTerm]

lemma even_step (n : Nat) :
    even E j k (n+1) = E.op (odd E j k (n+1)) (even E j k n) := by
  unfold even odd
  rw [show 2*(n+1+1) = (2*n+1)+3 by omega,
      show 2*(n+1)+1 = (2*n+1)+2 by omega,
      show 2*(n+1) = (2*n+1)+1 by omega]
  rw [fibTerm]

lemma crit_pair (h : E.crit j ≤ E.crit k) (n : Nat) :
    E.crit (even E j k n) = E.crit j ∧ E.crit j ≤ E.crit (odd E j k n) := by
  induction n with
  | zero => simpa only [even_zero, odd_zero] using And.intro (rfl : E.crit j = E.crit j) h
  | succ n ih =>
    have hab : E.crit (even E j k n) ≤ E.crit (odd E j k n) := ih.1 ▸ ih.2
    have hs : E.crit (odd E j k n) < E.crit (odd E j k (n+1)) := by
      rw [odd_step]
      exact E.crit_ge _ _ hab
    have hl : E.crit (even E j k n) < E.crit (odd E j k (n+1)) := lt_of_le_of_lt hab hs
    constructor
    · rw [even_step, E.crit_lt _ _ hl, ih.1]
    · exact le_trans ih.2 (Nat.le_of_lt hs)

lemma crit_mono (h : E.crit j ≤ E.crit k) :
    StrictMono (fun n => E.crit (odd E j k n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change E.crit (odd E j k n) < E.crit (odd E j k (n+1))
  rw [odd_step]
  apply E.crit_ge
  rw [(crit_pair E j k h n).1]
  exact (crit_pair E j k h n).2

lemma gen_pair (n : Nat) : InGen E.op j k (even E j k n) ∧ InGen E.op j k (odd E j k n) := by
  induction n with
  | zero =>
    rw [even_zero, odd_zero]
    exact ⟨InGen.genL, InGen.genR⟩
  | succ n ih =>
    have ho : InGen E.op j k (odd E j k (n+1)) := by
      rw [odd_step]
      exact InGen.app ih.1 ih.2
    exact ⟨by rw [even_step]; exact InGen.app ho ih.1, ho⟩

lemma sep (s : Nat → A) (hs : StrictMono (fun n => E.crit (s n))) (N : Nat)
    (i l : Fin (N+1)) (hne : i ≠ l) :
    ¬ E.cong (E.crit (s N)) (s i.val) (s l.val) := by
  intro hc
  have hv : i.val ≠ l.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have h₁ : E.crit (s i.val) < E.crit (s l.val) := hs hlt
    have h₂ : E.crit (s l.val) ≤ E.crit (s N) := hs.monotone (by omega)
    exact (ne_of_lt h₁) (E.cong_crit _ _ _ (lt_of_lt_of_le h₁ h₂) hc)
  · have h₁ : E.crit (s l.val) < E.crit (s i.val) := hs hgt
    have h₂ : E.crit (s i.val) ≤ E.crit (s N) := hs.monotone (by omega)
    exact (ne_of_lt h₁) (E.cong_crit _ _ _ (lt_of_lt_of_le h₁ h₂) (E.cong_symm _ _ _ hc))

def pref : Nat → A
  | 0 => j
  | n+1 => odd E j k n

lemma pref_mono (h : E.crit j < E.crit k) :
    StrictMono (fun n => E.crit (pref E j k n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simpa only [pref, odd_zero] using h
  | succ n =>
    exact crit_mono E j k (Nat.le_of_lt h) (Nat.lt_succ_self n)

lemma pref_gen (n : Nat) : InGen E.op j k (pref E j k n) := by
  cases n with
  | zero => exact InGen.genL
  | succ n => exact (gen_pair E j k n).2

end OMA.P_mo_284006

open OMA.P_mo_284006

theorem OMA.solution : type_of% @OMA.S_mo_284006.main := by
  intro A E j k h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (crit_pair E j k h n).1
  · intro n
    exact crit_mono E j k h (Nat.lt_succ_self n)
  · intro n
    refine ⟨fun i => odd E j k i.val, fun i => (gen_pair E j k i.val).2, ?_⟩
    exact sep E (odd E j k) (crit_mono E j k h) n
  · intro n
    refine ⟨fun i => E.crit (odd E j k i.val), ?_, ?_⟩
    · intro i l he
      exact Fin.ext ((crit_mono E j k h).injective he)
    · intro i
      exact ⟨odd E j k i.val, (gen_pair E j k i.val).2, rfl,
        (crit_mono E j k h).monotone (by omega)⟩
  · intro hlt n
    refine ⟨fun i => pref E j k i.val, fun i => pref_gen E j k i.val, ?_⟩
    exact sep E (pref E j k) (pref_mono E j k hlt) (n+1)
  · exact ⟨(gen_pair E j k 2).2, (crit_pair E j k h 1).1, h,
      crit_mono E j k h (show 0 < 1 by decide),
      crit_mono E j k h (show 1 < 2 by decide)⟩
