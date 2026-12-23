import OMAReductions.R_oeis_a164735_R1_H2_R1
import Mathlib

open Nat List Multiset Fin Matrix
/-!
# oeis-a164735.R1.H2.R1.H2

Forward verification of the three explicit period-three Kaprekar digit-histogram families.
For each phase histogram (parameters `a b c`), the Kaprekar difference is computed as an
explicit digit word built from runs `List.replicate k d`; the subtraction identity is checked
over `ℚ` using `9 * ofDigits (replicate k d) + d = d * 10 ^ k`, and the digit counts of each
word give the next phase.
-/


namespace OMA.Sol_oeis_a164735_R1_H2_R1_H2
open OMA.S_oeis_a164735

def zz (k d : ℕ) : List ℕ := List.replicate k d

theorem run_nat (k d : ℕ) : 9 * Nat.ofDigits 10 (zz k d) + d = d * 10 ^ k := by
  induction k with
  | zero => simp [zz]
  | succ k ih =>
    rw [zz, List.replicate_succ, ofDigits_cons]
    rw [zz] at ih
    calc 9 * (d + 10 * Nat.ofDigits 10 (List.replicate k d)) + d
        = 10 * (9 * Nat.ofDigits 10 (List.replicate k d) + d) := by ring
      _ = d * 10 ^ (k + 1) := by rw [ih]; ring

theorem run_q (k d : ℕ) : Nat.ofDigits (10:ℚ) (zz k d) = d * (10 ^ k - 1) / 9 := by
  have h2 : ((9 * Nat.ofDigits 10 (zz k d) + d : ℕ) : ℚ) = ((d * 10 ^ k : ℕ) : ℚ) := by
    rw [run_nat]
  push_cast at h2
  rw [eq_div_iff (by norm_num)]
  linarith

theorem run_count (k d i : ℕ) : (zz k d).count i = if d = i then k else 0 := by
  simp [zz, List.count_replicate]

theorem run_length (k d : ℕ) : (zz k d).length = k := by simp [zz]

theorem run_mem {k d x : ℕ} (h : x ∈ zz k d) : x = d := by
  simp [zz] at h; exact h.2

theorem run_reverse (k d : ℕ) : (zz k d).reverse = zz k d := by simp [zz]

def asc (h : Fin 10 → ℕ) : List ℕ :=
  zz (h 0) 0 ++ zz (h 1) 1 ++ zz (h 2) 2 ++ zz (h 3) 3 ++ zz (h 4) 4 ++
  zz (h 5) 5 ++ zz (h 6) 6 ++ zz (h 7) 7 ++ zz (h 8) 8 ++ zz (h 9) 9

theorem pw_run (k d : ℕ) (l : List ℕ) (hd : ∀ x ∈ l, d ≤ x) (hl : l.Pairwise (· ≤ ·)) :
    (zz k d ++ l).Pairwise (· ≤ ·) := by
  refine pairwise_append.2 ⟨by simp [zz, pairwise_replicate], hl, ?_⟩
  intro x hx y hy
  rw [run_mem hx]; exact hd y hy

theorem sort_eq (h : Fin 10 → ℕ) :
    (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·) = asc h := by
  apply Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _)
  · simp only [asc, List.append_assoc]
    repeat' apply pw_run
    all_goals first
      | (intro x hx; simp only [zz, mem_append, List.mem_replicate] at hx; omega)
      | (simp [zz])
  · rw [← coe_eq_coe, Multiset.sort_eq]
    simp only [sum_univ_succ, sum_univ_zero, asc, zz, List.append_assoc,
      ← coe_add, coe_replicate]
    simp [add_assoc]


def Out (h : Fin 10 → ℕ) : ℕ :=
  let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse

def Stp (h : Fin 10 → ℕ) (i : Fin 10) : ℕ := (digits 10 (Out h)).count i.val

def Live (n : ℕ) (h : Fin 10 → ℕ) : Prop :=
  Stp (Stp (Stp h))=h ∧ Stp h≠h ∧
    numDigits (Out (Stp (Stp h)))=n ∧ numDigits (Out h)=n ∧ numDigits (Out (Stp h))=n

theorem phase (h : Fin 10 → ℕ) (L : List ℕ)
    (hk : Nat.ofDigits 10 (asc h) = Nat.ofDigits 10 (asc h).reverse + Nat.ofDigits 10 L)
    (hlt : ∀ x ∈ L, x < 10) (hne : L ≠ []) (hlast : L.getLast hne ≠ 0) :
    Out h = Nat.ofDigits 10 L ∧ digits 10 (Out h) = L ∧ numDigits (Out h) = L.length := by
  have ho : Out h = Nat.ofDigits 10 L := by
    simp only [Out, sort_eq]; omega
  have hd : digits 10 (Out h) = L := by
    rw [ho]; exact digits_ofDigits 10 (by norm_num) L hlt (fun _ => hlast)
  refine ⟨ho, hd, ?_⟩
  have h0 : Out h ≠ 0 := by
    intro h0; rw [h0, digits_zero] at hd; exact hne hd.symm
  simp [numDigits, h0, hd]

def P0 (a b c : ℕ) : Fin 10 → ℕ := ![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0]
def P1 (a b c : ℕ) : Fin 10 → ℕ := ![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0]
def P2 (a b c : ℕ) : Fin 10 → ℕ := ![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]

def L0 (a b c : ℕ) : List ℕ :=
  zz (a+1) 2 ++ zz (b+1) 6 ++ zz 1 7 ++ zz (c+1) 8 ++ zz 1 0 ++ zz c 1 ++ zz 1 2 ++
    zz (b+1) 3 ++ zz a 7 ++ [8]
def L1 (a b c : ℕ) : List ℕ :=
  zz (c+1) 2 ++ zz 1 3 ++ zz (a+1) 4 ++ zz (b+1) 6 ++ zz 1 2 ++ zz b 3 ++ zz (a+1) 5 ++
    zz 1 6 ++ zz c 7 ++ [8]
def L2 (a b c : ℕ) : List ℕ :=
  zz (c+1) 4 ++ zz 1 5 ++ zz (b+1) 6 ++ zz (a+1) 8 ++ zz 1 0 ++ zz a 1 ++ zz (b+1) 3 ++
    zz 1 4 ++ zz c 5 ++ [6]

theorem key0 (a b c : ℕ) : Nat.ofDigits 10 (asc (P0 a b c)) =
    Nat.ofDigits 10 (asc (P0 a b c)).reverse + Nat.ofDigits 10 (L0 a b c) := by
  simp only [asc, P0, L0, reverse_append, run_reverse, reverse_cons, reverse_nil,
    ofDigits_append, length_append, run_length, cons_val_zero,
    cons_val_one, cons_val, ofDigits_cons, ofDigits_nil, length_cons,
    length_nil, nil_append, ofDigits_singleton]
  apply cast_injective (R := ℚ)
  push_cast
  simp only [run_q]
  push_cast
  ring

theorem key1 (a b c : ℕ) : Nat.ofDigits 10 (asc (P1 a b c)) =
    Nat.ofDigits 10 (asc (P1 a b c)).reverse + Nat.ofDigits 10 (L1 a b c) := by
  simp only [asc, P1, L1, reverse_append, run_reverse, reverse_cons, reverse_nil,
    ofDigits_append, length_append, run_length, cons_val_zero,
    cons_val_one, cons_val, ofDigits_cons, ofDigits_nil, length_cons,
    length_nil, nil_append, ofDigits_singleton]
  apply cast_injective (R := ℚ)
  push_cast
  simp only [run_q]
  push_cast
  ring

theorem key2 (a b c : ℕ) : Nat.ofDigits 10 (asc (P2 a b c)) =
    Nat.ofDigits 10 (asc (P2 a b c)).reverse + Nat.ofDigits 10 (L2 a b c) := by
  simp only [asc, P2, L2, reverse_append, run_reverse, reverse_cons, reverse_nil,
    ofDigits_append, length_append, run_length, cons_val_zero,
    cons_val_one, cons_val, ofDigits_cons, ofDigits_nil, length_cons,
    length_nil, nil_append, ofDigits_singleton]
  apply cast_injective (R := ℚ)
  push_cast
  simp only [run_q]
  push_cast
  ring

theorem out0 (a b c : ℕ) : Out (P0 a b c) = Nat.ofDigits 10 (L0 a b c) ∧
    digits 10 (Out (P0 a b c)) = L0 a b c ∧ numDigits (Out (P0 a b c)) = (L0 a b c).length := by
  refine phase _ _ (key0 a b c) ?_ (by simp [L0]) (by simp [L0])
  intro x hx
  simp only [L0, zz, mem_append, List.mem_replicate, List.mem_singleton] at hx
  omega

theorem stp0 (a b c : ℕ) : Stp (P0 a b c) = P1 a b c := by
  funext i
  simp only [Stp, (out0 a b c).2.1]
  fin_cases i <;> simp [L0, P1, count_append, run_count] <;> try omega

theorem nd0 (a b c : ℕ) : numDigits (Out (P0 a b c)) = 8 + 2 * (a + b + c) := by
  rw [(out0 a b c).2.2]
  simp [L0, run_length]
  omega

theorem out1 (a b c : ℕ) : Out (P1 a b c) = Nat.ofDigits 10 (L1 a b c) ∧
    digits 10 (Out (P1 a b c)) = L1 a b c ∧ numDigits (Out (P1 a b c)) = (L1 a b c).length := by
  refine phase _ _ (key1 a b c) ?_ (by simp [L1]) (by simp [L1])
  intro x hx
  simp only [L1, zz, mem_append, List.mem_replicate, List.mem_singleton] at hx
  omega

theorem stp1 (a b c : ℕ) : Stp (P1 a b c) = P2 a b c := by
  funext i
  simp only [Stp, (out1 a b c).2.1]
  fin_cases i <;> simp [L1, P2, count_append, run_count] <;> try omega

theorem nd1 (a b c : ℕ) : numDigits (Out (P1 a b c)) = 8 + 2 * (a + b + c) := by
  rw [(out1 a b c).2.2]
  simp [L1, run_length]
  omega

theorem out2 (a b c : ℕ) : Out (P2 a b c) = Nat.ofDigits 10 (L2 a b c) ∧
    digits 10 (Out (P2 a b c)) = L2 a b c ∧ numDigits (Out (P2 a b c)) = (L2 a b c).length := by
  refine phase _ _ (key2 a b c) ?_ (by simp [L2]) (by simp [L2])
  intro x hx
  simp only [L2, zz, mem_append, List.mem_replicate, List.mem_singleton] at hx
  omega

theorem stp2 (a b c : ℕ) : Stp (P2 a b c) = P0 a b c := by
  funext i
  simp only [Stp, (out2 a b c).2.1]
  fin_cases i <;> simp [L2, P0, count_append, run_count] <;> try omega

theorem nd2 (a b c : ℕ) : numDigits (Out (P2 a b c)) = 8 + 2 * (a + b + c) := by
  rw [(out2 a b c).2.2]
  simp [L2, run_length]
  omega

theorem ne01 (a b c : ℕ) : P0 a b c ≠ P1 a b c := by
  intro h; have := congrFun h 2; simp [P0, P1] at this
theorem ne12 (a b c : ℕ) : P1 a b c ≠ P2 a b c := by
  intro h; have := congrFun h 0; simp [P1, P2] at this
theorem ne20 (a b c : ℕ) : P2 a b c ≠ P0 a b c := by
  intro h; have := congrFun h 0; simp [P0, P2] at this

theorem h2_main : ∀ a b c : ℕ,
  let n := 8+2*(a+b+c)
  let output (h : Fin 10 → ℕ) :=
    let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
    Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
  let step (h : Fin 10 → ℕ) (i : Fin 10) := (digits 10 (output h)).count i.val
  let live (h : Fin 10 → ℕ) := step (step (step h))=h ∧ step h≠h ∧
    numDigits (output (step (step h)))=n ∧ numDigits (output h)=n ∧ numDigits (output (step h))=n
  ∀ h : Fin 10 → ℕ,
    (h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]) → live h := by
  intro a b c
  show ∀ h : Fin 10 → ℕ, (h = P0 a b c ∨ h = P1 a b c ∨ h = P2 a b c) →
    Live (8+2*(a+b+c)) h
  rintro h (rfl|rfl|rfl)
  · exact ⟨by rw [stp0, stp1, stp2], by rw [stp0]; exact (ne01 a b c).symm,
      by rw [stp0, stp1, nd2], nd0 a b c, by rw [stp0, nd1]⟩
  · exact ⟨by rw [stp1, stp2, stp0], by rw [stp1]; exact (ne12 a b c).symm,
      by rw [stp1, stp2, nd0], nd1 a b c, by rw [stp1, nd2]⟩
  · exact ⟨by rw [stp2, stp0, stp1], by rw [stp2]; exact (ne20 a b c).symm,
      by rw [stp2, stp0, nd1], nd2 a b c, by rw [stp2, nd0]⟩

end OMA.Sol_oeis_a164735_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a164735_R1_H2_R1.H2 :=
  OMA.Sol_oeis_a164735_R1_H2_R1_H2.h2_main
