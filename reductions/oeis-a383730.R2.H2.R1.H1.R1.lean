import OMAReductions.R_oeis_a383730_R2_H2_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A383730
The walk is only used at triangular times. The nominal clock is
computed by orienting it with the sign of the next step.
-/
namespace OMA.R_oeis_a383730_R2_H2_R1_H1_R1
open OMA.S_oeis_a383730 Finset

def H1 : Prop := ∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
    K * (m+1) < (pre (m*(m+1)/2)).toFinset.card

def H2 : Prop :=
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  ∀ m n : ℕ, m*(m+1)/2 ≤ n → n < (m+1)*(m+1+1)/2 → (P n).natAbs ≤ 2*(m+1)

lemma blocks :
  let T := fun m : ℕ => m*(m+1)/2
  StrictMono T ∧ ∀ n, ∃ m, T m ≤ n ∧ n < T (m+1) := by
  intro T
  have step (m : ℕ) : T (m+1) = T m + (m+1) := by
    unfold T
    rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
    omega

  have inc : StrictMono T :=
    strictMono_nat_of_lt_succ (fun m => by rw [step]; omega)
  refine ⟨inc, ?_⟩
  intro n
  let m := Nat.findGreatest (fun k => T k ≤ n) n
  refine ⟨m, Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n)
    (by simp [T]), ?_⟩
  by_contra! h
  have up : m+1 ≤ n := (inc.id_le _).trans h
  exact (Nat.not_succ_le_self m) (Nat.le_findGreatest (P := fun k => T k ≤ n) up h)

lemma clock : H2 := by
  let T := fun m : ℕ => m*(m+1)/2
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  let Y := fun n : ℕ => P n * (-1)^n
  have inc : StrictMono T := blocks.1
  have step (m : ℕ) : T (m+1) = T m + (m+1) := by
    unfold T
    rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring]
    omega
  have reset (m r : ℕ) (h : r ≤ m) : t (T m+r+1) = r+1 := by
    have e : Nat.findGreatest (fun k => k*(k+1)/2 < T m+r+1) (T m+r+1) = m := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨le_trans (inc.id_le m) (by omega), fun _ => ?_, ?_⟩
      · change T m < _
        omega
      intro k hk _ bad
      change T k < _ at bad
      have u := inc.monotone (show m+1 ≤ k by omega)
      rw [step] at u
      omega
    unfold t
    rw [e]
    change T m+r+1-T m = r+1
    omega

  have tick (n : ℕ) : Y (n+1) = -Y n - t (n+1) := by
    have g : (-1:ℤ)^n * (-1)^n = 1 := by
      rw [← mul_pow]
      simp
    have u : P (n+1) = P n + (t (n+1) : ℤ) * (-1)^n := by
      unfold P
      rw [sum_range_succ]
    unfold Y
    rw [u, pow_succ, add_mul, ← mul_assoc, mul_assoc (t (n+1) : ℤ),
      ← mul_assoc ((-1:ℤ)^n), g]
    ring

  have within (m r : ℕ) (hr : r ≤ m+1) : Y (T m+r) =
      if r%2 = 0 then Y (T m) - ↑(r/2) else -Y (T m) - ↑(r/2) - 1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, tick, reset m r (by omega), ih (by omega)]
      split_ifs <;> omega

  have boundary (m : ℕ) : Y (T m) =
      if m%4 = 0 then -(↑(m/2) : ℤ) else if m%4 = 1 then -1
      else if m%4 = 2 then -(↑(m/2) : ℤ) - 1 else 0 := by
    induction m with
    | zero => simp [Y,P,T]
    | succ m ih =>
      rw [step, within m (m+1) le_rfl, ih]
      split_ifs <;> omega
  intro m n hn hu
  change T m ≤ n at hn
  change n < T (m+1) at hu
  change (P n).natAbs ≤ 2*(m+1)
  have same : (Y n).natAbs = (P n).natAbs := by
    simp [Y, Int.natAbs_mul, Int.natAbs_pow]
  rw [← same]
  rw [step] at hu
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [within m r (by omega), boundary]
  split_ifs <;> omega

lemma mono_sites : Monotone (fun n => (pre n).toFinset.card) := by
  apply monotone_nat_of_le_succ
  intro n
  apply card_le_card
  intro x hx
  simp only [OMA.R_oeis_a383730_R2_H2_R1.extend, List.mem_toFinset, List.mem_append]
  exact Or.inl (List.mem_toFinset.mp hx)

theorem main : H1 → H2 → OMA.R_oeis_a383730_R2_H2_R1.H1 := by
  intro grow ticks K
  let T := fun m : ℕ => m*(m+1)/2
  let P := fun n : ℕ => ∑ i ∈ range n, (t (i+1) : ℤ) * (-1)^i
  have inc : StrictMono T := blocks.1
  have loc : ∀ n, ∃ m, T m ≤ n ∧ n < T (m+1) := blocks.2
  obtain ⟨M,hM⟩ := grow (K*5)
  refine ⟨T M, fun n hn k hk => ?_⟩
  obtain ⟨m, hm, h⟩ := loc n
  obtain ⟨p, hp, g⟩ := loc k
  have lo : M ≤ m := Nat.le_of_lt_succ (inc.lt_iff_lt.mp (hn.trans_lt h))
  have hi : p ≤ m := Nat.le_of_lt_succ (inc.lt_iff_lt.mp ((hp.trans hk).trans_lt h))
  have u : (P n).natAbs ≤ 2*(m+1) := ticks m n hm h
  have v : (P k).natAbs ≤ 2*(p+1) := ticks p k hp g
  change K*(1+(P n-P k).natAbs) < _
  have z : 1+(P n-P k).natAbs ≤ 5*(m+1) := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left K z)
  rw [← Nat.mul_assoc]
  exact (hM m lo).trans_le (mono_sites hm)

end OMA.R_oeis_a383730_R2_H2_R1_H1_R1
