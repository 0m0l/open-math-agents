import OMAStatements.S_oeis_a336759
import Mathlib

/-!
OEIS A336759. The original proof in PR #24586 compares counts of subset sums.
Here an explicit sum of n strings of nines has minimum representation length n.
Multiplying a repdigit by nine and adding its digit leaves a single decimal place.
A shorter representation would miss an entire block of places, across which
the small positive correction cannot carry.
-/

namespace RepdigitBlocks
open Finset OMA.S_oeis_a336759

private theorem nines (l : ℕ) : 9 * repunit l + 1 = 10 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [repunit, pow_succ, ← ih]; ring

/-- A number just below a multiple of a large decimal power needs many repdigits. -/
private theorem lower_bound (n b m : ℕ) (hb : 0 < b) (hw : 18*n < 10^b)
    (hm : 10^(n*b) ∣ m+n) (s : Finset ℕ) (hs : Decomposition m s) : n ≤ s.card := by
  classical
  by_contra! h
  choose! d l _ hd _ he using hs.1
  obtain ⟨j, hj, gap⟩ := exists_mem_notMem_of_card_lt_card
    (s := s.image (fun x => l x / b)) (t := range n) (by simpa using card_image_le.trans_lt h)
  have hjn := mem_range.mp hj
  let low x := if l x / b < j then d x * 10^(l x) else 0
  let M := 10^(j*b+b)
  have hmod : (9*m + ∑ x ∈ s, d x) ≡ (∑ x ∈ s, low x) [MOD M] := by
    rw [← hs.2, mul_sum, ← sum_add_distrib]
    apply Nat.ModEq.sum
    intro x hx
    have e : 9*x + d x = d x * 10^(l x) := by
      calc
        _ = 9*(d x * repunit (l x)) + d x := congrArg (fun y => 9*y+d x) (he x hx)
        _ = d x * 10^(l x) := by rw [← nines]; ring
    rw [e]
    by_cases small : l x / b < j
    · simp only [low, if_pos small]
      rfl
    · have ne : l x / b ≠ j := fun eq => gap (mem_image.mpr ⟨x,hx,eq⟩)
      have hlen := (Nat.le_div_iff_mul_le hb).mp (show j+1 ≤ l x / b by omega)
      simp only [low, if_neg small]
      apply Nat.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_right (pow_dvd_pow 10 (by simpa [Nat.add_mul] using hlen)) _
  have ds : ∑ x ∈ s, d x ≤ 9*s.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := s) hd
  have ls : ∑ x ∈ s, low x ≤ s.card * (9*10^(j*b)) := by
    calc
      _ ≤ ∑ _x ∈ s, 9*10^(j*b) := by
        apply sum_le_sum
        intro x hx
        dsimp [low]
        split_ifs with small
        · exact Nat.mul_le_mul (hd x hx)
            (Nat.pow_le_pow_right (by decide) ((Nat.div_lt_iff_lt_mul hb).mp small).le)
        · omega
      _ = _ := by simp
  let c := 9*n - ∑ x ∈ s, d x
  have hc : 0 < c := by dsimp [c]; omega
  have eq : 9*m + (∑ x ∈ s, d x) + c = 9*(m+n) := by dsimp [c]; omega
  have div : M ∣ 9*(m+n) := dvd_mul_of_dvd_right
    ((pow_dvd_pow 10 (show j*b+b ≤ n*b by nlinarith)).trans hm) _
  have hm' := (hmod.add_right c).symm
  rw [eq] at hm'
  have dle := Nat.le_of_dvd (show 0 < (∑ x ∈ s, low x)+c by omega)
    (Nat.modEq_zero_iff_dvd.mp (hm'.trans (Nat.modEq_zero_iff_dvd.mpr div)))
  have hp : 0 < 10^(j*b) := by positivity
  have bound := Nat.mul_lt_mul_of_pos_right hw hp
  dsimp [M] at dle
  rw [pow_add] at dle
  have cle : c ≤ 9*n := Nat.sub_le _ _
  nlinarith [Nat.mul_le_mul_right (9*10^(j*b)) h.le,
    Nat.mul_le_mul_left (9*n) (show 1 ≤ 10^(j*b) by omega)]

theorem construct (n : ℕ) (hn : 1 ≤ n) :
    ∃ m s, 0 < m ∧ Decomposition m s ∧ s.card = n ∧
      ∀ t, Decomposition m t → n ≤ t.card := by
  let b := Nat.log 10 (18*n) + 1
  let v i := 9 * repunit (n*b+i+1)
  have inj : Function.Injective v := by
    intro i j hij
    have e := congrArg (· + 1) hij
    change 9 * repunit _ + 1 = 9 * repunit _ + 1 at e
    simp only [nines, Nat.pow_right_inj (by decide : 1 < 10)] at e
    omega
  let s := (range n).image v
  let m := ∑ x ∈ s, x
  have sumv : m = ∑ i ∈ range n, v i := sum_image (fun _ _ _ _ eq => inj eq)
  have hpow : m+n = ∑ i ∈ range n, 10^(n*b+i+1) := by
    rw [sumv]
    simp [← nines, v, sum_add_distrib]
  have hm : 10^(n*b) ∣ m+n := by
    rw [hpow]
    exact Finset.dvd_sum fun i _ => pow_dvd_pow 10 (by omega)
  have rep : Decomposition m s := by
    refine ⟨?_, rfl⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨9, n*b+i+1, by decide, by decide, by omega, rfl⟩
  have pos : 0 < m := by
    have h0 := single_le_sum (f := v) (fun i _ => Nat.zero_le (v i)) (mem_range.mpr hn : 0 ∈ range n)
    rw [sumv]
    exact lt_of_lt_of_le (by dsimp [v, repunit]; omega) h0
  exact ⟨m, s, pos, rep, (card_image_of_injective _ inj).trans (card_range _),
    lower_bound n b m (Nat.zero_lt_succ _) (Nat.lt_pow_succ_log_self (by decide) _) hm⟩
end RepdigitBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a336759.main := by
  intro n hn
  obtain ⟨m,s,hm,hs,_,minimal⟩ := RepdigitBlocks.construct n hn
  exact ⟨m, hm, ⟨s,hs⟩, minimal⟩
