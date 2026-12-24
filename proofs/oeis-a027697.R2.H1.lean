import OMAReductions.R_oeis_a027697_R2
import Mathlib

/-!
# Step H1 of reduction oeis-a027697.R2

Verifies `odious n < evil n` for all `1 ≤ n ≤ 30` with `n ≠ 2`.
Uses structurally recursive trial division `isPrimeB` (proved sound and complete)
together with `Nat.nth_count` to match the filtered lists `odList` and `evList`
up to `373`, then certifies the inequalities by `decide +kernel`.
-/

namespace OMA.R_oeis_a027697_R2_Proof

open OMA.S_oeis_a027697

private def scan (P : ℕ → Bool) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if P d then false else scan P m fuel (d + 1)

private lemma scan_false (P : ℕ → Bool) (m q : ℕ) (hq : q * q ≤ m) (hPq : P q = true) :
    ∀ fuel d, d ≤ q → q < d + fuel → scan P m fuel d = false := by
  intro fuel
  induction fuel with
  | zero => intro d hd hlt; omega
  | succ fuel ih =>
    intro d hd hlt
    have hdd : d * d ≤ q * q := Nat.mul_le_mul hd hd
    have hnot : ¬ m < d * d := by omega
    simp only [scan, hnot, ↓reduceIte]
    by_cases hP : P d = true
    · simp [hP]
    · have hne : d ≠ q := fun h => hP (h ▸ hPq)
      simp only [hP, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega) (by omega)

private lemma scan_true_of_prime {m : ℕ} (hm : m.Prime) :
    ∀ fuel d, 2 ≤ d → scan (fun k => m % k == 0) m fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro d hd
    rw [scan]
    split_ifs with hlt hdvd
    · rfl
    · exfalso
      have hdv : d ∣ m := Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
      rcases hm.eq_one_or_self_of_dvd d hdv with rfl | hdm
      · omega
      · subst hdm
        have hsq : d * d ≤ d := by omega
        have := hm.two_le
        nlinarith
    · exact ih (d + 1) (by omega)

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && scan (fun d => m % d == 0) m m 2

private lemma isPrimeB_iff (m : ℕ) : isPrimeB m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, hscan⟩ := h
    by_contra hnp
    have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hq2 := hq.two_le
    have hsq : m.minFac * m.minFac ≤ m := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqm : m.minFac ≤ m := Nat.minFac_le (by omega)
    have hP : (fun d => m % d == 0) m.minFac = true := by
      simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)]
    have := scan_false (fun d => m % d == 0) m m.minFac hsq hP m 2 hq2 (by omega)
    rw [hscan] at this
    exact absurd this (by decide)
  · intro hm
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hm.two_le, scan_true_of_prime hm m 2 (by omega)⟩

private lemma nth_filter_range {B : ℕ} (pBool : ℕ → Bool) (P : ℕ → Prop)
    (hiff : ∀ x, pBool x = true ↔ P x)
    (i : ℕ) (hi : i < ((List.range B).filter pBool).length) :
    Nat.nth P i = ((List.range B).filter pBool)[i] := by
  classical
  let l := (List.range B).filter pBool
  have hpair : l.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have hpi : l[i] < B ∧ P l[i] := by
    have := List.mem_filter.mp hmem
    exact ⟨List.mem_range.mp this.1, (hiff _).mp this.2⟩
  have hsub : Finset.filter P (Finset.range l[i]) = (l.take i).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hxlt, hxp⟩
      have hxl : x ∈ l := List.mem_filter.mpr ⟨List.mem_range.mpr (lt_trans hxlt hpi.1), (hiff x).mpr hxp⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxl
      have hjlt : j < i := by
        by_contra hji
        have hij : i ≤ j := Nat.le_of_not_lt hji
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact lt_irrefl _ hxlt
        · have := List.pairwise_iff_getElem.mp hpair i j hi hj hlt
          omega
      refine List.mem_iff_getElem.mpr ⟨j, ?_, ?_⟩
      · simp [List.length_take]; omega
      · simp [List.getElem_take]
    · intro hxt
      have hxl : x ∈ l := List.mem_of_mem_take hxt
      have hxp : P x := (hiff x).mp (List.mem_filter.mp hxl).2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxt
      rw [List.getElem_take] at *
      have hjlt : j < i := lt_of_lt_of_le (by rw [List.length_take] at hj; exact hj) (min_le_left _ _)
      exact ⟨List.pairwise_iff_getElem.mp hpair j i (lt_trans hjlt hi) hi hjlt, hxp⟩
  have hcount : Nat.count P l[i] = i := by
    rw [Nat.count_eq_card_filter_range, hsub]
    rw [List.toFinset_card_of_nodup (hpair.nodup.sublist (List.take_sublist _ _))]
    rw [List.length_take, min_eq_left hi.le]
  have hnth := Nat.nth_count hpi.2
  rw [hcount] at hnth
  exact hnth

private def isOdiousB (m : ℕ) : Bool := isPrimeB m && (s2 m % 2 == 1)
private def isEvilB (m : ℕ) : Bool := isPrimeB m && (s2 m % 2 == 0)

private lemma isOdiousB_iff (m : ℕ) :
    isOdiousB m = true ↔ m.Prime ∧ Odd (s2 m) := by
  simp [isOdiousB, isPrimeB_iff, Nat.odd_iff]

private lemma isEvilB_iff (m : ℕ) :
    isEvilB m = true ↔ m.Prime ∧ Even (s2 m) := by
  simp [isEvilB, isPrimeB_iff, Nat.even_iff]

private def odList : List ℕ := (List.range 374).filter isOdiousB
private def evList : List ℕ := (List.range 374).filter isEvilB

private lemma checkOdEv :
    30 ≤ odList.length ∧ 30 ≤ evList.length ∧
    (List.range 30).all (fun i => i == 1 || odList.getD i 0 < evList.getD i 0) = true := by
  decide +kernel

end OMA.R_oeis_a027697_R2_Proof

open OMA.S_oeis_a027697 OMA.R_oeis_a027697_R2_Proof

theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hn30 hn1 hn2
  have hi : n - 1 ∈ List.range 30 := List.mem_range.mpr (by omega)
  rcases checkOdEv with ⟨hodLen, hevLen, hAll⟩
  have hok := List.all_eq_true.mp hAll (n - 1) hi
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  have hne1 : n - 1 ≠ 1 := by omega
  have hlt := hok.resolve_left hne1
  have hiod : n - 1 < odList.length := lt_of_lt_of_le (by omega) hodLen
  have hiev : n - 1 < evList.length := lt_of_lt_of_le (by omega) hevLen
  have hod : odious n = odList[n - 1] :=
    nth_filter_range isOdiousB (fun p => p.Prime ∧ Odd (s2 p)) isOdiousB_iff (n - 1) hiod
  have hev : evil n = evList[n - 1] :=
    nth_filter_range isEvilB (fun p => p.Prime ∧ Even (s2 p)) isEvilB_iff (n - 1) hiev
  rw [hod, hev]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiod, List.getElem?_eq_getElem hiev] using hlt
