import OMAReductions.R_oeis_a247225_R2

-- Step oeis-a247225.R2.H2: hypothesis H2 of reduction oeis-a247225.R2
-- Credit: @pankajarm

namespace OMA.P_oeis_a247225_R2_H2

open OMA.S_oeis_a247225

private def isLegalB (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && !l.contains m && decide (1 < Nat.gcd m (l.getD 2 0)) &&
    decide (Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1)

private lemma isLegalB_iff (l : List ℕ) (m : ℕ) :
    isLegalB l m = true ↔
      0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
        Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1 := by
  simp [isLegalB, and_assoc]

private lemma next_eq_of_check {l : List ℕ} {m : ℕ}
    (hm : isLegalB l m = true)
    (hmin : (List.range m).all (fun k => !isLegalB l k) = true) :
    next l = m := by
  have hm' := (isLegalB_iff l m).mp hm
  apply le_antisymm
  · exact Nat.sInf_le hm'
  · apply le_csInf ⟨m, hm'⟩
    intro k hk
    by_contra hlt
    have hk' : k < m := Nat.lt_of_not_ge hlt
    have hall := List.all_eq_true.mp hmin k (List.mem_range.mpr hk')
    have hleg := (isLegalB_iff l k).mpr hk
    simp [hleg] at hall

private def checkChain : List ℕ → List ℕ → Bool
  | [], _ => true
  | m :: ms, l =>
    isLegalB l m && (List.range m).all (fun k => !isLegalB l k) && checkChain ms (m :: l)

private lemma terms_of_checkChain :
    ∀ (ms : List ℕ) (k : ℕ) (l : List ℕ),
      terms k = l →
      checkChain ms l = true →
      ∀ j ≤ ms.length, terms (k + j) = (ms.take j).reverse ++ l
  | [], k, l, hl, _, j, hj => by
    simp only [List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hl
  | m :: ms, k, l, hl, hc, j, hj => by
    simp only [checkChain, Bool.and_eq_true] at hc
    obtain ⟨⟨hm, hmin⟩, hrest⟩ := hc
    have hstep : terms (k + 1) = m :: l := by
      rw [terms, hl, next_eq_of_check hm hmin]
    cases j with
    | zero => simpa using hl
    | succ j' =>
      have hj' : j' ≤ ms.length := by
        simp only [List.length_cons] at hj
        omega
      have ih := terms_of_checkChain ms (k + 1) (m :: l) hstep hrest j' hj'
      have heq : k + (j' + 1) = (k + 1) + j' := by omega
      rw [heq, ih]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

private def seq21 : List ℕ :=
  [4, 9, 25, 8, 21, 55, 16, 7, 11, 6, 35, 121, 12, 49, 143, 10, 63, 13, 20, 27, 91]

private lemma checkChain_seq21 : checkChain seq21 [5, 3, 2, 1] = true := by decide

private lemma terms_eq (k : ℕ) (hk : k ≤ 21) :
    terms k = (seq21.take k).reverse ++ [5, 3, 2, 1] := by
  have h := terms_of_checkChain seq21 0 [5, 3, 2, 1] rfl checkChain_seq21 k (by simpa [seq21] using hk)
  simpa using h

private def checkWitness (l : List ℕ) (e : ℕ) : Bool :=
  decide (0 < e) && decide (e % 2 = 0) && !l.contains e &&
    decide (Nat.gcd e (l.getD 0 0 * l.getD 1 0) = 1) &&
    (List.range (e + 1)).all (fun o =>
      !(decide (o % 2 = 1) && !l.contains o &&
        decide (1 < Nat.gcd o (l.getD 2 0)) &&
        decide (Nat.gcd o (l.getD 0 0 * l.getD 1 0) = 1)))

private lemma witness_of_check {l : List ℕ} {e : ℕ} (hc : checkWitness l e = true) :
    ∀ o : ℕ, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      Nat.Coprime o (l.getD 0 0 * l.getD 1 0) →
      ∃ e' : ℕ, 0 < e' ∧ Even e' ∧ e' < o ∧ e' ∉ l ∧
        Nat.Coprime e' (l.getD 0 0 * l.getD 1 0) := by
  simp only [checkWitness, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpos, heven⟩, hmem⟩, hcop⟩, hall⟩ := hc
  have hmem' : e ∉ l := by simpa using hmem
  intro o ho hno hgcd hocop
  refine ⟨e, hpos, Nat.even_iff.mpr heven, ?_, hmem', hcop⟩
  by_contra hle
  have ho_le : o < e + 1 := by omega
  have hbad := List.all_eq_true.mp hall o (List.mem_range.mpr ho_le)
  have hodd : o % 2 = 1 := Nat.odd_iff.mp ho
  have hocop' : Nat.gcd o (l.getD 0 0 * l.getD 1 0) = 1 := hocop
  have hnoB : l.contains o = false := by simpa using hno
  simp only [hodd, hnoB, hgcd, hocop', decide_true, Bool.not_false, Bool.and_true,
    Bool.not_true] at hbad
  exact Bool.false_ne_true hbad

private def witnesses : List ℕ := [4, 8, 16, 6, 12, 10, 20, 22]

private lemma all_cases_ok :
    (List.range 8).all (fun r =>
      checkWitness ((seq21.take (3 * r)).reverse ++ [5, 3, 2, 1]) (witnesses.getD r 0)) = true := by
  decide

end OMA.P_oeis_a247225_R2_H2

theorem OMA.solution : OMA.R_oeis_a247225_R2.H2 := by
  intro r hr
  dsimp only
  rw [OMA.P_oeis_a247225_R2_H2.terms_eq (3 * r) (by omega)]
  intro _
  have hok := List.all_eq_true.mp OMA.P_oeis_a247225_R2_H2.all_cases_ok r (List.mem_range.mpr hr)
  exact OMA.P_oeis_a247225_R2_H2.witness_of_check hok
