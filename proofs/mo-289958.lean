import OMAStatements.S_mo_289958

open OMA.S_mo_289958
open scoped ENNReal
open Finset

private def vrow (x i : Fin 5) : ℝ :=
  let n := (x.val + i.val) % 5
  if n = 0 then -1 else if n = 1 then 6 else if n = 2 then 0 else 3

private def wit (k : ℕ) (b : Bool) (x : V k) (i : Fin 5) : ℝ :=
  match x with
  | .inl j => vrow (if b then j * 2 else j) i
  | .inr p => if b ∨ p.2.2 then 0 else 5

private lemma cycleTri (a b c : Fin 5) :
    cycle.Adj a b → cycle.Adj a c → cycle.Adj b c → False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cycle]

private lemma cycleInd (a b c : Fin 5) :
    a ≠ b → a ≠ c → b ≠ c →
    ¬ cycle.Adj a b → ¬ cycle.Adj a c → ¬ cycle.Adj b c → False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cycle]

private lemma tri (k : ℕ) (a b c : V k)
    (hab : (family k).Adj a b) (hac : (family k).Adj a c)
    (hbc : (family k).Adj b c) : False := by
  cases a <;> cases b <;> cases c <;> simp [family, SimpleGraph.sum] at hab hac hbc
  · exact cycleTri _ _ _ hab hac hbc
  · simp [squares] at hab hac hbc
    rename_i a b c
    cases ha : a.2.2 <;> cases hb : b.2.2 <;> cases hc : c.2.2 <;> simp_all

private lemma bounds (k : ℕ) :
    (family k).indepNum ≤ 2 + 2*k ∧ (family k).cliqueNum ≤ 2 := by
  classical
  constructor
  · obtain ⟨s, hs, hcard⟩ := (family k).exists_isNIndepSet_indepNum
    rw [← hcard, ← card_toLeft_add_card_toRight]
    have hl : s.toLeft.card ≤ 2 := by
      by_contra! h
      obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
      exact cycleInd a b c hab hac hbc
        (hs (mem_toLeft.mp ha) (mem_toLeft.mp hb) (by simpa))
        (hs (mem_toLeft.mp ha) (mem_toLeft.mp hc) (by simpa))
        (hs (mem_toLeft.mp hb) (mem_toLeft.mp hc) (by simpa))
    have hr : s.toRight.card ≤ 2*k := by
      have hh := card_le_card_of_injOn (s := s.toRight)
        (t := (univ : Finset (Fin k × Bool))) (fun p => (p.1,p.2.1))
        (by intro p hp; simp)
        (by
          intro p hp q hq he
          have h1 : p.1 = q.1 := congrArg (fun t : Fin k × Bool => t.1) he
          have h2 : p.2.1 = q.2.1 := congrArg (fun t : Fin k × Bool => t.2) he
          by_contra hn
          have h3 : p.2.2 ≠ q.2.2 := by
            intro heq
            exact hn (Prod.ext h1 (Prod.ext h2 heq))
          exact hs (mem_toRight.mp hp) (mem_toRight.mp hq) (by simpa)
            (by exact ⟨h1,h3⟩))
      simpa [mul_comm] using hh
    omega
  · obtain ⟨s, hs, hcard⟩ := (family k).exists_isNClique_cliqueNum
    rw [← hcard]
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
    exact tri k a b c (hs ha hb hab) (hs ha hc hac) (hs hb hc hbc)

private lemma rowOrth (a b : Fin 5) (h : cycle.Adj a b) :
    ∑ i, vrow a i * vrow b i = 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [cycle, vrow, Fin.sum_univ_succ, Fin.val_mul, Fin.val_succ] at *

private lemma rowOrthC (a b : Fin 5) (h : cycleᶜ.Adj a b) :
    ∑ i, vrow (a*2) i * vrow (b*2) i = 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [SimpleGraph.compl_adj, cycle, vrow, Fin.sum_univ_succ, Fin.val_mul, Fin.val_succ] at *

private lemma colSum (k : ℕ) (b : Bool) (i : Fin 5) :
    ∑ x, wit k b x i = if b then 11 else 11 + 10*(k:ℝ) := by
  cases b <;>
    rw [Fintype.sum_sum_type] <;>
    simp only [wit, Bool.false_eq_true, Bool.true_eq, false_or, true_or, if_false, if_true,
      Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
      not_false_eq_true, Finset.sum_singleton] <;>
    fin_cases i <;> norm_num [vrow, Fin.sum_univ_succ, Fin.val_mul, Fin.val_succ] <;> ring

private lemma traceSum (k : ℕ) (b : Bool) :
    ∑ x, ∑ i, (wit k b x i)^2 = if b then 275 else 275 + 250*(k:ℝ) := by
  cases b <;> rw [Fintype.sum_sum_type] <;>
    simp only [wit, Bool.false_eq_true, Bool.true_eq, false_or, true_or, if_false, if_true,
      Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
      not_false_eq_true, Finset.sum_singleton] <;>
    norm_num [vrow, Fin.sum_univ_succ, Fin.val_mul, Fin.val_succ] <;> ring

private lemma lower (k : ℕ) :
    ENNReal.ofReal (11/5 + 2*(k:ℝ)) ≤ theta (family k) := by
  apply le_sSup
  refine ⟨5, wit k false, ?_, ?_, ?_⟩
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact rowOrth _ _ h
    · simp [family, SimpleGraph.sum] at h
    · simp [family, SimpleGraph.sum] at h
    · change x.1 = y.1 ∧ x.2.2 ≠ y.2.2 at h
      cases hx : x.2.2 <;> cases hy : y.2.2 <;> simp_all [wit]
  · rw [traceSum]; simp; positivity
  · simp_rw [colSum]; rw [traceSum]
    simp
    congr 1
    field_simp
    <;> ring

private lemma lowerC (k : ℕ) :
    ENNReal.ofReal (11/5) ≤ theta (family k)ᶜ := by
  apply le_sSup
  refine ⟨5, wit k true, ?_, ?_, ?_⟩
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · have hh : cycleᶜ.Adj x y := by
        simpa [SimpleGraph.compl_adj, family] using h
      simpa [wit] using rowOrthC x y hh
    all_goals simp [wit]
  · rw [traceSum]; norm_num
  · simp_rw [colSum]; rw [traceSum]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_289958.main := by
  intro k hk
  obtain ⟨hi,hc⟩ := bounds k
  have hn : Fintype.card (V k) = 5 + 4*k := by simp [V]; omega
  constructor
  · rw [hn]
    calc
      _ ≤ (2+2*k)*2 := Nat.mul_le_mul hi hc
      _ ≤ _ := by omega
  · calc
      _ < ENNReal.ofReal (11/5 + 2*(k:ℝ)) * ENNReal.ofReal (11/5) := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.natCast_lt_ofReal, hn]
        push_cast
        have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      _ ≤ _ := mul_le_mul' (lower k) (lowerC k)
