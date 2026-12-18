import OMAReductions.R_oeis_a072217_R1
namespace OMA.F1A072217H1
open OMA.S_oeis_a072217

/-- Decimal digits with explicit fuel (kernel-evaluable). -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [dg]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [dg]
    · have h' : n / 10 < 10 ^ f := by
        rw [pow_succ] at h
        omega
      rw [dg, if_neg hn, dg_eq f (n / 10) h',
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]

def st (m : ℕ) : ℕ := m + Nat.ofDigits 10 (dg 120 m).reverse

theorem step_eq (m : ℕ) (h : m < 10 ^ 120) : step m = st m := by
  unfold step st
  rw [dg_eq 120 m h]

theorem isPal_iff (m : ℕ) (h : m < 10 ^ 120) : IsPal m ↔ (dg 120 m).reverse = dg 120 m := by
  unfold IsPal
  rw [dg_eq 120 m h]

theorem takes (N k : ℕ) (hk : 1 ≤ k)
    (hb : ∀ x ∈ List.iterate st N (k + 1), x < 10 ^ 120)
    (hpal : (dg 120 (st^[k] N)).reverse = dg 120 (st^[k] N))
    (hnot : ∀ x ∈ List.iterate st (st N) (k - 1), (dg 120 x).reverse ≠ dg 120 x) :
    TakesSteps N k := by
  have hb' : ∀ j ≤ k, st^[j] N < 10 ^ 120 := fun j hj =>
    hb _ (List.mem_iterate.2 ⟨j, by omega, rfl⟩)
  have e : ∀ j ≤ k, step^[j] N = st^[j] N := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        step_eq _ (hb' j (by omega))]
  refine ⟨hk, ?_, fun j hj1 hjk => ?_⟩
  · rw [e k le_rfl, isPal_iff _ (hb' k le_rfl)]
    exact hpal
  · rw [e j hjk.le, isPal_iff _ (hb' j hjk.le)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    exact hnot _ (List.mem_iterate.2 ⟨i, by omega, rfl⟩)

theorem len_eq (N n : ℕ) (h : N < 10 ^ 120) (hl : (dg 120 N).length = n) :
    (Nat.digits 10 N).length = n := by
  rw [← dg_eq 120 N h]
  exact hl


theorem c1 : ∃ N : ℕ, (Nat.digits 10 N).length = 1 ∧ TakesSteps N (a 1) :=
  ⟨5, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c2 : ∃ N : ℕ, (Nat.digits 10 N).length = 2 ∧ TakesSteps N (a 2) :=
  ⟨89, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c3 : ∃ N : ℕ, (Nat.digits 10 N).length = 3 ∧ TakesSteps N (a 3) :=
  ⟨187, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c4 : ∃ N : ℕ, (Nat.digits 10 N).length = 4 ∧ TakesSteps N (a 4) :=
  ⟨1297, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c5 : ∃ N : ℕ, (Nat.digits 10 N).length = 5 ∧ TakesSteps N (a 5) :=
  ⟨10911, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c6 : ∃ N : ℕ, (Nat.digits 10 N).length = 6 ∧ TakesSteps N (a 6) :=
  ⟨150296, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c7 : ∃ N : ℕ, (Nat.digits 10 N).length = 7 ∧ TakesSteps N (a 7) :=
  ⟨9008299, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c8 : ∃ N : ℕ, (Nat.digits 10 N).length = 8 ∧ TakesSteps N (a 8) :=
  ⟨15002893, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c9 : ∃ N : ℕ, (Nat.digits 10 N).length = 9 ∧ TakesSteps N (a 9) :=
  ⟨140669390, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c10 : ∃ N : ℕ, (Nat.digits 10 N).length = 10 ∧ TakesSteps N (a 10) :=
  ⟨1005499526, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c11 : ∃ N : ℕ, (Nat.digits 10 N).length = 11 ∧ TakesSteps N (a 11) :=
  ⟨10087799570, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c12 : ∃ N : ℕ, (Nat.digits 10 N).length = 12 ∧ TakesSteps N (a 12) :=
  ⟨100205989100, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c13 : ∃ N : ℕ, (Nat.digits 10 N).length = 13 ∧ TakesSteps N (a 13) :=
  ⟨1600005969190, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c14 : ∃ N : ℕ, (Nat.digits 10 N).length = 14 ∧ TakesSteps N (a 14) :=
  ⟨10006069595350, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c15 : ∃ N : ℕ, (Nat.digits 10 N).length = 15 ∧ TakesSteps N (a 15) :=
  ⟨100120849299260, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c16 : ∃ N : ℕ, (Nat.digits 10 N).length = 16 ∧ TakesSteps N (a 16) :=
  ⟨1030020097997900, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c17 : ∃ N : ℕ, (Nat.digits 10 N).length = 17 ∧ TakesSteps N (a 17) :=
  ⟨10442000392399960, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem c18 : ∃ N : ℕ, (Nat.digits 10 N).length = 18 ∧ TakesSteps N (a 18) :=
  ⟨100000102969496650, len_eq _ _ (by norm_num) (by decide +kernel),
    takes _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem H1_holds : OMA.R_oeis_a072217_R1.H1 := by
  intro n hn1 hn18
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18

end OMA.F1A072217H1

theorem OMA.solution : OMA.R_oeis_a072217_R1.H1 := OMA.F1A072217H1.H1_holds
