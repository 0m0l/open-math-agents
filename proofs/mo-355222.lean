import OMAStatements.S_mo_355222

open Filter Topology OMA.S_mo_355222

private lemma tendsto_of_monotoneOn_bddAbove {g : ℕ → ℝ} {A : Set ℕ} {N : ℕ} {C : ℝ}
    (hA : A.Infinite) (hmon : MonotoneOn g (A ∩ Set.Ici N)) (hbdd : ∀ n, g n ≤ C) :
    ∃ l : ℝ, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  let S : Set ℕ := A ∩ Set.Ici N
  have hS_ne : (g '' S).Nonempty := by
    obtain ⟨m, hmA, hmN⟩ := hA.exists_gt N
    exact ⟨g m, m, ⟨hmA, le_of_lt hmN⟩, rfl⟩
  have hS_bdd : BddAbove (g '' S) := ⟨C, by rintro _ ⟨n, _, rfl⟩; exact hbdd n⟩
  let l : ℝ := sSup (g '' S)
  refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨_, ⟨n₀, hn₀S, rfl⟩, hn₀_gt⟩ := exists_lt_of_lt_csSup hS_ne (show l - ε < l by linarith)
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨n₀, fun n hn hnA => ?_⟩
  have hnS : n ∈ S := ⟨hnA, le_trans hn₀S.2 hn⟩
  have hle1 : g n₀ ≤ g n := hmon hn₀S hnS hn
  have hle2 : g n ≤ l := le_csSup hS_bdd ⟨n, hnS, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  constructor
  · intro κ hM f hbdd
    obtain ⟨A, hA_inf, hmono⟩ := hM f
    refine ⟨A, hA_inf, fun α => ?_⟩
    obtain ⟨C, hC⟩ := hbdd α
    obtain ⟨N, hmon | hanti⟩ := hmono α
    · exact tendsto_of_monotoneOn_bddAbove hA_inf hmon fun n => (abs_le.mp (hC n)).2
    · have hmon_neg : MonotoneOn (fun n => -f n α) (A ∩ Set.Ici N) :=
        fun a ha b hb hab => neg_le_neg (hanti ha hb hab)
      obtain ⟨l, hl⟩ := tendsto_of_monotoneOn_bddAbove hA_inf hmon_neg fun n => by
        linarith [(abs_le.mp (hC n)).1]
      exact ⟨-l, by simpa using hl.neg⟩
  · intro hall
    have hM_unit : M Unit := by
      intro f
      let x : ℕ → ℝ := fun n => f n ()
      let P : Set ℕ := {n | ∀ m, n ≤ m → x m ≤ x n}
      by_cases hP : P.Infinite
      · refine ⟨P, hP, fun () => ⟨0, Or.inr ?_⟩⟩
        intro a ha b hb hab
        exact ha.1 b hab
      · rw [Set.not_infinite] at hP
        obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, n ∉ P := by
          by_cases hne : P.Nonempty
          · obtain ⟨M, hM⟩ := hP.bddAbove
            exact ⟨M + 1, fun n hn hnP => by have := hM hnP; omega⟩
          · exact ⟨0, fun n _ hnP => hne ⟨n, hnP⟩⟩
        have hstep : ∀ n ≥ N, ∃ m, n < m ∧ x n < x m := by
          intro n hn
          have hnotP : ¬ ∀ m, n ≤ m → x m ≤ x n := hN n hn
          push Not at hnotP
          obtain ⟨m, hnm, hlt⟩ := hnotP
          refine ⟨m, ?_, hlt⟩
          rcases eq_or_lt_of_le hnm with rfl | hgt
          · exact absurd hlt (lt_irrefl _)
          · exact hgt
        let next : {n : ℕ // N ≤ n} → {m : ℕ // N ≤ m} := fun ⟨n, hn⟩ =>
          let m := Classical.choose (hstep n hn)
          ⟨m, le_trans hn (le_of_lt (Classical.choose_spec (hstep n hn)).1)⟩
        let seq : ℕ → {n : ℕ // N ≤ n} := fun k => next^[k] ⟨N, le_refl N⟩
        let φ : ℕ → ℕ := fun k => (seq k).1
        have hφ_step : ∀ k, φ k < φ (k + 1) ∧ x (φ k) < x (φ (k + 1)) := by
          intro k
          have hspec := Classical.choose_spec (hstep (seq k).1 (seq k).2)
          simpa [φ, seq, Function.iterate_succ_apply', next] using hspec
        have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hφ_step k).1
        have hx_mono : Monotone (x ∘ φ) :=
          monotone_nat_of_le_succ fun k => le_of_lt (hφ_step k).2
        refine ⟨Set.range φ, Set.infinite_range_of_injective hφ_strict.injective,
          fun () => ⟨0, Or.inl ?_⟩⟩
        rintro _ ⟨⟨i, rfl⟩, _⟩ _ ⟨⟨j, rfl⟩, _⟩ hij
        exact hx_mono (hφ_strict.le_iff_le.mp hij)
    have hBW := hall Unit hM_unit
    let f : ℕ → Unit → ℝ := fun n _ => (n : ℝ)
    have hbdd : ∀ n : ℕ, ∃ C : ℝ, ∀ α : Unit, |f n α| ≤ C := fun n =>
      ⟨(n : ℝ), fun _ => by simp [f]⟩
    obtain ⟨A, hA_inf, hconv⟩ := hBW f hbdd
    obtain ⟨l, hl⟩ := hconv ()
    have hev := Metric.tendsto_nhds.mp hl 1 zero_lt_one
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨n, hnA, hnM⟩ := hA_inf.exists_gt (max N (Nat.ceil (|l| + 2)))
    have hnN : N ≤ n := le_trans (le_max_left _ _) (le_of_lt hnM)
    have hn_gt : |l| + 2 < (n : ℝ) := by
      have h1 : Nat.ceil (|l| + 2) < n := lt_of_le_of_lt (le_max_right _ _) hnM
      have h2 : |l| + 2 ≤ (Nat.ceil (|l| + 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (|l| + 2) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h1
      linarith
    have hdist := hN n hnN hnA
    rw [Real.dist_eq, abs_lt] at hdist
    have hl_le : l ≤ |l| := le_abs_self l
    linarith
