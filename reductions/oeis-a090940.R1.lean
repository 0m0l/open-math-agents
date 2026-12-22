import OMAStatements.S_oeis_a090940

/-!
# A090940: well-definedness and recurrence of admissibility

If the greedy rule always returns a new odd prime, and every odd prime which
has not appeared remains admissible after arbitrarily long prefixes, then a
least-missing-prime argument proves that every odd prime appears.
-/

namespace OMA.R_oeis_a090940_R1

open OMA.S_oeis_a090940

/-- The greedy rule always produces a previously unused odd prime. -/
def H1 : Prop :=
  ∀ n : ℕ, (a n).Prime ∧ a n ≠ 2 ∧ a n ∉ prefSeq n

/-- Every odd prime which is still absent occurs, or becomes admissible,
after an arbitrarily long prescribed prefix. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → p ≠ 2 → p ∉ prefSeq n →
    ∃ m : ℕ, n ≤ m ∧
      (p ∈ prefSeq m ∨
        (p ∉ prefSeq m ∧
          (prefSeq m).length + 1 ∣ (prefSeq m).sum + p ∧
          Nat.Prime (((prefSeq m).sum + p) / ((prefSeq m).length + 1))))

lemma mem_prefSeq {p n : ℕ} : p ∈ prefSeq n ↔ ∃ r < n, a r = p := by
  induction n with
  | zero => simp [prefSeq]
  | succ n ih =>
    simp only [prefSeq, List.mem_append, List.mem_singleton, ih, Nat.lt_succ_iff]
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨r, hr, ha⟩ := h
        exact ⟨r, Nat.le_of_lt hr, ha⟩
      · exact ⟨n, le_rfl, by simpa [a] using h.symm⟩
    · rintro ⟨r, hr, ha⟩
      rcases hr.lt_or_eq with hr | rfl
      · exact Or.inl ⟨r, hr, ha⟩
      · exact Or.inr (by simpa [a] using ha.symm)

lemma mem_prefSeq_mono {m n p : ℕ} (hmn : m ≤ n) (hp : p ∈ prefSeq m) :
    p ∈ prefSeq n := by
  obtain ⟨r, hr, ha⟩ := mem_prefSeq.mp hp
  exact mem_prefSeq.mpr ⟨r, hr.trans_le hmn, ha⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090940.main := by
  classical
  intro well recurrent p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hp2
    have gather : ∀ s : Finset ℕ, (∀ q ∈ s, ∃ n, a n = q) →
        ∃ N, ∀ q ∈ s, q ∈ prefSeq N := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp⟩
      | @insert q s hqs ihS =>
        intro h
        obtain ⟨r, hr⟩ := h q (Finset.mem_insert_self q s)
        obtain ⟨N, hN⟩ := ihS fun t ht => h t (Finset.mem_insert_of_mem ht)
        refine ⟨max N (r + 1), ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · apply mem_prefSeq_mono (le_max_right N (r + 1))
          exact mem_prefSeq.mpr ⟨r, Nat.lt_succ_self r, hr⟩
        · exact mem_prefSeq_mono (le_max_left N (r + 1)) (hN t ht)
    obtain ⟨N, hN⟩ := gather ((Finset.range p).filter fun q => q.Prime ∧ q ≠ 2) (by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact ih q (Finset.mem_range.mp hq.1) hq.2.1 hq.2.2)
    by_cases hpN : p ∈ prefSeq N
    · obtain ⟨r, _, hr⟩ := mem_prefSeq.mp hpN
      exact ⟨r, hr⟩
    obtain ⟨m, hNm, hm⟩ := recurrent p N hp hp2 hpN
    rcases hm with hm | ⟨hpm, hdvd, hav⟩
    · obtain ⟨r, _, hr⟩ := mem_prefSeq.mp hm
      exact ⟨r, hr⟩
    have hle : a m ≤ p := by
      unfold a nextTerm
      exact Nat.sInf_le ⟨hp, hp2, hpm, hdvd, hav⟩
    rcases hle.lt_or_eq with hlt | heq
    · have hold : a m ∈ prefSeq N := hN (a m) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt, (well m).1, (well m).2.1⟩)
      exact ((well m).2.2 (mem_prefSeq_mono hNm hold)).elim
    · exact ⟨m, heq⟩

end OMA.R_oeis_a090940_R1
