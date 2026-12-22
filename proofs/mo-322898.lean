import OMAStatements.S_mo_322898

open OMA.S_mo_322898

namespace OMA.P_mo_322898

theorem und_fst {n : ℕ} (a : Exp n) (l : List (Exp n)) :
    (undominated a l).1 = true ↔ ∀ b ∈ l, ¬ b < a := by
  induction l with
  | nil => simp [undominated]
  | cons b bs ih =>
    simp only [undominated]
    split_ifs with h
    · constructor
      · intro H
        exact absurd H (by simp)
      · intro H
        exact absurd h (H b List.mem_cons_self)
    · simp only [List.mem_cons, forall_eq_or_imp]
      rw [ih]
      exact ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem und_snd {n : ℕ} (a : Exp n) (l : List (Exp n)) :
    (undominated a l).2 ≤ l.length := by
  induction l with
  | nil => simp [undominated]
  | cons b bs ih =>
    simp only [undominated, List.length_cons]
    split_ifs with h
    · simp
    · simp only
      omega

theorem scan_fst {n : ℕ} (pool : List (Exp n)) (l : List (Exp n)) (a : Exp n) :
    a ∈ (scan pool l).1 ↔ a ∈ l ∧ (undominated a pool).1 = true := by
  induction l with
  | nil => simp [scan]
  | cons c cs ih =>
    simp only [scan]
    split_ifs with h
    · rw [List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

theorem scan_snd {n : ℕ} (pool : List (Exp n)) (l : List (Exp n)) :
    (scan pool l).2 ≤ l.length * pool.length := by
  induction l with
  | nil => simp [scan]
  | cons c cs ih =>
    simp only [scan, List.length_cons]
    have h1 := und_snd c pool
    rw [Nat.add_mul, one_mul]
    omega

theorem sum_mono {n : ℕ} {a b : Exp n} (h : b ≤ a) : (∑ i, b i) ≤ ∑ i, a i :=
  Finset.sum_le_sum (fun i _ => h i)

theorem key {n : ℕ} (s : List (Exp n)) :
    ∀ a, a ∈ s → ∃ b, (b ∈ s ∧ ∀ c ∈ s, ¬ c < b) ∧ b ≤ a := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro ha
    by_cases h : ∀ c ∈ s, ¬ c < a
    · exact ⟨a, ⟨ha, h⟩, le_rfl⟩
    · push_neg at h
      obtain ⟨c, hc, hca⟩ := h
      obtain ⟨b, hb, hbc⟩ := ih c hca hc
      exact ⟨b, hb, hbc.trans hca.le⟩

end OMA.P_mo_322898

theorem OMA.solution : type_of% @OMA.S_mo_322898.main := by
  intro n K _ m s
  classical
  intro I
  have hdeg : ∀ a : Exp n, (term K a).totalDegree = ∑ i, a i := by
    intro a
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype]
    intro i
    rfl
  refine ⟨{a | a ∈ s ∧ ∀ b ∈ s, ¬ b < a}, ?_, ?_, ?_, ?_, ?_⟩
  · exact (s.finite_toSet).subset (fun a ha => ha.1)
  · intro a ha
    exact Ideal.subset_span ⟨a, ha.1, rfl⟩
  · intro f hf hf0
    obtain ⟨a, ha, hle⟩ := (MvPolynomial.mem_ideal_span_monomial_image).1 hf (m.degree f)
      ((m.degree_mem_support_iff f).2 hf0)
    obtain ⟨b, hb, hba⟩ := OMA.P_mo_322898.key s a ha
    refine ⟨b, hb, ?_⟩
    rw [MonomialOrder.leadingTerm]
    exact (MvPolynomial.monomial_dvd_monomial).2 ⟨Or.inr (hba.trans hle), one_dvd _⟩
  · intro a ha b hb hab
    by_contra hne
    exact hb.2 a ha.1 (lt_of_le_of_ne hab hne)
  · intro d
    constructor
    · simp only [low]
      refine (OMA.P_mo_322898.scan_snd _ _).trans ?_
      have := List.length_filter_le (fun a : Exp n => decide ((∑ i, a i) ≤ d)) s
      exact Nat.mul_le_mul this this
    · intro a
      simp only [low]
      rw [OMA.P_mo_322898.scan_fst, List.mem_filter, OMA.P_mo_322898.und_fst, hdeg]
      simp only [List.mem_filter, decide_eq_true_eq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨has, had⟩, H⟩
        refine ⟨⟨has, fun b hb hba => H b ⟨hb, ?_⟩ hba⟩, had⟩
        exact (OMA.P_mo_322898.sum_mono hba.le).trans had
      · rintro ⟨⟨has, H⟩, had⟩
        exact ⟨⟨has, had⟩, fun b hb => H b hb.1⟩
