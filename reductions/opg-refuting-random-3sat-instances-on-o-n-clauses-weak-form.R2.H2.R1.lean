import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1 of step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2
-- Credit: @MK-Henry
-- The step asks, for every integer density d >= 3, that no polynomial-time refuter exists.
-- A sound refuter must reject every instance in which some assignment leaves at most n/d
-- clauses unsatisfied. So if such instances are a strict majority for infinitely many n,
-- completeness fails and no refuter exists, with no complexity assumption (lemma below).
-- H1, H2, H3 are these machine-free counting statements for d = 3 and 4, d = 5, d = 6.
-- H4 keeps the complexity statement for d >= 7.

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- If the instances within budget are a strict majority for infinitely many `n`,
no refuter exists at density `d`, polynomial-time or not. -/
theorem no_refuter_of_frequently_good (d : ℕ)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)) :
    ¬ ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      (∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ)
        ≤ ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          g (encInst I) = true)).card:ℚ)) := by
  rintro ⟨g, -, sound, prob⟩
  obtain ⟨n, hgood, hacc⟩ := (h.and_eventually prob).exists
  have disj : Disjoint
      (Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool => g (encInst I) = true))
      (Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))) := by
    rw [Finset.disjoint_left]
    intro I hA hG
    have h1 := (Finset.mem_filter.mp hA).2
    rw [sound n I (Finset.mem_filter.mp hG).2] at h1
    exact Bool.false_ne_true h1
  have hle := Finset.card_le_univ
    ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool => g (encInst I) = true)) ∪
      (Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))))
  rw [Finset.card_union_of_disjoint disj] at hle
  have hq : (((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
      g (encInst I) = true)).card : ℚ)) +
      ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) ≤
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) := by
    exact_mod_cast hle
  linarith

/-- Densities 3 and 4: for infinitely many `n`, a strict majority of the instances with `d*n`
clauses has an assignment leaving at most `n/d` clauses unsatisfied. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 4 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

/-- Density 5: the same counting statement. -/
def H2 : Prop :=
  ∀ d : ℕ, d = 5 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

/-- Density 6: the same counting statement. -/
def H3 : Prop :=
  ∀ d : ℕ, d = 6 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

/-- Densities from 7 on: the complexity statement itself. -/
def H4 : Prop :=
  ∀ d : ℕ, 7 ≤ d →
    ¬ ∃ g : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      (∀ (n : ℕ) (I : Fin (d*n) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) → g (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ)
        ≤ ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          g (encInst I) = true)).card:ℚ))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H2 := by
  intro h1 h2 h3 h4 d hd
  by_cases h4' : d ≤ 4
  · exact no_refuter_of_frequently_good d (h1 d hd h4')
  · by_cases h5 : d = 5
    · exact no_refuter_of_frequently_good d (h2 d h5)
    · by_cases h6 : d = 6
      · exact no_refuter_of_frequently_good d (h3 d h6)
      · exact h4 d (by omega)

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1
