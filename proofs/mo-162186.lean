import OMAStatements.S_mo_162186

namespace OMA.S_mo_162186.Proof

open RegularExpression

private lemma regexNodes_symbolRegex (b : Bool) : regexNodes (symbolRegex b) ≤ 3 := by
  cases b <;> decide

private lemma regexNodes_clauseRegex : ∀ {n : ℕ} (clause : Fin n → Bool),
    regexNodes (clauseRegex clause) ≤ 4 * n + 1
  | 0, _ => by simp [clauseRegex, regexNodes]
  | n + 1, clause => by
    simp only [clauseRegex]
    change regexNodes (symbolRegex (clause 0)) +
      regexNodes (clauseRegex (fun i : Fin n => clause i.succ)) + 1 ≤ 4 * (n + 1) + 1
    have h1 := regexNodes_symbolRegex (clause 0)
    have h2 := regexNodes_clauseRegex (fun i : Fin n => clause i.succ)
    omega

private lemma regexNodes_dnfRegex (n : ℕ) (clauses : List (Fin n → Bool)) :
    regexNodes (dnfRegex clauses) ≤ clauses.length * (4 * n + 2) + 1 := by
  induction clauses with
  | nil => simp [dnfRegex, regexNodes]
  | cons c cs ih =>
    simp only [dnfRegex, List.length_cons]
    change regexNodes (clauseRegex c) + regexNodes (dnfRegex cs) + 1 ≤
      (cs.length + 1) * (4 * n + 2) + 1
    have h1 := regexNodes_clauseRegex c
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma mem_matches'_symbolRegex (b : Bool) (w : List Bool) :
    w ∈ (symbolRegex b).matches' ↔ ∃ x : Bool, w = [x] ∧ (b = true → x = true) := by
  cases b
  · simp only [symbolRegex, Bool.false_eq_true, ↓reduceIte, matches'_add, matches'_char,
      Language.mem_add]
    change w = [false] ∨ w = [true] ↔ ∃ x : Bool, w = [x] ∧ (False → x = true)
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl, False.elim⟩
      · exact ⟨true, rfl, False.elim⟩
    · rintro ⟨x, rfl, _⟩
      cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [symbolRegex, ↓reduceIte, matches'_char]
    change w = [true] ↔ ∃ x : Bool, w = [x] ∧ (True → x = true)
    constructor
    · rintro rfl
      exact ⟨true, rfl, fun _ => rfl⟩
    · rintro ⟨x, rfl, hx⟩
      rw [hx trivial]

private lemma mem_matches'_clauseRegex : ∀ {n : ℕ} (clause : Fin n → Bool) (w : List Bool),
    w ∈ (clauseRegex clause).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∀ i : Fin n, clause i = true → a i = true
  | 0, clause, w => by
    change w ∈ (1 : Language Bool) ↔ _
    rw [Language.mem_one]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩
    · rintro ⟨a, rfl, _⟩
      simp
  | n + 1, clause, w => by
    simp only [clauseRegex, matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_matches'_symbolRegex] at hu
      rw [mem_matches'_clauseRegex] at hv
      obtain ⟨x, rfl, hx⟩ := hu
      obtain ⟨a, rfl, ha⟩ := hv
      refine ⟨Fin.cons x a, ?_, ?_⟩
      · simp [List.ofFn_succ]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hx
        · intro j; simpa using ha j
    · rintro ⟨a, rfl, ha⟩
      refine ⟨[a 0], ?_, List.ofFn (fun i : Fin n => a i.succ), ?_, ?_⟩
      · rw [mem_matches'_symbolRegex]
        exact ⟨a 0, rfl, ha 0⟩
      · rw [mem_matches'_clauseRegex]
        exact ⟨fun i => a i.succ, rfl, fun i => ha i.succ⟩
      · simp [List.ofFn_succ]

private lemma mem_matches'_dnfRegex (n : ℕ) (clauses : List (Fin n → Bool)) (w : List Bool) :
    w ∈ (dnfRegex clauses).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧
        ∃ clause ∈ clauses, ∀ i : Fin n, clause i = true → a i = true := by
  induction clauses with
  | nil =>
    simp [dnfRegex]
  | cons c cs ih =>
    simp only [dnfRegex, matches'_add, Language.mem_add, mem_matches'_clauseRegex, ih,
      List.mem_cons]
    constructor
    · rintro (⟨a, rfl, ha⟩ | ⟨a, rfl, cl, hcl, ha⟩)
      · exact ⟨a, rfl, c, Or.inl rfl, ha⟩
      · exact ⟨a, rfl, cl, Or.inr hcl, ha⟩
    · rintro ⟨a, rfl, cl, rfl | hcl, ha⟩
      · exact Or.inl ⟨a, rfl, ha⟩
      · exact Or.inr ⟨a, rfl, cl, hcl, ha⟩

end OMA.S_mo_162186.Proof

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n clauses
  refine ⟨OMA.S_mo_162186.Proof.regexNodes_dnfRegex n clauses, fun word => ?_⟩
  rw [OMA.S_mo_162186.Proof.mem_matches'_dnfRegex]
  constructor
  · rintro ⟨a, rfl, hcl⟩
    refine ⟨a, ⟨rfl, hcl⟩, fun b ⟨hb, _⟩ => ?_⟩
    exact List.ofFn_injective hb.symm
  · rintro ⟨a, ha, _⟩
    exact ⟨a, ha⟩
