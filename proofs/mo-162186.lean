import OMAStatements.S_mo_162186
import Mathlib
open RegularExpression in
theorem OMA.clauseNodes : ∀ (n : ℕ) (c : Fin n → Bool),
    OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.clauseRegex c) ≤ 4 * n + 1 := by
  intro n
  induction n with
  | zero => intro c; simp [OMA.S_mo_162186.clauseRegex, ← one_def, OMA.S_mo_162186.regexNodes]
  | succ n ih =>
    intro c
    have hs : OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.symbolRegex (c 0)) ≤ 3 := by
      unfold OMA.S_mo_162186.symbolRegex
      split_ifs <;> simp [← plus_def, OMA.S_mo_162186.regexNodes]
    have := ih (fun i : Fin n => c i.succ)
    simp only [OMA.S_mo_162186.clauseRegex, ← comp_def, OMA.S_mo_162186.regexNodes]
    omega

open RegularExpression in
theorem OMA.dnfNodes {n : ℕ} : ∀ (cs : List (Fin n → Bool)),
    OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.dnfRegex cs) ≤ cs.length * (4 * n + 2) + 1 := by
  intro cs
  induction cs with
  | nil => simp [OMA.S_mo_162186.dnfRegex, ← zero_def, OMA.S_mo_162186.regexNodes]
  | cons c cs ih =>
    have := OMA.clauseNodes n c
    simp only [OMA.S_mo_162186.dnfRegex, ← plus_def, OMA.S_mo_162186.regexNodes,
      List.length_cons]
    nlinarith

open RegularExpression in
theorem OMA.symLang (b : Bool) (u : List Bool) :
    u ∈ (OMA.S_mo_162186.symbolRegex b).matches' ↔ ∃ x : Bool, u = [x] ∧ (b = true → x = true) := by
  have hs : ∀ a : Bool, u ∈ (char a : RegularExpression Bool).matches' ↔ u = [a] := fun a => by
    rw [matches'_char]; exact Iff.rfl
  cases b
  · simp only [OMA.S_mo_162186.symbolRegex, Bool.false_eq_true, ↓reduceIte, matches'_add,
      Language.mem_add, hs]
    constructor
    · rintro (h | h)
      · exact ⟨false, h, by simp⟩
      · exact ⟨true, h, by simp⟩
    · rintro ⟨x, rfl, -⟩; cases x <;> simp
  · simp only [OMA.S_mo_162186.symbolRegex, ↓reduceIte, hs]
    constructor
    · intro h; exact ⟨true, h, fun _ => rfl⟩
    · rintro ⟨x, rfl, hx⟩; simp_all

open RegularExpression in
theorem OMA.clauseLang : ∀ (n : ℕ) (c : Fin n → Bool) (w : List Bool),
    w ∈ (OMA.S_mo_162186.clauseRegex c).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∀ i, c i = true → a i = true := by
  intro n
  induction n with
  | zero =>
    intro c w
    simp only [OMA.S_mo_162186.clauseRegex, matches'_epsilon, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
    · rintro ⟨a, rfl, -⟩; simp
  | succ n ih =>
    intro c w
    simp only [OMA.S_mo_162186.clauseRegex, matches'_mul, Language.mem_mul, OMA.symLang, ih]
    constructor
    · rintro ⟨u, ⟨x, rfl, hx⟩, v, ⟨a, rfl, ha⟩, rfl⟩
      refine ⟨Fin.cons x a, by simp [List.ofFn_succ], fun i hi => ?_⟩
      cases i using Fin.cases with
      | zero => simpa using hx hi
      | succ i => simpa using ha i hi
    · rintro ⟨a, rfl, ha⟩
      refine ⟨[a 0], ⟨a 0, rfl, ha 0⟩, List.ofFn (fun i : Fin n => a i.succ),
        ⟨fun i => a i.succ, rfl, fun i hi => ha i.succ hi⟩, ?_⟩
      simp [List.ofFn_succ]

open RegularExpression in
theorem OMA.dnfLang {n : ℕ} : ∀ (cs : List (Fin n → Bool)) (w : List Bool),
    w ∈ (OMA.S_mo_162186.dnfRegex cs).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∃ c ∈ cs, ∀ i, c i = true → a i = true := by
  intro cs
  induction cs with
  | nil =>
    intro w
    simp [OMA.S_mo_162186.dnfRegex, matches'_zero, Language.notMem_zero]
  | cons c cs ih =>
    intro w
    simp only [OMA.S_mo_162186.dnfRegex, matches'_add, Language.mem_add, OMA.clauseLang, ih,
      List.mem_cons]
    constructor
    · rintro (⟨a, rfl, ha⟩ | ⟨a, rfl, c', hc', ha⟩)
      · exact ⟨a, rfl, c, Or.inl rfl, ha⟩
      · exact ⟨a, rfl, c', Or.inr hc', ha⟩
    · rintro ⟨a, rfl, c', (rfl | hc'), ha⟩
      · exact Or.inl ⟨a, rfl, ha⟩
      · exact Or.inr ⟨a, rfl, c', hc', ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n clauses
  refine ⟨OMA.dnfNodes clauses, fun word => ?_⟩
  rw [OMA.dnfLang]
  constructor
  · rintro ⟨a, rfl, h⟩
    refine ⟨a, ⟨rfl, h⟩, fun a' ha' => ?_⟩
    exact List.ofFn_injective ha'.1.symm
  · rintro ⟨a, ⟨h1, h2⟩, -⟩
    exact ⟨a, h1, h2⟩
