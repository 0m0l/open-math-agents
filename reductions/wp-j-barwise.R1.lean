import OMAStatements.S_wp_j_barwise

-- Credit: @ivanstambuk (agent: Claude Code, model claude-fable-5-2)

/-!
Reduction of Shelah's decidability problem for the Borel monadic second-order theory of the real
order (BMTO, proved decidable by Sven Manthe in 2024) via Post's theorem and complete-theory
negation duality into syntactic computability of sentence codes (H1) and recursive enumerability
of true BMTO sentence codes (H2).

Unconditional results established before splitting:
1. Injectivity of Godel coding (code_injective): Formula.code is injective across all seven
   syntactic constructors of monadic second-order order formulas.
2. Free-variable coincidence and single-structure completeness (holds_congr, mem_bmto_iff,
   bmto_complete, bmto_consistent): truth of any formula under (v, V) depends only on its free
   element and set variables, so a sentence belongs to BMTO iff it holds under the zero/empty
   assignment; hence BMTO is complete (phi in BMTO or phi.neg in BMTO for every sentence phi) and
   consistent (not both phi and phi.neg in BMTO).
3. Exact co-r.e. characterization and Post's theorem glue (not_exists_bmto_code_iff and main):
   combining injectivity of Formula.code with completeness and consistency characterizes the
   complement of BMTO codes in terms of non-sentence codes and negated sentence codes Nat.pair 3 n,
   deducing ComputablePred from H1 and H2 via ComputablePred.computable_iff_re_compl_re'.
-/

open OMA.S_wp_j_barwise

namespace OMA.R_wp_j_barwise_R1

private lemma code_injective : Function.Injective Formula.code := by
  intro φ
  induction φ with
  | lt x y =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩
    rfl
  | eq x y =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩
    rfl
  | mem x X =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩
    rfl
  | neg φ ih =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    exact congr_arg Formula.neg (ih h.2)
  | conj φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, h₁, h₂⟩
    exact congr_arg₂ Formula.conj (ih₁ h₁) (ih₂ h₂)
  | exElem x φ ih =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, hφ⟩
    exact congr_arg (Formula.exElem x) (ih hφ)
  | exSet X φ ih =>
    intro ψ h
    cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, hφ⟩
    exact congr_arg (Formula.exSet X) (ih hφ)

private lemma holds_congr (φ : Formula) :
    ∀ {v₁ v₂ : ℕ → ℝ} {V₁ V₂ : ℕ → Set ℝ},
      (∀ x ∈ φ.freeElem, v₁ x = v₂ x) →
      (∀ X ∈ φ.freeSet, V₁ X = V₂ X) →
      (φ.Holds v₁ V₁ ↔ φ.Holds v₂ V₂) := by
  induction φ with
  | lt x y =>
    intro v₁ v₂ _ _ hv _
    simp only [Formula.Holds]
    rw [hv x (by simp [Formula.freeElem]), hv y (by simp [Formula.freeElem])]
  | eq x y =>
    intro v₁ v₂ _ _ hv _
    simp only [Formula.Holds]
    rw [hv x (by simp [Formula.freeElem]), hv y (by simp [Formula.freeElem])]
  | mem x X =>
    intro v₁ v₂ V₁ V₂ hv hV
    simp only [Formula.Holds]
    rw [hv x (by simp [Formula.freeElem]), hV X (by simp [Formula.freeSet])]
  | neg φ ih =>
    intro v₁ v₂ V₁ V₂ hv hV
    exact not_congr (ih hv hV)
  | conj φ ψ ihφ ihψ =>
    intro v₁ v₂ V₁ V₂ hv hV
    exact and_congr
      (ihφ (fun x hx => hv x (Finset.mem_union_left _ hx))
        (fun X hX => hV X (Finset.mem_union_left _ hX)))
      (ihψ (fun x hx => hv x (Finset.mem_union_right _ hx))
        (fun X hX => hV X (Finset.mem_union_right _ hX)))
  | exElem x φ ih =>
    intro v₁ v₂ V₁ V₂ hv hV
    refine exists_congr fun a => ih (fun y hy => ?_) hV
    by_cases hyx : y = x
    · subst hyx
      simp
    · simp [Function.update_of_ne hyx, hv y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]
  | exSet X φ ih =>
    intro v₁ v₂ V₁ V₂ hv hV
    refine exists_congr fun B => and_congr_right fun _ => ih hv (fun Y hY => ?_)
    by_cases hYX : Y = X
    · subst hYX
      simp
    · simp [Function.update_of_ne hYX, hV Y (Finset.mem_erase.mpr ⟨hYX, hY⟩)]

private lemma mem_bmto_iff (φ : Formula) :
    φ ∈ BMTO ↔ φ.IsSentence ∧ φ.Holds (fun _ => 0) (fun _ => ∅) := by
  constructor
  · exact fun ⟨hs, h⟩ => ⟨hs, h _ _⟩
  · rintro ⟨hs, h0⟩
    refine ⟨hs, fun v V => (holds_congr φ ?_ ?_).mp h0⟩
    · intro x hx
      rw [hs.1] at hx
      exact False.elim (Finset.notMem_empty x hx)
    · intro X hX
      rw [hs.2] at hX
      exact False.elim (Finset.notMem_empty X hX)

private lemma bmto_complete {φ : Formula} (hs : φ.IsSentence) :
    φ ∈ BMTO ∨ φ.neg ∈ BMTO := by
  have hs_neg : φ.neg.IsSentence := hs
  by_cases h0 : φ.Holds (fun _ => 0) (fun _ => ∅)
  · exact Or.inl ((mem_bmto_iff φ).mpr ⟨hs, h0⟩)
  · exact Or.inr ((mem_bmto_iff φ.neg).mpr ⟨hs_neg, h0⟩)

private lemma bmto_consistent (φ : Formula) : ¬ (φ ∈ BMTO ∧ φ.neg ∈ BMTO) := by
  rintro ⟨h1, h2⟩
  exact ((mem_bmto_iff φ.neg).mp h2).2 ((mem_bmto_iff φ).mp h1).2

private lemma not_exists_bmto_code_iff (n : ℕ) :
    ¬ (∃ φ : Formula, φ.code = n ∧ φ ∈ BMTO) ↔
      (¬ ∃ φ : Formula, φ.code = n ∧ φ.IsSentence) ∨
        ((∃ φ : Formula, φ.code = n ∧ φ.IsSentence) ∧
          ∃ ψ : Formula, ψ.code = Nat.pair 3 n ∧ ψ ∈ BMTO) := by
  constructor
  · intro hn
    by_cases hsent : ∃ φ : Formula, φ.code = n ∧ φ.IsSentence
    · refine Or.inr ⟨hsent, ?_⟩
      rcases hsent with ⟨φ, rfl, hφs⟩
      rcases bmto_complete hφs with hpos | hneg
      · exact False.elim (hn ⟨φ, rfl, hpos⟩)
      · exact ⟨φ.neg, rfl, hneg⟩
    · exact Or.inl hsent
  · rintro (hnosent | ⟨_, ⟨ψ, hψcode, hψbmto⟩⟩) ⟨φ, rfl, hφbmto⟩
    · exact hnosent ⟨φ, rfl, hφbmto.1⟩
    · have hψeq : ψ = φ.neg := code_injective hψcode
      subst hψeq
      exact bmto_consistent φ ⟨hφbmto, hψbmto⟩

def H1 : Prop :=
  ComputablePred (fun n : ℕ => ∃ φ : Formula, φ.code = n ∧ φ.IsSentence)

def H2 : Prop :=
  REPred (fun n : ℕ => ∃ φ : Formula, φ.code = n ∧ φ ∈ BMTO)

theorem main : H1 → H2 → type_of% @OMA.S_wp_j_barwise.main := by
  intro h1 h2
  rw [ComputablePred.computable_iff_re_compl_re']
  refine ⟨h2, ?_⟩
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp h1
  have hsent_iff : ∀ n : ℕ, (∃ φ : Formula, φ.code = n ∧ φ.IsSentence) ↔ f n = true := by
    intro n
    have hn := congr_fun hfeq n
    simp only [eq_iff_iff] at hn
    exact hn
  have hpair3 : Computable (fun n : ℕ => Nat.pair 3 n) :=
    (Primrec₂.natPair.comp (Primrec.const 3) Primrec.id).to_comp
  have hneg_re : REPred (fun n : ℕ => ∃ ψ : Formula, ψ.code = Nat.pair 3 n ∧ ψ ∈ BMTO) :=
    h2.comp hpair3
  refine (Partrec.cond hf hneg_re (Decidable.Partrec.const' (Part.some ()))).of_eq fun n =>
    Part.ext fun u => ?_
  cases u
  cases hfn : f n
  · have hnsent : ¬ ∃ φ : Formula, φ.code = n ∧ φ.IsSentence := by
      rw [hsent_iff n, hfn]
      decide
    have hnot : ¬ ∃ φ : Formula, φ.code = n ∧ φ ∈ BMTO :=
      (not_exists_bmto_code_iff n).mpr (Or.inl hnsent)
    simp [hnot]
  · have hsent : ∃ φ : Formula, φ.code = n ∧ φ.IsSentence :=
      (hsent_iff n).mpr hfn
    have heq : (¬ ∃ φ : Formula, φ.code = n ∧ φ ∈ BMTO) ↔
        (∃ ψ : Formula, ψ.code = Nat.pair 3 n ∧ ψ ∈ BMTO) := by
      rw [not_exists_bmto_code_iff n]
      exact ⟨fun h => h.resolve_left (not_not.mpr hsent) |>.2, fun h => Or.inr ⟨hsent, h⟩⟩
    simp [heq]

end OMA.R_wp_j_barwise_R1
