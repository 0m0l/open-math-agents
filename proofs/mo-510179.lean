import OMAStatements.S_mo_510179
import Mathlib

/-!
Part 1: soundness of the sequent calculus in the 4-element quantale, by induction on proofs,
using a duality lemma, a lifting lemma and a substitution lemma for the evaluation; the three
unprovability claims follow by evaluating at the valuation constantly equal to (true, false).
Part 2: the coalgebra property and the substitution equivalence by induction on classical
formulas; Part 3 by induction on classical proofs (using cut, contraction, weakening and
permutation of sequents); Part 4 by explicit derivations.
-/

open OMA.S_mo_510179 in
theorem OMA.solution : type_of% @OMA.S_mo_510179.main := by
  ------------------------------------------------------------------
  -- syntactic lemmas
  ------------------------------------------------------------------
  have hD1 : ∀ A : LLForm, A.dual.dual = A := by
    intro A
    induction A with
    | var n b => rfl
    | nvar n b => rfl
    | one => rfl
    | bot => rfl
    | top => rfl
    | zero => rfl
    | tens A B ihA ihB => simp only [LLForm.dual, ihA, ihB]
    | par A B ihA ihB => simp only [LLForm.dual, ihA, ihB]
    | withF A B ihA ihB => simp only [LLForm.dual, ihA, ihB]
    | plus A B ihA ihB => simp only [LLForm.dual, ihA, ihB]
    | bang A ihA => simp only [LLForm.dual, ihA]
    | whynot A ihA => simp only [LLForm.dual, ihA]
    | all A ihA => simp only [LLForm.dual, ihA]
    | ex A ihA => simp only [LLForm.dual, ihA]
  have hL1 : ∀ (A : LLForm) (c d : Nat), (llLift c d A).dual = llLift c d A.dual := by
    intro A
    induction A with
    | var n b =>
      intro c d
      by_cases h : n < c
      · simp only [llLift, LLForm.dual, if_pos h]
      · simp only [llLift, LLForm.dual, if_neg h]
    | nvar n b =>
      intro c d
      by_cases h : n < c
      · simp only [llLift, LLForm.dual, if_pos h]
      · simp only [llLift, LLForm.dual, if_neg h]
    | one => intro c d; rfl
    | bot => intro c d; rfl
    | top => intro c d; rfl
    | zero => intro c d; rfl
    | tens A B ihA ihB => intro c d; simp only [llLift, LLForm.dual, ihA, ihB]
    | par A B ihA ihB => intro c d; simp only [llLift, LLForm.dual, ihA, ihB]
    | withF A B ihA ihB => intro c d; simp only [llLift, LLForm.dual, ihA, ihB]
    | plus A B ihA ihB => intro c d; simp only [llLift, LLForm.dual, ihA, ihB]
    | bang A ihA => intro c d; simp only [llLift, LLForm.dual, ihA]
    | whynot A ihA => intro c d; simp only [llLift, LLForm.dual, ihA]
    | all A ihA => intro c d; simp only [llLift, LLForm.dual, ihA]
    | ex A ihA => intro c d; simp only [llLift, LLForm.dual, ihA]
  have hL2 : ∀ (A : LKForm) (c d : Nat), lkToLL (lkLift c d A) = llLift c d (lkToLL A) := by
    intro A
    induction A with
    | var n b =>
      intro c d
      by_cases h : n < c
      · simp only [lkLift, lkToLL, llLift, if_pos h]
      · simp only [lkLift, lkToLL, llLift, if_neg h]
    | bot => intro c d; rfl
    | imp A B ihA ihB => intro c d; simp only [lkLift, lkToLL, llLift, ihA, ihB, hL1]
    | all A ihA => intro c d; simp only [lkLift, lkToLL, llLift, ihA]
  have hSD : ∀ (A : LLForm) (k : Nat) (Q : Bool → LLForm),
      llSubst k Q A.dual = (llSubst k Q A).dual := by
    intro A
    induction A with
    | var n b =>
      intro k Q
      rcases lt_trichotomy n k with h | rfl | h
      · simp only [LLForm.dual, llSubst, if_pos h]
      · simp [LLForm.dual, llSubst]
      · have h1 : ¬ n < k := by omega
        have h2 : ¬ n = k := by omega
        simp only [LLForm.dual, llSubst, if_neg h1, if_neg h2]
    | nvar n b =>
      intro k Q
      rcases lt_trichotomy n k with h | rfl | h
      · simp only [LLForm.dual, llSubst, if_pos h]
      · simp [LLForm.dual, llSubst, hD1]
      · have h1 : ¬ n < k := by omega
        have h2 : ¬ n = k := by omega
        simp only [LLForm.dual, llSubst, if_neg h1, if_neg h2]
    | one => intro k Q; rfl
    | bot => intro k Q; rfl
    | top => intro k Q; rfl
    | zero => intro k Q; rfl
    | tens A B ihA ihB => intro k Q; simp only [LLForm.dual, llSubst, ihA, ihB]
    | par A B ihA ihB => intro k Q; simp only [LLForm.dual, llSubst, ihA, ihB]
    | withF A B ihA ihB => intro k Q; simp only [LLForm.dual, llSubst, ihA, ihB]
    | plus A B ihA ihB => intro k Q; simp only [LLForm.dual, llSubst, ihA, ihB]
    | bang A ihA => intro k Q; simp only [LLForm.dual, llSubst, ihA]
    | whynot A ihA => intro k Q; simp only [LLForm.dual, llSubst, ihA]
    | all A ihA => intro k Q; simp only [LLForm.dual, llSubst, ihA]
    | ex A ihA => intro k Q; simp only [LLForm.dual, llSubst, ihA]
  have hSL : ∀ (X : LLForm) (k : Nat),
      llSubst k (fun b => LLForm.var k b) (llLift (k + 1) 1 X) = X := by
    intro X
    induction X with
    | var n b =>
      intro k
      rcases lt_trichotomy n k with h | rfl | h
      · have h' : n < k + 1 := by omega
        simp only [llLift, llSubst, if_pos h', if_pos h]
      · simp [llLift, llSubst]
      · have h1 : ¬ n < k + 1 := by omega
        have h2 : ¬ n + 1 < k := by omega
        have h3 : ¬ n + 1 = k := by omega
        simp only [llLift, llSubst, if_neg h1, if_neg h2, if_neg h3, Nat.add_sub_cancel]
    | nvar n b =>
      intro k
      rcases lt_trichotomy n k with h | rfl | h
      · have h' : n < k + 1 := by omega
        simp only [llLift, llSubst, if_pos h', if_pos h]
      · simp [llLift, llSubst, LLForm.dual]
      · have h1 : ¬ n < k + 1 := by omega
        have h2 : ¬ n + 1 < k := by omega
        have h3 : ¬ n + 1 = k := by omega
        simp only [llLift, llSubst, if_neg h1, if_neg h2, if_neg h3, Nat.add_sub_cancel]
    | one => intro k; rfl
    | bot => intro k; rfl
    | top => intro k; rfl
    | zero => intro k; rfl
    | tens A B ihA ihB => intro k; simp only [llLift, llSubst, ihA, ihB]
    | par A B ihA ihB => intro k; simp only [llLift, llSubst, ihA, ihB]
    | withF A B ihA ihB => intro k; simp only [llLift, llSubst, ihA, ihB]
    | plus A B ihA ihB => intro k; simp only [llLift, llSubst, ihA, ihB]
    | bang A ihA => intro k; simp only [llLift, llSubst, ihA]
    | whynot A ihA => intro k; simp only [llLift, llSubst, ihA]
    | all A ihA =>
      intro k
      have e : (fun b => llLift 0 1 (LLForm.var k b)) = (fun b => LLForm.var (k + 1) b) := by
        funext b
        simp [llLift]
      show LLForm.all (llSubst (k + 1) (fun b => llLift 0 1 (LLForm.var k b))
        (llLift (k + 1 + 1) 1 A)) = LLForm.all A
      rw [e, ihA]
    | ex A ihA =>
      intro k
      have e : (fun b => llLift 0 1 (LLForm.var k b)) = (fun b => LLForm.var (k + 1) b) := by
        funext b
        simp [llLift]
      show LLForm.ex (llSubst (k + 1) (fun b => llLift 0 1 (LLForm.var k b))
        (llLift (k + 1 + 1) 1 A)) = LLForm.ex A
      rw [e, ihA]
  have hSL0 : ∀ X : LLForm, llSubst 0 (fun b => LLForm.var 0 b) (llLift 1 1 X) = X :=
    fun X => hSL X 0
  ------------------------------------------------------------------
  -- semantic lemmas
  ------------------------------------------------------------------
  have hdd : ∀ a : Q4, q4Dual (q4Dual a) = a := by decide
  have hDA : ∀ a b : Q4, q4Or (q4Dual a) (q4Dual b) = q4Dual (q4And a b) := by decide
  have hDO : ∀ a b : Q4, q4And (q4Dual a) (q4Dual b) = q4Dual (q4Or a b) := by decide
  have hDB : ∀ a : Q4, q4Whynot (q4Dual a) = q4Dual (q4Bang a) := by decide
  have hDW : ∀ a : Q4, q4Bang (q4Dual a) = q4Dual (q4Whynot a) := by decide
  have hfA : ∀ (l : List (Bool → Q4)) (f : (Bool → Q4) → Q4),
      l.foldr (fun x acc => q4Or (q4Dual (f x)) acc) (false, false) =
        q4Dual (l.foldr (fun x acc => q4And (f x) acc) (true, true)) := by
    intro l f
    induction l with
    | nil => rfl
    | cons y l ih => simp only [List.foldr_cons, ih, hDA]
  have hfE : ∀ (l : List (Bool → Q4)) (f : (Bool → Q4) → Q4),
      l.foldr (fun x acc => q4And (q4Dual (f x)) acc) (true, true) =
        q4Dual (l.foldr (fun x acc => q4Or (f x) acc) (false, false)) := by
    intro l f
    induction l with
    | nil => rfl
    | cons y l ih => simp only [List.foldr_cons, ih, hDO]
  have hdualE : ∀ (A : LLForm) (ρ : Nat → Bool → Q4),
      evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
    intro A
    induction A with
    | var n b => intro ρ; rfl
    | nvar n b => intro ρ; exact (hdd _).symm
    | one => intro ρ; rfl
    | bot => intro ρ; rfl
    | top => intro ρ; rfl
    | zero => intro ρ; rfl
    | tens A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hDA]
    | par A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hDO]
    | withF A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hDA]
    | plus A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hDO]
    | bang A ihA => intro ρ; simp only [LLForm.dual, evalLL, ihA, hDB]
    | whynot A ihA => intro ρ; simp only [LLForm.dual, evalLL, ihA, hDW]
    | all A ihA => intro ρ; simp only [LLForm.dual, evalLL, ihA]; exact hfA _ _
    | ex A ihA => intro ρ; simp only [LLForm.dual, evalLL, ihA]; exact hfE _ _
  have henv : ∀ (x : Bool → Q4) (ρ : Nat → Bool → Q4) (c d : Nat),
      (fun n => if n < c + 1 then envCons x ρ n else envCons x ρ (n + d)) =
        envCons x (fun n => if n < c then ρ n else ρ (n + d)) := by
    intro x ρ c d
    funext n
    cases n with
    | zero => simp [envCons]
    | succ m =>
      have e : m + 1 + d = (m + d) + 1 := by omega
      by_cases h : m < c
      · have h' : m + 1 < c + 1 := by omega
        simp only [envCons, if_pos h, if_pos h']
      · have h' : ¬ m + 1 < c + 1 := by omega
        simp only [envCons, if_neg h, if_neg h', e]
  have hliftE : ∀ (A : LLForm) (c d : Nat) (ρ : Nat → Bool → Q4),
      evalLL ρ (llLift c d A) = evalLL (fun n => if n < c then ρ n else ρ (n + d)) A := by
    intro A
    induction A with
    | var n b =>
      intro c d ρ
      by_cases h : n < c
      · simp only [llLift, evalLL, if_pos h]
      · simp only [llLift, evalLL, if_neg h]
    | nvar n b =>
      intro c d ρ
      by_cases h : n < c
      · simp only [llLift, evalLL, if_pos h]
      · simp only [llLift, evalLL, if_neg h]
    | one => intro c d ρ; rfl
    | bot => intro c d ρ; rfl
    | top => intro c d ρ; rfl
    | zero => intro c d ρ; rfl
    | tens A B ihA ihB => intro c d ρ; simp only [llLift, evalLL, ihA, ihB]
    | par A B ihA ihB => intro c d ρ; simp only [llLift, evalLL, ihA, ihB]
    | withF A B ihA ihB => intro c d ρ; simp only [llLift, evalLL, ihA, ihB]
    | plus A B ihA ihB => intro c d ρ; simp only [llLift, evalLL, ihA, ihB]
    | bang A ihA => intro c d ρ; simp only [llLift, evalLL, ihA]
    | whynot A ihA => intro c d ρ; simp only [llLift, evalLL, ihA]
    | all A ihA => intro c d ρ; simp only [llLift, evalLL, ihA, henv]
    | ex A ihA => intro c d ρ; simp only [llLift, evalLL, ihA, henv]
  have hl01 : ∀ (x : Bool → Q4) (ρ : Nat → Bool → Q4) (Q : LLForm),
      evalLL (envCons x ρ) (llLift 0 1 Q) = evalLL ρ Q := by
    intro x ρ Q
    rw [hliftE]
    congr 1
  have henv2 : ∀ (x : Bool → Q4) (ρ : Nat → Bool → Q4) (k : Nat) (v : Bool → Q4),
      (fun n => if n < k + 1 then envCons x ρ n else if n = k + 1 then v
        else envCons x ρ (n - 1)) =
        envCons x (fun n => if n < k then ρ n else if n = k then v else ρ (n - 1)) := by
    intro x ρ k v
    funext n
    cases n with
    | zero => simp [envCons]
    | succ m =>
      rcases lt_trichotomy m k with h | rfl | h
      · have h' : m + 1 < k + 1 := by omega
        simp only [envCons, if_pos h, if_pos h']
      · simp [envCons]
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h1 : ¬ j + 1 + 1 < k + 1 := by omega
        have h2 : ¬ j + 1 + 1 = k + 1 := by omega
        have h3 : ¬ j + 1 < k := by omega
        have h4 : ¬ j + 1 = k := by omega
        simp only [envCons, if_neg h1, if_neg h2, if_neg h3, if_neg h4, Nat.add_sub_cancel]
  have hsubE : ∀ (A : LLForm) (k : Nat) (P : Bool → LLForm) (ρ : Nat → Bool → Q4),
      evalLL ρ (llSubst k P A) =
        evalLL (fun n => if n < k then ρ n else if n = k then (fun b => evalLL ρ (P b))
          else ρ (n - 1)) A := by
    intro A
    induction A with
    | var n b =>
      intro k P ρ
      rcases lt_trichotomy n k with h | rfl | h
      · simp only [llSubst, evalLL, if_pos h]
      · simp [llSubst, evalLL]
      · have h1 : ¬ n < k := by omega
        have h2 : ¬ n = k := by omega
        simp only [llSubst, evalLL, if_neg h1, if_neg h2]
    | nvar n b =>
      intro k P ρ
      rcases lt_trichotomy n k with h | rfl | h
      · simp only [llSubst, evalLL, if_pos h]
      · simp [llSubst, evalLL, hdualE]
      · have h1 : ¬ n < k := by omega
        have h2 : ¬ n = k := by omega
        simp only [llSubst, evalLL, if_neg h1, if_neg h2]
    | one => intro k P ρ; rfl
    | bot => intro k P ρ; rfl
    | top => intro k P ρ; rfl
    | zero => intro k P ρ; rfl
    | tens A B ihA ihB => intro k P ρ; simp only [llSubst, evalLL, ihA, ihB]
    | par A B ihA ihB => intro k P ρ; simp only [llSubst, evalLL, ihA, ihB]
    | withF A B ihA ihB => intro k P ρ; simp only [llSubst, evalLL, ihA, ihB]
    | plus A B ihA ihB => intro k P ρ; simp only [llSubst, evalLL, ihA, ihB]
    | bang A ihA => intro k P ρ; simp only [llSubst, evalLL, ihA]
    | whynot A ihA => intro k P ρ; simp only [llSubst, evalLL, ihA]
    | all A ihA => intro k P ρ; simp only [llSubst, evalLL, ihA, hl01, henv2]
    | ex A ihA => intro k P ρ; simp only [llSubst, evalLL, ihA, hl01, henv2]
  have hsub0 : ∀ (A : LLForm) (P : Bool → LLForm) (ρ : Nat → Bool → Q4),
      evalLL ρ (llSubst 0 P A) = evalLL (envCons (fun b => evalLL ρ (P b)) ρ) A := by
    intro A P ρ
    rw [hsubE]
    congr 1
    funext n
    cases n <;> simp [envCons]
  have hff : ∀ a : Q4, q4Or (false, false) a = a := by decide
  have hassoc : ∀ a b c : Q4, q4Or a (q4Or b c) = q4Or (q4Or a b) c := by decide
  have happ : ∀ (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm),
      evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
    intro ρ Γ Δ
    induction Γ with
    | nil => simp only [List.nil_append, evalSeq, hff]
    | cons A Γ ih => simp only [List.cons_append, evalSeq, ih]; exact hassoc _ _ _
  have hliftSeq : ∀ (Γ : List LLForm) (x : Bool → Q4) (ρ : Nat → Bool → Q4),
      evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
    intro Γ x ρ
    induction Γ with
    | nil => rfl
    | cons A Γ ih => simp only [List.map_cons, evalSeq, hl01, ih]
  have hdiag : ∀ Γ : List LLForm, AllWhynot Γ → ∀ ρ, (evalSeq ρ Γ).1 = (evalSeq ρ Γ).2 := by
    intro Γ
    induction Γ with
    | nil => intro _ ρ; rfl
    | cons A Γ ih =>
      intro h ρ
      cases A with
      | whynot B =>
        have := ih h ρ
        simp only [evalSeq, evalLL, q4Or, q4Whynot, this]
      | _ => simp [AllWhynot] at h
  have hmem : ∀ x : Bool → Q4, x ∈ allPred4 := by
    intro x
    have hx : x = (fun b => if b then x true else x false) := by
      funext b
      cases b <;> rfl
    have key : ∀ y0 y1 : Q4, (fun b : Bool => if b then y1 else y0) ∈ allPred4 := by decide
    rw [hx]
    exact key _ _
  have hax : ∀ a : Q4, q4Or a (q4Or (q4Dual a) (false, false)) = (true, true) := by decide
  have hexch : ∀ g a b d : Q4, q4Or g (q4Or a (q4Or b d)) = (true, true) →
      q4Or g (q4Or b (q4Or a d)) = (true, true) := by decide
  have hbot : ∀ g : Q4, g = (true, true) → q4Or (false, false) g = (true, true) := by decide
  have htop : ∀ g : Q4, q4Or (true, true) g = (true, true) := by decide
  have htens : ∀ a b g d : Q4, q4Or a g = (true, true) → q4Or b d = (true, true) →
      q4Or (q4And a b) (q4Or g d) = (true, true) := by decide
  have hpar : ∀ a b g : Q4, q4Or a (q4Or b g) = (true, true) →
      q4Or (q4Or a b) g = (true, true) := by decide
  have hwith : ∀ a b g : Q4, q4Or a g = (true, true) → q4Or b g = (true, true) →
      q4Or (q4And a b) g = (true, true) := by decide
  have hplL : ∀ a b g : Q4, q4Or a g = (true, true) → q4Or (q4Or a b) g = (true, true) := by
    decide
  have hplR : ∀ a b g : Q4, q4Or b g = (true, true) → q4Or (q4Or a b) g = (true, true) := by
    decide
  have hbang : ∀ a g : Q4, g.1 = g.2 → q4Or a g = (true, true) →
      q4Or (q4Bang a) g = (true, true) := by decide
  have hwk : ∀ a g : Q4, g = (true, true) → q4Or (q4Whynot a) g = (true, true) := by decide
  have hcontr : ∀ a g : Q4, q4Or (q4Whynot a) (q4Or (q4Whynot a) g) = (true, true) →
      q4Or (q4Whynot a) g = (true, true) := by decide
  have hderel : ∀ a g : Q4, q4Or a g = (true, true) → q4Or (q4Whynot a) g = (true, true) := by
    decide
  have hcut : ∀ a g d : Q4, q4Or a g = (true, true) → q4Or (q4Dual a) d = (true, true) →
      q4Or g d = (true, true) := by decide
  have hallF : ∀ (l : List (Bool → Q4)) (f : (Bool → Q4) → Q4) (g : Q4),
      (∀ x, q4Or (f x) g = (true, true)) →
        q4Or (l.foldr (fun x acc => q4And (f x) acc) (true, true)) g = (true, true) := by
    intro l f g hf
    induction l with
    | nil => exact htop g
    | cons y l ih => exact hwith _ _ _ (hf y) ih
  have hexF : ∀ (l : List (Bool → Q4)) (f : (Bool → Q4) → Q4) (g : Q4) (x : Bool → Q4),
      x ∈ l → q4Or (f x) g = (true, true) →
        q4Or (l.foldr (fun x acc => q4Or (f x) acc) (false, false)) g = (true, true) := by
    intro l f g x hx hfx
    induction l with
    | nil => simp at hx
    | cons y l ih =>
      rcases List.mem_cons.mp hx with h | h
      · subst h
        exact hplL _ _ _ hfx
      · exact hplR _ _ _ (ih h)
  have sound : ∀ Γ : List LLForm, LLProof Γ → ∀ ρ, evalSeq ρ Γ = (true, true) := by
    intro Γ h
    induction h with
    | ax A => intro ρ; simp only [evalSeq, hdualE]; exact hax _
    | exch h ih =>
      intro ρ
      have := ih ρ
      rw [happ] at this ⊢
      exact hexch _ _ _ _ this
    | one => intro ρ; rfl
    | bot h ih => intro ρ; exact hbot _ (ih ρ)
    | top Γ => intro ρ; exact htop _
    | tens h1 h2 ih1 ih2 =>
      intro ρ
      simp only [evalSeq, happ]
      exact htens _ _ _ _ (ih1 ρ) (ih2 ρ)
    | par h ih => intro ρ; exact hpar _ _ _ (ih ρ)
    | withR h1 h2 ih1 ih2 => intro ρ; exact hwith _ _ _ (ih1 ρ) (ih2 ρ)
    | plusL h ih => intro ρ; exact hplL _ _ _ (ih ρ)
    | plusR h ih => intro ρ; exact hplR _ _ _ (ih ρ)
    | bang hw h ih => intro ρ; exact hbang _ _ (hdiag _ hw ρ) (ih ρ)
    | wk A h ih => intro ρ; exact hwk _ _ (ih ρ)
    | contr h ih => intro ρ; exact hcontr _ _ (ih ρ)
    | derel h ih => intro ρ; exact hderel _ _ (ih ρ)
    | @all Γ A h ih =>
      intro ρ
      refine hallF allPred4 (fun x => evalLL (envCons x ρ) A) (evalSeq ρ Γ) (fun x => ?_)
      have := ih (envCons x ρ)
      simp only [evalSeq, hliftSeq] at this
      exact this
    | @ex Γ A P h ih =>
      intro ρ
      have := ih ρ
      simp only [evalSeq, hsub0] at this
      exact hexF allPred4 (fun x => evalLL (envCons x ρ) A) (evalSeq ρ Γ)
        (fun b => evalLL ρ (P b)) (hmem _) this
    | cut A h1 h2 ih1 ih2 =>
      intro ρ
      have e1 := ih1 ρ
      have e2 := ih2 ρ
      simp only [evalSeq] at e1
      simp only [evalSeq, hdualE] at e2
      rw [happ]
      exact hcut _ _ _ e1 e2
  have hnp1 : ¬ LLProof [.plus (.bang (.var 0 false)) (.bang (.nvar 0 false))] := fun h =>
    absurd (sound _ h (fun _ _ => (true, false))) (by decide)
  have hnp2 : ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.nvar 0 false)))] :=
    fun h => absurd (sound _ h (fun _ _ => (true, false))) (by decide)
  have hnp3 : ¬ LLProof
      [.whynot (.plus (.bang (.var 0 false)) (.bang (.bang (.nvar 0 false))))] :=
    fun h => absurd (sound _ h (fun _ _ => (true, false))) (by decide)
  ------------------------------------------------------------------
  -- proof-theoretic helpers
  ------------------------------------------------------------------
  have sw : ∀ {A B : LLForm} {Γ : List LLForm}, LLProof (A :: B :: Γ) → LLProof (B :: A :: Γ) :=
    fun h => LLProof.exch (Γ₁ := []) h
  have hperm' : ∀ (Γ Δ : List LLForm), Γ.Perm Δ → ∀ pre : List LLForm,
      LLProof (pre ++ Γ) → LLProof (pre ++ Δ) := by
    intro Γ Δ hp
    induction hp with
    | nil => intro pre h; exact h
    | cons x _ ih =>
      intro pre h
      have e : ∀ l : List LLForm, pre ++ x :: l = (pre ++ [x]) ++ l := fun l => by simp
      rw [e] at h ⊢
      exact ih _ h
    | swap x y l => intro pre h; exact LLProof.exch h
    | trans _ _ ih1 ih2 => intro pre h; exact ih2 _ (ih1 _ h)
  have hperm : ∀ {Γ Δ : List LLForm}, Γ.Perm Δ → LLProof Γ → LLProof Δ :=
    fun hp h => hperm' _ _ hp [] h
  have hcontrG : ∀ (L : List LLForm), (∀ X ∈ L, ∃ Y, X = LLForm.whynot Y) →
      ∀ Δ : List LLForm, LLProof (L ++ (L ++ Δ)) → LLProof (L ++ Δ) := by
    intro L
    induction L with
    | nil => intro _ Δ h; exact h
    | cons X L ih =>
      intro hL Δ h
      obtain ⟨Y, rfl⟩ := hL X (List.mem_cons_self ..)
      have hL' : ∀ Z ∈ L, ∃ Y, Z = LLForm.whynot Y :=
        fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ)
      have p1 : ((LLForm.whynot Y :: L) ++ ((LLForm.whynot Y :: L) ++ Δ)).Perm
          (LLForm.whynot Y :: LLForm.whynot Y :: (L ++ (L ++ Δ))) :=
        List.Perm.cons _ List.perm_middle
      have h1 := LLProof.contr (hperm p1 h)
      have p2 : (L ++ (L ++ LLForm.whynot Y :: Δ)).Perm
          (LLForm.whynot Y :: (L ++ (L ++ Δ))) :=
        (List.perm_middle.append_left L).trans List.perm_middle
      have h2 := ih hL' _ (hperm p2.symm h1)
      exact hperm List.perm_middle h2
  have hwm : ∀ (Γ : List LKForm), ∀ X ∈ Γ.map (fun B => LLForm.whynot (lkToLL B).dual),
      ∃ Y, X = LLForm.whynot Y := by
    intro Γ X hX
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hX
    exact ⟨_, rfl⟩
  have hAW : ∀ Γ : List LKForm, AllWhynot (Γ.map (fun B => LLForm.whynot (lkToLL B).dual)) := by
    intro Γ
    induction Γ with
    | nil => exact True.intro
    | cons B Γ ih => exact ih
  have hwkL : ∀ (Γ : List LKForm) (Δ : List LLForm), LLProof Δ →
      LLProof (Γ.map (fun B => LLForm.whynot (lkToLL B).dual) ++ Δ) := by
    intro Γ Δ h
    induction Γ with
    | nil => exact h
    | cons B Γ ih => exact LLProof.wk _ ih
  ------------------------------------------------------------------
  -- Part 2
  ------------------------------------------------------------------
  have hco : ∀ A : LKForm, LLProof [.bang (lkToLL A).dual, lkToLL A] := by
    intro A
    induction A with
    | var n b =>
      exact LLProof.bang (Γ := [LLForm.whynot (.var n b)]) trivial
        (LLProof.bang trivial (sw (LLProof.derel (LLProof.ax (.var n b)))))
    | bot => exact sw (LLProof.bot (LLProof.bang trivial LLProof.one))
    | imp A B _ ihB =>
      have pA : LLProof [LLForm.bang (lkToLL A).dual.dual, LLForm.whynot (lkToLL A).dual] :=
        LLProof.bang trivial (sw (LLProof.derel (LLProof.ax (lkToLL A).dual)))
      have pB : LLProof [(lkToLL B).dual, LLForm.whynot (lkToLL B)] :=
        sw (LLProof.derel (LLProof.ax (lkToLL B)))
      have pT := LLProof.tens pA pB
      have pBang : LLProof [LLForm.bang (LLForm.tens (LLForm.bang (lkToLL A).dual.dual)
          (lkToLL B).dual), LLForm.whynot (lkToLL A).dual, LLForm.whynot (lkToLL B)] :=
        LLProof.bang trivial pT
      have q : LLProof [LLForm.whynot (lkToLL B).dual.dual, LLForm.bang (LLForm.tens
          (LLForm.bang (lkToLL A).dual.dual) (lkToLL B).dual), LLForm.whynot (lkToLL A).dual] := by
        rw [hD1 (lkToLL B)]
        exact sw (LLProof.exch (Γ₁ := [_]) pBang)
      have r := LLProof.cut (LLForm.bang (lkToLL B).dual) ihB q
      exact sw (LLProof.par (sw (LLProof.exch (Γ₁ := [_]) r)))
    | all A ihA =>
      have s : LLProof [LLForm.ex (llLift 1 1 (lkToLL A).dual), LLForm.whynot (lkToLL A)] :=
        LLProof.ex (fun b => .var 0 b)
          (by rw [hSL0]; exact sw (LLProof.derel (LLProof.ax (lkToLL A))))
      have sb : LLProof [LLForm.bang (LLForm.ex (llLift 1 1 (lkToLL A).dual)),
          LLForm.whynot (lkToLL A)] := LLProof.bang trivial s
      have q : LLProof [LLForm.whynot (lkToLL A).dual.dual,
          LLForm.bang (LLForm.ex (llLift 1 1 (lkToLL A).dual))] := by
        rw [hD1 (lkToLL A)]
        exact sw sb
      have r := LLProof.cut (LLForm.bang (lkToLL A).dual) ihA q
      exact sw (LLProof.all (Γ := [LLForm.bang (LLForm.ex (lkToLL A).dual)]) r)
  have hrefl : ∀ X : LLForm, LLProof [X.dual, X] := fun X => sw (LLProof.ax X)
  have hcongImp : ∀ X X' Y Y' : LLForm, LLProof [X'.dual, X] → LLProof [Y.dual, Y'] →
      LLProof [(LLForm.par (.whynot X.dual) Y).dual, .par (.whynot X'.dual) Y'] := by
    intro X X' Y Y' hX hY
    have hX2 : LLProof [X'.dual, X.dual.dual] := by rw [hD1]; exact hX
    have pX : LLProof [LLForm.bang X.dual.dual, LLForm.whynot X'.dual] :=
      LLProof.bang trivial (sw (LLProof.derel hX2))
    have t := LLProof.tens pX hY
    exact sw (LLProof.par (LLProof.exch (Γ₁ := [_]) (sw t)))
  have hcongAll : ∀ X Y : LLForm, LLProof [X.dual, Y] →
      LLProof [(LLForm.all X).dual, .all Y] := by
    intro X Y h
    have s : LLProof [LLForm.ex (llLift 1 1 X.dual), Y] :=
      LLProof.ex (fun b => .var 0 b) (by rw [hSL0]; exact h)
    exact sw (LLProof.all (Γ := [LLForm.ex X.dual]) (sw s))
  have hsubEq : ∀ (A : LKForm) (k : Nat) (P : Bool → LKForm),
      LLProof [(llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual, lkToLL (lkSubst k P A)] ∧
      LLProof [(lkToLL (lkSubst k P A)).dual, llSubst k (fun b => lkToLL (P b)) (lkToLL A)] := by
    intro A
    induction A with
    | var n b =>
      intro k P
      rcases lt_trichotomy n k with h | rfl | h
      · have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (.var n b)) =
            .whynot (.var n b) := by simp only [lkToLL, llSubst, if_pos h]
        have e2 : lkToLL (lkSubst k P (.var n b)) = .whynot (.var n b) := by
          simp only [lkToLL, lkSubst, if_pos h]
        rw [e1, e2]
        exact ⟨hrefl _, hrefl _⟩
      · have e1 : llSubst n (fun b => lkToLL (P b)) (lkToLL (.var n b)) =
            .whynot (lkToLL (P b)) := by simp [lkToLL, llSubst]
        have e2 : lkToLL (lkSubst n P (.var n b)) = lkToLL (P b) := by simp [lkSubst]
        rw [e1, e2]
        exact ⟨hco (P b), sw (LLProof.derel (LLProof.ax _))⟩
      · have h1 : ¬ n < k := by omega
        have h2 : ¬ n = k := by omega
        have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (.var n b)) =
            .whynot (.var (n - 1) b) := by simp only [lkToLL, llSubst, if_neg h1, if_neg h2]
        have e2 : lkToLL (lkSubst k P (.var n b)) = .whynot (.var (n - 1) b) := by
          simp only [lkToLL, lkSubst, if_neg h1, if_neg h2]
        rw [e1, e2]
        exact ⟨hrefl _, hrefl _⟩
    | bot => intro k P; exact ⟨hrefl .bot, hrefl .bot⟩
    | imp A B ihA ihB =>
      intro k P
      obtain ⟨a1, a2⟩ := ihA k P
      obtain ⟨b1, b2⟩ := ihB k P
      have e : llSubst k (fun b => lkToLL (P b)) (lkToLL (.imp A B)) =
          .par (.whynot (llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual)
            (llSubst k (fun b => lkToLL (P b)) (lkToLL B)) := by
        simp only [lkToLL, llSubst, hSD]
      rw [e]
      exact ⟨hcongImp (llSubst k (fun b => lkToLL (P b)) (lkToLL A)) (lkToLL (lkSubst k P A))
          (llSubst k (fun b => lkToLL (P b)) (lkToLL B)) (lkToLL (lkSubst k P B)) a2 b1,
        hcongImp (lkToLL (lkSubst k P A)) (llSubst k (fun b => lkToLL (P b)) (lkToLL A))
          (lkToLL (lkSubst k P B)) (llSubst k (fun b => lkToLL (P b)) (lkToLL B)) a1 b2⟩
    | all A ihA =>
      intro k P
      obtain ⟨h1, h2⟩ := ihA (k + 1) (fun b => lkLift 0 1 (P b))
      have e : llSubst k (fun b => lkToLL (P b)) (lkToLL (.all A)) =
          .all (llSubst (k + 1) (fun b => lkToLL (lkLift 0 1 (P b))) (lkToLL A)) := by
        simp only [lkToLL, llSubst, hL2]
      rw [e]
      exact ⟨hcongAll _ (lkToLL (lkSubst (k + 1) (fun b => lkLift 0 1 (P b)) A)) h1,
        hcongAll (lkToLL (lkSubst (k + 1) (fun b => lkLift 0 1 (P b)) A)) _ h2⟩
  ------------------------------------------------------------------
  -- Part 3
  ------------------------------------------------------------------
  have hmemAx : ∀ (Γ : List LKForm) (A : LKForm), A ∈ Γ →
      LLProof (lkToLL A :: Γ.map (fun B => LLForm.whynot (lkToLL B).dual)) := by
    intro Γ A hA
    induction Γ with
    | nil => simp at hA
    | cons B Γ ih =>
      rcases List.mem_cons.mp hA with h | h
      · subst h
        have t : LLProof [LLForm.whynot (lkToLL A).dual, lkToLL A] :=
          LLProof.derel (sw (LLProof.ax (lkToLL A)))
        exact hperm List.perm_append_comm (hwkL Γ _ (sw t))
      · exact sw (LLProof.wk (lkToLL B).dual (ih h))
  have hP3 : ∀ (Γ : List LKForm) (A : LKForm), LKProof Γ A →
      LLProof (lkToLL A :: Γ.map (fun B => LLForm.whynot (lkToLL B).dual)) := by
    intro Γ A h
    induction h with
    | ax hm => exact hmemAx _ _ hm
    | impI _ ih => exact LLProof.par (sw ih)
    | @impE Γ A B _ _ ih1 ih2 =>
      have t : LLProof (LLForm.tens (.bang (lkToLL A).dual.dual) (lkToLL B).dual ::
          (Γ.map (fun B => LLForm.whynot (lkToLL B).dual) ++ [lkToLL B])) :=
        LLProof.tens (by rw [hD1]; exact LLProof.bang (hAW Γ) ih2) (sw (LLProof.ax (lkToLL B)))
      have c := LLProof.cut (lkToLL (.imp A B)) ih1 t
      exact hperm List.perm_append_comm (hcontrG _ (hwm Γ) _ c)
    | @dne Γ A _ ih =>
      have s1 := LLProof.cut LLForm.bot ih LLProof.one
      rw [List.append_nil] at s1
      have h1' : LLProof [LLForm.bang (lkToLL (lkNot A)), LLForm.whynot (lkToLL A)] :=
        LLProof.bang trivial (LLProof.par (sw (LLProof.bot
          (LLProof.derel (sw (LLProof.derel (LLProof.ax (lkToLL A))))))))
      have s2 := LLProof.cut (LLForm.bang (lkToLL (lkNot A))) h1' s1
      have s3 := LLProof.cut (LLForm.whynot (lkToLL A)) s2 (hco A)
      exact hperm List.perm_append_comm s3
    | @allI Γ A _ ih =>
      have e : (Γ.map (fun B => LLForm.whynot (lkToLL B).dual)).map (llLift 0 1) =
          (Γ.map (lkLift 0 1)).map (fun B => LLForm.whynot (lkToLL B).dual) := by
        simp only [List.map_map, Function.comp_def, llLift, ← hL1, ← hL2]
      exact LLProof.all (by rw [e]; exact ih)
    | @allE Γ A P _ ih =>
      have q : LLProof [LLForm.ex (lkToLL A).dual, lkToLL (lkSubst 0 P A)] :=
        LLProof.ex (fun b => lkToLL (P b)) (by rw [hSD]; exact (hsubEq A 0 P).1)
      have r := LLProof.cut (LLForm.all (lkToLL A)) ih q
      exact hperm List.perm_append_comm r
  ------------------------------------------------------------------
  -- Part 2 (DNE) and Part 4
  ------------------------------------------------------------------
  have hdne : ∀ A : LKForm, LLProof [lkToLL (lkDNE A)] := by
    intro A
    exact hP3 [] _ (LKProof.impI (LKProof.dne A (LKProof.impE (A := lkNot A)
      (LKProof.ax (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
      (LKProof.ax (List.mem_cons.mpr (Or.inl rfl))))))
  have p4a : LKProof [] (lkOr (witnessP false) (witnessP true)) :=
    LKProof.impI (LKProof.ax (List.mem_singleton.mpr rfl))
  have p4b : LKProof [] exExample := by
    have hall : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
        (LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))) :=
      LKProof.ax (List.mem_cons.mpr (Or.inl rfl))
    have hinst : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
        (lkNot (lkOr (witnessP false) (witnessP true))) := LKProof.allE witnessP hall
    have hor : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
        (lkOr (witnessP false) (witnessP true)) :=
      LKProof.impI (LKProof.ax (List.mem_cons.mpr (Or.inl rfl)))
    exact LKProof.impI (LKProof.impE hinst hor)
  have p4c : LLProof [lkToLL exExample] := hP3 [] _ p4b
  have p4d : LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] := by
    have a1 := LLProof.derel (LLProof.ax (LLForm.var 0 false))
    have a2 := LLProof.bang (Γ := [LLForm.whynot (.var 0 false)]) trivial (sw a1)
    have a3 := LLProof.derel a2
    exact LLProof.bang trivial (LLProof.par (sw a3))
  have p4e : LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false))
      (.whynot (.var 0 true)))))] := by
    have b1 := LLProof.derel (LLProof.ax (LLForm.var 0 false))
    have b2 := LLProof.derel (sw b1)
    have b3 := LLProof.par (sw b2)
    have b4 := LLProof.bang (Γ := []) trivial b3
    exact LLProof.derel (LLProof.ex (fun b => cond b (LLForm.nvar 0 false) (LLForm.var 0 false)) b4)
  exact ⟨⟨sound, hnp1, hnp2, hnp3⟩, ⟨hco, fun k P A => hsubEq A k P, hdne⟩, hP3,
    ⟨p4a, p4b, p4c, p4d, p4e⟩⟩
