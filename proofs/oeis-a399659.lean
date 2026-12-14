import OMAStatements.S_oeis_a399659

/-!
# Proof of OEIS A399659

Assembled under Apache-2.0 from:
- Reduction `reductions/oeis-a399659.R1.lean` (@darbybailey, crediting Sourabh Kumar Soni)
- Step H1 from open PR #162405 (`proofs/oeis-a399659.R1.H1.lean`, @walterreade)
- Step H2 (`proofs/oeis-a399659.R1.H2.lean`, @walterreade)
- Step H3 (`proofs/oeis-a399659.R1.H3.lean`, @walterreade)
-/

section
/-!
Reduction of the A399659 recurrence conjecture via the Jacobi continued
fraction of Barnabei, Castronuovo and Silimbani, Corollary 8.19. The N-th
finite section works backwards from a zero terminal inverse. A zero of
the analytic denominator counts only where the numerator is nonzero.

Prior work on A399659: Sourabh Kumar Soni documented the non-D-finiteness
result and the pole argument on 27 November 2026, before this reduction.
His Lean development treats the explicit fraction and derives the counting
result assuming the enumeration identity. This file's contribution is the
board-specific implication from the three hypotheses below.
https://github.com/sourabhsoni0104/4321/blob/a03da5b54d38c905902f63907993c35ea2491119/formal/README.md
-/

open Filter
open scoped Topology BigOperators

namespace OMA.R_oeis_a399659_R1

/-- Identify the local limit of the concrete finite fractions with the
generating function of the permutations counted by the board. -/
def H1 : Prop :=
  let C : ℕ → ℂ → ℂ := fun N s =>
    (1 - s^4) * (List.range N).foldr (fun j tail =>
      let diag := if j = 0 then 1 - s^2 - s
                  else (1 - s^2)^2 - s^(2*j+1)*(1+s^2)
      (diag - (s^(2*j+3))^2 * tail)⁻¹) 0
  ∀ᶠ s : ℂ in 𝓝 0, ∃ v : ℂ,
    HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * (s / (1+s^2))^n) v ∧
    Tendsto (fun N => C N s) atTop (𝓝 v)

/-- The explicit fraction has a meromorphic continuation on the disk with
infinitely many genuine poles. Fredholm determinants of the normalized
Jacobi matrix and its first minor give the denominator and numerator. -/
def H2 : Prop :=
  let C : ℕ → ℂ → ℂ := fun N s =>
    (1 - s^4) * (List.range N).foldr (fun j tail =>
      let diag := if j = 0 then 1 - s^2 - s
                  else (1 - s^2)^2 - s^(2*j+1)*(1+s^2)
      (diag - (s^(2*j+3))^2 * tail)⁻¹) 0
  ∃ A B : ℂ → ℂ,
    AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1} ∧
    AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1} ∧ B 0 ≠ 0 ∧
    (∀ᶠ s : ℂ in 𝓝 0, Tendsto (fun N => C N s) atTop (𝓝 (A s / B s))) ∧
    Set.Infinite {s : ℂ | ‖s‖ < 1 ∧ B s = 0 ∧ A s ≠ 0}

/-- A polynomial-coefficient recurrence permits only finitely many poles
of any meromorphic continuation under this rational change of variable. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℕ) (d : ℕ) (P : Fin (d + 1) → Polynomial ℤ),
    (∃ i, P i ≠ 0) →
    (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n : ℤ) * (b (n+i) : ℤ) = 0) →
    ∀ A B : ℂ → ℂ,
      AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1} →
      AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1} → B 0 ≠ 0 →
      (∀ᶠ s : ℂ in 𝓝 0,
        HasSum (fun n : ℕ => (b n : ℂ) * (s / (1+s^2))^n) (A s / B s)) →
      Set.Finite {s : ℂ | ‖s‖ < 1 ∧ B s = 0 ∧ A s ≠ 0}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399659.main := by
  intro h₁ h₂ h₃ recurrence
  obtain ⟨d, P, hP, hrec⟩ := recurrence
  obtain ⟨A, B, ha, hb, hb0, hlimit, hinfinite⟩ := h₂
  apply hinfinite
  apply h₃ OMA.S_oeis_a399659.a d P hP hrec A B ha hb hb0
  unfold H1 at h₁
  dsimp only at h₁
  filter_upwards [h₁, hlimit] with s hs hl
  obtain ⟨v, hsum, hv⟩ := hs
  have heq : v = A s / B s := tendsto_nhds_unique hv hl
  exact heq ▸ hsum

end OMA.R_oeis_a399659_R1
end

section
/-!
Proof of OMA.R_oeis_a399659_R1.H1: for s near 0, the generating function of
4321- and 4231-avoiding involutions evaluated at x = s / (1 + s^2) converges to
the limit of the explicit continued fraction C N s.
-/

namespace OMA_A399659_H1

open Filter
open scoped Topology BigOperators

-- ============================================================================
-- Part A: Bijection between 4321,4231-avoiding involutions and automaton walks
-- ============================================================================

inductive Step where
  | U : Step
  | D : Step
  | H : Step
  deriving DecidableEq

instance : Fintype Step where
  elems := {Step.U, Step.D, Step.H}
  complete x := by cases x <;> simp

def trans (st : ℕ × ℕ) (s : Step) : Option (ℕ × ℕ) :=
  match s with
  | Step.U => some (st.1 + 1, st.2)
  | Step.D => if st.1 = 0 then none else some (st.1 - 1, st.2 - 1)
  | Step.H => if st.2 = 0 then some (st.1, st.1) else none

def runWalk : ∀ {n : ℕ}, (Fin n → Step) → Option (ℕ × ℕ)
  | 0, _ => some (0, 0)
  | n + 1, w => (runWalk (fun i : Fin n => w i.castSucc)).bind (fun st => trans st (w (Fin.last n)))

def p : ℕ → ℕ → ℕ → ℕ
  | 0, h, r => if h = 0 ∧ r = 0 then 1 else 0
  | n + 1, h, r =>
      (if 0 < h then p n (h - 1) r else 0) +
      (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) +
      (if r = h then p n h 0 else 0)

lemma p_eq_zero_of_lt {n h r : ℕ} (hgt : h < r) : p n h r = 0 := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · omega
      · rfl
  | succ n ih =>
      simp only [p]
      have h1 : (if 0 < h then p n (h - 1) r else 0) = 0 := by
        split_ifs with hp
        · exact ih (by omega)
        · rfl
      have h2 : (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) = 0 := by
        split_ifs with hr
        · omega
        · exact ih (by omega)
      have h3 : (if r = h then p n h 0 else 0) = 0 := by
        split_ifs with heq
        · omega
        · rfl
      omega

lemma p_eq_zero_of_gt_n {n h r : ℕ} (hgt : n < h) : p n h r = 0 := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · omega
      · rfl
  | succ n ih =>
      simp only [p]
      have h1 : (if 0 < h then p n (h - 1) r else 0) = 0 := by
        split_ifs with hp
        · exact ih (by omega)
        · rfl
      have h2 : (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) = 0 := by
        split_ifs with hr
        · rw [ih (by omega), ih (by omega)]
        · exact ih (by omega)
      have h3 : (if r = h then p n h 0 else 0) = 0 := by
        split_ifs with heq
        · exact ih (by omega)
        · rfl
      omega

lemma runWalk_le {n : ℕ} {w : Fin n → Step} {h r : ℕ}
    (hw : runWalk w = some (h, r)) : r ≤ h ∧ h ≤ n := by
  induction n generalizing h r with
  | zero =>
      simp only [runWalk, Option.some.injEq, Prod.mk.injEq] at hw
      omega
  | succ n ih =>
      simp only [runWalk, Option.bind_eq_some_iff] at hw
      rcases hw with ⟨⟨h', r'⟩, hprev, hstep⟩
      obtain ⟨hle, hbn⟩ := ih hprev
      cases hlast : w (Fin.last n)
      · rw [hlast] at hstep; simp only [trans, Option.some.injEq, Prod.mk.injEq] at hstep; omega
      · rw [hlast] at hstep; simp only [trans] at hstep
        by_cases hz : h' = 0
        · simp [hz] at hstep
        · simp [hz] at hstep; omega
      · rw [hlast] at hstep; simp only [trans] at hstep
        by_cases hz : r' = 0
        · simp [hz] at hstep; omega
        · simp [hz] at hstep

abbrev ValidWalkTo (n h r : ℕ) := {w : Fin n → Step // runWalk w = some (h, r)}

lemma card_validWalkTo (n h r : ℕ) : Fintype.card (ValidWalkTo n h r) = p n h r := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩
        have : Unique (ValidWalkTo 0 0 0) :=
          { default := ⟨Fin.elim0, rfl⟩
            uniq := fun ⟨w, _⟩ => Subtype.ext (funext fun i => i.elim0) }
        exact Fintype.card_unique
      · have : IsEmpty (ValidWalkTo 0 h r) :=
          ⟨fun ⟨_, hw⟩ => h0 (by simp [runWalk, eq_comm] at hw; exact hw)⟩
        exact Fintype.card_eq_zero
  | succ n ih =>
      have hcard_split :
          Fintype.card (ValidWalkTo (n + 1) h r) =
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} +
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.D} +
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} := by
        let e : ValidWalkTo (n + 1) h r ≃
            ({w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} ⊕
             {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.D}) ⊕
            {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} :=
          { toFun := fun w =>
              if hU : w.1 (Fin.last n) = Step.U then Sum.inl (Sum.inl ⟨w, hU⟩)
              else if hD : w.1 (Fin.last n) = Step.D then Sum.inl (Sum.inr ⟨w, hD⟩)
              else Sum.inr ⟨w, by cases hs : w.1 (Fin.last n) <;> simp_all⟩
            invFun := fun s =>
              match s with
              | Sum.inl (Sum.inl x) => x.1
              | Sum.inl (Sum.inr x) => x.1
              | Sum.inr x => x.1
            left_inv := fun w => by
              dsimp only
              by_cases hU : w.1 (Fin.last n) = Step.U
              · simp [hU]
              · by_cases hD : w.1 (Fin.last n) = Step.D <;> simp [hU, hD]
            right_inv := fun s => by
              rcases s with (⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩ <;> simp [hw] }
        rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
      rw [hcard_split, p]
      congr 1
      · congr 1
        · split_ifs with hp
          · rw [← ih (h - 1) r]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                  change w (Fin.last n) = Step.U at hlast
                  rw [runWalk, hlast] at hw
                  simp only [Option.bind_eq_some_iff, trans, Option.some.injEq, Prod.mk.injEq] at hw
                  rcases hw with ⟨⟨h', r'⟩, hprev, heq1, heq2⟩
                  rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.U, by
                  rw [runWalk]
                  have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.U i.castSucc) = w' := by
                    funext i; simp
                  rw [h1, hw', Option.bind_some, Fin.snoc_last]
                  simp only [trans, Option.some.injEq, Prod.mk.injEq]
                  exact ⟨Nat.sub_add_cancel hp, trivial⟩⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.U at hlast
                  apply Subtype.ext; apply Subtype.ext; funext i
                  dsimp only
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last, hlast]
                  · intro j; simp
                right_inv := fun ⟨w', hw'⟩ => by
                  apply Subtype.ext; funext i; simp }
          · have : IsEmpty {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} :=
              ⟨fun ⟨⟨w, hw⟩, hlast⟩ => by
                change w (Fin.last n) = Step.U at hlast
                rw [runWalk, hlast] at hw
                simp only [Option.bind_eq_some_iff, trans, Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨⟨h', r'⟩, _, heq1, _⟩
                omega⟩
            exact Fintype.card_eq_zero
        · split_ifs with hr
          · subst hr
            rw [← ih (h + 1) 0, ← ih (h + 1) 1, ← Fintype.card_sum]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ =>
                  if hr0 : runWalk (fun i : Fin n => w i.castSucc) = some (h + 1, 0) then
                    Sum.inl ⟨fun i => w i.castSucc, hr0⟩
                  else
                    Sum.inr ⟨fun i => w i.castSucc, by
                      change w (Fin.last n) = Step.D at hlast
                      rw [runWalk, hlast] at hw
                      simp only [Option.bind_eq_some_iff, trans] at hw
                      rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                      by_cases hz : h' = 0
                      · simp [hz] at heq
                      · simp [hz] at heq
                        have hr1 : r' = 1 := by
                          by_contra hne
                          have : r' = 0 := by omega
                          exact hr0 (by rw [hprev]; congr 1; ext <;> dsimp only <;> omega)
                        rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun s =>
                  match s with
                  | Sum.inl ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                      rw [runWalk]
                      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                        funext i; simp
                      rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                  | Sum.inr ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                      rw [runWalk]
                      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                        funext i; simp
                      rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.D at hlast
                  dsimp only
                  by_cases hr0 : runWalk (fun i : Fin n => w i.castSucc) = some (h + 1, 0)
                  · rw [dif_pos hr0]
                    apply Subtype.ext; apply Subtype.ext; funext i
                    dsimp only
                    refine Fin.lastCases ?_ ?_ i
                    · rw [Fin.snoc_last, hlast]
                    · intro j; simp
                  · rw [dif_neg hr0]
                    apply Subtype.ext; apply Subtype.ext; funext i
                    dsimp only
                    refine Fin.lastCases ?_ ?_ i
                    · rw [Fin.snoc_last, hlast]
                    · intro j; simp
                right_inv := fun s => by
                  rcases s with ⟨w', hw'⟩ | ⟨w', hw'⟩
                  · dsimp only
                    have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                      funext i; simp
                    rw [dif_pos (by rw [h1]; exact hw')]
                    apply congrArg Sum.inl; apply Subtype.ext; exact h1
                  · dsimp only
                    have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                      funext i; simp
                    have hne : ¬ runWalk (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) =
                        some (h + 1, 0) := by
                      rw [h1, hw']; simp
                    rw [dif_neg hne]
                    apply congrArg Sum.inr; apply Subtype.ext; exact h1 }
          · rw [← ih (h + 1) (r + 1)]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                  change w (Fin.last n) = Step.D at hlast
                  rw [runWalk, hlast] at hw
                  simp only [Option.bind_eq_some_iff, trans] at hw
                  rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                  by_cases hz : h' = 0
                  · simp [hz] at heq
                  · simp [hz] at heq
                    rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                  rw [runWalk]
                  have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                    funext i; simp
                  rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.D at hlast
                  apply Subtype.ext; apply Subtype.ext; funext i
                  dsimp only
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last, hlast]
                  · intro j; simp
                right_inv := fun ⟨w', hw'⟩ => by
                  apply Subtype.ext; funext i; simp }
      · split_ifs with heq
        · subst heq
          rw [← ih r 0]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                change w (Fin.last n) = Step.H at hlast
                rw [runWalk, hlast] at hw
                simp only [Option.bind_eq_some_iff, trans] at hw
                rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                by_cases hz : r' = 0
                · simp [hz] at heq
                  rw [hprev]; congr 1; ext <;> dsimp only <;> omega
                · simp [hz] at heq⟩
              invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.H, by
                rw [runWalk]
                have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.H i.castSucc) = w' := by
                  funext i; simp
                rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
              left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                change w (Fin.last n) = Step.H at hlast
                apply Subtype.ext; apply Subtype.ext; funext i
                dsimp only
                refine Fin.lastCases ?_ ?_ i
                · rw [Fin.snoc_last, hlast]
                · intro j; simp
              right_inv := fun ⟨w', hw'⟩ => by
                apply Subtype.ext; funext i; simp }
        · have : IsEmpty {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} :=
            ⟨fun ⟨⟨w, hw⟩, hlast⟩ => by
              change w (Fin.last n) = Step.H at hlast
              rw [runWalk, hlast] at hw
              simp only [Option.bind_eq_some_iff, trans] at hw
              rcases hw with ⟨⟨h', r'⟩, _, hstep⟩
              by_cases hz : r' = 0
              · simp [hz] at hstep; omega
              · simp [hz] at hstep⟩
          exact Fintype.card_eq_zero

lemma sum_p_le_three_pow (n : ℕ) :
    ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r ≤ 3 ^ n := by
  have h1 : ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r =
      Fintype.card (Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1) := by
    simp only [Fintype.card_sigma, card_validWalkTo]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; funext h
    rw [← Fin.sum_univ_eq_sum_range]
  rw [h1]
  have hinj : Function.Injective
      (fun x : Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1 => x.2.2.1) := by
    rintro ⟨⟨h1, _⟩, ⟨r1, _⟩, ⟨w1, hw1⟩⟩ ⟨⟨h2, _⟩, ⟨r2, _⟩, ⟨w2, hw2⟩⟩ heq
    dsimp only at heq
    subst heq
    rw [hw1] at hw2
    simp only [Option.some.injEq, Prod.mk.injEq] at hw2
    rcases hw2 with ⟨rfl, rfl⟩
    rfl
  calc Fintype.card (Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1)
      ≤ Fintype.card (Fin n → Step) := Fintype.card_le_of_injective _ hinj
    _ = 3 ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have : Fintype.card Step = 3 := by decide
        rw [this]

-- Prefix runner of a walk w : Fin n → Step up to k ≤ n
def runPrefix {n : ℕ} (w : Fin n → Step) : (k : ℕ) → k ≤ n → Option (ℕ × ℕ)
  | 0, _ => some (0, 0)
  | k + 1, hk =>
      (runPrefix w k (Nat.le_of_succ_le hk)).bind (fun st => trans st (w ⟨k, hk⟩))

lemma runPrefix_eq_runWalk {n : ℕ} (w : Fin n → Step) (k : ℕ) (hk : k ≤ n) :
    runPrefix w k hk = runWalk (fun i : Fin k => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [runPrefix, runWalk]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl

lemma runPrefix_n {n : ℕ} (w : Fin n → Step) :
    runPrefix w n le_rfl = runWalk w := by
  rw [runPrefix_eq_runWalk]

-- Count of a given step among indices < k
def stepCount {n : ℕ} (w : Fin n → Step) (s : Step) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ w i = s)).card

lemma stepCount_zero {n : ℕ} (w : Fin n → Step) (s : Step) : stepCount w s 0 = 0 := by
  simp [stepCount]

lemma stepCount_succ {n : ℕ} (w : Fin n → Step) (s : Step) (k : ℕ) (hk : k < n) :
    stepCount w s (k + 1) = stepCount w s k + if w ⟨k, hk⟩ = s then 1 else 0 := by
  unfold stepCount
  have hdisj :
      Finset.univ.filter (fun i : Fin n => i.1 < k + 1 ∧ w i = s) =
      Finset.univ.filter (fun i : Fin n => i.1 < k ∧ w i = s) ∪
      Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hws⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact Or.inl ⟨hlt, hws⟩
      · exact Or.inr ⟨heq, hws⟩
    · rintro (⟨hlt, hws⟩ | ⟨heq, hws⟩)
      · exact ⟨Nat.lt_succ_of_lt hlt, hws⟩
      · exact ⟨by omega, hws⟩
  rw [hdisj, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hwk
    · have : Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) = {⟨k, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        constructor
        · rintro ⟨hi, _⟩; exact hi
        · rintro rfl; exact ⟨rfl, hwk⟩
      rw [this, Finset.card_singleton]
    · have : Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hi hws
        have : i = ⟨k, hk⟩ := Fin.ext hi
        exact hwk (this ▸ hws)
      rw [this, Finset.card_empty]
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

-- Characterization of runWalk = some (0, 0) in terms of stepCount
lemma runPrefix_some_of_le {n : ℕ} {w : Fin n → Step} {h0 r0 : ℕ}
    (hw : runWalk w = some (h0, r0)) (k : ℕ) (hk : k ≤ n) :
    ∃ h r, runPrefix w k hk = some (h, r) := by
  rw [← runPrefix_n] at hw
  have hstep : ∀ m (hm : m ≤ n), k ≤ m → (∃ h r, runPrefix w m hm = some (h, r)) →
      ∃ h r, runPrefix w k hk = some (h, r) := by
    intro m
    induction m with
    | zero =>
        intro hm hkm hex
        have : k = 0 := Nat.eq_zero_of_le_zero hkm
        subst this; exact hex
    | succ m ih =>
        intro hm hkm hex
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact hex
        · rcases hex with ⟨h, r, hEq⟩
          simp only [runPrefix, Option.bind_eq_some_iff] at hEq
          rcases hEq with ⟨⟨h', r'⟩, hprev, _⟩
          exact ih (Nat.le_of_succ_le hm) (Nat.le_of_lt_succ hlt) ⟨h', r', hprev⟩
  exact hstep n le_rfl hk ⟨h0, r0, hw⟩

lemma runPrefix_height {n : ℕ} {w : Fin n → Step} {k h r : ℕ} (hk : k ≤ n)
    (hrun : runPrefix w k hk = some (h, r)) :
    stepCount w Step.D k ≤ stepCount w Step.U k ∧
    h = stepCount w Step.U k - stepCount w Step.D k := by
  induction k generalizing h r with
  | zero =>
      simp only [runPrefix, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp [stepCount_zero]
  | succ k ih =>
      simp only [runPrefix, Option.bind_eq_some_iff] at hrun
      rcases hrun with ⟨⟨h', r'⟩, hprev, htr⟩
      obtain ⟨hle, hh'⟩ := ih (Nat.le_of_succ_le hk) hprev
      have hU := stepCount_succ w Step.U k hk
      have hD := stepCount_succ w Step.D k hk
      cases hwk : w ⟨k, hk⟩
      · rw [hwk] at htr hU hD
        simp only [trans, Option.some.injEq, Prod.mk.injEq] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        omega
      · rw [hwk] at htr hU hD; simp only [trans] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        by_cases hz : h' = 0
        · simp [hz] at htr
        · simp [hz] at htr; omega
      · rw [hwk] at htr hU hD; simp only [trans] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        by_cases hz : r' = 0
        · simp [hz] at htr; omega
        · simp [hz] at htr

lemma runPrefix_r_lower_bound {n : ℕ} {w : Fin n → Step} {j k : ℕ}
    (hj : j < n) (hk : k ≤ n) (hjk : j < k) (hwj : w ⟨j, hj⟩ = Step.H)
    {hj_val rj_val hk_val rk_val : ℕ}
    (hrj : runPrefix w j (Nat.le_of_lt hj) = some (hj_val, rj_val))
    (hrk : runPrefix w k hk = some (hk_val, rk_val))
    (hnoH : ∀ m (hm : m < n), j < m → m < k → w ⟨m, hm⟩ ≠ Step.H) :
    hj_val ≤ rk_val + (stepCount w Step.D k - stepCount w Step.D j) := by
  induction k generalizing hk_val rk_val with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heq | hlt
      · have hjm : m = j := Nat.succ.inj heq.symm
        subst hjm
        simp only [runPrefix, hrj, Option.bind_some, hwj, trans] at hrk
        by_cases hz : rj_val = 0
        · simp [hz] at hrk
          have hD := stepCount_succ w Step.D m hj
          rw [hwj] at hD
          simp only [reduceCtorEq, ↓reduceIte] at hD
          omega
        · simp [hz] at hrk
      · -- j < m
        have hjm : j < m := Nat.lt_of_succ_lt_succ hlt
        simp only [runPrefix, Option.bind_eq_some_iff] at hrk
        rcases hrk with ⟨⟨hm_val, rm_val⟩, hrm, htr⟩
        have hih := ih (Nat.le_of_succ_le hk) hjm hrm
          (fun t ht hjt htm => hnoH t ht hjt (Nat.lt_succ_of_lt htm))
        have hnotH : w ⟨m, hk⟩ ≠ Step.H := hnoH m hk hjm (Nat.lt_succ_self m)
        have hD := stepCount_succ w Step.D m hk
        have hDmono : stepCount w Step.D j ≤ stepCount w Step.D m := by
          unfold stepCount
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hjm, hi.2⟩
        cases hwm : w ⟨m, hk⟩
        · rw [hwm] at htr hD
          simp only [trans, Option.some.injEq, Prod.mk.injEq] at htr
          simp only [reduceCtorEq, ↓reduceIte] at hD
          omega
        · rw [hwm] at htr hD
          simp only [trans] at htr
          simp only [↓reduceIte] at hD
          by_cases hz : hm_val = 0
          · simp [hz] at htr
          · simp [hz] at htr; omega
        · exact absurd hwm hnotH

-- Converse: if height >= 0 at all prefixes and between any two H steps there are >= h(j) D steps,
-- then runPrefix succeeds at every k with exact r value
lemma runPrefix_of_conditions {n : ℕ} (w : Fin n → Step)
    (hnonneg : ∀ k ≤ n, stepCount w Step.D k ≤ stepCount w Step.U k)
    (hHcond : ∀ j k (hj : j < n) (hk : k < n), j < k →
      w ⟨j, hj⟩ = Step.H → w ⟨k, hk⟩ = Step.H →
      stepCount w Step.U j - stepCount w Step.D j ≤ stepCount w Step.D k - stepCount w Step.D j) :
    ∀ k (hk : k ≤ n), ∃ r,
      runPrefix w k hk = some (stepCount w Step.U k - stepCount w Step.D k, r) ∧
      (r = 0 ∨ ∃ j, ∃ hj : j < k, w ⟨j, lt_of_lt_of_le hj hk⟩ = Step.H ∧
        r = (stepCount w Step.U j - stepCount w Step.D j) -
            (stepCount w Step.D k - stepCount w Step.D j)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact ⟨0, by simp [runPrefix, stepCount_zero], Or.inl rfl⟩
  | succ k ih =>
      intro hk
      obtain ⟨r, hrun, hrprop⟩ := ih (Nat.le_of_succ_le hk)
      have hU := stepCount_succ w Step.U k hk
      have hD := stepCount_succ w Step.D k hk
      have hle_k := hnonneg k (Nat.le_of_succ_le hk)
      have hle_k1 := hnonneg (k + 1) hk
      simp only [runPrefix, hrun, Option.bind_some]
      cases hwk : w ⟨k, hk⟩ <;> rw [hwk] at hU hD <;> simp only [trans]
      · -- Step.U
        simp only [↓reduceIte, reduceCtorEq] at hU hD
        refine ⟨r, ?_, ?_⟩
        · congr 1; ext <;> omega
        · rcases hrprop with rfl | ⟨j, hj, hwj, hrj⟩
          · exact Or.inl rfl
          · right
            refine ⟨j, Nat.lt_succ_of_lt hj, hwj, ?_⟩
            rw [hD, add_zero]; exact hrj
      · -- Step.D
        simp only [↓reduceIte, reduceCtorEq] at hU hD
        have hpos : stepCount w Step.U k - stepCount w Step.D k ≠ 0 := by omega
        rw [if_neg hpos]
        refine ⟨r - 1, ?_, ?_⟩
        · congr 1; ext <;> omega
        · rcases hrprop with rfl | ⟨j, hj, hwj, hrj⟩
          · exact Or.inl rfl
          · have hDj : stepCount w Step.D j ≤ stepCount w Step.D k := by
              unfold stepCount
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨lt_trans hi.1 hj, hi.2⟩
            right
            refine ⟨j, Nat.lt_succ_of_lt hj, hwj, ?_⟩
            omega
      · -- Step.H
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        have hr0 : r = 0 := by
          rcases hrprop with h | ⟨j, hj, hwj, hrj⟩
          · exact h
          · have hbound := hHcond j k (lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) hk hj hwj hwk
            omega
        rw [if_pos hr0]
        refine ⟨stepCount w Step.U k - stepCount w Step.D k, ?_, ?_⟩
        · congr 1; ext <;> omega
        · right
          refine ⟨k, Nat.lt_succ_self k, hwk, ?_⟩
          omega

-- Good involutions subtype matching OMA.S_oeis_a399659.a
abbrev GoodInv (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) //
    σ * σ = 1 ∧ ¬ OMA.S_oeis_a399659.Contains4321 σ ∧ ¬ OMA.S_oeis_a399659.Contains4231 σ}

lemma inv_apply_apply {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1) (i : Fin n) :
    σ (σ i) = i := by
  have := Equiv.Perm.ext_iff.mp hinv i
  simpa [Equiv.Perm.mul_apply] using this

def invToStep {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Step :=
  if i < σ i then Step.U
  else if σ i < i then Step.D
  else Step.H

lemma inv_openers_mono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1)
    (h4321 : ¬ OMA.S_oeis_a399659.Contains4321 σ) {i j : Fin n}
    (_hi : i < σ i) (hj : j < σ j) (hij : i < j) : σ i < σ j := by
  by_contra hle
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => ne_of_lt hij (σ.injective heq.symm))
  apply h4321
  refine ⟨i, j, σ j, σ i, hij, hj, hlt, ?_, ?_, ?_⟩
  · rw [inv_apply_apply hinv, inv_apply_apply hinv]; exact hij
  · rw [inv_apply_apply hinv]; exact hj
  · exact hlt

lemma inv_closers_mono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1)
    (h4321 : ¬ OMA.S_oeis_a399659.Contains4321 σ) {i j : Fin n}
    (hi : σ i < i) (hj : σ j < j) (hij : i < j) : σ i < σ j := by
  by_contra hle
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => ne_of_lt hij (σ.injective heq.symm))
  have h1 := inv_openers_mono hinv h4321 (by rw [inv_apply_apply hinv]; exact hj)
    (by rw [inv_apply_apply hinv]; exact hi) hlt
  rw [inv_apply_apply hinv, inv_apply_apply hinv] at h1
  exact not_lt.mpr (le_of_lt hij) h1

lemma invToStep_eq_U {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.U ↔ i < σ i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · simp [h1]
  · by_cases h2 : σ i < i <;> simp [h1, h2]

lemma invToStep_eq_D {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.D ↔ σ i < i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · have h2 : ¬ σ i < i := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : σ i < i <;> simp [h1, h2]

lemma invToStep_eq_H {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.H ↔ σ i = i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · have hne : σ i ≠ i := ne_of_gt h1
    simp [h1, hne]
  · by_cases h2 : σ i < i
    · have hne : σ i ≠ i := ne_of_lt h2
      simp [h1, h2, hne]
    · have heq : σ i = i := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [heq]

lemma invToWalk_valid {n : ℕ} (g : GoodInv n) : runWalk (invToStep g.1) = some (0, 0) := by
  rcases g with ⟨σ, hinv, h4321, h4231⟩
  have hU_eq : ∀ k, stepCount (invToStep σ) Step.U k =
      (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < σ i)).card := by
    intro k; unfold stepCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_U]
  have hD_eq : ∀ k, stepCount (invToStep σ) Step.D k =
      (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ σ i < i)).card := by
    intro k; unfold stepCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_D]
  have hnonneg : ∀ k ≤ n, stepCount (invToStep σ) Step.D k ≤ stepCount (invToStep σ) Step.U k := by
    intro k _
    rw [hU_eq, hD_eq]
    refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨lt_trans hi.2 hi.1, ?_⟩
      rw [inv_apply_apply hinv]; exact hi.2
    · intro a _ b _ hab; exact σ.injective hab
  have htotal : stepCount (invToStep σ) Step.U n = stepCount (invToStep σ) Step.D n := by
    apply le_antisymm
    · rw [hU_eq, hD_eq]
      refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(σ i).2, by rw [inv_apply_apply hinv]; exact hi.2⟩
      · intro a _ b _ hab; exact σ.injective hab
    · exact hnonneg n le_rfl
  have hHcond : ∀ j k (hj : j < n) (hk : k < n), j < k →
      invToStep σ ⟨j, hj⟩ = Step.H → invToStep σ ⟨k, hk⟩ = Step.H →
      stepCount (invToStep σ) Step.U j - stepCount (invToStep σ) Step.D j ≤
      stepCount (invToStep σ) Step.D k - stepCount (invToStep σ) Step.D j := by
    intro j k hj hk hjk hwj hwk
    have hfixj : σ ⟨j, hj⟩ = ⟨j, hj⟩ := (invToStep_eq_H σ ⟨j, hj⟩).mp hwj
    have hfixk : σ ⟨k, hk⟩ = ⟨k, hk⟩ := (invToStep_eq_H σ ⟨k, hk⟩).mp hwk
    have hle_Uk : stepCount (invToStep σ) Step.U j ≤ stepCount (invToStep σ) Step.D k := by
      rw [hU_eq, hD_eq]
      refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨?_, by rw [inv_apply_apply hinv]; exact hi.2⟩
        by_contra hge
        have hlt_k : (⟨k, hk⟩ : Fin n) < σ i := by
          have hne : σ i ≠ ⟨k, hk⟩ := fun heq => by
            have := σ.injective (heq.trans hfixk.symm)
            have : i.1 = k := congrArg Fin.val this
            omega
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
        apply h4231
        refine ⟨i, ⟨j, hj⟩, ⟨k, hk⟩, σ i, hi.1, hjk, hlt_k, ?_, ?_, ?_⟩
        · rw [inv_apply_apply hinv, hfixj]; exact hi.1
        · rw [hfixj, hfixk]; exact hjk
        · rw [hfixk]; exact hlt_k
      · intro a _ b _ hab; exact σ.injective hab
    omega
  obtain ⟨r, hrun, hrprop⟩ := runPrefix_of_conditions (invToStep σ) hnonneg hHcond n le_rfl
  rw [← runPrefix_n, hrun]
  congr 1
  ext
  · dsimp only; omega
  · dsimp only
    rcases hrprop with hr0 | ⟨j, hj, hwj, hrj⟩
    · exact hr0
    · have hUj_le_Dn : stepCount (invToStep σ) Step.U j ≤ stepCount (invToStep σ) Step.D n := by
        rw [hU_eq, hD_eq]
        refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨(σ i).2, by rw [inv_apply_apply hinv]; exact hi.2⟩
        · intro a _ b _ hab; exact σ.injective hab
      omega

-- Inverse construction: from a valid walk w : ValidWalkTo n 0 0, build the FIFO involution
def walkUset {n : ℕ} (w : ValidWalkTo n 0 0) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.1 i = Step.U)

def walkDset {n : ℕ} (w : ValidWalkTo n 0 0) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.1 i = Step.D)

lemma walkCardEq {n : ℕ} (w : ValidWalkTo n 0 0) : (walkUset w).card = (walkDset w).card := by
  have hrun := runPrefix_height le_rfl ((runPrefix_n w.1).trans w.2)
  have hUn : (walkUset w).card = stepCount w.1 Step.U n := by
    unfold walkUset stepCount; congr 1; ext x; simp
  have hDn : (walkDset w).card = stepCount w.1 Step.D n := by
    unfold walkDset stepCount; congr 1; ext x; simp
  omega

noncomputable def walkToFun {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) : Fin n :=
  if hU : i ∈ walkUset w then
    (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hU⟩)
  else if hD : i ∈ walkDset w then
    (walkUset w).orderEmbOfFin rfl (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hD⟩)
  else i

lemma walkToFun_involutive {n : ℕ} (w : ValidWalkTo n 0 0) : Function.Involutive (walkToFun w) := by
  intro i
  unfold walkToFun
  by_cases hU : i ∈ walkUset w
  · rw [dif_pos hU]
    set idx := ((walkUset w).orderIsoOfFin rfl).symm ⟨i, hU⟩
    have hmemD : (walkDset w).orderEmbOfFin (walkCardEq w).symm idx ∈ walkDset w :=
      Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm idx
    have hnotU : (walkDset w).orderEmbOfFin (walkCardEq w).symm idx ∉ walkUset w := by
      simp only [walkUset, walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at hmemD ⊢
      rw [hmemD]; decide
    rw [dif_neg hnotU, dif_pos hmemD]
    have hidxD : ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm
        ⟨(walkDset w).orderEmbOfFin (walkCardEq w).symm idx, hmemD⟩ = idx := by
      apply ((walkDset w).orderIsoOfFin (walkCardEq w).symm).injective
      simp only [OrderIso.apply_symm_apply]
      rfl
    rw [hidxD]
    exact congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hU⟩)
  · rw [dif_neg hU]
    by_cases hD : i ∈ walkDset w
    · rw [dif_pos hD]
      set idx := ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hD⟩
      have hmemU : (walkUset w).orderEmbOfFin rfl idx ∈ walkUset w :=
        Finset.orderEmbOfFin_mem (walkUset w) rfl idx
      rw [dif_pos hmemU]
      have hidxU : ((walkUset w).orderIsoOfFin rfl).symm
          ⟨(walkUset w).orderEmbOfFin rfl idx, hmemU⟩ = idx := by
        apply ((walkUset w).orderIsoOfFin rfl).injective
        simp only [OrderIso.apply_symm_apply]
        rfl
      rw [hidxU]
      exact congrArg Subtype.val
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨i, hD⟩)
    · rw [dif_neg hD, dif_neg hU, dif_neg hD]

noncomputable def walkToPerm {n : ℕ} (w : ValidWalkTo n 0 0) : Equiv.Perm (Fin n) :=
  (walkToFun_involutive w).toPerm (walkToFun w)

lemma walkToPerm_apply {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) :
    walkToPerm w i = walkToFun w i := rfl

lemma walkToPerm_mul_self {n : ℕ} (w : ValidWalkTo n 0 0) :
    walkToPerm w * walkToPerm w = 1 := by
  apply Equiv.Perm.ext
  intro i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, walkToPerm_apply]
  exact walkToFun_involutive w i

lemma walk_order_lt {n : ℕ} (w : ValidWalkTo n 0 0) (t : Fin (walkUset w).card) :
    (walkUset w).orderEmbOfFin rfl t < (walkDset w).orderEmbOfFin (walkCardEq w).symm t := by
  by_contra hge
  have hle : (walkDset w).orderEmbOfFin (walkCardEq w).symm t ≤ (walkUset w).orderEmbOfFin rfl t :=
    not_lt.mp hge
  set d := (walkDset w).orderEmbOfFin (walkCardEq w).symm t
  have hDge : t.1 + 1 ≤ stepCount w.1 Step.D (d.1 + 1) := by
    have hsub : (Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm) ⊆
        Finset.univ.filter (fun x : Fin n => x.1 < d.1 + 1 ∧ w.1 x = Step.D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hmem := Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm s
      simp only [walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hle_s : (walkDset w).orderEmbOfFin (walkCardEq w).symm s ≤ d :=
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).monotone hs
      exact ⟨Nat.lt_succ_of_le hle_s, hmem⟩
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm)).card = t.1 + 1 := by
      rw [Finset.card_image_of_injective _
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t) = Finset.Iic t := by
        ext s; simp
      rw [this, Fin.card_Iic]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hUle : stepCount w.1 Step.U (d.1 + 1) ≤ t.1 := by
    have hsub : Finset.univ.filter (fun x : Fin n => x.1 < d.1 + 1 ∧ w.1 x = Step.U) ⊆
        (Finset.univ.filter (fun s : Fin (walkUset w).card => s < t)).image
          ((walkUset w).orderEmbOfFin rfl) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxU : x ∈ walkUset w := by simp [walkUset, hx.2]
      let s := ((walkUset w).orderIsoOfFin rfl).symm ⟨x, hxU⟩
      refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxs : (walkUset w).orderEmbOfFin rfl s = x :=
          congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)
        have hlt_x : (walkUset w).orderEmbOfFin rfl s < (walkUset w).orderEmbOfFin rfl t := by
          rw [hxs]
          have hne : x ≠ (walkUset w).orderEmbOfFin rfl t := by
            intro heq
            have hxD : x = d := Fin.ext (le_antisymm (Nat.le_of_lt_succ hx.1) (heq ▸ hle))
            have hdD : w.1 d = Step.D := by
              have := Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm t
              simp only [walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            rw [hxD, hdD] at hx; cases hx.2
          exact lt_of_le_of_ne (le_trans (Nat.le_of_lt_succ hx.1) hle) hne
        exact ((walkUset w).orderEmbOfFin rfl).lt_iff_lt.mp hlt_x
      · exact congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s < t)).image
        ((walkUset w).orderEmbOfFin rfl)).card = t.1 := by
      rw [Finset.card_image_of_injective _ ((walkUset w).orderEmbOfFin rfl).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s < t) = Finset.Iio t := by
        ext s; simp
      rw [this, Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_img)
  obtain ⟨h, r, hrun⟩ := runPrefix_some_of_le w.2 (d.1 + 1) d.2
  have hheight : stepCount w.1 Step.D (d.1 + 1) ≤ stepCount w.1 Step.U (d.1 + 1) :=
    (runPrefix_height d.2 hrun).1
  omega

lemma walkToPerm_step_lt {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) :
    (w.1 i = Step.U → i < walkToPerm w i) ∧
    (w.1 i = Step.D → walkToPerm w i < i) ∧
    (w.1 i = Step.H → walkToPerm w i = i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hU
    have hiU : i ∈ walkUset w := by simp [walkUset, hU]
    rw [walkToPerm_apply, walkToFun, dif_pos hiU]
    have hi_eq : (walkUset w).orderEmbOfFin rfl (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) = i :=
      congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hiU⟩)
    calc i = (walkUset w).orderEmbOfFin rfl (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) := hi_eq.symm
      _ < (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) :=
          walk_order_lt w _
  · intro hD
    have hiD : i ∈ walkDset w := by simp [walkDset, hD]
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hD]
    rw [walkToPerm_apply, walkToFun, dif_neg hiNotU, dif_pos hiD]
    have hi_eq : (walkDset w).orderEmbOfFin (walkCardEq w).symm
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩) = i :=
      congrArg Subtype.val
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨i, hiD⟩)
    calc (walkUset w).orderEmbOfFin rfl
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩)
        < (walkDset w).orderEmbOfFin (walkCardEq w).symm
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩) := walk_order_lt w _
      _ = i := hi_eq
  · intro hH
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hH]
    have hiNotD : i ∉ walkDset w := by simp [walkDset, hH]
    rw [walkToPerm_apply, walkToFun, dif_neg hiNotU, dif_neg hiNotD]

lemma walkToPerm_mono_same_step {n : ℕ} (w : ValidWalkTo n 0 0) {i j : Fin n}
    (hij : i < j) (hsame : w.1 i = w.1 j) : walkToPerm w i < walkToPerm w j := by
  cases hwi : w.1 i
  · have hwj : w.1 j = Step.U := hsame.symm.trans hwi
    have hiU : i ∈ walkUset w := by simp [walkUset, hwi]
    have hjU : j ∈ walkUset w := by simp [walkUset, hwj]
    rw [walkToPerm_apply, walkToPerm_apply, walkToFun, walkToFun, dif_pos hiU, dif_pos hjU]
    have hlt_sub : (⟨i, hiU⟩ : walkUset w) < ⟨j, hjU⟩ := hij
    exact ((walkDset w).orderEmbOfFin (walkCardEq w).symm).lt_iff_lt.mpr
      (((walkUset w).orderIsoOfFin rfl).symm.lt_iff_lt.mpr hlt_sub)
  · have hwj : w.1 j = Step.D := hsame.symm.trans hwi
    have hiD : i ∈ walkDset w := by simp [walkDset, hwi]
    have hjD : j ∈ walkDset w := by simp [walkDset, hwj]
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hwi]
    have hjNotU : j ∉ walkUset w := by simp [walkUset, hwj]
    rw [walkToPerm_apply, walkToPerm_apply, walkToFun, walkToFun,
      dif_neg hiNotU, dif_pos hiD, dif_neg hjNotU, dif_pos hjD]
    have hlt_sub : (⟨i, hiD⟩ : walkDset w) < ⟨j, hjD⟩ := hij
    exact ((walkUset w).orderEmbOfFin rfl).lt_iff_lt.mpr
      (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm.lt_iff_lt.mpr hlt_sub)
  · have hwj : w.1 j = Step.H := hsame.symm.trans hwi
    rw [(walkToPerm_step_lt w i).2.2 hwi, (walkToPerm_step_lt w j).2.2 hwj]
    exact hij

lemma walkToPerm_not_4321 {n : ℕ} (w : ValidWalkTo n 0 0) :
    ¬ OMA.S_oeis_a399659.Contains4321 (walkToPerm w) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hlk, hkj, hji⟩
  have hne : ∀ a b : Fin n, a < b → walkToPerm w b < walkToPerm w a → w.1 a ≠ w.1 b := by
    intro a b hab hba heq
    exact not_lt.mpr (le_of_lt hba) (walkToPerm_mono_same_step w hab heq)
  have h1 := hne i j hij hji
  have h2 := hne i k (lt_trans hij hjk) (lt_trans hkj hji)
  have h3 := hne i l (lt_trans (lt_trans hij hjk) hkl) (lt_trans (lt_trans hlk hkj) hji)
  have h4 := hne j k hjk hkj
  have h5 := hne j l (lt_trans hjk hkl) (lt_trans hlk hkj)
  have h6 := hne k l hkl hlk
  cases hwi : w.1 i <;> cases hwj : w.1 j <;> cases hwk : w.1 k <;> cases hwl : w.1 l <;>
    simp_all

lemma walkToPerm_not_4231 {n : ℕ} (w : ValidWalkTo n 0 0) :
    ¬ OMA.S_oeis_a399659.Contains4231 (walkToPerm w) := by
  classical
  rintro ⟨i, j, k, l, hij, hjk, hkl, hlj, hjk_val, hki⟩
  have htriple : ∀ a b c : Fin n, a < b → b < c →
      walkToPerm w c < walkToPerm w b → walkToPerm w b < walkToPerm w a →
      w.1 a = Step.U ∧ w.1 b = Step.H ∧ w.1 c = Step.D := by
    intro a b c hab hbc hcb hba
    have hne : ∀ x y : Fin n, x < y → walkToPerm w y < walkToPerm w x → w.1 x ≠ w.1 y := by
      intro x y hxy hyx heq
      exact not_lt.mpr (le_of_lt hyx) (walkToPerm_mono_same_step w hxy heq)
    have h1 := hne a b hab hba
    have h2 := hne a c (lt_trans hab hbc) (lt_trans hcb hba)
    have h3 := hne b c hbc hcb
    have haU : w.1 a = Step.U := by
      by_contra hneU
      have ha_le : walkToPerm w a ≤ a := by
        cases hwa : w.1 a
        · exact absurd hwa hneU
        · exact le_of_lt ((walkToPerm_step_lt w a).2.1 hwa)
        · exact le_of_eq ((walkToPerm_step_lt w a).2.2 hwa)
      have hbD : w.1 b = Step.D := by
        have hlt : walkToPerm w b < b := lt_trans (lt_of_lt_of_le hba ha_le) hab
        cases hwb : w.1 b
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w b).1 hwb)) (lt_irrefl _)
        · rfl
        · rw [(walkToPerm_step_lt w b).2.2 hwb] at hlt; exact absurd hlt (lt_irrefl _)
      have hcD : w.1 c = Step.D := by
        have hlt : walkToPerm w c < c :=
          lt_trans (lt_trans (lt_of_lt_of_le (lt_trans hcb hba) ha_le) hab) hbc
        cases hwc : w.1 c
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w c).1 hwc)) (lt_irrefl _)
        · rfl
        · rw [(walkToPerm_step_lt w c).2.2 hwc] at hlt; exact absurd hlt (lt_irrefl _)
      exact h3 (hbD.trans hcD.symm)
    have hcD : w.1 c = Step.D := by
      by_contra hneD
      have hc_ge : c ≤ walkToPerm w c := by
        cases hwc : w.1 c
        · exact le_of_lt ((walkToPerm_step_lt w c).1 hwc)
        · exact absurd hwc hneD
        · exact le_of_eq ((walkToPerm_step_lt w c).2.2 hwc).symm
      have hbU : w.1 b = Step.U := by
        have hlt : b < walkToPerm w b := lt_trans hbc (lt_of_le_of_lt hc_ge hcb)
        cases hwb : w.1 b
        · rfl
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w b).2.1 hwb)) (lt_irrefl _)
        · rw [(walkToPerm_step_lt w b).2.2 hwb] at hlt; exact absurd hlt (lt_irrefl _)
      exact h1 (haU.trans hbU.symm)
    have hbH : w.1 b = Step.H := by
      cases hwb : w.1 b
      · exact absurd (haU.trans hwb.symm) h1
      · exact absurd (hwb.trans hcD.symm) h3
      · rfl
    exact ⟨haU, hbH, hcD⟩
  obtain ⟨hiU, hjH, hlD⟩ := htriple i j l hij (lt_trans hjk hkl) hlj (lt_trans hjk_val hki)
  obtain ⟨_, hkH, _⟩ := htriple i k l (lt_trans hij hjk) hkl (lt_trans hlj hjk_val) hki
  have hexH : ∃ m : ℕ, ∃ hm : m < n, j.1 < m ∧ m ≤ k.1 ∧ w.1 ⟨m, hm⟩ = Step.H :=
    ⟨k.1, k.2, hjk, le_rfl, hkH⟩
  set m0 := Nat.find hexH
  obtain ⟨hm0_lt, hjm0, hm0k, hwm0⟩ := Nat.find_spec hexH
  have hnoH : ∀ t (ht : t < n), j.1 < t → t < m0 → w.1 ⟨t, ht⟩ ≠ Step.H := by
    intro t ht hjt htm0 hwt
    exact Nat.find_min hexH htm0 ⟨ht, hjt, le_trans (le_of_lt htm0) hm0k, hwt⟩
  obtain ⟨hj_val, rj_val, hrj⟩ := runPrefix_some_of_le w.2 j.1 (le_of_lt j.2)
  obtain ⟨hm_val, rm_val, hrm⟩ := runPrefix_some_of_le w.2 m0 (le_of_lt hm0_lt)
  obtain ⟨hm1_val, rm1_val, hrm1⟩ := runPrefix_some_of_le w.2 (m0 + 1) hm0_lt
  have hrm0_zero : rm_val = 0 := by
    rw [runPrefix, hrm, Option.bind_some, hwm0] at hrm1
    simp only [trans] at hrm1
    by_cases hz : rm_val = 0
    · exact hz
    · simp [hz] at hrm1
  have hlb := runPrefix_r_lower_bound j.2 (le_of_lt hm0_lt) hjm0 hjH hrj hrm hnoH
  rw [hrm0_zero, zero_add] at hlb
  have hhj_eq := (runPrefix_height (le_of_lt j.2) hrj).2
  have hiUmem : i ∈ walkUset w := by simp [walkUset, hiU]
  let idx_i := ((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiUmem⟩
  have hσi_eq : walkToPerm w i = (walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i := by
    rw [walkToPerm_apply, walkToFun, dif_pos hiUmem]
  have hσi_gt_m0 : m0 < ((walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i).1 := by
    rw [← hσi_eq]
    have hσk : walkToPerm w k = k := (walkToPerm_step_lt w k).2.2 hkH
    rw [hσk] at hki
    exact lt_of_le_of_lt hm0k hki
  have hUj_ge : idx_i.1 + 1 ≤ stepCount w.1 Step.U j.1 := by
    have hsub : (Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i)).image
        ((walkUset w).orderEmbOfFin rfl) ⊆
        Finset.univ.filter (fun x : Fin n => x.1 < j.1 ∧ w.1 x = Step.U) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hmem := Finset.orderEmbOfFin_mem (walkUset w) rfl s
      simp only [walkUset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hi_eq : (walkUset w).orderEmbOfFin rfl idx_i = i :=
        congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hiUmem⟩)
      have hle_i : (walkUset w).orderEmbOfFin rfl s ≤ i :=
        hi_eq ▸ ((walkUset w).orderEmbOfFin rfl).monotone hs
      exact ⟨lt_of_le_of_lt hle_i hij, hmem⟩
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i)).image
        ((walkUset w).orderEmbOfFin rfl)).card = idx_i.1 + 1 := by
      rw [Finset.card_image_of_injective _ ((walkUset w).orderEmbOfFin rfl).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i) = Finset.Iic idx_i := by
        ext s; simp
      rw [this, Fin.card_Iic]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hDm0_le : stepCount w.1 Step.D m0 ≤ idx_i.1 := by
    have hsub : Finset.univ.filter (fun x : Fin n => x.1 < m0 ∧ w.1 x = Step.D) ⊆
        (Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i)).image
          ((walkDset w).orderEmbOfFin (walkCardEq w).symm) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxD : x ∈ walkDset w := by simp [walkDset, hx.2]
      let s := ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨x, hxD⟩
      refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxs : (walkDset w).orderEmbOfFin (walkCardEq w).symm s = x :=
          congrArg Subtype.val
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨x, hxD⟩)
        have hlt_x : ((walkDset w).orderEmbOfFin (walkCardEq w).symm s).1 <
            ((walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i).1 := by
          rw [hxs]; exact lt_trans hx.1 hσi_gt_m0
        exact ((walkDset w).orderEmbOfFin (walkCardEq w).symm).lt_iff_lt.mp hlt_x
      · exact congrArg Subtype.val
          (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨x, hxD⟩)
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm)).card = idx_i.1 := by
      rw [Finset.card_image_of_injective _
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i) = Finset.Iio idx_i := by
        ext s; simp
      rw [this, Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_img)
  have hDj_le_Uj := (runPrefix_height (le_of_lt j.2) hrj).1
  have hDj_le_Dm0 : stepCount w.1 Step.D j.1 ≤ stepCount w.1 Step.D m0 := by
    unfold stepCount
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_trans hx.1 hjm0, hx.2⟩
  have hlb' : hj_val ≤ stepCount w.1 Step.D m0 - stepCount w.1 Step.D j.1 := hlb
  omega

lemma goodInv_equiv_validWalk (n : ℕ) : Nonempty (GoodInv n ≃ ValidWalkTo n 0 0) := by
  classical
  refine ⟨{
    toFun := fun g => ⟨invToStep g.1, invToWalk_valid g⟩
    invFun := fun w => ⟨walkToPerm w, walkToPerm_mul_self w, walkToPerm_not_4321 w, walkToPerm_not_4231 w⟩
    left_inv := fun ⟨σ, hinv, h4321, h4231⟩ => by
      apply Subtype.ext
      let w : ValidWalkTo n 0 0 := ⟨invToStep σ, invToWalk_valid ⟨σ, hinv, h4321, h4231⟩⟩
      have hU_mem : ∀ x : Fin n, x ∈ walkUset w ↔ x < σ x := by
        intro x; simp only [walkUset, w, Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_U]
      have hD_mem : ∀ x : Fin n, x ∈ walkDset w ↔ σ x < x := by
        intro x; simp only [walkDset, w, Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_D]
      let isoUtoD : walkUset w ≃o walkDset w :=
        { toFun := fun x => ⟨σ x.1, (hD_mem _).mpr (by rw [inv_apply_apply hinv]; exact (hU_mem x.1).mp x.2)⟩
          invFun := fun y => ⟨σ y.1, (hU_mem _).mpr (by rw [inv_apply_apply hinv]; exact (hD_mem y.1).mp y.2)⟩
          left_inv := fun x => Subtype.ext (inv_apply_apply hinv x.1)
          right_inv := fun y => Subtype.ext (inv_apply_apply hinv y.1)
          map_rel_iff' := fun {a b} => by
            show σ a.1 ≤ σ b.1 ↔ a.1 ≤ b.1
            constructor
            · intro hab
              by_contra hlt
              have hba : b.1 < a.1 := lt_of_not_ge hlt
              exact not_lt.mpr hab (inv_openers_mono hinv h4321 ((hU_mem b.1).mp b.2)
                ((hU_mem a.1).mp a.2) hba)
            · intro hab
              rcases eq_or_lt_of_le hab with heq | hlt
              · exact le_of_eq (congrArg σ heq)
              · exact le_of_lt (inv_openers_mono hinv h4321 ((hU_mem a.1).mp a.2)
                  ((hU_mem b.1).mp b.2) hlt) }
      have hiso_eq : ∀ x : walkUset w, (isoUtoD x).1 =
          (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm x) := by
        have h1 : ((walkUset w).orderIsoOfFin rfl).trans isoUtoD =
            (walkDset w).orderIsoOfFin (walkCardEq w).symm :=
          Subsingleton.elim _ _
        intro x
        have h2 := congrArg (fun e => (e (((walkUset w).orderIsoOfFin rfl).symm x)).1) h1
        simpa [OrderIso.trans_apply] using h2
      have hiso_symm_eq : ∀ y : walkDset w, (isoUtoD.symm y).1 =
          (walkUset w).orderEmbOfFin rfl (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm y) := by
        have h1 : ((walkDset w).orderIsoOfFin (walkCardEq w).symm).trans isoUtoD.symm =
            (walkUset w).orderIsoOfFin rfl :=
          Subsingleton.elim _ _
        intro y
        have h2 := congrArg
          (fun e => (e (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm y)).1) h1
        simpa [OrderIso.trans_apply] using h2
      apply Equiv.Perm.ext
      intro i
      show walkToPerm w i = σ i
      by_cases hU : i ∈ walkUset w
      · rw [walkToPerm_apply, walkToFun, dif_pos hU]
        exact (hiso_eq ⟨i, hU⟩).symm
      · by_cases hD : i ∈ walkDset w
        · rw [walkToPerm_apply, walkToFun, dif_neg hU, dif_pos hD]
          exact (hiso_symm_eq ⟨i, hD⟩).symm
        · rw [walkToPerm_apply, walkToFun, dif_neg hU, dif_neg hD]
          have h1 : ¬ i < σ i := fun h => hU ((hU_mem i).mpr h)
          have h2 : ¬ σ i < i := fun h => hD ((hD_mem i).mpr h)
          exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    right_inv := fun w => by
      apply Subtype.ext
      funext i
      show invToStep (walkToPerm w) i = w.1 i
      cases hwi : w.1 i
      · exact (invToStep_eq_U (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).1 hwi)
      · exact (invToStep_eq_D (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).2.1 hwi)
      · exact (invToStep_eq_H (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).2.2 hwi) }⟩

lemma a_eq_p (n : ℕ) : OMA.S_oeis_a399659.a n = p n 0 0 := by
  classical
  obtain ⟨e⟩ := goodInv_equiv_validWalk n
  unfold OMA.S_oeis_a399659.a
  change Nat.card (GoodInv n) = p n 0 0
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_validWalkTo]

-- ============================================================================
-- Part B: Generating function, kernel functional equation, and continuants
-- ============================================================================

def Fn (n : ℕ) (u w : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), (p n h r : ℂ) * u ^ (h - r) * w ^ r

def Hn (n : ℕ) (u : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (n + 1), (p n h 0 : ℂ) * u ^ h

lemma Fn_zero (u w : ℂ) : Fn 0 u w = 1 := by
  simp [Fn, p]

lemma Hn_eq_Fn_zero (n : ℕ) (u : ℂ) : Hn n u = Fn n u 0 := by
  unfold Hn Fn
  congr 1; funext h
  rw [Finset.sum_range_succ']
  simp

lemma Hn_zero (n : ℕ) : Hn n 0 = (p n 0 0 : ℂ) := by
  unfold Hn
  rw [Finset.sum_range_succ']
  simp

lemma norm_Fn_le {n : ℕ} {u w : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖Fn n u w‖ ≤ (3 : ℝ) ^ n := by
  unfold Fn
  calc ‖∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1),
          (p n h r : ℂ) * u ^ (h - r) * w ^ r‖
      ≤ ∑ h ∈ Finset.range (n + 1), ‖∑ r ∈ Finset.range (h + 1),
          (p n h r : ℂ) * u ^ (h - r) * w ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1),
          ‖(p n h r : ℂ) * u ^ (h - r) * w ^ r‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), (p n h r : ℝ) := by
        gcongr with h _ r _
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 : ‖u‖ ^ (h - r) ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
        have h2 : ‖w‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        calc (p n h r : ℝ) * ‖u‖ ^ (h - r) * ‖w‖ ^ r
            ≤ (p n h r : ℝ) * 1 * 1 := by gcongr
          _ = (p n h r : ℝ) := by ring
    _ ≤ (3 : ℝ) ^ n := by
        exact_mod_cast sum_p_le_three_pow n

lemma norm_Hn_le {n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖Hn n u‖ ≤ (3 : ℝ) ^ n := by
  rw [Hn_eq_Fn_zero]
  exact norm_Fn_le hu (by simp)

-- Exact finite-n polynomial identity
lemma Fn_succ_eq (n : ℕ) (u w : ℂ) :
    u * w * Fn (n + 1) u w =
      u ^ 2 * w * Fn n u w + u * w * Hn n w +
      w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
  -- Expand p (n + 1) h r into U, D, H parts
  have hsplit : Fn (n + 1) u w =
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if 0 < h then (p n (h - 1) r : ℂ) else 0) * u ^ (h - r) * w ^ r) +
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
         else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) +
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) := by
    unfold Fn
    simp only [← Finset.sum_add_distrib]
    congr 1; funext h; congr 1; funext r
    simp only [p, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    split_ifs <;> ring
  have hU_part :
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if 0 < h then (p n (h - 1) r : ℂ) else 0) * u ^ (h - r) * w ^ r) =
      u * Fn n u w := by
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      Nat.succ_pos, Nat.add_sub_cancel]
    unfold Fn
    rw [Finset.mul_sum]
    congr 1; funext h
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hlast : (p n h (h + 1) : ℂ) = 0 := by
      rw [p_eq_zero_of_lt (Nat.lt_succ_self h)]; simp
    rw [hlast, zero_mul, zero_mul, add_zero]
    congr 1; funext r
    by_cases hr : r ≤ h
    · have hexp : h + 1 - r = (h - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have h0 : (p n h r : ℂ) = 0 := by
        rw [p_eq_zero_of_lt (by omega)]; simp
      rw [h0]; ring
  have hH_part :
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) =
      Hn n w := by
    have hinner : ∀ h,
        (∑ r ∈ Finset.range (h + 1),
          (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) =
        (p n h 0 : ℂ) * w ^ h := by
      intro h
      rw [Finset.sum_range_succ]
      have hpre : ∑ r ∈ Finset.range h,
          (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hne : r ≠ h := ne_of_lt (Finset.mem_range.mp hr)
        simp [hne]
      rw [hpre, zero_add]
      simp
    simp only [hinner]
    rw [Finset.sum_range_succ]
    have hlast : (p n (n + 1) 0 : ℂ) = 0 := by
      rw [p_eq_zero_of_gt_n (Nat.lt_succ_self n)]; simp
    rw [hlast, zero_mul, add_zero]
    rfl
  have hD_part :
      u * w * (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
         else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) =
      w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
    have hinner : ∀ h,
        (∑ r ∈ Finset.range (h + 1),
          (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
           else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) =
        (p n (h + 1) 0 : ℂ) * u ^ h +
        ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r := by
      intro h
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.succ_ne_zero]
      have hrest :
          ∑ x ∈ Finset.range h,
            (p n (h + 1) (x + 1 + 1) : ℂ) * u ^ (h - (x + 1)) * w ^ (x + 1) =
          ∑ x ∈ Finset.range h,
            (p n (h + 1) (x + 1 + 1) : ℂ) * u ^ (h - (x + 1)) * w ^ (x + 1) := rfl
      ring
    simp only [hinner, Finset.sum_add_distrib, mul_add]
    congr 1
    · -- First piece: u * w * sum_{h < n+2} p n (h+1) 0 * u^h = w * (Hn n u - Hn n 0)
      have h1 : ∑ h ∈ Finset.range (n + 2), (p n (h + 1) 0 : ℂ) * u ^ h =
          ∑ h ∈ Finset.range n, (p n (h + 1) 0 : ℂ) * u ^ h := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz1 : p n (n + 1) 0 = 0 := p_eq_zero_of_gt_n (by omega)
        have hz2 : p n (n + 1 + 1) 0 = 0 := p_eq_zero_of_gt_n (by omega)
        simp [hz1, hz2]
      rw [h1, Hn_zero]
      unfold Hn
      rw [Finset.sum_range_succ']
      have hsub : (∑ x ∈ Finset.range n, (p n (x + 1) 0 : ℂ) * u ^ (x + 1)) +
          (p n 0 0 : ℂ) * u ^ 0 - (p n 0 0 : ℂ) =
          ∑ x ∈ Finset.range n, (p n (x + 1) 0 : ℂ) * u ^ (x + 1) := by simp
      rw [hsub, Finset.mul_sum, Finset.mul_sum]
      congr 1; funext h
      rw [pow_succ]; ring
    · -- Second piece: u * w * sum_{h < n+2} sum_{r < h+1} p n (h+1) (r+1) * u^(h-r) * w^r = u * (Fn n u w - Hn n u)
      have h1 : ∑ h ∈ Finset.range (n + 2),
          ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r =
          ∑ h ∈ Finset.range n,
          ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz1 : ∑ r ∈ Finset.range (n + 1), (p n (n + 1) (r + 1) : ℂ) * u ^ (n - r) * w ^ r = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [p_eq_zero_of_gt_n (by omega)]; simp
        have hz2 : ∑ r ∈ Finset.range (n + 2),
            (p n (n + 1 + 1) (r + 1) : ℂ) * u ^ (n + 1 - r) * w ^ r = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [p_eq_zero_of_gt_n (by omega)]; simp
        rw [hz1, hz2, add_zero, add_zero]
      rw [h1]
      have hdiff : Fn n u w - Hn n u =
          ∑ h ∈ Finset.range n,
            ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ (r + 1) := by
        unfold Fn Hn
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range (0 + 1), (p n 0 r : ℂ) * u ^ (0 - r) * w ^ r -
            (p n 0 0 : ℂ) * u ^ 0 = 0 := by simp
        rw [h0, add_zero]
        congr 1; funext h
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, mul_one, add_sub_cancel_right, Nat.add_sub_add_right]
      rw [hdiff, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      congr 1; funext h
      rw [Finset.mul_sum]
      congr 1; funext r
      rw [pow_succ]; ring
  rw [hsplit, hU_part, hH_part]
  calc u * w * (u * Fn n u w +
          (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
            (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
             else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) +
          Hn n w)
      = u ^ 2 * w * Fn n u w + u * w * Hn n w +
        u * w * (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
          (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
           else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) := by ring
    _ = u ^ 2 * w * Fn n u w + u * w * Hn n w +
        w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
        rw [hD_part]; ring

-- Generating functions F_gf and H_gf
noncomputable def Fgf (x u w : ℂ) : ℂ := ∑' n, Fn n u w * x ^ n
noncomputable def Hgf (x u : ℂ) : ℂ := ∑' n, Hn n u * x ^ n

lemma summable_Fn {x u w : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Summable (fun n => Fn n u w * x ^ n) := by
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [norm_mul, norm_pow, mul_pow]
  gcongr
  exact norm_Fn_le hu hw

lemma summable_Hn {x u : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ ≤ 1) :
    Summable (fun n => Hn n u * x ^ n) := by
  have h := summable_Fn hx hu (w := 0) (by simp)
  simpa [Hn_eq_Fn_zero] using h

lemma Hgf_func_eq {x u : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 9) (hu : ‖u‖ ≤ 1) :
    (u - x * u ^ 2 - x) * Hgf x u =
      u - x * Hgf x 0 + x * u * Hgf x (x / (1 - x * u)) := by
  have hx3 : ‖x‖ < 1 / 3 := by linarith
  have h1xu_lb : (8 : ℝ) / 9 ≤ ‖1 - x * u‖ := by
    have hxu : ‖x * u‖ ≤ 1 / 9 := by
      rw [norm_mul]
      calc ‖x‖ * ‖u‖ ≤ (1 / 9) * 1 := by gcongr
        _ = 1 / 9 := by ring
    have htri := norm_sub_norm_le (1 : ℂ) (x * u)
    rw [norm_one] at htri
    linarith
  have h1xu_ne : 1 - x * u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1xu_lb; linarith
  set w : ℂ := x / (1 - x * u)
  have hw_le : ‖w‖ ≤ 1 := by
    rw [norm_div]
    rw [div_le_one (by linarith)]
    linarith
  have hSF := summable_Fn hx3 hu hw_le
  have hSHu := summable_Hn hx3 hu
  have hSHw := summable_Hn hx3 hw_le
  have hSH0 := summable_Hn hx3 (u := 0) (by simp)
  -- Sum x^(n+1) * Fn_succ_eq over n
  have hsum_lhs : ∑' n, u * w * (Fn (n + 1) u w * x ^ (n + 1)) = u * w * (Fgf x u w - 1) := by
    rw [tsum_mul_left]
    congr 1
    have hshift : Fgf x u w = Fn 0 u w * x ^ 0 + ∑' n, Fn (n + 1) u w * x ^ (n + 1) :=
      hSF.tsum_eq_zero_add
    rw [Fn_zero, pow_zero, mul_one] at hshift
    linear_combination -hshift
  have hterm : ∀ n,
      u * w * (Fn (n + 1) u w * x ^ (n + 1)) =
      (x * u ^ 2 * w) * (Fn n u w * x ^ n) +
      (x * u * w) * (Hn n w * x ^ n) +
      (x * w) * (Hn n u * x ^ n) +
      (-(x * w)) * (Hn n 0 * x ^ n) +
      (x * u) * (Fn n u w * x ^ n) +
      (-(x * u)) * (Hn n u * x ^ n) := by
    intro n
    have h := congrArg (· * x ^ (n + 1)) (Fn_succ_eq n u w)
    rw [pow_succ'] at h
    linear_combination h
  have hsum_rhs :
      u * w * (Fgf x u w - 1) =
      (x * u ^ 2 * w) * Fgf x u w + (x * u * w) * Hgf x w +
      (x * w) * Hgf x u + (-(x * w)) * Hgf x 0 +
      (x * u) * Fgf x u w + (-(x * u)) * Hgf x u := by
    rw [← hsum_lhs]
    simp_rw [hterm]
    have s1 := hSF.mul_left (x * u ^ 2 * w)
    have s2 := hSHw.mul_left (x * u * w)
    have s3 := hSHu.mul_left (x * w)
    have s4 := hSH0.mul_left (-(x * w))
    have s5 := hSF.mul_left (x * u)
    have s6 := hSHu.mul_left (-(x * u))
    rw [Summable.tsum_add (s1.add s2 |>.add s3 |>.add s4 |>.add s5) s6,
        Summable.tsum_add (s1.add s2 |>.add s3 |>.add s4) s5,
        Summable.tsum_add (s1.add s2 |>.add s3) s4,
        Summable.tsum_add (s1.add s2) s3,
        Summable.tsum_add s1 s2]
    simp only [tsum_mul_left, Fgf, Hgf]
  -- Kernel cancellation: w * (1 - x * u) = x
  have hw_eq : w * (1 - x * u) = x := div_mul_cancel₀ x h1xu_ne
  have hker : u * w - x * u ^ 2 * w - x * u = 0 := by
    calc u * w - x * u ^ 2 * w - x * u = u * (w * (1 - x * u) - x) := by ring
      _ = 0 := by rw [hw_eq, sub_self, mul_zero]
  have hnoF : -u * w - x * u * w * Hgf x w - x * w * Hgf x u + x * w * Hgf x 0 +
      x * u * Hgf x u = 0 := by
    linear_combination hsum_rhs - Fgf x u w * hker
  have h1 : x * ((u - x * u ^ 2 - x) * Hgf x u - (u - x * Hgf x 0 + x * u * Hgf x w)) = 0 := by
    have hmul := congrArg (· * (1 - x * u)) hnoF
    rw [zero_mul] at hmul
    calc x * ((u - x * u ^ 2 - x) * Hgf x u - (u - x * Hgf x 0 + x * u * Hgf x w))
        = -u * x - x * u * x * Hgf x w - x * x * Hgf x u + x * x * Hgf x 0 +
          x * u * (1 - x * u) * Hgf x u := by ring
      _ = -u * (w * (1 - x * u)) - x * u * (w * (1 - x * u)) * Hgf x w -
          x * (w * (1 - x * u)) * Hgf x u + x * (w * (1 - x * u)) * Hgf x 0 +
          x * u * (1 - x * u) * Hgf x u := by rw [hw_eq]
      _ = (-u * w - x * u * w * Hgf x w - x * w * Hgf x u + x * w * Hgf x 0 +
          x * u * Hgf x u) * (1 - x * u) := by ring
      _ = 0 := hmul
  rcases mul_eq_zero.mp h1 with hxzero | hres
  · exact absurd hxzero hx0
  · exact sub_eq_zero.mp hres

-- Analyticity of Hgf x on ball 0 1 via power series in u
noncomputable def bCoeff (x : ℂ) (h : ℕ) : ℂ := ∑' n, (p n h 0 : ℂ) * x ^ n

lemma p_h_zero_le_three_pow (n h : ℕ) : (p n h 0 : ℝ) ≤ (3 : ℝ) ^ n := by
  by_cases hle : h ≤ n
  · have h1 : p n h 0 ≤ ∑ r ∈ Finset.range (h + 1), p n h r :=
      Finset.single_le_sum (f := fun r => p n h r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ h))
    have h2 : ∑ r ∈ Finset.range (h + 1), p n h r ≤
        ∑ h' ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h' + 1), p n h' r :=
      Finset.single_le_sum (f := fun h' => ∑ r ∈ Finset.range (h' + 1), p n h' r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : h < n + 1))
    exact_mod_cast (h1.trans h2).trans (sum_p_le_three_pow n)
  · rw [p_eq_zero_of_gt_n (by omega), Nat.cast_zero]; positivity

lemma summable_p_x {x : ℂ} (hx : ‖x‖ < 1 / 3) (h : ℕ) :
    Summable (fun n => (p n h 0 : ℂ) * x ^ n) := by
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  gcongr
  exact p_h_zero_le_three_pow n h

lemma norm_bCoeff_le {x : ℂ} (hx : ‖x‖ < 1 / 3) (h : ℕ) :
    ‖bCoeff x h‖ ≤ ∑' n : ℕ, (3 * ‖x‖) ^ n := by
  unfold bCoeff
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  calc ‖∑' n, (p n h 0 : ℂ) * x ^ n‖
      ≤ ∑' n, ‖(p n h 0 : ℂ) * x ^ n‖ := norm_tsum_le_tsum_norm (summable_p_x hx h).norm
    _ ≤ ∑' n, (3 * ‖x‖) ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_p_x hx h).norm hgeom
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
        gcongr
        exact p_h_zero_le_three_pow n h

lemma Hgf_hasSum_bCoeff {x u : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ < 1) :
    HasSum (fun h => bCoeff x h * u ^ h) (Hgf x u) := by
  let f : ℕ × ℕ → ℂ := fun q => (p q.1 q.2 0 : ℂ) * u ^ q.2 * x ^ q.1
  have hu1 : ‖u‖ ≤ 1 := le_of_lt hu
  have hf_sum : Summable f := by
    have hlt : 3 * ‖x‖ < 1 := by linarith
    have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hlt
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) (fun h hh => ?_)
      have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
      simp [f, p_eq_zero_of_gt_n hgt]
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
        (fun n => ?_) hgeom
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · calc ∑ h ∈ Finset.range (n + 1), ‖f (n, h)‖
            ≤ ∑ h ∈ Finset.range (n + 1), (p n h 0 : ℝ) * ‖x‖ ^ n := by
              gcongr with h _
              simp only [f, norm_mul, norm_pow, Complex.norm_natCast]
              have hup : ‖u‖ ^ h ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
              calc (p n h 0 : ℝ) * ‖u‖ ^ h * ‖x‖ ^ n
                  ≤ (p n h 0 : ℝ) * 1 * ‖x‖ ^ n := by gcongr
                _ = (p n h 0 : ℝ) * ‖x‖ ^ n := by ring
          _ = (∑ h ∈ Finset.range (n + 1), (p n h 0 : ℝ)) * ‖x‖ ^ n := by
              rw [Finset.sum_mul]
          _ ≤ (3 : ℝ) ^ n * ‖x‖ ^ n := by
              gcongr
              have hle : ∑ h ∈ Finset.range (n + 1), p n h 0 ≤
                  ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r := by
                gcongr with h _
                exact Finset.single_le_sum (f := fun r => p n h r) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.zero_lt_succ h))
              exact_mod_cast hle.trans (sum_p_le_three_pow n)
          _ = (3 * ‖x‖) ^ n := by rw [mul_pow]
      · intro h hh
        have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
        simp [f, p_eq_zero_of_gt_n hgt]
  have hswap : ∑' n, ∑' h, f (n, h) = ∑' h, ∑' n, f (n, h) :=
    (Summable.tsum_comm' (f := fun n h => f (n, h)) hf_sum
      (fun n => hf_sum.comp_injective (Prod.mk_right_injective n))
      (fun h => hf_sum.comp_injective (Prod.mk_left_injective h))).symm
  have hcol : ∀ h, ∑' n, f (n, h) = bCoeff x h * u ^ h := by
    intro h
    unfold bCoeff
    rw [← tsum_mul_right]
    congr 1; funext n; simp only [f]; ring
  have hrow : ∀ n, ∑' h, f (n, h) = Hn n u * x ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · unfold Hn; rw [Finset.sum_mul]
    · intro h hh
      have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
      simp [f, p_eq_zero_of_gt_n hgt]
  have hsum_b : Summable (fun h => bCoeff x h * u ^ h) := by
    let M : ℝ := ∑' n : ℕ, (3 * ‖x‖) ^ n
    have hgeom : Summable (fun h : ℕ => M * ‖u‖ ^ h) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hu).mul_left M
    refine Summable.of_norm_bounded hgeom (fun h => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact norm_bCoeff_le hx h
  have heq : ∑' h, bCoeff x h * u ^ h = Hgf x u := by
    simp_rw [← hcol]
    rw [← hswap]
    simp_rw [hrow]
    rfl
  rw [← heq]
  exact hsum_b.hasSum

lemma Hgf_differentiableOn {x : ℂ} (hx : ‖x‖ < 1 / 3) :
    DifferentiableOn ℂ (Hgf x) (Metric.ball 0 1) := by
  let pser : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (bCoeff x)
  have hfps : HasFPowerSeriesOnBall (Hgf x) pser 0 ((1 : NNReal) : ENNReal) := by
    have hrad : ((1 : NNReal) : ENNReal) ≤ pser.radius := by
      let M : ℝ := ∑' n : ℕ, (3 * ‖x‖) ^ n
      refine FormalMultilinearSeries.le_radius_of_bound pser M (fun h => ?_)
      simp only [pser, NNReal.coe_one, one_pow, mul_one]
      have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ (bCoeff x) h‖ ≤ ‖bCoeff x h‖ := by
        simp only [FormalMultilinearSeries.ofScalars, norm_smul]
        calc ‖bCoeff x h‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ h ℂ‖
            ≤ ‖bCoeff x h‖ * 1 := by
              gcongr
              simpa only [norm_one, max_self] using
                ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℂ) (A := ℂ) (n := h)
          _ = ‖bCoeff x h‖ := mul_one _
      exact hnorm.trans (norm_bCoeff_le hx h)
    refine ⟨hrad, by simp, fun {y} hy => ?_⟩
    have hy1 : ‖y‖ < 1 := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
      simpa using hy
    have hsum := Hgf_hasSum_bCoeff hx hy1
    simpa [pser, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum
  have hdiff := hfps.differentiableOn
  have heball : Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) = Metric.ball 0 1 := by
    rw [Metric.eball_coe]; simp
  rwa [heball] at hdiff

-- Uniqueness of scalar power series coefficients (elementary strong induction)
lemma eq_zero_of_hasSum_pow_eq_zero {d : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => d k * z ^ k) 0) :
    ∀ k, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      -- Compare with geometric bound from summability at z = r / 2
      have hr2_pos : 0 < r / 2 := half_pos hr
      have hsum_r2 : Summable (fun m => d m * ((r / 2 : ℝ) : ℂ) ^ m) :=
        (h ((r / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr2_pos)]; linarith)).summable
      have hzero_lim : Tendsto (fun m => ‖d m * ((r / 2 : ℝ) : ℂ) ^ m‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsum_r2.tendsto_atTop_zero.norm
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ‖d m‖ * (r / 2) ^ m ≤ M := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero_lim 1 one_pos
        refine ⟨1 + ∑ m ∈ Finset.range N, ‖d m‖ * (r / 2) ^ m, by positivity, fun m => ?_⟩
        by_cases hm : m < N
        · have hle : ‖d m‖ * (r / 2) ^ m ≤ ∑ j ∈ Finset.range N, ‖d j‖ * (r / 2) ^ j :=
            Finset.single_le_sum (f := fun j => ‖d j‖ * (r / 2) ^ j)
              (fun j _ => by positivity) (Finset.mem_range.mpr hm)
          linarith
        · have h1 := hN m (not_lt.mp hm)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr2_pos)] at h1
          have hnn : 0 ≤ ∑ j ∈ Finset.range N, ‖d j‖ * (r / 2) ^ j :=
            Finset.sum_nonneg (fun j _ => by positivity)
          linarith
      obtain ⟨M, hM0, hM⟩ := hbdd
      -- For any t with 0 < t < r / 4, bound ‖d k‖ <= t * C
      have hdk_le : ∀ ε : ℝ, 0 < ε → ‖d k‖ ≤ ε := by
        intro ε hε
        let C : ℝ := 2 * M / (r / 2) ^ (k + 1)
        have hC0 : 0 ≤ C := by positivity
        let t : ℝ := min (r / 4) (ε / (C + 1))
        have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
        have ht_lt : t < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hsum_t : HasSum (fun m => d m * (t : ℂ) ^ m) 0 :=
          h (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; linarith)
        -- Shift sum by k since d j = 0 for j < k
        have hpre : ∑ j ∈ Finset.range k, d j * (t : ℂ) ^ j = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          rw [ih j (Finset.mem_range.mp hj), zero_mul]
        have hshift : HasSum (fun m => d (m + k) * (t : ℂ) ^ (m + k)) 0 := by
          have h1 := (hasSum_nat_add_iff' k (f := fun m => d m * (t : ℂ) ^ m)).mpr hsum_t
          rwa [hpre, sub_zero] at h1
        have hshift2 : HasSum (fun m => (t : ℂ) ^ k * (d (m + k) * (t : ℂ) ^ m)) 0 := by
          convert hshift using 1; funext m; rw [pow_add]; ring
        have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos))
        have hsum_div : HasSum (fun m => d (m + k) * (t : ℂ) ^ m) 0 := by
          have hmul := hshift2.mul_left (((t : ℂ) ^ k)⁻¹)
          simp only [inv_mul_cancel_left₀ htk_ne, mul_zero] at hmul
          exact hmul
        have htail : HasSum (fun m => d (m + 1 + k) * (t : ℂ) ^ (m + 1)) (-d k) := by
          have h1 := (hasSum_nat_add_iff' 1 (f := fun m => d (m + k) * (t : ℂ) ^ m)).mpr hsum_div
          simpa using h1
        have hnorm_eq : ‖d k‖ = ‖∑' m, d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := by
          rw [htail.tsum_eq, norm_neg]
        have hgeom_half : Summable (fun m : ℕ => (M / (r / 2) ^ (k + 1) * t) * ((1 / 2 : ℝ) ^ m)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hterm_le : ∀ m, ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ ≤
            (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m := by
          intro m
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hdm : ‖d (m + 1 + k)‖ ≤ M / (r / 2) ^ (m + 1 + k) := by
            rw [le_div_iff₀ (by positivity)]
            exact hM (m + 1 + k)
          have ht_half : t / (r / 2) ≤ 1 / 2 := by
            rw [div_le_iff₀ hr2_pos]
            have : t ≤ r / 4 := min_le_left _ _
            linarith
          have hexp : t ^ (m + 1) / (r / 2) ^ (m + 1 + k) =
              (t / (r / 2) ^ (k + 1)) * (t / (r / 2)) ^ m := by
            have hpow_r : (r / 2) ^ (m + 1 + k) = (r / 2) ^ (k + 1) * (r / 2) ^ m := by
              rw [← pow_add]; congr 1; ring
            have htm : t ^ m = (r / 2) ^ m * (t / (r / 2)) ^ m := by
              rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr2_pos)]
            rw [hpow_r, pow_succ', htm]
            field_simp [ne_of_gt hr2_pos]
          calc ‖d (m + 1 + k)‖ * t ^ (m + 1)
              ≤ (M / (r / 2) ^ (m + 1 + k)) * t ^ (m + 1) := by gcongr
            _ = M * (t ^ (m + 1) / (r / 2) ^ (m + 1 + k)) := by ring
            _ = (M / (r / 2) ^ (k + 1) * t) * (t / (r / 2)) ^ m := by rw [hexp]; ring
            _ ≤ (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m := by gcongr
        have hsum_norm : Summable (fun m => ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_half
        rw [hnorm_eq]
        calc ‖∑' m, d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖
            ≤ ∑' m, ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' m, (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m :=
              Summable.tsum_le_tsum hterm_le hsum_norm hgeom_half
          _ = (M / (r / 2) ^ (k + 1) * t) * (1 - 1 / 2)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = C * t := by dsimp only [C]; ring
          _ ≤ C * (ε / (C + 1)) := by gcongr; exact min_le_right _ _
          _ ≤ ε := by
              have h1 : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
              rw [h1]
              have h2 : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              calc ε * (C / (C + 1)) ≤ ε * 1 := by gcongr
                _ = ε := mul_one ε
      have h0 : ‖d k‖ ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by simpa using hdk_le ε hε)
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

-- Continuant definitions and exact algebraic identities
def diag (s : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 1 - s ^ 2 - s
  else (1 - s ^ 2) ^ 2 - s ^ (2 * j + 1) * (1 + s ^ 2)

def off (s : ℂ) (j : ℕ) : ℂ := (s ^ (2 * j + 3)) ^ 2

noncomputable def cfStep (s : ℂ) (j : ℕ) (tail : ℂ) : ℂ :=
  (diag s j - off s j * tail)⁻¹

noncomputable def cfC (N : ℕ) (s : ℂ) : ℂ :=
  (1 - s ^ 4) * (List.range N).foldr (cfStep s) 0

def Pcont (s : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 => diag s (k + 1) * Pcont s (k + 1) - off s k * Pcont s k

def Qcont (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => diag s 0
  | k + 2 => diag s (k + 1) * Qcont s (k + 1) - off s k * Qcont s k

lemma norm_diag_ge {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (j : ℕ) : (4 : ℝ) / 5 ≤ ‖diag s j‖ := by
  unfold diag
  split_ifs with hj
  · have h1 : ‖s ^ 2 + s‖ ≤ 11 / 100 := by
      calc ‖s ^ 2 + s‖ ≤ ‖s ^ 2‖ + ‖s‖ := norm_add_le _ _
        _ = ‖s‖ ^ 2 + ‖s‖ := by rw [norm_pow]
        _ ≤ (1 / 10) ^ 2 + 1 / 10 := by gcongr
        _ = 11 / 100 := by norm_num
    have h2 : 1 - s ^ 2 - s = 1 - (s ^ 2 + s) := by ring
    rw [h2]
    have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2 + s)
    rw [norm_one] at htri
    linarith
  · have h1 : (99 : ℝ) / 100 ≤ ‖1 - s ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2)
      rw [norm_one, norm_pow] at htri
      have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      linarith
    have h2 : ‖(1 - s ^ 2) ^ 2‖ ≥ (99 / 100 : ℝ) ^ 2 := by
      rw [norm_pow]; gcongr
    have h3 : ‖s ^ (2 * j + 1) * (1 + s ^ 2)‖ ≤ (1 / 1000) * (101 / 100) := by
      rw [norm_mul, norm_pow]
      have hj1 : 3 ≤ 2 * j + 1 := by omega
      have hsp : ‖s‖ ^ (2 * j + 1) ≤ (1 / 10 : ℝ) ^ 3 := by
        calc ‖s‖ ^ (2 * j + 1) ≤ (1 / 10 : ℝ) ^ (2 * j + 1) := by gcongr
          _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
      have h1s : ‖1 + s ^ 2‖ ≤ 101 / 100 := by
        calc ‖1 + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 1 + (1 / 10 : ℝ) ^ 2 := by gcongr
          _ = 101 / 100 := by norm_num
      calc ‖s‖ ^ (2 * j + 1) * ‖1 + s ^ 2‖ ≤ (1 / 10) ^ 3 * (101 / 100) := by gcongr
        _ = (1 / 1000) * (101 / 100) := by norm_num
    have htri := norm_sub_norm_le ((1 - s ^ 2) ^ 2) (s ^ (2 * j + 1) * (1 + s ^ 2))
    linarith

lemma norm_off_le {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (j : ℕ) : ‖off s j‖ ≤ 1 / 100 := by
  unfold off
  rw [norm_pow, norm_pow]
  have h1 : ‖s‖ ^ (2 * j + 3) ≤ (1 / 10 : ℝ) ^ 3 := by
    calc ‖s‖ ^ (2 * j + 3) ≤ (1 / 10 : ℝ) ^ (2 * j + 3) := by gcongr
      _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (‖s‖ ^ (2 * j + 3)) ^ 2 ≤ ((1 / 10 : ℝ) ^ 3) ^ 2 := by gcongr
    _ ≤ 1 / 100 := by norm_num

lemma norm_Qcont_step {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) :
    ∀ k, (3 : ℝ) / 4 * ‖Qcont s k‖ ≤ ‖Qcont s (k + 1)‖ := by
  intro k
  induction k with
  | zero =>
      simp only [Qcont, norm_one, mul_one]
      linarith [norm_diag_ge hs 0]
  | succ k ih =>
      simp only [Qcont]
      have hd := norm_diag_ge hs (k + 1)
      have ha := norm_off_le hs k
      have htri := norm_sub_norm_le (diag s (k + 1) * Qcont s (k + 1)) (off s k * Qcont s k)
      rw [norm_mul, norm_mul] at htri
      have h1 : (4 / 5 : ℝ) * ‖Qcont s (k + 1)‖ ≤ ‖diag s (k + 1)‖ * ‖Qcont s (k + 1)‖ := by
        gcongr
      have h2 : ‖off s k‖ * ‖Qcont s k‖ ≤ (1 / 100) * ((4 / 3) * ‖Qcont s (k + 1)‖) := by
        have hq : ‖Qcont s k‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (k + 1)‖ := by linarith
        gcongr
      linarith [norm_nonneg (Qcont s (k + 1))]

lemma norm_Qcont_ge {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (N : ℕ) :
    ((3 : ℝ) / 4) ^ N ≤ ‖Qcont s N‖ := by
  induction N with
  | zero => simp [Qcont]
  | succ N ih =>
      rw [pow_succ']
      calc (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ N ≤ (3 / 4 : ℝ) * ‖Qcont s N‖ := by gcongr
        _ ≤ ‖Qcont s (N + 1)‖ := norm_Qcont_step hs N

lemma foldr_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (N : ℕ) (hN : 1 ≤ N) :
    ∀ u : ℂ, ‖u‖ ≤ 2 →
      (List.range N).foldr (cfStep s) u =
        (Pcont s N - off s (N - 1) * Pcont s (N - 1) * u) /
        (Qcont s N - off s (N - 1) * Qcont s (N - 1) * u) := by
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          intro u _
          have hrg : List.range 1 = [0] := rfl
          rw [hrg]
          simp only [List.foldr_cons, List.foldr_nil, cfStep, Pcont, Qcont,
            Nat.sub_self, mul_zero, zero_mul, sub_zero, mul_one, one_div]
      | succ m =>
          intro u hu
          have hstep_denom : (1 : ℝ) / 2 ≤ ‖diag s (m + 1) - off s (m + 1) * u‖ := by
            have hd := norm_diag_ge hs (m + 1)
            have ha := norm_off_le hs (m + 1)
            have htri := norm_sub_norm_le (diag s (m + 1)) (off s (m + 1) * u)
            rw [norm_mul] at htri
            have hmul : ‖off s (m + 1)‖ * ‖u‖ ≤ (1 / 100) * 2 := by gcongr
            linarith
          have hstep_ne : diag s (m + 1) - off s (m + 1) * u ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hstep_denom; linarith
          have hstep_norm : ‖cfStep s (m + 1) u‖ ≤ 2 := by
            unfold cfStep
            rw [norm_inv]
            exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil]
          rw [ih (Nat.succ_pos m) (cfStep s (m + 1) u) hstep_norm]
          simp only [Nat.add_sub_cancel, Pcont, Qcont, cfStep]
          set D := diag s (m + 1) - off s (m + 1) * u
          have hnum : (Pcont s (m + 1) - off s m * Pcont s m * D⁻¹) * D =
              diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u := by
            have hinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hstep_ne
            calc (Pcont s (m + 1) - off s m * Pcont s m * D⁻¹) * D
                = Pcont s (m + 1) * D - off s m * Pcont s m * (D⁻¹ * D) := by ring
              _ = Pcont s (m + 1) * (diag s (m + 1) - off s (m + 1) * u) -
                  off s m * Pcont s m := by rw [hinv, mul_one]
              _ = diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
                  off s (m + 1) * Pcont s (m + 1) * u := by ring
          have hden : (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) * D =
              diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u := by
            have hinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hstep_ne
            calc (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) * D
                = Qcont s (m + 1) * D - off s m * Qcont s m * (D⁻¹ * D) := by ring
              _ = Qcont s (m + 1) * (diag s (m + 1) - off s (m + 1) * u) -
                  off s m * Qcont s m := by rw [hinv, mul_one]
              _ = diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
                  off s (m + 1) * Qcont s (m + 1) * u := by ring
          have hden1_ne : Qcont s (m + 1) - off s m * Qcont s m * D⁻¹ ≠ 0 := by
            have hqpos : 0 < ‖Qcont s (m + 1)‖ := lt_of_lt_of_le (by positivity) (norm_Qcont_ge hs (m + 1))
            have hqstep := norm_Qcont_step hs m
            have ha := norm_off_le hs m
            have htri := norm_sub_norm_le (Qcont s (m + 1)) (off s m * Qcont s m * D⁻¹)
            rw [norm_mul, norm_mul] at htri
            have hDinv : ‖D⁻¹‖ ≤ 2 := by simpa [cfStep] using hstep_norm
            have hqm : ‖Qcont s m‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (m + 1)‖ := by linarith
            have hprod : ‖off s m‖ * ‖Qcont s m‖ * ‖D⁻¹‖ ≤ (1 / 100) * ((4 / 3) * ‖Qcont s (m + 1)‖) * 2 := by
              gcongr
            intro h0
            rw [h0, norm_zero] at htri
            linarith
          have hden2_ne : diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u ≠ 0 := by
            have hqpos : 0 < ‖Qcont s (m + 2)‖ := lt_of_lt_of_le (by positivity) (norm_Qcont_ge hs (m + 2))
            have hqstep := norm_Qcont_step hs (m + 1)
            have ha := norm_off_le hs (m + 1)
            have htri := norm_sub_norm_le (Qcont s (m + 2)) (off s (m + 1) * Qcont s (m + 1) * u)
            rw [norm_mul, norm_mul] at htri
            have hqm : ‖Qcont s (m + 1)‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (m + 2)‖ := by linarith
            have hprod : ‖off s (m + 1)‖ * ‖Qcont s (m + 1)‖ * ‖u‖ ≤
                (1 / 100) * ((4 / 3) * ‖Qcont s (m + 2)‖) * 2 := by gcongr
            intro h0
            have h0' : Qcont s (m + 2) - off s (m + 1) * Qcont s (m + 1) * u = 0 := h0
            rw [h0', norm_zero] at htri
            linarith
          rw [div_eq_div_iff hden1_ne hden2_ne]
          apply mul_right_cancel₀ hstep_ne
          linear_combination (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) *
            ((diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u) * (by ring : D - D = 0)) +
            (diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u) * hnum -
            (diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u) * hden

lemma cfC_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) {N : ℕ} (hN : 1 ≤ N) :
    cfC N s = (1 - s ^ 4) * Pcont s N / Qcont s N := by
  unfold cfC
  rw [foldr_eq_div hs N hN 0 (by simp)]
  simp only [mul_zero, sub_zero]
  ring

lemma continuant_error (s : ℂ) (y : ℕ → ℂ)
    (hy0 : diag s 0 * y 0 - off s 0 * y 1 = 1 - s ^ 4)
    (hy : ∀ j, diag s (j + 1) * y (j + 1) - off s (j + 1) * y (j + 2) = y j) :
    ∀ N : ℕ, Qcont s N * y 0 - (1 - s ^ 4) * Pcont s N =
      (∏ j ∈ Finset.range N, off s j) * y N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      match N with
      | 0 => simp [Qcont, Pcont]
      | 1 =>
          simp only [Qcont, Pcont, mul_one, Finset.prod_range_one]
          linear_combination hy0
      | k + 2 =>
          have ih1 := ih (k + 1) (by omega)
          have ih0 := ih k (by omega)
          simp only [Qcont, Pcont]
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          rw [Finset.prod_range_succ] at ih1
          have hstep := hy k
          linear_combination diag s (k + 1) * ih1 - off s k * ih0 +
            (∏ x ∈ Finset.range k, off s x) * off s k * hstep

lemma prod_off_eq (s : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range N, off s j = s ^ (2 * N ^ 2 + 4 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ih]
      unfold off
      rw [← pow_mul, ← pow_add]
      congr 1; ring

-- Main case s != 0, ‖s‖ < 1 / 10
lemma main_nonzero {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 10) :
    ∃ v : ℂ,
      HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * (s / (1 + s ^ 2)) ^ n) v ∧
      Tendsto (fun N => cfC N s) atTop (𝓝 v) := by
  have hs_le : ‖s‖ ≤ 1 / 10 := le_of_lt hs
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h1s2_lb : (99 : ℝ) / 100 ≤ ‖1 + s ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-s ^ 2)
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at htri
    have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
    linarith
  have h1s2_ne : 1 + s ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1s2_lb; linarith
  have h1ms2_lb : (99 : ℝ) / 100 ≤ ‖1 - s ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2)
    rw [norm_one, norm_pow] at htri
    have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
    linarith
  have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1ms2_lb; linarith
  set x : ℂ := s / (1 + s ^ 2)
  have hx0 : x ≠ 0 := div_ne_zero hs0 h1s2_ne
  have hx_le : ‖x‖ ≤ 1 / 9 := by
    rw [norm_div]
    calc ‖s‖ / ‖1 + s ^ 2‖ ≤ (1 / 10) / (99 / 100) := by gcongr
      _ ≤ 1 / 9 := by norm_num
  have hx3 : ‖x‖ < 1 / 3 := by linarith
  -- v = Hgf x 0
  refine ⟨Hgf x 0, ?_, ?_⟩
  · have hsum := (summable_Hn hx3 (u := 0) (by simp)).hasSum
    refine hsum.congr_fun (fun n => ?_)
    rw [Hn_zero, a_eq_p]
  · -- Mobius map u_mob z = (s^2 - z) / (s * (1 - z)) on closedBall 0 (‖s‖ / 2)
    let R : NNReal := ⟨‖s‖ / 2, by positivity⟩
    have hR_val : (R : ℝ) = ‖s‖ / 2 := rfl
    have hR_pos : (0 : NNReal) < R := by exact_mod_cast (half_pos hs_pos)
    let umob : ℂ → ℂ := fun z => (s ^ 2 - z) / (s * (1 - z))
    have humob_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (R : ℝ), 1 - z ≠ 0 ∧ ‖umob z‖ < 1 := by
      intro z hz
      have hz_le : ‖z‖ ≤ ‖s‖ / 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, hR_val] at hz; exact hz
      have h1z_lb : (19 : ℝ) / 20 ≤ ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one] at htri
        linarith
      have h1z_ne : 1 - z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1z_lb; linarith
      refine ⟨h1z_ne, ?_⟩
      dsimp only [umob]
      rw [norm_div, norm_mul]
      have hnum : ‖s ^ 2 - z‖ ≤ ‖s‖ ^ 2 + ‖s‖ / 2 := by
        calc ‖s ^ 2 - z‖ ≤ ‖s ^ 2‖ + ‖z‖ := norm_sub_le _ _
          _ = ‖s‖ ^ 2 + ‖z‖ := by rw [norm_pow]
          _ ≤ ‖s‖ ^ 2 + ‖s‖ / 2 := by linarith
      have hden_pos : 0 < ‖s‖ * ‖1 - z‖ := mul_pos hs_pos (by linarith)
      rw [div_lt_one hden_pos]
      have h1 : ‖s‖ ^ 2 + ‖s‖ / 2 ≤ ‖s‖ * (3 / 5) := by nlinarith
      have h2 : ‖s‖ * (3 / 5) < ‖s‖ * ‖1 - z‖ := by nlinarith
      linarith
    let g : ℂ → ℂ := fun z => Hgf x (umob z)
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 (R : ℝ)) := by
      have hu_diff : DifferentiableOn ℂ umob (Metric.closedBall 0 (R : ℝ)) := by
        intro z hz
        have h1z := (humob_bound z hz).1
        have hnum : DifferentiableAt ℂ (fun w : ℂ => s ^ 2 - w) z :=
          (differentiableAt_const _).sub differentiableAt_id
        have hden : DifferentiableAt ℂ (fun w : ℂ => s * (1 - w)) z :=
          (differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
        exact (hnum.div hden (mul_ne_zero hs0 h1z)).differentiableWithinAt
      have hmaps : Set.MapsTo umob (Metric.closedBall 0 (R : ℝ)) (Metric.ball 0 1) := by
        intro z hz
        simpa [Metric.mem_ball] using (humob_bound z hz).2
      exact (Hgf_differentiableOn hx3).comp hu_diff hmaps
    have hg_fps := hg_diff.hasFPowerSeriesOnBall hR_pos
    let c : ℕ → ℂ := fun k => (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => 1)
    have hg_hasSum : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 → HasSum (fun k => c k * z ^ k) (g z) := by
      intro z hz
      have hmem : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
        rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, hR_val]
        exact hz
      have hsum := hg_fps.hasSum hmem
      simp only [zero_add] at hsum
      refine hsum.congr_fun (fun k => ?_)
      have hmap : (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => z) =
          (∏ _ : Fin k, z) • (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => 1) := by
        have := (cauchyPowerSeries g 0 (R : ℝ) k).map_smul_univ (fun _ : Fin k => z) (fun _ : Fin k => (1 : ℂ))
        simpa only [smul_eq_mul, mul_one] using this
      rw [hmap, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]
    -- Functional equation for g(z) on ‖z‖ < ‖s‖ / 2
    have hg_feq : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 →
        z * (1 - s ^ 2) ^ 2 * g z + s * (s ^ 2 - z) * (1 - z) * g (s ^ 2 * z) +
        ((1 + s ^ 2) * (s ^ 2 - z) * (1 - z) - s ^ 2 * (1 - z) ^ 2 * Hgf x 0) = 0 := by
      intro z hz
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (R : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right, hR_val]; exact le_of_lt hz
      obtain ⟨h1z_ne, hu_lt⟩ := humob_bound z hz_cb
      have hfe := Hgf_func_eq hx0 hx_le (le_of_lt hu_lt)
      -- Check Mobius identity: x / (1 - x * umob z) = umob (s^2 * z)
      have h1s2z_ne : 1 - s ^ 2 * z ≠ 0 := by
        have hlt : ‖s ^ 2 * z‖ < 1 := by
          rw [norm_mul, norm_pow]; nlinarith
        intro h0
        have : s ^ 2 * z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hlt; linarith
      have h1xu_ne : 1 - x * umob z ≠ 0 := by
        have hlt : ‖x * umob z‖ < 1 := by
          rw [norm_mul]; nlinarith [norm_nonneg (umob z)]
        intro h0
        have : x * umob z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hlt; linarith
      have hmob : x / (1 - x * umob z) = umob (s ^ 2 * z) := by
        have hdenom_eq : 1 - x * umob z = (1 - s ^ 2 * z) / ((1 + s ^ 2) * (1 - z)) := by
          dsimp only [umob, x]
          field_simp [hs0, h1s2_ne, h1z_ne]
          ring
        rw [hdenom_eq]
        dsimp only [umob, x]
        field_simp [hs0, h1s2_ne, h1z_ne, h1s2z_ne]
      rw [hmob] at hfe
      -- Clear denominators from hfe
      set M : ℂ := s * (1 + s ^ 2) * (1 - z) ^ 2
      have hclear : (umob z - x * (umob z) ^ 2 - x) * M = -z * (1 - s ^ 2) ^ 2 := by
        dsimp only [umob, x, M]
        field_simp [hs0, h1s2_ne, h1z_ne]
        ring
      have hclear_r1 : umob z * M = (1 + s ^ 2) * (s ^ 2 - z) * (1 - z) := by
        dsimp only [umob, M]
        field_simp [hs0, h1z_ne]
      have hclear_r2 : x * M = s ^ 2 * (1 - z) ^ 2 := by
        dsimp only [x, M]
        field_simp [h1s2_ne]
      have hclear_r3 : x * umob z * M = s * (s ^ 2 - z) * (1 - z) := by
        dsimp only [umob, x, M]
        field_simp [hs0, h1s2_ne, h1z_ne]
      have hmul : ((umob z - x * (umob z) ^ 2 - x) * M) * Hgf x (umob z) =
          (umob z * M) - (x * M) * Hgf x 0 + (x * umob z * M) * Hgf x (umob (s ^ 2 * z)) := by
        have h := congrArg (· * M) hfe
        linear_combination h
      rw [hclear, hclear_r1, hclear_r2, hclear_r3] at hmul
      dsimp only [g]
      linear_combination -hmul
    -- Expand hg_feq as a power series in z to extract the coefficient recurrence
    let P0 : ℂ := s ^ 2 * (1 + s ^ 2 - Hgf x 0)
    let P1 : ℂ := -(1 + s ^ 2) ^ 2 + 2 * s ^ 2 * Hgf x 0
    let P2 : ℂ := 1 + s ^ 2 - s ^ 2 * Hgf x 0
    let err : ℕ → ℂ := fun k =>
      (match k with | 0 => 0 | k' + 1 => (1 - s ^ 2) ^ 2 * c k') +
      (s ^ 3 * (c k * (s ^ 2) ^ k)) +
      (match k with | 0 => 0 | k' + 1 => (-s * (1 + s ^ 2)) * (c k' * (s ^ 2) ^ k')) +
      (match k with | 0 => 0 | 1 => 0 | k' + 2 => s * (c k' * (s ^ 2) ^ k')) +
      (match k with | 0 => P0 | 1 => P1 | 2 => P2 | _ + 3 => 0)
    have herr_hasSum : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 → HasSum (fun k => err k * z ^ k) 0 := by
      intro z hz
      have hgz := hg_hasSum z hz
      have hs2z_lt : ‖s ^ 2 * z‖ < ‖s‖ / 2 := by
        rw [norm_mul, norm_pow]
        have hs2 : ‖s‖ ^ 2 < 1 := by nlinarith
        nlinarith [norm_nonneg z]
      have hgs2z : HasSum (fun k => (c k * (s ^ 2) ^ k) * z ^ k) (g (s ^ 2 * z)) := by
        refine (hg_hasSum (s ^ 2 * z) hs2z_lt).congr_fun (fun k => ?_)
        rw [mul_pow]; ring
      -- Term 1: z * (1 - s^2)^2 * g z
      have hT1 : HasSum (fun k => (match k with | 0 => 0 | k' + 1 => (1 - s ^ 2) ^ 2 * c k') * z ^ k)
          (z * (1 - s ^ 2) ^ 2 * g z) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, zero_mul, sub_zero]
        have hmul := hgz.mul_left (z * (1 - s ^ 2) ^ 2)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_succ]; ring
      -- Term 2: s^3 * g (s^2 * z)
      have hT2 : HasSum (fun k => (s ^ 3 * (c k * (s ^ 2) ^ k)) * z ^ k)
          (s ^ 3 * g (s ^ 2 * z)) := by
        have hmul := hgs2z.mul_left (s ^ 3)
        refine hmul.congr_fun (fun k => ?_); ring
      -- Term 3: -s * (1 + s^2) * z * g (s^2 * z)
      have hT3 : HasSum (fun k =>
          (match k with | 0 => 0 | k' + 1 => (-s * (1 + s ^ 2)) * (c k' * (s ^ 2) ^ k')) * z ^ k)
          (-s * (1 + s ^ 2) * z * g (s ^ 2 * z)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, zero_mul, sub_zero]
        have hmul := hgs2z.mul_left (-s * (1 + s ^ 2) * z)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_succ]; ring
      -- Term 4: s * z^2 * g (s^2 * z)
      have hT4 : HasSum (fun k =>
          (match k with | 0 => 0 | 1 => 0 | k' + 2 => s * (c k' * (s ^ 2) ^ k')) * z ^ k)
          (s * z ^ 2 * g (s ^ 2 * z)) := by
        rw [← hasSum_nat_add_iff' 2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, sub_zero]
        have hmul := hgs2z.mul_left (s * z ^ 2)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_add]; ring
      -- Term 5: P0 + P1 * z + P2 * z^2
      have hT5 : HasSum (fun k =>
          (match k with | 0 => P0 | 1 => P1 | 2 => P2 | _ + 3 => 0) * z ^ k)
          (P0 + P1 * z + P2 * z ^ 2) := by
        have h0 := hasSum_ite_eq 0 P0
        have h1 := hasSum_ite_eq 1 (P1 * z)
        have h2 := hasSum_ite_eq 2 (P2 * z ^ 2)
        refine ((h0.add h1).add h2).congr_fun (fun k => ?_)
        match k with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | _ + 3 => simp
      have hsum_all := (((hT1.add hT2).add hT3).add hT4).add hT5
      have hval :
          z * (1 - s ^ 2) ^ 2 * g z + s ^ 3 * g (s ^ 2 * z) +
          -s * (1 + s ^ 2) * z * g (s ^ 2 * z) + s * z ^ 2 * g (s ^ 2 * z) +
          (P0 + P1 * z + P2 * z ^ 2) = 0 := by
        have hfe := hg_feq z hz
        dsimp only [P0, P1, P2]
        linear_combination hfe
      rw [hval] at hsum_all
      refine hsum_all.congr_fun (fun k => ?_)
      simp only [err]; ring
    have herr0 : ∀ k, err k = 0 := eq_zero_of_hasSum_pow_eq_zero (half_pos hs_pos) herr_hasSum
    -- Define y 0 = Hgf x 0 and y k = (-1)^k * c k / ((1 - s^2) * s^(k^2 - 1)) for k >= 1
    let y : ℕ → ℂ := fun k =>
      if k = 0 then Hgf x 0
      else (-1 : ℂ) ^ k * c k / ((1 - s ^ 2) * s ^ (k ^ 2 - 1))
    have hc0_eq : Hgf x 0 = 1 + s ^ 2 + s * c 0 := by
      have h0 := herr0 0
      simp only [err, P0, pow_zero, mul_one, zero_add, add_zero] at h0
      have hfac : s ^ 2 * (1 + s ^ 2 + s * c 0 - Hgf x 0) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hs2 | hres
      · exact absurd (eq_zero_of_pow_eq_zero hs2) hs0
      · exact (sub_eq_zero.mp hres).symm
    have hy0_rec : diag s 0 * y 0 - off s 0 * y 1 = 1 - s ^ 4 := by
      have h1 := herr0 1
      simp only [err, P1, pow_zero, pow_one, mul_one, add_zero] at h1
      have hy0 : y 0 = Hgf x 0 := by simp [y]
      have hy1 : y 1 = -c 1 / (1 - s ^ 2) := by simp [y]
      rw [hy0, hy1]
      unfold diag off
      simp only [↓reduceIte, mul_zero, zero_add]
      field_simp [h1ms2_ne]
      linear_combination s * h1 + ((1 - s ^ 2) * (1 - s ^ 2 - s) - 2 * s ^ 3) * hc0_eq
    have hy1_rec : diag s 1 * y 1 - off s 1 * y 2 = y 0 := by
      have h2 := herr0 2
      simp only [err, P2, pow_zero, pow_one, mul_one] at h2
      have hy0 : y 0 = Hgf x 0 := by simp [y]
      have hy1 : y 1 = -c 1 / (1 - s ^ 2) := by simp [y]
      have hy2 : y 2 = c 2 / ((1 - s ^ 2) * s ^ 3) := by
        simp only [y, OfNat.ofNat_ne_zero, ↓reduceIte]; norm_num
      rw [hy0, hy1, hy2]
      unfold diag off
      simp only [one_ne_zero, ↓reduceIte]
      have hmul : (1 - s ^ 2) * ((((1 - s ^ 2) ^ 2 - s ^ (2 * 1 + 1) * (1 + s ^ 2)) * (-c 1 / (1 - s ^ 2)) -
          (s ^ (2 * 1 + 3)) ^ 2 * (c 2 / ((1 - s ^ 2) * s ^ 3))) - Hgf x 0) = 0 := by
        have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
        field_simp [h1ms2_ne, hs3]
        linear_combination -s ^ 3 * h2 - s ^ 3 * hc0_eq
      rcases mul_eq_zero.mp hmul with h0 | hres
      · exact absurd h0 h1ms2_ne
      · exact sub_eq_zero.mp hres
    have hy_rec : ∀ j, diag s (j + 1) * y (j + 1) - off s (j + 1) * y (j + 2) = y j := by
      intro j
      cases j with
      | zero => exact hy1_rec
      | succ m =>
          have hm := herr0 (m + 3)
          simp only [err, add_zero] at hm
          have hpow1 : (s ^ 2) ^ (m + 3) = s ^ (2 * m + 6) :=
            (pow_mul s 2 (m + 3)).symm.trans (congrArg (s ^ ·) (by ring))
          have hpow2 : (s ^ 2) ^ (m + 2) = s ^ (2 * m + 4) :=
            (pow_mul s 2 (m + 2)).symm.trans (congrArg (s ^ ·) (by ring))
          have hpow3 : (s ^ 2) ^ (m + 1) = s ^ (2 * m + 2) :=
            (pow_mul s 2 (m + 1)).symm.trans (congrArg (s ^ ·) (by ring))
          rw [hpow1, hpow2, hpow3] at hm
          have hc_of_y : ∀ k, k ≠ 0 →
              c k = (-1 : ℂ) ^ k * (1 - s ^ 2) * s ^ (k ^ 2 - 1) * y k := by
            intro k hk
            simp only [y, hk, ↓reduceIte]
            have hne : (1 - s ^ 2) * s ^ (k ^ 2 - 1) ≠ 0 :=
              mul_ne_zero h1ms2_ne (pow_ne_zero _ hs0)
            have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
              rw [← mul_pow]; norm_num
            have hdiv : (-1 : ℂ) ^ k * (1 - s ^ 2) * s ^ (k ^ 2 - 1) *
                ((-1 : ℂ) ^ k * c k / ((1 - s ^ 2) * s ^ (k ^ 2 - 1))) =
                ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * c k := by
              field_simp [hne]
            rw [hdiv, hsign, one_mul]
          rw [hc_of_y (m + 1) (Nat.succ_ne_zero _),
              hc_of_y (m + 2) (Nat.succ_ne_zero _),
              hc_of_y (m + 3) (Nat.succ_ne_zero _)] at hm
          -- Factor out (-1)^(m+2) * (1 - s^2) * s^((m+2)^2 - 1)
          have hfac_ne : (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ ((m + 2) ^ 2 - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h1ms2_ne) (pow_ne_zero _ hs0)
          have he1 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
            have : (m + 2) ^ 2 = (m ^ 2 + 4 * m + 3) + 1 := by ring
            omega
          have he2 : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
            have : (m + 1) ^ 2 = (m ^ 2 + 2 * m) + 1 := by ring
            omega
          have he3 : (m + 3) ^ 2 - 1 = m ^ 2 + 6 * m + 8 := by
            have : (m + 3) ^ 2 = (m ^ 2 + 6 * m + 8) + 1 := by ring
            omega
          rw [he1] at hfac_ne
          rw [he1, he2, he3] at hm
          have hfactor :
              ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3)) *
              (diag s (m + 2) * y (m + 2) - off s (m + 2) * y (m + 3) - y (m + 1)) = 0 := by
            unfold diag off
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hp_a : s ^ 3 * s ^ (m ^ 2 + 6 * m + 8) * s ^ (2 * m + 6) =
                s ^ (m ^ 2 + 4 * m + 3) * (s ^ (2 * (m + 2) + 3)) ^ 2 := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
            have hp_b : s * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4) =
                s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1) := by
              calc s * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4)
                  = s ^ 1 * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4) := by rw [pow_one]
                _ = s ^ (1 + (m ^ 2 + 4 * m + 3) + (2 * m + 4)) := by rw [← pow_add, ← pow_add]
                _ = s ^ ((m ^ 2 + 4 * m + 3) + (2 * (m + 2) + 1)) := by congr 1; ring
                _ = s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1) := by rw [pow_add]
            have hp_c : s * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2) =
                s ^ (m ^ 2 + 4 * m + 3) := by
              calc s * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2)
                  = s ^ 1 * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2) := by rw [pow_one]
                _ = s ^ (1 + (m ^ 2 + 2 * m) + (2 * m + 2)) := by rw [← pow_add, ← pow_add]
                _ = s ^ (m ^ 2 + 4 * m + 3) := by congr 1; ring
            have hs_3 : (-1 : ℂ) ^ (m + 3) = -((-1 : ℂ) ^ (m + 2)) := by
              rw [pow_succ]; ring
            have hs_2 : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by
              rw [pow_succ]; ring
            rw [hs_3] at hm
            calc ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3)) *
                  (((1 - s ^ 2) ^ 2 - s ^ (2 * (m + 2) + 1) * (1 + s ^ 2)) * y (m + 2) -
                   (s ^ (2 * (m + 2) + 3)) ^ 2 * y (m + 3) - y (m + 1))
                = (1 - s ^ 2) ^ 2 * ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3) * y (m + 2)) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * (1 + s ^ 2) * (s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1)) * y (m + 2) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * (s ^ (m ^ 2 + 4 * m + 3) * (s ^ (2 * (m + 2) + 3)) ^ 2) * y (m + 3) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3) * y (m + 1) := by ring
              _ = 0 := by
                  rw [← hp_a, ← hp_b, ← hp_c, hs_2]
                  rw [hs_2] at hm
                  linear_combination hm
          rcases mul_eq_zero.mp hfactor with hzero | hres
          · exact absurd hzero hfac_ne
          · exact sub_eq_zero.mp hres
    -- Apply continuant_error and show C N s -> Hgf x 0
    have herr_cont := continuant_error s y hy0_rec hy_rec
    -- Summability of c N * (s / 4)^N gives ‖c N‖ * (‖s‖ / 4)^N -> 0
    have hc_tendsto : Tendsto (fun N => ‖c N‖ * (‖s‖ / 4) ^ N) atTop (𝓝 0) := by
      have hsum := (hg_hasSum (s / 4) (by
        rw [norm_div, Complex.norm_ofNat]; linarith)).summable
      have hlim : Tendsto (fun N => ‖c N * (s / 4) ^ N‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
      refine hlim.congr (fun N => ?_)
      rw [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    have hgeom_tendsto : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N / ‖1 - s ^ 2‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.div_const ‖1 - s ^ 2‖
    have hprod_tendsto : Tendsto
        (fun N => (‖c N‖ * (‖s‖ / 4) ^ N) * (((1 : ℝ) / 2) ^ N / ‖1 - s ^ 2‖)) atTop (𝓝 0) := by
      simpa using hc_tendsto.mul hgeom_tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hprod_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [norm_sub_rev, cfC_eq_div hs_le hN]
    have hq_ge : ((3 : ℝ) / 4) ^ N ≤ ‖Qcont s N‖ := norm_Qcont_ge hs_le N
    have hq_pos : 0 < ‖Qcont s N‖ := lt_of_lt_of_le (by positivity) hq_ge
    have hq_ne : Qcont s N ≠ 0 := norm_pos_iff.mp hq_pos
    have hdiff_eq : Hgf x 0 - (1 - s ^ 4) * Pcont s N / Qcont s N =
        ((-1 : ℂ) ^ N * s ^ (N ^ 2 + 4 * N + 1) * c N) / ((1 - s ^ 2) * Qcont s N) := by
      have h1 : Hgf x 0 - (1 - s ^ 4) * Pcont s N / Qcont s N =
          (Qcont s N * y 0 - (1 - s ^ 4) * Pcont s N) / Qcont s N := by
        have hy0 : y 0 = Hgf x 0 := by simp [y]
        rw [hy0]; field_simp [hq_ne]
      rw [h1, herr_cont N, prod_off_eq]
      have hN0 : N ≠ 0 := by omega
      simp only [y, hN0, ↓reduceIte]
      have hexp : 2 * N ^ 2 + 4 * N = (N ^ 2 + 4 * N + 1) + (N ^ 2 - 1) := by
        have hN2 : 1 ≤ N ^ 2 := by nlinarith
        omega
      rw [hexp, pow_add]
      have hsn_ne : s ^ (N ^ 2 - 1) ≠ 0 := pow_ne_zero _ hs0
      field_simp [h1ms2_ne, hq_ne, hsn_ne]
    rw [hdiff_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    have hexp2 : N ^ 2 + 4 * N + 1 = N + (N ^ 2 + 3 * N + 1) := by ring
    rw [hexp2, pow_add]
    have h1 : ‖s‖ ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) * ‖c N‖ / (‖1 - s ^ 2‖ * ‖Qcont s N‖) =
        (‖c N‖ * (‖s‖ / 4) ^ N) * ((4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖ / ‖1 - s ^ 2‖) := by
      rw [div_pow]
      field_simp
    rw [h1]
    gcongr
    have hbound : (4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖ ≤ ((1 : ℝ) / 2) ^ N := by
      have hspow : ‖s‖ ^ (N ^ 2 + 3 * N + 1) ≤ (1 / 10 : ℝ) ^ (4 * N) := by
        have hex : 4 * N ≤ N ^ 2 + 3 * N + 1 := by nlinarith
        calc ‖s‖ ^ (N ^ 2 + 3 * N + 1) ≤ (1 / 10 : ℝ) ^ (N ^ 2 + 3 * N + 1) := by gcongr
          _ ≤ (1 / 10 : ℝ) ^ (4 * N) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hex
      calc (4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖
          ≤ (4 : ℝ) ^ N * (1 / 10 : ℝ) ^ (4 * N) / ((3 / 4 : ℝ) ^ N) := by gcongr
        _ = ((4 : ℝ) * (1 / 10 : ℝ) ^ 4 / (3 / 4 : ℝ)) ^ N := by
            rw [pow_mul, ← mul_pow, ← div_pow]
        _ ≤ ((1 : ℝ) / 2) ^ N :=
            pow_le_pow_left₀ (by positivity) (by norm_num) N
    exact hbound

lemma main_zero :
    ∃ v : ℂ,
      HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * ((0 : ℂ) / (1 + (0 : ℂ) ^ 2)) ^ n) v ∧
      Tendsto (fun N => cfC N 0) atTop (𝓝 v) := by
  refine ⟨1, ?_, ?_⟩
  · have h0 : (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * ((0 : ℂ) / (1 + (0 : ℂ) ^ 2)) ^ n) =
        fun n => if n = 0 then (1 : ℂ) else 0 := by
      funext n
      cases n with
      | zero =>
          simp only [↓reduceIte, pow_zero, mul_one, a_eq_p, p, and_self, Nat.cast_one]
      | succ k =>
          simp
    rw [h0]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) (fun N hN => ?_)
    have hfold : ∀ m, ∀ u : ℂ, (List.range (m + 1)).foldr (cfStep 0) u = 1 := by
      intro m
      induction m with
      | zero => intro u; simp [cfStep, diag, off]
      | succ m ihm =>
          intro u
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil]
          exact ihm _
    unfold cfC
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [hfold m 0]
    norm_num

end OMA_A399659_H1

private theorem proof_H1 : OMA.R_oeis_a399659_R1.H1 := by
  unfold OMA.R_oeis_a399659_R1.H1
  dsimp only
  have hmem : Metric.ball (0 : ℂ) (1 / 10) ∈ nhds (0 : ℂ) :=
    Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)
  refine Filter.mem_of_superset hmem (fun s hs => ?_)
  have hs_lt : ‖s‖ < 1 / 10 := by simpa [Metric.mem_ball] using hs
  by_cases hs0 : s = 0
  · subst hs0
    exact OMA_A399659_H1.main_zero
  · exact OMA_A399659_H1.main_nonzero hs0 hs_lt
end

-- Step oeis-a399659.R1.H2: hypothesis H2 of reduction oeis-a399659.R1
-- Credit: @walterreade

noncomputable section

open Filter Topology Complex
open scoped BigOperators

namespace OMA_A399659_H2

/-! ### Section 1: Continuants and normalized continuants -/

def u (s : ℂ) : ℂ := (1 - s ^ 2) ^ 2

def d (j : ℕ) (s : ℂ) : ℂ :=
  if j = 0 then 1 - s ^ 2 - s
  else (1 - s ^ 2) ^ 2 - s ^ (2 * j + 1) * (1 + s ^ 2)

def w (j : ℕ) (s : ℂ) : ℂ := (s ^ (2 * j + 3)) ^ 2

def a (j : ℕ) (s : ℂ) : ℂ := d j s / u s

def b (j : ℕ) (s : ℂ) : ℂ := w (j - 1) s / (u s) ^ 2

def cfStep (s : ℂ) (j : ℕ) (tail : ℂ) : ℂ :=
  (d j s - w j s * tail)⁻¹

def C_fn (N : ℕ) (s : ℂ) : ℂ :=
  (1 - s ^ 4) * (List.range N).foldr (cfStep s) 0

def vecStep (s : ℂ) (j : ℕ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.2, d j s * v.2 - w j s * v.1)

def unnormSeq (x0 x1 : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => x0 s
  | 1, s => x1 s
  | n + 2, s => d (n + 1) s * unnormSeq x0 x1 (n + 1) s - w n s * unnormSeq x0 x1 n s

def p (n : ℕ) (s : ℂ) : ℂ := unnormSeq (fun _ => 0) (fun _ => 1) n s
def q (n : ℕ) (s : ℂ) : ℂ := unnormSeq (fun _ => 1) (fun s => d 0 s) n s

def normSeq (x0 x1 : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => x0 s
  | 1, s => x1 s
  | n + 2, s => a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s

def P (n : ℕ) (s : ℂ) : ℂ := normSeq (fun _ => 0) (fun _ => 1) n s
def Q (n : ℕ) (s : ℂ) : ℂ := normSeq u (fun s => d 0 s) n s

lemma u_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : u s ≠ 0 := by
  unfold u
  apply pow_ne_zero
  intro h
  have h1 : s ^ 2 = 1 := sub_eq_zero.mp h |>.symm
  have h2 : ‖s‖ ^ 2 = 1 := by
    rw [← norm_pow, h1, norm_one]
  nlinarith [norm_nonneg s]

lemma norm_u_ge {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) :
    (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := by
  unfold u
  rw [norm_pow]
  have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [norm_nonneg s]
  have h1 : 1 - r ^ 2 ≤ ‖1 - s ^ 2‖ := by
    have htr := norm_sub_norm_le (1 : ℂ) (s ^ 2)
    rw [norm_one, norm_pow] at htr
    have hsq : ‖s‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg s]
    linarith
  exact pow_le_pow_left₀ h0 h1 2

lemma a_sub_one {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hu : u s ≠ 0) :
    a n s - 1 = -(s ^ (2 * n + 1) * (1 + s ^ 2)) / u s := by
  have hn0 : n ≠ 0 := by omega
  have hd : d n s = u s - s ^ (2 * n + 1) * (1 + s ^ 2) := by
    unfold d u; rw [if_neg hn0]
  unfold a
  rw [hd]
  field_simp [hu]
  ring

lemma b_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    b n s = (s ^ (2 * n + 1)) ^ 2 / (u s) ^ 2 := by
  unfold b w
  congr 2
  have h : 2 * (n - 1) + 3 = 2 * n + 1 := by omega
  rw [h]

lemma P_eq_p_div {s : ℂ} (hu : u s ≠ 0) :
    ∀ n : ℕ, P (n + 1) s = p (n + 1) s / (u s) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P, p, normSeq, unnormSeq]
    | 1 =>
      simp only [P, p, normSeq, unnormSeq, a, b, pow_one, mul_one, mul_zero, sub_zero]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change a (k + 2) s * P (k + 2) s - b (k + 2) s * P (k + 1) s =
        (d (k + 2) s * p (k + 2) s - w (k + 1) s * p (k + 1) s) / (u s) ^ (k + 2)
      rw [h1, h0]
      simp only [a, b, show k + 2 - 1 = k + 1 by omega]
      field_simp [hu]
      ring

lemma Q_eq_q_div {s : ℂ} (hu : u s ≠ 0) :
    ∀ n : ℕ, Q (n + 1) s = q (n + 1) s / (u s) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Q, q, normSeq, unnormSeq]
    | 1 =>
      change a 1 s * d 0 s - b 1 s * u s = (d 1 s * d 0 s - w 0 s * 1) / (u s) ^ 1
      simp only [a, b, Nat.sub_self, pow_one, mul_one]
      field_simp [hu]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change a (k + 2) s * Q (k + 2) s - b (k + 2) s * Q (k + 1) s =
        (d (k + 2) s * q (k + 2) s - w (k + 1) s * q (k + 1) s) / (u s) ^ (k + 2)
      rw [h1, h0]
      simp only [a, b, show k + 2 - 1 = k + 1 by omega]
      field_simp [hu]
      ring

/-! ### Section 2: Foldr continued fraction equals P/Q near 0 -/

lemma foldr_vecStep_eq (s : ℂ) (N : ℕ) :
    ∀ v : ℂ × ℂ,
      (List.range (N + 1)).foldr (vecStep s) v =
        (p (N + 1) s * v.2 - w N s * p N s * v.1,
         q (N + 1) s * v.2 - w N s * q N s * v.1) := by
  induction N with
  | zero =>
    intro v
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldr_cons, List.foldr_nil,
      vecStep, p, q, unnormSeq, Prod.mk.injEq]
    constructor <;> ring
  | succ N ih =>
    intro v
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [ih (vecStep s (N + 1) v)]
    simp only [vecStep, Prod.mk.injEq]
    change (p (N + 1) s * (d (N + 1) s * v.2 - w (N + 1) s * v.1) - w N s * p N s * v.2 =
      (d (N + 1) s * p (N + 1) s - w N s * p N s) * v.2 - w (N + 1) s * p (N + 1) s * v.1) ∧
      (q (N + 1) s * (d (N + 1) s * v.2 - w (N + 1) s * v.1) - w N s * q N s * v.2 =
      (d (N + 1) s * q (N + 1) s - w N s * q N s) * v.2 - w (N + 1) s * q (N + 1) s * v.1)
    constructor <;> ring

lemma norm_d_ge_small {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (j : ℕ) : (5 / 8 : ℝ) ≤ ‖d j s‖ := by
  unfold d
  split_ifs with hj
  · have h1 : ‖1 - s ^ 2 - s‖ = ‖(1 : ℂ) - (s ^ 2 + s)‖ := by ring_nf
    rw [h1]
    have htr := norm_sub_norm_le (1 : ℂ) (s ^ 2 + s)
    rw [norm_one] at htr
    have hle : ‖s ^ 2 + s‖ ≤ ‖s‖ ^ 2 + ‖s‖ := by
      calc ‖s ^ 2 + s‖ ≤ ‖s ^ 2‖ + ‖s‖ := norm_add_le _ _
        _ = ‖s‖ ^ 2 + ‖s‖ := by rw [norm_pow]
    nlinarith [norm_nonneg s]
  · have htr := norm_sub_norm_le ((1 - s ^ 2) ^ 2) (s ^ (2 * j + 1) * (1 + s ^ 2))
    have hu : (1 - (1 / 4 : ℝ) ^ 2) ^ 2 ≤ ‖(1 - s ^ 2) ^ 2‖ :=
      norm_u_ge hs (by norm_num)
    have hpow : ‖s‖ ^ (2 * j + 1) ≤ (1 / 4 : ℝ) ^ 3 := by
      have hj1 : 3 ≤ 2 * j + 1 := by omega
      calc ‖s‖ ^ (2 * j + 1) ≤ (1 / 4 : ℝ) ^ (2 * j + 1) :=
            pow_le_pow_left₀ (norm_nonneg s) hs _
        _ ≤ (1 / 4 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
    have hrem : ‖s ^ (2 * j + 1) * (1 + s ^ 2)‖ ≤ (1 / 4 : ℝ) ^ 3 * (1 + (1 / 4 : ℝ) ^ 2) := by
      rw [norm_mul, norm_pow]
      have hadd : ‖(1 : ℂ) + s ^ 2‖ ≤ 1 + (1 / 4 : ℝ) ^ 2 := by
        calc ‖(1 : ℂ) + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 1 + (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg s]
      exact mul_le_mul hpow hadd (norm_nonneg _) (by positivity)
    linarith

lemma norm_w_le_small {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (j : ℕ) : ‖w j s‖ ≤ (1 / 16 : ℝ) := by
  unfold w
  rw [norm_pow, norm_pow]
  have h1 : ‖s‖ ^ (2 * j + 3) ≤ (1 / 4 : ℝ) ^ 3 := by
    calc ‖s‖ ^ (2 * j + 3) ≤ (1 / 4 : ℝ) ^ (2 * j + 3) :=
          pow_le_pow_left₀ (norm_nonneg s) hs _
      _ ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (‖s‖ ^ (2 * j + 3)) ^ 2 ≤ ((1 / 4 : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  linarith

lemma foldr_cfStep_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) :
    ∀ (l : List ℕ) (x y : ℂ), y ≠ 0 → ‖x / y‖ ≤ 2 →
      let r := l.foldr (vecStep s) (x, y)
      r.2 ≠ 0 ∧ ‖r.1 / r.2‖ ≤ 2 ∧ l.foldr (cfStep s) (x / y) = r.1 / r.2 := by
  intro l
  induction l with
  | nil =>
    intro x y hy hle
    exact ⟨hy, hle, rfl⟩
  | cons j l ih =>
    intro x y hy hle
    obtain ⟨hq, hnorm, heq⟩ := ih x y hy hle
    set r := l.foldr (vecStep s) (x, y)
    have hden_norm : (1 / 2 : ℝ) ≤ ‖d j s - w j s * (r.1 / r.2)‖ := by
      have htr := norm_sub_norm_le (d j s) (w j s * (r.1 / r.2))
      have hd := norm_d_ge_small hs j
      have hw := norm_w_le_small hs j
      have hmul : ‖w j s * (r.1 / r.2)‖ ≤ (1 / 16 : ℝ) * 2 := by
        rw [norm_mul]
        exact mul_le_mul hw hnorm (norm_nonneg _) (by norm_num)
      linarith
    have hden_ne : d j s - w j s * (r.1 / r.2) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hden_norm
      linarith
    have hq_new : d j s * r.2 - w j s * r.1 ≠ 0 := by
      have hfac : d j s * r.2 - w j s * r.1 = r.2 * (d j s - w j s * (r.1 / r.2)) := by
        field_simp [hq]
      rw [hfac]
      exact mul_ne_zero hq hden_ne
    have hstep_eq : cfStep s j (r.1 / r.2) = r.2 / (d j s * r.2 - w j s * r.1) := by
      unfold cfStep
      have hfac : d j s - w j s * (r.1 / r.2) = (d j s * r.2 - w j s * r.1) / r.2 := by
        field_simp [hq]
      rw [hfac, inv_div]
    have hnorm_new : ‖r.2 / (d j s * r.2 - w j s * r.1)‖ ≤ 2 := by
      rw [← hstep_eq, cfStep, norm_inv]
      have hpos : (0 : ℝ) < ‖d j s - w j s * (r.1 / r.2)‖ := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    refine ⟨hq_new, hnorm_new, ?_⟩
    simp only [List.foldr_cons, heq]
    exact hstep_eq

lemma C_fn_eq_div_PQ {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (N : ℕ) :
    C_fn (N + 1) s = (1 - s ^ 4) * (P (N + 1) s / Q (N + 1) s) := by
  have hu : u s ≠ 0 := u_ne_zero (by linarith)
  have h := foldr_cfStep_eq_div hs (List.range (N + 1)) 0 1 one_ne_zero (by simp)
  have hvec := foldr_vecStep_eq s N (0, 1)
  simp only [mul_one, mul_zero, sub_zero] at hvec
  have hcf : (List.range (N + 1)).foldr (cfStep s) 0 = p (N + 1) s / q (N + 1) s := by
    have h3 := h.2.2
    rw [zero_div] at h3
    rw [h3, hvec]
  unfold C_fn
  rw [hcf, P_eq_p_div hu, Q_eq_q_div hu]
  congr 1
  have hup : (u s) ^ N ≠ 0 := pow_ne_zero N hu
  rw [div_div_div_cancel_right₀ hup]

/-! ### Section 3: Uniform convergence and analyticity of P and Q -/

def epsBnd (r : ℝ) (n : ℕ) : ℝ := r ^ (2 * n + 1) * (1 + r ^ 2) / (1 - r ^ 2) ^ 2

def delBnd (r : ℝ) (n : ℕ) : ℝ := r ^ (4 * n + 2) / (1 - r ^ 2) ^ 4

def cBnd (r : ℝ) (n : ℕ) : ℝ := epsBnd r n + delBnd r n

lemma epsBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ epsBnd r n := by
  unfold epsBnd; positivity

lemma delBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ delBnd r n := by
  unfold delBnd; positivity

lemma cBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ cBnd r n :=
  add_nonneg (epsBnd_nonneg hr0 n) (delBnd_nonneg hr0 n)

lemma summable_cBnd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => cBnd r (n + 1)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hr4 : r ^ 4 < 1 := by nlinarith [sq_nonneg r]
  have h1 : Summable (fun n : ℕ => epsBnd r (n + 1)) := by
    have hgeo : Summable (fun n : ℕ => (r ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg r) hr2
    have hmul := hgeo.mul_right (r ^ 3 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2)
    refine hmul.congr fun n => ?_
    unfold epsBnd
    have hpow : r ^ (2 * (n + 1) + 1) = (r ^ 2) ^ n * r ^ 3 := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]; ring
  have h2 : Summable (fun n : ℕ => delBnd r (n + 1)) := by
    have hgeo : Summable (fun n : ℕ => (r ^ 4) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hr4
    have hmul := hgeo.mul_right (r ^ 6 / (1 - r ^ 2) ^ 4)
    refine hmul.congr fun n => ?_
    unfold delBnd
    have hpow : r ^ (4 * (n + 1) + 2) = (r ^ 4) ^ n * r ^ 6 := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]; ring
  exact h1.add h2

lemma norm_a_sub_one_le {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖a n s - 1‖ ≤ epsBnd r n := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg s) hs
  have hu : u s ≠ 0 := u_ne_zero (lt_of_le_of_lt hs hr)
  rw [a_sub_one hn hu, norm_div, norm_neg, norm_mul, norm_pow]
  unfold epsBnd
  have hnum : ‖s‖ ^ (2 * n + 1) * ‖(1 : ℂ) + s ^ 2‖ ≤ r ^ (2 * n + 1) * (1 + r ^ 2) := by
    apply mul_le_mul
    · exact pow_le_pow_left₀ (norm_nonneg s) hs _
    · calc ‖(1 : ℂ) + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg s]
    · exact norm_nonneg _
    · exact pow_nonneg hr0 _
  have hden : (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := norm_u_ge hs hr
  have hpos : 0 < (1 - r ^ 2) ^ 2 := by
    have : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg s]
    positivity
  exact div_le_div₀ (by positivity) hnum hpos hden

lemma norm_b_le {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖b n s‖ ≤ delBnd r n := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg s) hs
  rw [b_eq hn, norm_div, norm_pow, norm_pow, norm_pow]
  unfold delBnd
  have hnum : (‖s‖ ^ (2 * n + 1)) ^ 2 ≤ r ^ (4 * n + 2) := by
    rw [← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]
    exact pow_le_pow_left₀ (norm_nonneg s) hs _
  have hden : (1 - r ^ 2) ^ 4 ≤ ‖u s‖ ^ 2 := by
    have h1 : (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := norm_u_ge hs hr
    have h2 : ((1 - r ^ 2) ^ 2) ^ 2 ≤ ‖u s‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hpos : 0 < (1 - r ^ 2) ^ 4 := by
    have : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg s]
    positivity
  exact div_le_div₀ (by positivity) hnum hpos hden

lemma normSeq_bound {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    ∀ (n : ℕ) (s : ℂ), ‖s‖ ≤ r →
      ‖normSeq x0 x1 n s‖ ≤ K * Real.exp (∑' k : ℕ, cBnd r (k + 1)) := by
  have hstep : ∀ (n : ℕ) (s : ℂ), ‖s‖ ≤ r →
      max ‖normSeq x0 x1 n s‖ ‖normSeq x0 x1 (n + 1) s‖ ≤
        K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, max_le_iff]
      exact hx s hs
    | succ n ih =>
      intro s hs
      have hih := ih s hs
      have ha := norm_a_sub_one_le hs hr1 (by omega : 1 ≤ n + 1)
      have hb := norm_b_le hs hr1 (by omega : 1 ≤ n + 1)
      have hc0 : 0 ≤ cBnd r (n + 1) := cBnd_nonneg hr0 (n + 1)
      set M := max ‖normSeq x0 x1 n s‖ ‖normSeq x0 x1 (n + 1) s‖
      have h1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ (1 + cBnd r (n + 1)) * M := by
        have hM1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ M := le_max_right _ _
        have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM1
        nlinarith
      have h2 : ‖normSeq x0 x1 (n + 2) s‖ ≤ (1 + cBnd r (n + 1)) * M := by
        have heq : normSeq x0 x1 (n + 2) s =
            normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s -
            b (n + 1) s * normSeq x0 x1 n s := by
          change a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s = _
          ring
        rw [heq]
        have htr1 : ‖normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s -
            b (n + 1) s * normSeq x0 x1 n s‖ ≤
            ‖normSeq x0 x1 (n + 1) s‖ + ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ +
            ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ := by
          calc _ ≤ ‖normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ +
                ‖b (n + 1) s * normSeq x0 x1 n s‖ := norm_sub_le _ _
            _ ≤ ‖normSeq x0 x1 (n + 1) s‖ + ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ +
                ‖b (n + 1) s * normSeq x0 x1 n s‖ := by gcongr; exact norm_add_le _ _
            _ = _ := by rw [norm_mul, norm_mul]
        have hM0 : ‖normSeq x0 x1 n s‖ ≤ M := le_max_left _ _
        have hM1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ M := le_max_right _ _
        have heps : ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ ≤ epsBnd r (n + 1) * M :=
          mul_le_mul ha hM1 (norm_nonneg _) (epsBnd_nonneg hr0 _)
        have hdel : ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ ≤ delBnd r (n + 1) * M :=
          mul_le_mul hb hM0 (norm_nonneg _) (delBnd_nonneg hr0 _)
        unfold cBnd
        linarith
      rw [Finset.prod_range_succ, max_le_iff]
      constructor
      · calc ‖normSeq x0 x1 (n + 1) s‖ ≤ (1 + cBnd r (n + 1)) * M := h1
          _ ≤ (1 + cBnd r (n + 1)) * (K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = K * ((∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) * (1 + cBnd r (n + 1))) := by ring
      · calc ‖normSeq x0 x1 (n + 2) s‖ ≤ (1 + cBnd r (n + 1)) * M := h2
          _ ≤ (1 + cBnd r (n + 1)) * (K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = K * ((∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) * (1 + cBnd r (n + 1))) := by ring
  intro n s hs
  have h1 : ‖normSeq x0 x1 n s‖ ≤ K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) :=
    le_trans (le_max_left _ _) (hstep n s hs)
  have hprod : ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) ≤
      Real.exp (∑ k ∈ Finset.range n, cBnd r (k + 1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro k _
      linarith [cBnd_nonneg hr0 (k + 1)]
    · intro k _
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hsum : ∑ k ∈ Finset.range n, cBnd r (k + 1) ≤ ∑' k : ℕ, cBnd r (k + 1) :=
    (summable_cBnd hr0 hr1).sum_le_tsum (Finset.range n) (fun k _ => cBnd_nonneg hr0 (k + 1))
  calc ‖normSeq x0 x1 n s‖ ≤ K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) := h1
    _ ≤ K * Real.exp (∑ k ∈ Finset.range n, cBnd r (k + 1)) := mul_le_mul_of_nonneg_left hprod hK
    _ ≤ K * Real.exp (∑' k : ℕ, cBnd r (k + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hK

lemma normSeq_diff_bound {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) (n : ℕ) {s : ℂ} (hs : ‖s‖ ≤ r) :
    ‖normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s‖ ≤
      cBnd r (n + 1) * (K * Real.exp (∑' k : ℕ, cBnd r (k + 1))) := by
  set M := K * Real.exp (∑' k : ℕ, cBnd r (k + 1))
  have hM0 : 0 ≤ M := by positivity
  have hx1 := normSeq_bound hr0 hr1 hK hx (n + 1) s hs
  have hx0 := normSeq_bound hr0 hr1 hK hx n s hs
  have ha := norm_a_sub_one_le hs hr1 (by omega : 1 ≤ n + 1)
  have hb := norm_b_le hs hr1 (by omega : 1 ≤ n + 1)
  have heq : normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s =
      (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s := by
    change a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s -
      normSeq x0 x1 (n + 1) s = _
    ring
  rw [heq]
  calc ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s‖
      ≤ ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ + ‖b (n + 1) s * normSeq x0 x1 n s‖ :=
        norm_sub_le _ _
    _ = ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ + ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ epsBnd r (n + 1) * M + delBnd r (n + 1) * M :=
        add_le_add (mul_le_mul ha hx1 (norm_nonneg _) (epsBnd_nonneg hr0 _))
          (mul_le_mul hb hx0 (norm_nonneg _) (delBnd_nonneg hr0 _))
    _ = cBnd r (n + 1) * M := by unfold cBnd; ring

def normLim (x0 x1 : ℂ → ℂ) (s : ℂ) : ℂ :=
  x1 s + ∑' n : ℕ, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s)

lemma normSeq_telescope (x0 x1 : ℂ → ℂ) (s : ℂ) (N : ℕ) :
    x1 s + ∑ n ∈ Finset.range N, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s) =
      normSeq x0 x1 (N + 1) s := by
  induction N with
  | zero => simp [normSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

lemma tendsto_normSeq {x0 x1 : ℂ → ℂ} {s : ℂ} (hs : ‖s‖ < 1) :
    Tendsto (fun N => normSeq x0 x1 N s) atTop (𝓝 (normLim x0 x1 s)) := by
  set r := ‖s‖
  set K := max ‖x0 s‖ ‖x1 s‖
  have hr0 : 0 ≤ r := norm_nonneg s
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (le_max_left _ _)
  have hsum : Summable (fun n : ℕ => normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s) := by
    apply Summable.of_norm_bounded ((summable_cBnd hr0 hs).mul_right
      (K * Real.exp (∑' k : ℕ, cBnd r (k + 1))))
    intro n
    have hM := normSeq_diff_bound (x0 := fun _ => x0 s) (x1 := fun _ => x1 s) hr0 hs hK
      (fun _ _ => ⟨le_max_left _ _, le_max_right _ _⟩) n (le_refl r)
    have hconst : ∀ m, normSeq (fun _ => x0 s) (fun _ => x1 s) m s = normSeq x0 x1 m s := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => rfl
        | 1 => rfl
        | k + 2 =>
          simp only [normSeq]
          rw [ih (k + 1) (by omega), ih k (by omega)]
    simpa only [hconst] using hM
  have ht := hsum.hasSum.tendsto_sum_nat
  have ht2 := ht.const_add (x1 s)
  have ht3 : Tendsto (fun N => normSeq x0 x1 (N + 1) s) atTop (𝓝 (normLim x0 x1 s)) := by
    refine ht2.congr fun N => ?_
    exact normSeq_telescope x0 x1 s N
  exact (tendsto_add_atTop_iff_nat 1).mp ht3

lemma tendstoUniformlyOn_normSeq {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hK : 0 ≤ K) (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    TendstoUniformlyOn (fun N s => normSeq x0 x1 (N + 1) s) (normLim x0 x1)
      atTop {s : ℂ | ‖s‖ ≤ r} := by
  set M := K * Real.exp (∑' k : ℕ, cBnd r (k + 1))
  have hsum : Summable (fun n : ℕ => cBnd r (n + 1) * M) :=
    (summable_cBnd hr0 hr1).mul_right M
  have hu : TendstoUniformlyOn
      (fun (t : Finset ℕ) s => ∑ n ∈ t, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s))
      (fun s => ∑' n : ℕ, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s))
      atTop {s : ℂ | ‖s‖ ≤ r} :=
    tendstoUniformlyOn_tsum hsum (fun n s hs => normSeq_diff_bound hr0 hr1 hK hx n hs)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (hu ε hε)
  refine eventually_atTop.mpr ⟨Finset.sup t0 id + 1, fun N hN s hs => ?_⟩
  have hsub : t0 ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ Finset.sup t0 id := Finset.le_sup (f := id) hk
    omega
  have hdist := ht0 (Finset.range N) hsub s hs
  rw [← normSeq_telescope x0 x1 s N]
  unfold normLim
  simpa only [dist_add_left] using hdist

lemma differentiableOn_d (j : ℕ) : DifferentiableOn ℂ (d j) {s : ℂ | ‖s‖ < 1} := by
  unfold d
  split_ifs
  · fun_prop
  · fun_prop

lemma differentiableOn_u : DifferentiableOn ℂ u {s : ℂ | ‖s‖ < 1} := by
  unfold u; fun_prop

lemma differentiableOn_w (j : ℕ) : DifferentiableOn ℂ (w j) {s : ℂ | ‖s‖ < 1} := by
  unfold w; fun_prop

lemma differentiableOn_a (j : ℕ) : DifferentiableOn ℂ (a j) {s : ℂ | ‖s‖ < 1} := by
  unfold a
  exact (differentiableOn_d j).div differentiableOn_u (fun _ hs => u_ne_zero hs)

lemma differentiableOn_b (j : ℕ) : DifferentiableOn ℂ (b j) {s : ℂ | ‖s‖ < 1} := by
  unfold b
  exact (differentiableOn_w (j - 1)).div (differentiableOn_u.pow 2)
    (fun _ hs => pow_ne_zero 2 (u_ne_zero hs))

lemma differentiableOn_normSeq {x0 x1 : ℂ → ℂ}
    (h0 : DifferentiableOn ℂ x0 {s : ℂ | ‖s‖ < 1})
    (h1 : DifferentiableOn ℂ x1 {s : ℂ | ‖s‖ < 1}) :
    ∀ n : ℕ, DifferentiableOn ℂ (normSeq x0 x1 n) {s : ℂ | ‖s‖ < 1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      exact ((differentiableOn_a (k + 1)).mul (ih (k + 1) (by omega))).sub
        ((differentiableOn_b (k + 1)).mul (ih k (by omega)))

lemma analyticOnNhd_normLim {x0 x1 : ℂ → ℂ}
    (h0 : DifferentiableOn ℂ x0 {s : ℂ | ‖s‖ < 1})
    (h1 : DifferentiableOn ℂ x1 {s : ℂ | ‖s‖ < 1})
    (hbdd : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ K ≥ 0, ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    AnalyticOnNhd ℂ (normLim x0 x1) {s : ℂ | ‖s‖ < 1} := by
  have hopen : IsOpen {s : ℂ | ‖s‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  set r := (‖s‖ + 1) / 2 with hr_def
  have hs1 : ‖s‖ < 1 := hs
  have hr0 : 0 ≤ r := by rw [hr_def]; linarith [norm_nonneg s]
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hsr : ‖s‖ < r := by rw [hr_def]; linarith
  obtain ⟨K, hK, hx⟩ := hbdd r hr0 hr1
  have hunif := tendstoUniformlyOn_normSeq hr0 hr1 hK hx
  have hsub : Metric.ball (0 : ℂ) r ⊆ {z : ℂ | ‖z‖ ≤ r} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ {z : ℂ | ‖z‖ < 1} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact lt_trans hz hr1
  have hloc := (hunif.mono hsub).tendstoLocallyUniformlyOn
  have hdiff_ball : DifferentiableOn ℂ (normLim x0 x1) (Metric.ball (0 : ℂ) r) :=
    hloc.differentiableOn
      (Eventually.of_forall fun N => (differentiableOn_normSeq h0 h1 (N + 1)).mono hsub1)
      Metric.isOpen_ball
  have hs_ball : s ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hsr
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)).differentiableWithinAt

def P_lim : ℂ → ℂ := normLim (fun _ => 0) (fun _ => 1)
def B_fn : ℂ → ℂ := normLim u (fun s => d 0 s)
def A_fn (s : ℂ) : ℂ := (1 - s ^ 4) * P_lim s

lemma analyticOnNhd_A : AnalyticOnNhd ℂ A_fn {s : ℂ | ‖s‖ < 1} := by
  have hP : AnalyticOnNhd ℂ P_lim {s : ℂ | ‖s‖ < 1} := by
    apply analyticOnNhd_normLim
    · exact differentiableOn_const 0
    · exact differentiableOn_const 1
    · intro r _ _
      exact ⟨1, by norm_num, fun _ _ => by simp⟩
  have hopen : IsOpen {s : ℂ | ‖s‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
  have hpoly : AnalyticOnNhd ℂ (fun s : ℂ => 1 - s ^ 4) {s : ℂ | ‖s‖ < 1} :=
    DifferentiableOn.analyticOnNhd (by fun_prop) hopen
  exact hpoly.mul hP

lemma analyticOnNhd_B : AnalyticOnNhd ℂ B_fn {s : ℂ | ‖s‖ < 1} := by
  apply analyticOnNhd_normLim differentiableOn_u (differentiableOn_d 0)
  intro r hr0 hr1
  refine ⟨4, by norm_num, fun s hs => ?_⟩
  constructor
  · unfold u
    rw [norm_pow]
    have h1 : ‖(1 : ℂ) - s ^ 2‖ ≤ 2 := by
      calc ‖(1 : ℂ) - s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 2 := by nlinarith [norm_nonneg s]
    nlinarith [norm_nonneg (1 - s ^ 2)]
  · unfold d
    simp only [ite_true]
    calc ‖1 - s ^ 2 - s‖ ≤ ‖1 - s ^ 2‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖s ^ 2‖) + ‖s‖ := by gcongr; exact norm_sub_le _ _
      _ = 1 + ‖s‖ ^ 2 + ‖s‖ := by rw [norm_one, norm_pow]
      _ ≤ 4 := by nlinarith [norm_nonneg s]

lemma Q_zero_eq_one : ∀ n : ℕ, Q n 0 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Q, normSeq, u]
    | 1 => simp [Q, normSeq, d]
    | k + 2 =>
      change a (k + 1) 0 * Q (k + 1) 0 - b (k + 1) 0 * Q k 0 = 1
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp [a, b, d, w, u]

lemma B_zero_eq_one : B_fn 0 = 1 := by
  have ht : Tendsto (fun N => Q N 0) atTop (𝓝 (B_fn 0)) :=
    tendsto_normSeq (by simp)
  have hc : Tendsto (fun N => Q N 0) atTop (𝓝 1) := by
    simpa only [Q_zero_eq_one] using tendsto_const_nhds
  exact tendsto_nhds_unique ht hc

lemma B_zero_ne_zero : B_fn 0 ≠ 0 := by
  rw [B_zero_eq_one]; exact one_ne_zero

lemma eventually_tendsto_C :
    ∀ᶠ s : ℂ in 𝓝 0, Tendsto (fun N => C_fn N s) atTop (𝓝 (A_fn s / B_fn s)) := by
  have hBcont : ContinuousAt B_fn 0 :=
    (analyticOnNhd_B 0 (by simp)).continuousAt
  have hBne : ∀ᶠ s : ℂ in 𝓝 0, B_fn s ≠ 0 :=
    hBcont.eventually_ne B_zero_ne_zero
  have hsmall : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ ≤ 1 / 4 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    exact hs.le
  filter_upwards [hBne, hsmall] with s hBs hs
  have hs1 : ‖s‖ < 1 := by linarith
  have hP : Tendsto (fun N => P (N + 1) s) atTop (𝓝 (P_lim s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_normSeq hs1)
  have hQ : Tendsto (fun N => Q (N + 1) s) atTop (𝓝 (B_fn s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_normSeq hs1)
  have hdiv : Tendsto (fun N => (1 - s ^ 4) * (P (N + 1) s / Q (N + 1) s)) atTop
      (𝓝 ((1 - s ^ 4) * (P_lim s / B_fn s))) :=
    (hP.div hQ hBs).const_mul (1 - s ^ 4)
  have hdiv' : Tendsto (fun N => C_fn (N + 1) s) atTop (𝓝 (A_fn s / B_fn s)) := by
    have heq : (1 - s ^ 4) * (P_lim s / B_fn s) = A_fn s / B_fn s := by
      unfold A_fn; ring
    rw [← heq]
    exact hdiv.congr fun N => (C_fn_eq_div_PQ hs N).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hdiv'

/-! ### Section 4: No common zeros of A and B on the unit disk -/

def W (n : ℕ) (s : ℂ) : ℂ := P (n + 1) s * Q n s - P n s * Q (n + 1) s

lemma W_succ (n : ℕ) (s : ℂ) : W (n + 1) s = b (n + 1) s * W n s := by
  unfold W
  change (a (n + 1) s * P (n + 1) s - b (n + 1) s * P n s) * Q (n + 1) s -
    P (n + 1) s * (a (n + 1) s * Q (n + 1) s - b (n + 1) s * Q n s) =
    b (n + 1) s * (P (n + 1) s * Q n s - P n s * Q (n + 1) s)
  ring

lemma W_add (N m : ℕ) (s : ℂ) :
    W (N + m) s = W N s * ∏ k ∈ Finset.range m, b (N + 1 + k) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show N + (m + 1) = (N + m) + 1 by omega, W_succ, ih, Finset.prod_range_succ]
    have hidx : N + m + 1 = N + 1 + m := by omega
    rw [hidx]
    ring

lemma W_one {s : ℂ} (hu : u s ≠ 0) : W 1 s = w 0 s / u s := by
  unfold W
  change (a 1 s * 1 - b 1 s * 0) * d 0 s - 1 * (a 1 s * d 0 s - b 1 s * u s) = w 0 s / u s
  simp only [b, Nat.sub_self]
  field_simp [hu]
  ring

lemma b_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n) : b n s ≠ 0 := by
  rw [b_eq hn]
  exact div_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hs0)) (pow_ne_zero 2 (u_ne_zero hs1))

lemma W_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n) : W n s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [W_add]
  apply mul_ne_zero
  · rw [W_one (u_ne_zero hs1)]
    exact div_ne_zero (pow_ne_zero 2 (pow_ne_zero 3 hs0)) (u_ne_zero hs1)
  · apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact b_ne_zero hs0 hs1 (by omega)

lemma recessive_decay {s : ℂ} (hs1 : ‖s‖ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ k ≥ N, ‖a k s - 1‖ ≤ 1 / 8 ∧ ‖b k s‖ ≤ 1 / 32) ∧
      ∀ x : ℕ → ℂ,
        (∀ k, x (k + 2) = a (k + 1) s * x (k + 1) - b (k + 1) s * x k) →
        Tendsto x atTop (𝓝 0) →
        ∀ k ≥ N, ‖x (k + 1)‖ ≤ 3 * ‖b (k + 1) s‖ * ‖x k‖ := by
  set r := ‖s‖
  have hr0 : 0 ≤ r := norm_nonneg s
  have hsum_eps : Summable (fun k : ℕ => epsBnd r (k + 1)) := by
    have h := summable_cBnd hr0 hs1
    exact Summable.of_nonneg_of_le (fun k => epsBnd_nonneg hr0 _)
      (fun k => le_add_of_nonneg_right (delBnd_nonneg hr0 _)) h
  have hsum_del : Summable (fun k : ℕ => delBnd r (k + 1)) := by
    have h := summable_cBnd hr0 hs1
    exact Summable.of_nonneg_of_le (fun k => delBnd_nonneg hr0 _)
      (fun k => le_add_of_nonneg_left (epsBnd_nonneg hr0 _)) h
  have hsum_comb : Summable (fun k : ℕ => epsBnd r (k + 1) + 2 * delBnd r (k + 1)) :=
    hsum_eps.add (hsum_del.mul_left 2)
  have htail : Tendsto (fun M => ∑' k : ℕ, (epsBnd r (M + k + 1) + 2 * delBnd r (M + k + 1)))
      atTop (𝓝 0) := by
    have ht := hsum_comb.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun M => (∑' k, (epsBnd r (k + 1) + 2 * delBnd r (k + 1))) -
        ∑ k ∈ Finset.range M, (epsBnd r (k + 1) + 2 * delBnd r (k + 1))) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, (epsBnd r (k + 1) + 2 * delBnd r (k + 1)))).sub ht
    refine hsub.congr fun M => ?_
    have heq := hsum_comb.sum_add_tsum_nat_add M
    have hshift : (∑' k, (epsBnd r (k + M + 1) + 2 * delBnd r (k + M + 1))) =
        (∑' k, (epsBnd r (M + k + 1) + 2 * delBnd r (M + k + 1))) := by
      congr 1; ext k; rw [add_comm k M]
    rw [← hshift]
    linarith
  have heps0 : Tendsto (fun k => epsBnd r (k + 1)) atTop (𝓝 0) := hsum_eps.tendsto_atTop_zero
  have hdel0 : Tendsto (fun k => delBnd r (k + 1)) atTop (𝓝 0) := hsum_del.tendsto_atTop_zero
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (heps0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hdel0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N := max (max N1 N2) N3 + 1
  refine ⟨N, by omega, ?_, ?_⟩
  · intro k hk
    have hk1 : 1 ≤ k := by omega
    have hkm1 : k - 1 ≥ N1 := by omega
    have hkm2 : k - 1 ≥ N2 := by omega
    have h1 := norm_a_sub_one_le (le_refl r) hs1 hk1
    have h2 := norm_b_le (le_refl r) hs1 hk1
    have he1 := hN1 (k - 1) hkm1
    have hd1 := hN2 (k - 1) hkm2
    rw [Nat.sub_add_cancel hk1] at he1 hd1
    exact ⟨by linarith, by linarith⟩
  · intro x hrec hx0
    have hhalf : ∀ k ≥ N, ‖x (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖x k‖ := by
      intro k hk
      by_contra hlt
      push Not at hlt
      have hxpos : 0 < ‖x (k + 1)‖ := lt_of_le_of_lt (by positivity) hlt
      set g := fun m : ℕ => epsBnd r (k + 1 + m) + 2 * delBnd r (k + 1 + m)
      have hg_nonneg : ∀ m, 0 ≤ g m := fun m => by
        dsimp only [g]
        linarith [epsBnd_nonneg hr0 (k + 1 + m), delBnd_nonneg hr0 (k + 1 + m)]
      have hg_le : ∀ m, g m ≤ 3 / 16 := by
        intro m
        dsimp only [g]
        have he1 := hN1 (k + m) (by omega)
        have hd1 := hN2 (k + m) (by omega)
        rw [show k + m + 1 = k + 1 + m by omega] at he1 hd1
        linarith
      have hsum_g : ∀ M, ∑ m ∈ Finset.range M, g m ≤ 1 / 2 := by
        intro M
        have hsum_shifted : Summable g := by
          have := (summable_nat_add_iff k).mpr hsum_comb
          refine this.congr fun m => ?_
          dsimp only [g]
          rw [show m + k + 1 = k + 1 + m by omega]
        have hle1 : ∑ m ∈ Finset.range M, g m ≤ ∑' m, g m :=
          hsum_shifted.sum_le_tsum (Finset.range M) (fun m _ => hg_nonneg m)
        have htail_k : ∑' m, g m ≤ ∑' m, (epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) := by
          have hsum_N3 : Summable (fun m => epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) := by
            have := (summable_nat_add_iff N3).mpr hsum_comb
            refine this.congr fun m => ?_
            rw [show m + N3 + 1 = N3 + m + 1 by omega]
          have hsplit := hsum_N3.sum_add_tsum_nat_add (k - N3)
          have hge0 : 0 ≤ ∑ m ∈ Finset.range (k - N3),
              (epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) :=
            Finset.sum_nonneg fun m _ => by
              linarith [epsBnd_nonneg hr0 (N3 + m + 1), delBnd_nonneg hr0 (N3 + m + 1)]
          have hshift : (∑' m, (epsBnd r (N3 + (m + (k - N3)) + 1) +
              2 * delBnd r (N3 + (m + (k - N3)) + 1))) = ∑' m, g m := by
            congr 1; ext m; dsimp only [g]
            have : N3 + (m + (k - N3)) + 1 = k + 1 + m := by omega
            rw [this]
          linarith
        have hlt_N3 := hN3 N3 (le_refl N3)
        linarith
      have hind : ∀ M : ℕ,
          (1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖ ≤ ‖x (k + 1 + M)‖ ∧
          (1 / 2 : ℝ) * ‖x (k + M)‖ < ‖x (k + 1 + M)‖ := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero, one_mul, add_zero]
          exact ⟨le_rfl, hlt⟩
        | succ M ih =>
          obtain ⟨ih1, ih2⟩ := ih
          have hposM : 0 < ‖x (k + 1 + M)‖ := by
            have hS := hsum_g M
            nlinarith
          have haM : ‖a (k + 1 + M) s - 1‖ ≤ epsBnd r (k + 1 + M) :=
            norm_a_sub_one_le (le_refl r) hs1 (by omega)
          have hbM : ‖b (k + 1 + M) s‖ ≤ delBnd r (k + 1 + M) :=
            norm_b_le (le_refl r) hs1 (by omega)
          have hrecM : x (k + 1 + (M + 1)) =
              x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
              b (k + 1 + M) s * x (k + M) := by
            have := hrec (k + M)
            rw [show k + M + 2 = k + 1 + (M + 1) by omega,
                show k + M + 1 = k + 1 + M by omega] at this
            rw [this]; ring
          have hstep : (1 - g M) * ‖x (k + 1 + M)‖ ≤ ‖x (k + 1 + (M + 1))‖ := by
            rw [hrecM]
            have htr1 : ‖x (k + 1 + M)‖ - ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) -
                b (k + 1 + M) s * x (k + M)‖ ≤
                ‖x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
                  b (k + 1 + M) s * x (k + M)‖ := by
              have heq2 : x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
                  b (k + 1 + M) s * x (k + M) =
                  x (k + 1 + M) - (-(a (k + 1 + M) s - 1) * x (k + 1 + M) +
                  b (k + 1 + M) s * x (k + M)) := by ring
              rw [heq2]
              have h := norm_sub_norm_le (x (k + 1 + M))
                (-(a (k + 1 + M) s - 1) * x (k + 1 + M) + b (k + 1 + M) s * x (k + M))
              have hneg : ‖-(a (k + 1 + M) s - 1) * x (k + 1 + M) + b (k + 1 + M) s * x (k + M)‖ =
                  ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) - b (k + 1 + M) s * x (k + M)‖ := by
                rw [← norm_neg]; congr 1; ring
              rw [hneg] at h
              exact h
            have htr2 : ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) - b (k + 1 + M) s * x (k + M)‖ ≤
                g M * ‖x (k + 1 + M)‖ := by
              calc _ ≤ ‖(a (k + 1 + M) s - 1) * x (k + 1 + M)‖ +
                    ‖b (k + 1 + M) s * x (k + M)‖ := norm_sub_le _ _
                _ = ‖a (k + 1 + M) s - 1‖ * ‖x (k + 1 + M)‖ +
                    ‖b (k + 1 + M) s‖ * ‖x (k + M)‖ := by rw [norm_mul, norm_mul]
                _ ≤ epsBnd r (k + 1 + M) * ‖x (k + 1 + M)‖ +
                    delBnd r (k + 1 + M) * (2 * ‖x (k + 1 + M)‖) := by
                    have hxm : ‖x (k + M)‖ ≤ 2 * ‖x (k + 1 + M)‖ := by linarith
                    exact add_le_add
                      (mul_le_mul_of_nonneg_right haM (norm_nonneg _))
                      (mul_le_mul hbM hxm (norm_nonneg _) (delBnd_nonneg hr0 _))
                _ = g M * ‖x (k + 1 + M)‖ := by dsimp only [g]; ring
            linarith
          have hgM := hg_le M
          have hS_nn : 0 ≤ ∑ m ∈ Finset.range M, g m := Finset.sum_nonneg fun m _ => hg_nonneg m
          constructor
          · rw [Finset.sum_range_succ]
            have h1 : (1 - (∑ m ∈ Finset.range M, g m + g M)) * ‖x (k + 1)‖ ≤
                (1 - g M) * ((1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖) := by
              have hprod : 0 ≤ g M * (∑ m ∈ Finset.range M, g m) := mul_nonneg (hg_nonneg M) hS_nn
              nlinarith
            have h2 : (1 - g M) * ((1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖) ≤
                (1 - g M) * ‖x (k + 1 + M)‖ :=
              mul_le_mul_of_nonneg_left ih1 (by linarith)
            linarith
          · rw [show k + (M + 1) = k + 1 + M by omega]
            nlinarith
      have hlow : ∀ M : ℕ, (1 / 2 : ℝ) * ‖x (k + 1)‖ ≤ ‖x (k + 1 + M)‖ := by
        intro M
        have h1 := (hind M).1
        have hS := hsum_g M
        nlinarith
      have hnorm0 : Tendsto (fun M => ‖x (k + 1 + M)‖) atTop (𝓝 0) := by
        have h1 := hx0.norm
        rw [norm_zero] at h1
        exact (h1.comp (tendsto_add_atTop_nat (k + 1))).congr (fun M => by
          change ‖x (M + (k + 1))‖ = ‖x (k + 1 + M)‖
          rw [add_comm])
      have hlim : (1 / 2 : ℝ) * ‖x (k + 1)‖ ≤ 0 :=
        ge_of_tendsto' hnorm0 hlow
      linarith
    intro k hk
    have ha : ‖a (k + 1) s - 1‖ ≤ 1 / 8 := by
      have h1 := norm_a_sub_one_le (le_refl r) hs1 (by omega : 1 ≤ k + 1)
      have he1 := hN1 k (by omega)
      linarith
    have ha_lb : (7 / 8 : ℝ) ≤ ‖a (k + 1) s‖ := by
      have htr := norm_sub_norm_le (1 : ℂ) (1 - a (k + 1) s)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at htr
      linarith
    have hrec_k : a (k + 1) s * x (k + 1) = x (k + 2) + b (k + 1) s * x k := by
      have := hrec k
      linear_combination -this
    have htr : ‖a (k + 1) s‖ * ‖x (k + 1)‖ ≤ ‖x (k + 2)‖ + ‖b (k + 1) s‖ * ‖x k‖ := by
      rw [← norm_mul, hrec_k]
      calc ‖x (k + 2) + b (k + 1) s * x k‖ ≤ ‖x (k + 2)‖ + ‖b (k + 1) s * x k‖ := norm_add_le _ _
        _ = ‖x (k + 2)‖ + ‖b (k + 1) s‖ * ‖x k‖ := by rw [norm_mul]
    have hh : ‖x (k + 2)‖ ≤ (1 / 2 : ℝ) * ‖x (k + 1)‖ := hhalf (k + 1) (by omega)
    have h1 : (7 / 8 : ℝ) * ‖x (k + 1)‖ ≤ ‖a (k + 1) s‖ * ‖x (k + 1)‖ :=
      mul_le_mul_of_nonneg_right ha_lb (norm_nonneg _)
    have h2 : 0 ≤ ‖b (k + 1) s‖ * ‖x k‖ := by positivity
    rw [mul_assoc]
    linarith

lemma A_ne_zero_of_B_eq_zero {s : ℂ} (hs1 : ‖s‖ < 1) (hB : B_fn s = 0) : A_fn s ≠ 0 := by
  intro hA
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hB; exact B_zero_ne_zero hB
  have h1s4 : (1 : ℂ) - s ^ 4 ≠ 0 := by
    intro h0
    have h1 : s ^ 4 = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ‖s‖ ^ 4 = 1 := by rw [← norm_pow, h1, norm_one]
    have h3 : ‖s‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg s) hs1 (by norm_num)
    linarith
  have hP0 : P_lim s = 0 := by
    unfold A_fn at hA
    rcases mul_eq_zero.mp hA with h | h
    · exact absurd h h1s4
    · exact h
  obtain ⟨N, hN1, hN_ab, hdecay⟩ := recessive_decay hs1
  have hP_dec := hdecay (fun n => P n s) (fun _ => rfl) (hP0 ▸ tendsto_normSeq hs1)
  have hQ_dec := hdecay (fun n => Q n s) (fun _ => rfl) (hB ▸ tendsto_normSeq hs1)
  have hP_prod : ∀ m : ℕ,
      ‖P (N + m) s‖ ≤ ‖P N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.prod_range_succ]
      have h1 : ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖P (N + m) s‖ :=
        hP_dec (N + m) (by omega)
      rw [show N + m + 1 = N + 1 + m by omega] at h1
      have h1' : ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖P (N + m) s‖ := by
        simpa only [show N + m + 1 = N + 1 + m by omega] using h1
      calc ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖P (N + m) s‖ := h1'
        _ ≤ 3 * ‖b (N + 1 + m) s‖ * (‖P N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ‖P N s‖ * ((∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) * (3 * ‖b (N + 1 + m) s‖)) := by ring
  have hQ_prod : ∀ m : ℕ,
      ‖Q (N + m) s‖ ≤ ‖Q N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.prod_range_succ]
      have h1 : ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖Q (N + m) s‖ :=
        hQ_dec (N + m) (by omega)
      have h1' : ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := by
        have hidx : N + m + 1 = N + 1 + m := by omega
        calc ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖Q (N + m) s‖ := h1
          _ = 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := by rw [hidx]
      calc ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := h1'
        _ ≤ 3 * ‖b (N + 1 + m) s‖ * (‖Q N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ‖Q N s‖ * ((∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) * (3 * ‖b (N + 1 + m) s‖)) := by ring
  have hW_bound : ∀ m : ℕ, ‖W N s‖ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    have hPstep : ‖P (N + m + 1) s‖ ≤ ‖P (N + m) s‖ := by
      have h1 := hP_dec (N + m) (by omega)
      have hb1 := (hN_ab (N + m + 1) (by omega)).2
      nlinarith [norm_nonneg (P (N + m) s)]
    have hQstep : ‖Q (N + m + 1) s‖ ≤ ‖Q (N + m) s‖ := by
      have h1 := hQ_dec (N + m) (by omega)
      have hb1 := (hN_ab (N + m + 1) (by omega)).2
      nlinarith [norm_nonneg (Q (N + m) s)]
    set Pprod3 := ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)
    set Pprod1 := ∏ k ∈ Finset.range m, ‖b (N + 1 + k) s‖
    have hPprod1_pos : 0 < Pprod1 := Finset.prod_pos fun k _ =>
      norm_pos_iff.mpr (b_ne_zero hs0 hs1 (by omega))
    have hW_lhs : ‖W (N + m) s‖ = ‖W N s‖ * Pprod1 := by
      rw [W_add, norm_mul, norm_prod]
    have hW_rhs : ‖W (N + m) s‖ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * Pprod3 ^ 2 := by
      unfold W
      have htr : ‖P (N + m + 1) s * Q (N + m) s - P (N + m) s * Q (N + m + 1) s‖ ≤
          ‖P (N + m + 1) s‖ * ‖Q (N + m) s‖ + ‖P (N + m) s‖ * ‖Q (N + m + 1) s‖ := by
        calc _ ≤ ‖P (N + m + 1) s * Q (N + m) s‖ + ‖P (N + m) s * Q (N + m + 1) s‖ := norm_sub_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      have hPQ : ‖P (N + m) s‖ * ‖Q (N + m) s‖ ≤ (‖P N s‖ * Pprod3) * (‖Q N s‖ * Pprod3) :=
        mul_le_mul (hP_prod m) (hQ_prod m) (norm_nonneg _) (by positivity)
      have h1 : ‖P (N + m + 1) s‖ * ‖Q (N + m) s‖ ≤ ‖P (N + m) s‖ * ‖Q (N + m) s‖ :=
        mul_le_mul_of_nonneg_right hPstep (norm_nonneg _)
      have h2 : ‖P (N + m) s‖ * ‖Q (N + m + 1) s‖ ≤ ‖P (N + m) s‖ * ‖Q (N + m) s‖ :=
        mul_le_mul_of_nonneg_left hQstep (norm_nonneg _)
      linarith
    have hPprod3_sq : Pprod3 ^ 2 = (∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)) * Pprod1 := by
      dsimp only [Pprod3, Pprod1]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      ring
    have hPprod9 : ∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖) ≤ (1 / 2 : ℝ) ^ m := by
      calc ∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)
          ≤ ∏ _k ∈ Finset.range m, (1 / 2 : ℝ) := by
            apply Finset.prod_le_prod
            · intro k _; positivity
            · intro k _
              have hb1 := (hN_ab (N + 1 + k) (by omega)).2
              linarith
        _ = (1 / 2 : ℝ) ^ m := by simp
    have hmul : ‖W N s‖ * Pprod1 ≤ (2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m) * Pprod1 := by
      calc ‖W N s‖ * Pprod1 = ‖W (N + m) s‖ := hW_lhs.symm
        _ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * Pprod3 ^ 2 := hW_rhs
        _ = 2 * ‖P N s‖ * ‖Q N s‖ * (∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)) * Pprod1 := by
            rw [hPprod3_sq]; ring
        _ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m * Pprod1 := by
            gcongr
    exact le_of_mul_le_mul_right hmul hPprod1_pos
  have htend : Tendsto (fun m : ℕ => 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * ‖P N s‖ * ‖Q N s‖)
  have hle0 : ‖W N s‖ ≤ 0 := ge_of_tendsto' htend hW_bound
  have hpos : 0 < ‖W N s‖ := norm_pos_iff.mpr (W_ne_zero hs0 hs1 hN1)
  linarith

/-! ### Section 5: Real restriction and Sturm sign-change argument -/

def ur (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2

def dr (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then 1 - t ^ 2 - t
  else (1 - t ^ 2) ^ 2 - t ^ (2 * j + 1) * (1 + t ^ 2)

def wr (j : ℕ) (t : ℝ) : ℝ := (t ^ (2 * j + 3)) ^ 2

def ar (j : ℕ) (t : ℝ) : ℝ := dr j t / ur t

def br (j : ℕ) (t : ℝ) : ℝ := wr (j - 1) t / (ur t) ^ 2

def qr : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => dr 0 t
  | n + 2, t => dr (n + 1) t * qr (n + 1) t - wr n t * qr n t

def Qr : ℕ → ℝ → ℝ
  | 0, t => ur t
  | 1, t => dr 0 t
  | n + 2, t => ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t

def Br (t : ℝ) : ℝ := (B_fn (t : ℂ)).re

lemma u_ofReal (t : ℝ) : u (t : ℂ) = (ur t : ℂ) := by
  unfold u ur; push_cast; rfl

lemma d_ofReal (j : ℕ) (t : ℝ) : d j (t : ℂ) = (dr j t : ℂ) := by
  unfold d dr; split_ifs <;> (push_cast; rfl)

lemma w_ofReal (j : ℕ) (t : ℝ) : w j (t : ℂ) = (wr j t : ℂ) := by
  unfold w wr; push_cast; rfl

lemma a_ofReal (j : ℕ) (t : ℝ) : a j (t : ℂ) = (ar j t : ℂ) := by
  unfold a ar; rw [d_ofReal, u_ofReal]; push_cast; rfl

lemma b_ofReal (j : ℕ) (t : ℝ) : b j (t : ℂ) = (br j t : ℂ) := by
  unfold b br; rw [w_ofReal, u_ofReal]; push_cast; rfl

lemma q_ofReal : ∀ (n : ℕ) (t : ℝ), q n (t : ℂ) = (qr n t : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n with
    | 0 => simp [q, unnormSeq, qr]
    | 1 => simp [q, unnormSeq, qr, d_ofReal]
    | k + 2 =>
      change d (k + 1) (t : ℂ) * q (k + 1) (t : ℂ) - w k (t : ℂ) * q k (t : ℂ) =
        ((dr (k + 1) t * qr (k + 1) t - wr k t * qr k t : ℝ) : ℂ)
      rw [d_ofReal, w_ofReal, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; rfl

lemma Q_ofReal : ∀ (n : ℕ) (t : ℝ), Q n (t : ℂ) = (Qr n t : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n with
    | 0 => simp [Q, normSeq, Qr, u_ofReal]
    | 1 => simp [Q, normSeq, Qr, d_ofReal]
    | k + 2 =>
      change a (k + 1) (t : ℂ) * Q (k + 1) (t : ℂ) - b (k + 1) (t : ℂ) * Q k (t : ℂ) =
        ((ar (k + 1) t * Qr (k + 1) t - br (k + 1) t * Qr k t : ℝ) : ℂ)
      rw [a_ofReal, b_ofReal, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; rfl

lemma B_ofReal_eq {t : ℝ} (ht : |t| < 1) : B_fn (t : ℂ) = (Br t : ℂ) := by
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hQ : Tendsto (fun N => Q N (t : ℂ)) atTop (𝓝 (B_fn (t : ℂ))) := tendsto_normSeq ht'
  have him : Tendsto (fun N => (Q N (t : ℂ)).im) atTop (𝓝 (B_fn (t : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hQ
  have him0 : (fun N => (Q N (t : ℂ)).im) = fun _ => 0 := by
    ext N; rw [Q_ofReal, Complex.ofReal_im]
  rw [him0] at him
  have hBim : (B_fn (t : ℂ)).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
  apply Complex.ext
  · simp [Br]
  · simp [hBim]

lemma tendsto_Qr {t : ℝ} (ht : |t| < 1) : Tendsto (fun N => Qr N t) atTop (𝓝 (Br t)) := by
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hQ : Tendsto (fun N => Q N (t : ℂ)) atTop (𝓝 (B_fn (t : ℂ))) := tendsto_normSeq ht'
  have hre : Tendsto (fun N => (Q N (t : ℂ)).re) atTop (𝓝 (B_fn (t : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hQ
  refine hre.congr fun N => ?_
  rw [Q_ofReal, Complex.ofReal_re]

lemma ur_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < ur t := by
  unfold ur
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

lemma br_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (_hn : 1 ≤ n) : 0 < br n t := by
  unfold br wr
  have hu := ur_pos ht0 ht1
  positivity

lemma Qr_eq_qr_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    Qr (n + 1) t = qr (n + 1) t / (ur t) ^ n := by
  have ht' : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have h := Q_eq_q_div (u_ne_zero ht') n
  rw [Q_ofReal, q_ofReal, u_ofReal] at h
  exact_mod_cast h

lemma qr_at_one : ∀ n : ℕ, qr n 1 = (-1 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [qr]
    | 1 => simp [qr, dr]
    | k + 2 =>
      change dr (k + 1) 1 * qr (k + 1) 1 - wr k 1 * qr k 1 = (-1 : ℝ) ^ (k + 2)
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp only [dr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, one_pow,
        sub_self, zero_pow (by norm_num : 2 ≠ 0), one_mul, wr]
      ring

lemma continuous_qr : ∀ n : ℕ, Continuous (qr n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 =>
      change Continuous (fun t : ℝ => 1 - t ^ 2 - t)
      fun_prop
    | k + 2 =>
      have hd : Continuous (dr (k + 1)) := by
        unfold dr; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; fun_prop
      have hw : Continuous (wr k) := by unfold wr; fun_prop
      exact (hd.mul (ih (k + 1) (by omega))).sub (hw.mul (ih k (by omega)))

lemma continuousOn_Qr : ∀ n : ℕ, ContinuousOn (Qr n) (Set.Ioo 0 1) := by
  intro n
  match n with
  | 0 =>
    have hc : Continuous (Qr 0) := by
      change Continuous (fun t : ℝ => (1 - t ^ 2) ^ 2)
      fun_prop
    exact hc.continuousOn
  | k + 1 =>
    have hc : ContinuousOn (fun t => qr (k + 1) t / (ur t) ^ k) (Set.Ioo 0 1) := by
      apply ContinuousOn.div (continuous_qr (k + 1)).continuousOn
      · exact (by unfold ur; fun_prop : Continuous (fun t => (ur t) ^ k)).continuousOn
      · intro t ht; exact pow_ne_zero k (ur_pos ht.1 ht.2).ne'
    exact hc.congr fun t ht => Qr_eq_qr_div ht.1 ht.2 k

lemma Qr_not_both_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ n : ℕ, ¬ (Qr n t = 0 ∧ Qr (n + 1) t = 0) := by
  intro n
  induction n with
  | zero =>
    rintro ⟨h0, _⟩
    have := ur_pos ht0 ht1
    change ur t = 0 at h0
    linarith
  | succ n ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    have hrec : Qr (n + 2) t = ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t := rfl
    rw [h1, h2, mul_zero, zero_sub] at hrec
    have hb := br_pos ht0 ht1 (by omega : 1 ≤ n + 1)
    nlinarith

lemma Qr_sturm_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (h0 : Qr (n + 1) t = 0) :
    Qr n t * Qr (n + 2) t < 0 := by
  have hne : Qr n t ≠ 0 := fun h => Qr_not_both_zero ht0 ht1 n ⟨h, h0⟩
  have hrec : Qr (n + 2) t = ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t := rfl
  rw [h0, mul_zero, zero_sub] at hrec
  rw [hrec]
  have hb := br_pos ht0 ht1 (by omega : 1 ≤ n + 1)
  have hsq : 0 < (Qr n t) ^ 2 := sq_pos_of_ne_zero hne
  nlinarith

def scTerm (t : ℝ) (j : ℕ) : ℕ :=
  if Qr j t * Qr (j + 1) t < 0 ∨ Qr j t = 0 then 1 else 0

def V (N : ℕ) (t : ℝ) : ℕ :=
  ∑ j ∈ Finset.range N, scTerm t j

lemma scTerm_pair_one {x y z : ℝ} (hxz : x * z < 0) :
    (if x * y < 0 ∨ x = 0 then (1 : ℕ) else 0) +
    (if y * z < 0 ∨ y = 0 then (1 : ℕ) else 0) = 1 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hxz; exact lt_irrefl 0 hxz
  have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hxz; exact lt_irrefl 0 hxz
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hz : 0 < z := by nlinarith
      have h1 : ¬ (x * y < 0 ∨ x = 0) := by
        push Not; exact ⟨by nlinarith, hx0⟩
      have h2 : y * z < 0 ∨ y = 0 := Or.inl (by nlinarith)
      simp [h1, h2]
    · have hz : z < 0 := by nlinarith
      have h1 : x * y < 0 ∨ x = 0 := Or.inl (by nlinarith)
      have h2 : ¬ (y * z < 0 ∨ y = 0) := by
        push Not; exact ⟨by nlinarith, hy.ne⟩
      simp [h1, h2]
  · simp [hx0]
  · rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hz : 0 < z := by nlinarith
      have h1 : x * y < 0 ∨ x = 0 := Or.inl (by nlinarith)
      have h2 : ¬ (y * z < 0 ∨ y = 0) := by
        push Not; exact ⟨by nlinarith, hy.ne'⟩
      simp [h1, h2]
    · have hz : z < 0 := by nlinarith
      have h1 : ¬ (x * y < 0 ∨ x = 0) := by
        push Not; exact ⟨by nlinarith, hx0⟩
      have h2 : y * z < 0 ∨ y = 0 := Or.inl (by nlinarith)
      simp [h1, h2]

lemma mul_neg_iff_of_same_sign {a a' b b' : ℝ} (ha : 0 < a * a') (hb : 0 < b * b') :
    a * b < 0 ↔ a' * b' < 0 := by
  have hprod : 0 < (a * a') * (b * b') := mul_pos ha hb
  constructor
  · intro hab
    by_contra h
    push Not at h
    have : (a * b) * (a' * b') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hab.le h
    nlinarith
  · intro hab'
    by_contra h
    push Not at h
    have : (a * b) * (a' * b') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h hab'.le
    nlinarith

lemma V_eq_of_close {N : ℕ} {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (_ht'0 : 0 < t') (_ht'1 : t' < 1) (hN : Qr N t ≠ 0)
    (hsign : ∀ j ≤ N, Qr j t ≠ 0 → 0 < Qr j t * Qr j t') :
    V N t' = V N t := by
  have hind : ∀ m ≤ N, Qr m t ≠ 0 → V m t' = V m t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hmN hmt
      match m with
      | 0 => simp [V]
      | k + 1 =>
        by_cases hk : Qr k t ≠ 0
        · have hprev := ih k (by omega) (by omega) hk
          unfold V at hprev ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev]
          congr 1
          unfold scTerm
          have hsk := hsign k (by omega) hk
          have hsk1 := hsign (k + 1) hmN hmt
          have hk' : Qr k t' ≠ 0 := fun h => by rw [h, mul_zero] at hsk; exact lt_irrefl 0 hsk
          have hiff := mul_neg_iff_of_same_sign hsk hsk1
          simp [hk, hk', hiff]
        · push Not at hk
          match k with
          | 0 =>
            have := ur_pos ht0 ht1
            change ur t = 0 at hk
            linarith
          | r + 1 =>
            have hsturm := Qr_sturm_zero ht0 ht1 hk
            have hrne : Qr r t ≠ 0 := fun h => by
              rw [h, zero_mul] at hsturm; exact lt_irrefl 0 hsturm
            have hprev := ih r (by omega) (by omega) hrne
            have hsr := hsign r (by omega) hrne
            have hsr2 := hsign (r + 2) hmN hmt
            have hsturm' : Qr r t' * Qr (r + 2) t' < 0 :=
              (mul_neg_iff_of_same_sign hsr hsr2).mp hsturm
            have hp1 : scTerm t r + scTerm t (r + 1) = 1 :=
              scTerm_pair_one (y := Qr (r + 1) t) hsturm
            have hp2 : scTerm t' r + scTerm t' (r + 1) = 1 :=
              scTerm_pair_one (y := Qr (r + 1) t') hsturm'
            unfold V at hprev ⊢
            rw [Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, hprev]
            omega
  exact hind N (le_refl N) hN

lemma V_const_on_Icc {N : ℕ} {r0 s1 : ℝ} (hr0 : 0 < r0) (hrs : r0 ≤ s1) (hs1 : s1 < 1)
    (hQ : ∀ t ∈ Set.Icc r0 s1, Qr N t ≠ 0) :
    V N s1 = V N r0 := by
  let f : Set.Icc r0 s1 → ℕ := fun x => V N x.1
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx_oo : x.1 ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hr0 x.2.1, lt_of_le_of_lt x.2.2 hs1⟩
    have hfor : ∀ j ∈ Finset.range (N + 1),
        ∀ᶠ y : Set.Icc r0 s1 in 𝓝 x, Qr j x.1 ≠ 0 → 0 < Qr j x.1 * Qr j y.1 := by
      intro j _
      by_cases hj : Qr j x.1 = 0
      · exact Eventually.of_forall fun _ h => absurd hj h
      · have hcont : ContinuousAt (fun y : Set.Icc r0 s1 => Qr j x.1 * Qr j y.1) x := by
          have hc1 : ContinuousAt (Qr j) x.1 :=
            (continuousOn_Qr j).continuousAt (isOpen_Ioo.mem_nhds hx_oo)
          exact continuousAt_const.mul (hc1.comp continuous_subtype_val.continuousAt)
        have hpos : 0 < Qr j x.1 * Qr j x.1 := mul_self_pos.mpr hj
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy _
        exact hy
    have hall := Filter.eventually_all_finset (Finset.range (N + 1)) |>.mpr hfor
    filter_upwards [hall] with y hy
    have hy_oo : y.1 ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hr0 y.2.1, lt_of_le_of_lt y.2.2 hs1⟩
    exact V_eq_of_close hx_oo.1 hx_oo.2 hy_oo.1 hy_oo.2 (hQ x.1 x.2)
      (fun j hj => hy j (Finset.mem_range.mpr (by omega)))
  have hconn : IsPreconnected (Set.univ : Set (Set.Icc r0 s1)) := by
    have : ConnectedSpace (Set.Icc r0 s1) :=
      Subtype.connectedSpace (isConnected_Icc hrs)
    exact isPreconnected_univ
  exact hloc.apply_eq_of_isPreconnected hconn (Set.mem_univ ⟨s1, hrs, le_refl s1⟩)
    (Set.mem_univ ⟨r0, le_refl r0, hrs⟩)

lemma infinite_real_zeros_B : Set.Infinite {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Pick r0 in (0, 1) strictly above all real zeros of Br in (0, 1)
  obtain ⟨r0, hr0_pos, hr0_lt, hr0_nz⟩ :
      ∃ r0 : ℝ, 0 < r0 ∧ r0 < 1 ∧ ∀ t : ℝ, r0 ≤ t → t < 1 → Br t ≠ 0 := by
    by_cases hempty : {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0}.Nonempty
    · set F := hfin.toFinset
      have hFne : F.Nonempty := by
        obtain ⟨t, ht⟩ := hempty
        exact ⟨t, hfin.mem_toFinset.mpr ht⟩
      set m := F.max' hFne
      have hm_mem : m ∈ {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} :=
        hfin.mem_toFinset.mp (F.max'_mem hFne)
      refine ⟨(m + 1) / 2, by linarith [hm_mem.1], by linarith [hm_mem.2.1], ?_⟩
      intro t ht1 ht2 hBt
      have ht_mem : t ∈ F := hfin.mem_toFinset.mpr ⟨by linarith [hm_mem.1], ht2, hBt⟩
      have hle : t ≤ m := F.le_max' t ht_mem
      linarith [hm_mem.2.1]
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro t ht1 ht2 hBt
      have hmem : t ∈ ({t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} : Set ℝ) := ⟨by linarith, ht2, hBt⟩
      rw [hempty] at hmem
      exact hmem
  -- Stabilize V N r0 for N >= N0
  have hBr0_ne : Br r0 ≠ 0 := hr0_nz r0 (le_refl r0) hr0_lt
  have hQr0_lim : Tendsto (fun n => Qr n r0 * Br r0) atTop (𝓝 (Br r0 * Br r0)) :=
    (tendsto_Qr (by rw [abs_of_pos hr0_pos]; exact hr0_lt)).mul_const (Br r0)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (hQr0_lim.eventually (lt_mem_nhds (mul_self_pos.mpr hBr0_ne)))
  have hV_stab : ∀ N ≥ N0, V N r0 = V N0 r0 := by
    intro N hN
    unfold V
    have hsplit : ∑ j ∈ Finset.range N, scTerm r0 j =
        ∑ j ∈ Finset.range N0, scTerm r0 j +
        ∑ j ∈ Finset.range (N - N0), scTerm r0 (N0 + j) := by
      have := Finset.sum_range_add (scTerm r0) N0 (N - N0)
      rw [Nat.add_sub_of_le hN] at this
      exact this
    rw [hsplit]
    have hzero : ∑ j ∈ Finset.range (N - N0), scTerm r0 (N0 + j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      unfold scTerm
      have hj1 := hN0 (N0 + j) (by omega)
      have hj2 := hN0 (N0 + j + 1) (by omega)
      have hne1 : Qr (N0 + j) r0 ≠ 0 := fun h => by
        rw [h, zero_mul] at hj1; exact lt_irrefl 0 hj1
      have hpos_prod : 0 < Qr (N0 + j) r0 * Qr (N0 + j + 1) r0 := by
        have hsq : 0 < Br r0 * Br r0 := mul_self_pos.mpr hBr0_ne
        have hmul : 0 < (Qr (N0 + j) r0 * Br r0) * (Qr (N0 + j + 1) r0 * Br r0) := mul_pos hj1 hj2
        nlinarith
      simp [hne1, not_lt.mpr hpos_prod.le]
    omega
  -- Choose M = V N0 r0 + 1 and s1 close to 1 where Qr 0..M alternate signs
  set M := V N0 r0 + 1
  have hnear1 : ∀ n ∈ Finset.range (M + 1),
      ∀ᶠ t : ℝ in 𝓝 1, 0 < (-1 : ℝ) ^ n * qr n t := by
    intro n _
    have hcont : ContinuousAt (fun t => (-1 : ℝ) ^ n * qr n t) 1 :=
      continuousAt_const.mul (continuous_qr n).continuousAt
    have hval : (-1 : ℝ) ^ n * qr n 1 = 1 := by
      rw [qr_at_one, ← mul_pow]; norm_num
    exact hcont.eventually (by dsimp only; rw [hval]; exact lt_mem_nhds zero_lt_one)
  have hall_near1 := Filter.eventually_all_finset (Finset.range (M + 1)) |>.mpr hnear1
  rw [Metric.eventually_nhds_iff] at hall_near1
  obtain ⟨δ, hδ_pos, hδ⟩ := hall_near1
  set s1 := max ((r0 + 1) / 2) (1 - δ / 2)
  have hr0_lt_s1 : r0 < s1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs1_lt_1 : s1 < 1 := max_lt (by linarith) (by linarith)
  have hs1_pos : 0 < s1 := lt_trans hr0_pos hr0_lt_s1
  have hs1_dist : dist s1 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - δ / 2 ≤ s1 := le_max_right _ _
    linarith
  have halt_qr : ∀ n ≤ M, 0 < (-1 : ℝ) ^ n * qr n s1 :=
    fun n hn => hδ hs1_dist n (Finset.mem_range.mpr (by omega))
  have halt_Qr : ∀ n ≤ M, 0 < (-1 : ℝ) ^ n * Qr n s1 := by
    intro n hn
    match n with
    | 0 =>
      simp only [pow_zero, one_mul, Qr]
      exact ur_pos hs1_pos hs1_lt_1
    | k + 1 =>
      rw [Qr_eq_qr_div hs1_pos hs1_lt_1 k, ← mul_div_assoc]
      exact div_pos (halt_qr (k + 1) hn) (pow_pos (ur_pos hs1_pos hs1_lt_1) k)
  have hV_s1 : ∀ N ≥ M, M ≤ V N s1 := by
    intro N hN
    unfold V
    have hsub : Finset.range M ⊆ Finset.range N := Finset.range_mono hN
    calc M = ∑ _j ∈ Finset.range M, 1 := by simp
      _ = ∑ j ∈ Finset.range M, scTerm s1 j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjM : j < M := Finset.mem_range.mp hj
          have h1 := halt_Qr j (by omega)
          have h2 := halt_Qr (j + 1) (by omega)
          have hneg : Qr j s1 * Qr (j + 1) s1 < 0 := by
            have hprod : 0 < ((-1 : ℝ) ^ j * Qr j s1) * ((-1 : ℝ) ^ (j + 1) * Qr (j + 1) s1) :=
              mul_pos h1 h2
            have heq : ((-1 : ℝ) ^ j * Qr j s1) * ((-1 : ℝ) ^ (j + 1) * Qr (j + 1) s1) =
                -(Qr j s1 * Qr (j + 1) s1) := by
              have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
                rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
              calc _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) * (Qr j s1 * Qr (j + 1) s1) := by ring
                _ = -(Qr j s1 * Qr (j + 1) s1) := by rw [hpow]; ring
            linarith
          unfold scTerm
          simp [hneg]
      _ ≤ ∑ j ∈ Finset.range N, scTerm s1 j := Finset.sum_le_sum_of_subset hsub
  -- Uniform convergence of Qr to Br on [r0, s1] gives N >= max M N0 with Qr N != 0 on [r0, s1]
  have hBr_cont : ContinuousOn Br (Set.Icc r0 s1) := by
    intro t ht
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr0_pos ht.1)]
      exact lt_of_le_of_lt ht.2 hs1_lt_1
    have hBc : ContinuousAt B_fn (t : ℂ) := (analyticOnNhd_B (t : ℂ) ht_norm).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (hBc.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hcomp : IsCompact (Set.Icc r0 s1) := isCompact_Icc
  have hne_Icc : (Set.Icc r0 s1).Nonempty := ⟨r0, le_refl r0, hr0_lt_s1.le⟩
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    hcomp.exists_isMinOn hne_Icc (hBr_cont.abs)
  have hc_pos : 0 < |Br tmin| :=
    abs_pos.mpr (hr0_nz tmin htmin_mem.1 (lt_of_le_of_lt htmin_mem.2 hs1_lt_1))
  have hunif_B : TendstoUniformlyOn (fun N s => Q (N + 1) s) B_fn atTop {s : ℂ | ‖s‖ ≤ s1} := by
    apply tendstoUniformlyOn_normSeq hs1_pos.le hs1_lt_1 (by norm_num : (0 : ℝ) ≤ 4)
    intro s hs
    constructor
    · unfold u; rw [norm_pow]
      have h1 : ‖(1 : ℂ) - s ^ 2‖ ≤ 2 := by
        calc ‖(1 : ℂ) - s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 2 := by nlinarith [norm_nonneg s]
      nlinarith [norm_nonneg (1 - s ^ 2)]
    · unfold d; simp only [ite_true]
      calc ‖1 - s ^ 2 - s‖ ≤ ‖1 - s ^ 2‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖s ^ 2‖) + ‖s‖ := by gcongr; exact norm_sub_le _ _
        _ = 1 + ‖s‖ ^ 2 + ‖s‖ := by rw [norm_one, norm_pow]
        _ ≤ 4 := by nlinarith [norm_nonneg s]
  rw [Metric.tendstoUniformlyOn_iff] at hunif_B
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hunif_B (|Br tmin| / 2) (by positivity))
  set N := max (max M N0) (N1 + 1)
  have hQrN_ne : ∀ t ∈ Set.Icc r0 s1, Qr N t ≠ 0 := by
    intro t ht
    have ht_norm : ‖(t : ℂ)‖ ≤ s1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr0_pos ht.1)]
      exact ht.2
    have hdist := hN1 (N - 1) (by omega) (t : ℂ) ht_norm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hdist
    have hre_dist : |Br t - Qr N t| < |Br tmin| / 2 := by
      calc |Br t - Qr N t| = |(B_fn (t : ℂ) - Q N (t : ℂ)).re| := by
            rw [Complex.sub_re, Q_ofReal, Complex.ofReal_re]; rfl
        _ ≤ ‖B_fn (t : ℂ) - Q N (t : ℂ)‖ := Complex.abs_re_le_norm _
        _ = dist (B_fn (t : ℂ)) (Q N (t : ℂ)) := (dist_eq_norm _ _).symm
        _ < |Br tmin| / 2 := hdist
    have hmin_t : |Br tmin| ≤ |Br t| := htmin_le ht
    intro h0
    rw [h0, sub_zero] at hre_dist
    linarith
  have heq := V_const_on_Icc hr0_pos hr0_lt_s1.le hs1_lt_1 hQrN_ne
  have h1 := hV_stab N (by omega)
  have h2 := hV_s1 N (by omega)
  omega

lemma infinite_poles : Set.Infinite {s : ℂ | ‖s‖ < 1 ∧ B_fn s = 0 ∧ A_fn s ≠ 0} := by
  have hinj : Set.InjOn (fun t : ℝ => (t : ℂ)) {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} :=
    Complex.ofReal_injective.injOn
  have hinf := infinite_real_zeros_B.image hinj
  refine hinf.mono ?_
  rintro s ⟨t, ⟨ht0, ht1, hBt⟩, rfl⟩
  have hnorm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hB0 : B_fn (t : ℂ) = 0 := by
    rw [B_ofReal_eq (by rw [abs_of_pos ht0]; exact ht1), hBt, Complex.ofReal_zero]
  exact ⟨hnorm, hB0, A_ne_zero_of_B_eq_zero hnorm hB0⟩

end OMA_A399659_H2

private theorem proof_H2 : OMA.R_oeis_a399659_R1.H2 := by
  refine ⟨OMA_A399659_H2.A_fn, OMA_A399659_H2.B_fn,
    OMA_A399659_H2.analyticOnNhd_A,
    OMA_A399659_H2.analyticOnNhd_B,
    OMA_A399659_H2.B_zero_ne_zero,
    OMA_A399659_H2.eventually_tendsto_C,
    OMA_A399659_H2.infinite_poles⟩

end

section
-- Step oeis-a399659.R1.H3: hypothesis H3 of reduction oeis-a399659.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a399659_R1_H3

open Filter Topology Complex Polynomial
open scoped BigOperators

private noncomputable def phi (s : ℂ) : ℂ := s / (1 + s ^ 2)

private noncomputable def wfun (s : ℂ) : ℂ := s * (1 + s ^ 2) / (1 - s ^ 2)

private noncomputable def Theta (g : ℂ → ℂ) (s : ℂ) : ℂ := wfun s * deriv g s

private lemma one_add_sq_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ^ 2 ≠ 0 := by
  intro h
  have h1 : s ^ 2 = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖s ^ 2‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at h2
  have h3 : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  linarith

private lemma one_sub_sq_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : 1 - s ^ 2 ≠ 0 := by
  intro h
  have h1 : s ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖s ^ 2‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at h2
  have h3 : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  linarith

private lemma analyticOnNhd_phi : AnalyticOnNhd ℂ phi {s : ℂ | ‖s‖ < 1} := by
  intro s hs
  have h1 : AnalyticAt ℂ (fun x : ℂ => x) s := analyticAt_id
  have h2 : AnalyticAt ℂ (fun x : ℂ => (1 : ℂ) + x ^ 2) s :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact h1.div h2 (one_add_sq_ne_zero hs)

private lemma analyticOnNhd_wfun : AnalyticOnNhd ℂ wfun {s : ℂ | ‖s‖ < 1} := by
  intro s hs
  have h1 : AnalyticAt ℂ (fun x : ℂ => x * (1 + x ^ 2)) s :=
    analyticAt_id.mul (analyticAt_const.add (analyticAt_id.pow 2))
  have h2 : AnalyticAt ℂ (fun x : ℂ => (1 : ℂ) - x ^ 2) s :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  exact h1.div h2 (one_sub_sq_ne_zero hs)

private lemma hasDerivAt_phi {s : ℂ} (hs : ‖s‖ < 1) :
    HasDerivAt phi ((1 - s ^ 2) / (1 + s ^ 2) ^ 2) s := by
  have hnum : HasDerivAt (fun x : ℂ => x) 1 s := hasDerivAt_id s
  have hden : HasDerivAt (fun x : ℂ => (1 : ℂ) + x ^ 2) (2 * s) s := by
    have hp : HasDerivAt (fun x : ℂ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    exact hp.const_add (1 : ℂ)
  have hd : HasDerivAt (fun x : ℂ => x / (1 + x ^ 2))
      ((1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) s :=
    hnum.fun_div hden (one_add_sq_ne_zero hs)
  have hderiv : ((1 : ℂ) * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2 =
      (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by ring
  rw [hderiv] at hd
  exact hd

private lemma analyticOnNhd_poly_eval (p : Polynomial ℂ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z => p.eval z) U := by
  intro z _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x => (p + q).eval x) = (fun x => p.eval x + q.eval x) := by
      funext x; exact Polynomial.eval_add
    rw [heq]; exact hp.add hq
  | monomial n a =>
    have heq : (fun x => (Polynomial.monomial n a).eval x) = (fun x => a * x ^ n) := by
      funext x; exact Polynomial.eval_monomial
    rw [heq]; exact analyticAt_const.mul (analyticAt_id.pow n)

private lemma summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) := by
  simpa [Real.norm_of_nonneg hr0] using
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr0])

private lemma summable_series_term {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (_hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    Summable (fun n : ℕ => (n : ℂ) ^ k * (b n : ℂ) * z ^ n) := by
  have hq0 : 0 ≤ ‖z‖ / z₀ := div_nonneg (norm_nonneg z) hz₀.le
  have hq1 : ‖z‖ / z₀ < 1 := (div_lt_one hz₀).mpr hz
  have hdom : Summable (fun n : ℕ => M * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n)) :=
    (summable_pow_mul_geom hq0 hq1 k).mul_left M
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  have hdiv : ‖z‖ ^ n = z₀ ^ n * (‖z‖ / z₀) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hz₀.ne')]
  rw [hdiv]
  have h1 : (n : ℝ) ^ k * (b n : ℝ) * (z₀ ^ n * (‖z‖ / z₀) ^ n) =
      ((b n : ℝ) * z₀ ^ n) * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n) := by ring
  rw [h1]
  have hnn : 0 ≤ (n : ℝ) ^ k * (‖z‖ / z₀) ^ n := by positivity
  calc ((b n : ℝ) * z₀ ^ n) * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n)
      ≤ M * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n) := mul_le_mul_of_nonneg_right (hb n) hnn

private lemma hasDerivAt_F {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    HasDerivAt (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
      (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * ((n : ℂ) * z ^ (n - 1))) z := by
  let r : ℝ := (‖z‖ + z₀) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < z₀ := by dsimp [r]; linarith
  have hz_lt_r : ‖z‖ < r := by dsimp [r]; linarith
  have hq0 : 0 ≤ r / z₀ := div_nonneg hr_pos.le hz₀.le
  have hq1 : r / z₀ < 1 := (div_lt_one hz₀).mpr hr_lt
  let u : ℕ → ℝ := fun n => (M / r) * ((n : ℝ) ^ (k + 1) * (r / z₀) ^ n)
  have hu : Summable u := (summable_pow_mul_geom hq0 hq1 (k + 1)).mul_left (M / r)
  have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) r) := (convex_ball (0 : ℂ) r).isPreconnected
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have hzmem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz_lt_r
  have hsum0 : Summable (fun n : ℕ => (n : ℂ) ^ k * (b n : ℂ) * (0 : ℂ) ^ n) :=
    summable_series_term hz₀ hM hb k (by simpa using hz₀)
  refine @hasDerivAt_tsum_of_isPreconnected ℕ ℂ ℂ _ _ _ _ u _
    (fun n x => (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
    (fun n x => (n : ℂ) ^ k * (b n : ℂ) * ((n : ℂ) * x ^ (n - 1)))
    (Metric.ball (0 : ℂ) r) 0 z hu hopen hconn ?_ ?_ h0mem hsum0 hzmem
  · intro n y _
    exact (hasDerivAt_pow n y).const_mul ((n : ℂ) ^ k * (b n : ℂ))
  · intro n y hy
    have hyr : ‖y‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    cases n with
    | zero =>
      have hu0 : 0 ≤ u 0 := by dsimp [u]; positivity
      simp [hu0]
    | succ m =>
      have hy_pow : ‖y‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg y) hyr m
      have hdiv : r ^ m = z₀ ^ (m + 1) * (r / z₀) ^ (m + 1) / r := by
        have h1 : z₀ ^ (m + 1) * (r / z₀) ^ (m + 1) = r ^ (m + 1) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (m + 1) hz₀.ne')]
        rw [h1, pow_succ, mul_div_cancel_right₀ _ hr_pos.ne']
      have hfac_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep1 : ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m) ≤
          ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
        have hmul := mul_le_mul_of_nonneg_left hy_pow hfac_nn
        linarith
      calc ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m)
          ≤ ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * r ^ m) := hstep1
        _ = ((b (m + 1) : ℝ) * z₀ ^ (m + 1)) *
              (((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1)) / r := by
            rw [hdiv, pow_succ]; ring
        _ ≤ M * (((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1)) / r := by
            have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1) := by positivity
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb (m + 1)) hnn) hr_pos.le
        _ = u (m + 1) := by dsimp [u]; ring

private lemma z_mul_deriv_F {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    z * deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) z =
      ∑' n : ℕ, (n : ℂ) ^ (k + 1) * (b n : ℂ) * z ^ n := by
  rw [(hasDerivAt_F hz₀ hM hb k hz).deriv, ← tsum_mul_left]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, pow_succ]
    ring

private lemma theta_iter_comp_phi {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) :
    ∀ k : ℕ, ∀ᶠ s : ℂ in 𝓝 0,
      (Theta^[k] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) s =
        ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n := by
  intro k
  induction k with
  | zero =>
    filter_upwards with s
    simp
  | succ k ih =>
    have hphi_cont : ContinuousAt phi 0 :=
      (analyticOnNhd_phi 0 (by simp)).continuousAt
    have hphi0 : phi 0 = 0 := by simp [phi]
    have hball : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 ∧ ‖phi s‖ < z₀ := by
      have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 :=
        Metric.ball_mem_nhds 0 one_pos |> Filter.mem_of_superset <| fun s hs => by
          simpa [Metric.mem_ball, dist_zero_right] using hs
      have h2 : ∀ᶠ s : ℂ in 𝓝 0, ‖phi s‖ < z₀ := by
        have hm : Metric.ball (0 : ℂ) z₀ ∈ 𝓝 (phi 0) := by
          rw [hphi0]; exact Metric.ball_mem_nhds 0 hz₀
        exact hphi_cont.preimage_mem_nhds hm |> Filter.mem_of_superset <| fun s hs => by
          simpa [Metric.mem_ball, dist_zero_right] using hs
      exact h1.and h2
    have hderiv_eq : ∀ᶠ s : ℂ in 𝓝 0,
        deriv (Theta^[k] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) s =
          deriv (fun t => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi t) ^ n) s :=
      (Filter.EventuallyEq.eventuallyEq_nhds ih).mono fun s hs => hs.deriv_eq
    filter_upwards [hball, hderiv_eq] with s ⟨hs1, hphis⟩ hdeq
    rw [Function.iterate_succ_apply', Theta, hdeq]
    have hFk : HasDerivAt (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
        (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s)) (phi s) :=
      (hasDerivAt_F hz₀ hM hb k hphis).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi t) ^ n)
        (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) *
          ((1 - s ^ 2) / (1 + s ^ 2) ^ 2)) s :=
      HasDerivAt.comp s hFk (hasDerivAt_phi hs1)
    rw [hcomp.deriv]
    have hw : wfun s * ((1 - s ^ 2) / (1 + s ^ 2) ^ 2) = phi s := by
      dsimp [wfun, phi]
      field_simp [one_add_sq_ne_zero hs1, one_sub_sq_ne_zero hs1]
    calc wfun s * (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) *
            ((1 - s ^ 2) / (1 + s ^ 2) ^ 2))
        = (wfun s * ((1 - s ^ 2) / (1 + s ^ 2) ^ 2)) *
            deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) := by ring
      _ = phi s * deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) := by
            rw [hw]
      _ = ∑' n : ℕ, (n : ℂ) ^ (k + 1) * (b n : ℂ) * (phi s) ^ n :=
            z_mul_deriv_F hz₀ hM hb k hphis

private noncomputable def hnum (A B : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => A s
  | k + 1, s => wfun s * (deriv (hnum A B k) s * B s - ((k + 1 : ℕ) : ℂ) * hnum A B k s * deriv B s)

private lemma analyticOnNhd_hnum {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1}) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (hnum A B k) {s : ℂ | ‖s‖ < 1} := by
  intro k
  induction k with
  | zero => exact hA
  | succ k ih =>
    intro s hs
    have hw := analyticOnNhd_wfun s hs
    have hh := ih s hs
    have hdh := ih.deriv s hs
    have hb := hB s hs
    have hdb := hB.deriv s hs
    exact hw.mul ((hdh.mul hb).sub ((analyticAt_const.mul hh).mul hdb))

private lemma theta_iter_div {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1}) :
    ∀ k : ℕ, ∀ s : ℂ, ‖s‖ < 1 → B s ≠ 0 →
      (Theta^[k] (fun t => A t / B t)) s = hnum A B k s / (B s) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    simp [hnum]
  | succ k ih =>
    intro s hs hBs
    have hBcont : ContinuousAt B s := (hB s hs).continuousAt
    have hopen : IsOpen {t : ℂ | ‖t‖ < 1} := by
      simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    have hev : (Theta^[k] (fun u => A u / B u)) =ᶠ[𝓝 s] (fun t => hnum A B k t / (B t) ^ (k + 1)) := by
      have h1 : ∀ᶠ t in 𝓝 s, ‖t‖ < 1 := hopen.mem_nhds hs
      have h2 : ∀ᶠ t in 𝓝 s, B t ≠ 0 := hBcont.eventually_ne hBs
      filter_upwards [h1, h2] with t ht1 ht2
      exact ih t ht1 ht2
    rw [Function.iterate_succ_apply', Theta, hev.deriv_eq]
    have hdh : HasDerivAt (hnum A B k) (deriv (hnum A B k) s) s :=
      (analyticOnNhd_hnum hA hB k s hs).differentiableAt.hasDerivAt
    have hdB : HasDerivAt B (deriv B s) s := (hB s hs).differentiableAt.hasDerivAt
    have hdBpow : HasDerivAt (fun t => (B t) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (B s) ^ k * deriv B s) s := by
      simpa only [Nat.add_sub_cancel] using hdB.fun_pow (k + 1)
    have hdiv := hdh.fun_div hdBpow (pow_ne_zero (k + 1) hBs)
    rw [hdiv.deriv]
    simp only [hnum]
    field_simp [hBs]
    ring

private lemma hasDerivAt_sub_pow_mul (s₀ : ℂ) {f : ℂ → ℂ} (a : ℕ)
    (s : ℂ) (hfs : DifferentiableAt ℂ f s) :
    HasDerivAt (fun t => (t - s₀) ^ a * f t)
      ((a : ℂ) * (s - s₀) ^ (a - 1) * f s + (s - s₀) ^ a * deriv f s) s := by
  have h1 : HasDerivAt (fun t => (t - s₀) ^ a) ((a : ℂ) * (s - s₀) ^ (a - 1)) s := by
    have hsub : HasDerivAt (fun t : ℂ => t - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
    simpa only [mul_one] using hsub.fun_pow a
  exact h1.fun_mul hfs.hasDerivAt

private lemma pow_mul_nat_sub_one (x : ℂ) (a m : ℕ) (hm : 1 ≤ m) :
    x ^ m * ((a : ℂ) * x ^ (a - 1)) = (a : ℂ) * x ^ (a + m - 1) := by
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.add_sub_cancel]
    have h1 : a' + 1 + m - 1 = m + a' := by omega
    rw [h1, pow_add]
    ring

private lemma hnum_factor_at_pole {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (_hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1})
    {s₀ : ℂ} (hs₀ : ‖s₀‖ < 1) (hs₀_ne : s₀ ≠ 0) (hAs₀ : A s₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u s₀) (hus₀ : u s₀ ≠ 0)
    (hBfac : ∀ᶠ s in 𝓝 s₀, B s = (s - s₀) ^ m * u s) :
    ∀ k : ℕ, ∃ v : ℂ → ℂ, AnalyticAt ℂ v s₀ ∧ v s₀ ≠ 0 ∧
      ∀ᶠ s in 𝓝 s₀, hnum A B k s = (s - s₀) ^ (k * (m - 1)) * v s := by
  have hw0 : wfun s₀ ≠ 0 := by
    dsimp [wfun]
    exact div_ne_zero (mul_ne_zero hs₀_ne (one_add_sq_ne_zero hs₀)) (one_sub_sq_ne_zero hs₀)
  intro k
  induction k with
  | zero =>
    refine ⟨A, hA s₀ hs₀, hAs₀, ?_⟩
    filter_upwards with s
    simp [hnum]
  | succ k ih =>
    obtain ⟨v, hv, hvs₀, hvfac⟩ := ih
    set coeff : ℂ := ((k * (m - 1) : ℕ) : ℂ) - (((k + 1) * m : ℕ) : ℂ)
    set v' : ℂ → ℂ := fun s =>
      wfun s * (coeff * v s * u s +
        (s - s₀) * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s))
    refine ⟨v', ?_, ?_, ?_⟩
    · have hw := analyticOnNhd_wfun s₀ hs₀
      have hdv := hv.deriv
      have hdu := hu.deriv
      exact hw.mul ((analyticAt_const.mul hv |>.mul hu).add
        ((analyticAt_id.sub analyticAt_const).mul
          ((hdv.mul hu).sub ((analyticAt_const.mul hv).mul hdu))))
    · have hcoeff : coeff ≠ 0 := by
        dsimp [coeff]
        have hkm : (k + 1) * m = k * (m - 1) + (k + m) := by
          have : k * (m - 1) + k = k * m := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ]
          linarith
        rw [hkm]
        push_cast
        have hpos : (k + m : ℕ) ≠ 0 := by omega
        have hne : ((k : ℂ) + (m : ℂ)) ≠ 0 := by
          exact_mod_cast hpos
        intro h
        apply hne
        linear_combination -h
      dsimp [v']
      simp only [sub_self, zero_mul, add_zero]
      exact mul_ne_zero hw0 (mul_ne_zero (mul_ne_zero hcoeff hvs₀) hus₀)
    · have hB_ev := Filter.EventuallyEq.eventuallyEq_nhds hBfac
      have hv_ev := Filter.EventuallyEq.eventuallyEq_nhds hvfac
      have hu_an : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ u s := hu.eventually_analyticAt
      have hv_an : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ v s := hv.eventually_analyticAt
      filter_upwards [hBfac, hvfac, hB_ev, hv_ev, hu_an, hv_an] with s hBs hvs hB_nhds hv_nhds hus hvs_an
      simp only [hnum]
      rw [hv_nhds.deriv_eq, hB_nhds.deriv_eq, hBs, hvs]
      have hd1 := (hasDerivAt_sub_pow_mul s₀ (k * (m - 1)) s hvs_an.differentiableAt).deriv
      have hd2 := (hasDerivAt_sub_pow_mul s₀ m s hus.differentiableAt).deriv
      rw [hd1, hd2]
      set x : ℂ := s - s₀
      have hpow1 : x ^ m * ((k * (m - 1) : ℕ) * x ^ (k * (m - 1) - 1)) =
          ((k * (m - 1) : ℕ) : ℂ) * x ^ ((k + 1) * (m - 1)) := by
        have h := pow_mul_nat_sub_one x (k * (m - 1)) m hm
        have hexp : k * (m - 1) + m - 1 = (k + 1) * (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        rwa [hexp] at h
      have hpow2 : x ^ (k * (m - 1)) * ((m : ℂ) * x ^ (m - 1)) =
          (m : ℂ) * x ^ ((k + 1) * (m - 1)) := by
        have hexp : k * (m - 1) + (m - 1) = (k + 1) * (m - 1) := by ring
        rw [← hexp, pow_add]; ring
      have hpow3 : x ^ (k * (m - 1)) * x ^ m = x ^ ((k + 1) * (m - 1)) * x := by
        have hexp : k * (m - 1) + m = (k + 1) * (m - 1) + 1 := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        rw [← pow_add, hexp, pow_succ]
      dsimp [v', coeff]
      have hLHS :
          (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1) * v s + x ^ (k * (m - 1)) * deriv v s) *
            (x ^ m * u s) -
          ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * v s) *
            ((m : ℂ) * x ^ (m - 1) * u s + x ^ m * deriv u s) =
          x ^ ((k + 1) * (m - 1)) *
            ((((k * (m - 1) : ℕ) : ℂ) - (((k + 1) * m : ℕ) : ℂ)) * v s * u s +
              x * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s)) := by
        have hcast : (((k + 1) * m : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (m : ℂ) := by push_cast; ring
        rw [hcast]
        calc (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1) * v s + x ^ (k * (m - 1)) * deriv v s) *
              (x ^ m * u s) -
            ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * v s) *
              ((m : ℂ) * x ^ (m - 1) * u s + x ^ m * deriv u s)
            = (x ^ m * (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1))) * (v s * u s) +
              (x ^ (k * (m - 1)) * x ^ m) * (deriv v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * ((m : ℂ) * x ^ (m - 1))) * (v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * x ^ m) * (v s * deriv u s) := by ring
          _ = (((k * (m - 1) : ℕ) : ℂ) * x ^ ((k + 1) * (m - 1))) * (v s * u s) +
              (x ^ ((k + 1) * (m - 1)) * x) * (deriv v s * u s) -
              ((k + 1 : ℕ) : ℂ) * ((m : ℂ) * x ^ ((k + 1) * (m - 1))) * (v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ ((k + 1) * (m - 1)) * x) * (v s * deriv u s) := by
                rw [hpow1, hpow2, hpow3]
          _ = x ^ ((k + 1) * (m - 1)) *
              ((((k * (m - 1) : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) * (m : ℂ)) * v s * u s +
                x * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s)) := by ring
      rw [hLHS]
      ring

private lemma finite_preimage_phi (z : ℂ) :
    Set.Finite {s : ℂ | ‖s‖ < 1 ∧ phi s = z} := by
  let q : Polynomial ℂ := Polynomial.C z * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C z
  have hq : q ≠ 0 := by
    intro h
    have hc := congrArg (fun p => p.coeff 1) h
    simp [q, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
  refine (q.roots.toFinset.finite_toSet).subset fun s hs => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have h1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne_zero hs.1
  have h2 : s = z * (1 + s ^ 2) := (div_eq_iff h1).mp hs.2
  simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  linear_combination -h2

end OMA.P_oeis_a399659_R1_H3

open OMA.P_oeis_a399659_R1_H3 Filter Topology Complex Polynomial
open scoped BigOperators

private theorem proof_H3 : OMA.R_oeis_a399659_R1.H3 := by
  intro b d P hPne hrec A B hA hB hB0 hsum_ev
  -- Step 1: Extract a positive radius z₀ > 0 and bound (b n) * z₀^n ≤ M
  have hrad : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ s : ℂ, ‖s‖ < δ → HasSum (fun n : ℕ => (b n : ℂ) * (phi s) ^ n) (A s / B s) := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hsum_ev
    refine ⟨min δ (1 / 2), lt_min hδ0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    intro s hs
    exact hδ (by simpa [dist_zero_right] using hs.trans_le (min_le_left _ _))
  obtain ⟨δ, hδ0, hδ1, hhas⟩ := hrad
  set s₁ : ℝ := δ / 2
  have hs₁_pos : 0 < s₁ := half_pos hδ0
  have hs₁_lt : s₁ < δ := half_lt_self hδ0
  have hs₁_norm : ‖(s₁ : ℂ)‖ < δ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le]
  set z₀ : ℝ := s₁ / (1 + s₁ ^ 2)
  have hz₀_pos : 0 < z₀ := div_pos hs₁_pos (by positivity)
  have hphi_s₁ : phi (s₁ : ℂ) = (z₀ : ℂ) := by
    dsimp [phi, z₀]; push_cast; rfl
  have hsumm_z₀ : Summable (fun n : ℕ => (b n : ℂ) * (z₀ : ℂ) ^ n) := by
    have h := (hhas (s₁ : ℂ) hs₁_norm).summable
    rwa [hphi_s₁] at h
  have htend0 : Tendsto (fun n : ℕ => ‖(b n : ℂ) * (z₀ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsumm_z₀.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) 1 one_pos
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (b n : ℝ) * z₀ ^ n ≤ M := by
    refine ⟨1 + ∑ n ∈ Finset.range N₀, (b n : ℝ) * z₀ ^ n, by positivity, fun n => ?_⟩
    by_cases hn : n < N₀
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      have hle : (b n : ℝ) * z₀ ^ n ≤ ∑ k ∈ Finset.range N₀, (b k : ℝ) * z₀ ^ k :=
        Finset.single_le_sum (f := fun k => (b k : ℝ) * z₀ ^ k) (fun k _ => by positivity) hmem
      linarith
    · have h1 := hN₀ n (le_of_not_gt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, (b k : ℝ) * z₀ ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
  obtain ⟨M, hM0, hbM⟩ := hM_ex
  -- Step 2: Shift polynomials P i to Q i so P_i(n) = Q_i(n + i)
  let Q : Fin (d + 1) → Polynomial ℤ :=
    fun i => (P i).comp (Polynomial.X - Polynomial.C (i.val : ℤ))
  have hQeval : ∀ (i : Fin (d + 1)) (n : ℕ),
      (Q i).eval (((n + i.val : ℕ) : ℤ)) = (P i).eval (n : ℤ) := by
    intro i n
    simp [Q, Polynomial.eval_comp]
  have hQne : ∃ i : Fin (d + 1), Q i ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hPne
    refine ⟨i₀, fun h => hi₀ ?_⟩
    have hcomp : (Q i₀).comp (Polynomial.X + Polynomial.C (i₀.val : ℤ)) = P i₀ := by
      dsimp [Q]
      rw [Polynomial.comp_assoc]
      have hsub : (Polynomial.X - Polynomial.C (i₀.val : ℤ)).comp
          (Polynomial.X + Polynomial.C (i₀.val : ℤ)) = Polynomial.X := by
        simp [Polynomial.sub_comp, Polynomial.X_comp]
      rw [hsub, Polynomial.comp_X]
    rw [← hcomp, h, Polynomial.zero_comp]
  let m : ℕ := Finset.univ.sup (fun i : Fin (d + 1) => (Q i).natDegree)
  let Ac : ℕ → Polynomial ℂ := fun k =>
    ∑ i : Fin (d + 1), Polynomial.C (((Q i).coeff k : ℤ) : ℂ) * Polynomial.X ^ (d - i.val)
  have hAc_coeff : ∀ (k : ℕ) (i : Fin (d + 1)),
      (Ac k).coeff (d - i.val) = (((Q i).coeff k : ℤ) : ℂ) := by
    intro k i
    dsimp [Ac]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hji
      have hne : d - i.val ≠ d - j.val := by
        intro heq
        apply hji
        apply Fin.ext
        omega
      simp [Polynomial.coeff_X_pow, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSnz : ((Finset.range (m + 1)).filter (fun k => Ac k ≠ 0)).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hQne
    refine ⟨(Q i₀).natDegree, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_range.mpr
      have hle : (Q i₀).natDegree ≤ m := Finset.le_sup (f := fun i : Fin (d + 1) => (Q i).natDegree) (Finset.mem_univ i₀)
      omega
    · intro h0
      have hc := hAc_coeff (Q i₀).natDegree i₀
      rw [h0, Polynomial.coeff_zero] at hc
      have hlc : (Q i₀).coeff (Q i₀).natDegree = 0 := Int.cast_eq_zero.mp hc.symm
      exact Polynomial.leadingCoeff_ne_zero.mpr hi₀ hlc
  set r : ℕ := ((Finset.range (m + 1)).filter (fun k => Ac k ≠ 0)).max' hSnz
  have hr_mem : r ∈ (Finset.range (m + 1)).filter (fun k => Ac k ≠ 0) := Finset.max'_mem _ hSnz
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hAr_ne : Ac r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hAc_gt : ∀ k : ℕ, r < k → k ≤ m → Ac k = 0 := by
    intro k hkr hkm
    by_contra hne
    have hmem : k ∈ (Finset.range (m + 1)).filter (fun j => Ac j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hne⟩
    have hle := Finset.le_max' _ _ hmem
    omega
  let Rpoly : Polynomial ℂ :=
    ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (((Q i).coeff k : ℤ) : ℂ) * Polynomial.X ^ (d - i.val) *
        (∑ N ∈ Finset.range i.val, Polynomial.C ((N : ℂ) ^ k * (b N : ℂ)) * Polynomial.X ^ N)
  -- Step 3: Derive the ODE on Metric.ball 0 z₀
  have hODE_z : ∀ z : ℂ, ‖z‖ < z₀ →
      ∑ k ∈ Finset.range (r + 1), (Ac k).eval z * (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * z ^ n) =
        Rpoly.eval z := by
    intro z hz
    -- First show the sum over range (m + 1) equals Rpoly.eval z
    have hODE_m : ∑ k ∈ Finset.range (m + 1),
        (Ac k).eval z * (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * z ^ n) = Rpoly.eval z := by
      -- For each i and k, relate tail sum to full sum minus prefix
      have htail : ∀ (i : Fin (d + 1)) (k : ℕ),
          ∑' n : ℕ, ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d) =
            z ^ (d - i.val) * ((∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
        intro i k
        have hsum_full := summable_series_term hz₀_pos hM0 hbM k hz
        have hsplit := hsum_full.sum_add_tsum_nat_add i.val
        have hdiff : ∑' n : ℕ, ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val) =
            (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N := by
          linear_combination hsplit
        rw [← hdiff, ← tsum_mul_left]
        congr 1
        funext n
        have hexp : (d - i.val) + (n + i.val) = n + d := by omega
        calc ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)
            = ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * (z ^ (d - i.val) * z ^ (n + i.val)) := by
              rw [← pow_add, hexp]
          _ = z ^ (d - i.val) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val)) := by
              ring
      -- For each i and k, the shifted series is summable
      have hsumm_ik : ∀ (i : Fin (d + 1)) (k : ℕ),
          Summable (fun n : ℕ => (((Q i).coeff k : ℤ) : ℂ) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d))) := by
        intro i k
        have hs1 : Summable (fun n : ℕ => ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val)) :=
          (summable_series_term hz₀_pos hM0 hbM k hz).comp_injective (add_left_injective i.val)
        have hs2 : Summable (fun n : ℕ => (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val))) :=
          hs1.mul_left _
        refine hs2.congr fun n => ?_
        have hexp : (d - i.val) + (n + i.val) = n + d := by omega
        calc (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val))
            = (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) *
                (z ^ (d - i.val) * z ^ (n + i.val))) := by ring
          _ = (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) := by
                rw [← pow_add, hexp]
      -- The double finite sum over i, k of the n-th term is 0 for every n
      have hterm0 : ∀ n : ℕ,
          ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
            (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) = 0 := by
        intro n
        have hrec_n : (∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ)) = 0 := by
          have h0 : (∑ i : Fin (d + 1), (P i).eval (n : ℤ) * (b (n + i.val) : ℤ)) = 0 := hrec n
          exact_mod_cast h0
        have hstep : ∀ i : Fin (d + 1),
            ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) =
            (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ) * z ^ (n + d) := by
          intro i
          have hdeg : (Q i).natDegree < m + 1 :=
            Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin (d + 1) => (Q j).natDegree) (Finset.mem_univ i))
          have hqe : (Q i).eval ((n + i.val : ℕ) : ℤ) =
              ∑ k ∈ Finset.range (m + 1), (Q i).coeff k * (((n + i.val : ℕ) : ℤ) ^ k) := by
            rw [Polynomial.eval_eq_sum_range' hdeg]
          have hqeC : (((P i).eval (n : ℤ) : ℤ) : ℂ) =
              ∑ k ∈ Finset.range (m + 1), (((Q i).coeff k : ℤ) : ℂ) * ((n + i.val : ℕ) : ℂ) ^ k := by
            rw [← hQeval i n, hqe]
            push_cast
            rfl
          rw [hqeC, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        calc ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d))
            = ∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ) * z ^ (n + d) := by
              refine Finset.sum_congr rfl fun i _ => hstep i
          _ = (∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ)) * z ^ (n + d) := by
              rw [Finset.sum_mul]
          _ = 0 := by rw [hrec_n, zero_mul]
      -- Swap finite sums and tsum
      have hbig0 : ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
          ∑' n : ℕ, (((Q i).coeff k : ℤ) : ℂ) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) = 0 := by
        have h1 : ∀ i : Fin (d + 1),
            ∑ k ∈ Finset.range (m + 1), ∑' n : ℕ, (((Q i).coeff k : ℤ) : ℂ) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) =
            ∑' n : ℕ, ∑ k ∈ Finset.range (m + 1), (((Q i).coeff k : ℤ) : ℂ) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) := fun i =>
          (Summable.tsum_finsetSum fun k _ => hsumm_ik i k).symm
        simp_rw [h1]
        rw [← Summable.tsum_finsetSum (fun i _ => summable_sum fun k _ => hsumm_ik i k)]
        simp_rw [hterm0]
        exact tsum_zero
      -- Expand hbig0 using htail
      have hbig_eq : ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
          (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
            ((∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) = 0 := by
        rw [← hbig0]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [tsum_mul_left, htail i k]
        ring
      -- Separate the two parts
      have hsep :
          (∑ k ∈ Finset.range (m + 1), (Ac k).eval z * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N)) -
          Rpoly.eval z = 0 := by
        rw [← hbig_eq]
        have hLHS : ∑ k ∈ Finset.range (m + 1), (Ac k).eval z * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) =
            ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Ac, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        have hRHS : Rpoly.eval z =
            ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
                (∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
          simp only [Rpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      exact sub_eq_zero.mp hsep
    rw [← hODE_m]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le)) ?_
    intro k hkm hkr
    have hgt : r < k := by
      simp only [Finset.mem_range] at hkr
      omega
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm)
    rw [hAc_gt k hgt hle, Polynomial.eval_zero, zero_mul]
  -- Step 4: Transfer ODE to A / B near 0, clear denominators, extend to all of D = {‖s‖ < 1}
  set D : Set ℂ := {s : ℂ | ‖s‖ < 1}
  have hglobal : ∀ s ∈ D,
      ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s =
        Rpoly.eval (phi s) * (B s) ^ (r + 1) := by
    have hLHS_an : AnalyticOnNhd ℂ
        (fun s => ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) D := by
      intro s hs
      refine Finset.analyticAt_fun_sum (Finset.range (r + 1)) fun k _ => ?_
      have h1 : AnalyticAt ℂ (fun t => (Ac k).eval (phi t)) s :=
        (analyticOnNhd_poly_eval (Ac k) Set.univ (phi s) trivial).comp (analyticOnNhd_phi s hs)
      have h2 : AnalyticAt ℂ (fun t => (B t) ^ (r - k)) s := (hB s hs).pow (r - k)
      have h3 : AnalyticAt ℂ (hnum A B k) s := analyticOnNhd_hnum hA hB k s hs
      exact (h1.mul h2).mul h3
    have hRHS_an : AnalyticOnNhd ℂ (fun s => Rpoly.eval (phi s) * (B s) ^ (r + 1)) D := by
      intro s hs
      have h1 : AnalyticAt ℂ (fun t => Rpoly.eval (phi t)) s :=
        (analyticOnNhd_poly_eval Rpoly Set.univ (phi s) trivial).comp (analyticOnNhd_phi s hs)
      exact h1.mul ((hB s hs).pow (r + 1))
    have hD_preconn : IsPreconnected D := by
      have heq : D = Metric.ball (0 : ℂ) 1 := by
        ext s; simp [D, Metric.mem_ball, dist_zero_right]
      rw [heq]; exact (convex_ball (0 : ℂ) 1).isPreconnected
    have h0D : (0 : ℂ) ∈ D := by simp [D]
    -- Show equality holds eventually near 0
    have hev0 : (fun s => ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) =ᶠ[𝓝 0]
        (fun s => Rpoly.eval (phi s) * (B s) ^ (r + 1)) := by
      have hAB_eq : (fun s => A s / B s) =ᶠ[𝓝 0] (fun s => ∑' n : ℕ, (b n : ℂ) * (phi s) ^ n) := by
        filter_upwards [hsum_ev] with s hs
        exact hs.tsum_eq.symm
      have htheta_AB : ∀ k ∈ Finset.range (r + 1),
          (Theta^[k] (fun t => A t / B t)) =ᶠ[𝓝 0]
            (fun s => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n) := by
        intro k _
        have hstep : ∀ j : ℕ, (Theta^[j] (fun t => A t / B t)) =ᶠ[𝓝 0]
            (Theta^[j] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) := by
          intro j
          induction j with
          | zero => exact hAB_eq
          | succ j ihj =>
            have hd := ihj.eventuallyEq_nhds.mono fun s hs => hs.deriv_eq
            filter_upwards [hd] with s hs
            simp only [Function.iterate_succ_apply', Theta, hs]
        exact (hstep k).trans (theta_iter_comp_phi hz₀_pos hM0 hbM k)
      have hall_k : ∀ᶠ s : ℂ in 𝓝 0, ∀ k ∈ Finset.range (r + 1),
          (Theta^[k] (fun t => A t / B t)) s = ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n :=
        (Filter.eventually_all_finset (Finset.range (r + 1))).mpr htheta_AB
      have hphi_cont : ContinuousAt phi 0 := (analyticOnNhd_phi 0 h0D).continuousAt
      have hball : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 ∧ ‖phi s‖ < z₀ ∧ B s ≠ 0 := by
        have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 := by
          refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun s hs => ?_
          simpa [Metric.mem_ball, dist_zero_right] using hs
        have h2 : ∀ᶠ s : ℂ in 𝓝 0, ‖phi s‖ < z₀ := by
          have hm : Metric.ball (0 : ℂ) z₀ ∈ 𝓝 (phi 0) := by
            have : phi 0 = 0 := by simp [phi]
            rw [this]; exact Metric.ball_mem_nhds 0 hz₀_pos
          exact Filter.mem_of_superset (hphi_cont.preimage_mem_nhds hm) fun s hs => by
            simpa [Metric.mem_ball, dist_zero_right] using hs
        have h3 : ∀ᶠ s : ℂ in 𝓝 0, B s ≠ 0 := (hB 0 h0D).continuousAt.eventually_ne hB0
        exact h1.and (h2.and h3)
      filter_upwards [hall_k, hball] with s hk ⟨hs1, hphis, hBs⟩
      have hode := hODE_z (phi s) hphis
      have hmul := congrArg (fun x => x * (B s) ^ (r + 1)) hode
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk_mem => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rw [← hk k hk_mem, theta_iter_div hA hB k s hs1 hBs]
      have hexp : (r - k) + (k + 1) = r + 1 := by omega
      have hpow : (B s) ^ (r + 1) = (B s) ^ (r - k) * (B s) ^ (k + 1) := by
        rw [← pow_add, hexp]
      rw [hpow]
      field_simp [hBs]
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hLHS_an hRHS_an hD_preconn h0D hev0
  -- Step 5: Every pole s₀ ∈ D satisfies (Ac r).eval (phi s₀) = 0
  have hpole_root : ∀ s₀ : ℂ, ‖s₀‖ < 1 → B s₀ = 0 → A s₀ ≠ 0 → (Ac r).eval (phi s₀) = 0 := by
    intro s₀ hs₀ hBs₀ hAs₀
    have hs₀_ne : s₀ ≠ 0 := fun h => hB0 (h ▸ hBs₀)
    have hB_not_ev0 : ¬ ∀ᶠ s in 𝓝 s₀, B s = 0 := by
      intro hev
      have hD_preconn : IsPreconnected D := by
        have heq : D = Metric.ball (0 : ℂ) 1 := by
          ext s; simp [D, Metric.mem_ball, dist_zero_right]
        rw [heq]; exact (convex_ball (0 : ℂ) 1).isPreconnected
      have hzero := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hB
        (fun _ _ => analyticAt_const) hD_preconn hs₀ hev
      exact hB0 (hzero (by simp [D]))
    obtain ⟨m, u, hu, hus₀, hBfac⟩ :=
      ((hB s₀ hs₀).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hB_not_ev0
    have hBfac' : ∀ᶠ s in 𝓝 s₀, B s = (s - s₀) ^ m * u s := by
      filter_upwards [hBfac] with s hs; simpa [smul_eq_mul] using hs
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have h0 : B s₀ = (s₀ - s₀) ^ m * u s₀ := hBfac'.self_of_nhds
      rw [hm_eq, pow_zero, one_mul] at h0
      exact hus₀ (h0.symm.trans hBs₀)
    have hfac_all := hnum_factor_at_pole hA hB hs₀ hs₀_ne hAs₀ hm1 hu hus₀ hBfac'
    choose v hv_an hv_ne hv_fac using hfac_all
    -- Express the global identity near s₀ divided by (s - s₀)^(r * (m - 1))
    set rem : ℂ → ℂ := fun s =>
      (∑ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (s - s₀) ^ (r - k - 1) * (u s) ^ (r - k) * v k s) -
        Rpoly.eval (phi s) * (s - s₀) ^ (r + m - 1) * (u s) ^ (r + 1)
    have hrem_cont : ContinuousAt rem s₀ := by
      have h1 : ContinuousAt (fun s => ∑ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (s - s₀) ^ (r - k - 1) * (u s) ^ (r - k) * v k s) s₀ := by
        refine (Finset.analyticAt_fun_sum (𝕜 := ℂ) (Finset.range r) fun k _ => ?_).continuousAt
        have ha1 : AnalyticAt ℂ (fun s => (Ac k).eval (phi s)) s₀ :=
          (analyticOnNhd_poly_eval (Ac k) Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)
        have ha2 : AnalyticAt ℂ (fun s => (s - s₀) ^ (r - k - 1)) s₀ :=
          (analyticAt_id.sub analyticAt_const).pow _
        have ha3 : AnalyticAt ℂ (fun s => (u s) ^ (r - k)) s₀ := hu.pow _
        exact ((ha1.mul ha2).mul ha3).mul (hv_an k)
      have h2 : ContinuousAt (fun s => Rpoly.eval (phi s) * (s - s₀) ^ (r + m - 1) * (u s) ^ (r + 1)) s₀ := by
        have hc1 : ContinuousAt (fun s => Rpoly.eval (phi s)) s₀ :=
          ((analyticOnNhd_poly_eval Rpoly Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)).continuousAt
        have hc2 : ContinuousAt (fun s => (s - s₀) ^ (r + m - 1)) s₀ :=
          (continuousAt_id.sub continuousAt_const).pow _
        have hc3 : ContinuousAt (fun s => (u s) ^ (r + 1)) s₀ := hu.continuousAt.pow _
        exact (hc1.mul hc2).mul hc3
      exact h1.sub h2
    have hprod_ev : ∀ᶠ s in 𝓝 s₀,
        (s - s₀) ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s + (s - s₀) * rem s) = 0 := by
      have hD_nhds : ∀ᶠ s in 𝓝 s₀, s ∈ D := by
        have hopen : IsOpen D := by
          have heq : D = Metric.ball (0 : ℂ) 1 := by
            ext s; simp [D, Metric.mem_ball, dist_zero_right]
          rw [heq]; exact Metric.isOpen_ball
        exact hopen.mem_nhds hs₀
      have hv_all : ∀ᶠ s in 𝓝 s₀, ∀ k ∈ Finset.range (r + 1),
          hnum A B k s = (s - s₀) ^ (k * (m - 1)) * v k s :=
        (Filter.eventually_all_finset (Finset.range (r + 1))).mpr fun k _ => hv_fac k
      filter_upwards [hD_nhds, hBfac', hv_all] with s hsD hBs hvs
      have hg := hglobal s hsD
      rw [Finset.sum_range_succ] at hg
      have hsub : (∑ k ∈ Finset.range r, (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) +
          (Ac r).eval (phi s) * (B s) ^ (r - r) * hnum A B r s -
          Rpoly.eval (phi s) * (B s) ^ (r + 1) = 0 := sub_eq_zero.mpr hg
      rw [← hsub]
      set x : ℂ := s - s₀
      have hvr : hnum A B r s = x ^ (r * (m - 1)) * v r s := hvs r (Finset.mem_range.mpr (Nat.lt_succ_self r))
      have hterm_r : (Ac r).eval (phi s) * (B s) ^ (r - r) * hnum A B r s =
          x ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s) := by
        rw [Nat.sub_self, pow_zero, mul_one, hvr]; ring
      have hterm_k : ∀ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s =
            x ^ (r * (m - 1)) * (x * ((Ac k).eval (phi s) * x ^ (r - k - 1) * (u s) ^ (r - k) * v k s)) := by
        intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        have hvk : hnum A B k s = x ^ (k * (m - 1)) * v k s :=
          hvs k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkr))
        rw [hBs, hvk, mul_pow, ← pow_mul]
        have hexp : m * (r - k) + k * (m - 1) = r * (m - 1) + 1 + (r - k - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have h1 : (m' + 1) * (r - k) + k * m' = r * m' + (r - k) := by
              zify [le_of_lt hkr]; ring
            omega
        calc (Ac k).eval (phi s) * (x ^ (m * (r - k)) * (u s) ^ (r - k)) * (x ^ (k * (m - 1)) * v k s)
            = (x ^ (m * (r - k)) * x ^ (k * (m - 1))) * ((Ac k).eval (phi s) * (u s) ^ (r - k) * v k s) := by ring
          _ = x ^ (r * (m - 1) + 1 + (r - k - 1)) * ((Ac k).eval (phi s) * (u s) ^ (r - k) * v k s) := by
              rw [← pow_add, hexp]
          _ = x ^ (r * (m - 1)) * (x * ((Ac k).eval (phi s) * x ^ (r - k - 1) * (u s) ^ (r - k) * v k s)) := by
              rw [pow_add, pow_add, pow_one]; ring
      have hterm_rhs : Rpoly.eval (phi s) * (B s) ^ (r + 1) =
          x ^ (r * (m - 1)) * (x * (Rpoly.eval (phi s) * x ^ (r + m - 1) * (u s) ^ (r + 1))) := by
        rw [hBs, mul_pow, ← pow_mul]
        have hexp : m * (r + 1) = r * (m - 1) + 1 + (r + m - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have : (m' + 1) * (r + 1) = r * m' + 1 + (r + m') := by ring
            omega
        rw [hexp, pow_add, pow_add, pow_one]
        ring
      rw [Finset.sum_congr rfl hterm_k, hterm_r, hterm_rhs, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [rem]
      ring
    -- Cancel (s - s₀)^(r * (m - 1)) on punctured neighborhood and take limit as s → s₀
    have hcancel : ∀ᶠ s in 𝓝[≠] s₀, (Ac r).eval (phi s) * v r s + (s - s₀) * rem s = 0 := by
      have h1 : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s + (s - s₀) * rem s) = 0 :=
        eventually_nhdsWithin_of_eventually_nhds hprod_ev
      have h2 : ∀ᶠ s in 𝓝[≠] s₀, s ≠ s₀ := self_mem_nhdsWithin
      filter_upwards [h1, h2] with s hs1 hs2
      have hpow_ne : (s - s₀) ^ (r * (m - 1)) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs2)
      exact (mul_eq_zero.mp hs1).resolve_left hpow_ne
    have hcont_lhs : ContinuousAt (fun s => (Ac r).eval (phi s) * v r s + (s - s₀) * rem s) s₀ := by
      have hc1 : ContinuousAt (fun s => (Ac r).eval (phi s)) s₀ :=
        ((analyticOnNhd_poly_eval (Ac r) Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)).continuousAt
      exact (hc1.mul (hv_an r).continuousAt).add ((continuousAt_id.sub continuousAt_const).mul hrem_cont)
    have hval0 : (Ac r).eval (phi s₀) * v r s₀ + (s₀ - s₀) * rem s₀ = 0 :=
      tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hcancel.mono fun s hs => hs.symm))
    simp only [sub_self, zero_mul, add_zero] at hval0
    exact (mul_eq_zero.mp hval0).resolve_right (hv_ne r)
  -- Step 6: Pole set embeds into finite union of finite phi-fibers over roots of Ac r
  have hroots_fin : Set.Finite {z : ℂ | (Ac r).eval z = 0} := by
    refine ((Ac r).roots.toFinset.finite_toSet).subset fun z hz => ?_
    simpa [Polynomial.mem_roots hAr_ne, Polynomial.IsRoot.def] using hz
  have hunion_fin : Set.Finite (⋃ z ∈ {z : ℂ | (Ac r).eval z = 0}, {s : ℂ | ‖s‖ < 1 ∧ phi s = z}) :=
    hroots_fin.biUnion fun z _ => finite_preimage_phi z
  refine hunion_fin.subset fun s hs => ?_
  exact Set.mem_biUnion (hpole_root s hs.1 hs.2.1 hs.2.2) ⟨hs.1, rfl⟩
end

theorem OMA.solution : type_of% @OMA.S_oeis_a399659.main :=
  OMA.R_oeis_a399659_R1.main proof_H1 proof_H2 proof_H3
