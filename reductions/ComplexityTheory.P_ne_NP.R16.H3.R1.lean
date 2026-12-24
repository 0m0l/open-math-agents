import OMAReductions.R_ComplexityTheory_P_ne_NP_R16

-- Credit: @Zauberio

/-!
# Book–Hartmanis tally translation: `TALLY ∩ PH ⊄ P` implies `EH ⊄ E`

This reduction formalizes the classical tally-to-exponential translation of Book (1974) and
Hartmanis (1983), generalized to every level of the polynomial and linear-exponential hierarchies:
if some tally language `T ⊆ {1}*` lies in `Σₖᴾ \ P`, then its binary compression lies in
`Σₖᴱ \ E`, establishing `OMA.R_ComplexityTheory_P_ne_NP_R16.H3` (`EH ⊄ E`).

Using the bijective base-2 encoding
`bin(x) = x.foldr (fun b acc => 2 * acc + if b then 2 else 1) 0` (which maps `List Bool`
bijectively onto `ℕ` with `2 ^ |x| ≤ bin(x) + 1 < 2 ^ (|x| + 1)`), define the compressed
language `L x := T (List.replicate (bin x) true)` and the polynomial-time tally-unpacking map
`f z` which parses `z = delimit x ++ pad` and outputs `1^(bin x)` when `bin x ≤ |pad|` (or
`[false]` otherwise).

## Proof of `main`

1. **Polynomial output-length bound**: Every `TM2ComputableInPolyTime` machine has a finite
   per-step stack-growth constant `B`, so `IsPolyTime f` implies `∃ q : Polynomial ℕ, ∀ z,
   (f z).length ≤ q.eval z.length` (proved directly from `Turing.TM2.stepAux`).
2. **Pullback closure of `Σₖᴾ`**: By induction on `k`, using `H1` (poly-time composition and
   guarded delimited lifting), every level `Σₖᴾ` is closed under polynomial-time many-one
   reductions (`T ∈ Σₖᴾ → IsPolyTime f → T ∘ f ∈ Σₖᴾ`).
3. **Padding witness**: Applying pullback closure to `T ∈ Σₖᴾ` and the tally-unpacking map
   `f` (`H2`) yields `L' := T ∘ f ∈ Σₖᴾ`. Since `bin x < 2 ^ (1 * |x| + 1)` for every `x`,
   `L x = L' (delimit x ++ List.replicate (2 ^ (1 * |x| + 1)) true)`.
4. **Hardness (`L ∉ E`)**: If `L` were decided in time `2 ^ (C n + C)`, then `H3` translates
   that decider into a polynomial-time decider for the tally language `T`, contradicting `T ∉ P`.

* `H1` (true, TM closure): polynomial-time composition with `DecisionProblem` and guarded
  delimited lifting of polynomial-time maps `List Bool → List Bool`.
* `H2` (true, TM construction): the guarded tally-unpacking map `f` is polynomial-time.
* `H3` (true, TM translation): any `2 ^ (C n + C)`-time decider for the binary compression of a
  tally language `T` yields a polynomial-time decider for `T`.
* `H4` (open core): `TALLY ∩ PH ⊄ P`, i.e., some tally language lies in `Σₖᴾ \ P` for some `k`.
  By Book–Hartmanis this is equivalent to `EH ⊄ E` (`R16.H3`), isolating the open content as a
  purely polynomial-time separation.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1

open ComplexityTheory BitstringEncoding

/-- Polynomial-time closure needed to pull back `Σₖᴾ` along polynomial-time many-one reductions:
composing a decision problem in `P` with a polynomial-time map stays in `P`, and lifting a
polynomial-time map `f` to `delimit z ++ w ↦ delimit (f z) ++ w` guarded by `|w| ≤ p(|f z|)`
preserves polynomial time. -/
def H1 : Prop :=
  (∀ (D : DecisionProblem) (f : List Bool → List Bool),
    IsPolyTime D → IsPolyTime f → IsPolyTime (fun z => D (f z))) ∧
  (∀ (f : List Bool → List Bool) (p : Polynomial ℕ) (u₀ : List Bool),
    IsPolyTime f →
    IsPolyTime (fun u : List Bool =>
      match undelimit u with
      | none => u₀
      | some (z, w) => if w.length ≤ p.eval (f z).length then delimit (f z) ++ w else u₀))

/-- The guarded tally-unpacking map is polynomial-time: parse `z` as `delimit x ++ pad`, compute
the bijective base-2 value `n` of `x`, and output `1^n` when `n ≤ |pad|` (otherwise `[false]`). -/
def H2 : Prop :=
  IsPolyTime (fun z : List Bool =>
    match undelimit z with
    | none => [false]
    | some (x, pad) =>
        let n := x.foldr (fun b acc => 2 * acc + cond b 2 1) 0
        if n ≤ pad.length then List.replicate n true else [false])

/-- Downward exponential-to-polynomial translation for tally languages: if the binary compression
`x ↦ T (1^(bin x))` of a tally language `T ⊆ {1}*` is decidable in time `2 ^ (C n + C)`, then
`T ∈ P`. -/
def H3 : Prop :=
  ∀ (T : DecisionProblem) (C : ℕ)
    (m : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
      (fun x : List Bool =>
        T (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 2 1) 0) true))),
    (∀ y : List Bool, T y = true → ∀ b ∈ y, b = true) →
    (∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)) →
    T ∈ P

/-- `TALLY ∩ PH ⊄ P`: some tally language `T ⊆ {1}*` lies at a finite level `Σₖᴾ` of the
polynomial hierarchy but not in `P`. -/
def H4 : Prop :=
  ∃ (k : ℕ) (T : DecisionProblem),
    (∀ y : List Bool, T y = true → ∀ b ∈ y, b = true) ∧
    T ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem) ∧
    T ∉ P

lemma bin_lt_two_pow (x : List Bool) :
    x.foldr (fun b acc => 2 * acc + cond b 2 1) 0 + 1 < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b xs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    cases b
    · change 2 * xs.foldr (fun b acc => 2 * acc + cond b 2 1) 0 + 1 + 1 < 2 ^ (xs.length + 1) * 2
      omega
    · change 2 * xs.foldr (fun b acc => 2 * acc + cond b 2 1) 0 + 2 + 1 < 2 ^ (xs.length + 1) * 2
      omega

lemma bitEncode_list_bool_length (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (true :: b :: false :: bitEncode xs).length = 3 * (xs.length + 1)
    simp only [List.length_cons, ih]
    omega

lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma stmt_stk_growth {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : Turing.TM2.Stmt Γ Λ σ) :
    ∃ c : ℕ, ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + c := by
  induction q with
  | push k' f q ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 1, fun v S k => ?_⟩
    have h1 := hc v (Function.update S k' (f v :: S k')) k
    by_cases hk : k = k'
    · subst hk
      simp only [Turing.TM2.stepAux, Function.update_self, List.length_cons] at h1 ⊢
      omega
    · simp only [Turing.TM2.stepAux, Function.update_of_ne hk] at h1 ⊢
      omega
  | peek k' f q ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun v S k => hc (f v (S k').head?) S k⟩
  | pop k' f q ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c, fun v S k => ?_⟩
    have h1 := hc (f v (S k').head?) (Function.update S k' (S k').tail) k
    by_cases hk : k = k'
    · subst hk
      simp only [Turing.TM2.stepAux, Function.update_self, List.length_tail] at h1 ⊢
      omega
    · simp only [Turing.TM2.stepAux, Function.update_of_ne hk] at h1 ⊢
      exact h1
  | load f q ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun v S k => hc (f v) S k⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁⟩ := ih₁
    obtain ⟨c₂, hc₂⟩ := ih₂
    refine ⟨max c₁ c₂, fun v S k => ?_⟩
    simp only [Turing.TM2.stepAux]
    cases f v
    · exact (hc₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (hc₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto l =>
    exact ⟨0, fun v S k => by simp [Turing.TM2.stepAux]⟩
  | halt =>
    exact ⟨0, fun v S k => by simp [Turing.TM2.stepAux]⟩

lemma tm_step_stk_growth (tm : Turing.FinTM2) :
    ∃ B : ℕ, ∀ (c c' : tm.Cfg),
      tm.step c = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + B := by
  let : DecidableEq tm.K := tm.kDecidableEq
  let : Fintype tm.Λ := tm.ΛFin
  refine ⟨Finset.univ.sup (fun l : tm.Λ => (stmt_stk_growth (tm.m l)).choose), ?_⟩
  rintro ⟨l, v, S⟩ c' hstep k
  cases l with
  | none =>
    simp [Turing.FinTM2.step, Turing.TM2.step] at hstep
  | some l =>
    simp only [Turing.FinTM2.step, Turing.TM2.step] at hstep
    injection hstep with hstep
    subst hstep
    have h1 := (stmt_stk_growth (tm.m l)).choose_spec v S k
    have hle : (stmt_stk_growth (tm.m l)).choose ≤
        Finset.univ.sup (fun l' : tm.Λ => (stmt_stk_growth (tm.m l')).choose) :=
      Finset.le_sup (f := fun l' : tm.Λ => (stmt_stk_growth (tm.m l')).choose) (Finset.mem_univ l)
    exact h1.trans (Nat.add_le_add_left hle _)

lemma evalsToInTime_stk_growth (tm : Turing.FinTM2) (B : ℕ)
    (hB : ∀ (c c' : tm.Cfg),
      tm.step c = some c' → ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + B)
    {n : ℕ} {c c' : tm.Cfg}
    (h : StateTransition.EvalsToInTime tm.step c (some c') n) (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + B * n := by
  have hsteps : ∀ m : ℕ, ∀ a b : tm.Cfg,
      (fun o => Option.bind o tm.step)^[m] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + B * m := by
    intro m
    induction m with
    | zero =>
      intro a b hab
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hab
      subst hab
      simp
    | succ m ih =>
      intro a b hab
      rw [Function.iterate_succ_apply] at hab
      simp only [Option.bind_some] at hab
      cases hst : tm.step a with
      | none =>
        rw [hst] at hab
        have hnone : ∀ r : ℕ, (fun o => Option.bind o tm.step)^[r] none = none := by
          intro r; induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ_apply]
            exact ihr
        rw [hnone] at hab
        cases hab
      | some a' =>
        rw [hst] at hab
        have h1 := hB a a' hst k
        have h2 := ih a' b hab
        have hmul : B * (m + 1) = B + B * m := by ring
        omega
  have hrun := hsteps h.steps c c' h.evals_in_steps
  exact hrun.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B h.steps_le_m) _)

lemma poly_output_length_bound (f : List Bool → List Bool) (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ z : List Bool, (f z).length ≤ q.eval z.length := by
  obtain ⟨m⟩ := hf
  obtain ⟨B, hB⟩ := tm_step_stk_growth m.tm
  refine ⟨Polynomial.X + Polynomial.C B * m.time.comp (Polynomial.C 3 * Polynomial.X), fun z => ?_⟩
  have hout := m.outputsFun z
  have hgrow := evalsToInTime_stk_growth m.tm B hB hout m.tm.k₁
  change ((Turing.haltList m.tm
      (List.map m.outputAlphabet.invFun (bitEncode (f z)))).stk m.tm.k₁).length ≤
    ((Turing.initList m.tm
      (List.map m.inputAlphabet.invFun (bitEncode z))).stk m.tm.k₁).length +
      B * m.time.eval (bitEncode z).length at hgrow
  have hinit_all : ∀ k : m.tm.K,
      ((Turing.initList m.tm
        (List.map m.inputAlphabet.invFun (bitEncode z))).stk k).length ≤
      (bitEncode z).length := by
    intro k
    dsimp only [Turing.initList]
    split_ifs with hk
    · subst hk
      simp
    · simp
  have hinit := hinit_all m.tm.k₁
  have hhalt : ((Turing.haltList m.tm
      (List.map m.outputAlphabet.invFun (bitEncode (f z)))).stk m.tm.k₁).length =
      (bitEncode (f z)).length := by
    simp [Turing.haltList]
  rw [hhalt] at hgrow
  have hlen_z : (bitEncode z).length = 3 * z.length := bitEncode_list_bool_length z
  have hlen_fz : (bitEncode (f z)).length = 3 * (f z).length := bitEncode_list_bool_length (f z)
  have hbound : 3 * (f z).length ≤ 3 * z.length + B * m.time.eval (3 * z.length) := by
    have : (bitEncode (f z)).length ≤ (bitEncode z).length + B * m.time.eval (bitEncode z).length :=
      hgrow.trans (Nat.add_le_add_right hinit _)
    simpa [hlen_z, hlen_fz] using this
  have heval : (Polynomial.X + Polynomial.C B * m.time.comp (Polynomial.C 3 * Polynomial.X)).eval
      z.length = z.length + B * m.time.eval (3 * z.length) := by
    simp [Polynomial.eval_comp]
  rw [heval]
  omega

lemma sigmaP_pullback (h1 : H1) :
    ∀ (k : ℕ) (T : DecisionProblem) (f : List Bool → List Bool),
      T ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
        (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
            M (delimit x ++ w) = true}) k : Set DecisionProblem) →
      IsPolyTime f →
      (fun z => T (f z)) ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
        (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
          Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
            M (delimit x ++ w) = true}) k : Set DecisionProblem) := by
  intro k
  induction k with
  | zero =>
    intro T f hT hf
    exact h1.1 T f hT hf
  | succ k ih =>
    intro T f hT hf
    obtain ⟨p, M, hM, hTspec⟩ := hT
    by_cases hAll : ∀ u : List Bool, M u = true
    · refine ⟨0, M, hM, fun z => ?_⟩
      constructor
      · intro _
        exact ⟨[], by simp, hAll _⟩
      · intro _
        exact (hTspec (f z)).2 ⟨[], Nat.zero_le _, hAll _⟩
    · push Not at hAll
      obtain ⟨u₀, hu₀⟩ := hAll
      have hu₀_false : M u₀ = false := Bool.eq_false_iff.mpr hu₀
      obtain ⟨q, hq⟩ := poly_output_length_bound f hf
      let g : List Bool → List Bool := fun u =>
        match undelimit u with
        | none => u₀
        | some (z, w) => if w.length ≤ p.eval (f z).length then delimit (f z) ++ w else u₀
      have hg : IsPolyTime g := h1.2 f p u₀ hf
      have hMg : (fun u => M (g u))ᶜ ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
          (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
            Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
              M (delimit x ++ w) = true}) k : Set DecisionProblem) := by
        have heq : (fun u => M (g u))ᶜ = (fun u => Mᶜ (g u)) := by
          funext u; rfl
        rw [heq]
        exact ih Mᶜ g hM hg
      refine ⟨p.comp q, fun u => M (g u), hMg, fun z => ?_⟩
      rw [hTspec (f z)]
      constructor
      · rintro ⟨w, hw, hMw⟩
        refine ⟨w, ?_, ?_⟩
        · rw [Polynomial.eval_comp]
          exact hw.trans (eval_mono_nat p (hq z))
        · simp only [g, undelimit_delimit, hw, ↓reduceIte]
          exact hMw
      · rintro ⟨w, _, hMgw⟩
        simp only [g, undelimit_delimit] at hMgw
        by_cases hw : w.length ≤ p.eval (f z).length
        · simp only [hw, ↓reduceIte] at hMgw
          exact ⟨w, hw, hMgw⟩
        · simp only [hw, ↓reduceIte, hu₀_false] at hMgw
          exact absurd hMgw (by decide)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R16.H3 := by
  rintro h1 h2 h3 ⟨k, T, hTally, hTPh, hTnotP⟩
  let f : List Bool → List Bool := fun z =>
    match undelimit z with
    | none => [false]
    | some (x, pad) =>
        let n := x.foldr (fun b acc => 2 * acc + cond b 2 1) 0
        if n ≤ pad.length then List.replicate n true else [false]
  let L : DecisionProblem := fun x =>
    T (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 2 1) 0) true)
  let L' : DecisionProblem := fun z => T (f z)
  refine ⟨k, 1, L, L', sigmaP_pullback h1 k T f hTPh h2, ?_, ?_⟩
  · intro x
    have hlt : x.foldr (fun b acc => 2 * acc + cond b 2 1) 0 ≤
        2 ^ (1 * x.length + 1) := by
      have h := bin_lt_two_pow x
      simpa only [one_mul] using Nat.le_of_lt (Nat.lt_of_succ_lt h)
    simp only [L, L', f, undelimit_delimit, List.length_replicate, hlt, ↓reduceIte]
  · rintro ⟨C, m, htime⟩
    exact hTnotP (h3 T C m hTally htime)

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1
