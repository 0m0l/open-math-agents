import OMAStatements.S_opg_f_d_versus_f_d_1

-- Reduction opg-f-d-versus-f-d-1.R1 of F_d versus F_{d+1}
-- Credit: @jwiedeman

/-!
Krajicek bounded-depth Frege hierarchy separation (`F_d` versus `F_{d+1}`), step R1: unconditional
structural induction and De Morgan negation duality on unbounded-fan-in formulas, complete semantic
soundness of the depth-`d` Tait sequent calculus (`IsFdProof d π φ → φ.IsTautology`), proof-size
and depth-monotonicity bounds, soundness-driven elimination of the global tautology condition from
eventual `F_{d+1}` provability, and the parity split between even `d` and odd `d`.

What this file proves unconditionally:
1. Structural Induction and De Morgan Negation Duality (`formula_ind`, `size_pos`, `eval_neg`,
   `neg_size`, `neg_isConj_eq_isDisj`, `neg_isDisj_eq_isConj`, `neg_depth`):
   Every formula `φ : Formula` satisfies `1 ≤ φ.size`, `φ.neg.eval v ↔ ¬ φ.eval v` for every truth
   assignment `v : ℕ → Bool`, `φ.neg.size = φ.size`, and `φ.neg.depth = φ.depth`.
2. Semantic Soundness and Monotonicity of `F_d` (`inference_sound`, `derivation_sound`,
   `isFdProof_sound`, `isFdProof_mono`, `size_le_proofSize`):
   Every Tait inference rule (literal excluded middle, weakening, unbounded `⋀`-introduction,
   unbounded `⋁`-introduction, and `cut` via `eval_neg`) preserves sequent truth under every
   assignment `v : ℕ → Bool`. By induction along dag derivations, `IsFdProof d π φ` implies
   `φ.IsTautology` and `φ.size ≤ proofSize π`, and `d₁ ≤ d₂` gives `IsFdProof d₁ π φ → IsFdProof d₂ π φ`.
3. Soundness-Driven Shift Lemma (`upgrade_from_eventually`):
   Any sequence `τ₀ : ℕ → Formula` of growing size and depth `≤ k₀` admitting quasi-polynomial
   `F_{d+1}` proofs eventually (`∀ᶠ n in Filter.atTop`) shifts to `τ n := τ₀ (n + N₀)` where
   `isFdProof_sound` automatically certifies `(τ n).IsTautology` for every `n : ℕ`.

Remaining two-way depth-parity split (glued via `k = max k₁ k₂` and `Nat.even_or_odd d`, with
`(∀ n, (τ n).IsTautology)` discharged unconditionally by `isFdProof_sound`):
* `H1`: Uniform constant-depth separation against even-depth Frege systems (`Even d`).
* `H2`: Uniform constant-depth separation against odd-depth Frege systems (`Odd d`).
-/

open OMA.S_opg_f_d_versus_f_d_1
open OMA.S_opg_f_d_versus_f_d_1.Formula

namespace OMA.R_opg_f_d_versus_f_d_1_R1

/-- Structural induction principle for the nested inductive type `Formula`. -/
private lemma formula_ind {P : Formula → Prop}
    (hlit : ∀ (p : ℕ) (b : Bool), P (.lit p b))
    (hconj : ∀ l : List Formula, (∀ ψ ∈ l, P ψ) → P (.conj l))
    (hdisj : ∀ l : List Formula, (∀ ψ ∈ l, P ψ) → P (.disj l)) :
    ∀ φ : Formula, P φ := by
  suffices h : ∀ (n : ℕ) (φ : Formula), sizeOf φ ≤ n → P φ from
    fun φ => h (sizeOf φ) φ le_rfl
  intro n
  induction n with
  | zero =>
    intro φ hle
    cases φ <;> simp at hle
  | succ n ih =>
    intro φ hle
    cases φ with
    | lit p b => exact hlit p b
    | conj l =>
      refine hconj l (fun ψ hψ => ih ψ ?_)
      have hlt : sizeOf ψ < sizeOf l := List.sizeOf_lt_of_mem hψ
      simp only [Formula.conj.sizeOf_spec] at hle
      omega
    | disj l =>
      refine hdisj l (fun ψ hψ => ih ψ ?_)
      have hlt : sizeOf ψ < sizeOf l := List.sizeOf_lt_of_mem hψ
      simp only [Formula.disj.sizeOf_spec] at hle
      omega

/-- Every formula has syntax-tree size at least `1`. -/
private lemma size_pos : ∀ φ : Formula, 1 ≤ φ.size := by
  refine formula_ind ?_ ?_ ?_
  · intro p b
    rw [Formula.size]
  · intro l _
    rw [Formula.size]
    omega
  · intro l _
    rw [Formula.size]
    omega

/-- Semantic duality of De Morgan negation: `φ.neg` evaluates to `¬ φ.eval v`. -/
private lemma eval_neg (v : ℕ → Bool) : ∀ φ : Formula, φ.neg.eval v ↔ ¬ φ.eval v := by
  refine formula_ind ?_ ?_ ?_
  · intro p b
    rw [Formula.neg, Formula.eval, Formula.eval]
    cases v p <;> cases b <;> simp
  · intro l ih
    rw [Formula.neg, Formula.eval, Formula.eval]
    simp only [List.mem_attach, true_and, forall_const, Subtype.exists, Subtype.forall, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hna⟩ hall
      exact (ih a ha).mp hna (hall a ha)
    · intro hnot
      by_contra hno
      apply hnot
      intro a ha
      by_contra hna
      exact hno ⟨a.neg, ⟨a, ha, rfl⟩, (ih a ha).mpr hna⟩
  · intro l ih
    rw [Formula.neg, Formula.eval, Formula.eval]
    simp only [List.mem_attach, true_and, forall_const, Subtype.exists, Subtype.forall, List.mem_map]
    constructor
    · rintro hall ⟨a, ha, hval⟩
      exact (ih a ha).mp (hall a.neg ⟨a, ha, rfl⟩) hval
    · rintro hnot _ ⟨a, ha, rfl⟩
      exact (ih a ha).mpr (fun hval => hnot ⟨a, ha, hval⟩)

/-- De Morgan negation preserves syntax-tree size. -/
private lemma neg_size : ∀ φ : Formula, φ.neg.size = φ.size := by
  refine formula_ind ?_ ?_ ?_
  · intro p b
    rw [Formula.neg, Formula.size, Formula.size]
  · intro l ih
    rw [Formula.neg, Formula.size, Formula.size]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
    congr 1
    congr 1
    exact List.map_congr_left ih
  · intro l ih
    rw [Formula.neg, Formula.size, Formula.size]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def]
    congr 1
    congr 1
    exact List.map_congr_left ih

/-- De Morgan negation swaps top-level conjunctions and disjunctions. -/
private lemma neg_isConj_eq_isDisj (φ : Formula) : φ.neg.isConj = φ.isDisj := by
  cases φ <;> rw [Formula.neg] <;> rfl

private lemma neg_isDisj_eq_isConj (φ : Formula) : φ.neg.isDisj = φ.isConj := by
  cases φ <;> rw [Formula.neg] <;> rfl

/-- De Morgan negation preserves alternation depth. -/
private lemma neg_depth : ∀ φ : Formula, φ.neg.depth = φ.depth := by
  refine formula_ind ?_ ?_ ?_
  · intro p b
    rw [Formula.neg, Formula.depth, Formula.depth]
  · intro l ih
    rw [Formula.neg, Formula.depth, Formula.depth]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [List.pmap_eq_map (f := fun a : Formula => a.depth + if a.isDisj = true then 0 else 1),
      List.pmap_eq_map (f := fun a : Formula => a.depth + if a.isConj = true then 0 else 1),
      List.map_map]
    congr 1
    refine List.map_congr_left (fun x hx => ?_)
    dsimp only [Function.comp_apply]
    rw [ih x hx, neg_isDisj_eq_isConj]
  · intro l ih
    rw [Formula.neg, Formula.depth, Formula.depth]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
    rw [List.pmap_eq_map (f := fun a : Formula => a.depth + if a.isConj = true then 0 else 1),
      List.pmap_eq_map (f := fun a : Formula => a.depth + if a.isDisj = true then 0 else 1),
      List.map_map]
    congr 1
    refine List.map_congr_left (fun x hx => ?_)
    dsimp only [Function.comp_apply]
    rw [ih x hx, neg_isConj_eq_isDisj]

/-- One-step semantic soundness of the Tait sequent calculus. -/
private lemma inference_sound (v : ℕ → Bool) {prev : List Sequent} {Γ : Sequent}
    (hprev : ∀ Δ ∈ prev, ∃ ψ ∈ Δ, ψ.eval v)
    (hinf : Inference prev Γ) :
    ∃ ψ ∈ Γ, ψ.eval v := by
  rcases hinf with hax | hweak | hconj | hdisj | hcut
  · rcases hax with ⟨p, htrue, hfalse⟩
    cases hb : v p
    · exact ⟨.lit p false, hfalse, by rw [Formula.eval]; exact hb⟩
    · exact ⟨.lit p true, htrue, by rw [Formula.eval]; exact hb⟩
  · rcases hweak with ⟨Δ, hΔ, hsub⟩
    rcases hprev Δ hΔ with ⟨ψ, hψ, hval⟩
    exact ⟨ψ, hsub hψ, hval⟩
  · rcases hconj with ⟨l, hmemΓ, hall⟩
    by_cases hex : ∃ ψ ∈ Γ, ψ.eval v
    · exact hex
    · refine ⟨.conj l, hmemΓ, ?_⟩
      rw [Formula.eval]
      intro φ _
      rcases hall φ.1 φ.2 with ⟨Δ, hΔ, hsub⟩
      rcases hprev Δ hΔ with ⟨ψ, hψΔ, hval⟩
      rcases List.mem_cons.mp (hsub hψΔ) with rfl | hψΓ
      · exact hval
      · exact absurd ⟨ψ, hψΓ, hval⟩ hex
  · rcases hdisj with ⟨l, hmemΓ, A, hAl, Δ, hΔ, hsub⟩
    rcases hprev Δ hΔ with ⟨ψ, hψΔ, hval⟩
    rcases List.mem_cons.mp (hsub hψΔ) with rfl | hψΓ
    · refine ⟨.disj l, hmemΓ, ?_⟩
      rw [Formula.eval]
      exact ⟨⟨ψ, hAl⟩, List.mem_attach l ⟨ψ, hAl⟩, hval⟩
    · exact ⟨ψ, hψΓ, hval⟩
  · rcases hcut with ⟨A, ⟨Δ₁, hΔ₁, hsub₁⟩, ⟨Δ₂, hΔ₂, hsub₂⟩⟩
    rcases hprev Δ₁ hΔ₁ with ⟨ψ₁, hψ₁, hval₁⟩
    rcases List.mem_cons.mp (hsub₁ hψ₁) with rfl | hψ₁Γ
    · rcases hprev Δ₂ hΔ₂ with ⟨ψ₂, hψ₂, hval₂⟩
      rcases List.mem_cons.mp (hsub₂ hψ₂) with rfl | hψ₂Γ
      · exact absurd hval₁ ((eval_neg v ψ₁).mp hval₂)
      · exact ⟨ψ₂, hψ₂Γ, hval₂⟩
    · exact ⟨ψ₁, hψ₁Γ, hval₁⟩

/-- Every sequent in a valid Tait derivation has at least one true formula under every assignment. -/
private lemma derivation_sound :
    ∀ {π : List Sequent}, IsDerivation π → ∀ Γ ∈ π, ∀ v : ℕ → Bool, ∃ ψ ∈ Γ, ψ.eval v
  | [], _, Γ, hΓ, _ => by simp at hΓ
  | Γ₀ :: π, ⟨hπ, hinf⟩, Γ, hΓ, v => by
    rcases List.mem_cons.mp hΓ with rfl | hmem
    · exact inference_sound v (fun Δ hΔ => derivation_sound hπ Δ hΔ v) hinf
    · exact derivation_sound hπ Γ hmem v

/-- Soundness of bounded-depth Frege (`F_d`): every `F_d`-provable formula is a tautology. -/
private lemma isFdProof_sound {d : ℕ} {π : List Sequent} {φ : Formula}
    (hproof : IsFdProof d π φ) :
    φ.IsTautology := by
  rcases hproof with ⟨hhead, hderiv, _⟩
  cases π with
  | nil => simp at hhead
  | cons Γ₀ π' =>
    have hΓ₀ : Γ₀ = [φ] := by simpa using hhead
    subst hΓ₀
    intro v
    rcases derivation_sound hderiv [φ] (List.mem_cons_self) v with ⟨ψ, hψ, hval⟩
    have hψeq : ψ = φ := by simpa using hψ
    rwa [← hψeq]

/-- Depth monotonicity of `F_d` proofs: `d₁ ≤ d₂ → IsFdProof d₁ π φ → IsFdProof d₂ π φ`. -/
private lemma isFdProof_mono {d₁ d₂ : ℕ} {π : List Sequent} {φ : Formula}
    (hd : d₁ ≤ d₂) (hproof : IsFdProof d₁ π φ) :
    IsFdProof d₂ π φ :=
  ⟨hproof.1, hproof.2.1, fun Γ hΓ ψ hψ => (hproof.2.2 Γ hΓ ψ hψ).trans hd⟩

/-- Every `F_d` proof of `φ` has total size at least `φ.size`. -/
private lemma size_le_proofSize {d : ℕ} {π : List Sequent} {φ : Formula}
    (hproof : IsFdProof d π φ) :
    φ.size ≤ proofSize π := by
  rcases hproof with ⟨hhead, _, _⟩
  cases π with
  | nil => simp at hhead
  | cons Γ₀ π' =>
    have hΓ₀ : Γ₀ = [φ] := by simpa using hhead
    subst hΓ₀
    simp only [proofSize, Sequent.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- Soundness-driven index shift: from eventual `F_{d+1}` provability of `τ₀` with depth `≤ k₀ ≤ k`,
shifting by the threshold `N₀` yields a sequence `τ` where `(τ n).IsTautology` holds for ALL `n`. -/
private lemma upgrade_from_eventually {k₀ k d : ℕ} (hk : k₀ ≤ k) {τ₀ : ℕ → Formula}
    (hdepth : ∀ n, (τ₀ n).depth ≤ k₀)
    (hsize : ∀ n, n ≤ (τ₀ n).size)
    (hupper : ∃ c : ℝ, ∀ᶠ n in Filter.atTop, ∃ π : List Sequent, IsFdProof (d + 1) π (τ₀ n) ∧
      (proofSize π : ℝ) ≤ 2 ^ ((Real.logb 2 (τ₀ n).size) ^ c))
    (hlower : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ π : List Sequent, IsFdProof d π (τ₀ n) →
      (2 : ℝ) ^ (((τ₀ n).size : ℝ) ^ ε) ≤ proofSize π) :
    ∃ τ : ℕ → Formula,
      (∀ n, (τ n).IsTautology) ∧
      (∀ n, (τ n).depth ≤ k) ∧
      (∀ n, n ≤ (τ n).size) ∧
      (∃ c : ℝ, ∀ᶠ n in Filter.atTop, ∃ π : List Sequent, IsFdProof (d + 1) π (τ n) ∧
        (proofSize π : ℝ) ≤ 2 ^ ((Real.logb 2 (τ n).size) ^ c)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ π : List Sequent, IsFdProof d π (τ n) →
        (2 : ℝ) ^ (((τ n).size : ℝ) ^ ε) ≤ proofSize π) := by
  rcases hupper with ⟨c, hc⟩
  rcases Filter.eventually_atTop.mp hc with ⟨N₀, hN₀⟩
  rcases hlower with ⟨ε, hε, hlow⟩
  rcases Filter.eventually_atTop.mp hlow with ⟨N₁, hN₁⟩
  let τ : ℕ → Formula := fun n => τ₀ (n + N₀)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases hN₀ (n + N₀) (by omega) with ⟨π, hπ, _⟩
    exact isFdProof_sound hπ
  · intro n
    exact (hdepth (n + N₀)).trans hk
  · intro n
    exact (Nat.le_add_right n N₀).trans (hsize (n + N₀))
  · refine ⟨c, Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩⟩
    exact hN₀ (n + N₀) (by omega)
  · refine ⟨ε, hε, Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩⟩
    exact hN₁ (n + N₀) (by omega)

/-- Uniform constant-depth Frege hierarchy separation for even depths `Even d` (with global
tautologyhood discharged unconditionally from eventual `F_{d+1}` provability via `isFdProof_sound`). -/
def H1 : Prop :=
  ∃ k₁ : ℕ, ∀ d : ℕ, k₁ ≤ d → Even d →
    ∃ τ₀ : ℕ → Formula,
      (∀ n, (τ₀ n).depth ≤ k₁) ∧
      (∀ n, n ≤ (τ₀ n).size) ∧
      (∃ c : ℝ, ∀ᶠ n in Filter.atTop, ∃ π : List Sequent, IsFdProof (d + 1) π (τ₀ n) ∧
        (proofSize π : ℝ) ≤ 2 ^ ((Real.logb 2 (τ₀ n).size) ^ c)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ π : List Sequent, IsFdProof d π (τ₀ n) →
        (2 : ℝ) ^ (((τ₀ n).size : ℝ) ^ ε) ≤ proofSize π)

/-- Uniform constant-depth Frege hierarchy separation for odd depths `Odd d` (with global
tautologyhood discharged unconditionally from eventual `F_{d+1}` provability via `isFdProof_sound`). -/
def H2 : Prop :=
  ∃ k₂ : ℕ, ∀ d : ℕ, k₂ ≤ d → Odd d →
    ∃ τ₀ : ℕ → Formula,
      (∀ n, (τ₀ n).depth ≤ k₂) ∧
      (∀ n, n ≤ (τ₀ n).size) ∧
      (∃ c : ℝ, ∀ᶠ n in Filter.atTop, ∃ π : List Sequent, IsFdProof (d + 1) π (τ₀ n) ∧
        (proofSize π : ℝ) ≤ 2 ^ ((Real.logb 2 (τ₀ n).size) ^ c)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ π : List Sequent, IsFdProof d π (τ₀ n) →
        (2 : ℝ) ^ (((τ₀ n).size : ℝ) ^ ε) ≤ proofSize π)

theorem main : H1 → H2 → type_of% @OMA.S_opg_f_d_versus_f_d_1.main := by
  rintro ⟨k₁, h1⟩ ⟨k₂, h2⟩
  refine ⟨max k₁ k₂, fun d hd => ?_⟩
  rcases Nat.even_or_odd d with heven | hodd
  · rcases h1 d ((le_max_left k₁ k₂).trans hd) heven with ⟨τ₀, hdepth, hsize, hupper, hlower⟩
    exact upgrade_from_eventually (le_max_left k₁ k₂) hdepth hsize hupper hlower
  · rcases h2 d ((le_max_right k₁ k₂).trans hd) hodd with ⟨τ₀, hdepth, hsize, hupper, hlower⟩
    exact upgrade_from_eventually (le_max_right k₁ k₂) hdepth hsize hupper hlower

end OMA.R_opg_f_d_versus_f_d_1_R1
