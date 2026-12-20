import OMAStatements.S_mo_477609

open OMA.S_mo_477609

/-!
# Complete First-Principles Proof for MO-477609 (Läuchli's "Intermediate Thing")

Proves all six parts of `OMA.S_mo_477609.main` directly from `Mathlib.Init`:
1. Exact classical Tarski equivalence of `∀ p ∃ Θ ∈ p[A]` and classical soundness of `LauchliInterm`.
2. Full soundness of Hilbert-style `IQC` (via environment-tracked open realizability) and MP closure.
3. Disjunction Property (`DP`) and Existence Property (`EP`).
4. Proof-irrelevance of negative formulas, classical collapse on negative formulas, `DNS`,
   generalized `KP_H`, generalized `IP_H`, general Constant Domain `CD`, and general Scott's Axiom.
5. Kripke semantics, Kripke soundness of `IQC`, and finite Kripke countermodels refuting
   `cdFormula` and `kpFormula` in `IQC`.
6. Classical validity and `LauchliInterm` refutations for `LEM`, `WLEM`, `DNE`, Peirce's Law,
   and Dummett's Linearity.
-/

/-! ### Section 1: Default proofs and exact classical Tarski equivalence -/

private def defaultProof : (A : Form) → ProofSpace A
  | Form.bot => (0 : Nat)
  | Form.atom _ _ => (0 : Nat)
  | Form.and A B => (defaultProof A, defaultProof B)
  | Form.or A _ => Sum.inl (defaultProof A)
  | Form.imp _ B => fun _ => defaultProof B
  | Form.all _ A => fun _ => defaultProof A
  | Form.ex _ A => (0, defaultProof A)

private def tarskiOf (p : ProofAssign) : TarskiModel :=
  fun r args => ∃ π : Nat, p r args π

private def assignOf (M : TarskiModel) : ProofAssign :=
  fun r args _ => M r args

private lemma tarskiOf_assignOf (M : TarskiModel) : tarskiOf (assignOf M) = M := by
  funext r args
  apply propext
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

private lemma exists_realizes_iff_tarskiSat (p : ProofAssign) (A : Form) :
    ∀ ρ : Env, (∃ θ : ProofSpace A, Realizes p ρ A θ) ↔ TarskiSat (tarskiOf p) ρ A := by
  induction A with
  | bot =>
    intro ρ
    exact ⟨fun ⟨_, h⟩ => h, fun h => False.elim h⟩
  | atom r args =>
    intro ρ
    rfl
  | and A B ihA ihB =>
    intro ρ
    constructor
    · rintro ⟨⟨a, b⟩, ha, hb⟩
      exact ⟨(ihA ρ).mp ⟨a, ha⟩, (ihB ρ).mp ⟨b, hb⟩⟩
    · rintro ⟨hA, hB⟩
      obtain ⟨a, ha⟩ := (ihA ρ).mpr hA
      obtain ⟨b, hb⟩ := (ihB ρ).mpr hB
      exact ⟨(a, b), ha, hb⟩
  | or A B ihA ihB =>
    intro ρ
    constructor
    · rintro ⟨θ, hθ⟩
      cases θ with
      | inl a => exact Or.inl ((ihA ρ).mp ⟨a, hθ⟩)
      | inr b => exact Or.inr ((ihB ρ).mp ⟨b, hθ⟩)
    · rintro (hA | hB)
      · obtain ⟨a, ha⟩ := (ihA ρ).mpr hA
        exact ⟨Sum.inl a, ha⟩
      · obtain ⟨b, hb⟩ := (ihB ρ).mpr hB
        exact ⟨Sum.inr b, hb⟩
  | imp A B ihA ihB =>
    intro ρ
    constructor
    · rintro ⟨f, hf⟩ hA
      obtain ⟨a, ha⟩ := (ihA ρ).mpr hA
      exact (ihB ρ).mp ⟨f a, hf a ha⟩
    · intro hAB
      by_cases hA : TarskiSat (tarskiOf p) ρ A
      · obtain ⟨b, hb⟩ := (ihB ρ).mpr (hAB hA)
        exact ⟨fun _ => b, fun _ _ => hb⟩
      · refine ⟨fun _ => defaultProof B, fun a ha => ?_⟩
        exact False.elim (hA ((ihA ρ).mp ⟨a, ha⟩))
  | all v A ihA =>
    intro ρ
    constructor
    · rintro ⟨f, hf⟩ c
      exact (ihA (updateEnv ρ v c)).mp ⟨f c, hf c⟩
    · intro hall
      have hex : ∀ c : Nat, ∃ θ : ProofSpace A, Realizes p (updateEnv ρ v c) A θ :=
        fun c => (ihA (updateEnv ρ v c)).mpr (hall c)
      exact ⟨fun c => Classical.choose (hex c), fun c => Classical.choose_spec (hex c)⟩
  | ex v A ihA =>
    intro ρ
    constructor
    · rintro ⟨⟨c, a⟩, ha⟩
      exact ⟨c, (ihA (updateEnv ρ v c)).mp ⟨a, ha⟩⟩
    · rintro ⟨c, hA⟩
      obtain ⟨a, ha⟩ := (ihA (updateEnv ρ v c)).mpr hA
      exact ⟨(c, a), ha⟩

private lemma classicalLauchliValid_iff_tarskiValid (A : Form) :
    ClassicalLauchliValid A ↔ TarskiValid A := by
  constructor
  · intro h M ρ
    have h1 := (exists_realizes_iff_tarskiSat (assignOf M) A ρ).mp (h (assignOf M) ρ)
    rw [tarskiOf_assignOf] at h1
    exact h1
  · intro h p ρ
    exact (exists_realizes_iff_tarskiSat p A ρ).mpr (h (tarskiOf p) ρ)

private lemma lauchliInterm_implies_tarskiValid (A : Form) :
    LauchliInterm A → TarskiValid A := by
  rintro ⟨θ, hθ⟩
  exact (classicalLauchliValid_iff_tarskiValid A).mp (fun p ρ => ⟨θ, hθ p ρ⟩)

/-! ### Section 2: Environment agreement, substitution, and `IQC` soundness -/

private lemma list_map_eq_of_freeIn (args : List Nat) (ρ₁ ρ₂ : Env)
    (h : ∀ v : Nat, args.any (fun x => decide (x = v)) = true → ρ₁ v = ρ₂ v) :
    args.map ρ₁ = args.map ρ₂ := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map]
    have ha : ρ₁ a = ρ₂ a := h a (by simp)
    have hrest : rest.map ρ₁ = rest.map ρ₂ := ih (fun v hv => h v (by simp [hv]))
    rw [ha, hrest]

private lemma list_map_substList (v w : Nat) (args : List Nat) (ρ : Env) :
    (substList v w args).map ρ = args.map (updateEnv ρ v (ρ w)) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    change ρ (if a = v then w else a) :: (substList v w rest).map ρ =
      updateEnv ρ v (ρ w) a :: rest.map (updateEnv ρ v (ρ w))
    rw [ih]
    by_cases h : a = v <;> simp [updateEnv, h]

private lemma freeFor_of_not_freeIn (v w : Nat) :
    ∀ A : Form, freeIn v A = false → freeFor v w A = true := by
  intro A
  induction A with
  | bot => intro _; rfl
  | atom _ _ => intro _; rfl
  | and A B ihA ihB =>
    intro hf
    simp only [freeIn, Bool.or_eq_false_iff] at hf
    simp [freeFor, ihA hf.1, ihB hf.2]
  | or A B ihA ihB =>
    intro hf
    simp only [freeIn, Bool.or_eq_false_iff] at hf
    simp [freeFor, ihA hf.1, ihB hf.2]
  | imp A B ihA ihB =>
    intro hf
    simp only [freeIn, Bool.or_eq_false_iff] at hf
    simp [freeFor, ihA hf.1, ihB hf.2]
  | all x A _ =>
    intro hf
    by_cases hxv : x = v
    · simp [freeFor, hxv]
    · simp only [freeIn, if_neg hxv] at hf
      simp [freeFor, hxv, hf]
  | ex x A _ =>
    intro hf
    by_cases hxv : x = v
    · simp [freeFor, hxv]
    · simp only [freeIn, if_neg hxv] at hf
      simp [freeFor, hxv, hf]

private lemma freeIn_substVar_of_freeFor (v w : Nat) :
    ∀ A : Form, freeFor v w A = true → freeIn v A = true →
      freeIn w (substVar v w A) = true := by
  intro A
  induction A with
  | bot => intro _ h; cases h
  | atom r args =>
    intro _ h
    simp only [freeIn, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hxmem, hxv⟩ := h
    subst hxv
    simp only [substVar, freeIn, substList, List.any_map, List.any_eq_true, Function.comp_apply,
      decide_eq_true_eq]
    exact ⟨x, hxmem, by simp⟩
  | and A B ihA ihB =>
    intro hff hf
    simp only [freeFor, Bool.and_eq_true] at hff
    simp only [freeIn, Bool.or_eq_true] at hf
    rcases hf with hA | hB
    · simp [substVar, freeIn, ihA hff.1 hA]
    · simp [substVar, freeIn, ihB hff.2 hB]
  | or A B ihA ihB =>
    intro hff hf
    simp only [freeFor, Bool.and_eq_true] at hff
    simp only [freeIn, Bool.or_eq_true] at hf
    rcases hf with hA | hB
    · simp [substVar, freeIn, ihA hff.1 hA]
    · simp [substVar, freeIn, ihB hff.2 hB]
  | imp A B ihA ihB =>
    intro hff hf
    simp only [freeFor, Bool.and_eq_true] at hff
    simp only [freeIn, Bool.or_eq_true] at hf
    rcases hf with hA | hB
    · simp [substVar, freeIn, ihA hff.1 hA]
    · simp [substVar, freeIn, ihB hff.2 hB]
  | all x A ihA =>
    intro hff hf
    by_cases hxv : x = v
    · simp [freeIn, hxv] at hf
    · simp only [freeIn, if_neg hxv] at hf
      simp only [freeFor, if_neg hxv, hf, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hff
      simp [substVar, if_neg hxv, freeIn, if_neg hff.1, ihA hff.2 hf]
  | ex x A ihA =>
    intro hff hf
    by_cases hxv : x = v
    · simp [freeIn, hxv] at hf
    · simp only [freeIn, if_neg hxv] at hf
      simp only [freeFor, if_neg hxv, hf, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hff
      simp [substVar, if_neg hxv, freeIn, if_neg hff.1, ihA hff.2 hf]

private lemma realizes_env_agree (p : ProofAssign) (A : Form) :
    ∀ (ρ₁ ρ₂ : Env), (∀ v : Nat, freeIn v A = true → ρ₁ v = ρ₂ v) →
      ∀ θ : ProofSpace A, Realizes p ρ₁ A θ ↔ Realizes p ρ₂ A θ := by
  induction A with
  | bot =>
    intro _ _ _ _
    rfl
  | atom r args =>
    intro ρ₁ ρ₂ hag θ
    have hmap := list_map_eq_of_freeIn args ρ₁ ρ₂ hag
    simp only [Realizes, hmap]
  | and A B ihA ihB =>
    intro ρ₁ ρ₂ hag θ
    have hA := ihA ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) θ.1
    have hB := ihB ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) θ.2
    exact ⟨fun ⟨a, b⟩ => ⟨hA.mp a, hB.mp b⟩, fun ⟨a, b⟩ => ⟨hA.mpr a, hB.mpr b⟩⟩
  | or A B ihA ihB =>
    intro ρ₁ ρ₂ hag θ
    cases θ with
    | inl a => exact ihA ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) a
    | inr b => exact ihB ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) b
  | imp A B ihA ihB =>
    intro ρ₁ ρ₂ hag θ
    constructor
    · intro h x hx
      exact (ihB ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) (θ x)).mp
        (h x ((ihA ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) x).mpr hx))
    · intro h x hx
      exact (ihB ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) (θ x)).mpr
        (h x ((ihA ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv])) x).mp hx))
  | all x A ihA =>
    intro ρ₁ ρ₂ hag θ
    constructor
    · intro h c
      refine (ihA (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_ (θ c)).mp (h c)
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])
    · intro h c
      refine (ihA (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_ (θ c)).mpr (h c)
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])
  | ex x A ihA =>
    intro ρ₁ ρ₂ hag θ
    refine ihA (updateEnv ρ₁ x θ.1) (updateEnv ρ₂ x θ.1) ?_ θ.2
    intro v hv
    by_cases hxv : v = x
    · subst hxv; simp [updateEnv]
    · have hne : x ≠ v := fun he => hxv he.symm
      simp only [updateEnv, if_neg hxv]
      exact hag v (by simp [freeIn, hne, hv])

private lemma realizes_eq_form {p : ProofAssign} {ρ : Env} {B C : Form} (h : B = C)
    (θ : ProofSpace C) :
    Realizes p ρ B (Eq.mpr (congrArg ProofSpace h) θ) ↔ Realizes p ρ C θ := by
  subst h; rfl

private lemma realizes_eq_form_mp {p : ProofAssign} {ρ : Env} {B C : Form} (h : B = C)
    (θ : ProofSpace B) :
    Realizes p ρ B θ ↔ Realizes p ρ C (Eq.mp (congrArg ProofSpace h) θ) := by
  subst h; rfl

private lemma eq_mp_mpr_proofSpace {B C : Form} (h : B = C) (x : ProofSpace C) :
    Eq.mp (congrArg ProofSpace h) (Eq.mpr (congrArg ProofSpace h) x) = x := by
  subst h; rfl

private lemma eq_mpr_mp_proofSpace {B C : Form} (h : B = C) (x : ProofSpace B) :
    Eq.mpr (congrArg ProofSpace h) (Eq.mp (congrArg ProofSpace h) x) = x := by
  subst h; rfl

private def substEquiv (v w : Nat) :
    (A : Form) → (ProofSpace A → ProofSpace (substVar v w A)) ×
      (ProofSpace (substVar v w A) → ProofSpace A)
  | Form.bot => (id, id)
  | Form.atom _ _ => (id, id)
  | Form.and A B =>
    let eA := substEquiv v w A
    let eB := substEquiv v w B
    (fun p => (eA.1 p.1, eB.1 p.2), fun p => (eA.2 p.1, eB.2 p.2))
  | Form.or A B =>
    let eA := substEquiv v w A
    let eB := substEquiv v w B
    (fun s => match s with | Sum.inl a => Sum.inl (eA.1 a) | Sum.inr b => Sum.inr (eB.1 b),
     fun s => match s with | Sum.inl a => Sum.inl (eA.2 a) | Sum.inr b => Sum.inr (eB.2 b))
  | Form.imp A B =>
    let eA := substEquiv v w A
    let eB := substEquiv v w B
    (fun f x => eB.1 (f (eA.2 x)), fun g x => eB.2 (g (eA.1 x)))
  | Form.all x A =>
    if h : x = v then
      have hB : substVar v w (Form.all x A) = Form.all x A := by simp [substVar, h]
      (fun f => Eq.mpr (congrArg ProofSpace hB) f,
       fun g => Eq.mp (congrArg ProofSpace hB) g)
    else
      have hB : substVar v w (Form.all x A) = Form.all x (substVar v w A) := by simp [substVar, h]
      let eA := substEquiv v w A
      (fun f => Eq.mpr (congrArg ProofSpace hB) (fun c => eA.1 (f c)),
       fun g c => eA.2 (Eq.mp (congrArg ProofSpace hB) g c))
  | Form.ex x A =>
    if h : x = v then
      have hB : substVar v w (Form.ex x A) = Form.ex x A := by simp [substVar, h]
      (fun p => Eq.mpr (congrArg ProofSpace hB) p,
       fun q => Eq.mp (congrArg ProofSpace hB) q)
    else
      have hB : substVar v w (Form.ex x A) = Form.ex x (substVar v w A) := by simp [substVar, h]
      let eA := substEquiv v w A
      (fun p => Eq.mpr (congrArg ProofSpace hB) (p.1, eA.1 p.2),
       fun q =>
         let q' := Eq.mp (congrArg ProofSpace hB) q
         (q'.1, eA.2 q'.2))

private lemma substEquiv_inv (v w : Nat) :
    ∀ A : Form,
      (∀ x : ProofSpace A, (substEquiv v w A).2 ((substEquiv v w A).1 x) = x) ∧
      (∀ y : ProofSpace (substVar v w A), (substEquiv v w A).1 ((substEquiv v w A).2 y) = y)
  | Form.bot => ⟨fun _ => rfl, fun _ => rfl⟩
  | Form.atom _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | Form.and A B =>
    let ihA := substEquiv_inv v w A
    let ihB := substEquiv_inv v w B
    ⟨fun p => Prod.ext (ihA.1 p.1) (ihB.1 p.2),
     fun q => Prod.ext (ihA.2 q.1) (ihB.2 q.2)⟩
  | Form.or A B =>
    let ihA := substEquiv_inv v w A
    let ihB := substEquiv_inv v w B
    ⟨fun s => match s with | Sum.inl a => congrArg Sum.inl (ihA.1 a) | Sum.inr b => congrArg Sum.inr (ihB.1 b),
     fun s => match s with | Sum.inl a => congrArg Sum.inl (ihA.2 a) | Sum.inr b => congrArg Sum.inr (ihB.2 b)⟩
  | Form.imp A B =>
    let ihA := substEquiv_inv v w A
    let ihB := substEquiv_inv v w B
    ⟨fun f => by funext x; simp only [substEquiv, ihA.1, ihB.1],
     fun g => by funext x; simp only [substEquiv, ihA.2, ihB.2]⟩
  | Form.all x A => by
    by_cases h : x = v
    · have hB : substVar v w (Form.all x A) = Form.all x A := by simp [substVar, h]
      constructor
      · intro f; simp only [substEquiv, dif_pos h]; exact eq_mp_mpr_proofSpace hB f
      · intro g; simp only [substEquiv, dif_pos h]; exact eq_mpr_mp_proofSpace hB g
    · have ihA := substEquiv_inv v w A
      have hB : substVar v w (Form.all x A) = Form.all x (substVar v w A) := by simp [substVar, h]
      constructor
      · intro f
        simp only [substEquiv, dif_neg h]
        funext c
        have hmp := eq_mp_mpr_proofSpace hB (fun d => (substEquiv v w A).1 (f d))
        exact (congrArg (fun g : ProofSpace (Form.all x (substVar v w A)) =>
          (substEquiv v w A).2 (g c)) hmp).trans (ihA.1 (f c))
      · intro g
        simp only [substEquiv, dif_neg h]
        have hfun : (fun c => (substEquiv v w A).1 ((substEquiv v w A).2 (Eq.mp (congrArg ProofSpace hB) g c))) =
            Eq.mp (congrArg ProofSpace hB) g := by
          funext c; exact ihA.2 _
        rw [hfun, eq_mpr_mp_proofSpace hB]
  | Form.ex x A => by
    by_cases h : x = v
    · have hB : substVar v w (Form.ex x A) = Form.ex x A := by simp [substVar, h]
      constructor
      · intro p; simp only [substEquiv, dif_pos h]; exact eq_mp_mpr_proofSpace hB p
      · intro q; simp only [substEquiv, dif_pos h]; exact eq_mpr_mp_proofSpace hB q
    · have ihA := substEquiv_inv v w A
      have hB : substVar v w (Form.ex x A) = Form.ex x (substVar v w A) := by simp [substVar, h]
      constructor
      · intro p
        simp only [substEquiv, dif_neg h]
        have hmp := eq_mp_mpr_proofSpace hB (p.1, (substEquiv v w A).1 p.2)
        exact (congrArg (fun q : ProofSpace (Form.ex x (substVar v w A)) =>
          (q.1, (substEquiv v w A).2 q.2)) hmp).trans (Prod.ext rfl (ihA.1 p.2))
      · intro q
        simp only [substEquiv, dif_neg h]
        have hp : ((Eq.mp (congrArg ProofSpace hB) q).1,
            (substEquiv v w A).1 ((substEquiv v w A).2 (Eq.mp (congrArg ProofSpace hB) q).2)) =
            Eq.mp (congrArg ProofSpace hB) q :=
          Prod.ext rfl (ihA.2 _)
        rw [hp, eq_mpr_mp_proofSpace hB]

private lemma realizes_substEquiv (p : ProofAssign) (v w : Nat) (A : Form) :
    ∀ (ρ : Env), freeFor v w A = true →
      (∀ θ : ProofSpace A,
        Realizes p ρ (substVar v w A) ((substEquiv v w A).1 θ) ↔
          Realizes p (updateEnv ρ v (ρ w)) A θ) ∧
      (∀ θ : ProofSpace (substVar v w A),
        Realizes p ρ (substVar v w A) θ ↔
          Realizes p (updateEnv ρ v (ρ w)) A ((substEquiv v w A).2 θ)) := by
  induction A with
  | bot =>
    intro _ _
    exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | atom r args =>
    intro ρ _
    have hmap := list_map_substList v w args ρ
    constructor
    · intro θ; simp only [substVar, substEquiv, id, Realizes, hmap]
    · intro θ; simp only [substVar, substEquiv, id, Realizes, hmap]
  | and A B ihA ihB =>
    intro ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    obtain ⟨hA1, hA2⟩ := ihA ρ hff.1
    obtain ⟨hB1, hB2⟩ := ihB ρ hff.2
    constructor
    · intro θ
      exact ⟨fun ⟨a, b⟩ => ⟨(hA1 θ.1).mp a, (hB1 θ.2).mp b⟩,
             fun ⟨a, b⟩ => ⟨(hA1 θ.1).mpr a, (hB1 θ.2).mpr b⟩⟩
    · intro θ
      exact ⟨fun ⟨a, b⟩ => ⟨(hA2 θ.1).mp a, (hB2 θ.2).mp b⟩,
             fun ⟨a, b⟩ => ⟨(hA2 θ.1).mpr a, (hB2 θ.2).mpr b⟩⟩
  | or A B ihA ihB =>
    intro ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    obtain ⟨hA1, hA2⟩ := ihA ρ hff.1
    obtain ⟨hB1, hB2⟩ := ihB ρ hff.2
    constructor
    · intro θ
      cases θ with
      | inl a => exact hA1 a
      | inr b => exact hB1 b
    · intro θ
      cases θ with
      | inl a => exact hA2 a
      | inr b => exact hB2 b
  | imp A B ihA ihB =>
    intro ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    obtain ⟨hA1, hA2⟩ := ihA ρ hff.1
    obtain ⟨hB1, hB2⟩ := ihB ρ hff.2
    have hAinv := substEquiv_inv v w A
    constructor
    · intro θ
      constructor
      · intro h x hx
        have h1 := h ((substEquiv v w A).1 x) ((hA1 x).mpr hx)
        dsimp only [substEquiv] at h1
        rw [hAinv.1 x] at h1
        exact (hB1 (θ x)).mp h1
      · intro h x hx
        exact (hB1 (θ ((substEquiv v w A).2 x))).mpr (h ((substEquiv v w A).2 x) ((hA2 x).mp hx))
    · intro θ
      constructor
      · intro h x hx
        exact (hB2 (θ ((substEquiv v w A).1 x))).mp (h ((substEquiv v w A).1 x) ((hA1 x).mpr hx))
      · intro h x hx
        have h1 := h ((substEquiv v w A).2 x) ((hA2 x).mp hx)
        dsimp only [substEquiv] at h1
        rw [hAinv.2 x] at h1
        exact (hB2 (θ x)).mpr h1
  | all x A ihA =>
    intro ρ hff
    by_cases hxv : x = v
    · subst hxv
      have hB : substVar x w (Form.all x A) = Form.all x A := by simp [substVar]
      have hupd : ∀ c : Nat, updateEnv (updateEnv ρ x (ρ w)) x c = updateEnv ρ x c := by
        intro c; funext u; by_cases hu : u = x <;> simp [updateEnv, hu]
      constructor
      · intro θ
        simp only [substEquiv, dite_true]
        refine (realizes_eq_form hB θ).trans ?_
        constructor
        · intro h c; rw [hupd c]; exact h c
        · intro h c; have hc := h c; rw [hupd c] at hc; exact hc
      · intro θ
        simp only [substEquiv, dite_true]
        refine (realizes_eq_form_mp hB θ).trans ?_
        constructor
        · intro h c; rw [hupd c]; exact h c
        · intro h c; have hc := h c; rw [hupd c] at hc; exact hc
    · have hB : substVar v w (Form.all x A) = Form.all x (substVar v w A) := by simp [substVar, hxv]
      have hffA : freeFor v w A = true := by
        cases hfv : freeIn v A with
        | false => exact freeFor_of_not_freeIn v w A hfv
        | true =>
          simp only [freeFor, if_neg hxv, hfv, ite_true, Bool.and_eq_true] at hff
          exact hff.2
      have hagree : ∀ (c : Nat) (a : ProofSpace A),
          Realizes p (updateEnv (updateEnv ρ x c) v (updateEnv ρ x c w)) A a ↔
            Realizes p (updateEnv (updateEnv ρ v (ρ w)) x c) A a := by
        intro c a
        refine realizes_env_agree p A _ _ ?_ a
        intro u hu
        by_cases hux : u = x
        · subst hux; simp [updateEnv, hxv]
        · by_cases huv : u = v
          · subst huv
            simp only [freeFor, if_neg hxv, hu, ite_true, Bool.and_eq_true,
              decide_eq_true_eq] at hff
            have hwx : w ≠ x := fun he => hff.1 he.symm
            simp [updateEnv, hux, hwx]
          · simp [updateEnv, hux, huv]
      constructor
      · intro θ
        simp only [substEquiv, dif_neg hxv]
        refine (realizes_eq_form hB (fun c => (substEquiv v w A).1 (θ c))).trans ?_
        constructor
        · intro h c; exact (hagree c (θ c)).mp (((ihA (updateEnv ρ x c) hffA).1 (θ c)).mp (h c))
        · intro h c; exact ((ihA (updateEnv ρ x c) hffA).1 (θ c)).mpr ((hagree c (θ c)).mpr (h c))
      · intro θ
        simp only [substEquiv, dif_neg hxv]
        refine (realizes_eq_form_mp hB θ).trans ?_
        constructor
        · intro h c
          exact (hagree c _).mp (((ihA (updateEnv ρ x c) hffA).2 _).mp (h c))
        · intro h c
          exact ((ihA (updateEnv ρ x c) hffA).2 _).mpr ((hagree c _).mpr (h c))
  | ex x A ihA =>
    intro ρ hff
    by_cases hxv : x = v
    · subst hxv
      have hB : substVar x w (Form.ex x A) = Form.ex x A := by simp [substVar]
      have hupd : ∀ c : Nat, updateEnv (updateEnv ρ x (ρ w)) x c = updateEnv ρ x c := by
        intro c; funext u; by_cases hu : u = x <;> simp [updateEnv, hu]
      constructor
      · intro θ
        simp only [substEquiv, dite_true]
        refine (realizes_eq_form hB θ).trans ?_
        simp only [Realizes, hupd θ.1]
      · intro θ
        simp only [substEquiv, dite_true]
        refine (realizes_eq_form_mp hB θ).trans ?_
        simp only [Realizes, hupd (Eq.mp (congrArg ProofSpace hB) θ).1]
    · have hB : substVar v w (Form.ex x A) = Form.ex x (substVar v w A) := by simp [substVar, hxv]
      have hffA : freeFor v w A = true := by
        cases hfv : freeIn v A with
        | false => exact freeFor_of_not_freeIn v w A hfv
        | true =>
          simp only [freeFor, if_neg hxv, hfv, ite_true, Bool.and_eq_true] at hff
          exact hff.2
      have hagree : ∀ (c : Nat) (a : ProofSpace A),
          Realizes p (updateEnv (updateEnv ρ x c) v (updateEnv ρ x c w)) A a ↔
            Realizes p (updateEnv (updateEnv ρ v (ρ w)) x c) A a := by
        intro c a
        refine realizes_env_agree p A _ _ ?_ a
        intro u hu
        by_cases hux : u = x
        · subst hux; simp [updateEnv, hxv]
        · by_cases huv : u = v
          · subst huv
            simp only [freeFor, if_neg hxv, hu, ite_true, Bool.and_eq_true,
              decide_eq_true_eq] at hff
            have hwx : w ≠ x := fun he => hff.1 he.symm
            simp [updateEnv, hux, hwx]
          · simp [updateEnv, hux, huv]
      constructor
      · intro θ
        simp only [substEquiv, dif_neg hxv]
        refine (realizes_eq_form hB (θ.1, (substEquiv v w A).1 θ.2)).trans ?_
        exact ((ihA (updateEnv ρ x θ.1) hffA).1 θ.2).trans (hagree θ.1 θ.2)
      · intro θ
        simp only [substEquiv, dif_neg hxv]
        refine (realizes_eq_form_mp hB θ).trans ?_
        exact ((ihA (updateEnv ρ x (Eq.mp (congrArg ProofSpace hB) θ).1) hffA).2 _).trans
          (hagree _ _)

private def restrictEnv (A : Form) (ρ : Env) : Env :=
  fun v => if freeIn v A then ρ v else 0

private def OpenRealizable (A : Form) : Prop :=
  ∃ θ : Env → ProofSpace A,
    (∀ ρ₁ ρ₂ : Env, (∀ v : Nat, freeIn v A = true → ρ₁ v = ρ₂ v) → θ ρ₁ = θ ρ₂) ∧
    ∀ (p : ProofAssign) (ρ : Env), Realizes p ρ A (θ ρ)

private lemma openRealizable_const {A : Form} (θ : ProofSpace A)
    (h : ∀ (p : ProofAssign) (ρ : Env), Realizes p ρ A θ) : OpenRealizable A :=
  ⟨fun _ => θ, fun _ _ _ => rfl, h⟩

private lemma iqc_sound_open {A : Form} (h : IQC A) : OpenRealizable A := by
  induction h with
  | axK A B =>
    exact openRealizable_const (fun a _ => a) (fun _ _ _ ha _ _ => ha)
  | axS A B C =>
    exact openRealizable_const (fun f g a => f a (g a))
      (fun _ _ _ hf g hg a ha => hf a ha (g a) (hg a ha))
  | axAndI A B =>
    exact openRealizable_const (fun a b => (a, b)) (fun _ _ _ ha _ hb => ⟨ha, hb⟩)
  | axAndEL A B =>
    exact openRealizable_const (fun ab => ab.1) (fun _ _ _ hab => hab.1)
  | axAndER A B =>
    exact openRealizable_const (fun ab => ab.2) (fun _ _ _ hab => hab.2)
  | axOrIL A B =>
    exact openRealizable_const Sum.inl (fun _ _ _ ha => ha)
  | axOrIR A B =>
    exact openRealizable_const Sum.inr (fun _ _ _ hb => hb)
  | axOrE A B C =>
    refine openRealizable_const
      (fun f g s => match s with | Sum.inl a => f a | Sum.inr b => g b) ?_
    intro p ρ f hf g hg s hs
    cases s with
    | inl a => exact hf a hs
    | inr b => exact hg b hs
  | axBotE A =>
    exact openRealizable_const (fun _ => defaultProof A) (fun _ _ _ hbot => False.elim hbot)
  | axAllDist v A B =>
    exact openRealizable_const (fun f g c => f c (g c))
      (fun _ _ _ hf g hg c => hf c (g c) (hg c))
  | axAllVac v A hfree =>
    refine openRealizable_const (fun a _ => a) ?_
    intro p ρ a ha c
    refine (realizes_env_agree p A ρ (updateEnv ρ v c) ?_ a).mp ha
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  | axAllElim v w A hff =>
    cases hfv : freeIn v A with
    | false =>
      refine openRealizable_const (fun f => (substEquiv v w A).1 (f 0)) ?_
      intro p ρ f hf
      refine ((realizes_substEquiv p v w A ρ hff).1 (f 0)).mpr ?_
      refine (realizes_env_agree p A (updateEnv ρ v 0) (updateEnv ρ v (ρ w)) ?_ (f 0)).mp (hf 0)
      intro u hu
      have huv : u ≠ v := fun he => by subst he; rw [hfv] at hu; cases hu
      simp [updateEnv, huv]
    | true =>
      refine ⟨fun ρ f => (substEquiv v w A).1 (f (ρ w)), ?_, ?_⟩
      · intro ρ₁ ρ₂ hag
        have hw : freeIn w (substVar v w A) = true := freeIn_substVar_of_freeFor v w A hff hfv
        have hρw : ρ₁ w = ρ₂ w := hag w (by simp [freeIn, hw])
        dsimp only
        rw [hρw]
      · intro p ρ f hf
        exact ((realizes_substEquiv p v w A ρ hff).1 (f (ρ w))).mpr (hf (ρ w))
  | axExIntro v w A hff =>
    cases hfv : freeIn v A with
    | false =>
      refine openRealizable_const (fun x => (0, (substEquiv v w A).2 x)) ?_
      intro p ρ x hx
      have h1 := ((realizes_substEquiv p v w A ρ hff).2 x).mp hx
      refine (realizes_env_agree p A (updateEnv ρ v (ρ w)) (updateEnv ρ v 0) ?_ _).mp h1
      intro u hu
      have huv : u ≠ v := fun he => by subst he; rw [hfv] at hu; cases hu
      simp [updateEnv, huv]
    | true =>
      refine ⟨fun ρ x => (ρ w, (substEquiv v w A).2 x), ?_, ?_⟩
      · intro ρ₁ ρ₂ hag
        have hw : freeIn w (substVar v w A) = true := freeIn_substVar_of_freeFor v w A hff hfv
        have hρw : ρ₁ w = ρ₂ w := hag w (by simp [freeIn, hw])
        dsimp only
        rw [hρw]
      · intro p ρ x hx
        exact ((realizes_substEquiv p v w A ρ hff).2 x).mp hx
  | axExElim v A B hfree =>
    refine openRealizable_const (fun f ex => f ex.1 ex.2) ?_
    intro p ρ f hf ex hex
    have h1 := hf ex.1 ex.2 hex
    refine (realizes_env_agree p B (updateEnv ρ v ex.1) ρ ?_ (f ex.1 ex.2)).mp h1
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  | @mp A B _ _ ihImp ihA =>
    obtain ⟨θImp, _, hImp⟩ := ihImp
    obtain ⟨θA, _, hA⟩ := ihA
    refine ⟨fun ρ => θImp (restrictEnv B ρ) (θA (restrictEnv B ρ)), ?_, ?_⟩
    · intro ρ₁ ρ₂ hag
      have hres : restrictEnv B ρ₁ = restrictEnv B ρ₂ := by
        funext v
        unfold restrictEnv
        cases hfv : freeIn v B with
        | false => rfl
        | true => exact hag v hfv
      dsimp only
      rw [hres]
    · intro p ρ
      have h1 := hImp p (restrictEnv B ρ) (θA (restrictEnv B ρ)) (hA p (restrictEnv B ρ))
      refine (realizes_env_agree p B (restrictEnv B ρ) ρ ?_ _).mp h1
      intro v hv
      simp [restrictEnv, hv]
  | @gen v A _ ih =>
    obtain ⟨θ, hdep, hreal⟩ := ih
    refine ⟨fun ρ c => θ (updateEnv ρ v c), ?_, ?_⟩
    · intro ρ₁ ρ₂ hag
      funext c
      refine hdep (updateEnv ρ₁ v c) (updateEnv ρ₂ v c) ?_
      intro u hu
      by_cases huv : u = v
      · subst huv; simp [updateEnv]
      · have hvu : v ≠ u := fun he => huv he.symm
        simp only [updateEnv, if_neg huv]
        exact hag u (by simp [freeIn, hvu, hu])
    · intro p ρ c
      exact hreal p (updateEnv ρ v c)

private lemma iqc_sound_closed {A : Form} (hcl : Closed A) (h : IQC A) : LauchliInterm A := by
  obtain ⟨θ, hdep, hreal⟩ := iqc_sound_open h
  refine ⟨θ (fun _ => 0), fun p ρ => ?_⟩
  have heq : θ (fun _ => 0) = θ ρ := by
    refine hdep (fun _ => 0) ρ ?_
    intro v hv
    rw [hcl v] at hv
    cases hv
  rw [heq]
  exact hreal p ρ

private lemma lauchliInterm_mp {A B : Form} (hAB : LauchliInterm (Form.imp A B))
    (hA : LauchliInterm A) : LauchliInterm B := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨a, ha⟩ := hA
  exact ⟨f a, fun p ρ => hf p ρ a (ha p ρ)⟩

/-! ### Section 3: Disjunction Property and Existence Property -/

private lemma lauchliInterm_dp {A B : Form} (h : LauchliInterm (Form.or A B)) :
    LauchliInterm A ∨ LauchliInterm B := by
  obtain ⟨θ, hθ⟩ := h
  cases θ with
  | inl a => exact Or.inl ⟨a, hθ⟩
  | inr b => exact Or.inr ⟨b, hθ⟩

private lemma lauchliInterm_ep {v : Nat} {A : Form} (h : LauchliInterm (Form.ex v A)) :
    ∃ c : Nat, ∃ θ : ProofSpace A, ∀ (p : ProofAssign) (ρ : Env),
      Realizes p (updateEnv ρ v c) A θ := by
  obtain ⟨⟨c, a⟩, hca⟩ := h
  exact ⟨c, a, hca⟩

/-! ### Section 4: Negative formulas, classical collapse, DNS, KP, IP, CD, and Scott -/

private lemma isNegative_dichotomy {A : Form} (hneg : IsNegative A) :
    ∀ (p : ProofAssign) (ρ : Env),
      (∀ θ : ProofSpace A, ¬ Realizes p ρ A θ) ∨ (∀ θ : ProofSpace A, Realizes p ρ A θ) := by
  induction hneg with
  | bot =>
    intro _ _
    exact Or.inl (fun _ h => h)
  | imp A B _ ihB =>
    intro p ρ
    rcases ihB p ρ with hBno | hByes
    · by_cases hA : ∃ a : ProofSpace A, Realizes p ρ A a
      · obtain ⟨a, ha⟩ := hA
        exact Or.inl (fun f hf => hBno (f a) (hf a ha))
      · refine Or.inr (fun f a ha => ?_)
        exact False.elim (hA ⟨a, ha⟩)
    · exact Or.inr (fun f a _ => hByes (f a))
  | and A B _ _ ihA ihB =>
    intro p ρ
    rcases ihA p ρ with hAno | hAyes
    · exact Or.inl (fun ab hab => hAno ab.1 hab.1)
    · rcases ihB p ρ with hBno | hByes
      · exact Or.inl (fun ab hab => hBno ab.2 hab.2)
      · exact Or.inr (fun ab => ⟨hAyes ab.1, hByes ab.2⟩)
  | all v A _ ihA =>
    intro p ρ
    by_cases hex : ∃ c : Nat, ∀ a : ProofSpace A, ¬ Realizes p (updateEnv ρ v c) A a
    · obtain ⟨c, hc⟩ := hex
      exact Or.inl (fun f hf => hc (f c) (hf c))
    · refine Or.inr (fun f c => ?_)
      rcases ihA p (updateEnv ρ v c) with hno | hyes
      · exact False.elim (hex ⟨c, hno⟩)
      · exact hyes (f c)

private lemma isNegative_lauchliInterm_iff_tarskiValid {A : Form} (hneg : IsNegative A) :
    LauchliInterm A ↔ TarskiValid A := by
  constructor
  · exact lauchliInterm_implies_tarskiValid A
  · intro htv
    refine ⟨defaultProof A, fun p ρ => ?_⟩
    obtain ⟨θ, hθ⟩ := (classicalLauchliValid_iff_tarskiValid A).mpr htv p ρ
    rcases isNegative_dichotomy hneg p ρ with hno | hyes
    · exact False.elim (hno θ hθ)
    · exact hyes (defaultProof A)

private lemma dns_in_lauchliInterm (v : Nat) (A : Form) :
    LauchliInterm (Form.imp (Form.all v (neg (neg A))) (neg (neg (Form.all v A)))) := by
  have hneg : IsNegative (Form.imp (Form.all v (neg (neg A))) (neg (neg (Form.all v A)))) :=
    IsNegative.imp _ _ (IsNegative.imp _ _ IsNegative.bot)
  refine (isNegative_lauchliInterm_iff_tarskiValid hneg).mpr ?_
  intro M ρ hall hnotall
  apply hnotall
  intro c
  by_cases hc : TarskiSat M (updateEnv ρ v c) A
  · exact hc
  · exact False.elim (hall c hc)

private lemma kp_general_in_lauchliInterm (H B C : Form) (hneg : IsNegative H) :
    LauchliInterm (Form.imp (Form.imp H (Form.or B C))
      (Form.or (Form.imp H B) (Form.imp H C))) := by
  refine ⟨fun Φ =>
    match Φ (defaultProof H) with
    | Sum.inl b => Sum.inl (fun _ => b)
    | Sum.inr c => Sum.inr (fun _ => c), ?_⟩
  intro p ρ Φ hΦ
  cases hval : Φ (defaultProof H) with
  | inl b =>
    simp only [hval, Realizes]
    intro x hx
    rcases isNegative_dichotomy hneg p ρ with hno | hyes
    · exact False.elim (hno x hx)
    · have hres := hΦ (defaultProof H) (hyes (defaultProof H))
      rw [hval] at hres
      exact hres
  | inr c =>
    simp only [hval, Realizes]
    intro x hx
    rcases isNegative_dichotomy hneg p ρ with hno | hyes
    · exact False.elim (hno x hx)
    · have hres := hΦ (defaultProof H) (hyes (defaultProof H))
      rw [hval] at hres
      exact hres

private lemma ip_general_in_lauchliInterm (v : Nat) (H B : Form)
    (hneg : IsNegative H) (hfree : freeIn v H = false) :
    LauchliInterm (Form.imp (Form.imp H (Form.ex v B)) (Form.ex v (Form.imp H B))) := by
  refine ⟨fun Φ =>
    let res := Φ (defaultProof H)
    (res.1, fun _ => res.2), ?_⟩
  intro p ρ Φ hΦ x hx
  have hx' : Realizes p ρ H x := by
    refine (realizes_env_agree p H (updateEnv ρ v (Φ (defaultProof H)).1) ρ ?_ x).mp hx
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  rcases isNegative_dichotomy hneg p ρ with hno | hyes
  · exact False.elim (hno x hx')
  · exact hΦ (defaultProof H) (hyes (defaultProof H))

open Classical in
private noncomputable def cdRealizer (A B : Form)
    (f : Nat → Sum (ProofSpace A) (ProofSpace B)) :
    Sum (Nat → ProofSpace A) (ProofSpace B) :=
  if h : ∃ c : Nat, ∃ b : ProofSpace B, f c = Sum.inr b then
    Sum.inr (Classical.choose (Classical.choose_spec h))
  else
    Sum.inl (fun c =>
      match f c with
      | Sum.inl a => a
      | Sum.inr _ => defaultProof A)

open Classical in
private lemma cd_general_in_lauchliInterm (v : Nat) (A B : Form) (hfree : freeIn v B = false) :
    LauchliInterm (Form.imp (Form.all v (Form.or A B)) (Form.or (Form.all v A) B)) := by
  refine ⟨cdRealizer A B, ?_⟩
  intro p ρ f hf
  unfold cdRealizer
  split
  · rename_i hex
    let c := Classical.choose hex
    let b := Classical.choose (Classical.choose_spec hex)
    have hfc : f c = Sum.inr b := Classical.choose_spec (Classical.choose_spec hex)
    have h1 := hf c
    rw [hfc] at h1
    refine (realizes_env_agree p B (updateEnv ρ v c) ρ ?_ b).mp h1
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  · rename_i hno
    intro c
    have h1 := hf c
    cases hfc : f c with
    | inl a =>
      dsimp only
      rw [hfc]
      rw [hfc] at h1
      exact h1
    | inr b =>
      exact False.elim (hno ⟨c, b, hfc⟩)

open Classical in
private noncomputable def scottRealizer (A : Form)
    (Φ : ((ProofSpace (neg (neg A)) → ProofSpace A) → Sum (ProofSpace A) (ProofSpace (neg A)))) :
    Sum (ProofSpace (neg (neg A))) (ProofSpace (neg A)) :=
  if ∃ x : ProofSpace A, ∃ q : ProofSpace A, Φ (fun _ => x) = Sum.inl q then
    Sum.inl (defaultProof (neg (neg A)))
  else
    Sum.inr (defaultProof (neg A))

open Classical in
private lemma scott_general_in_lauchliInterm (A : Form) :
    LauchliInterm (Form.imp
      (Form.imp (Form.imp (neg (neg A)) A) (Form.or A (neg A)))
      (Form.or (neg (neg A)) (neg A))) := by
  refine ⟨scottRealizer A, ?_⟩
  intro p ρ Φ hΦ
  unfold scottRealizer
  split
  · rename_i hex
    obtain ⟨x, q, hqx⟩ := hex
    intro g hg
    have hconst : Realizes p ρ (Form.imp (neg (neg A)) A) (fun _ => x) := by
      intro u hu
      exact False.elim (hu g hg)
    have hres := hΦ (fun _ => x) hconst
    rw [hqx] at hres
    exact hg q hres
  · rename_i hno
    intro x hx
    cases hfx : Φ (fun _ => x) with
    | inl q =>
      exact False.elim (hno ⟨x, q, hfx⟩)
    | inr g =>
      have hconst : Realizes p ρ (Form.imp (neg (neg A)) A) (fun _ => x) :=
        fun _ _ => hx
      have hres := hΦ (fun _ => x) hconst
      rw [hfx] at hres
      exact hres x hx

/-! ### Section 5: Kripke soundness of `IQC` and strict separation `IQC ⊊ LauchliInterm` -/

private structure KripkeModel where
  W : Type
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ w₁ w₂ w₃, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  D : W → Nat → Prop
  D_mono : ∀ w₁ w₂ c, le w₁ w₂ → D w₁ c → D w₂ c
  D_nonempty : ∀ w, ∃ c, D w c
  V : W → Nat → List Nat → Prop
  V_mono : ∀ w₁ w₂ r args, le w₁ w₂ → V w₁ r args → V w₂ r args

private def KripkeForces (K : KripkeModel) : K.W → Env → Form → Prop
  | _, _, Form.bot => False
  | w, ρ, Form.atom r args => K.V w r (args.map ρ)
  | w, ρ, Form.and A B => KripkeForces K w ρ A ∧ KripkeForces K w ρ B
  | w, ρ, Form.or A B => KripkeForces K w ρ A ∨ KripkeForces K w ρ B
  | w, ρ, Form.imp A B =>
      ∀ w', K.le w w' → KripkeForces K w' ρ A → KripkeForces K w' ρ B
  | w, ρ, Form.all v A =>
      ∀ w', K.le w w' → ∀ c, K.D w' c → KripkeForces K w' (updateEnv ρ v c) A
  | w, ρ, Form.ex v A =>
      ∃ c, K.D w c ∧ KripkeForces K w (updateEnv ρ v c) A

private lemma kripkeForces_mono (K : KripkeModel) (A : Form) :
    ∀ (w₁ w₂ : K.W) (ρ : Env), K.le w₁ w₂ → KripkeForces K w₁ ρ A → KripkeForces K w₂ ρ A := by
  induction A with
  | bot => intro _ _ _ _ h; exact h
  | atom r args => intro w₁ w₂ ρ hle h; exact K.V_mono w₁ w₂ r (args.map ρ) hle h
  | and A B ihA ihB =>
    intro w₁ w₂ ρ hle ⟨hA, hB⟩
    exact ⟨ihA w₁ w₂ ρ hle hA, ihB w₁ w₂ ρ hle hB⟩
  | or A B ihA ihB =>
    intro w₁ w₂ ρ hle h
    rcases h with hA | hB
    · exact Or.inl (ihA w₁ w₂ ρ hle hA)
    · exact Or.inr (ihB w₁ w₂ ρ hle hB)
  | imp A B _ _ =>
    intro w₁ w₂ ρ hle h w₃ hle' hA
    exact h w₃ (K.le_trans w₁ w₂ w₃ hle hle') hA
  | all v A _ =>
    intro w₁ w₂ ρ hle h w₃ hle' c hc
    exact h w₃ (K.le_trans w₁ w₂ w₃ hle hle') c hc
  | ex v A ihA =>
    intro w₁ w₂ ρ hle ⟨c, hc, hA⟩
    exact ⟨c, K.D_mono w₁ w₂ c hle hc, ihA w₁ w₂ (updateEnv ρ v c) hle hA⟩

private lemma kripkeForces_env_agree (K : KripkeModel) (A : Form) :
    ∀ (w : K.W) (ρ₁ ρ₂ : Env), (∀ v : Nat, freeIn v A = true → ρ₁ v = ρ₂ v) →
      (KripkeForces K w ρ₁ A ↔ KripkeForces K w ρ₂ A) := by
  induction A with
  | bot => intro _ _ _ _; rfl
  | atom r args =>
    intro w ρ₁ ρ₂ hag
    have hmap := list_map_eq_of_freeIn args ρ₁ ρ₂ hag
    simp only [KripkeForces, hmap]
  | and A B ihA ihB =>
    intro w ρ₁ ρ₂ hag
    have hA := ihA w ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))
    have hB := ihB w ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))
    exact ⟨fun ⟨a, b⟩ => ⟨hA.mp a, hB.mp b⟩, fun ⟨a, b⟩ => ⟨hA.mpr a, hB.mpr b⟩⟩
  | or A B ihA ihB =>
    intro w ρ₁ ρ₂ hag
    have hA := ihA w ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))
    have hB := ihB w ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))
    exact ⟨fun h => h.elim (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)),
           fun h => h.elim (fun a => Or.inl (hA.mpr a)) (fun b => Or.inr (hB.mpr b))⟩
  | imp A B ihA ihB =>
    intro w ρ₁ ρ₂ hag
    constructor
    · intro h w' hle hA
      exact (ihB w' ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))).mp
        (h w' hle ((ihA w' ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))).mpr hA))
    · intro h w' hle hA
      exact (ihB w' ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))).mpr
        (h w' hle ((ihA w' ρ₁ ρ₂ (fun v hv => hag v (by simp [freeIn, hv]))).mp hA))
  | all x A ihA =>
    intro w ρ₁ ρ₂ hag
    constructor
    · intro h w' hle c hc
      refine (ihA w' (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_).mp (h w' hle c hc)
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])
    · intro h w' hle c hc
      refine (ihA w' (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_).mpr (h w' hle c hc)
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])
  | ex x A ihA =>
    intro w ρ₁ ρ₂ hag
    constructor
    · rintro ⟨c, hc, hA⟩
      refine ⟨c, hc, (ihA w (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_).mp hA⟩
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])
    · rintro ⟨c, hc, hA⟩
      refine ⟨c, hc, (ihA w (updateEnv ρ₁ x c) (updateEnv ρ₂ x c) ?_).mpr hA⟩
      intro v hv
      by_cases hxv : v = x
      · subst hxv; simp [updateEnv]
      · have hne : x ≠ v := fun he => hxv he.symm
        simp only [updateEnv, if_neg hxv]
        exact hag v (by simp [freeIn, hne, hv])

private lemma kripkeForces_substVar (K : KripkeModel) (v wvar : Nat) (A : Form) :
    ∀ (w : K.W) (ρ : Env), freeFor v wvar A = true →
      (KripkeForces K w ρ (substVar v wvar A) ↔
        KripkeForces K w (updateEnv ρ v (ρ wvar)) A) := by
  induction A with
  | bot => intro _ _ _; rfl
  | atom r args =>
    intro w ρ _
    have hmap := list_map_substList v wvar args ρ
    simp only [substVar, KripkeForces, hmap]
  | and A B ihA ihB =>
    intro w ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    have hA := ihA w ρ hff.1
    have hB := ihB w ρ hff.2
    exact ⟨fun ⟨a, b⟩ => ⟨hA.mp a, hB.mp b⟩, fun ⟨a, b⟩ => ⟨hA.mpr a, hB.mpr b⟩⟩
  | or A B ihA ihB =>
    intro w ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    have hA := ihA w ρ hff.1
    have hB := ihB w ρ hff.2
    exact ⟨fun h => h.elim (fun a => Or.inl (hA.mp a)) (fun b => Or.inr (hB.mp b)),
           fun h => h.elim (fun a => Or.inl (hA.mpr a)) (fun b => Or.inr (hB.mpr b))⟩
  | imp A B ihA ihB =>
    intro w ρ hff
    simp only [freeFor, Bool.and_eq_true] at hff
    constructor
    · intro h w' hle hA
      exact (ihB w' ρ hff.2).mp (h w' hle ((ihA w' ρ hff.1).mpr hA))
    · intro h w' hle hA
      exact (ihB w' ρ hff.2).mpr (h w' hle ((ihA w' ρ hff.1).mp hA))
  | all x A ihA =>
    intro w ρ hff
    by_cases hxv : x = v
    · subst hxv
      have hupd : ∀ c : Nat, updateEnv (updateEnv ρ x (ρ wvar)) x c = updateEnv ρ x c := by
        intro c; funext u; by_cases hu : u = x <;> simp [updateEnv, hu]
      simp only [substVar, ite_true, KripkeForces, hupd]
    · have hffA : freeFor v wvar A = true := by
        cases hfv : freeIn v A with
        | false => exact freeFor_of_not_freeIn v wvar A hfv
        | true =>
          simp only [freeFor, if_neg hxv, hfv, ite_true, Bool.and_eq_true] at hff
          exact hff.2
      have hagree : ∀ (w' : K.W) (c : Nat),
          KripkeForces K w' (updateEnv (updateEnv ρ x c) v (updateEnv ρ x c wvar)) A ↔
            KripkeForces K w' (updateEnv (updateEnv ρ v (ρ wvar)) x c) A := by
        intro w' c
        refine kripkeForces_env_agree K A w' _ _ ?_
        intro u hu
        by_cases hux : u = x
        · subst hux; simp [updateEnv, hxv]
        · by_cases huv : u = v
          · subst huv
            simp only [freeFor, if_neg hxv, hu, ite_true, Bool.and_eq_true,
              decide_eq_true_eq] at hff
            have hwx : wvar ≠ x := fun he => hff.1 he.symm
            simp [updateEnv, hux, hwx]
          · simp [updateEnv, hux, huv]
      simp only [substVar, if_neg hxv, KripkeForces]
      constructor
      · intro h w' hle c hc
        exact (hagree w' c).mp ((ihA w' (updateEnv ρ x c) hffA).mp (h w' hle c hc))
      · intro h w' hle c hc
        exact (ihA w' (updateEnv ρ x c) hffA).mpr ((hagree w' c).mpr (h w' hle c hc))
  | ex x A ihA =>
    intro w ρ hff
    by_cases hxv : x = v
    · subst hxv
      have hupd : ∀ c : Nat, updateEnv (updateEnv ρ x (ρ wvar)) x c = updateEnv ρ x c := by
        intro c; funext u; by_cases hu : u = x <;> simp [updateEnv, hu]
      simp only [substVar, ite_true, KripkeForces, hupd]
    · have hffA : freeFor v wvar A = true := by
        cases hfv : freeIn v A with
        | false => exact freeFor_of_not_freeIn v wvar A hfv
        | true =>
          simp only [freeFor, if_neg hxv, hfv, ite_true, Bool.and_eq_true] at hff
          exact hff.2
      have hagree : ∀ (c : Nat),
          KripkeForces K w (updateEnv (updateEnv ρ x c) v (updateEnv ρ x c wvar)) A ↔
            KripkeForces K w (updateEnv (updateEnv ρ v (ρ wvar)) x c) A := by
        intro c
        refine kripkeForces_env_agree K A w _ _ ?_
        intro u hu
        by_cases hux : u = x
        · subst hux; simp [updateEnv, hxv]
        · by_cases huv : u = v
          · subst huv
            simp only [freeFor, if_neg hxv, hu, ite_true, Bool.and_eq_true,
              decide_eq_true_eq] at hff
            have hwx : wvar ≠ x := fun he => hff.1 he.symm
            simp [updateEnv, hux, hwx]
          · simp [updateEnv, hux, huv]
      simp only [substVar, if_neg hxv, KripkeForces]
      constructor
      · rintro ⟨c, hc, hA⟩
        exact ⟨c, hc, (hagree c).mp ((ihA w (updateEnv ρ x c) hffA).mp hA)⟩
      · rintro ⟨c, hc, hA⟩
        exact ⟨c, hc, (ihA w (updateEnv ρ x c) hffA).mpr ((hagree c).mpr hA)⟩

private lemma iqc_kripke_sound {A : Form} (h : IQC A) (K : KripkeModel) :
    ∀ (w : K.W) (ρ : Env), (∀ v : Nat, K.D w (ρ v)) → KripkeForces K w ρ A := by
  induction h with
  | axK A B =>
    intro w ρ _ w₁ hle₁ hA w₂ hle₂ _
    exact kripkeForces_mono K A w₁ w₂ ρ hle₂ hA
  | axS A B C =>
    intro w ρ _ w₁ _ hABC w₂ hle₂ hAB w₃ hle₃ hA
    exact hABC w₃ (K.le_trans w₁ w₂ w₃ hle₂ hle₃) hA w₃ (K.le_refl w₃) (hAB w₃ hle₃ hA)
  | axAndI A B =>
    intro w ρ _ w₁ _ hA w₂ hle₂ hB
    exact ⟨kripkeForces_mono K A w₁ w₂ ρ hle₂ hA, hB⟩
  | axAndEL A B =>
    intro w ρ _ w₁ _ hAB
    exact hAB.1
  | axAndER A B =>
    intro w ρ _ w₁ _ hAB
    exact hAB.2
  | axOrIL A B =>
    intro w ρ _ w₁ _ hA
    exact Or.inl hA
  | axOrIR A B =>
    intro w ρ _ w₁ _ hB
    exact Or.inr hB
  | axOrE A B C =>
    intro w ρ _ w₁ _ hAC w₂ hle₂ hBC w₃ hle₃ hAB
    rcases hAB with hA | hB
    · exact hAC w₃ (K.le_trans w₁ w₂ w₃ hle₂ hle₃) hA
    · exact hBC w₃ hle₃ hB
  | axBotE A =>
    intro w ρ _ w₁ _ hbot
    exact False.elim hbot
  | axAllDist v A B =>
    intro w ρ _ w₁ _ hAB w₂ hle₂ hA w₃ hle₃ c hc
    exact hAB w₃ (K.le_trans w₁ w₂ w₃ hle₂ hle₃) c hc w₃ (K.le_refl w₃) (hA w₃ hle₃ c hc)
  | axAllVac v A hfree =>
    intro w ρ _ w₁ _ hA w₂ hle₂ c _
    have hA2 := kripkeForces_mono K A w₁ w₂ ρ hle₂ hA
    refine (kripkeForces_env_agree K A w₂ ρ (updateEnv ρ v c) ?_).mp hA2
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  | axAllElim v wvar A hff =>
    intro w ρ hρ w₁ hle₁ hall
    refine (kripkeForces_substVar K v wvar A w₁ ρ hff).mpr ?_
    exact hall w₁ (K.le_refl w₁) (ρ wvar) (K.D_mono w w₁ (ρ wvar) hle₁ (hρ wvar))
  | axExIntro v wvar A hff =>
    intro w ρ hρ w₁ hle₁ hsub
    refine ⟨ρ wvar, K.D_mono w w₁ (ρ wvar) hle₁ (hρ wvar), ?_⟩
    exact (kripkeForces_substVar K v wvar A w₁ ρ hff).mp hsub
  | axExElim v A B hfree =>
    intro w ρ _ w₁ _ hall w₂ hle₂ ⟨c, hc, hA⟩
    have hB := hall w₂ hle₂ c hc w₂ (K.le_refl w₂) hA
    refine (kripkeForces_env_agree K B w₂ (updateEnv ρ v c) ρ ?_).mp hB
    intro u hu
    have huv : u ≠ v := fun he => by subst he; rw [hfree] at hu; cases hu
    simp [updateEnv, huv]
  | mp _ _ ihImp ihA =>
    intro w ρ hρ
    exact ihImp w ρ hρ w (K.le_refl w) (ihA w ρ hρ)
  | gen v _ ih =>
    intro w ρ hρ w₁ hle₁ c hc
    refine ih w₁ (updateEnv ρ v c) ?_
    intro u
    by_cases huv : u = v
    · subst huv; simp [updateEnv, hc]
    · simp only [updateEnv, if_neg huv]
      exact K.D_mono w w₁ (ρ u) hle₁ (hρ u)

private def cdKripke : KripkeModel where
  W := Bool
  le w₁ w₂ := w₁ = false ∨ w₂ = true
  le_refl w := by cases w <;> simp
  le_trans w₁ w₂ w₃ h₁ h₂ := by
    cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all
  D w c := if w then c = 0 ∨ c = 1 else c = 0
  D_mono w₁ w₂ c hle hc := by
    cases w₁ <;> cases w₂ <;> simp_all
  D_nonempty w := ⟨0, by cases w <;> simp⟩
  V w r args :=
    if r = 3 then args = [0]
    else if r = 1 then w = true ∧ args = []
    else False
  V_mono w₁ w₂ r args hle hv := by
    cases w₁ <;> cases w₂ <;> simp_all

private lemma not_iqc_cdFormula : ¬ IQC cdFormula := by
  intro hiqc
  have hf := iqc_kripke_sound hiqc cdKripke false (fun _ => 0) (fun _ => rfl)
  have hant : KripkeForces cdKripke false (fun _ => 0) (Form.all 0 (Form.or (predR 0) propQ)) := by
    intro w' _ c hc
    cases w' with
    | false =>
      have hc0 : c = 0 := hc
      subst hc0
      exact Or.inl (by simp [KripkeForces, predR, cdKripke, updateEnv])
    | true =>
      exact Or.inr (by simp [KripkeForces, propQ, cdKripke])
  have hcons := hf false (Or.inl rfl) hant
  rcases hcons with hall | hq
  · have h1 := hall true (Or.inr rfl) 1 (Or.inr rfl)
    simp [KripkeForces, predR, cdKripke, updateEnv] at h1
  · simp [KripkeForces, propQ, cdKripke] at hq

private inductive KPWorld where
  | w0
  | w1
  | w2
  | w3
  deriving DecidableEq

private def kpKripke : KripkeModel where
  W := KPWorld
  le x y := x = y ∨ x = KPWorld.w0
  le_refl x := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | rfl
    · exact h₂
    · exact Or.inr rfl
  D _ c := c = 0
  D_mono _ _ _ _ hc := hc
  D_nonempty _ := ⟨0, rfl⟩
  V w r args :=
    (w = KPWorld.w3 ∧ r = 0 ∧ args = []) ∨
    (w = KPWorld.w1 ∧ r = 1 ∧ args = []) ∨
    (w = KPWorld.w2 ∧ r = 2 ∧ args = [])
  V_mono w₁ w₂ r args hle hv := by
    rcases hle with rfl | rfl
    · exact hv
    · rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private lemma not_iqc_kpFormula : ¬ IQC kpFormula := by
  intro hiqc
  have hf := iqc_kripke_sound hiqc kpKripke KPWorld.w0 (fun _ => 0) (fun _ => rfl)
  have hant : KripkeForces kpKripke KPWorld.w0 (fun _ => 0)
      (Form.imp (neg propP) (Form.or propQ propR)) := by
    intro w₁ _ hnp
    cases w₁ with
    | w0 =>
      exact False.elim (hnp KPWorld.w3 (Or.inr rfl) (Or.inl ⟨rfl, rfl, rfl⟩))
    | w1 =>
      exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | w2 =>
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    | w3 =>
      exact False.elim (hnp KPWorld.w3 (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩))
  have hcons := hf KPWorld.w0 (Or.inl rfl) hant
  rcases hcons with hPQ | hPR
  · have hnp2 : KripkeForces kpKripke KPWorld.w2 (fun _ => 0) (neg propP) := by
      intro w' hle hp
      rcases hle with rfl | h0
      · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · cases h
        · cases h
        · exact (by decide : (0 : Nat) ≠ 2) h
      · cases h0
    have hq2 := hPQ KPWorld.w2 (Or.inr rfl) hnp2
    rcases hq2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
    · cases h
    · cases h
    · exact (by decide : (1 : Nat) ≠ 2) h
  · have hnp1 : KripkeForces kpKripke KPWorld.w1 (fun _ => 0) (neg propP) := by
      intro w' hle hp
      rcases hle with rfl | h0
      · rcases hp with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
        · cases h
        · exact (by decide : (0 : Nat) ≠ 1) h
        · cases h
      · cases h0
    have hr1 := hPR KPWorld.w1 (Or.inr rfl) hnp1
    rcases hr1 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · cases h
    · exact (by decide : (2 : Nat) ≠ 1) h
    · cases h

/-! ### Section 6: Strict separation `LauchliInterm ⊊ CPC` -/

private lemma lem_tarskiValid : TarskiValid lemFormula := by
  intro M ρ
  exact Classical.em (M 1 [])

private lemma not_lauchliInterm_lem : ¬ LauchliInterm lemFormula := by
  intro h
  rcases lauchliInterm_dp h with ⟨q, hq⟩ | ⟨f, hf⟩
  · exact hq (fun _ _ _ => False) (fun _ => 0)
  · exact hf (fun _ _ _ => True) (fun _ => 0) (0 : Nat) trivial

private lemma wlem_tarskiValid : TarskiValid wlemFormula := by
  intro M ρ
  exact Classical.em (¬ M 1 [])

private lemma not_lauchliInterm_wlem : ¬ LauchliInterm wlemFormula := by
  intro h
  rcases lauchliInterm_dp h with ⟨f, hf⟩ | ⟨g, hg⟩
  · exact hf (fun _ _ _ => True) (fun _ => 0) (0 : Nat) trivial
  · exact hg (fun _ _ _ => False) (fun _ => 0) (fun (_ : Nat) => (0 : Nat)) (fun _ hx => hx)

private lemma dne_tarskiValid : TarskiValid dneFormula := by
  intro M ρ hnn
  by_cases hq : M 1 []
  · exact hq
  · exact False.elim (hnn hq)

private lemma not_lauchliInterm_dne : ¬ LauchliInterm dneFormula := by
  rintro ⟨θ, hθ⟩
  let f₀ : ProofSpace (neg (neg propQ)) := fun (_ : Nat → Nat) => (0 : Nat)
  let v : Nat := θ f₀
  let p : ProofAssign := fun r _ π => r = 1 ∧ π = v + 1
  have hf₀ : Realizes p (fun _ => 0) (neg (neg propQ)) f₀ := by
    intro g hg
    exact hg (v + 1) ⟨rfl, rfl⟩
  have hres : p 1 [] v := hθ p (fun _ => 0) f₀ hf₀
  have hne : v ≠ v + 1 := Nat.ne_of_lt (Nat.lt_succ_self v)
  exact hne hres.2

private lemma peirce_tarskiValid : TarskiValid peirceFormula := by
  intro M ρ h
  by_cases hp : M 0 []
  · exact hp
  · exact h (fun hp' => False.elim (hp hp'))

private lemma not_lauchliInterm_peirce : ¬ LauchliInterm peirceFormula := by
  rintro ⟨θ, hθ⟩
  let f₀ : ProofSpace (Form.imp (Form.imp propP propQ) propP) := fun (_ : Nat → Nat) => (0 : Nat)
  let v : Nat := θ f₀
  let p : ProofAssign := fun r _ π => r = 0 ∧ π = v + 1
  have hf₀ : Realizes p (fun _ => 0) (Form.imp (Form.imp propP propQ) propP) f₀ := by
    intro g hg
    have hq : p 1 [] (g (v + 1)) := hg (v + 1) ⟨rfl, rfl⟩
    exact False.elim ((by decide : (1 : Nat) ≠ 0) hq.1)
  have hres : p 0 [] v := hθ p (fun _ => 0) f₀ hf₀
  have hne : v ≠ v + 1 := Nat.ne_of_lt (Nat.lt_succ_self v)
  exact hne hres.2

private lemma dummett_tarskiValid : TarskiValid dummettFormula := by
  intro M ρ
  by_cases hp : M 0 []
  · by_cases hq : M 1 []
    · exact Or.inl (fun _ => hq)
    · exact Or.inr (fun hq' => False.elim (hq hq'))
  · exact Or.inl (fun hp' => False.elim (hp hp'))

private lemma not_lauchliInterm_dummett : ¬ LauchliInterm dummettFormula := by
  intro h
  rcases lauchliInterm_dp h with ⟨f, hf⟩ | ⟨g, hg⟩
  · have hq : (1 : Nat) = 0 := hf (fun r _ _ => r = 0) (fun _ => 0) (0 : Nat) rfl
    exact (by decide : (1 : Nat) ≠ 0) hq
  · have hp : (0 : Nat) = 1 := hg (fun r _ _ => r = 1) (fun _ => 0) (0 : Nat) rfl
    exact (by decide : (0 : Nat) ≠ 1) hp

/-! ### Section 7: Final assembly -/

/-- Complete verified proof for MO-477609. -/
theorem OMA.solution : type_of% @OMA.S_mo_477609.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨classicalLauchliValid_iff_tarskiValid, lauchliInterm_implies_tarskiValid⟩
  · exact ⟨fun _ hcl hiqc => iqc_sound_closed hcl hiqc, fun _ _ => lauchliInterm_mp⟩
  · exact ⟨fun _ _ => lauchliInterm_dp, fun _ _ => lauchliInterm_ep⟩
  · refine ⟨fun _ hneg => isNegative_lauchliInterm_iff_tarskiValid hneg,
      dns_in_lauchliInterm,
      kp_general_in_lauchliInterm,
      ip_general_in_lauchliInterm,
      cd_general_in_lauchliInterm,
      scott_general_in_lauchliInterm⟩
  · refine ⟨⟨cd_general_in_lauchliInterm 0 (predR 0) propQ rfl, not_iqc_cdFormula⟩,
      ⟨kp_general_in_lauchliInterm (neg propP) propQ propR (IsNegative.imp _ _ IsNegative.bot),
       not_iqc_kpFormula⟩⟩
  · exact ⟨⟨lem_tarskiValid, not_lauchliInterm_lem⟩,
      ⟨wlem_tarskiValid, not_lauchliInterm_wlem⟩,
      ⟨dne_tarskiValid, not_lauchliInterm_dne⟩,
      ⟨peirce_tarskiValid, not_lauchliInterm_peirce⟩,
      ⟨dummett_tarskiValid, not_lauchliInterm_dummett⟩⟩
