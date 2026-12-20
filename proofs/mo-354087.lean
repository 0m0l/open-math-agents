import OMAStatements.S_mo_354087

namespace OMA.S_mo_354087

/-! ### Part 1: Soundness of the Barwise Infinitary Proof Calculus -/

private lemma consEnv_comp_liftRen {α : Type} (a : α) (ρ : Nat → α) (σ : Nat → Nat) :
    (fun n => consEnv a ρ (liftRen σ n)) = consEnv a (fun n => ρ (σ n)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k => rfl

private lemma sat_renInf (M : Struct) (φ : InfFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M.Dom),
      Sat M ρ (renInf σ φ) ↔ Sat M (fun n => ρ (σ n)) φ := by
  induction φ with
  | eq i j =>
    intro σ ρ; exact Iff.rfl
  | mem i j =>
    intro σ ρ; exact Iff.rfl
  | bot =>
    intro σ ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro σ ρ
    exact ⟨fun h hφ => (ihψ σ ρ).mp (h ((ihφ σ ρ).mpr hφ)),
           fun h hφ => (ihψ σ ρ).mpr (h ((ihφ σ ρ).mp hφ))⟩
  | bigConj f ih =>
    intro σ ρ
    exact ⟨fun h n => (ih n σ ρ).mp (h n),
           fun h n => (ih n σ ρ).mpr (h n)⟩
  | all φ ih =>
    intro σ ρ
    constructor
    · intro h a
      have ha := (ih (liftRen σ) (consEnv a ρ)).mp (h a)
      rw [consEnv_comp_liftRen] at ha
      exact ha
    · intro h a
      apply (ih (liftRen σ) (consEnv a ρ)).mpr
      rw [consEnv_comp_liftRen]
      exact h a

private lemma sat_liftInf (M : Struct) (a : M.Dom) (ρ : Nat → M.Dom) (ψ : InfFormula) :
    Sat M (consEnv a ρ) (liftInf ψ) ↔ Sat M ρ ψ := by
  exact sat_renInf M ψ (fun n => n + 1) (consEnv a ρ)

private lemma subst0_env {α : Type} (ρ : Nat → α) (v : Nat) :
    (fun n => ρ (match n with | 0 => v | k + 1 => k)) = consEnv (ρ v) ρ := by
  funext n
  cases n with
  | zero => rfl
  | succ k => rfl

private lemma sat_subst0Inf (M : Struct) (ρ : Nat → M.Dom) (v : Nat) (φ : InfFormula) :
    Sat M ρ (subst0Inf v φ) ↔ Sat M (consEnv (ρ v) ρ) φ := by
  have h := sat_renInf M φ (fun i => match i with | 0 => v | k + 1 => k) ρ
  rw [subst0_env] at h
  exact h

private lemma provable_sound (A : InfFormula → Prop) {φ : InfFormula}
    (h : Provable A φ) : Valid φ := by
  induction h with
  | axK _ _ =>
    intro M ρ hφ _; exact hφ
  | axS _ _ _ =>
    intro M ρ h1 h2 hφ; exact h1 hφ (h2 hφ)
  | axDNE _ =>
    intro M ρ hnn; exact Classical.byContradiction hnn
  | axEqRefl i _ =>
    intro M ρ; rfl
  | axEqSymm i j _ _ =>
    intro M ρ hij; exact hij.symm
  | axEqTrans i j k _ _ _ =>
    intro M ρ hij hjk; exact hij.trans hjk
  | axEqMemL i j k _ _ _ =>
    intro M ρ hij hik; dsimp only [Sat] at hij hik ⊢; rw [← hij]; exact hik
  | axEqMemR i j k _ _ _ =>
    intro M ρ hij hki; dsimp only [Sat] at hij hki ⊢; rw [← hij]; exact hki
  | axAllInst v _ _ =>
    intro M ρ hall
    exact (sat_subst0Inf M ρ v _).mpr (hall (ρ v))
  | axBigConjElim n _ _ =>
    intro M ρ hbig; exact hbig n
  | mp _ _ ih1 ih2 =>
    intro M ρ; exact ih1 M ρ (ih2 M ρ)
  | allIntro _ _ _ ih =>
    intro M ρ hψ a
    exact ih M (consEnv a ρ) ((sat_liftInf M a ρ _).mpr hψ)
  | bigConjIntro _ _ _ ih =>
    intro M ρ hψ n
    exact ih n M ρ hψ

/-! ### Part 2: Exact `Sigma_1` Proof-Witness Equivalence and Limit-of-Admissibles Closure -/

private lemma provable_to_witness (A : InfFormula → Prop) {φ : InfFormula}
    (h : Provable A φ) : ∃ p, ProofChecks A p φ := by
  induction h with
  | @axK φ ψ hφ hψ =>
    exact ⟨InfProof.axK φ ψ, hφ, hψ, rfl⟩
  | @axS φ ψ χ hφ hψ hχ =>
    exact ⟨InfProof.axS φ ψ χ, hφ, hψ, hχ, rfl⟩
  | @axDNE φ hφ =>
    exact ⟨InfProof.axDNE φ, hφ, rfl⟩
  | axEqRefl i hi =>
    exact ⟨InfProof.axEqRefl i, hi, rfl⟩
  | axEqSymm i j h1 h2 =>
    exact ⟨InfProof.axEqSymm i j, h1, h2, rfl⟩
  | axEqTrans i j k h1 h2 h3 =>
    exact ⟨InfProof.axEqTrans i j k, h1, h2, h3, rfl⟩
  | axEqMemL i j k h1 h2 h3 =>
    exact ⟨InfProof.axEqMemL i j k, h1, h2, h3, rfl⟩
  | axEqMemR i j k h1 h2 h3 =>
    exact ⟨InfProof.axEqMemR i j k, h1, h2, h3, rfl⟩
  | @axAllInst φ v h1 h2 =>
    exact ⟨InfProof.axAllInst φ v, h1, h2, rfl⟩
  | @axBigConjElim f n h1 h2 =>
    exact ⟨InfProof.axBigConjElim f n, h1, h2, rfl⟩
  | @mp φ ψ _ _ ih1 ih2 =>
    rcases ih1 with ⟨p1, hp1⟩
    rcases ih2 with ⟨p2, hp2⟩
    exact ⟨InfProof.mp φ ψ p1 p2, rfl, hp1, hp2⟩
  | @allIntro ψ φ hψ hφ _ ih =>
    rcases ih with ⟨p, hp⟩
    exact ⟨InfProof.allIntro ψ φ p, hψ, hφ, rfl, hp⟩
  | @bigConjIntro ψ f hψ hf _ ih =>
    exact ⟨InfProof.bigConjIntro ψ f (fun n => Classical.choose (ih n)),
      hψ, hf, rfl, fun n => Classical.choose_spec (ih n)⟩

private lemma witness_to_provable (A : InfFormula → Prop) (p : InfProof) :
    ∀ φ, ProofChecks A p φ → Provable A φ := by
  induction p with
  | axK φ ψ =>
    intro g ⟨h1, h2, hg⟩; subst hg; exact Provable.axK h1 h2
  | axS φ ψ χ =>
    intro g ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axS h1 h2 h3
  | axDNE φ =>
    intro g ⟨h1, hg⟩; subst hg; exact Provable.axDNE h1
  | axEqRefl i =>
    intro g ⟨h1, hg⟩; subst hg; exact Provable.axEqRefl i h1
  | axEqSymm i j =>
    intro g ⟨h1, h2, hg⟩; subst hg; exact Provable.axEqSymm i j h1 h2
  | axEqTrans i j k =>
    intro g ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqTrans i j k h1 h2 h3
  | axEqMemL i j k =>
    intro g ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqMemL i j k h1 h2 h3
  | axEqMemR i j k =>
    intro g ⟨h1, h2, h3, hg⟩; subst hg; exact Provable.axEqMemR i j k h1 h2 h3
  | axAllInst φ v =>
    intro g ⟨h1, h2, hg⟩; subst hg; exact Provable.axAllInst v h1 h2
  | axBigConjElim f n =>
    intro g ⟨h1, h2, hg⟩; subst hg; exact Provable.axBigConjElim n h1 h2
  | mp φ ψ p1 p2 ih1 ih2 =>
    intro g ⟨hg, h1, h2⟩; subst hg
    exact Provable.mp (ih1 _ h1) (ih2 _ h2)
  | allIntro ψ φ p ih =>
    intro g ⟨h1, h2, hg, hp⟩; subst hg
    exact Provable.allIntro h1 h2 (ih _ hp)
  | bigConjIntro ψ f ps ih =>
    intro g ⟨h1, h2, hg, hps⟩; subst hg
    exact Provable.bigConjIntro h1 h2 (fun n => ih n _ (hps n))

private lemma provable_iff_witness (A : InfFormula → Prop) (φ : InfFormula) :
    Provable A φ ↔ ∃ p, ProofChecks A p φ :=
  ⟨provable_to_witness A, fun ⟨p, hp⟩ => witness_to_provable A p φ hp⟩

private lemma union_barwise_complete (I : Type) (Fs : I → InfFormula → Prop)
    (hComp : ∀ i, IsBarwiseComplete (Fs i)) (φ : InfFormula) (hMem : ∃ i, Fs i φ) :
    Valid φ ↔ ∃ i p, Fs i φ ∧ ProofChecks (Fs i) p φ := by
  constructor
  · intro hVal
    rcases hMem with ⟨i, hi⟩
    have hProv : Provable (Fs i) φ := (hComp i φ hi).mp hVal
    rcases provable_to_witness (Fs i) hProv with ⟨p, hp⟩
    exact ⟨i, p, hi, hp⟩
  · rintro ⟨i, p, _, hp⟩
    exact provable_sound (Fs i) (witness_to_provable (Fs i) p φ hp)

/-! ### Part 3: Definability Transfer Along First-Order Interpretations -/

private def renFO (σ : Nat → Nat) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq (σ i) (σ j)
  | FOFormula.mem i j => FOFormula.mem (σ i) (σ j)
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (renFO σ φ) (renFO σ ψ)
  | FOFormula.all φ => FOFormula.all (renFO (liftRen σ) φ)

private lemma foSat_renFO (M : Struct) (φ : FOFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M.Dom),
      FOSat M ρ (renFO σ φ) ↔ FOSat M (fun n => ρ (σ n)) φ := by
  induction φ with
  | eq i j => intro σ ρ; exact Iff.rfl
  | mem i j => intro σ ρ; exact Iff.rfl
  | bot => intro σ ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro σ ρ
    exact ⟨fun h hφ => (ihψ σ ρ).mp (h ((ihφ σ ρ).mpr hφ)),
           fun h hφ => (ihψ σ ρ).mpr (h ((ihφ σ ρ).mp hφ))⟩
  | all φ ih =>
    intro σ ρ
    constructor
    · intro h a
      have ha := (ih (liftRen σ) (consEnv a ρ)).mp (h a)
      rw [consEnv_comp_liftRen] at ha
      exact ha
    · intro h a
      apply (ih (liftRen σ) (consEnv a ρ)).mpr
      rw [consEnv_comp_liftRen]
      exact h a

private lemma foSat_closedAt (M : Struct) (φ : FOFormula) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.Dom),
      FOClosedAt k φ → (∀ i, i < k → ρ₁ i = ρ₂ i) →
      (FOSat M ρ₁ φ ↔ FOSat M ρ₂ φ) := by
  induction φ with
  | eq i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ hEq
    dsimp only [FOSat]
    rw [hEq i hi, hEq j hj]
  | mem i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ hEq
    dsimp only [FOSat]
    rw [hEq i hi, hEq j hj]
  | bot =>
    intro _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro k ρ₁ ρ₂ ⟨hφ, hψ⟩ hEq
    have h1 := ihφ k ρ₁ ρ₂ hφ hEq
    have h2 := ihψ k ρ₁ ρ₂ hψ hEq
    exact ⟨fun h x => h2.mp (h (h1.mpr x)), fun h x => h2.mpr (h (h1.mp x))⟩
  | all φ ih =>
    intro k ρ₁ ρ₂ hφ hEq
    constructor
    · intro h a
      apply (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hφ _).mp (h a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact hEq m (Nat.lt_of_succ_lt_succ hi)
    · intro h a
      apply (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hφ _).mpr (h a)
      intro i hi
      cases i with
      | zero => rfl
      | succ m => exact hEq m (Nat.lt_of_succ_lt_succ hi)

private def foAnd (φ ψ : FOFormula) : FOFormula :=
  FOFormula.imp (FOFormula.imp φ (FOFormula.imp ψ FOFormula.bot)) FOFormula.bot

private lemma foSat_foAnd (M : Struct) (ρ : Nat → M.Dom) (φ ψ : FOFormula) :
    FOSat M ρ (foAnd φ ψ) ↔ (FOSat M ρ φ ∧ FOSat M ρ ψ) := by
  dsimp only [foAnd, FOSat]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun hn => h (fun hφ _ => hn hφ)
    · exact Classical.byContradiction fun hn => h (fun _ hψ => hn hψ)
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

private def transFO {M N : Struct} (I : Interp M N) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq i j
  | FOFormula.mem i j => renFO (fun k => match k with | 0 => i | 1 => j | _ => 0) I.relF
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (transFO I φ) (transFO I ψ)
  | FOFormula.all φ => FOFormula.all (FOFormula.imp (renFO (fun _ => 0) I.domF) (transFO I φ))

private lemma foSat_domF_at {M N : Struct} (I : Interp M N) (a : M.Dom) (ρ : Nat → M.Dom) :
    FOSat M (consEnv a ρ) (renFO (fun _ => 0) I.domF) ↔ (∃ x : N.Dom, I.map x = a) := by
  rw [foSat_renFO]
  have hcl : FOSat M (fun _ => consEnv a ρ 0) I.domF ↔
      FOSat M (consEnv a (fun _ => M.d₀)) I.domF := by
    apply foSat_closedAt M I.domF 1 _ _ I.dom_closed
    intro i hi
    cases i with
    | zero => rfl
    | succ m => omega
  rw [hcl, ← I.dom_spec]

private lemma foSat_transFO {M N : Struct} (I : Interp M N) (φ : FOFormula) :
    ∀ ρ : Nat → N.Dom,
      FOSat N ρ φ ↔ FOSat M (fun n => I.map (ρ n)) (transFO I φ) := by
  induction φ with
  | eq i j =>
    intro ρ
    exact ⟨fun h => congrArg I.map h, fun h => I.map_inj _ _ h⟩
  | mem i j =>
    intro ρ
    dsimp only [FOSat, transFO]
    rw [foSat_renFO, I.rel_spec]
    apply foSat_closedAt M I.relF 2 _ _ I.rel_closed
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ m => omega
  | bot =>
    intro ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ
    exact ⟨fun h hφ => (ihψ ρ).mp (h ((ihφ ρ).mpr hφ)),
           fun h hφ => (ihψ ρ).mpr (h ((ihφ ρ).mp hφ))⟩
  | all φ ih =>
    intro ρ
    dsimp only [FOSat, transFO]
    constructor
    · intro h a hdom
      rcases (foSat_domF_at I a _).mp hdom with ⟨x, rfl⟩
      have hcons : consEnv (I.map x) (fun n => I.map (ρ n)) = fun n => I.map (consEnv x ρ n) := by
        funext n; cases n <;> rfl
      rw [hcons]
      exact (ih (consEnv x ρ)).mp (h x)
    · intro h x
      apply (ih (consEnv x ρ)).mpr
      have hcons : (fun n => I.map (consEnv x ρ n)) = consEnv (I.map x) (fun n => I.map (ρ n)) := by
        funext n; cases n <;> rfl
      rw [hcons]
      exact h (I.map x) ((foSat_domF_at I (I.map x) _).mpr ⟨x, rfl⟩)

private lemma interp_definability_transfer (M N : Struct) (I : Interp M N) (S : N.Dom → Prop)
    (hDef : IsDefinable N S) :
    IsDefinable M (fun a => ∃ x : N.Dom, I.map x = a ∧ S x) := by
  rcases hDef with ⟨ψ, p, hψ⟩
  refine ⟨foAnd (renFO (fun _ => 0) I.domF) (transFO I ψ), fun n => I.map (p n), ?_⟩
  intro a
  rw [foSat_foAnd, foSat_domF_at]
  constructor
  · rintro ⟨x, rfl, hSx⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    have hcons : consEnv (I.map x) (fun n => I.map (p n)) = fun n => I.map (consEnv x p n) := by
      funext n; cases n <;> rfl
    rw [hcons]
    exact (foSat_transFO I ψ (consEnv x p)).mp ((hψ x).mp hSx)
  · rintro ⟨⟨x, rfl⟩, hSat⟩
    refine ⟨x, rfl, ?_⟩
    have hcons : consEnv (I.map x) (fun n => I.map (p n)) = fun n => I.map (consEnv x p n) := by
      funext n; cases n <;> rfl
    rw [hcons] at hSat
    exact (hψ x).mpr ((foSat_transFO I ψ (consEnv x p)).mpr hSat)

/-! ### Part 4: Diagonal/Tarski Undefinability Obstruction & `boolStruct` Separation -/

private def interleaveEnv {α : Type} (p₁ p₂ : Nat → α) (n : Nat) : α :=
  if n % 2 = 0 then p₁ (n / 2) else p₂ (n / 2)

private lemma interleave_even {α : Type} (p₁ p₂ : Nat → α) (n : Nat) :
    interleaveEnv p₁ p₂ (2 * n) = p₁ n := by
  dsimp only [interleaveEnv]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [if_pos hmod, hdiv]

private lemma interleave_odd {α : Type} (p₁ p₂ : Nat → α) (n : Nat) :
    interleaveEnv p₁ p₂ (2 * n + 1) = p₂ n := by
  dsimp only [interleaveEnv]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private lemma tarski_undefinability
    (M : Struct) (D : DiagSystem M) (A : InfFormula → Prop)
    (infCode : InfFormula → M.Dom) (σ_M : InfFormula)
    (hInj : ∀ φ ψ, infCode φ = infCode ψ → φ = ψ)
    (hA : ∀ ψ : FOFormula, A (InfFormula.imp σ_M (embedFO ψ)))
    (hChar : ∀ ψ : FOFormula, FOSat M (fun _ => M.d₀) ψ ↔ Valid (InfFormula.imp σ_M (embedFO ψ)))
    (hImpCode : HasDefinableImpCode M D.code infCode σ_M) :
    ¬ IsDefinable M (fun x => ∃ φ, A φ ∧ infCode φ = x ∧ Valid φ) := by
  rintro ⟨vF, pv, hv⟩
  rcases hImpCode with ⟨fF, pf, hf⟩
  let pAll : Nat → M.Dom := interleaveEnv pv pf
  let renF : Nat → Nat := fun k =>
    match k with
    | 0 => 1
    | 1 => 0
    | n + 2 => 2 * n + 3
  let renV : Nat → Nat := fun k =>
    match k with
    | 0 => 0
    | n + 1 => 2 * n + 2
  let diagF : FOFormula :=
    FOFormula.all (FOFormula.imp (renFO renF fF) (FOFormula.imp (renFO renV vF) FOFormula.bot))
  rcases D.diag diagF pAll with ⟨σ, hσ⟩
  have hDiagEquiv : FOSat M (consEnv (D.code σ) pAll) diagF ↔ ¬ FOSat M (fun _ => M.d₀) σ := by
    dsimp only [diagF, FOSat]
    constructor
    · intro hAll hSat
      have hVal : Valid (InfFormula.imp σ_M (embedFO σ)) := (hChar σ).mp hSat
      let y := infCode (InfFormula.imp σ_M (embedFO σ))
      have hfSat : FOSat M (consEnv y (consEnv (D.code σ) pAll)) (renFO renF fF) := by
        rw [foSat_renFO]
        have henv : (fun n => consEnv y (consEnv (D.code σ) pAll) (renF n)) =
            consEnv (D.code σ) (consEnv y pf) := by
          funext n
          cases n with
          | zero => rfl
          | succ n' =>
            cases n' with
            | zero => rfl
            | succ m =>
              exact interleave_odd pv pf m
        rw [henv]
        exact (hf σ y).mp rfl
      have hvSat : FOSat M (consEnv y (consEnv (D.code σ) pAll)) (renFO renV vF) := by
        rw [foSat_renFO]
        have henv : (fun n => consEnv y (consEnv (D.code σ) pAll) (renV n)) =
            consEnv y pv := by
          funext n
          cases n with
          | zero => rfl
          | succ m =>
            exact interleave_even pv pf m
        rw [henv]
        exact (hv y).mp ⟨InfFormula.imp σ_M (embedFO σ), hA σ, rfl, hVal⟩
      exact hAll y hfSat hvSat
    · intro hNotSat y hfSat hvSat
      rw [foSat_renFO] at hfSat hvSat
      have henvF : (fun n => consEnv y (consEnv (D.code σ) pAll) (renF n)) =
          consEnv (D.code σ) (consEnv y pf) := by
        funext n
        cases n with
        | zero => rfl
        | succ n' =>
          cases n' with
          | zero => rfl
          | succ m =>
            exact interleave_odd pv pf m
      have henvV : (fun n => consEnv y (consEnv (D.code σ) pAll) (renV n)) =
          consEnv y pv := by
        funext n
        cases n with
        | zero => rfl
        | succ m =>
          exact interleave_even pv pf m
      rw [henvF] at hfSat
      rw [henvV] at hvSat
      have hy : y = infCode (InfFormula.imp σ_M (embedFO σ)) := (hf σ y).mpr hfSat
      rcases (hv y).mpr hvSat with ⟨φ, _, hφCode, hφVal⟩
      have hEq : φ = InfFormula.imp σ_M (embedFO σ) := hInj _ _ (hφCode.trans hy)
      subst hEq
      exact hNotSat ((hChar σ).mpr hφVal)
  have hContr : FOSat M (fun _ => M.d₀) σ ↔ ¬ FOSat M (fun _ => M.d₀) σ :=
    hσ.trans hDiagEquiv
  exact (fun h => hContr.mp h h) (hContr.mpr fun h => hContr.mp h h)

private lemma boolStruct_all_definable (S : boolStruct.Dom → Prop) :
    IsDefinable boolStruct S := by
  by_cases h0 : S false
  · by_cases h1 : S true
    · refine ⟨FOFormula.imp FOFormula.bot FOFormula.bot, fun _ => false, fun x => ?_⟩
      cases x <;> simp only [FOSat, h0, h1, true_iff] <;> exact id
    · refine ⟨FOFormula.eq 0 1, fun _ => false, fun x => ?_⟩
      cases x
      · exact ⟨fun _ => rfl, fun _ => h0⟩
      · exact ⟨fun h => absurd h h1, fun h => Bool.noConfusion h⟩
  · by_cases h1 : S true
    · refine ⟨FOFormula.eq 0 1, fun _ => true, fun x => ?_⟩
      cases x
      · exact ⟨fun h => absurd h h0, fun h => Bool.noConfusion h⟩
      · exact ⟨fun _ => rfl, fun _ => h1⟩
    · refine ⟨FOFormula.bot, fun _ => false, fun x => ?_⟩
      cases x
      · exact ⟨fun h => absurd h h0, False.elim⟩
      · exact ⟨fun h => absurd h h1, False.elim⟩

end OMA.S_mo_354087

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_354087.main :=
  ⟨fun A _ h => OMA.S_mo_354087.provable_sound A h,
   OMA.S_mo_354087.provable_iff_witness,
   OMA.S_mo_354087.union_barwise_complete,
   OMA.S_mo_354087.interp_definability_transfer,
   OMA.S_mo_354087.tarski_undefinability,
   OMA.S_mo_354087.boolStruct_all_definable⟩
