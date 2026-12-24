import OMAStatements.S_mo_354087

open OMA.S_mo_354087

namespace OMA.P_mo_354087

theorem consEnv_comp_liftRen {α : Type} (a : α) (ρ : Nat → α) (σ : Nat → Nat) :
    (fun n => consEnv a ρ (liftRen σ n)) = consEnv a (fun n => ρ (σ n)) := by
  funext n; cases n <;> rfl

theorem sat_ren (M : Struct) : ∀ (φ : InfFormula) (σ : Nat → Nat) (ρ : Nat → M.Dom),
    Sat M ρ (renInf σ φ) ↔ Sat M (fun n => ρ (σ n)) φ := by
  intro φ
  induction φ with
  | eq i j => intro σ ρ; exact Iff.rfl
  | mem i j => intro σ ρ; exact Iff.rfl
  | bot => intro σ ρ; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro σ ρ; exact imp_congr (ih1 σ ρ) (ih2 σ ρ)
  | bigConj f ih => intro σ ρ; exact forall_congr' (fun n => ih n σ ρ)
  | all φ ih =>
    intro σ ρ
    exact forall_congr' (fun a => (ih (liftRen σ) (consEnv a ρ)).trans
      (by rw [consEnv_comp_liftRen]))

theorem sat_subst0 (M : Struct) (φ : InfFormula) (v : Nat) (ρ : Nat → M.Dom) :
    Sat M ρ (subst0Inf v φ) ↔ Sat M (consEnv (ρ v) ρ) φ := by
  unfold subst0Inf
  rw [sat_ren]
  apply iff_of_eq
  congr 1
  funext n
  cases n <;> rfl

theorem sound (A : InfFormula → Prop) (φ : InfFormula) (h : Provable A φ) : Valid φ := by
  induction h with
  | axK _ _ => intro M ρ h1 _; exact h1
  | axS _ _ _ => intro M ρ h1 h2 h3; exact h1 h3 (h2 h3)
  | axDNE _ => intro M ρ h1; exact Classical.byContradiction (fun hn => h1 hn)
  | axEqRefl i _ => intro M ρ; exact (rfl : ρ i = ρ i)
  | axEqSymm i j _ _ =>
    intro M ρ h1; exact (Eq.symm (h1 : ρ i = ρ j) : ρ j = ρ i)
  | axEqTrans i j k _ _ _ =>
    intro M ρ h1 h2; exact (Eq.trans (h1 : ρ i = ρ j) (h2 : ρ j = ρ k) : ρ i = ρ k)
  | axEqMemL i j k _ _ _ =>
    intro M ρ h1 h2
    have e : ρ i = ρ j := h1
    have r : M.Rel (ρ i) (ρ k) := h2
    show M.Rel (ρ j) (ρ k)
    rw [← e]; exact r
  | axEqMemR i j k _ _ _ =>
    intro M ρ h1 h2
    have e : ρ i = ρ j := h1
    have r : M.Rel (ρ k) (ρ i) := h2
    show M.Rel (ρ k) (ρ j)
    rw [← e]; exact r
  | @axAllInst φ v _ _ =>
    intro M ρ h1
    exact (sat_subst0 M φ v ρ).2 (h1 (ρ v))
  | axBigConjElim n _ _ => intro M ρ h1; exact h1 n
  | mp _ _ ih1 ih2 => intro M ρ; exact ih1 M ρ (ih2 M ρ)
  | @allIntro ψ φ _ _ _ ih =>
    intro M ρ h1 a
    exact ih M (consEnv a ρ) ((sat_ren M ψ (fun n => n + 1) (consEnv a ρ)).2 h1)
  | bigConjIntro _ _ _ ih => intro M ρ h1 n; exact ih n M ρ h1

theorem toProof (A : InfFormula → Prop) (φ : InfFormula) (h : Provable A φ) :
    ∃ p, ProofChecks A p φ := by
  induction h with
  | @axK φ ψ h1 h2 => exact ⟨.axK φ ψ, h1, h2, rfl⟩
  | @axS φ ψ χ h1 h2 h3 => exact ⟨.axS φ ψ χ, h1, h2, h3, rfl⟩
  | @axDNE φ h1 => exact ⟨.axDNE φ, h1, rfl⟩
  | axEqRefl i h1 => exact ⟨.axEqRefl i, h1, rfl⟩
  | axEqSymm i j h1 h2 => exact ⟨.axEqSymm i j, h1, h2, rfl⟩
  | axEqTrans i j k h1 h2 h3 => exact ⟨.axEqTrans i j k, h1, h2, h3, rfl⟩
  | axEqMemL i j k h1 h2 h3 => exact ⟨.axEqMemL i j k, h1, h2, h3, rfl⟩
  | axEqMemR i j k h1 h2 h3 => exact ⟨.axEqMemR i j k, h1, h2, h3, rfl⟩
  | @axAllInst φ v h1 h2 => exact ⟨.axAllInst φ v, h1, h2, rfl⟩
  | @axBigConjElim f n h1 h2 => exact ⟨.axBigConjElim f n, h1, h2, rfl⟩
  | @mp φ ψ _ _ ih1 ih2 =>
    obtain ⟨p1, hp1⟩ := ih1
    obtain ⟨p2, hp2⟩ := ih2
    exact ⟨.mp φ ψ p1 p2, rfl, hp1, hp2⟩
  | @allIntro ψ φ h1 h2 _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.allIntro ψ φ p, h1, h2, rfl, hp⟩
  | @bigConjIntro ψ f h1 h2 _ ih =>
    exact ⟨.bigConjIntro ψ f (fun n => Classical.choose (ih n)), h1, h2, rfl,
      fun n => Classical.choose_spec (ih n)⟩

theorem fromProof (A : InfFormula → Prop) :
    ∀ (p : InfProof) (φ : InfFormula), ProofChecks A p φ → Provable A φ := by
  intro p
  induction p with
  | axK a b => intro φ h; obtain ⟨h1, h2, rfl⟩ := h; exact .axK h1 h2
  | axS a b c => intro φ h; obtain ⟨h1, h2, h3, rfl⟩ := h; exact .axS h1 h2 h3
  | axDNE a => intro φ h; obtain ⟨h1, rfl⟩ := h; exact .axDNE h1
  | axEqRefl i => intro φ h; obtain ⟨h1, rfl⟩ := h; exact .axEqRefl i h1
  | axEqSymm i j => intro φ h; obtain ⟨h1, h2, rfl⟩ := h; exact .axEqSymm i j h1 h2
  | axEqTrans i j k =>
    intro φ h; obtain ⟨h1, h2, h3, rfl⟩ := h; exact .axEqTrans i j k h1 h2 h3
  | axEqMemL i j k =>
    intro φ h; obtain ⟨h1, h2, h3, rfl⟩ := h; exact .axEqMemL i j k h1 h2 h3
  | axEqMemR i j k =>
    intro φ h; obtain ⟨h1, h2, h3, rfl⟩ := h; exact .axEqMemR i j k h1 h2 h3
  | axAllInst a v => intro φ h; obtain ⟨h1, h2, rfl⟩ := h; exact .axAllInst v h1 h2
  | axBigConjElim f n => intro φ h; obtain ⟨h1, h2, rfl⟩ := h; exact .axBigConjElim n h1 h2
  | mp a b p1 p2 ih1 ih2 =>
    intro φ h; obtain ⟨rfl, h1, h2⟩ := h; exact .mp (ih1 _ h1) (ih2 _ h2)
  | allIntro a b p ih =>
    intro φ h; obtain ⟨h1, h2, rfl, h3⟩ := h; exact .allIntro h1 h2 (ih _ h3)
  | bigConjIntro a f ps ih =>
    intro φ h; obtain ⟨h1, h2, rfl, h3⟩ := h
    exact .bigConjIntro h1 h2 (fun n => ih n _ (h3 n))

/-! First-order part -/

def renFO (σ : Nat → Nat) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq (σ i) (σ j)
  | FOFormula.mem i j => FOFormula.mem (σ i) (σ j)
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (renFO σ φ) (renFO σ ψ)
  | FOFormula.all φ => FOFormula.all (renFO (liftRen σ) φ)

theorem fosat_ren (M : Struct) : ∀ (φ : FOFormula) (σ : Nat → Nat) (ρ : Nat → M.Dom),
    FOSat M ρ (renFO σ φ) ↔ FOSat M (fun n => ρ (σ n)) φ := by
  intro φ
  induction φ with
  | eq i j => intro σ ρ; exact Iff.rfl
  | mem i j => intro σ ρ; exact Iff.rfl
  | bot => intro σ ρ; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro σ ρ; exact imp_congr (ih1 σ ρ) (ih2 σ ρ)
  | all φ ih =>
    intro σ ρ
    exact forall_congr' (fun a => (ih (liftRen σ) (consEnv a ρ)).trans
      (by rw [consEnv_comp_liftRen]))

theorem fosat_agree (M : Struct) : ∀ (φ : FOFormula) (k : Nat) (ρ ρ' : Nat → M.Dom),
    FOClosedAt k φ → (∀ n, n < k → ρ n = ρ' n) → (FOSat M ρ φ ↔ FOSat M ρ' φ) := by
  intro φ
  induction φ with
  | eq i j =>
    intro k ρ ρ' h hag
    obtain ⟨hi, hj⟩ := h
    show ρ i = ρ j ↔ ρ' i = ρ' j
    rw [hag i hi, hag j hj]
  | mem i j =>
    intro k ρ ρ' h hag
    obtain ⟨hi, hj⟩ := h
    show M.Rel (ρ i) (ρ j) ↔ M.Rel (ρ' i) (ρ' j)
    rw [hag i hi, hag j hj]
  | bot => intro k ρ ρ' _ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro k ρ ρ' h hag
    obtain ⟨h1, h2⟩ := h
    exact imp_congr (ih1 k ρ ρ' h1 hag) (ih2 k ρ ρ' h2 hag)
  | all φ ih =>
    intro k ρ ρ' h hag
    exact forall_congr' (fun a => ih (k + 1) _ _ h (fun n hn => by
      cases n with
      | zero => rfl
      | succ n => exact hag n (Nat.lt_of_succ_lt_succ hn)))

def andFO (a b : FOFormula) : FOFormula :=
  FOFormula.imp (FOFormula.imp a (FOFormula.imp b FOFormula.bot)) FOFormula.bot

theorem fosat_and (M : Struct) (ρ : Nat → M.Dom) (a b : FOFormula) :
    FOSat M ρ (andFO a b) ↔ FOSat M ρ a ∧ FOSat M ρ b := by
  show ((FOSat M ρ a → FOSat M ρ b → False) → False) ↔ _
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun ha => h fun h1 _ => ha h1,
      Classical.byContradiction fun hb => h fun _ h2 => hb h2⟩
  · intro ⟨h1, h2⟩ h
    exact h h1 h2

def pairRen (i j : Nat) : Nat → Nat
  | 0 => i
  | 1 => j
  | _ + 2 => 0

def tr (relF domF : FOFormula) : FOFormula → FOFormula
  | FOFormula.eq i j => FOFormula.eq i j
  | FOFormula.mem i j => renFO (pairRen i j) relF
  | FOFormula.bot => FOFormula.bot
  | FOFormula.imp φ ψ => FOFormula.imp (tr relF domF φ) (tr relF domF ψ)
  | FOFormula.all φ => FOFormula.all (FOFormula.imp domF (tr relF domF φ))

theorem consEnv_map {M N : Struct} (I : Interp M N) (x : N.Dom) (ρ : Nat → N.Dom) :
    consEnv (I.map x) (fun n => I.map (ρ n)) = fun n => I.map (consEnv x ρ n) := by
  funext n; cases n <;> rfl

theorem dom_iff {M N : Struct} (I : Interp M N) (ρ : Nat → N.Dom) (a : M.Dom) :
    FOSat M (consEnv a (fun n => I.map (ρ n))) I.domF ↔ ∃ x, I.map x = a := by
  refine (fosat_agree M I.domF 1 _ _ I.dom_closed ?_).trans (I.dom_spec a).symm
  intro n hn
  cases n with
  | zero => rfl
  | succ n => exact absurd hn (by omega)

theorem tr_iff {M N : Struct} (I : Interp M N) : ∀ (φ : FOFormula) (ρ : Nat → N.Dom),
    FOSat M (fun n => I.map (ρ n)) (tr I.relF I.domF φ) ↔ FOSat N ρ φ := by
  intro φ
  induction φ with
  | eq i j =>
    intro ρ
    show I.map (ρ i) = I.map (ρ j) ↔ ρ i = ρ j
    exact ⟨I.map_inj _ _, congrArg I.map⟩
  | mem i j =>
    intro ρ
    show FOSat M _ (renFO (pairRen i j) I.relF) ↔ N.Rel (ρ i) (ρ j)
    rw [fosat_ren, I.rel_spec]
    refine fosat_agree M I.relF 2 _ _ I.rel_closed ?_
    intro n hn
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, h => exact absurd h (by omega)
  | bot => intro ρ; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro ρ; exact imp_congr (ih1 ρ) (ih2 ρ)
  | all φ ih =>
    intro ρ
    show (∀ a : M.Dom, FOSat M (consEnv a (fun n => I.map (ρ n))) I.domF →
        FOSat M (consEnv a (fun n => I.map (ρ n))) (tr I.relF I.domF φ)) ↔
      ∀ x : N.Dom, FOSat N (consEnv x ρ) φ
    constructor
    · intro h x
      have h2 := h (I.map x) ((dom_iff I ρ _).2 ⟨x, rfl⟩)
      rw [consEnv_map] at h2
      exact (ih _).1 h2
    · intro h a ha
      obtain ⟨x, rfl⟩ := (dom_iff I ρ a).1 ha
      rw [consEnv_map]
      exact (ih _).2 (h x)

theorem part3 (M N : Struct) (I : Interp M N) (S : N.Dom → Prop) (hS : IsDefinable N S) :
    IsDefinable M (fun a => ∃ x : N.Dom, I.map x = a ∧ S x) := by
  obtain ⟨ψ, p, hp⟩ := hS
  refine ⟨andFO I.domF (tr I.relF I.domF ψ), fun n => I.map (p n), ?_⟩
  intro a
  rw [fosat_and]
  constructor
  · rintro ⟨x, rfl, hx⟩
    refine ⟨(dom_iff I p _).2 ⟨x, rfl⟩, ?_⟩
    rw [consEnv_map]
    exact (tr_iff I ψ _).2 ((hp x).1 hx)
  · rintro ⟨hd, ht⟩
    obtain ⟨x, rfl⟩ := (dom_iff I p a).1 hd
    rw [consEnv_map] at ht
    exact ⟨x, rfl, (hp x).2 ((tr_iff I ψ _).1 ht)⟩

def s1 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => 2 * k + 2

def s2 : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * k + 3

theorem part4 (M : Struct) (D : DiagSystem M) (A : InfFormula → Prop)
    (infCode : InfFormula → M.Dom) (σ_M : InfFormula)
    (hinj : ∀ φ ψ, infCode φ = infCode ψ → φ = ψ)
    (hA : ∀ ψ : FOFormula, A (InfFormula.imp σ_M (embedFO ψ)))
    (htruth : ∀ ψ : FOFormula,
      FOSat M (fun _ => M.d₀) ψ ↔ Valid (InfFormula.imp σ_M (embedFO ψ)))
    (hcode : HasDefinableImpCode M D.code infCode σ_M) :
    ¬ IsDefinable M (fun x => ∃ φ, A φ ∧ infCode φ = x ∧ Valid φ) := by
  rintro ⟨θ, q, hθ⟩
  obtain ⟨fF, pf, hf⟩ := hcode
  have key : ∀ σ : FOFormula, FOSat M (fun _ => M.d₀) σ ↔
      FOSat M (consEnv (infCode (InfFormula.imp σ_M (embedFO σ))) q) θ := by
    intro σ
    refine (htruth σ).trans ⟨fun hv => (hθ _).1 ⟨_, hA σ, rfl, hv⟩, fun h => ?_⟩
    obtain ⟨φ, _, he, hv⟩ := (hθ _).2 h
    exact hinj _ _ he ▸ hv
  let P : Nat → M.Dom := fun n => if n % 2 = 0 then pf (n / 2) else q (n / 2)
  have e1 : ∀ x y : M.Dom,
      (fun n => consEnv y (consEnv x P) (s1 n)) = consEnv x (consEnv y pf) := by
    intro x y
    funext n
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      show P (2 * k) = pf k
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      show (if (2 * k) % 2 = 0 then pf (2 * k / 2) else q (2 * k / 2)) = pf k
      rw [if_pos h1, h2]
  have e2 : ∀ x y : M.Dom,
      (fun n => consEnv y (consEnv x P) (s2 n)) = consEnv y q := by
    intro x y
    funext n
    match n with
    | 0 => rfl
    | k + 1 =>
      show P (2 * k + 1) = q k
      have h1 : ¬ ((2 * k + 1) % 2 = 0) := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      show (if (2 * k + 1) % 2 = 0 then pf ((2 * k + 1) / 2) else q ((2 * k + 1) / 2)) = q k
      rw [if_neg h1, h2]
  let ψ : FOFormula :=
    FOFormula.all (FOFormula.imp (andFO (renFO s1 fF) (renFO s2 θ)) FOFormula.bot)
  obtain ⟨σ, hσ⟩ := D.diag ψ P
  have hψ : FOSat M (consEnv (D.code σ) P) ψ ↔
      ¬ FOSat M (consEnv (infCode (InfFormula.imp σ_M (embedFO σ))) q) θ := by
    show (∀ y : M.Dom, FOSat M (consEnv y (consEnv (D.code σ) P))
        (andFO (renFO s1 fF) (renFO s2 θ)) → False) ↔ _
    have hy : ∀ y : M.Dom, FOSat M (consEnv y (consEnv (D.code σ) P))
        (andFO (renFO s1 fF) (renFO s2 θ)) ↔
        (y = infCode (InfFormula.imp σ_M (embedFO σ)) ∧ FOSat M (consEnv y q) θ) := by
      intro y
      rw [fosat_and, fosat_ren, fosat_ren, e1, e2, ← hf σ y]
    constructor
    · intro h ht
      exact h _ ((hy _).2 ⟨rfl, ht⟩)
    · intro h y hy'
      obtain ⟨rfl, ht⟩ := (hy y).1 hy'
      exact h ht
  have hc := (key σ).symm.trans (hσ.trans hψ)
  by_cases ht : FOSat M (consEnv (infCode (InfFormula.imp σ_M (embedFO σ))) q) θ
  · exact hc.1 ht ht
  · exact ht (hc.2 ht)

theorem part5 (S : boolStruct.Dom → Prop) : IsDefinable boolStruct S := by
  by_cases ht : S true <;> by_cases hf : S false
  · refine ⟨FOFormula.imp FOFormula.bot FOFormula.bot, fun _ => false, ?_⟩
    intro x
    show S x ↔ (False → False)
    cases x
    · exact ⟨fun _ h => h, fun _ => hf⟩
    · exact ⟨fun _ h => h, fun _ => ht⟩
  · refine ⟨FOFormula.eq 0 1, fun _ => true, ?_⟩
    intro x
    show S x ↔ x = true
    cases x
    · exact ⟨fun h => absurd h hf, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => rfl, fun _ => ht⟩
  · refine ⟨FOFormula.eq 0 1, fun _ => false, ?_⟩
    intro x
    show S x ↔ x = false
    cases x
    · exact ⟨fun _ => rfl, fun _ => hf⟩
    · exact ⟨fun h => absurd h ht, fun h => Bool.noConfusion h⟩
  · refine ⟨FOFormula.bot, fun _ => false, ?_⟩
    intro x
    show S x ↔ False
    cases x
    · exact ⟨fun h => hf h, fun h => h.elim⟩
    · exact ⟨fun h => ht h, fun h => h.elim⟩

end OMA.P_mo_354087

theorem OMA.solution : type_of% @OMA.S_mo_354087.main := by
  refine ⟨fun A φ h => OMA.P_mo_354087.sound A φ h,
    fun A φ => ⟨OMA.P_mo_354087.toProof A φ, fun ⟨p, hp⟩ => OMA.P_mo_354087.fromProof A p φ hp⟩,
    ?_, fun M N I S hS => OMA.P_mo_354087.part3 M N I S hS,
    fun M D A infCode σ_M h1 h2 h3 h4 => OMA.P_mo_354087.part4 M D A infCode σ_M h1 h2 h3 h4,
    fun S => OMA.P_mo_354087.part5 S⟩
  intro I Fs hc φ ⟨i, hi⟩
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := OMA.P_mo_354087.toProof (Fs i) φ ((hc i φ hi).1 hv)
    exact ⟨i, p, hi, hp⟩
  · rintro ⟨j, p, _, hp⟩
    exact OMA.P_mo_354087.sound (Fs j) φ (OMA.P_mo_354087.fromProof (Fs j) p φ hp)
