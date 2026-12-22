import OMAStatements.S_mo_52626

namespace OMA.S_mo_52626

-- ============================================================================
-- Section 1: Renaming and Relativization Lemmas
-- ============================================================================

private lemma consEnv_comp_liftMap {M : Type} {m n : ℕ} (f : Fin m → Fin n)
    (env : Fin n → M) (a : M) :
    consEnv a env ∘ liftMap f = consEnv a (env ∘ f) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma twoRelSat_rename2 {N : Type} {R1 R2 : N → N → Prop}
    {m n : ℕ} (f : Fin m → Fin n) (ψ : TwoRelFormula m) (env : Fin n → N) :
    TwoRelSat N R1 R2 (rename2 f ψ) env ↔ TwoRelSat N R1 R2 ψ (env ∘ f) := by
  induction ψ generalizing n with
  | eq i j => rfl
  | rel1 i j => rfl
  | rel2 i j => rfl
  | not φ ih => exact not_congr (ih f env)
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 f env) (ih2 f env)
  | all φ ih =>
    constructor
    · intro h a
      have := (ih (liftMap f) (consEnv a env)).mp (h a)
      rwa [consEnv_comp_liftMap] at this
    · intro h a
      have := h a
      rw [← consEnv_comp_liftMap] at this
      exact (ih (liftMap f) (consEnv a env)).mpr this

private lemma twoRelSat_fAnd {N : Type} {R1 R2 : N → N → Prop} {n : ℕ}
    (φ ψ : TwoRelFormula n) (env : Fin n → N) :
    TwoRelSat N R1 R2 (fAnd φ ψ) env ↔
      TwoRelSat N R1 R2 φ env ∧ TwoRelSat N R1 R2 ψ env := by
  simp only [fAnd, TwoRelSat]
  tauto

private lemma twoRelSat_fEx {N : Type} {R1 R2 : N → N → Prop} {n : ℕ}
    (φ : TwoRelFormula (n + 1)) (env : Fin n → N) :
    TwoRelSat N R1 R2 (fEx φ) env ↔ ∃ a : N, TwoRelSat N R1 R2 φ (consEnv a env) := by
  simp only [fEx, TwoRelSat, not_forall, not_not]

private lemma twoRelSat_fNeq {N : Type} {R1 R2 : N → N → Prop} {n : ℕ}
    (i j : Fin n) (env : Fin n → N) :
    TwoRelSat N R1 R2 (fNeq i j) env ↔ env i ≠ env j := Iff.rfl

private lemma binSat_bAnd {M : Type} {R : M → M → Prop} {n : ℕ}
    (φ ψ : BinFormula n) (env : Fin n → M) :
    BinSat M R (bAnd φ ψ) env ↔ BinSat M R φ env ∧ BinSat M R ψ env := by
  simp only [bAnd, BinSat]
  tauto

private lemma binSat_bEx {M : Type} {R : M → M → Prop} {n : ℕ}
    (φ : BinFormula (n + 1)) (env : Fin n → M) :
    BinSat M R (bEx φ) env ↔ ∃ a : M, BinSat M R φ (consEnv a env) := by
  simp only [bEx, BinSat, not_forall, not_not]

private lemma binSat_relativize {N : Type} {R1 R2 : N → N → Prop}
    (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2) :
    ∀ {n : ℕ} (φ : BinFormula n)
      (env : Fin n → { x : N // TwoRelSat N R1 R2 δ (fun _ => x) }),
      BinSat { x : N // TwoRelSat N R1 R2 δ (fun _ => x) }
        (fun x y => TwoRelSat N R1 R2 ρ (Fin.cases x.1 (fun _ => y.1))) φ env ↔
      TwoRelSat N R1 R2 (relativize δ ρ φ) (fun i => (env i).1)
  | _, .eq i j, env => by
    simp only [BinSat, relativize, TwoRelSat, Subtype.ext_iff]
  | _, .rel i j, env => by
    simp only [BinSat, relativize, twoRelSat_rename2]
    have hcomp : (fun k => (env k).1) ∘ Fin.cases i (fun _ : Fin 1 => j) =
        Fin.cases (env i).1 (fun _ : Fin 1 => (env j).1) := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k' => rfl
    rw [hcomp]
  | _, .not φ, env => not_congr (binSat_relativize δ ρ φ env)
  | _, .imp φ ψ, env => imp_congr (binSat_relativize δ ρ φ env) (binSat_relativize δ ρ ψ env)
  | _, .all φ, env => by
    simp only [BinSat, relativize, TwoRelSat, twoRelSat_rename2]
    constructor
    · intro h a ha
      have hsub := (binSat_relativize δ ρ φ (consEnv ⟨a, ha⟩ env)).mp (h ⟨a, ha⟩)
      have hcomp : (fun i => (consEnv ⟨a, ha⟩ env i).1) = consEnv a (fun i => (env i).1) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rwa [hcomp] at hsub
    · intro h ⟨a, ha⟩
      have hsub := h a ha
      have hcomp : (fun i => (consEnv ⟨a, ha⟩ env i).1) = consEnv a (fun i => (env i).1) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [← hcomp] at hsub
      exact (binSat_relativize δ ρ φ (consEnv ⟨a, ha⟩ env)).mpr hsub

private lemma binSat_translateSentence {N : Type} {R1 R2 : N → N → Prop}
    (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2) (φ : BinFormula 0) :
    TwoRelSat N R1 R2 (translateSentence δ ρ φ) Fin.elim0 ↔
      (Nonempty { x : N // TwoRelSat N R1 R2 δ (fun _ => x) } →
        BinSat { x : N // TwoRelSat N R1 R2 δ (fun _ => x) }
          (fun x y => TwoRelSat N R1 R2 ρ (Fin.cases x.1 (fun _ => y.1))) φ Fin.elim0) := by
  simp only [translateSentence, TwoRelSat, twoRelSat_fEx]
  have hne : (∃ a : N, TwoRelSat N R1 R2 δ (consEnv a Fin.elim0)) ↔
      Nonempty { x : N // TwoRelSat N R1 R2 δ (fun _ => x) } := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨⟨a, ?_⟩⟩
      have : consEnv a Fin.elim0 = (fun _ : Fin 1 => a) := by
        funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
      rwa [← this]
    · rintro ⟨⟨a, ha⟩⟩
      refine ⟨a, ?_⟩
      have : consEnv a Fin.elim0 = (fun _ : Fin 1 => a) := by
        funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
      rwa [this]
  have hrel := binSat_relativize (N := N) (R1 := R1) (R2 := R2) δ ρ φ Fin.elim0
  have helim : (fun i : Fin 0 => (Fin.elim0 i : { x : N // TwoRelSat N R1 R2 δ (fun _ => x) }).1) =
      Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [helim] at hrel
  rw [hne, hrel]

private lemma binSat_iso {M1 M2 : Type} {R1 : M1 → M1 → Prop} {R2 : M2 → M2 → Prop}
    (e : M1 ≃ M2) (hR : ∀ x y, R1 x y ↔ R2 (e x) (e y)) :
    ∀ {n : ℕ} (φ : BinFormula n) (env : Fin n → M1),
      BinSat M1 R1 φ env ↔ BinSat M2 R2 φ (e ∘ env)
  | _, .eq i j, env => by simp only [BinSat, Function.comp_apply, e.apply_eq_iff_eq]
  | _, .rel i j, env => hR (env i) (env j)
  | _, .not φ, env => not_congr (binSat_iso e hR φ env)
  | _, .imp φ ψ, env => imp_congr (binSat_iso e hR φ env) (binSat_iso e hR ψ env)
  | _, .all φ, env => by
    simp only [BinSat]
    constructor
    · intro h b
      have := (binSat_iso e hR φ (consEnv (e.symm b) env)).mp (h (e.symm b))
      have hcomp : e ∘ consEnv (e.symm b) env = consEnv b (e ∘ env) := by
        funext i
        cases i using Fin.cases with
        | zero => simp [consEnv]
        | succ j => rfl
      rwa [hcomp] at this
    · intro h a
      have := h (e a)
      have hcomp : e ∘ consEnv a env = consEnv (e a) (e ∘ env) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [← hcomp] at this
      exact (binSat_iso e hR φ (consEnv a env)).mpr this

-- ============================================================================
-- Section 2: Exact Reduction for T^{2ER}
-- ============================================================================

private inductive ERNode (M : Type) (R : M → M → Prop) : Type
  | v (x : M)
  | a (x : M)
  | b (x : M)
  | es (e : { p : M × M // R p.1 p.2 })
  | em (e : { p : M × M // R p.1 p.2 })
  | et (e : { p : M × M // R p.1 p.2 })

private lemma nonempty_fintype_sum {α β : Type} (ha : Nonempty (Fintype α))
    (hb : Nonempty (Fintype β)) : Nonempty (Fintype (α ⊕ β)) := by
  classical
  rcases ha with ⟨ha⟩
  rcases hb with ⟨hb⟩
  exact ⟨⟨ha.elems.image Sum.inl ∪ hb.elems.image Sum.inr, fun s => by
    cases s with
    | inl a => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ha.complete a))
    | inr b => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hb.complete b))⟩⟩

private lemma nonempty_fintype_prod {α β : Type} (ha : Nonempty (Fintype α))
    (hb : Nonempty (Fintype β)) : Nonempty (Fintype (α × β)) := by
  classical
  rcases ha with ⟨ha⟩
  rcases hb with ⟨hb⟩
  obtain ⟨la, hla⟩ := Quot.exists_rep ha.elems.1
  obtain ⟨lb, hlb⟩ := Quot.exists_rep hb.elems.1
  refine ⟨⟨(la.flatMap fun a => lb.map fun b => (a, b)).toFinset, fun ⟨a, b⟩ => ?_⟩⟩
  rw [List.mem_toFinset, List.mem_flatMap]
  refine ⟨a, ?_, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  · have h := ha.complete a; change a ∈ ha.elems.1 at h; rwa [← hla] at h
  · have h := hb.complete b; change b ∈ hb.elems.1 at h; rwa [← hlb] at h

private lemma er_nonempty_fintype {M : Type} (R : M → M → Prop) [hM : Fintype M] :
    Nonempty (Fintype (ERNode M R)) := by
  classical
  let E := { p : M × M // R p.1 p.2 }
  obtain ⟨hMM⟩ := nonempty_fintype_prod ⟨hM⟩ ⟨hM⟩
  have hE : Nonempty (Fintype E) := ⟨@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) hMM⟩
  obtain ⟨hAll⟩ := nonempty_fintype_sum
    (nonempty_fintype_sum ⟨hM⟩ (nonempty_fintype_sum ⟨hM⟩ ⟨hM⟩))
    (nonempty_fintype_sum hE (nonempty_fintype_sum hE hE))
  let e : ERNode M R ≃ ((M ⊕ M ⊕ M) ⊕ (E ⊕ E ⊕ E)) := {
    toFun := fun
      | .v x => Sum.inl (Sum.inl x)
      | .a x => Sum.inl (Sum.inr (Sum.inl x))
      | .b x => Sum.inl (Sum.inr (Sum.inr x))
      | .es p => Sum.inr (Sum.inl p)
      | .em p => Sum.inr (Sum.inr (Sum.inl p))
      | .et p => Sum.inr (Sum.inr (Sum.inr p))
    invFun := fun
      | Sum.inl (Sum.inl x) => .v x
      | Sum.inl (Sum.inr (Sum.inl x)) => .a x
      | Sum.inl (Sum.inr (Sum.inr x)) => .b x
      | Sum.inr (Sum.inl p) => .es p
      | Sum.inr (Sum.inr (Sum.inl p)) => .em p
      | Sum.inr (Sum.inr (Sum.inr p)) => .et p
    left_inv := fun n => by cases n <;> rfl
    right_inv := fun s => by rcases s with (x | x | x) | (p | p | p) <;> rfl
  }
  exact ⟨@Fintype.ofEquiv _ _ hAll e.symm⟩

private def erClass1 {M : Type} {R : M → M → Prop} :
    ERNode M R → M ⊕ M ⊕ { p : M × M // R p.1 p.2 }
  | .v x => Sum.inl x
  | .b x => Sum.inl x
  | .es e => Sum.inl e.1.1
  | .a x => Sum.inr (Sum.inl x)
  | .em e => Sum.inr (Sum.inr e)
  | .et e => Sum.inr (Sum.inr e)

private def erClass2 {M : Type} {R : M → M → Prop} :
    ERNode M R → M ⊕ M ⊕ { p : M × M // R p.1 p.2 }
  | .v y => Sum.inl y
  | .a y => Sum.inl y
  | .et e => Sum.inl e.1.2
  | .b x => Sum.inr (Sum.inl x)
  | .es e => Sum.inr (Sum.inr e)
  | .em e => Sum.inr (Sum.inr e)

private def erE1 {M : Type} {R : M → M → Prop} (p q : ERNode M R) : Prop :=
  erClass1 p = erClass1 q

private def erE2 {M : Type} {R : M → M → Prop} (p q : ERNode M R) : Prop :=
  erClass2 p = erClass2 q

private lemma erIsModel {M : Type} {R : M → M → Prop} (hM : Nonempty M) :
    IsModel2ER (ERNode M R) erE1 erE2 := by
  refine ⟨⟨.v (Classical.choice hM)⟩, ?_, ?_⟩
  · exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  · exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private lemma erSat_isE1Sing {M : Type} {R : M → M → Prop} (p : ERNode M R) :
    TwoRelSat (ERNode M R) erE1 erE2 isE1Sing (fun _ => p) ↔ ∃ x, p = .a x := by
  simp only [isE1Sing, TwoRelSat, consEnv]
  constructor
  · intro h
    cases p with
    | a x => exact ⟨x, rfl⟩
    | v x => exact absurd (h (.b x) rfl) (by intro hc; cases hc)
    | b x => exact absurd (h (.v x) rfl) (by intro hc; cases hc)
    | es e => exact absurd (h (.v e.1.1) rfl) (by intro hc; cases hc)
    | em e => exact absurd (h (.et e) rfl) (by intro hc; cases hc)
    | et e => exact absurd (h (.em e) rfl) (by intro hc; cases hc)
  · rintro ⟨x, rfl⟩ q hq
    change erE1 (.a x) q at hq
    change q = .a x
    cases q <;> simp [erE1, erClass1] at hq
    rw [hq]

private lemma erSat_isE2Sing {M : Type} {R : M → M → Prop} (p : ERNode M R) :
    TwoRelSat (ERNode M R) erE1 erE2 isE2Sing (fun _ => p) ↔ ∃ x, p = .b x := by
  simp only [isE2Sing, TwoRelSat, consEnv]
  constructor
  · intro h
    cases p with
    | b x => exact ⟨x, rfl⟩
    | v x => exact absurd (h (.a x) rfl) (by intro hc; cases hc)
    | a x => exact absurd (h (.v x) rfl) (by intro hc; cases hc)
    | et e => exact absurd (h (.v e.1.2) rfl) (by intro hc; cases hc)
    | es e => exact absurd (h (.em e) rfl) (by intro hc; cases hc)
    | em e => exact absurd (h (.es e) rfl) (by intro hc; cases hc)
  · rintro ⟨x, rfl⟩ q hq
    change erE2 (.b x) q at hq
    change q = .b x
    cases q <;> simp [erE2, erClass2] at hq
    rw [hq]

private lemma erSat_delta2ER {M : Type} {R : M → M → Prop} (p : ERNode M R) :
    TwoRelSat (ERNode M R) erE1 erE2 delta2ER (fun _ => p) ↔ ∃ x, p = .v x := by
  simp only [delta2ER, twoRelSat_fAnd, twoRelSat_fEx, twoRelSat_rename2, TwoRelSat]
  have h1 : ∀ q, ((consEnv q (fun _ : Fin 1 => p)) ∘ fun _ : Fin 1 => (0 : Fin 2)) = fun _ => q :=
    fun _ => rfl
  simp only [h1, erSat_isE1Sing, erSat_isE2Sing, consEnv]
  constructor
  · rintro ⟨⟨q1, ⟨x1, rfl⟩, hE2⟩, ⟨q2, ⟨x2, rfl⟩, hE1⟩⟩
    change erE2 p (.a x1) at hE2
    change erE1 p (.b x2) at hE1
    cases p with
    | v x => exact ⟨x, rfl⟩
    | a x => simp [erE1, erClass1] at hE1
    | b x => simp [erE2, erClass2] at hE2
    | es e => simp [erE2, erClass2] at hE2
    | em e => simp [erE1, erClass1] at hE1
    | et e => simp [erE1, erClass1] at hE1
  · rintro ⟨x, rfl⟩
    exact ⟨⟨.a x, ⟨x, rfl⟩, rfl⟩, ⟨.b x, ⟨x, rfl⟩, rfl⟩⟩

private lemma erSat_rho2ER {M : Type} {R : M → M → Prop} (x y : M) :
    TwoRelSat (ERNode M R) erE1 erE2 rho2ER (Fin.cases (.v x) (fun _ => .v y)) ↔ R x y := by
  simp only [rho2ER, twoRelSat_fEx, twoRelSat_fAnd, twoRelSat_fNeq, twoRelSat_rename2, TwoRelSat]
  have h1 : ∀ s m t,
      (consEnv t (consEnv m (consEnv s (Fin.cases (ERNode.v (R := R) x) (fun _ => .v y)))) ∘
        fun _ : Fin 1 => (2 : Fin 5)) = fun _ => s := fun _ _ _ => rfl
  simp only [h1, erSat_delta2ER]
  constructor
  · rintro ⟨s, m, t, hE1xs, hndel, hE2sm, hsm, hE1mt, hmt, hE2ty⟩
    change erE1 (.v x) s at hE1xs
    change erE2 s m at hE2sm
    change s ≠ m at hsm
    change erE1 m t at hE1mt
    change m ≠ t at hmt
    change erE2 t (.v y) at hE2ty
    cases s with
    | v z => exact absurd ⟨z, rfl⟩ hndel
    | a z => simp [erE1, erClass1] at hE1xs
    | b z =>
      cases m <;> simp [erE2, erClass2] at hE2sm
      exact absurd (congrArg ERNode.b hE2sm) hsm
    | em e => simp [erE1, erClass1] at hE1xs
    | et e => simp [erE1, erClass1] at hE1xs
    | es e =>
      simp only [erE1, erClass1, Sum.inl.injEq] at hE1xs
      cases m with
      | es e' =>
        simp only [erE2, erClass2, Sum.inr.injEq] at hE2sm
        exact absurd (congrArg ERNode.es hE2sm) hsm
      | em e' =>
        simp only [erE2, erClass2, Sum.inr.injEq] at hE2sm
        subst hE2sm
        cases t with
        | em e'' =>
          simp only [erE1, erClass1, Sum.inr.injEq] at hE1mt
          exact absurd (congrArg ERNode.em hE1mt) hmt
        | et e'' =>
          simp only [erE1, erClass1, Sum.inr.injEq] at hE1mt
          subst hE1mt
          simp only [erE2, erClass2, Sum.inl.injEq] at hE2ty
          rcases e with ⟨⟨a, b⟩, hab⟩
          dsimp at hE1xs hE2ty
          rw [hE1xs, ← hE2ty]
          exact hab
        | v _ | a _ | b _ | es _ => simp [erE1, erClass1] at hE1mt
      | v _ | a _ | b _ | et _ => simp [erE2, erClass2] at hE2sm
  · intro hxy
    let e : { p : M × M // R p.1 p.2 } := ⟨(x, y), hxy⟩
    refine ⟨.es e, .em e, .et e, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
    · rintro ⟨z, hz⟩; cases hz
    · intro h; cases h
    · intro h; cases h

private lemma valid_trans2ER (φ : BinFormula 0) :
    (ValidBin φ ↔ Valid2ER (trans2ER φ)) ∧ (FinValidBin φ ↔ FinValid2ER (trans2ER φ)) := by
  have hfwd : ∀ (N : Type) (E1 E2 : N → N → Prop),
      (∀ (M : Type) (R : M → M → Prop), Nonempty M → BinSat M R φ Fin.elim0) →
      TwoRelSat N E1 E2 (trans2ER φ) Fin.elim0 := by
    intro N E1 E2 h
    rw [trans2ER, binSat_translateSentence]
    intro hne
    exact h _ _ hne
  have hfwd_fin : ∀ (N : Type) (E1 E2 : N → N → Prop), Nonempty (Fintype N) →
      FinValidBin φ → TwoRelSat N E1 E2 (trans2ER φ) Fin.elim0 := by
    intro N E1 E2 ⟨hfin⟩ h
    classical
    rw [trans2ER, binSat_translateSentence]
    intro hne
    exact h _ _ hne ⟨Subtype.fintype _⟩
  have hbwd : ∀ (M : Type) (R : M → M → Prop), Nonempty M →
      TwoRelSat (ERNode M R) erE1 erE2 (trans2ER φ) Fin.elim0 → BinSat M R φ Fin.elim0 := by
    intro M R hM hsat
    rw [trans2ER, binSat_translateSentence] at hsat
    let D := { p : ERNode M R // TwoRelSat (ERNode M R) erE1 erE2 delta2ER (fun _ => p) }
    let e : M ≃ D := {
      toFun := fun x => ⟨.v x, (erSat_delta2ER (.v x)).mpr ⟨x, rfl⟩⟩
      invFun := fun d => Classical.choose ((erSat_delta2ER d.1).mp d.2)
      left_inv := fun x => by
        have h := Classical.choose_spec ((erSat_delta2ER (R := R) (.v x)).mp ((erSat_delta2ER (R := R) (.v x)).mpr ⟨x, rfl⟩))
        exact (ERNode.v.inj h).symm
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        exact (Classical.choose_spec ((erSat_delta2ER p).mp hp)).symm
    }
    have hR : ∀ x y, R x y ↔ TwoRelSat (ERNode M R) erE1 erE2 rho2ER (Fin.cases (e x).1 (fun _ => (e y).1)) :=
      fun x y => (erSat_rho2ER x y).symm
    have hne : Nonempty D := ⟨e (Classical.choice hM)⟩
    have hD := hsat hne
    have hiso := binSat_iso (R1 := R)
      (R2 := fun x y : D => TwoRelSat (ERNode M R) erE1 erE2 rho2ER (Fin.cases x.1 (fun _ => y.1)))
      e hR φ Fin.elim0
    have helim : e ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [helim] at hiso
    exact hiso.mpr hD
  refine ⟨⟨fun h N E1 E2 _ => hfwd N E1 E2 h, fun h M R hM => hbwd M R hM (h _ _ _ (erIsModel hM))⟩,
          ⟨fun h N E1 E2 _ hfin => hfwd_fin N E1 E2 hfin h,
           fun h M R hM ⟨hfin⟩ => hbwd M R hM (h _ _ _ (erIsModel hM) (@er_nonempty_fintype M R hfin))⟩⟩

-- ============================================================================
-- Section 3: Exact Reduction for T^{2LO}
-- ============================================================================

private lemma exists_linearOrderRel (M : Type) : ∃ le : M → M → Prop, IsLinearOrderRel M le := by
  classical
  let sUnion : Set (Set M) → Set M := fun C x => ∃ A ∈ C, x ∈ A
  let ch : ∀ (A : Set M), (∃ x, x ∉ A) → M := fun A h => Classical.choose h
  have ch_nmem : ∀ (A : Set M) (h : ∃ x, x ∉ A), ch A h ∉ A :=
    fun A h => Classical.choose_spec h
  let step : Set M → Set M := fun A =>
    if h : ∃ x, x ∉ A then A ∪ {ch A h} else A
  have step_sub : ∀ A, A ⊆ step A := by
    intro A x hx
    dsimp only [step]
    split_ifs
    · exact Or.inl hx
    · exact hx
  let IsTower : Set (Set M) → Prop := fun F =>
    ∅ ∈ F ∧ (∀ A ∈ F, step A ∈ F) ∧ (∀ C : Set (Set M), C ⊆ F → sUnion C ∈ F)
  let T : Set (Set M) := fun A => ∀ F, IsTower F → A ∈ F
  have hT_tower : IsTower T := by
    refine ⟨fun F hF => hF.1, fun A hA F hF => hF.2.1 A (hA F hF),
      fun C hC F hF => hF.2.2 C (fun A hA => hC hA F hF)⟩
  have hT_chain : ∀ A ∈ T, ∀ B ∈ T, B ⊆ A ∨ A ⊆ B := by
    let Comp : Set (Set M) := fun A => A ∈ T ∧ ∀ B ∈ T, B ⊆ A ∨ A ⊆ B
    have hComp_tower : IsTower Comp := by
      refine ⟨⟨hT_tower.1, fun B _ => Or.inr (Set.empty_subset B)⟩, ?_, ?_⟩
      · rintro A ⟨hAT, hAComp⟩
        refine ⟨hT_tower.2.1 A hAT, ?_⟩
        let S : Set (Set M) := fun B => B ∈ T ∧ (B ⊆ A ∨ step A ⊆ B)
        have hS_tower : IsTower S := by
          refine ⟨⟨hT_tower.1, Or.inl (Set.empty_subset A)⟩, ?_, ?_⟩
          · rintro B ⟨hBT, hBA | hAB⟩
            · refine ⟨hT_tower.2.1 B hBT, ?_⟩
              by_cases hBA' : B = A
              · subst hBA'; exact Or.inr (Set.Subset.refl _)
              · rcases hAComp (step B) (hT_tower.2.1 B hBT) with h1 | h2
                · exact Or.inl h1
                · left
                  have hne : ∃ x, x ∉ B := by
                    by_contra hall
                    push Not at hall
                    exact hBA' (Set.Subset.antisymm hBA (fun x _ => hall x))
                  have hstepB : step B = B ∪ {ch B hne} := dif_pos hne
                  have hsub : A ⊆ B ∪ {ch B hne} := hstepB ▸ h2
                  have hchA : ch B hne ∈ A := by
                    by_contra hna
                    exact hBA' (Set.Subset.antisymm hBA (fun x hx => by
                      rcases hsub hx with hxb | hxc
                      · exact hxb
                      · exact absurd (hxc ▸ hx) hna))
                  rw [hstepB]
                  rintro x (hxb | hxc)
                  · exact hBA hxb
                  · exact hxc ▸ hchA
            · exact ⟨hT_tower.2.1 B hBT, Or.inr (hAB.trans (step_sub B))⟩
          · intro C hC
            refine ⟨hT_tower.2.2 C (fun B hB => (hC hB).1), ?_⟩
            by_cases h : ∃ B ∈ C, step A ⊆ B
            · rcases h with ⟨B, hBC, hAB⟩
              exact Or.inr (fun x hx => ⟨B, hBC, hAB hx⟩)
            · left
              rintro x ⟨B, hBC, hxB⟩
              rcases (hC hBC).2 with hBA | hAB
              · exact hBA hxB
              · exact absurd ⟨B, hBC, hAB⟩ h
        intro B hBT
        rcases (hBT S hS_tower).2 with hBA | hAB
        · exact Or.inl (hBA.trans (step_sub A))
        · exact Or.inr hAB
      · intro C hC
        refine ⟨hT_tower.2.2 C (fun A hA => (hC hA).1), fun B hBT => ?_⟩
        by_cases h : ∃ A ∈ C, B ⊆ A
        · rcases h with ⟨A, hAC, hBA⟩
          exact Or.inl (fun x hx => ⟨A, hAC, hBA hx⟩)
        · right
          rintro x ⟨A, hAC, hxA⟩
          rcases (hC hAC).2 B hBT with hBA | hAB
          · exact absurd ⟨A, hAC, hBA⟩ h
          · exact hAB hxA
    intro A hAT
    exact (hAT Comp hComp_tower).2
  refine ⟨fun x y => ∀ A ∈ T, y ∈ A → x ∈ A,
    fun _ _ _ h => h,
    fun _ _ _ hxy hyz A hA hz => hxy A hA (hyz A hA hz),
    ?_, ?_⟩
  · intro x y hxy hyx
    let U : Set M := sUnion { B : Set M | B ∈ T ∧ x ∉ B }
    have hUT : U ∈ T := hT_tower.2.2 _ (fun B hB => hB.1)
    have hxU : x ∉ U := by rintro ⟨B, ⟨_, hxB⟩, hxb⟩; exact hxB hxb
    have hne : ∃ z, z ∉ U := ⟨x, hxU⟩
    have hstepUT : step U ∈ T := hT_tower.2.1 U hUT
    have hstepU : step U = U ∪ {ch U hne} := dif_pos hne
    have hx_eq : x = ch U hne := by
      by_contra hne_x
      have hxstep : x ∉ step U := by
        rw [hstepU]; rintro (hx | hx)
        · exact hxU hx
        · exact hne_x hx
      have hsub : step U ⊆ U := fun z hz => ⟨step U, ⟨hstepUT, hxstep⟩, hz⟩
      exact ch_nmem U hne (hsub (by rw [hstepU]; exact Or.inr rfl))
    have hyU : y ∉ U := fun hy => hxU (hxy U hUT hy)
    have hystep : y ∈ step U := hyx (step U) hstepUT (by rw [hstepU]; exact Or.inr hx_eq)
    rw [hstepU] at hystep
    rcases hystep with hy | hy
    · exact absurd hy hyU
    · exact hx_eq.trans hy.symm
  · intro x y
    by_cases h : ∀ A ∈ T, y ∈ A → x ∈ A
    · exact Or.inl h
    · right
      simp only [not_forall] at h
      rcases h with ⟨A, hAT, hyA, hxA⟩
      intro B hBT hxB
      rcases hT_chain A hAT B hBT with hBA | hAB
      · exact absurd (hBA hxB) hxA
      · exact hAB hyA

private inductive LONode (M : Type) (R : M → M → Prop) : Type
  | s2 (y : M)
  | pad1
  | v (x : M)
  | w (x : M)
  | e (p : { q : M × M // R q.1 q.2 })
  | s1 (x : M)
  | pad2

private lemma lo_nonempty_fintype {M : Type} (R : M → M → Prop) [hM : Fintype M] :
    Nonempty (Fintype (LONode M R)) := by
  classical
  let E := { q : M × M // R q.1 q.2 }
  have hU : Nonempty (Fintype Unit) := ⟨⟨{()}, fun ⟨⟩ => Finset.mem_singleton_self ()⟩⟩
  obtain ⟨hMM⟩ := nonempty_fintype_prod ⟨hM⟩ ⟨hM⟩
  have hE : Nonempty (Fintype E) := ⟨@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) hMM⟩
  obtain ⟨hAll⟩ := nonempty_fintype_sum
    (nonempty_fintype_sum ⟨hM⟩ (nonempty_fintype_sum ⟨hM⟩ (nonempty_fintype_sum ⟨hM⟩ ⟨hM⟩)))
    (nonempty_fintype_sum hE (nonempty_fintype_sum hU hU))
  let eqv : LONode M R ≃ ((M ⊕ M ⊕ M ⊕ M) ⊕ (E ⊕ Unit ⊕ Unit)) := {
    toFun := fun
      | .s2 y => Sum.inl (Sum.inl y)
      | .v x => Sum.inl (Sum.inr (Sum.inl x))
      | .w x => Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))
      | .s1 x => Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))
      | .e p => Sum.inr (Sum.inl p)
      | .pad1 => Sum.inr (Sum.inr (Sum.inl ()))
      | .pad2 => Sum.inr (Sum.inr (Sum.inr ()))
    invFun := fun
      | Sum.inl (Sum.inl y) => .s2 y
      | Sum.inl (Sum.inr (Sum.inl x)) => .v x
      | Sum.inl (Sum.inr (Sum.inr (Sum.inl x))) => .w x
      | Sum.inl (Sum.inr (Sum.inr (Sum.inr x))) => .s1 x
      | Sum.inr (Sum.inl p) => .e p
      | Sum.inr (Sum.inr (Sum.inl ())) => .pad1
      | Sum.inr (Sum.inr (Sum.inr ())) => .pad2
    left_inv := fun n => by cases n <;> rfl
    right_inv := fun s => by rcases s with (x | x | x | x) | (p | ⟨⟩ | ⟨⟩) <;> rfl
  }
  exact ⟨@Fintype.ofEquiv _ _ hAll eqv.symm⟩

private def lexLt {M : Type} (leM : M → M → Prop) (a b : Fin 4 × M × Fin 4 × M) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧
    ((leM a.2.1 b.2.1 ∧ a.2.1 ≠ b.2.1) ∨
     (a.2.1 = b.2.1 ∧
       (a.2.2.1 < b.2.2.1 ∨
        (a.2.2.1 = b.2.2.1 ∧ leM a.2.2.2 b.2.2.2 ∧ a.2.2.2 ≠ b.2.2.2)))))

private lemma lexLt_irrefl {M : Type} {leM : M → M → Prop} (a : Fin 4 × M × Fin 4 × M) :
    ¬ lexLt leM a a := by
  simp only [lexLt, lt_self_iff_false, ne_eq, not_true_eq_false, and_false, or_self,
    not_false_eq_true]

private lemma lexLt_trans {M : Type} {leM : M → M → Prop} (hlo : IsLinearOrderRel M leM)
    {a b c : Fin 4 × M × Fin 4 × M} (hab : lexLt leM a b) (hbc : lexLt leM b c) :
    lexLt leM a c := by
  have hltM : ∀ {x y z}, (leM x y ∧ x ≠ y) → (leM y z ∧ y ≠ z) → (leM x z ∧ x ≠ z) := by
    intro x y z ⟨h1, hne1⟩ ⟨h2, hne2⟩
    refine ⟨hlo.2.1 x y z h1 h2, fun heq => ?_⟩
    subst heq
    exact hne1 (hlo.2.2.1 x y h1 h2)
  rcases hab with h1 | ⟨e1, hab2⟩
  · rcases hbc with h1' | ⟨e1', _⟩
    · exact Or.inl (lt_trans h1 h1')
    · exact Or.inl (e1' ▸ h1)
  · rcases hbc with h1' | ⟨e1', hbc2⟩
    · exact Or.inl (e1.symm ▸ h1')
    · refine Or.inr ⟨e1.trans e1', ?_⟩
      rcases hab2 with h2 | ⟨e2, hab3⟩
      · rcases hbc2 with h2' | ⟨e2', _⟩
        · exact Or.inl (hltM h2 h2')
        · exact Or.inl (e2' ▸ h2)
      · rcases hbc2 with h2' | ⟨e2', hbc3⟩
        · exact Or.inl (e2.symm ▸ h2')
        · refine Or.inr ⟨e2.trans e2', ?_⟩
          rcases hab3 with h3 | ⟨e3, hab4⟩
          · rcases hbc3 with h3' | ⟨e3', _⟩
            · exact Or.inl (lt_trans h3 h3')
            · exact Or.inl (e3' ▸ h3)
          · rcases hbc3 with h3' | ⟨e3', hbc4⟩
            · exact Or.inl (e3.symm ▸ h3')
            · exact Or.inr ⟨e3.trans e3', hltM hab4 hbc4⟩

private lemma lexLt_trichot {M : Type} {leM : M → M → Prop} (hlo : IsLinearOrderRel M leM)
    (a b : Fin 4 × M × Fin 4 × M) :
    lexLt leM a b ∨ a = b ∨ lexLt leM b a := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  rcases lt_trichotomy a1 b1 with h1 | rfl | h1
  · exact Or.inl (Or.inl h1)
  · by_cases e2 : a2 = b2
    · subst e2
      rcases lt_trichotomy a3 b3 with h3 | rfl | h3
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h3⟩⟩)
      · by_cases e4 : a4 = b4
        · subst e4; exact Or.inr (Or.inl rfl)
        · rcases hlo.2.2.2 a4 b4 with h4 | h4
          · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h4, e4⟩⟩⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h4, Ne.symm e4⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h3⟩⟩))
    · rcases hlo.2.2.2 a2 b2 with h2 | h2
      · exact Or.inl (Or.inr ⟨rfl, Or.inl ⟨h2, e2⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨h2, Ne.symm e2⟩⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private def loKey1 {M : Type} {R : M → M → Prop} (m0 : M) :
    LONode M R → Fin 4 × M × Fin 4 × M
  | .s2 y => (0, y, 0, y)
  | .pad1 => (1, m0, 0, m0)
  | .v x => (2, x, 0, x)
  | .w x => (2, x, 1, x)
  | .e p => (2, p.1.1, 2, p.1.2)
  | .s1 x => (2, x, 3, x)
  | .pad2 => (3, m0, 0, m0)

private def loKey2 {M : Type} {R : M → M → Prop} (m0 : M) :
    LONode M R → Fin 4 × M × Fin 4 × M
  | .s1 x => (0, x, 0, x)
  | .pad2 => (1, m0, 0, m0)
  | .w y => (2, y, 0, y)
  | .v y => (2, y, 1, y)
  | .e p => (2, p.1.2, 2, p.1.1)
  | .s2 y => (2, y, 3, y)
  | .pad1 => (3, m0, 0, m0)

private lemma loKey1_inj {M : Type} {R : M → M → Prop} (m0 : M) :
    Function.Injective (loKey1 (R := R) m0) := by
  intro p q h
  cases p <;> cases q <;> simp [loKey1] at h
  · rw [h]
  · rfl
  · rw [h]
  · rw [h]
  · rename_i p1 p2
    apply congrArg LONode.e
    apply Subtype.ext
    exact Prod.ext h.1 h.2
  · rw [h]
  · rfl

private lemma loKey2_inj {M : Type} {R : M → M → Prop} (m0 : M) :
    Function.Injective (loKey2 (R := R) m0) := by
  intro p q h
  cases p <;> cases q <;> simp [loKey2] at h
  · rw [h]
  · rfl
  · rw [h]
  · rw [h]
  · rename_i p1 p2
    apply congrArg LONode.e
    apply Subtype.ext
    exact Prod.ext h.2 h.1
  · rw [h]
  · rfl

private def loLe1 {M : Type} {R : M → M → Prop} (leM : M → M → Prop) (m0 : M)
    (p q : LONode M R) : Prop :=
  lexLt leM (loKey1 m0 p) (loKey1 m0 q) ∨ p = q

private def loLe2 {M : Type} {R : M → M → Prop} (leM : M → M → Prop) (m0 : M)
    (p q : LONode M R) : Prop :=
  lexLt leM (loKey2 m0 p) (loKey2 m0 q) ∨ p = q

private lemma loIsModel {M : Type} {R : M → M → Prop} (leM : M → M → Prop)
    (hlo : IsLinearOrderRel M leM) (m0 : M) :
    IsModel2LO (LONode M R) (loLe1 leM m0) (loLe2 leM m0) := by
  have mkLO : ∀ (key : LONode M R → Fin 4 × M × Fin 4 × M), Function.Injective key →
      IsLinearOrderRel (LONode M R) (fun p q => lexLt leM (key p) (key q) ∨ p = q) := by
    intro key hinj
    refine ⟨fun _ => Or.inr rfl, ?_, ?_, ?_⟩
    · intro p q r h1 h2
      rcases h1 with h1 | rfl
      · rcases h2 with h2 | rfl
        · exact Or.inl (lexLt_trans hlo h1 h2)
        · exact Or.inl h1
      · exact h2
    · intro p q h1 h2
      rcases h1 with h1 | rfl
      · rcases h2 with h2 | rfl
        · exact absurd (lexLt_trans hlo h1 h2) (lexLt_irrefl _)
        · rfl
      · rfl
    · intro p q
      rcases lexLt_trichot hlo (key p) (key q) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (hinj h))
      · exact Or.inr (Or.inl h)
  exact ⟨⟨.pad1⟩, mkLO (loKey1 m0) (loKey1_inj m0), mkLO (loKey2 m0) (loKey2_inj m0)⟩

private lemma loLt1_iff {M : Type} {R : M → M → Prop} {leM : M → M → Prop}
    {m0 : M} {p q : LONode M R} :
    (loLe1 leM m0 p q ∧ p ≠ q) ↔ lexLt leM (loKey1 m0 p) (loKey1 m0 q) := by
  constructor
  · rintro ⟨h | rfl, hne⟩
    · exact h
    · exact absurd rfl hne
  · intro h
    refine ⟨Or.inl h, fun heq => ?_⟩
    subst heq
    exact lexLt_irrefl _ h

private lemma loLt2_iff {M : Type} {R : M → M → Prop} {leM : M → M → Prop}
    {m0 : M} {p q : LONode M R} :
    (loLe2 leM m0 p q ∧ p ≠ q) ↔ lexLt leM (loKey2 m0 p) (loKey2 m0 q) := by
  constructor
  · rintro ⟨h | rfl, hne⟩
    · exact h
    · exact absurd rfl hne
  · intro h
    refine ⟨Or.inl h, fun heq => ?_⟩
    subst heq
    exact lexLt_irrefl _ h

private lemma loSat_lt1 {M : Type} {R : M → M → Prop} {leM : M → M → Prop} {m0 : M}
    {n : ℕ} (i j : Fin n) (env : Fin n → LONode M R) :
    TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) (lt1 i j) env ↔
      lexLt leM (loKey1 m0 (env i)) (loKey1 m0 (env j)) := by
  simp only [lt1, twoRelSat_fAnd, twoRelSat_fNeq, TwoRelSat, loLt1_iff]

private lemma loSat_lt2 {M : Type} {R : M → M → Prop} {leM : M → M → Prop} {m0 : M}
    {n : ℕ} (i j : Fin n) (env : Fin n → LONode M R) :
    TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) (lt2 i j) env ↔
      lexLt leM (loKey2 m0 (env i)) (loKey2 m0 (env j)) := by
  simp only [lt2, twoRelSat_fAnd, twoRelSat_fNeq, TwoRelSat, loLt2_iff]

private lemma lexLt_same_rank {M : Type} {leM : M → M → Prop} (k r : Fin 4) (x y : M) :
    lexLt leM (k, x, r, x) (k, y, r, y) ↔ leM x y ∧ x ≠ y := by
  simp only [lexLt, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact h
    · exact absurd h.2 (by simp)
  · exact Or.inl

private lemma lexLt_diff_rank {M : Type} {leM : M → M → Prop} {k r1 r2 : Fin 4}
    (hr : r1 < r2) (x y : M) :
    lexLt leM (k, x, r1, x) (k, y, r2, y) ↔ (leM x y ∧ x ≠ y) ∨ x = y := by
  simp only [lexLt, lt_self_iff_false, false_or, true_and, hr, true_or, and_true]

private lemma lexLt_rev_rank {M : Type} {leM : M → M → Prop} {k r1 r2 : Fin 4}
    (hr : ¬ r1 < r2) (hne : r1 ≠ r2) (x y : M) :
    lexLt leM (k, x, r1, x) (k, y, r2, y) ↔ leM x y ∧ x ≠ y := by
  simp only [lexLt, lt_self_iff_false, false_or, true_and, hr, hne, false_and, or_self, and_false,
    or_false]

private lemma not_ltM_symm {M : Type} {leM : M → M → Prop} (hlo : IsLinearOrderRel M leM)
    {x y : M} (h1 : leM x y ∧ x ≠ y) (h2 : leM y x ∧ y ≠ x) : False :=
  h1.2 (hlo.2.2.1 x y h1.1 h2.1)

private lemma loSat_adjRev {M : Type} {R : M → M → Prop} {leM : M → M → Prop}
    (hlo : IsLinearOrderRel M leM) (m0 : M) (p q : LONode M R) :
    TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) adjRev (Fin.cases p (fun _ => q)) ↔
      ∃ x, p = .v x ∧ q = .w x := by
  simp only [adjRev, twoRelSat_fAnd, twoRelSat_fEx, TwoRelSat, loSat_lt1, loSat_lt2]
  constructor
  · rintro ⟨⟨h1, hno1⟩, ⟨h2, hno2⟩⟩
    change lexLt leM (loKey1 m0 p) (loKey1 m0 q) at h1
    change ¬ ∃ z, lexLt leM (loKey1 m0 p) (loKey1 m0 z) ∧ lexLt leM (loKey1 m0 z) (loKey1 m0 q) at hno1
    change lexLt leM (loKey2 m0 q) (loKey2 m0 p) at h2
    change ¬ ∃ z, lexLt leM (loKey2 m0 q) (loKey2 m0 z) ∧ lexLt leM (loKey2 m0 z) (loKey2 m0 p) at hno2
    cases p with
    | pad2 =>
      cases q <;> exact False.elim (by simp [loKey1, lexLt] at h1)
    | pad1 =>
      cases q with
      | s2 _ | pad1 => exact False.elim (by simp [loKey1, lexLt] at h1)
      | v x => exact False.elim (hno2 ⟨.s2 x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey2]; decide)⟩⟩, Or.inl (by dsimp [loKey2]; decide)⟩)
      | w x => exact False.elim (hno2 ⟨.v x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey2]; decide)⟩⟩, Or.inl (by dsimp [loKey2]; decide)⟩)
      | e e => exact False.elim (hno2 ⟨.s2 e.1.2, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey2]; decide)⟩⟩, Or.inl (by dsimp [loKey2]; decide)⟩)
      | s1 x => exact False.elim (hno1 ⟨.v x, Or.inl (by dsimp [loKey1]; decide), Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩⟩)
      | pad2 => exact False.elim (hno1 ⟨.v m0, Or.inl (by dsimp [loKey1]; decide), Or.inl (by dsimp [loKey1]; decide)⟩)
    | s2 y =>
      cases q with
      | s2 y' =>
        rw [loKey1, loKey1, lexLt_same_rank] at h1
        rw [loKey2, loKey2, lexLt_same_rank] at h2
        exact False.elim (not_ltM_symm hlo h1 h2)
      | pad1 => exact False.elim (by simp [loKey2, lexLt] at h2)
      | v _ | w _ | e _ | s1 _ | pad2 =>
        exact False.elim (hno1 ⟨.pad1, Or.inl (by dsimp [loKey1]; decide), Or.inl (by dsimp [loKey1]; decide)⟩)
    | s1 x =>
      cases q with
      | s1 x' =>
        rw [loKey1, loKey1, lexLt_same_rank] at h1
        rw [loKey2, loKey2, lexLt_same_rank] at h2
        exact False.elim (not_ltM_symm hlo h1 h2)
      | pad2 | w _ | v _ | e _ | s2 _ | pad1 => exact False.elim (by simp [loKey2, lexLt] at h2)
    | w x =>
      cases q with
      | s2 _ | pad1 => exact False.elim (by simp [loKey1, lexLt] at h1)
      | pad2 => exact False.elim (hno1 ⟨.s1 x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩, Or.inl (by dsimp [loKey1]; decide)⟩)
      | s1 z => exact False.elim (hno2 ⟨.pad2, Or.inl (by dsimp [loKey2]; decide), Or.inl (by dsimp [loKey2]; decide)⟩)
      | w x' =>
        rw [loKey1, loKey1, lexLt_same_rank] at h1
        rw [loKey2, loKey2, lexLt_same_rank] at h2
        exact False.elim (not_ltM_symm hlo h1 h2)
      | v x' =>
        rw [loKey1, loKey1, lexLt_rev_rank (by decide) (by decide)] at h1
        rw [loKey2, loKey2, lexLt_rev_rank (by decide) (by decide)] at h2
        exact False.elim (not_ltM_symm hlo h1 h2)
      | e e =>
        rcases h2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
        · exact False.elim (by dsimp [loKey2] at h2; exact absurd h2 (by decide))
        · exact False.elim (hno2 ⟨.s2 e.1.2,
            Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey2]; decide)⟩⟩,
            Or.inr ⟨rfl, Or.inl h2⟩⟩)
        · exact False.elim (by dsimp [loKey2] at h2; rcases h2 with h2 | ⟨h2, _⟩ <;> exact absurd h2 (by decide))
    | e e =>
      cases q with
      | s2 _ | pad1 => exact False.elim (by simp [loKey1, lexLt] at h1)
      | pad2 => exact False.elim (hno1 ⟨.s1 e.1.1, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩, Or.inl (by dsimp [loKey1]; decide)⟩)
      | s1 z => exact False.elim (hno2 ⟨.pad2, Or.inl (by dsimp [loKey2]; decide), Or.inl (by dsimp [loKey2]; decide)⟩)
      | v x' | w x' =>
        rcases h1 with h1 | ⟨_, h1 | ⟨_, h1⟩⟩
        · exact False.elim (by dsimp [loKey1] at h1; exact absurd h1 (by decide))
        · exact False.elim (hno1 ⟨.s1 e.1.1,
            Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩,
            Or.inr ⟨rfl, Or.inl h1⟩⟩)
        · exact False.elim (by dsimp [loKey1] at h1; rcases h1 with h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide))
      | e e' =>
        rcases h1 with h1 | ⟨_, h1 | ⟨_, h1⟩⟩
        · exact False.elim (by dsimp [loKey1] at h1; exact absurd h1 (by decide))
        · exact False.elim (hno1 ⟨.s1 e.1.1,
            Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩,
            Or.inr ⟨rfl, Or.inl h1⟩⟩)
        · rcases h1 with h1 | ⟨_, h1⟩
          · exact False.elim (by dsimp [loKey1] at h1; exact absurd h1 (by decide))
          · rcases h2 with h2 | ⟨_, h2 | ⟨e2, _⟩⟩
            · exact False.elim (by dsimp [loKey2] at h2; exact absurd h2 (by decide))
            · exact False.elim (not_ltM_symm hlo h1 h2)
            · exact False.elim (h1.2 e2.symm)
    | v x =>
      cases q with
      | s2 _ | pad1 => exact False.elim (by simp [loKey1, lexLt] at h1)
      | pad2 => exact False.elim (hno1 ⟨.w x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩, Or.inl (by dsimp [loKey1]; decide)⟩)
      | s1 z => exact False.elim (hno1 ⟨.w x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩, by
          rcases h1 with h1 | ⟨_, h1 | ⟨e1, _⟩⟩
          · exact False.elim (by dsimp [loKey1] at h1; exact absurd h1 (by decide))
          · exact Or.inr ⟨rfl, Or.inl h1⟩
          · exact Or.inr ⟨rfl, Or.inr ⟨e1, Or.inl (by dsimp [loKey1]; decide)⟩⟩⟩)
      | v x' =>
        rw [loKey1, loKey1, lexLt_same_rank] at h1
        rw [loKey2, loKey2, lexLt_same_rank] at h2
        exact False.elim (not_ltM_symm hlo h1 h2)
      | e e =>
        exact False.elim (hno1 ⟨.w x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by dsimp [loKey1]; decide)⟩⟩, by
          rcases h1 with h1 | ⟨_, h1 | ⟨e1, _⟩⟩
          · exact False.elim (by dsimp [loKey1] at h1; exact absurd h1 (by decide))
          · exact Or.inr ⟨rfl, Or.inl h1⟩
          · exact Or.inr ⟨rfl, Or.inr ⟨e1, Or.inl (by dsimp [loKey1]; decide)⟩⟩⟩)
      | w x' =>
        rw [loKey1, loKey1, lexLt_diff_rank (by decide)] at h1
        rw [loKey2, loKey2, lexLt_diff_rank (by decide)] at h2
        rcases h1 with h1 | rfl
        · rcases h2 with h2 | heq
          · exact False.elim (not_ltM_symm hlo h1 h2)
          · exact False.elim (h1.2 heq.symm)
        · exact ⟨x, rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨⟨Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (0 : Fin 4) < 1 by decide)⟩⟩, ?_⟩,
            ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (0 : Fin 4) < 1 by decide)⟩⟩, ?_⟩⟩
    · rintro ⟨z, hz1, hz2⟩
      change lexLt leM (loKey1 m0 (.v x)) (loKey1 m0 z) at hz1
      change lexLt leM (loKey1 m0 z) (loKey1 m0 (.w x)) at hz2
      cases z with
      | s2 _ | pad1 => exact absurd hz1 (by simp [loKey1, lexLt])
      | pad2 => exact absurd hz2 (by simp [loKey1, lexLt])
      | v y =>
        rw [loKey1, loKey1, lexLt_same_rank] at hz1
        rw [loKey1, loKey1, lexLt_diff_rank (by decide)] at hz2
        rcases hz2 with h2 | rfl
        · exact not_ltM_symm hlo hz1 h2
        · exact hz1.2 rfl
      | w y =>
        rw [loKey1, loKey1, lexLt_diff_rank (by decide)] at hz1
        rw [loKey1, loKey1, lexLt_same_rank] at hz2
        rcases hz1 with h1 | rfl
        · exact not_ltM_symm hlo h1 hz2
        · exact hz2.2 rfl
      | e e =>
        rcases hz2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
        · exact absurd h2 (by dsimp [loKey1]; decide)
        · rcases hz1 with h1 | ⟨_, h1 | ⟨e1, _⟩⟩
          · exact absurd h1 (by dsimp [loKey1]; decide)
          · exact not_ltM_symm hlo h1 h2
          · exact h2.2 e1.symm
        · exact absurd h2 (by dsimp [loKey1]; rintro (h | ⟨h, _⟩) <;> exact absurd h (by decide))
      | s1 y =>
        rw [loKey1, loKey1, lexLt_diff_rank (by decide)] at hz1
        rw [loKey1, loKey1, lexLt_rev_rank (by decide) (by decide)] at hz2
        rcases hz1 with h1 | rfl
        · exact not_ltM_symm hlo h1 hz2
        · exact hz2.2 rfl
    · rintro ⟨z, hz1, hz2⟩
      change lexLt leM (loKey2 m0 (.w x)) (loKey2 m0 z) at hz1
      change lexLt leM (loKey2 m0 z) (loKey2 m0 (.v x)) at hz2
      cases z with
      | s1 _ | pad2 => exact absurd hz1 (by simp [loKey2, lexLt])
      | pad1 => exact absurd hz2 (by simp [loKey2, lexLt])
      | w y =>
        rw [loKey2, loKey2, lexLt_same_rank] at hz1
        rw [loKey2, loKey2, lexLt_diff_rank (by decide)] at hz2
        rcases hz2 with h2 | rfl
        · exact not_ltM_symm hlo hz1 h2
        · exact hz1.2 rfl
      | v y =>
        rw [loKey2, loKey2, lexLt_diff_rank (by decide)] at hz1
        rw [loKey2, loKey2, lexLt_same_rank] at hz2
        rcases hz1 with h1 | rfl
        · exact not_ltM_symm hlo h1 hz2
        · exact hz2.2 rfl
      | e e =>
        rcases hz2 with h2 | ⟨_, h2 | ⟨_, h2⟩⟩
        · exact absurd h2 (by dsimp [loKey2]; decide)
        · rcases hz1 with h1 | ⟨_, h1 | ⟨e1, _⟩⟩
          · exact absurd h1 (by dsimp [loKey2]; decide)
          · exact not_ltM_symm hlo h1 h2
          · exact h2.2 e1.symm
        · exact absurd h2 (by dsimp [loKey2]; rintro (h | ⟨h, _⟩) <;> exact absurd h (by decide))
      | s2 y =>
        rw [loKey2, loKey2, lexLt_diff_rank (by decide)] at hz1
        rw [loKey2, loKey2, lexLt_rev_rank (by decide) (by decide)] at hz2
        rcases hz1 with h1 | rfl
        · exact not_ltM_symm hlo h1 hz2
        · exact hz2.2 rfl

private lemma loSat_delta2LO {M : Type} {R : M → M → Prop} {leM : M → M → Prop}
    (hlo : IsLinearOrderRel M leM) (m0 : M) (p : LONode M R) :
    TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) delta2LO (fun _ => p) ↔
      ∃ x, p = .v x := by
  simp only [delta2LO, twoRelSat_fEx, twoRelSat_rename2]
  have hcomp : ∀ q : LONode M R,
      (consEnv q (fun _ : Fin 1 => p) ∘ Fin.cases (1 : Fin 2) (fun _ : Fin 1 => (0 : Fin 2))) =
        Fin.cases p (fun _ : Fin 1 => q) := by
    intro q; funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  simp only [hcomp, loSat_adjRev hlo m0]
  constructor
  · rintro ⟨q, x, rfl, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨.w x, x, rfl, rfl⟩

private lemma loSat_rho2LO {M : Type} {R : M → M → Prop} {leM : M → M → Prop}
    (hlo : IsLinearOrderRel M leM) (m0 : M) (x y : M) :
    TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) rho2LO
      (Fin.cases (.v x) (fun _ => .v y)) ↔ R x y := by
  simp only [rho2LO, twoRelSat_fEx, twoRelSat_fAnd, twoRelSat_rename2, inBlock1, inBlock2,
    TwoRelSat, loSat_lt1, loSat_lt2]
  constructor
  · rintro ⟨p, ⟨h1lt, h1nadj, h1ub, _⟩, ⟨h2lt, h2ub, _⟩⟩
    change lexLt leM (loKey1 m0 (.v x)) (loKey1 m0 p) at h1lt
    change lexLt leM (loKey2 m0 (.v y)) (loKey2 m0 p) at h2lt
    cases p with
    | s2 _ | pad1 => simp [loKey1, lexLt] at h1lt
    | s1 _ | pad2 => simp [loKey2, lexLt] at h2lt
    | v z =>
      rw [loKey1, loKey1, lexLt_same_rank] at h1lt
      have hz := h1ub (.v z) ((loSat_delta2LO hlo m0 (.v z)).mpr ⟨z, rfl⟩)
        (Or.inr ⟨rfl, Or.inl h1lt⟩)
      exact absurd hz (lexLt_irrefl _)
    | w z =>
      by_cases hxz : x = z
      · subst hxz
        exact absurd ((loSat_adjRev hlo m0 (.v x) (.w x)).mpr ⟨x, rfl, rfl⟩) h1nadj
      · rw [loKey1, loKey1, lexLt_diff_rank (by decide)] at h1lt
        rcases h1lt with h1lt | heq
        · have hz := h1ub (.v z) ((loSat_delta2LO hlo m0 (.v z)).mpr ⟨z, rfl⟩)
            (Or.inr ⟨rfl, Or.inl h1lt⟩)
          change lexLt leM (loKey1 m0 (.w z)) (loKey1 m0 (.v z)) at hz
          rw [loKey1, loKey1, lexLt_rev_rank (by decide) (by decide)] at hz
          exact absurd rfl hz.2
        · exact absurd heq hxz
    | e e =>
      have hx : e.1.1 = x := by
        rcases h1lt with h | ⟨_, h | ⟨heq, _⟩⟩
        · exact absurd h (by dsimp [loKey1]; decide)
        · have hz := h1ub (.v e.1.1) ((loSat_delta2LO hlo m0 (.v e.1.1)).mpr ⟨e.1.1, rfl⟩)
            (Or.inr ⟨rfl, Or.inl h⟩)
          rcases hz with h' | ⟨_, h' | ⟨_, h'⟩⟩
          · exact absurd (show (2 : Fin 4) < 2 from h') (by decide)
          · exact absurd rfl h'.2
          · exact absurd h' (by rintro (h' | ⟨h', _⟩); exact absurd (show (2 : Fin 4) < 0 from h') (by decide); exact absurd (show (2 : Fin 4) = 0 from h') (by decide))
        · exact heq.symm
      have hy : e.1.2 = y := by
        rcases h2lt with h | ⟨_, h | ⟨heq, _⟩⟩
        · exact absurd (show (2 : Fin 4) < 2 from h) (by decide)
        · have hz := h2ub (.v e.1.2) ((loSat_delta2LO hlo m0 (.v e.1.2)).mpr ⟨e.1.2, rfl⟩)
            (Or.inr ⟨rfl, Or.inl h⟩)
          rcases hz with h' | ⟨_, h' | ⟨_, h'⟩⟩
          · exact absurd (show (2 : Fin 4) < 2 from h') (by decide)
          · exact absurd rfl h'.2
          · exact absurd h' (by rintro (h' | ⟨h', _⟩); exact absurd (show (2 : Fin 4) < 1 from h') (by decide); exact absurd (show (2 : Fin 4) = 1 from h') (by decide))
        · exact heq.symm
      rcases e with ⟨⟨a, b⟩, hab⟩
      dsimp at hx hy
      rw [← hx, ← hy]
      exact hab
  · intro hxy
    let e : { q : M × M // R q.1 q.2 } := ⟨(x, y), hxy⟩
    refine ⟨.e e, ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (0 : Fin 4) < 2 by decide)⟩⟩, ?_, ?_, ?_⟩,
                  ⟨Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (1 : Fin 4) < 2 by decide)⟩⟩, ?_, ?_⟩⟩
    · intro hadj
      obtain ⟨z, _, hz⟩ := (loSat_adjRev hlo m0 (.v x) (.e e)).mp hadj
      cases hz
    · intro z hdz hxz
      obtain ⟨z', rfl⟩ := (loSat_delta2LO hlo m0 z).mp hdz
      change lexLt leM (loKey1 m0 (.v x)) (loKey1 m0 (.v z')) at hxz
      rw [loKey1, loKey1, lexLt_same_rank] at hxz
      exact Or.inr ⟨rfl, Or.inl hxz⟩
    · refine ⟨.s1 x, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (2 : Fin 4) < 3 by decide)⟩⟩, fun z hdz hxz => ?_⟩
      obtain ⟨z', rfl⟩ := (loSat_delta2LO hlo m0 z).mp hdz
      change lexLt leM (loKey1 m0 (.v x)) (loKey1 m0 (.v z')) at hxz
      rw [loKey1, loKey1, lexLt_same_rank] at hxz
      exact Or.inr ⟨rfl, Or.inl hxz⟩
    · intro z hdz hyz
      obtain ⟨z', rfl⟩ := (loSat_delta2LO hlo m0 z).mp hdz
      change lexLt leM (loKey2 m0 (.v y)) (loKey2 m0 (.v z')) at hyz
      rw [loKey2, loKey2, lexLt_same_rank] at hyz
      exact Or.inr ⟨rfl, Or.inl hyz⟩
    · refine ⟨.s2 y, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (show (2 : Fin 4) < 3 by decide)⟩⟩, fun z hdz hyz => ?_⟩
      obtain ⟨z', rfl⟩ := (loSat_delta2LO hlo m0 z).mp hdz
      change lexLt leM (loKey2 m0 (.v y)) (loKey2 m0 (.v z')) at hyz
      rw [loKey2, loKey2, lexLt_same_rank] at hyz
      exact Or.inr ⟨rfl, Or.inl hyz⟩

private lemma valid_trans2LO (φ : BinFormula 0) :
    (ValidBin φ ↔ Valid2LO (trans2LO φ)) ∧ (FinValidBin φ ↔ FinValid2LO (trans2LO φ)) := by
  have hfwd : ∀ (N : Type) (le1 le2 : N → N → Prop),
      ValidBin φ → TwoRelSat N le1 le2 (trans2LO φ) Fin.elim0 := by
    intro N le1 le2 h
    rw [trans2LO, binSat_translateSentence]
    intro hne
    exact h _ _ hne
  have hfwd_fin : ∀ (N : Type) (le1 le2 : N → N → Prop), Nonempty (Fintype N) →
      FinValidBin φ → TwoRelSat N le1 le2 (trans2LO φ) Fin.elim0 := by
    intro N le1 le2 ⟨hfin⟩ h
    classical
    rw [trans2LO, binSat_translateSentence]
    intro hne
    exact h _ _ hne ⟨Subtype.fintype _⟩
  have hbwd : ∀ (M : Type) (R : M → M → Prop) (leM : M → M → Prop)
      (hlo : IsLinearOrderRel M leM) (m0 : M),
      TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) (trans2LO φ) Fin.elim0 →
      BinSat M R φ Fin.elim0 := by
    intro M R leM hlo m0 hsat
    rw [trans2LO, binSat_translateSentence] at hsat
    let D := { p : LONode M R // TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) delta2LO (fun _ => p) }
    let e : M ≃ D := {
      toFun := fun x => ⟨.v x, (loSat_delta2LO hlo m0 (.v x)).mpr ⟨x, rfl⟩⟩
      invFun := fun d => Classical.choose ((loSat_delta2LO hlo m0 d.1).mp d.2)
      left_inv := fun x => by
        have h := Classical.choose_spec
          ((loSat_delta2LO (R := R) hlo m0 (.v x)).mp ((loSat_delta2LO (R := R) hlo m0 (.v x)).mpr ⟨x, rfl⟩))
        exact (LONode.v.inj h).symm
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        exact (Classical.choose_spec ((loSat_delta2LO hlo m0 p).mp hp)).symm
    }
    have hR : ∀ x y, R x y ↔
        TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) rho2LO (Fin.cases (e x).1 (fun _ => (e y).1)) :=
      fun x y => (loSat_rho2LO hlo m0 x y).symm
    have hne : Nonempty D := ⟨e m0⟩
    have hD := hsat hne
    have hiso := binSat_iso (R1 := R)
      (R2 := fun x y : D => TwoRelSat (LONode M R) (loLe1 leM m0) (loLe2 leM m0) rho2LO (Fin.cases x.1 (fun _ => y.1)))
      e hR φ Fin.elim0
    have helim : e ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [helim] at hiso
    exact hiso.mpr hD
  refine ⟨⟨fun h N le1 le2 _ => hfwd N le1 le2 h, fun h M R hM => by
            obtain ⟨leM, hlo⟩ := exists_linearOrderRel M
            let m0 := Classical.choice hM
            exact hbwd M R leM hlo m0 (h _ _ _ (loIsModel leM hlo m0))⟩,
          ⟨fun h N le1 le2 _ hfin => hfwd_fin N le1 le2 hfin h,
           fun h M R hM ⟨hfin⟩ => by
            obtain ⟨leM, hlo⟩ := exists_linearOrderRel M
            let m0 := Classical.choice hM
            exact hbwd M R leM hlo m0 (h _ _ _ (loIsModel leM hlo m0) (@lo_nonempty_fintype M R hfin))⟩⟩

-- ============================================================================
-- Section 4: Infinity-Refuting Witness Sentence
-- ============================================================================

private lemma finValid_finWitnessBin : FinValidBin finWitnessBin := by
  intro M R hM ⟨hfin⟩
  simp only [finWitnessBin, BinSat, binSat_bAnd, binSat_bEx]
  rintro ⟨hirrefl, htrans, hserial⟩
  let next : M → M := fun x => Classical.choose (hserial x)
  have hnext : ∀ x, R x (next x) := fun x => Classical.choose_spec (hserial x)
  let f : ℕ → M := fun n => Nat.rec (Classical.choice hM) (fun _ x => next x) n
  have hf_lt : ∀ m n, m < n → R (f m) (f n) := by
    intro m n hmn
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | hmk
      · exact htrans (f m) (f k) (next (f k)) (ih hlt) (hnext (f k))
      · subst hmk; exact hnext (f m)
  have hpigeon : ∀ (l : List M) (g : ℕ → M), (∀ n, g n ∈ l) → ∃ i j, i < j ∧ g i = g j := by
    intro l
    induction l with
    | nil => intro g hg; cases hg 0
    | cons a l' ih =>
      intro g hg
      by_cases h1 : ∃ i, g i = a
      · rcases h1 with ⟨i, hi⟩
        by_cases h2 : ∃ j, i < j ∧ g j = a
        · rcases h2 with ⟨j, hij, hj⟩
          exact ⟨i, j, hij, hi.trans hj.symm⟩
        · have hg' : ∀ n, g (n + (i + 1)) ∈ l' := by
            intro n
            rcases List.mem_cons.mp (hg (n + (i + 1))) with heq | hmem
            · exact absurd ⟨n + (i + 1), by omega, heq⟩ h2
            · exact hmem
          obtain ⟨u, v, huv, hguv⟩ := ih (fun n => g (n + (i + 1))) hg'
          exact ⟨u + (i + 1), v + (i + 1), by omega, hguv⟩
      · have hg' : ∀ n, g n ∈ l' := by
          intro n
          rcases List.mem_cons.mp (hg n) with heq | hmem
          · exact absurd ⟨n, heq⟩ h1
          · exact hmem
        exact ih g hg'
  obtain ⟨l, hl⟩ := Quot.exists_rep hfin.elems.1
  have hfl : ∀ n, f n ∈ l := by
    intro n
    have hx := hfin.complete (f n)
    change f n ∈ hfin.elems.1 at hx
    rw [← hl] at hx
    exact hx
  obtain ⟨i, j, hlt, hfeq⟩ := hpigeon l f hfl
  have hR := hf_lt i j hlt
  rw [hfeq] at hR
  exact hirrefl (f j) hR

private lemma not_valid_finWitnessBin : ¬ ValidBin finWitnessBin := by
  intro h
  have hN := h ℕ (· < ·) ⟨0⟩
  simp only [finWitnessBin, BinSat, binSat_bAnd, binSat_bEx] at hN
  exact hN ⟨Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun n => ⟨n + 1, Nat.lt_succ_self n⟩⟩

end OMA.S_mo_52626

-- ============================================================================
-- Main Theorem
-- ============================================================================

open OMA.S_mo_52626 in
theorem OMA.solution : type_of% @OMA.S_mo_52626.main := by
  refine ⟨valid_trans2ER, valid_trans2LO, ⟨?_, ?_⟩,
    ⟨fun φ h M R hM _ => h M R hM,
     fun ψ h M E1 E2 hM _ => h M E1 E2 hM,
     fun ψ h M le1 le2 hM _ => h M le1 le2 hM,
     ⟨finValid_finWitnessBin, not_valid_finWitnessBin⟩,
     ⟨(valid_trans2ER finWitnessBin).2.mp finValid_finWitnessBin,
      fun h => not_valid_finWitnessBin ((valid_trans2ER finWitnessBin).1.mpr h)⟩,
     ⟨(valid_trans2LO finWitnessBin).2.mp finValid_finWitnessBin,
      fun h => not_valid_finWitnessBin ((valid_trans2LO finWitnessBin).1.mpr h)⟩⟩⟩
  · intro X h1 h2
    exact ⟨fun φ h => h1 _ ((valid_trans2ER φ).1.mp h),
           fun φ h => (valid_trans2ER φ).2.mpr (h2 _ h)⟩
  · intro X h1 h2
    exact ⟨fun φ h => h1 _ ((valid_trans2LO φ).1.mp h),
           fun φ h => (valid_trans2LO φ).2.mpr (h2 _ h)⟩
