import OMAStatements.S_mo_424229
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Basic

/-!
# Disproof of MathOverflow 424229 (Question 1)

We prove that no model of `ZF` (without the Axiom of Choice) contains an infinite
`Γ_{er}`-species-reflecting set (and hence no model of `ZF` contains a strongly
`Γ_{er}`-species-reflecting set either).

Inside an arbitrary model `(V, mem)` of first-order `ZF`:
1. Comparing the `Γ_{er}`-sentences `beta1` (an equivalence relation with at most two classes) and
   `beta2` (`beta1` with no singleton class) forces any infinite `Γ_{er}`-species-reflecting set
   `X` to be internally Dedekind-finite: for every finite `n ≥ 3`, `|M_{[n]}(beta1)| > |M_{[n]}(beta2)|`,
   whereas an internal injection `ω ↪ X` yields an explicit internal injection
   `M_X(beta1) ↪ M_X(beta2)` by shifting `k`-element blocks to `(k + 1)`-element blocks.
2. Comparing a 4-symbol `Γ_{er}`-sentence `lambdaEr` (encoding an `E₀`-block partition with a
   2-class parity relation `E₃` and alternating `E₁`/`E₂` matchings whose block sizes start in
   `{1, 2}` and increase by `1`, with at most one increase by `2`) against `⊥` produces an internal
   model of `lambdaEr` on `X`, since every finite `n ≥ 3` admits a model of `lambdaEr`.
3. Every infinite internal model of `lambdaEr` in `ZF` admits a choice-free internal injection
   `ω ↪ X`, contradicting Step 1.
-/

namespace Mo424229Proof

open OMA.S_mo_424229

section Definability

variable {V : Type} {mem : V → V → Prop}

private def IsDef (mem : V → V → Prop) {m : ℕ} (P : (Fin m → V) → Prop) : Prop :=
  ∃ (k : ℕ) (φ : SetFormula (m + k)) (params : Fin k → V),
    ∀ xs : Fin m → V, P xs ↔ φ.Eval mem (Fin.append xs params)

private def sfNot {k : ℕ} (p : SetFormula k) : SetFormula k := .imp p .bot
private def sfAnd {k : ℕ} (p q : SetFormula k) : SetFormula k := sfNot (.imp p (sfNot q))
private def sfOr {k : ℕ} (p q : SetFormula k) : SetFormula k := .imp (sfNot p) q
private def sfIff {k : ℕ} (p q : SetFormula k) : SetFormula k := sfAnd (.imp p q) (.imp q p)
private def sfEx {k : ℕ} (p : SetFormula (k + 1)) : SetFormula k := sfNot (.all (sfNot p))

private def sfRen : ∀ {k l : ℕ}, (Fin k → Fin l) → SetFormula k → SetFormula l
  | _, _, σ, .mem i j => .mem (σ i) (σ j)
  | _, _, σ, .eq i j => .eq (σ i) (σ j)
  | _, _, _, .bot => .bot
  | _, _, σ, .imp p q => .imp (sfRen σ p) (sfRen σ q)
  | _, _, σ, .all p => .all (sfRen (Fin.cases 0 (fun j => (σ j).succ)) p)

private theorem sfRen_eval {k l : ℕ} (σ : Fin k → Fin l) (p : SetFormula k) (env : Fin l → V) :
    (sfRen σ p).Eval mem env ↔ p.Eval mem (env ∘ σ) := by
  induction p generalizing l with
  | mem i j => rfl
  | eq i j => rfl
  | bot => rfl
  | imp p q ihp ihq => simp [sfRen, SetFormula.Eval, ihp, ihq]
  | all p ih =>
    simp only [sfRen, SetFormula.Eval]
    refine forall_congr' fun x => (ih _ _).trans ?_
    have h : Fin.cases x env ∘ Fin.cases 0 (fun j => (σ j).succ) = Fin.cases x (env ∘ σ) := by
      ext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [h]

private theorem isDef_mem {m : ℕ} (i j : Fin m) :
    IsDef mem (fun xs : Fin m → V => mem (xs i) (xs j)) :=
  ⟨0, .mem (i.castAdd 0) (j.castAdd 0), Fin.elim0, fun _ => by simp [SetFormula.Eval]⟩

private theorem isDef_eq {m : ℕ} (i j : Fin m) :
    IsDef mem (fun xs : Fin m → V => xs i = xs j) :=
  ⟨0, .eq (i.castAdd 0) (j.castAdd 0), Fin.elim0, fun _ => by simp [SetFormula.Eval]⟩

private theorem isDef_const {m : ℕ} (i : Fin m) (c : V) :
    IsDef mem (fun xs : Fin m → V => xs i = c) :=
  ⟨1, .eq (i.castAdd 1) (Fin.natAdd m 0), fun _ => c, fun xs => by
    simp [SetFormula.Eval, Fin.append_left, Fin.append_right]⟩

private theorem isDef_mem_const {m : ℕ} (i : Fin m) (c : V) :
    IsDef mem (fun xs : Fin m → V => mem (xs i) c) :=
  ⟨1, .mem (i.castAdd 1) (Fin.natAdd m 0), fun _ => c, fun xs => by
    simp [SetFormula.Eval, Fin.append_left, Fin.append_right]⟩

private theorem isDef_const_mem {m : ℕ} (c : V) (i : Fin m) :
    IsDef mem (fun xs : Fin m → V => mem c (xs i)) :=
  ⟨1, .mem (Fin.natAdd m 0) (i.castAdd 1), fun _ => c, fun xs => by
    simp [SetFormula.Eval, Fin.append_left, Fin.append_right]⟩

private theorem isDef_false {m : ℕ} : IsDef mem (fun _ : Fin m → V => False) :=
  ⟨0, .bot, Fin.elim0, fun _ => Iff.rfl⟩

private theorem isDef_true {m : ℕ} : IsDef mem (fun _ : Fin m → V => True) :=
  ⟨0, .imp .bot .bot, Fin.elim0, fun _ => by simp [SetFormula.Eval]⟩

private theorem isDef_not {m : ℕ} {P : (Fin m → V) → Prop} (hP : IsDef mem P) :
    IsDef mem (fun xs => ¬ P xs) := by
  rcases hP with ⟨k, φ, ps, hφ⟩
  exact ⟨k, sfNot φ, ps, fun xs => by simp [sfNot, SetFormula.Eval, hφ]⟩

private theorem isDef_imp {m : ℕ} {P Q : (Fin m → V) → Prop}
    (hP : IsDef mem P) (hQ : IsDef mem Q) : IsDef mem (fun xs => P xs → Q xs) := by
  rcases hP with ⟨k₁, φ₁, p₁, h₁⟩
  rcases hQ with ⟨k₂, φ₂, p₂, h₂⟩
  let σ₁ : Fin (m + k₁) → Fin (m + (k₁ + k₂)) :=
    Fin.addCases (fun i => i.castAdd (k₁ + k₂)) (fun j => Fin.natAdd m (j.castAdd k₂))
  let σ₂ : Fin (m + k₂) → Fin (m + (k₁ + k₂)) :=
    Fin.addCases (fun i => i.castAdd (k₁ + k₂)) (fun j => Fin.natAdd m (Fin.natAdd k₁ j))
  refine ⟨k₁ + k₂, .imp (sfRen σ₁ φ₁) (sfRen σ₂ φ₂), Fin.append p₁ p₂, fun xs => ?_⟩
  simp only [SetFormula.Eval, sfRen_eval, h₁, h₂]
  have e₁ : Fin.append xs (Fin.append p₁ p₂) ∘ σ₁ = Fin.append xs p₁ := by
    ext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;>
      simp [σ₁, Fin.append_left, Fin.append_right]
  have e₂ : Fin.append xs (Fin.append p₁ p₂) ∘ σ₂ = Fin.append xs p₂ := by
    ext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;>
      simp [σ₂, Fin.append_left, Fin.append_right]
  rw [e₁, e₂]

private theorem isDef_and {m : ℕ} {P Q : (Fin m → V) → Prop}
    (hP : IsDef mem P) (hQ : IsDef mem Q) : IsDef mem (fun xs => P xs ∧ Q xs) := by
  have h := isDef_not (isDef_imp hP (isDef_not hQ))
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, fun xs => by
    have := h.choose_spec.choose_spec.choose_spec xs; tauto⟩

private theorem isDef_or {m : ℕ} {P Q : (Fin m → V) → Prop}
    (hP : IsDef mem P) (hQ : IsDef mem Q) : IsDef mem (fun xs => P xs ∨ Q xs) := by
  have h := isDef_imp (isDef_not hP) hQ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, fun xs => by
    have := h.choose_spec.choose_spec.choose_spec xs; tauto⟩

private theorem isDef_iff {m : ℕ} {P Q : (Fin m → V) → Prop}
    (hP : IsDef mem P) (hQ : IsDef mem Q) : IsDef mem (fun xs => P xs ↔ Q xs) := by
  have h := isDef_and (isDef_imp hP hQ) (isDef_imp hQ hP)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, fun xs => by
    have := h.choose_spec.choose_spec.choose_spec xs; tauto⟩

private theorem isDef_all {m : ℕ} {P : (Fin (m + 1) → V) → Prop} (hP : IsDef mem P) :
    IsDef mem (fun xs : Fin m → V => ∀ x : V, P (Fin.cases x xs)) := by
  rcases hP with ⟨k, φ, ps, hφ⟩
  have _ : m + 1 + k = (m + k) + 1 := Nat.add_right_comm m 1 k
  let σ : Fin (m + 1 + k) → Fin ((m + k) + 1) :=
    Fin.addCases
      (Fin.cases 0 (fun i => (i.castAdd k).succ))
      (fun j => (Fin.natAdd m j).succ)
  refine ⟨k, .all (sfRen σ φ), ps, fun xs => forall_congr' fun x => ?_⟩
  rw [hφ, sfRen_eval]
  have e : Fin.cases x (Fin.append xs ps) ∘ σ = Fin.append (Fin.cases x xs) ps := by
    ext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · refine Fin.cases ?_ (fun i' => ?_) i <;> simp [σ, Fin.append_left]
    · simp [σ, Fin.append_right]
  rw [e]

private theorem isDef_ex {m : ℕ} {P : (Fin (m + 1) → V) → Prop} (hP : IsDef mem P) :
    IsDef mem (fun xs : Fin m → V => ∃ x : V, P (Fin.cases x xs)) := by
  have h := isDef_not (isDef_all (isDef_not hP))
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose, fun xs => by
    have := h.choose_spec.choose_spec.choose_spec xs; simpa using this⟩

private theorem isDef_comp {m l : ℕ} {P : (Fin m → V) → Prop} (τ : Fin m → Fin l)
    (hP : IsDef mem P) : IsDef mem (fun ys : Fin l → V => P (ys ∘ τ)) := by
  rcases hP with ⟨k, φ, ps, hφ⟩
  let σ : Fin (m + k) → Fin (l + k) :=
    Fin.addCases (fun i => (τ i).castAdd k) (fun j => Fin.natAdd l j)
  refine ⟨k, sfRen σ φ, ps, fun ys => ?_⟩
  dsimp only; rw [hφ, sfRen_eval]
  have e : Fin.append ys ps ∘ σ = Fin.append (ys ∘ τ) ps := by
    ext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;>
      simp [σ, Fin.append_left, Fin.append_right]
  rw [e]

private theorem isDef_iff_of_eq {m : ℕ} {P Q : (Fin m → V) → Prop}
    (h : ∀ xs, P xs ↔ Q xs) (hQ : IsDef mem Q) : IsDef mem P := by
  rcases hQ with ⟨k, φ, ps, hφ⟩
  exact ⟨k, φ, ps, fun xs => (h xs).trans (hφ xs)⟩

private theorem isDef_withC {m : ℕ} (c : V) {P : (Fin (m + 1) → V) → Prop} (hP : IsDef mem P) :
    IsDef mem (fun xs : Fin m → V => P (Fin.cases c xs)) :=
  isDef_iff_of_eq (fun _ => ⟨fun h => ⟨c, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩)
    (isDef_ex (isDef_and (isDef_const 0 c) hP))

private theorem isDef_finAll {m r : ℕ} {P : Fin r → (Fin m → V) → Prop}
    (hP : ∀ i, IsDef mem (P i)) : IsDef mem (fun xs => ∀ i, P i xs) := by
  induction r with
  | zero => exact isDef_iff_of_eq (fun _ => ⟨fun _ => trivial, fun _ i => i.elim0⟩) isDef_true
  | succ r ih =>
    exact isDef_iff_of_eq (fun _ => Fin.forall_fin_succ)
      (isDef_and (hP 0) (ih (fun j => hP j.succ)))

private theorem zf_sep (hZF : ModelsZF mem) (a : V) {P : V → Prop}
    (hP : IsDef mem (m := 1) (fun xs => P (xs 0))) :
    ∃ s, ∀ z, mem z s ↔ mem z a ∧ P z := by
  rcases hP with ⟨k, φ, ps, hφ⟩
  let σ : Fin (1 + k) → Fin (k + 1) :=
    Fin.addCases (fun _ => 0) (fun j => j.succ)
  rcases hZF.2.2.2.2.2.2.2.1 k (sfRen σ φ) ps a with ⟨s, hs⟩
  refine ⟨s, fun z => (hs z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only at hφ; rw [hφ (fun _ => z), sfRen_eval]
  have e : Fin.cases z ps ∘ σ = Fin.append (fun _ : Fin 1 => z) ps := by
    ext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · rw [Fin.eq_zero i]; simp [σ, Fin.append_left]
    · simp [σ, Fin.append_right]
  rw [e]

private theorem zf_rep (hZF : ModelsZF mem) (a : V) {R : V → V → Prop}
    (hR : IsDef mem (m := 2) (fun xs => R (xs 1) (xs 0)))
    (huniq : ∀ u, mem u a → ∀ v₁ v₂, R u v₁ → R u v₂ → v₁ = v₂) :
    ∃ b, ∀ v, mem v b ↔ ∃ u, mem u a ∧ R u v := by
  rcases hR with ⟨k, φ, ps, hφ⟩
  let σ : Fin (2 + k) → Fin (k + 2) :=
    Fin.addCases (Fin.cases 0 (fun _ => 1)) (fun j => j.succ.succ)
  have key : ∀ u v, (sfRen σ φ).Eval mem (Fin.cases v (Fin.cases u ps)) ↔ R u v := fun u v => by
    rw [sfRen_eval]
    have e : Fin.cases v (Fin.cases u ps) ∘ σ =
        Fin.append (Fin.cases v (fun _ : Fin 1 => u)) ps := by
      ext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · refine Fin.cases ?_ (fun i' => ?_) i
        · simp [σ, Fin.append_left]
        · rw [Fin.eq_zero i']; rfl
      · simp [σ, Fin.append_right]
    rw [e, ← hφ (Fin.cases v (fun _ : Fin 1 => u))]; rfl
  rcases hZF.2.2.2.2.2.2.2.2 k (sfRen σ φ) ps a
    (fun u hu v₁ v₂ h₁ h₂ => huniq u hu v₁ v₂ ((key u v₁).mp h₁) ((key u v₂).mp h₂)) with ⟨b, hb⟩
  exact ⟨b, fun v => (hb v).trans (exists_congr fun u => and_congr_right fun _ => key u v)⟩

-- Definability of all basic internal predicates
private theorem isDef_isEmpty {m : ℕ} (i : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsEmpty mem (xs i)) :=
  isDef_all (isDef_not (isDef_mem 0 i.succ))

private theorem isDef_isUPair {m : ℕ} (a b p : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsUPair mem (xs a) (xs b) (xs p)) :=
  isDef_all (isDef_iff (isDef_mem 0 p.succ) (isDef_or (isDef_eq 0 a.succ) (isDef_eq 0 b.succ)))

private theorem isDef_isOPair {m : ℕ} (a b p : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsOPair mem (xs a) (xs b) (xs p)) :=
  isDef_ex (isDef_ex (isDef_and (isDef_isUPair a.succ.succ a.succ.succ 1)
    (isDef_and (isDef_isUPair a.succ.succ b.succ.succ 0) (isDef_isUPair 1 0 p.succ.succ))))

private theorem isDef_isSucc {m : ℕ} (x s : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsSucc mem (xs x) (xs s)) :=
  isDef_all (isDef_iff (isDef_mem 0 s.succ) (isDef_or (isDef_mem 0 x.succ) (isDef_eq 0 x.succ)))

private theorem isDef_mapsTo {m : ℕ} (f a b : Fin m) :
    IsDef mem (fun xs : Fin m → V => MapsTo mem (xs f) (xs a) (xs b)) :=
  isDef_ex (isDef_and (isDef_mem 0 f.succ) (isDef_isOPair a.succ b.succ 0))

private theorem isDef_isFunc {m : ℕ} (f a b : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsFunc mem (xs f) (xs a) (xs b)) :=
  isDef_and
    (isDef_all (isDef_imp (isDef_mem 0 f.succ)
      (isDef_ex (isDef_ex (isDef_and (isDef_mem 1 a.succ.succ.succ)
        (isDef_and (isDef_mem 0 b.succ.succ.succ) (isDef_isOPair 1 0 2)))))))
    (isDef_all (isDef_imp (isDef_mem 0 a.succ)
      (isDef_ex (isDef_and (isDef_mem 0 b.succ.succ)
        (isDef_and (isDef_mapsTo f.succ.succ 1 0)
          (isDef_all (isDef_imp (isDef_mapsTo f.succ.succ.succ 2 0) (isDef_eq 0 1))))))))

private theorem isDef_isInjFunc {m : ℕ} (f a b : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsInjFunc mem (xs f) (xs a) (xs b)) :=
  isDef_and (isDef_isFunc f a b)
    (isDef_all (isDef_all (isDef_all
      (isDef_imp (isDef_mem 2 a.succ.succ.succ)
        (isDef_imp (isDef_mem 1 a.succ.succ.succ)
          (isDef_imp (isDef_mapsTo f.succ.succ.succ 2 0)
            (isDef_imp (isDef_mapsTo f.succ.succ.succ 1 0) (isDef_eq 2 1))))))))

private theorem isDef_isBijFunc {m : ℕ} (f a b : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsBijFunc mem (xs f) (xs a) (xs b)) :=
  isDef_and (isDef_isInjFunc f a b)
    (isDef_all (isDef_imp (isDef_mem 0 b.succ)
      (isDef_ex (isDef_and (isDef_mem 0 a.succ.succ) (isDef_mapsTo f.succ.succ 0 1)))))

private theorem isDef_cardLE {m : ℕ} (a b : Fin m) :
    IsDef mem (fun xs : Fin m → V => CardLE mem (xs a) (xs b)) :=
  isDef_ex (isDef_isInjFunc 0 a.succ b.succ)

private theorem isDef_isBinRelOn {m : ℕ} (a r : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsBinRelOn mem (xs a) (xs r)) :=
  isDef_all (isDef_imp (isDef_mem 0 r.succ)
    (isDef_ex (isDef_ex (isDef_and (isDef_mem 1 a.succ.succ.succ)
      (isDef_and (isDef_mem 0 a.succ.succ.succ) (isDef_isOPair 1 0 2))))))

private theorem isDef_evalOn {r k m : ℕ} (a : Fin m) (e : Fin r → Fin m) (v : Fin k → Fin m)
    (φ : RelFormula r k) :
    IsDef mem (fun xs : Fin m → V => φ.EvalOn mem (xs a) (xs ∘ e) (xs ∘ v)) := by
  induction φ generalizing m with
  | rel i x y => exact isDef_mapsTo (e i) (v x) (v y)
  | eq x y => exact isDef_eq (v x) (v y)
  | bot => exact isDef_false
  | imp p q ihp ihq => exact isDef_imp (ihp a e v) (ihq a e v)
  | all p ih =>
    exact isDef_all (isDef_imp (isDef_mem 0 a.succ)
      (isDef_iff_of_eq
        (P := fun ys => p.EvalOn mem (ys a.succ) ((fun t => ys t.succ) ∘ e)
          (Fin.cases (ys 0) ((fun t => ys t.succ) ∘ v)))
        (fun ys => by
          have hv : ys ∘ Fin.cases (0 : Fin (m + 1)) (fun j => (v j).succ) =
              Fin.cases (ys 0) ((fun t => ys t.succ) ∘ v) :=
            funext fun j => Fin.cases rfl (fun _ => rfl) j
          rw [hv]; rfl)
        (ih a.succ (fun i => (e i).succ) (Fin.cases 0 (fun j => (v j).succ)))))

private theorem isDef_encodes {r m : ℕ} (a : Fin m) (e : Fin r → Fin m) (u : Fin m) :
    IsDef mem (fun xs : Fin m → V => EncodesRelTuple mem (xs a) (xs ∘ e) (xs u)) := by
  induction r generalizing m with
  | zero => exact isDef_isEmpty u
  | succ r ih =>
    exact isDef_and (isDef_isBinRelOn a (e 0))
      (isDef_ex (isDef_and (ih a.succ (fun j => (e j.succ).succ) 0)
        (isDef_isOPair (e 0).succ 0 u.succ)))

private theorem isDef_exVec : ∀ (r : ℕ) {m : ℕ} {P : (Fin r → V) → (Fin m → V) → Prop},
    (∀ {l : ℕ} (e : Fin r → Fin l) (f : Fin m → Fin l),
      IsDef mem (fun ys : Fin l → V => P (ys ∘ e) (ys ∘ f))) →
    IsDef mem (fun xs : Fin m → V => ∃ E : Fin r → V, P E xs)
  | 0, _, _, hP =>
    isDef_iff_of_eq (fun xs =>
      ⟨fun ⟨E, h⟩ => (show E = xs ∘ Fin.elim0 from funext fun i => i.elim0) ▸ h,
       fun h => ⟨xs ∘ Fin.elim0, h⟩⟩)
      (hP Fin.elim0 id)
  | r + 1, _, P, hP =>
    isDef_iff_of_eq
      (fun _ =>
        ⟨fun ⟨E, h⟩ => ⟨E 0, fun j => E j.succ,
          (show (Fin.cases (E 0) (fun j => E j.succ) : Fin (r + 1) → V) = E from
            funext fun i => Fin.cases rfl (fun _ => rfl) i).symm ▸ h⟩,
         fun ⟨x, E', h⟩ => ⟨Fin.cases x E', h⟩⟩)
      (isDef_ex (isDef_exVec r (P := fun E' ys => P (Fin.cases (ys 0) E') (fun i => ys i.succ))
        (fun e f => isDef_iff_of_eq
          (fun zs => by
            have e1 : (Fin.cases (zs (f 0)) (zs ∘ e) : Fin (r + 1) → V) =
                zs ∘ Fin.cases (f 0) e := funext fun i => Fin.cases rfl (fun _ => rfl) i
            dsimp only [Function.comp_apply]; rw [e1]; rfl)
          (hP (Fin.cases (f 0) e) (fun i => f i.succ)))))

private theorem isDef_isModelOn {r m : ℕ} (a u : Fin m) (φ : RelSentence r) :
    IsDef mem (fun xs : Fin m → V => IsModelOn mem (xs a) φ (xs u)) :=
  isDef_exVec r fun e f => isDef_and (isDef_encodes (f a) e (f u))
    (isDef_iff_of_eq (fun ys => by
      have : ys ∘ (Fin.elim0 : Fin 0 → _) = Fin.elim0 := funext fun i => i.elim0
      dsimp only [Function.comp_apply]; rw [this]) (isDef_evalOn (f a) e Fin.elim0 φ))

private theorem isDef_areIsoOn {r m : ℕ} (a u₁ u₂ : Fin m) :
    IsDef mem (fun xs : Fin m → V => AreIsoOn (r := r) mem (xs a) (xs u₁) (xs u₂)) :=
  isDef_exVec r fun e₁ f₁ =>
    isDef_exVec r fun e₂ f₂ =>
      isDef_ex (isDef_and (isDef_encodes (f₂ (f₁ a)).succ (fun i => (f₂ (e₁ i)).succ) (f₂ (f₁ u₁)).succ)
        (isDef_and (isDef_encodes (f₂ (f₁ a)).succ (fun i => (e₂ i).succ) (f₂ (f₁ u₂)).succ)
          (isDef_and (isDef_isBijFunc 0 (f₂ (f₁ a)).succ (f₂ (f₁ a)).succ)
            (isDef_finAll fun i =>
              isDef_all (isDef_all (isDef_all (isDef_all
                (isDef_imp (isDef_mem 3 (f₂ (f₁ a)).succ.succ.succ.succ.succ)
                  (isDef_imp (isDef_mem 2 (f₂ (f₁ a)).succ.succ.succ.succ.succ)
                    (isDef_imp (isDef_mapsTo 4 3 1)
                      (isDef_imp (isDef_mapsTo 4 2 0)
                        (isDef_iff (isDef_mapsTo (f₂ (e₁ i)).succ.succ.succ.succ.succ 3 2)
                          (isDef_mapsTo (e₂ i).succ.succ.succ.succ.succ 1 0)))))))))))))

private theorem isDef_isIsoTypeSet {r m : ℕ} (a mv : Fin m) (φ : RelSentence r) :
    IsDef mem (fun xs : Fin m → V => IsIsoTypeSet mem (xs a) φ (xs mv)) :=
  isDef_all (isDef_iff (isDef_mem 0 mv.succ)
    (isDef_ex (isDef_and (isDef_isModelOn a.succ.succ 0 φ)
      (isDef_all (isDef_iff (isDef_mem 0 2)
        (isDef_and (isDef_isModelOn a.succ.succ.succ 0 φ)
          (isDef_areIsoOn (r := r) a.succ.succ.succ 1 0)))))))

private theorem isDef_isFinInterval {m : ℕ} (n iv : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsFinInterval mem (xs n) (xs iv)) :=
  isDef_all (isDef_iff (isDef_mem 0 iv.succ)
    (isDef_and (isDef_or (isDef_mem 0 n.succ) (isDef_eq 0 n.succ)) (isDef_not (isDef_isEmpty 0))))

end Definability

section ZFBasics

variable {V : Type} {mem : V → V → Prop}

private theorem zf_ext (hZF : ModelsZF mem) {x y : V} (h : ∀ z, mem z x ↔ mem z y) : x = y :=
  hZF.1 x y h

private theorem mem_irrefl (hZF : ModelsZF mem) (x : V) : ¬ mem x x := by
  intro hx
  rcases hZF.2.2.1 x x with ⟨s, hs⟩
  rcases hZF.2.2.2.2.2.2.1 s ⟨x, (hs x).mpr (Or.inl rfl)⟩ with ⟨y, hy, hdisj⟩
  rcases (hs y).mp hy with rfl | rfl <;> exact hdisj y hx (hs y |>.mpr (Or.inl rfl))

private theorem mem_asymm (hZF : ModelsZF mem) {x y : V} (hxy : mem x y) (hyx : mem y x) :
    False := by
  rcases hZF.2.2.1 x y with ⟨p, hp⟩
  rcases hZF.2.2.2.2.2.2.1 p ⟨x, (hp x).mpr (Or.inl rfl)⟩ with ⟨w, hw, hdisj⟩
  rcases (hp w).mp hw with rfl | rfl
  · exact hdisj y hyx ((hp y).mpr (Or.inr rfl))
  · exact hdisj x hxy ((hp x).mpr (Or.inl rfl))

private noncomputable def empV (hZF : ModelsZF mem) : V := hZF.2.1.choose
private theorem empV_spec (hZF : ModelsZF mem) : IsEmpty mem (empV hZF) := hZF.2.1.choose_spec
private theorem not_mem_emp (hZF : ModelsZF mem) (z : V) : ¬ mem z (empV hZF) := empV_spec hZF z
private theorem eq_emp (hZF : ModelsZF mem) {e : V} (he : IsEmpty mem e) : e = empV hZF :=
  zf_ext hZF fun z => ⟨fun h => (he z h).elim, fun h => (not_mem_emp hZF z h).elim⟩

private noncomputable def upairV (hZF : ModelsZF mem) (a b : V) : V := (hZF.2.2.1 a b).choose
private theorem mem_upair (hZF : ModelsZF mem) {a b z : V} :
    mem z (upairV hZF a b) ↔ z = a ∨ z = b := (hZF.2.2.1 a b).choose_spec z
private theorem upair_spec (hZF : ModelsZF mem) (a b : V) :
    IsUPair mem a b (upairV hZF a b) := (hZF.2.2.1 a b).choose_spec

private noncomputable def opairV (hZF : ModelsZF mem) (a b : V) : V :=
  upairV hZF (upairV hZF a a) (upairV hZF a b)

private theorem opair_spec (hZF : ModelsZF mem) (a b : V) :
    IsOPair mem a b (opairV hZF a b) :=
  ⟨upairV hZF a a, upairV hZF a b, upair_spec hZF a a, upair_spec hZF a b,
    upair_spec hZF _ _⟩

private theorem isOPair_iff (hZF : ModelsZF mem) {a b p : V} :
    IsOPair mem a b p ↔ p = opairV hZF a b := by
  refine ⟨fun ⟨s, d, hs, hd, hp⟩ => ?_, fun h => h ▸ opair_spec hZF a b⟩
  have es : s = upairV hZF a a := zf_ext hZF fun z => (hs z).trans (mem_upair hZF).symm
  have ed : d = upairV hZF a b := zf_ext hZF fun z => (hd z).trans (mem_upair hZF).symm
  subst es; subst ed
  exact zf_ext hZF fun z => (hp z).trans (mem_upair hZF).symm

private theorem opair_inj (hZF : ModelsZF mem) {a₁ b₁ a₂ b₂ : V}
    (h : opairV hZF a₁ b₁ = opairV hZF a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have upair_eq : ∀ {x y u v : V}, upairV hZF x y = upairV hZF u v →
      (x = u ∨ x = v) ∧ (y = u ∨ y = v) := fun {x y u v} he =>
    ⟨(mem_upair hZF).mp (he ▸ (mem_upair hZF).mpr (Or.inl rfl)),
     (mem_upair hZF).mp (he ▸ (mem_upair hZF).mpr (Or.inr rfl))⟩
  have ⟨h1, h2⟩ := upair_eq h
  have ha : a₁ = a₂ := by
    rcases h1 with hs | hs
    · exact (upair_eq hs).1.elim id id
    · exact ((upair_eq hs.symm).1.elim id id).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases h2 with hd | hd
  · have hb₁ : b₁ = a₁ := (upair_eq hd).2.elim id id
    subst hb₁
    rcases (upair_eq h.symm).2 with hd' | hd' <;> exact ((upair_eq hd').2.elim id id).symm
  · rcases (upair_eq hd).2 with rfl | h'
    · exact ((upair_eq hd.symm).2.elim id id).symm
    · exact h'

private theorem isOPair_inj (hZF : ModelsZF mem) {a₁ b₁ a₂ b₂ p : V}
    (h₁ : IsOPair mem a₁ b₁ p) (h₂ : IsOPair mem a₂ b₂ p) : a₁ = a₂ ∧ b₁ = b₂ :=
  opair_inj hZF (((isOPair_iff hZF).mp h₁).symm.trans ((isOPair_iff hZF).mp h₂))

private theorem mapsTo_iff (hZF : ModelsZF mem) {f a b : V} :
    MapsTo mem f a b ↔ mem (opairV hZF a b) f :=
  ⟨fun ⟨_, hp, ho⟩ => (isOPair_iff hZF).mp ho ▸ hp, fun h => ⟨_, h, opair_spec hZF a b⟩⟩

private noncomputable def sUnionV (hZF : ModelsZF mem) (x : V) : V := (hZF.2.2.2.1 x).choose
private theorem mem_sUnion (hZF : ModelsZF mem) {x z : V} :
    mem z (sUnionV hZF x) ↔ ∃ y, mem y x ∧ mem z y := (hZF.2.2.2.1 x).choose_spec z

private noncomputable def bunionV (hZF : ModelsZF mem) (a b : V) : V :=
  sUnionV hZF (upairV hZF a b)
private theorem mem_bunion (hZF : ModelsZF mem) {a b z : V} :
    mem z (bunionV hZF a b) ↔ mem z a ∨ mem z b := by
  rw [bunionV, mem_sUnion hZF]
  exact ⟨fun ⟨y, hy, hz⟩ => (mem_upair hZF).mp hy |>.elim (fun e => Or.inl (e ▸ hz))
      (fun e => Or.inr (e ▸ hz)),
    fun h => h.elim (fun ha => ⟨a, (mem_upair hZF).mpr (Or.inl rfl), ha⟩)
      (fun hb => ⟨b, (mem_upair hZF).mpr (Or.inr rfl), hb⟩)⟩

private noncomputable def succV (hZF : ModelsZF mem) (x : V) : V :=
  bunionV hZF x (upairV hZF x x)
private theorem mem_succ (hZF : ModelsZF mem) {x z : V} :
    mem z (succV hZF x) ↔ mem z x ∨ z = x := by
  simp [succV, mem_bunion hZF, mem_upair hZF]
private theorem isSucc_iff (hZF : ModelsZF mem) {x s : V} :
    IsSucc mem x s ↔ s = succV hZF x :=
  ⟨fun h => zf_ext hZF fun z => (h z).trans (mem_succ hZF).symm,
   fun h _ => h ▸ mem_succ hZF⟩

private noncomputable def insV (hZF : ModelsZF mem) (a x : V) : V :=
  bunionV hZF x (upairV hZF a a)
private theorem mem_ins (hZF : ModelsZF mem) {a x z : V} :
    mem z (insV hZF a x) ↔ mem z x ∨ z = a := by
  simp [insV, mem_bunion hZF, mem_upair hZF]

private noncomputable def powV (hZF : ModelsZF mem) (x : V) : V := (hZF.2.2.2.2.1 x).choose
private theorem mem_pow (hZF : ModelsZF mem) {x z : V} :
    mem z (powV hZF x) ↔ ∀ w, mem w z → mem w x := (hZF.2.2.2.2.1 x).choose_spec z

private theorem opair_mem_pow_pow (hZF : ModelsZF mem) {a b A B : V}
    (ha : mem a A) (hb : mem b B) :
    mem (opairV hZF a b) (powV hZF (powV hZF (bunionV hZF A B))) := by
  rw [mem_pow hZF]
  intro w hw
  rw [opairV, mem_upair hZF] at hw
  rw [mem_pow hZF]
  intro z hz
  rw [mem_bunion hZF]
  rcases hw with rfl | rfl <;> rcases (mem_upair hZF).mp hz with rfl | rfl
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inr hb

private noncomputable def prodV (hZF : ModelsZF mem) (A B : V) : V :=
  (zf_sep hZF (powV hZF (powV hZF (bunionV hZF A B)))
    (P := fun p => ∃ a, mem a A ∧ ∃ b, mem b B ∧ IsOPair mem a b p)
    (isDef_ex (isDef_and (isDef_mem_const 0 A)
      (isDef_ex (isDef_and (isDef_mem_const 0 B) (isDef_isOPair 1 0 2)))))).choose

private theorem mem_prod (hZF : ModelsZF mem) {A B p : V} :
    mem p (prodV hZF A B) ↔ ∃ a, mem a A ∧ ∃ b, mem b B ∧ p = opairV hZF a b := by
  have hs := (zf_sep hZF (powV hZF (powV hZF (bunionV hZF A B)))
    (P := fun p => ∃ a, mem a A ∧ ∃ b, mem b B ∧ IsOPair mem a b p)
    (isDef_ex (isDef_and (isDef_mem_const 0 A)
      (isDef_ex (isDef_and (isDef_mem_const 0 B) (isDef_isOPair 1 0 2)))))).choose_spec p
  refine hs.trans ⟨fun ⟨_, a, ha, b, hb, ho⟩ => ⟨a, ha, b, hb, (isOPair_iff hZF).mp ho⟩,
    fun ⟨a, ha, b, hb, hp⟩ => ⟨hp ▸ opair_mem_pow_pow hZF ha hb, a, ha, b, hb,
      hp ▸ opair_spec hZF a b⟩⟩

private theorem mk_func (hZF : ModelsZF mem) (A B : V) {R : V → V → Prop}
    (hR : IsDef mem (m := 2) (fun xs => R (xs 1) (xs 0)))
    (htot : ∀ a, mem a A → ∃ b, mem b B ∧ R a b ∧ ∀ b', R a b' → b' = b) :
    ∃ f, IsFunc mem f A B ∧ ∀ a b, MapsTo mem f a b ↔ mem a A ∧ R a b := by
  have hdef : IsDef mem (m := 1) (fun xs => ∃ a, mem a A ∧ ∃ b, mem b B ∧
      IsOPair mem a b (xs 0) ∧ R a b) :=
    isDef_ex (isDef_and (isDef_mem_const 0 A) (isDef_ex (isDef_and (isDef_mem_const 0 B)
      (isDef_and (isDef_isOPair 1 0 2) (isDef_comp (Fin.cases 0 (fun _ => 1)) hR)))))
  rcases zf_sep hZF (prodV hZF A B) (P := fun p => ∃ a, mem a A ∧ ∃ b, mem b B ∧ IsOPair mem a b p ∧ R a b) hdef with ⟨f, hf⟩
  have hmap : ∀ a b, MapsTo mem f a b ↔ mem a A ∧ R a b := fun a b => by
    rw [mapsTo_iff hZF, hf, mem_prod hZF]
    refine ⟨fun ⟨_, a', ha', b', _, ho, hr⟩ => ?_, fun ⟨ha, hr⟩ => ?_⟩
    · rcases opair_inj hZF ((isOPair_iff hZF).mp ho).symm with ⟨rfl, rfl⟩
      exact ⟨ha', hr⟩
    · rcases htot a ha with ⟨b₀, hb₀, _, hu⟩
      have hb : mem b B := hu b hr ▸ hb₀
      exact ⟨⟨a, ha, b, hb, rfl⟩, a, ha, b, hb, opair_spec hZF a b, hr⟩
  refine ⟨f, ⟨fun p hp => ?_, fun a ha => ?_⟩, hmap⟩
  · rcases (hf p).mp hp with ⟨_, a, ha, b, hb, ho, _⟩
    exact ⟨a, b, ha, hb, ho⟩
  · rcases htot a ha with ⟨b, hb, hr, hu⟩
    exact ⟨b, hb, (hmap a b).mpr ⟨ha, hr⟩, fun b' hb' => hu b' ((hmap a b').mp hb').2⟩

private theorem func_unique (_hZF : ModelsZF mem) {f A B a b₁ b₂ : V}
    (hf : IsFunc mem f A B) (ha : mem a A) (h₁ : MapsTo mem f a b₁) (h₂ : MapsTo mem f a b₂) :
    b₁ = b₂ := by
  rcases hf.2 a ha with ⟨b, _, _, hu⟩
  exact (hu b₁ h₁).trans (hu b₂ h₂).symm

private theorem bij_id (hZF : ModelsZF mem) (A : V) :
    ∃ f, IsBijFunc mem f A A ∧ ∀ a b, MapsTo mem f a b ↔ mem a A ∧ b = a := by
  rcases mk_func hZF A A (R := fun a b => b = a) (isDef_eq 0 1)
    (fun a ha => ⟨a, ha, rfl, fun _ h => h⟩) with ⟨f, hf, hm⟩
  refine ⟨f, ⟨⟨hf, fun a₁ a₂ b _ _ h₁ h₂ => ?_⟩, fun b hb => ⟨b, hb, (hm b b).mpr ⟨hb, rfl⟩⟩⟩, hm⟩
  rw [hm] at h₁ h₂; exact h₁.2.symm.trans h₂.2

private theorem bij_symm (hZF : ModelsZF mem) {f A B : V} (hf : IsBijFunc mem f A B) :
    ∃ g, IsBijFunc mem g B A ∧ ∀ b a, MapsTo mem g b a ↔ MapsTo mem f a b := by
  have hm_dom : ∀ a b, MapsTo mem f a b → mem a A ∧ mem b B := fun a b ⟨p, hp, ho⟩ => by
    rcases hf.1.1.1 p hp with ⟨a', b', ha', hb', ho'⟩
    rcases isOPair_inj hZF ho ho' with ⟨rfl, rfl⟩; exact ⟨ha', hb'⟩
  rcases mk_func hZF B A (R := fun b a => MapsTo mem f a b)
    (isDef_ex (isDef_and (isDef_mem_const 0 f) (isDef_isOPair 1 2 0)))
    (fun b hb => by
      rcases hf.2 b hb with ⟨a, ha, hab⟩
      exact ⟨a, ha, hab, fun a' ha' => hf.1.2 a' a b (hm_dom a' b ha').1 ha ha' hab⟩)
    with ⟨g, hg, hm⟩
  have hiff : ∀ b a, MapsTo mem g b a ↔ MapsTo mem f a b := fun b a =>
    (hm b a).trans ⟨fun h => h.2, fun h => ⟨(hm_dom a b h).2, h⟩⟩
  refine ⟨g, ⟨⟨hg, fun b₁ b₂ a _ _ h₁ h₂ => ?_⟩, fun a ha => ?_⟩, hiff⟩
  · rw [hiff] at h₁ h₂; exact func_unique hZF hf.1.1 (hm_dom a b₁ h₁).1 h₁ h₂
  · rcases hf.1.1.2 a ha with ⟨b, hb, hab, _⟩; exact ⟨b, hb, (hiff b a).mpr hab⟩

private theorem inj_comp (hZF : ModelsZF mem) {f g A B C : V}
    (hf : IsInjFunc mem f A B) (hg : IsInjFunc mem g B C) :
    ∃ h, IsInjFunc mem h A C ∧ ∀ a c, MapsTo mem h a c ↔
      mem a A ∧ ∃ b, MapsTo mem f a b ∧ MapsTo mem g b c := by
  rcases mk_func hZF A C (R := fun a c => ∃ b, MapsTo mem f a b ∧ MapsTo mem g b c)
    (isDef_ex (isDef_and
      (isDef_ex (isDef_and (isDef_mem_const 0 f) (isDef_isOPair 3 1 0)))
      (isDef_ex (isDef_and (isDef_mem_const 0 g) (isDef_isOPair 1 2 0)))))
    (fun a ha => by
      rcases hf.1.2 a ha with ⟨b, hb, hab, hub⟩
      rcases hg.1.2 b hb with ⟨c, hc, hbc, huc⟩
      exact ⟨c, hc, ⟨b, hab, hbc⟩, fun c' ⟨b', hab', hbc'⟩ => huc c' (hub b' hab' ▸ hbc')⟩)
    with ⟨h, hh, hm⟩
  refine ⟨h, ⟨hh, fun a₁ a₂ c ha₁ ha₂ h₁ h₂ => ?_⟩, hm⟩
  rcases (hm a₁ c).mp h₁ with ⟨_, b₁, hf₁, hg₁⟩
  rcases (hm a₂ c).mp h₂ with ⟨_, b₂, hf₂, hg₂⟩
  have hb₁ : mem b₁ B := by
    rcases hf.1.2 a₁ ha₁ with ⟨b, hb, _, hu⟩; exact hu b₁ hf₁ ▸ hb
  have hb₂ : mem b₂ B := by
    rcases hf.1.2 a₂ ha₂ with ⟨b, hb, _, hu⟩; exact hu b₂ hf₂ ▸ hb
  have eb : b₁ = b₂ := hg.2 b₁ b₂ c hb₁ hb₂ hg₁ hg₂
  subst eb; exact hf.2 a₁ a₂ b₁ ha₁ ha₂ hf₁ hf₂

private theorem bij_comp (hZF : ModelsZF mem) {f g A B C : V}
    (hf : IsBijFunc mem f A B) (hg : IsBijFunc mem g B C) :
    ∃ h, IsBijFunc mem h A C := by
  rcases inj_comp hZF hf.1 hg.1 with ⟨h, hh, hm⟩
  refine ⟨h, hh, fun c hc => ?_⟩
  rcases hg.2 c hc with ⟨b, hb, hbc⟩
  rcases hf.2 b hb with ⟨a, ha, hab⟩
  exact ⟨a, ha, (hm a c).mpr ⟨ha, b, hab, hbc⟩⟩

-- Properties of ω
private theorem emp_mem_omega (hZF : ModelsZF mem) {ω : V} (hω : IsOmega mem ω) :
    mem (empV hZF) ω :=
  (hω _).mpr fun _ hw => by rcases hw.1 with ⟨e, he, he0⟩; rwa [eq_emp hZF he0] at he

private theorem succ_mem_omega (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω)
    (hn : mem n ω) : mem (succV hZF n) ω :=
  (hω _).mpr fun w hw => by
    rcases hw.2 n ((hω n).mp hn w hw) with ⟨s, hs, hss⟩
    rwa [(isSucc_iff hZF).mp hss] at hs

private theorem omega_ind (hZF : ModelsZF mem) {ω : V} (hω : IsOmega mem ω)
    {P : V → Prop} (hP : IsDef mem (m := 1) (fun xs => P (xs 0)))
    (h0 : P (empV hZF)) (hs : ∀ n, mem n ω → P n → P (succV hZF n)) :
    ∀ n, mem n ω → P n := by
  rcases zf_sep hZF ω hP with ⟨w, hw⟩
  have hind : IsInductive mem w :=
    ⟨⟨empV hZF, (hw _).mpr ⟨emp_mem_omega hZF hω, h0⟩, empV_spec hZF⟩,
     fun x hx => ⟨succV hZF x,
       (hw _).mpr ⟨succ_mem_omega hZF hω ((hw x).mp hx).1,
         hs x ((hw x).mp hx).1 ((hw x).mp hx).2⟩,
       (isSucc_iff hZF).mpr rfl⟩⟩
  exact fun n hn => ((hw n).mp ((hω n).mp hn w hind)).2

private theorem omega_cases (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω) (hn : mem n ω) :
    n = empV hZF ∨ ∃ m, mem m ω ∧ n = succV hZF m := by
  refine omega_ind hZF hω
    (P := fun x => x = empV hZF ∨ ∃ m, mem m ω ∧ IsSucc mem m x)
    (isDef_or (isDef_const 0 (empV hZF))
      (isDef_ex (isDef_and (isDef_mem_const 0 ω) (isDef_isSucc 0 1))))
    (Or.inl rfl) (fun m hm _ => Or.inr ⟨m, hm, (isSucc_iff hZF).mpr rfl⟩) n hn |>.imp id
    fun ⟨m, hm, hms⟩ => ⟨m, hm, (isSucc_iff hZF).mp hms⟩

private theorem omega_trans (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω) (hn : mem n ω) :
    ∀ {x y}, mem y n → mem x y → mem x n := by
  intro x y hy hx; exact omega_ind hZF hω
    (P := fun n => ∀ y, mem y n → ∀ x, mem x y → mem x n)
    (isDef_all (isDef_imp (isDef_mem 0 1) (isDef_all (isDef_imp (isDef_mem 0 1) (isDef_mem 0 2)))))
    (fun _ h => (not_mem_emp hZF _ h).elim)
    (fun _ _ ih y hy x hx => by
      rw [mem_succ hZF] at hy ⊢
      rcases hy with hy | rfl
      · exact Or.inl (ih y hy x hx)
      · exact Or.inl hx) n hn y hy x hx

private theorem omega_mem_omega (hZF : ModelsZF mem) {ω n x : V} (hω : IsOmega mem ω)
    (hn : mem n ω) (hx : mem x n) : mem x ω :=
  omega_ind hZF hω
    (P := fun n => ∀ x, mem x n → mem x ω)
    (isDef_all (isDef_imp (isDef_mem 0 1) (isDef_mem_const 0 ω)))
    (fun _ h => (not_mem_emp hZF _ h).elim)
    (fun _ hm ih x hx => (mem_succ hZF).mp hx |>.elim (ih x) (fun e => e ▸ hm)) n hn x hx

private theorem succ_inj (hZF : ModelsZF mem) {a b : V}
    (h : succV hZF a = succV hZF b) : a = b := by
  have ha : mem a (succV hZF b) := h ▸ (mem_succ hZF).mpr (Or.inr rfl)
  have hb : mem b (succV hZF a) := h.symm ▸ (mem_succ hZF).mpr (Or.inr rfl)
  rcases (mem_succ hZF).mp ha with hab | hab
  · rcases (mem_succ hZF).mp hb with hba | hba
    · exact (mem_asymm hZF hab hba).elim
    · exact hba.symm
  · exact hab

private theorem emp_le_omega (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω)
    (hn : mem n ω) : mem (empV hZF) n ∨ n = empV hZF :=
  omega_ind hZF hω (P := fun x => mem (empV hZF) x ∨ x = empV hZF)
    (isDef_or (isDef_const_mem (empV hZF) 0) (isDef_const 0 (empV hZF)))
    (Or.inr rfl)
    (fun _ _ ih => Or.inl ((mem_succ hZF).mpr (ih.elim Or.inl (fun e => Or.inr e.symm)))) n hn

private theorem succ_le_of_mem (hZF : ModelsZF mem) {ω m n : V} (hω : IsOmega mem ω)
    (hn : mem n ω) (h : mem m n) : mem (succV hZF m) n ∨ succV hZF m = n := by
  have key := omega_ind hZF hω
    (P := fun n => ∀ m, mem m n → ∃ s, IsSucc mem m s ∧ (mem s n ∨ s = n))
    (isDef_all (isDef_imp (isDef_mem 0 1)
      (isDef_ex (isDef_and (isDef_isSucc 1 0) (isDef_or (isDef_mem 0 2) (isDef_eq 0 2))))))
    (fun _ h => (not_mem_emp hZF _ h).elim)
    (fun _ _ ih m hm => by
      rcases (mem_succ hZF).mp hm with hmk | rfl
      · rcases ih m hmk with ⟨s, hs, hsk⟩
        exact ⟨s, hs, Or.inl ((mem_succ hZF).mpr hsk)⟩
      · exact ⟨succV hZF m, (isSucc_iff hZF).mpr rfl, Or.inr rfl⟩) n hn m h
  rcases key with ⟨s, hs, hsn⟩; rwa [(isSucc_iff hZF).mp hs] at hsn

private theorem omega_trichotomy (hZF : ModelsZF mem) {ω m n : V} (hω : IsOmega mem ω)
    (hm : mem m ω) (hn : mem n ω) : mem m n ∨ m = n ∨ mem n m := by
  refine omega_ind hZF hω
    (P := fun n => ∀ m, mem m ω → mem m n ∨ m = n ∨ mem n m)
    (isDef_all (isDef_imp (isDef_mem_const 0 ω)
      (isDef_or (isDef_mem 0 1) (isDef_or (isDef_eq 0 1) (isDef_mem 1 0)))))
    (fun m hm => (emp_le_omega hZF hω hm).elim (fun h => Or.inr (Or.inr h))
      (fun h => Or.inr (Or.inl h)))
    (fun _ _ ih m hm => ?_) n hn m hm
  rcases ih m hm with hmk | rfl | hkm
  · exact Or.inl ((mem_succ hZF).mpr (Or.inl hmk))
  · exact Or.inl ((mem_succ hZF).mpr (Or.inr rfl))
  · rcases succ_le_of_mem hZF hω hm hkm with h1 | h2
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2.symm)

private theorem omega_min (hZF : ModelsZF mem) {ω : V} (hω : IsOmega mem ω)
    {P : V → Prop} (hP : IsDef mem (m := 1) (fun xs => P (xs 0)))
    {n : V} (hn : mem n ω) (hPn : P n) :
    ∃ m, mem m ω ∧ P m ∧ ∀ k, mem k m → ¬ P k := by
  by_contra hno
  have hall : ∀ r, mem r ω → ∀ k, mem k r → ¬ P k :=
    omega_ind hZF hω (P := fun r => ∀ k, mem k r → ¬ P k)
      (isDef_all (isDef_imp (isDef_mem 0 1)
        (isDef_not (isDef_comp (fun _ => 0) hP))))
      (fun _ h => (not_mem_emp hZF _ h).elim)
      (fun r hr ih k hk hPk => by
        rcases (mem_succ hZF).mp hk with hkr | rfl
        · exact ih k hkr hPk
        · exact hno ⟨_, hr, hPk, ih⟩)
  exact hall (succV hZF n) (succ_mem_omega hZF hω hn) n ((mem_succ hZF).mpr (Or.inr rfl)) hPn

-- Internal ω-recursion (choice-free in ZF)
private theorem omega_rec (hZF : ModelsZF mem) {ω : V} (hω : IsOmega mem ω)
    (B z₀ : V) (hz₀ : mem z₀ B) {Step : V → V → Prop}
    (hStep : IsDef mem (m := 2) (fun xs => Step (xs 1) (xs 0)))
    (htot : ∀ u, mem u B → ∃ v, mem v B ∧ Step u v ∧ ∀ v', Step u v' → v' = v) :
    ∃ g, IsFunc mem g ω B ∧ MapsTo mem g (empV hZF) z₀ ∧
      ∀ n u, mem n ω → MapsTo mem g n u → ∃ v, Step u v ∧ MapsTo mem g (succV hZF n) v := by
  let Att (n h : V) : Prop :=
    ∃ s, IsSucc mem n s ∧ IsFunc mem h s B ∧ MapsTo mem h (empV hZF) z₀ ∧
      ∀ k k' u v, mem k n → IsSucc mem k k' → MapsTo mem h k u → Step u v → MapsTo mem h k' v
  have hAttDef : IsDef mem (m := 2) (fun xs => Att (xs 1) (xs 0)) :=
    isDef_ex (isDef_and (isDef_isSucc 2 0)
      (isDef_and (isDef_withC B (isDef_isFunc 2 1 0))
        (isDef_and
          (isDef_withC (empV hZF) (isDef_withC z₀ (isDef_mapsTo 3 1 0)))
          (isDef_all (isDef_all (isDef_all (isDef_all
            (isDef_imp (isDef_mem 3 6)
              (isDef_imp (isDef_isSucc 3 2)
                (isDef_imp (isDef_mapsTo 5 3 1)
                  (isDef_imp (isDef_comp (Fin.cases 0 (fun _ => 1)) hStep)
                    (isDef_mapsTo 5 2 0))))))))))))
  have att_agree : ∀ n, mem n ω → ∀ h₁ h₂, Att n h₁ → ∀ m, mem m ω →
      (mem m n ∨ m = n) → Att m h₂ →
      ∀ k, (mem k m ∨ k = m) → ∀ v, MapsTo mem h₁ k v ↔ MapsTo mem h₂ k v := by
    intro n hn h₁ h₂ ha₁ m hm hmn ha₂
    rcases ha₁ with ⟨s₁, hs₁, hf₁, h0₁, hst₁⟩
    rcases ha₂ with ⟨s₂, hs₂, hf₂, h0₂, hst₂⟩
    rw [isSucc_iff hZF] at hs₁ hs₂; subst hs₁; subst hs₂
    have sub_eq : ∀ k, (mem k m ∨ k = m) → ∃ v, MapsTo mem h₁ k v ∧ MapsTo mem h₂ k v := by
      have ind := omega_ind hZF hω
        (P := fun k => (mem k m ∨ k = m) → ∃ v, MapsTo mem h₁ k v ∧ MapsTo mem h₂ k v)
        (isDef_imp (isDef_or (isDef_mem_const 0 m) (isDef_const 0 m))
          (isDef_ex (isDef_and
            (isDef_withC h₁ (isDef_mapsTo 0 2 1))
            (isDef_withC h₂ (isDef_mapsTo 0 2 1)))))
        (fun _ => ⟨z₀, h0₁, h0₂⟩)
        (fun k hk ih hkm => by
          have hkm' : mem k m := by
            rcases hkm with h1 | h2
            · exact omega_trans hZF hω hm h1 ((mem_succ hZF).mpr (Or.inr rfl))
            · rw [← h2]; exact (mem_succ hZF).mpr (Or.inr rfl)
          have hkn : mem k n := hmn.elim (fun h => omega_trans hZF hω hn h hkm') (fun e => e ▸ hkm')
          rcases ih (Or.inl hkm') with ⟨u, hu₁, hu₂⟩
          have huB : mem u B := by
            rcases hf₂.2 k ((mem_succ hZF).mpr (Or.inl hkm')) with ⟨b, hb, _, hu⟩
            exact hu u hu₂ ▸ hb
          rcases htot u huB with ⟨v, _, huv, _⟩
          exact ⟨v, hst₁ k _ u v hkn ((isSucc_iff hZF).mpr rfl) hu₁ huv,
                    hst₂ k _ u v hkm' ((isSucc_iff hZF).mpr rfl) hu₂ huv⟩)
      exact fun k hk => ind k (hk.elim (omega_mem_omega hZF hω hm) (fun e => e ▸ hm)) hk
    intro k hk v
    have hks₂ : mem k (succV hZF m) := (mem_succ hZF).mpr hk
    have hks₁ : mem k (succV hZF n) := (mem_succ hZF).mpr <| by
      rcases hk with hkm | rfl
      · exact Or.inl (hmn.elim (fun h => omega_trans hZF hω hn h hkm) (fun e => e ▸ hkm))
      · exact hmn
    rcases sub_eq k hk with ⟨v₀, hv₁, hv₂⟩
    exact ⟨fun h => func_unique hZF hf₁ hks₁ h hv₁ ▸ hv₂,
           fun h => func_unique hZF hf₂ hks₂ h hv₂ ▸ hv₁⟩
  have att_ex : ∀ n, mem n ω → ∃ h, Att n h :=
    omega_ind hZF hω (P := fun n => ∃ h, Att n h)
      (isDef_ex (isDef_comp (Fin.cases 0 (fun _ => 1)) hAttDef))
      (by
        rcases mk_func hZF (succV hZF (empV hZF)) B (R := fun _ v => v = z₀)
          (isDef_const 0 z₀) (fun _ _ => ⟨z₀, hz₀, rfl, fun _ h => h⟩) with ⟨h, hf, hm⟩
        exact ⟨h, _, (isSucc_iff hZF).mpr rfl, hf,
          (hm _ _).mpr ⟨(mem_succ hZF).mpr (Or.inr rfl), rfl⟩,
          fun _ _ _ _ hk => (not_mem_emp hZF _ hk).elim⟩)
      (fun n hn ⟨h, s, hs, hf, h0, hst⟩ => by
        rw [isSucc_iff hZF] at hs; subst hs
        rcases hf.2 n ((mem_succ hZF).mpr (Or.inr rfl)) with ⟨u, huB, hnu, _⟩
        rcases htot u huB with ⟨v, hvB, huv, _⟩
        let sn := succV hZF n
        rcases mk_func hZF (succV hZF sn) B
          (R := fun k w => (mem k sn ∧ MapsTo mem h k w) ∨ (k = sn ∧ w = v))
          (isDef_or
            (isDef_and (isDef_mem_const 1 sn)
              (isDef_withC h (isDef_mapsTo 0 2 1)))
            (isDef_and (isDef_const 1 sn) (isDef_const 0 v)))
          (fun k hk => by
            rcases (mem_succ hZF).mp hk with hks | rfl
            · rcases hf.2 k hks with ⟨w, hwB, hkw, huw⟩
              exact ⟨w, hwB, Or.inl ⟨hks, hkw⟩, fun w' hw' =>
                hw'.elim (fun x => huw w' x.2) (fun x => (mem_irrefl hZF sn (x.1 ▸ hks)).elim)⟩
            · exact ⟨v, hvB, Or.inr ⟨rfl, rfl⟩, fun w' hw' =>
                hw'.elim (fun x => (mem_irrefl hZF sn x.1).elim) (fun x => x.2)⟩)
          with ⟨h', hf', hm'⟩
        have h0s : mem (empV hZF) sn :=
          (mem_succ hZF).mpr ((emp_le_omega hZF hω hn).elim Or.inl (fun e => Or.inr e.symm))
        refine ⟨h', _, (isSucc_iff hZF).mpr rfl, hf',
          (hm' _ _).mpr ⟨(mem_succ hZF).mpr (Or.inl h0s), Or.inl ⟨h0s, h0⟩⟩,
          fun k k' u' v' hks hk' hku' hstep => ?_⟩
        rw [isSucc_iff hZF] at hk'; subst hk'
        have hku : MapsTo mem h k u' :=
          ((hm' k u').mp hku').2.elim And.right (fun x => by rw [x.1] at hks; exact (mem_irrefl hZF sn hks).elim)
        rcases (mem_succ hZF).mp hks with hkn | ekn
        · have hk's : mem (succV hZF k) sn := (mem_succ hZF).mpr (succ_le_of_mem hZF hω hn hkn)
          exact (hm' _ _).mpr ⟨(mem_succ hZF).mpr (Or.inl hk's),
            Or.inl ⟨hk's, hst k _ u' v' hkn ((isSucc_iff hZF).mpr rfl) hku hstep⟩⟩
        · subst k
          have eu : u' = u := func_unique hZF hf hks hku hnu
          subst eu
          rcases htot u' huB with ⟨v₀, _, hv₀, huv₀⟩
          have ev : v' = v := (huv₀ v' hstep).trans (huv₀ v huv).symm
          subst ev
          exact (hm' _ _).mpr ⟨(mem_succ hZF).mpr (Or.inr rfl), Or.inr ⟨rfl, rfl⟩⟩)
  rcases mk_func hZF ω B (R := fun n w => ∃ h, Att n h ∧ MapsTo mem h n w)
    (isDef_ex (isDef_and (isDef_comp (Fin.cases 0 (fun _ => 2)) hAttDef) (isDef_mapsTo 0 2 1)))
    (fun n hn => by
      rcases att_ex n hn with ⟨h, ha⟩
      rcases ha with ⟨s, hs, hf, h0, hst⟩
      have ha' : Att n h := ⟨s, hs, hf, h0, hst⟩
      rw [isSucc_iff hZF] at hs
      rcases hf.2 n (hs ▸ (mem_succ hZF).mpr (Or.inr rfl)) with ⟨w, hwB, hnw, huw⟩
      exact ⟨w, hwB, ⟨h, ha', hnw⟩, fun w' ⟨h', ha'', hnw'⟩ =>
        huw w' ((att_agree n hn h h' ha' n hn (Or.inr rfl) ha'' n (Or.inr rfl) w').mpr hnw')⟩)
    with ⟨g, hg, hm⟩
  refine ⟨g, hg, ?_, fun n u hn hnu => ?_⟩
  · rcases att_ex (empV hZF) (emp_mem_omega hZF hω) with ⟨h, ha⟩
    exact (hm _ _).mpr ⟨emp_mem_omega hZF hω, h, ha, ha.choose_spec.2.2.1⟩
  · have sn_w := succ_mem_omega hZF hω hn
    rcases att_ex (succV hZF n) sn_w with ⟨h, ha⟩
    rcases (hm n u).mp hnu with ⟨_, h₀, ha₀, hnu₀⟩
    have hn_h : MapsTo mem h n u :=
      (att_agree _ sn_w h h₀ ha n hn (Or.inl ((mem_succ hZF).mpr (Or.inr rfl)))
        ha₀ n (Or.inr rfl) u).mpr hnu₀
    have huB : mem u B := by
      rcases hg.2 n hn with ⟨b, hb, _, hu⟩; exact hu u hnu ▸ hb
    rcases htot u huB with ⟨v, _, huv, _⟩
    exact ⟨v, huv, (hm _ _).mpr ⟨sn_w, h, ha, ha.choose_spec.2.2.2 n _ u v
      ((mem_succ hZF).mpr (Or.inr rfl)) ((isSucc_iff hZF).mpr rfl) hn_h huv⟩⟩

-- Internal V-finiteness and Pigeonhole Principle
private def IsVFin (mem : V → V → Prop) (ω A : V) : Prop :=
  ∃ n f, mem n ω ∧ IsBijFunc mem f n A

private theorem isDef_isVFin {m : ℕ} (ω : V) (a : Fin m) :
    IsDef mem (fun xs : Fin m → V => IsVFin mem ω (xs a)) :=
  isDef_ex (isDef_ex (isDef_and (isDef_mem_const 1 ω) (isDef_isBijFunc 0 1 a.succ.succ)))

private theorem vfin_emp (hZF : ModelsZF mem) {ω : V} (hω : IsOmega mem ω) :
    IsVFin mem ω (empV hZF) := by
  rcases bij_id hZF (empV hZF) with ⟨f, hf, _⟩
  exact ⟨empV hZF, f, emp_mem_omega hZF hω, hf⟩

private theorem vfin_ins (hZF : ModelsZF mem) {ω A a : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) : IsVFin mem ω (insV hZF a A) := by
  by_cases ha : mem a A
  · have heq : insV hZF a A = A := zf_ext hZF fun z =>
      (mem_ins hZF).trans ⟨fun h => h.elim id (fun e => e ▸ ha), Or.inl⟩
    rwa [heq]
  · rcases hA with ⟨n, f, hn, hf⟩
    rcases mk_func hZF (succV hZF n) (insV hZF a A)
      (R := fun k y => (mem k n ∧ MapsTo mem f k y) ∨ (k = n ∧ y = a))
      (isDef_or
        (isDef_and (isDef_mem_const 1 n)
          (isDef_withC f (isDef_mapsTo 0 2 1)))
        (isDef_and (isDef_const 1 n) (isDef_const 0 a)))
      (fun k hk => by
        rcases (mem_succ hZF).mp hk with hkn | ek
        · rcases hf.1.1.2 k hkn with ⟨y, hy, hky, huy⟩
          exact ⟨y, (mem_ins hZF).mpr (Or.inl hy), Or.inl ⟨hkn, hky⟩, fun y' hy' =>
            hy'.elim (fun x => huy y' x.2) (fun x => (mem_irrefl hZF n (x.1 ▸ hkn)).elim)⟩
        · exact ⟨a, (mem_ins hZF).mpr (Or.inr rfl), Or.inr ⟨ek, rfl⟩, fun y' hy' =>
            hy'.elim (fun x => (mem_irrefl hZF n (ek ▸ x.1)).elim) (fun x => x.2)⟩)
      with ⟨g, hg, hm⟩
    refine ⟨succV hZF n, g, succ_mem_omega hZF hω hn, ⟨hg, fun k₁ k₂ y _ _ h₁ h₂ => ?_⟩,
      fun y hy => ?_⟩
    · have map_in : ∀ k y, MapsTo mem f k y → mem k n → mem y A := fun k y h hk => by
        rcases hf.1.1.2 k hk with ⟨b, hb, _, hu⟩; exact hu y h ▸ hb
      rcases ((hm k₁ y).mp h₁).2 with ⟨hk₁, hf₁⟩ | ⟨ek₁, ey₁⟩ <;>
      rcases ((hm k₂ y).mp h₂).2 with ⟨hk₂, hf₂⟩ | ⟨ek₂, ey₂⟩
      · exact hf.1.2 k₁ k₂ y hk₁ hk₂ hf₁ hf₂
      · exact (ha (ey₂ ▸ map_in k₁ y hf₁ hk₁)).elim
      · exact (ha (ey₁ ▸ map_in k₂ y hf₂ hk₂)).elim
      · exact ek₁.trans ek₂.symm
    · rcases (mem_ins hZF).mp hy with hyA | ey
      · rcases hf.2 y hyA with ⟨k, hk, hky⟩
        exact ⟨k, (mem_succ hZF).mpr (Or.inl hk),
          (hm k y).mpr ⟨(mem_succ hZF).mpr (Or.inl hk), Or.inl ⟨hk, hky⟩⟩⟩
      · exact ⟨n, (mem_succ hZF).mpr (Or.inr rfl),
          (hm n y).mpr ⟨(mem_succ hZF).mpr (Or.inr rfl), Or.inr ⟨rfl, ey⟩⟩⟩

private theorem sdiffV_ex (hZF : ModelsZF mem) (A B : V) :
    ∃ D, ∀ z, mem z D ↔ mem z A ∧ ¬ mem z B :=
  zf_sep hZF A (isDef_not (isDef_mem_const 0 B))

private noncomputable def sdiffV (hZF : ModelsZF mem) (A B : V) : V :=
  (sdiffV_ex hZF A B).choose
private theorem mem_sdiff (hZF : ModelsZF mem) {A B z : V} :
    mem z (sdiffV hZF A B) ↔ mem z A ∧ ¬ mem z B := (sdiffV_ex hZF A B).choose_spec z

private theorem vfin_bunion (hZF : ModelsZF mem) {ω A B : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) (hB : IsVFin mem ω B) : IsVFin mem ω (bunionV hZF A B) := by
  rcases hB with ⟨n, f, hn, hf⟩
  have step : ∀ k, mem k ω → ∀ C, IsVFin mem ω C → ∀ g, IsBijFunc mem g k C →
      IsVFin mem ω (bunionV hZF A C) :=
    omega_ind hZF hω
      (P := fun k => ∀ C, IsVFin mem ω C → ∀ g, IsBijFunc mem g k C →
        ∀ U, (∀ z, mem z U ↔ mem z A ∨ mem z C) → IsVFin mem ω U)
      (isDef_all (isDef_imp (isDef_isVFin ω 0)
        (isDef_all (isDef_imp (isDef_isBijFunc 0 2 1)
          (isDef_all (isDef_imp
            (isDef_all (isDef_iff (isDef_mem 0 1)
              (isDef_or (isDef_mem_const 0 A) (isDef_mem 0 3))))
            (isDef_isVFin ω 0)))))))
      (fun C _ g hg U hU => by
        have hC0 : ∀ z, ¬ mem z C := fun z hz => by
          rcases hg.2 z hz with ⟨x, hx, _⟩; exact not_mem_emp hZF x hx
        have : U = A := zf_ext hZF fun z => (hU z).trans
          ⟨fun h => h.elim id (fun hc => (hC0 z hc).elim), Or.inl⟩
        rwa [this])
      (fun k hk_w ih C _ g hg U hU => by
        rcases hg.1.1.2 k ((mem_succ hZF).mpr (Or.inr rfl)) with ⟨c, hcC, hkc, _⟩
        let C' := sdiffV hZF C (upairV hZF c c)
        rcases zf_sep hZF g (P := fun p => ∃ x, mem x k ∧ ∃ y, IsOPair mem x y p)
          (isDef_ex (isDef_and (isDef_mem_const 0 k) (isDef_ex (isDef_isOPair 1 0 2))))
          with ⟨g', hg'⟩
        have hgm : ∀ x y, MapsTo mem g' x y ↔ mem x k ∧ MapsTo mem g x y := fun x y => by
          rw [mapsTo_iff hZF, mapsTo_iff hZF, hg']
          exact ⟨fun ⟨h, x', hx', _, ho⟩ =>
            ⟨(opair_inj hZF ((isOPair_iff hZF).mp ho).symm).1 ▸ hx', h⟩,
            fun ⟨hx, h⟩ => ⟨h, x, hx, y, opair_spec hZF x y⟩⟩
        have hne_c : ∀ x y, mem x k → MapsTo mem g x y → y ≠ c := fun x y hx hxy he => by
          subst he
          have ek := hg.1.2 x k y ((mem_succ hZF).mpr (Or.inl hx))
            ((mem_succ hZF).mpr (Or.inr rfl)) hxy hkc
          exact mem_irrefl hZF k (ek ▸ hx)
        have hbij' : IsBijFunc mem g' k C' := by
          refine ⟨⟨⟨fun p hp => ?_, fun x hx => ?_⟩, fun x₁ x₂ y hx₁ hx₂ h₁ h₂ => ?_⟩,
            fun y hy => ?_⟩
          · rcases (hg' p).mp hp with ⟨hpg, x, hx, y, ho⟩
            have hxy : MapsTo mem g x y := ⟨p, hpg, ho⟩
            rcases hg.1.1.2 x ((mem_succ hZF).mpr (Or.inl hx)) with ⟨y₀, hy₀, _, hu⟩
            have hyC : mem y C := hu y hxy ▸ hy₀
            exact ⟨x, y, hx, (mem_sdiff hZF).mpr ⟨hyC, fun hc =>
              hne_c x y hx hxy ((mem_upair hZF).mp hc |>.elim id id)⟩, ho⟩
          · rcases hg.1.1.2 x ((mem_succ hZF).mpr (Or.inl hx)) with ⟨y, hy, hxy, hu⟩
            refine ⟨y, (mem_sdiff hZF).mpr ⟨hy, fun hc =>
              hne_c x y hx hxy ((mem_upair hZF).mp hc |>.elim id id)⟩,
              (hgm x y).mpr ⟨hx, hxy⟩, fun y' hy' => hu y' ((hgm x y').mp hy').2⟩
          · exact hg.1.2 x₁ x₂ y ((mem_succ hZF).mpr (Or.inl hx₁))
              ((mem_succ hZF).mpr (Or.inl hx₂)) ((hgm x₁ y).mp h₁).2 ((hgm x₂ y).mp h₂).2
          · rcases (mem_sdiff hZF).mp hy with ⟨hyC, hync⟩
            rcases hg.2 y hyC with ⟨x, hxs, hxy⟩
            rcases (mem_succ hZF).mp hxs with hxk | rfl
            · exact ⟨x, hxk, (hgm x y).mpr ⟨hxk, hxy⟩⟩
            · exact (hync ((mem_upair hZF).mpr (Or.inl
                (func_unique hZF hg.1.1 hxs hxy hkc)))).elim
        have hfin' : IsVFin mem ω (bunionV hZF A C') :=
          ih C' ⟨k, g', hk_w, hbij'⟩ g' hbij' _ fun _ => mem_bunion hZF
        have hUeq : U = insV hZF c (bunionV hZF A C') := zf_ext hZF fun z => by
          rw [hU, mem_ins hZF, mem_bunion hZF, mem_sdiff hZF, mem_upair hZF]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h with ha | hc
            · exact Or.inl (Or.inl ha)
            · by_cases ez : z = c
              · exact Or.inr ez
              · exact Or.inl (Or.inr ⟨hc, fun x => ez (x.elim id id)⟩)
          · rcases h with (ha | ⟨hc, _⟩) | rfl
            · exact Or.inl ha
            · exact Or.inr hc
            · exact Or.inr hcC
        rw [hUeq]; exact vfin_ins hZF hω hfin')
    |> fun h k hk C hC g hg => h k hk C hC g hg _ fun _ => mem_bunion hZF
  exact step n hn B ⟨n, f, hn, hf⟩ f hf

private theorem vfin_image_inj (hZF : ModelsZF mem) {ω A B f : V} (_hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) (hf : IsInjFunc mem f A B) (hsurj : ∀ b, mem b B → ∃ a, mem a A ∧ MapsTo mem f a b) :
    IsVFin mem ω B := by
  rcases hA with ⟨n, g, hn, hg⟩
  rcases bij_comp hZF hg ⟨hf, hsurj⟩ with ⟨h, hh⟩
  exact ⟨n, h, hn, hh⟩

private theorem vfin_subset (hZF : ModelsZF mem) {ω A B : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) (hsub : ∀ z, mem z B → mem z A) : IsVFin mem ω B := by
  rcases hA with ⟨n, f, hn, hf⟩
  have ind : ∀ k, mem k ω → ∀ S, (∀ z, mem z S → ∃ i, mem i k ∧ MapsTo mem f i z) →
      IsVFin mem ω S :=
    omega_ind hZF hω
      (P := fun k => ∀ S, (∀ z, mem z S → ∃ i, mem i k ∧ MapsTo mem f i z) → IsVFin mem ω S)
      (isDef_all (isDef_imp
        (isDef_all (isDef_imp (isDef_mem 0 1)
          (isDef_ex (isDef_and (isDef_mem 0 3)
            (isDef_withC f (isDef_mapsTo 0 1 2))))))
        (isDef_isVFin ω 0)))
      (fun S hS => by
        have : S = empV hZF := eq_emp hZF fun z hz => by
          rcases hS z hz with ⟨i, hi, _⟩; exact not_mem_emp hZF i hi
        rw [this]; exact vfin_emp hZF hω)
      (fun k _ ih S hS => by
        by_cases hkn : mem k n
        · rcases hf.1.1.2 k hkn with ⟨a, _, hka, _⟩
          let S' := sdiffV hZF S (upairV hZF a a)
          have hS' : IsVFin mem ω S' := ih S' fun z hz => by
            rcases (mem_sdiff hZF).mp hz with ⟨hzS, hna⟩
            rcases hS z hzS with ⟨i, his, hiz⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨i, hik, hiz⟩
            · exact (hna ((mem_upair hZF).mpr (Or.inl (func_unique hZF hf.1.1 hkn hiz hka)))).elim
          by_cases haS : mem a S
          · have : S = insV hZF a S' := zf_ext hZF fun z => by
              rw [mem_ins hZF, mem_sdiff hZF, mem_upair hZF]
              exact ⟨fun hz => (Classical.em (z = a)).elim Or.inr fun ez => Or.inl ⟨hz, fun h => ez (h.elim id id)⟩,
                fun h => h.elim And.left (fun ez => ez ▸ haS)⟩
            rw [this]; exact vfin_ins hZF hω hS'
          · have : S = S' := zf_ext hZF fun z => by
              rw [mem_sdiff hZF, mem_upair hZF]
              exact ⟨fun hz => ⟨hz, fun h => haS (h.elim id id ▸ hz)⟩, And.left⟩
            rwa [this]
        · exact ih S fun z hz => by
            rcases hS z hz with ⟨i, his, hiz⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨i, hik, hiz⟩
            · rcases hiz with ⟨p, hp, ho⟩
              rcases hf.1.1.1 p hp with ⟨i', _, hi', _, ho'⟩
              exact (hkn ((isOPair_inj hZF ho ho').1 ▸ hi')).elim)
  exact ind n hn B fun z hz => hf.2 z (hsub z hz)

private theorem vfin_rep (hZF : ModelsZF mem) {ω A B : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) {R : V → V → Prop}
    (hR : IsDef mem (m := 2) (fun xs => R (xs 1) (xs 0)))
    (huniq : ∀ a, mem a A → ∀ b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂)
    (hB : ∀ b, mem b B ↔ ∃ a, mem a A ∧ R a b) : IsVFin mem ω B := by
  rcases hA with ⟨n, f, hn, hf⟩
  have ind : ∀ k, mem k ω → ∀ S,
      (∀ b, mem b S ↔ ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧ R a b) →
      IsVFin mem ω S :=
    omega_ind hZF hω
      (P := fun k => ∀ S,
        (∀ b, mem b S ↔ ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧ R a b) →
        IsVFin mem ω S)
      (isDef_all (isDef_imp
        (isDef_all (isDef_iff (isDef_mem 0 1)
          (isDef_ex (isDef_and (isDef_mem 0 3)
            (isDef_ex (isDef_and (isDef_mem_const 0 A)
              (isDef_and (isDef_withC f (isDef_mapsTo 0 2 1))
                (isDef_comp (Fin.cases 2 (fun _ => 0)) hR))))))))
        (isDef_isVFin ω 0)))
      (fun S hS => by
        have : S = empV hZF := eq_emp hZF fun b hb => by
          rcases (hS b).mp hb with ⟨i, hi, _⟩; exact not_mem_emp hZF i hi
        rw [this]; exact vfin_emp hZF hω)
      (fun k _ ih S hS => by
        rcases zf_sep hZF S
          (P := fun b => ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧ R a b)
          (isDef_ex (isDef_and (isDef_mem_const 0 k)
            (isDef_ex (isDef_and (isDef_mem_const 0 A)
              (isDef_and (isDef_withC f (isDef_mapsTo 0 2 1))
                (isDef_comp (Fin.cases 2 (fun _ => 0)) hR))))))
          with ⟨S', hS'⟩
        have hfin' : IsVFin mem ω S' := ih S' fun b => (hS' b).trans
          ⟨And.right, fun ⟨i, hi, rest⟩ =>
            ⟨(hS b).mpr ⟨i, (mem_succ hZF).mpr (Or.inl hi), rest⟩, i, hi, rest⟩⟩
        by_cases hex : ∃ a b, mem a A ∧ MapsTo mem f k a ∧ R a b
        · rcases hex with ⟨a₀, b₀, ha₀, hka₀, hR₀⟩
          have : S = insV hZF b₀ S' := zf_ext hZF fun b => by
            rw [mem_ins hZF, hS', hS]
            refine ⟨fun ⟨i, his, a, ha, hia, hr⟩ => ?_, fun h => ?_⟩
            · rcases (mem_succ hZF).mp his with hik | eik
              · exact Or.inl ⟨⟨i, his, a, ha, hia, hr⟩, i, hik, a, ha, hia, hr⟩
              · have hkn : mem k n := by
                  rcases hka₀ with ⟨p, hp, ho⟩
                  rcases hf.1.1.1 p hp with ⟨i', _, hi', _, ho'⟩
                  exact (isOPair_inj hZF ho ho').1 ▸ hi'
                have ea : a = a₀ := func_unique hZF hf.1.1 hkn (eik ▸ hia) hka₀
                subst ea; exact Or.inr (huniq a ha b b₀ hr hR₀)
            · rcases h with ⟨hs, _⟩ | rfl
              · exact hs
              · exact ⟨k, (mem_succ hZF).mpr (Or.inr rfl), a₀, ha₀, hka₀, hR₀⟩
          rw [this]; exact vfin_ins hZF hω hfin'
        · have : S = S' := zf_ext hZF fun b => by
            rw [hS', hS]
            refine ⟨fun ⟨i, his, a, ha, hia, hr⟩ => ?_, And.left⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨⟨i, his, a, ha, hia, hr⟩, i, hik, a, ha, hia, hr⟩
            · exact (hex ⟨a, b, ha, hia, hr⟩).elim
          rwa [this])
  exact ind n hn B fun b => (hB b).trans
    ⟨fun ⟨a, ha, hr⟩ => by rcases hf.2 a ha with ⟨i, hi, hia⟩; exact ⟨i, hi, a, ha, hia, hr⟩,
     fun ⟨_, _, a, ha, _, hr⟩ => ⟨a, ha, hr⟩⟩

private theorem vfin_prod (hZF : ModelsZF mem) {ω A B : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) (hB : IsVFin mem ω B) : IsVFin mem ω (prodV hZF A B) := by
  rcases hA with ⟨n, f, hn, hf⟩
  have ind : ∀ k, mem k ω → ∀ P,
      (∀ p, mem p P ↔ ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧
        ∃ b, mem b B ∧ IsOPair mem a b p) → IsVFin mem ω P :=
    omega_ind hZF hω
      (P := fun k => ∀ P,
        (∀ p, mem p P ↔ ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧
          ∃ b, mem b B ∧ IsOPair mem a b p) → IsVFin mem ω P)
      (isDef_all (isDef_imp
        (isDef_all (isDef_iff (isDef_mem 0 1)
          (isDef_ex (isDef_and (isDef_mem 0 3)
            (isDef_ex (isDef_and (isDef_mem_const 0 A)
              (isDef_and (isDef_withC f (isDef_mapsTo 0 2 1))
                (isDef_ex (isDef_and (isDef_mem_const 0 B) (isDef_isOPair 1 0 3))))))))))
        (isDef_isVFin ω 0)))
      (fun P hP => by
        have : P = empV hZF := eq_emp hZF fun p hp => by
          rcases (hP p).mp hp with ⟨i, hi, _⟩; exact not_mem_emp hZF i hi
        rw [this]; exact vfin_emp hZF hω)
      (fun k _ ih P hP => by
        rcases zf_sep hZF P
          (P := fun p => ∃ i, mem i k ∧ ∃ a, mem a A ∧ MapsTo mem f i a ∧
            ∃ b, mem b B ∧ IsOPair mem a b p)
          (isDef_ex (isDef_and (isDef_mem_const 0 k)
            (isDef_ex (isDef_and (isDef_mem_const 0 A)
              (isDef_and (isDef_withC f (isDef_mapsTo 0 2 1))
                (isDef_ex (isDef_and (isDef_mem_const 0 B) (isDef_isOPair 1 0 3))))))))
          with ⟨P', hP'⟩
        have hfin' : IsVFin mem ω P' := ih P' fun p => (hP' p).trans
          ⟨And.right, fun ⟨i, hi, r⟩ => ⟨(hP p).mpr ⟨i, (mem_succ hZF).mpr (Or.inl hi), r⟩, i, hi, r⟩⟩
        by_cases hkn : mem k n
        · rcases hf.1.1.2 k hkn with ⟨a₀, ha₀, hka₀, _⟩
          rcases zf_rep hZF B (R := fun b p => IsOPair mem a₀ b p)
            (isDef_withC a₀ (isDef_isOPair 0 2 1))
            (fun _ _ _ _ h₁ h₂ => ((isOPair_iff hZF).mp h₁).trans ((isOPair_iff hZF).mp h₂).symm)
            with ⟨S, hS⟩
          have hfinS : IsVFin mem ω S := vfin_rep hZF hω hB (R := fun b p => IsOPair mem a₀ b p)
            (isDef_withC a₀ (isDef_isOPair 0 2 1))
            (fun _ _ _ _ h₁ h₂ => ((isOPair_iff hZF).mp h₁).trans ((isOPair_iff hZF).mp h₂).symm) hS
          have : P = bunionV hZF P' S := zf_ext hZF fun p => by
            rw [mem_bunion hZF, hP', hS, hP]
            refine ⟨fun ⟨i, his, a, ha, hia, b, hb, ho⟩ => ?_, fun h => ?_⟩
            · rcases (mem_succ hZF).mp his with hik | eik
              · exact Or.inl ⟨⟨i, his, a, ha, hia, b, hb, ho⟩, i, hik, a, ha, hia, b, hb, ho⟩
              · have ea : a = a₀ := func_unique hZF hf.1.1 hkn (eik ▸ hia) hka₀; exact Or.inr ⟨b, hb, ea ▸ ho⟩
            · rcases h with ⟨hp, _⟩ | ⟨b, hb, ho⟩
              · exact hp
              · exact ⟨k, (mem_succ hZF).mpr (Or.inr rfl), a₀, ha₀, hka₀, b, hb, ho⟩
          rw [this]; exact vfin_bunion hZF hω hfin' hfinS
        · have : P = P' := zf_ext hZF fun p => by
            rw [hP', hP]; refine ⟨fun ⟨i, his, a, ha, hia, r⟩ => ?_, And.left⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨⟨i, his, a, ha, hia, r⟩, i, hik, a, ha, hia, r⟩
            · rcases hia with ⟨q, hq, ho⟩; rcases hf.1.1.1 q hq with ⟨i', _, hi', _, ho'⟩
              exact (hkn ((isOPair_inj hZF ho ho').1 ▸ hi')).elim
          rwa [this])
  exact ind n hn (prodV hZF A B) fun p => (mem_prod hZF).trans
    ⟨fun ⟨a, ha, b, hb, hp⟩ => by
      rcases hf.2 a ha with ⟨i, hi, hia⟩
      exact ⟨i, hi, a, ha, hia, b, hb, hp ▸ opair_spec hZF a b⟩,
     fun ⟨_, _, a, ha, _, b, hb, ho⟩ => ⟨a, ha, b, hb, (isOPair_iff hZF).mp ho⟩⟩

private theorem vfin_pow (hZF : ModelsZF mem) {ω A : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) : IsVFin mem ω (powV hZF A) := by
  rcases hA with ⟨n, f, hn, hf⟩
  have ind : ∀ k, mem k ω → ∀ S,
      (∀ z, mem z S → ∃ i, mem i k ∧ MapsTo mem f i z) → IsVFin mem ω (powV hZF S) :=
    omega_ind hZF hω
      (P := fun k => ∀ S, (∀ z, mem z S → ∃ i, mem i k ∧ MapsTo mem f i z) →
        ∀ P, (∀ u, mem u P ↔ ∀ w, mem w u → mem w S) → IsVFin mem ω P)
      (isDef_all (isDef_imp
        (isDef_all (isDef_imp (isDef_mem 0 1)
          (isDef_ex (isDef_and (isDef_mem 0 3)
            (isDef_withC f (isDef_mapsTo 0 1 2))))))
        (isDef_all (isDef_imp
          (isDef_all (isDef_iff (isDef_mem 0 1)
            (isDef_all (isDef_imp (isDef_mem 0 1) (isDef_mem 0 3)))))
          (isDef_isVFin ω 0)))))
      (fun S hS P hP => by
        have hS0 : IsEmpty mem S := fun z hz => by
          rcases hS z hz with ⟨i, hi, _⟩; exact not_mem_emp hZF i hi
        have : P = insV hZF (empV hZF) (empV hZF) := zf_ext hZF fun u => by
          rw [hP, mem_ins hZF]
          exact ⟨fun hu => Or.inr (eq_emp hZF fun w hw => hS0 w (hu w hw)),
            fun h => h.elim (fun x => (not_mem_emp hZF u x).elim)
              (fun e w hw => (not_mem_emp hZF w (e ▸ hw)).elim)⟩
        rw [this]; exact vfin_ins hZF hω (vfin_emp hZF hω))
      (fun k _ ih S hS P hP => by
        by_cases hkn : mem k n
        · rcases hf.1.1.2 k hkn with ⟨a, _, hka, _⟩
          let S' := sdiffV hZF S (upairV hZF a a)
          have hfinP' : IsVFin mem ω (powV hZF S') := ih S' (fun z hz => by
            rcases (mem_sdiff hZF).mp hz with ⟨hzS, hna⟩
            rcases hS z hzS with ⟨i, his, hiz⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨i, hik, hiz⟩
            · exact (hna ((mem_upair hZF).mpr (Or.inl (func_unique hZF hf.1.1 hkn hiz hka)))).elim)
            _ fun _ => mem_pow hZF
          let Rins (u v : V) : Prop := ∀ w, mem w v ↔ mem w u ∨ w = a
          have hRdef : IsDef mem (m := 2) (fun xs => Rins (xs 1) (xs 0)) :=
            isDef_all (isDef_iff (isDef_mem 0 1) (isDef_or (isDef_mem 0 2) (isDef_const 0 a)))
          have hRu : ∀ u, mem u (powV hZF S') → ∀ v₁ v₂, Rins u v₁ → Rins u v₂ → v₁ = v₂ :=
            fun _ _ _ _ h₁ h₂ => zf_ext hZF fun w => (h₁ w).trans (h₂ w).symm
          rcases zf_rep hZF (powV hZF S') hRdef hRu with ⟨Q, hQ⟩
          have hfinQ : IsVFin mem ω Q := vfin_rep hZF hω hfinP' hRdef hRu hQ
          have hsub : ∀ u, mem u P → mem u (bunionV hZF (powV hZF S') Q) := fun u hu => by
            rw [mem_bunion hZF, mem_pow hZF, hQ]
            by_cases hau : mem a u
            · refine Or.inr ⟨sdiffV hZF u (upairV hZF a a), (mem_pow hZF).mpr fun w hw => ?_,
                fun w => ?_⟩
              · rcases (mem_sdiff hZF).mp hw with ⟨hwu, hna⟩
                exact (mem_sdiff hZF).mpr ⟨(hP u).mp hu w hwu, hna⟩
              · rw [mem_sdiff hZF, mem_upair hZF]
                exact ⟨fun h => (Classical.em (w = a)).elim Or.inr fun e => Or.inl ⟨h, fun x => e (x.elim id id)⟩,
                  fun h => h.elim And.left (fun e => e ▸ hau)⟩
            · exact Or.inl fun w hw => (mem_sdiff hZF).mpr ⟨(hP u).mp hu w hw,
                fun h => hau (h |> (mem_upair hZF).mp |>.elim id id ▸ hw)⟩
          exact vfin_subset hZF hω (vfin_bunion hZF hω hfinP' hfinQ) hsub
        · exact ih S (fun z hz => by
            rcases hS z hz with ⟨i, his, hiz⟩
            rcases (mem_succ hZF).mp his with hik | rfl
            · exact ⟨i, hik, hiz⟩
            · rcases hiz with ⟨q, hq, ho⟩; rcases hf.1.1.1 q hq with ⟨i', _, hi', _, ho'⟩
              exact (hkn ((isOPair_inj hZF ho ho').1 ▸ hi')).elim) P hP)
    |> fun h k hk S hS => h k hk S hS _ fun _ => mem_pow hZF
  exact ind n hn A fun z hz => hf.2 z hz

-- Internal Finite Pigeonhole Principle: no injection from a finite ordinal into a proper subset
private theorem not_inj_succ_self (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω)
    (hn : mem n ω) : ¬ CardLE mem (succV hZF n) n := by
  exact omega_ind hZF hω
    (P := fun n => ∀ s, IsSucc mem n s → ¬ CardLE mem s n)
    (isDef_all (isDef_imp (isDef_isSucc 1 0) (isDef_not (isDef_cardLE 0 1))))
    (fun s hs ⟨f, hf⟩ => by
      rw [isSucc_iff hZF] at hs; subst hs
      rcases hf.1.2 (empV hZF) ((mem_succ hZF).mpr (Or.inr rfl)) with ⟨b, hb, _⟩
      exact not_mem_emp hZF b hb)
    (fun k hk ih s hs ⟨f, hf⟩ => by
      rw [isSucc_iff hZF] at hs; subst hs
      let sk := succV hZF k
      rcases hf.1.2 sk ((mem_succ hZF).mpr (Or.inr rfl)) with ⟨y₀, hy₀, hfy₀, _⟩
      -- Swap y₀ with k to restrict f to an injection sk → k
      rcases mk_func hZF sk k
        (R := fun x y => (MapsTo mem f x k ∧ y = y₀) ∨ (¬ MapsTo mem f x k ∧ MapsTo mem f x y))
        (isDef_or
          (isDef_and
            (isDef_withC f (isDef_withC k (isDef_mapsTo 1 3 0)))
            (isDef_const 0 y₀))
          (isDef_and
            (isDef_not (isDef_withC f (isDef_withC k (isDef_mapsTo 1 3 0))))
            (isDef_withC f (isDef_mapsTo 0 2 1))))
        (fun x hx => by
          have hx' : mem x (succV hZF sk) := (mem_succ hZF).mpr (Or.inl hx)
          rcases hf.1.2 x hx' with ⟨y, hy, hxy, huy⟩
          rcases (mem_succ hZF).mp hy with hyk | eyk
          · have hnk : ¬ MapsTo mem f x k := fun h => mem_irrefl hZF k (huy k h ▸ hyk)
            exact ⟨y, hyk, Or.inr ⟨hnk, hxy⟩, fun y' hy' =>
              hy'.elim (fun t => (hnk t.1).elim) (fun t => huy y' t.2)⟩
          · have hy₀k : mem y₀ k := (mem_succ hZF).mp hy₀ |>.elim id fun ey => by
              have ex := hf.2 x sk k hx' ((mem_succ hZF).mpr (Or.inr rfl)) (eyk ▸ hxy) (ey ▸ hfy₀)
              exact (mem_irrefl hZF sk (ex ▸ hx)).elim
            exact ⟨y₀, hy₀k, Or.inl ⟨eyk ▸ hxy, rfl⟩, fun y' hy' =>
              hy'.elim (fun t => t.2) (fun t => (t.1 (eyk ▸ hxy)).elim)⟩)
        with ⟨g, hg, hm⟩
      refine ih sk ((isSucc_iff hZF).mpr rfl) ⟨g, hg, fun x₁ x₂ y hx₁ hx₂ h₁ h₂ => ?_⟩
      have hx₁' : mem x₁ (succV hZF sk) := (mem_succ hZF).mpr (Or.inl hx₁)
      have hx₂' : mem x₂ (succV hZF sk) := (mem_succ hZF).mpr (Or.inl hx₂)
      have hsk' : mem sk (succV hZF sk) := (mem_succ hZF).mpr (Or.inr rfl)
      rcases ((hm x₁ y).mp h₁).2 with ⟨hk₁, ey₁⟩ | ⟨_, hf₁⟩ <;>
      rcases ((hm x₂ y).mp h₂).2 with ⟨hk₂, ey₂⟩ | ⟨_, hf₂⟩
      · exact hf.2 x₁ x₂ k hx₁' hx₂' hk₁ hk₂
      · exact (mem_irrefl hZF sk (hf.2 x₂ sk y₀ hx₂' hsk' (ey₁ ▸ hf₂) hfy₀ ▸ hx₂)).elim
      · exact (mem_irrefl hZF sk (hf.2 x₁ sk y₀ hx₁' hsk' (ey₂ ▸ hf₁) hfy₀ ▸ hx₁)).elim
      · exact hf.2 x₁ x₂ y hx₁' hx₂' hf₁ hf₂) n hn _ ((isSucc_iff hZF).mpr rfl)

private theorem vfin_not_cardLE_ssubset (hZF : ModelsZF mem) {ω A B a₀ : V}
    (hω : IsOmega mem ω) (hB : IsVFin mem ω B) (hsub : ∀ z, mem z B → mem z A)
    (ha₀ : mem a₀ A) (hna₀ : ¬ mem a₀ B) : ¬ CardLE mem A B := by
  rintro ⟨f, hf⟩
  rcases hB with ⟨n, g, hn, hg⟩
  -- Build injection succ n → A via g on n and n ↦ a₀
  rcases mk_func hZF (succV hZF n) A
    (R := fun k x => (mem k n ∧ MapsTo mem g k x) ∨ (k = n ∧ x = a₀))
    (isDef_or
      (isDef_and (isDef_mem_const 1 n)
        (isDef_withC g (isDef_mapsTo 0 2 1)))
      (isDef_and (isDef_const 1 n) (isDef_const 0 a₀)))
    (fun k hk => by
      rcases (mem_succ hZF).mp hk with hkn | ek
      · rcases hg.1.1.2 k hkn with ⟨x, hx, hkx, hux⟩
        exact ⟨x, hsub x hx, Or.inl ⟨hkn, hkx⟩, fun x' hx' =>
          hx'.elim (fun t => hux x' t.2) (fun t => (mem_irrefl hZF n (t.1 ▸ hkn)).elim)⟩
      · exact ⟨a₀, ha₀, Or.inr ⟨ek, rfl⟩, fun x' hx' =>
          hx'.elim (fun t => (mem_irrefl hZF n (ek ▸ t.1)).elim) (fun t => t.2)⟩)
    with ⟨e, he, hm⟩
  have he_inj : IsInjFunc mem e (succV hZF n) A := ⟨he, fun k₁ k₂ x _ _ h₁ h₂ => by
    have inB : ∀ k x, mem k n → MapsTo mem g k x → mem x B := fun k x hk hkx => by
      rcases hg.1.1.2 k hk with ⟨b, hb, _, hu⟩; exact hu x hkx ▸ hb
    rcases ((hm k₁ x).mp h₁).2 with ⟨hk₁, hg₁⟩ | ⟨ek₁, ex₁⟩ <;>
    rcases ((hm k₂ x).mp h₂).2 with ⟨hk₂, hg₂⟩ | ⟨ek₂, ex₂⟩
    · exact hg.1.2 k₁ k₂ x hk₁ hk₂ hg₁ hg₂
    · exact (hna₀ (ex₂ ▸ inB k₁ x hk₁ hg₁)).elim
    · exact (hna₀ (ex₁ ▸ inB k₂ x hk₂ hg₂)).elim
    · exact ek₁.trans ek₂.symm⟩
  rcases bij_symm hZF hg with ⟨gi, hgi, _⟩
  rcases inj_comp hZF he_inj hf with ⟨ef, hef, _⟩
  rcases inj_comp hZF hef hgi.1 with ⟨h, hh, _⟩
  exact not_inj_succ_self hZF hω hn ⟨h, hh⟩

private theorem omega_bij_eq (hZF : ModelsZF mem) {ω m n f : V} (hω : IsOmega mem ω)
    (hm : mem m ω) (hn : mem n ω) (hf : IsBijFunc mem f m n) : m = n := by
  have sub_le : ∀ a b, mem a ω → mem b a → ∀ x, mem x b → mem x a :=
    fun a _ ha hba _ hxb => omega_trans hZF hω ha hba hxb
  rcases omega_trichotomy hZF hω hm hn with hmn | heq | hnm
  · rcases bij_symm hZF hf with ⟨g, hg, _⟩
    exact (vfin_not_cardLE_ssubset hZF hω
      ⟨m, (bij_id hZF m).choose, hm, (bij_id hZF m).choose_spec.1⟩
      (sub_le n m hn hmn) hmn (mem_irrefl hZF m) ⟨g, hg.1⟩).elim
  · exact heq
  · exact (vfin_not_cardLE_ssubset hZF hω
      ⟨n, (bij_id hZF n).choose, hn, (bij_id hZF n).choose_spec.1⟩
      (sub_le m n hm hnm) hnm (mem_irrefl hZF n) ⟨f, hf.1⟩).elim

-- Fréchet filter helper: any subset of ω disjoint from {n ∈ ω : m ≤ n} is not in F
private theorem frechet_not_mem (hZF : ModelsZF mem) {ω F S m : V}
    (hF : IsFrechetFilter mem ω F) (hm : mem m ω)
    (hdisj : ∀ n, mem n S → mem m n ∨ n = m → False) : ¬ mem S F := by
  intro hSF
  rcases zf_sep hZF ω (P := fun n => mem m n ∨ n = m)
    (isDef_or (isDef_const_mem m 0) (isDef_const 0 m)) with ⟨T, hT⟩
  have hTF : mem T F := hF.2.2.2.2 m T hm hT
  refine hF.2.1 (empV hZF) (empV_spec hZF) (hF.2.2.2.1 S T (empV hZF) hSF hTF fun n => ?_)
  exact ⟨fun h => (not_mem_emp hZF n h).elim,
    fun ⟨hnS, hnT⟩ => (hdisj n hnS ((hT n).mp hnT).2).elim⟩

-- Existence of M_A(φ), its V-finiteness for V-finite A, and invariance under bijection A ≃ B
private noncomputable def tupleSpace (hZF : ModelsZF mem) (A : V) : ℕ → V
  | 0 => insV hZF (empV hZF) (empV hZF)
  | r + 1 => prodV hZF (powV hZF (prodV hZF A A)) (tupleSpace hZF A r)

private theorem encodes_mem_tupleSpace (hZF : ModelsZF mem) (A : V) :
    ∀ {r : ℕ} {E : Fin r → V} {u : V},
      EncodesRelTuple mem A E u → mem u (tupleSpace hZF A r)
  | 0, _, _, hu => (mem_ins hZF).mpr (Or.inr (eq_emp hZF hu))
  | _ + 1, E, _, ⟨hE0, t, ht, ho⟩ => (mem_prod hZF).mpr
      ⟨E 0, (mem_pow hZF).mpr fun p hp => by
        rcases hE0 p hp with ⟨x, y, hx, hy, hpo⟩
        exact (mem_prod hZF).mpr ⟨x, hx, y, hy, (isOPair_iff hZF).mp hpo⟩,
       t, encodes_mem_tupleSpace hZF A ht, (isOPair_iff hZF).mp ho⟩

private theorem encodes_inj (hZF : ModelsZF mem) (A : V) :
    ∀ {r : ℕ} {E₁ E₂ : Fin r → V} {u : V},
      EncodesRelTuple mem A E₁ u → EncodesRelTuple mem A E₂ u → E₁ = E₂
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | _ + 1, _, _, _, ⟨_, _, ht₁, ho₁⟩, ⟨_, _, ht₂, ho₂⟩ => by
    rcases isOPair_inj hZF ho₁ ho₂ with ⟨he0, het⟩
    subst het
    have ih := encodes_inj hZF A ht₁ ht₂
    exact funext (Fin.cases he0 fun j => congrFun ih j)

private theorem encodes_bin (A : V) :
    ∀ {r : ℕ} {E : Fin r → V} {u : V}, EncodesRelTuple mem A E u → ∀ i, IsBinRelOn mem A (E i)
  | 0, _, _, _, i => i.elim0
  | _ + 1, _, _, ⟨h0, _, ht, _⟩, i => Fin.cases h0 (fun j => encodes_bin A ht j) i

private theorem encodes_ex (hZF : ModelsZF mem) (A : V) :
    ∀ {r : ℕ} (E : Fin r → V), (∀ i, IsBinRelOn mem A (E i)) →
      ∃ u, EncodesRelTuple mem A E u
  | 0, _, _ => ⟨empV hZF, empV_spec hZF⟩
  | _ + 1, E, hE => by
    rcases encodes_ex hZF A (fun j => E j.succ) (fun j => hE j.succ) with ⟨t, ht⟩
    exact ⟨opairV hZF (E 0) t, hE 0, t, ht, opair_spec hZF _ _⟩

private theorem vfin_tupleSpace (hZF : ModelsZF mem) {ω A : V} (hω : IsOmega mem ω)
    (hA : IsVFin mem ω A) : ∀ r, IsVFin mem ω (tupleSpace hZF A r)
  | 0 => vfin_ins hZF hω (vfin_emp hZF hω)
  | r + 1 => vfin_prod hZF hω
      (vfin_pow hZF hω (vfin_prod hZF hω hA hA)) (vfin_tupleSpace hZF hω hA r)

private theorem isoTypeSet_ex (hZF : ModelsZF mem) (A : V) {r : ℕ} (φ : RelSentence r) :
    ∃ M, IsIsoTypeSet mem A φ M ∧
      ∀ c, mem c M → mem c (powV hZF (tupleSpace hZF A r)) := by
  let TS := tupleSpace hZF A r
  rcases zf_sep hZF (powV hZF TS)
    (P := fun c => ∃ u, IsModelOn mem A φ u ∧
      ∀ u', mem u' c ↔ IsModelOn mem A φ u' ∧ AreIsoOn (r := r) mem A u u')
    (isDef_ex (isDef_and
      (isDef_withC A (isDef_isModelOn 0 1 φ))
      (isDef_all (isDef_iff (isDef_mem 0 2)
        (isDef_and (isDef_withC A (isDef_isModelOn 0 1 φ))
          (isDef_withC A (isDef_areIsoOn (r := r) 0 2 1)))))))
    with ⟨M, hM⟩
  refine ⟨M, fun c => (hM c).trans ⟨And.right, fun ⟨u, hu, hc⟩ =>
    ⟨(mem_pow hZF).mpr fun u' hu' => by
      rcases ((hc u').mp hu').1 with ⟨_, hE, _⟩; exact encodes_mem_tupleSpace hZF A hE,
     u, hu, hc⟩⟩, fun c hc => ((hM c).mp hc).1⟩

private theorem isoClass_ex (hZF : ModelsZF mem) (A : V) {r : ℕ} (φ : RelSentence r) (u : V) :
    ∃ c, ∀ u', mem u' c ↔ IsModelOn mem A φ u' ∧ AreIsoOn (r := r) mem A u u' := by
  rcases zf_sep hZF (tupleSpace hZF A r)
    (P := fun u' => IsModelOn mem A φ u' ∧ AreIsoOn (r := r) mem A u u')
    (isDef_and (isDef_withC A (isDef_isModelOn 0 1 φ))
      (isDef_withC A (isDef_withC u (isDef_areIsoOn (r := r) 1 0 2))))
    with ⟨c, hc⟩
  exact ⟨c, fun u' => (hc u').trans ⟨And.right, fun h => by
    rcases h.1 with ⟨_, hE, _⟩; exact ⟨encodes_mem_tupleSpace hZF A hE, h⟩⟩⟩

private theorem areIso_refl (hZF : ModelsZF mem) {A u : V} {r : ℕ} {E : Fin r → V}
    (hE : EncodesRelTuple mem A E u) : AreIsoOn (r := r) mem A u u := by
  rcases bij_id hZF A with ⟨g, hg, hm⟩
  refine ⟨E, E, g, hE, hE, hg, fun i x y x' y' _ _ hx hy => ?_⟩
  rw [((hm x x').mp hx).2, ((hm y y').mp hy).2]

private theorem areIso_symm (hZF : ModelsZF mem) {A u₁ u₂ : V} {r : ℕ}
    (h : AreIsoOn (r := r) mem A u₁ u₂) : AreIsoOn (r := r) mem A u₂ u₁ := by
  rcases h with ⟨E₁, E₂, g, h₁, h₂, hg, hrel⟩
  rcases bij_symm hZF hg with ⟨gi, hgi, hm⟩
  exact ⟨E₂, E₁, gi, h₂, h₁, hgi, fun i x' y' x y _ _ hx hy => by
    have hxA : mem x A := by
      rcases hgi.1.1.2 x' ‹mem x' A› with ⟨a, ha, _, hu⟩; exact hu x hx ▸ ha
    have hyA : mem y A := by
      rcases hgi.1.1.2 y' ‹mem y' A› with ⟨a, ha, _, hu⟩; exact hu y hy ▸ ha
    exact (hrel i x y x' y' hxA hyA ((hm x' x).mp hx) ((hm y' y).mp hy)).symm⟩

private theorem areIso_trans (hZF : ModelsZF mem) {A u₁ u₂ u₃ : V} {r : ℕ}
    (h₁₂ : AreIsoOn (r := r) mem A u₁ u₂) (h₂₃ : AreIsoOn (r := r) mem A u₂ u₃) :
    AreIsoOn (r := r) mem A u₁ u₃ := by
  rcases h₁₂ with ⟨E₁, E₂, g₁, he₁, he₂, hg₁, hr₁⟩
  rcases h₂₃ with ⟨E₂', E₃, g₂, he₂', he₃, hg₂, hr₂⟩
  cases encodes_inj hZF A he₂ he₂'
  rcases inj_comp hZF hg₁.1 hg₂.1 with ⟨g, hgi, hm⟩
  have hgb : IsBijFunc mem g A A := ⟨hgi, fun z hz => by
    rcases hg₂.2 z hz with ⟨y, hy, hyz⟩
    rcases hg₁.2 y hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, (hm x z).mpr ⟨hx, y, hxy, hyz⟩⟩⟩
  refine ⟨E₁, E₃, g, he₁, he₃, hgb, fun i x y x'' y'' hx hy hxx hyy => ?_⟩
  rcases (hm x x'').mp hxx with ⟨_, x', hxx', hx'x''⟩
  rcases (hm y y'').mp hyy with ⟨_, y', hyy', hy'y''⟩
  have hx' : mem x' A := by rcases hg₁.1.1.2 x hx with ⟨a, ha, _, hu⟩; exact hu x' hxx' ▸ ha
  have hy' : mem y' A := by rcases hg₁.1.1.2 y hy with ⟨a, ha, _, hu⟩; exact hu y' hyy' ▸ ha
  exact (hr₁ i x y x' y' hx hy hxx' hyy').trans (hr₂ i x' y' x'' y'' hx' hy' hx'x'' hy'y'')

private theorem evalOn_iso (hZF : ModelsZF mem) {A B f : V} (hf : IsBijFunc mem f A B)
    {r : ℕ} {E₁ E₂ : Fin r → V}
    (hrel : ∀ i x y x' y', mem x A → mem y A → MapsTo mem f x x' → MapsTo mem f y y' →
      (MapsTo mem (E₁ i) x y ↔ MapsTo mem (E₂ i) x' y')) :
    ∀ {k : ℕ} (φ : RelFormula r k) (v₁ v₂ : Fin k → V),
      (∀ j, mem (v₁ j) A ∧ MapsTo mem f (v₁ j) (v₂ j)) →
      (φ.EvalOn mem A E₁ v₁ ↔ φ.EvalOn mem B E₂ v₂)
  | _, .rel i x y, v₁, v₂, hv =>
    hrel i _ _ _ _ (hv x).1 (hv y).1 (hv x).2 (hv y).2
  | _, .eq x y, v₁, v₂, hv =>
    ⟨fun h => func_unique hZF hf.1.1 (hv x).1 (hv x).2 (h ▸ (hv y).2),
     fun h => hf.1.2 _ _ _ (hv x).1 (hv y).1 (hv x).2 (h ▸ (hv y).2)⟩
  | _, .bot, _, _, _ => Iff.rfl
  | _, .imp p q, v₁, v₂, hv =>
    imp_congr (evalOn_iso hZF hf hrel p v₁ v₂ hv) (evalOn_iso hZF hf hrel q v₁ v₂ hv)
  | _, .all p, v₁, v₂, hv =>
    ⟨fun h y hy => by
      rcases hf.2 y hy with ⟨x, hx, hxy⟩
      exact (evalOn_iso hZF hf hrel p (Fin.cases x v₁) (Fin.cases y v₂)
        (Fin.cases ⟨hx, hxy⟩ hv)).mp (h x hx),
     fun h x hx => by
      rcases hf.1.1.2 x hx with ⟨y, hy, hxy, _⟩
      exact (evalOn_iso hZF hf hrel p (Fin.cases x v₁) (Fin.cases y v₂)
        (Fin.cases ⟨hx, hxy⟩ hv)).mpr (h y hy)⟩

-- Transport isomorphism-type sets across an internal bijection A ≃ B
private theorem isoTypeSet_bij (hZF : ModelsZF mem) {A B f M₁ M₂ : V}
    (hf : IsBijFunc mem f A B) {r : ℕ} (φ : RelSentence r)
    (hM₁ : IsIsoTypeSet mem A φ M₁) (hM₂ : IsIsoTypeSet mem B φ M₂) :
    ∃ F, IsBijFunc mem F M₁ M₂ := by
  let PushRel (R S : V) : Prop :=
    IsBinRelOn mem B S ∧ ∀ x y x' y', mem x A → mem y A →
      MapsTo mem f x x' → MapsTo mem f y y' → (MapsTo mem R x y ↔ MapsTo mem S x' y')
  have pushRel_ex : ∀ R, IsBinRelOn mem A R → ∃ S, PushRel R S ∧ ∀ S', PushRel R S' → S' = S := by
    intro R _
    rcases zf_sep hZF (prodV hZF B B)
      (P := fun p => ∃ x y x' y', mem x A ∧ mem y A ∧ MapsTo mem f x x' ∧ MapsTo mem f y y' ∧
        IsOPair mem x' y' p ∧ MapsTo mem R x y)
      (isDef_ex (isDef_ex (isDef_ex (isDef_ex
        (isDef_and (isDef_mem_const 3 A) (isDef_and (isDef_mem_const 2 A)
          (isDef_and (isDef_withC f (isDef_mapsTo 0 4 2))
            (isDef_and (isDef_withC f (isDef_mapsTo 0 3 1))
              (isDef_and (isDef_isOPair 1 0 4)
                (isDef_withC R (isDef_mapsTo 0 4 3)))))))))))
      with ⟨S, hS⟩
    have hbin : IsBinRelOn mem B S := fun p hp => by
      rcases (mem_prod hZF).mp ((hS p).mp hp).1 with ⟨x', hx', y', hy', rfl⟩
      exact ⟨x', y', hx', hy', opair_spec hZF x' y'⟩
    have hiff : ∀ x y x' y', mem x A → mem y A → MapsTo mem f x x' → MapsTo mem f y y' →
        (MapsTo mem R x y ↔ MapsTo mem S x' y') := fun x y x' y' hx hy hxx hyy => by
      rw [mapsTo_iff hZF (f := S), hS, mem_prod hZF]
      refine ⟨fun hr => ?_, fun ⟨_, a, b, a', b', ha, hb, haa, hbb, ho, hr⟩ => ?_⟩
      · have hx' : mem x' B := by rcases hf.1.1.2 x hx with ⟨t, ht, _, hu⟩; exact hu x' hxx ▸ ht
        have hy' : mem y' B := by rcases hf.1.1.2 y hy with ⟨t, ht, _, hu⟩; exact hu y' hyy ▸ ht
        exact ⟨⟨x', hx', y', hy', rfl⟩, x, y, x', y', hx, hy, hxx, hyy, opair_spec hZF x' y', hr⟩
      · rcases opair_inj hZF ((isOPair_iff hZF).mp ho).symm with ⟨ea, eb⟩
        rw [hf.1.2 a x x' ha hx (ea ▸ haa) hxx, hf.1.2 b y y' hb hy (eb ▸ hbb) hyy] at hr; exact hr
    refine ⟨S, ⟨hbin, hiff⟩, fun S' ⟨hbin', hiff'⟩ => zf_ext hZF fun p => ?_⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases hbin' p hp with ⟨x', y', hx', hy', ho⟩
      rcases hf.2 x' hx' with ⟨x, hx, hxx⟩; rcases hf.2 y' hy' with ⟨y, hy, hyy⟩
      have := (hiff x y x' y' hx hy hxx hyy).mp ((hiff' x y x' y' hx hy hxx hyy).mpr ⟨p, hp, ho⟩)
      rwa [(isOPair_iff hZF).mp ho, ← mapsTo_iff hZF]
    · rcases hbin p hp with ⟨x', y', hx', hy', ho⟩
      rcases hf.2 x' hx' with ⟨x, hx, hxx⟩; rcases hf.2 y' hy' with ⟨y, hy, hyy⟩
      have := (hiff' x y x' y' hx hy hxx hyy).mp ((hiff x y x' y' hx hy hxx hyy).mpr ⟨p, hp, ho⟩)
      rwa [(isOPair_iff hZF).mp ho, ← mapsTo_iff hZF]
  let PushTup (u v : V) : Prop :=
    ∃ E₁ E₂ : Fin r → V, EncodesRelTuple mem A E₁ u ∧ EncodesRelTuple mem B E₂ v ∧
      ∀ i, PushRel (E₁ i) (E₂ i)
  have hPushDef : IsDef mem (m := 2) (fun xs => PushTup (xs 1) (xs 0)) :=
    isDef_exVec r fun e₁ f₁ => isDef_exVec r fun e₂ f₂ =>
      isDef_and (isDef_withC A (isDef_encodes 0 (fun i => (f₂ (e₁ i)).succ) (f₂ (f₁ 1)).succ))
        (isDef_and (isDef_withC B (isDef_encodes 0 (fun i => (e₂ i).succ) (f₂ (f₁ 0)).succ))
          (isDef_finAll fun i => isDef_and
            (isDef_withC B (isDef_isBinRelOn 0 (e₂ i).succ))
            (isDef_all (isDef_all (isDef_all (isDef_all
              (isDef_imp (isDef_mem_const 3 A) (isDef_imp (isDef_mem_const 2 A)
                (isDef_imp (isDef_withC f (isDef_mapsTo 0 4 2))
                  (isDef_imp (isDef_withC f (isDef_mapsTo 0 3 1))
                    (isDef_iff (isDef_mapsTo (f₂ (e₁ i)).succ.succ.succ.succ 3 2)
                      (isDef_mapsTo (e₂ i).succ.succ.succ.succ 1 0))))))))))))
  have push_mod : ∀ u, IsModelOn mem A φ u → ∃ v, PushTup u v ∧ IsModelOn mem B φ v := by
    rintro u ⟨E₁, hE₁, hsat⟩
    have hbin₁ : ∀ i, IsBinRelOn mem A (E₁ i) := encodes_bin A hE₁
    let E₂ : Fin r → V := fun i => (pushRel_ex (E₁ i) (hbin₁ i)).choose
    have hE₂p : ∀ i, PushRel (E₁ i) (E₂ i) := fun i => (pushRel_ex (E₁ i) (hbin₁ i)).choose_spec.1
    rcases encodes_ex hZF B E₂ (fun i => (hE₂p i).1) with ⟨v, hE₂⟩
    exact ⟨v, ⟨E₁, E₂, hE₁, hE₂, hE₂p⟩, E₂, hE₂,
      (evalOn_iso hZF hf (fun i => (hE₂p i).2) φ Fin.elim0 Fin.elim0 fun j => j.elim0).mp hsat⟩
  have push_iso : ∀ u₁ u₂ v₁ v₂, PushTup u₁ v₁ → PushTup u₂ v₂ →
      (AreIsoOn (r := r) mem A u₁ u₂ ↔ AreIsoOn (r := r) mem B v₁ v₂) := by
    rintro u₁ u₂ v₁ v₂ ⟨E₁, D₁, he₁, hd₁, hp₁⟩ ⟨E₂, D₂, he₂, hd₂, hp₂⟩
    rcases bij_symm hZF hf with ⟨fi, hfi, hfim⟩
    refine ⟨fun ⟨E₁', E₂', g, he₁', he₂', hg, hrg⟩ => ?_,
            fun ⟨D₁', D₂', h, hd₁', hd₂', hh, hrh⟩ => ?_⟩
    · cases encodes_inj hZF A he₁ he₁'; cases encodes_inj hZF A he₂ he₂'
      rcases inj_comp hZF hfi.1 hg.1 with ⟨t, hti, htm⟩
      rcases inj_comp hZF hti hf.1 with ⟨h, hhi, hhm⟩
      have hhb : IsBijFunc mem h B B := ⟨hhi, fun b₂ hb₂ => by
        rcases hf.2 b₂ hb₂ with ⟨a₂, ha₂, ha₂b₂⟩
        rcases hg.2 a₂ ha₂ with ⟨a₁, ha₁, ha₁a₂⟩
        rcases hf.1.1.2 a₁ ha₁ with ⟨b₁, hb₁, ha₁b₁, _⟩
        exact ⟨b₁, hb₁, (hhm b₁ b₂).mpr ⟨hb₁, a₂,
          (htm b₁ a₂).mpr ⟨hb₁, a₁, (hfim b₁ a₁).mpr ha₁b₁, ha₁a₂⟩, ha₂b₂⟩⟩⟩
      refine ⟨D₁, D₂, h, hd₁, hd₂, hhb, fun i x' y' z' w' hx' hy' hxz hyw => ?_⟩
      rcases (hhm x' z').mp hxz with ⟨_, z, hxz', hzz'⟩
      rcases (htm x' z).mp hxz' with ⟨_, x, hxx', hxz''⟩
      rcases (hhm y' w').mp hyw with ⟨_, w, hyw', hww'⟩
      rcases (htm y' w).mp hyw' with ⟨_, y, hyy', hyw''⟩
      have hx : mem x A := by rcases hfi.1.1.2 x' hx' with ⟨a, ha, _, hu⟩; exact hu x hxx' ▸ ha
      have hy : mem y A := by rcases hfi.1.1.2 y' hy' with ⟨a, ha, _, hu⟩; exact hu y hyy' ▸ ha
      have hz : mem z A := by rcases hg.1.1.2 x hx with ⟨a, ha, _, hu⟩; exact hu z hxz'' ▸ ha
      have hw : mem w A := by rcases hg.1.1.2 y hy with ⟨a, ha, _, hu⟩; exact hu w hyw'' ▸ ha
      exact ((hp₁ i).2 x y x' y' hx hy ((hfim x' x).mp hxx') ((hfim y' y).mp hyy')).symm.trans
        ((hrg i x y z w hx hy hxz'' hyw'').trans ((hp₂ i).2 z w z' w' hz hw hzz' hww'))
    · cases encodes_inj hZF B hd₁ hd₁'; cases encodes_inj hZF B hd₂ hd₂'
      rcases inj_comp hZF hf.1 hh.1 with ⟨t, hti, htm⟩
      rcases inj_comp hZF hti hfi.1 with ⟨g, hgi, hgm⟩
      have hgb : IsBijFunc mem g A A := ⟨hgi, fun a₂ ha₂ => by
        rcases hf.1.1.2 a₂ ha₂ with ⟨b₂, hb₂, ha₂b₂, _⟩
        rcases hh.2 b₂ hb₂ with ⟨b₁, hb₁, hb₁b₂⟩
        rcases hf.2 b₁ hb₁ with ⟨a₁, ha₁, ha₁b₁⟩
        exact ⟨a₁, ha₁, (hgm a₁ a₂).mpr ⟨ha₁, b₂,
          (htm a₁ b₂).mpr ⟨ha₁, b₁, ha₁b₁, hb₁b₂⟩, (hfim b₂ a₂).mpr ha₂b₂⟩⟩⟩
      refine ⟨E₁, E₂, g, he₁, he₂, hgb, fun i x y z w hx hy hxz hyw => ?_⟩
      rcases (hgm x z).mp hxz with ⟨_, z', hxz', hzz'⟩
      rcases (htm x z').mp hxz' with ⟨_, x', hxx', hxz''⟩
      rcases (hgm y w).mp hyw with ⟨_, w', hyw', hww'⟩
      rcases (htm y w').mp hyw' with ⟨_, y', hyy', hyw''⟩
      have hx' : mem x' B := by rcases hf.1.1.2 x hx with ⟨a, ha, _, hu⟩; exact hu x' hxx' ▸ ha
      have hy' : mem y' B := by rcases hf.1.1.2 y hy with ⟨a, ha, _, hu⟩; exact hu y' hyy' ▸ ha
      have hz : mem z A := by rcases hgb.1.1.2 x hx with ⟨a, ha, _, hu⟩; exact hu z hxz ▸ ha
      have hw : mem w A := by rcases hgb.1.1.2 y hy with ⟨a, ha, _, hu⟩; exact hu w hyw ▸ ha
      exact ((hp₁ i).2 x y x' y' hx hy hxx' hyy').trans
        ((hrh i x' y' z' w' hx' hy' hxz'' hyw'').trans
          ((hp₂ i).2 z w z' w' hz hw ((hfim z' z).mp hzz') ((hfim w' w).mp hww')).symm)
  let RelC (c d : V) : Prop :=
    mem d M₂ ∧ ∃ u v, mem u c ∧ mem v d ∧ PushTup u v
  rcases mk_func hZF M₁ M₂ (R := RelC)
    (isDef_and (isDef_mem_const 0 M₂)
      (isDef_ex (isDef_ex (isDef_and (isDef_mem 1 3) (isDef_and (isDef_mem 0 2)
        (isDef_comp (Fin.cases 0 (fun _ => 1)) hPushDef))))))
    (fun c hc => by
      rcases (hM₁ c).mp hc with ⟨u, hu, hcu⟩
      rcases push_mod u hu with ⟨v, huv, hv⟩
      rcases isoClass_ex hZF B φ v with ⟨d, hd⟩
      have hdM : mem d M₂ := (hM₂ d).mpr ⟨v, hv, hd⟩
      have hu_c : mem u c := (hcu u).mpr ⟨hu, areIso_refl hZF hu.choose_spec.1⟩
      have hv_d : mem v d := (hd v).mpr ⟨hv, areIso_refl hZF hv.choose_spec.1⟩
      refine ⟨d, hdM, ⟨hdM, u, v, hu_c, hv_d, huv⟩, fun d' ⟨hd'M, u₁, v₁, hu₁, hv₁, huv₁⟩ => ?_⟩
      rcases (hM₂ d').mp hd'M with ⟨v₀, _, hd'⟩
      have hiso_v : AreIsoOn (r := r) mem B v v₁ :=
        (push_iso u u₁ v v₁ huv huv₁).mp ((hcu u₁).mp hu₁).2
      have hiso_v₀ : AreIsoOn (r := r) mem B v₀ v :=
        areIso_trans hZF ((hd' v₁).mp hv₁).2 (areIso_symm hZF hiso_v)
      exact zf_ext hZF fun w => (hd' w).trans ((and_congr_right fun _ =>
        ⟨fun h => areIso_trans hZF (areIso_symm hZF hiso_v₀) h,
         fun h => areIso_trans hZF hiso_v₀ h⟩).trans (hd w).symm))
    with ⟨F, hF, hmF⟩
  refine ⟨F, ⟨hF, fun c₁ c₂ d hc₁ hc₂ h₁ h₂ => ?_⟩, fun d hd => ?_⟩
  · rcases ((hmF c₁ d).mp h₁).2 with ⟨_, u₁, v₁, hu₁, hv₁, hp₁⟩
    rcases ((hmF c₂ d).mp h₂).2 with ⟨_, u₂, v₂, hu₂, hv₂, hp₂⟩
    rcases (hM₁ c₁).mp hc₁ with ⟨a₁, _, hc₁s⟩
    rcases (hM₁ c₂).mp hc₂ with ⟨a₂, _, hc₂s⟩
    rcases (hM₂ d).mp ((hmF c₁ d).mp h₁).2.1 with ⟨b₀, _, hds⟩
    have hv₁₂ : AreIsoOn (r := r) mem B v₁ v₂ :=
      areIso_trans hZF (areIso_symm hZF ((hds v₁).mp hv₁).2) ((hds v₂).mp hv₂).2
    have ha₁₂ : AreIsoOn (r := r) mem A a₁ a₂ :=
      areIso_trans hZF ((hc₁s u₁).mp hu₁).2
        (areIso_trans hZF ((push_iso u₁ u₂ v₁ v₂ hp₁ hp₂).mpr hv₁₂)
          (areIso_symm hZF ((hc₂s u₂).mp hu₂).2))
    exact zf_ext hZF fun w => (hc₁s w).trans ((and_congr_right fun _ =>
      ⟨fun h => areIso_trans hZF (areIso_symm hZF ha₁₂) h,
       fun h => areIso_trans hZF ha₁₂ h⟩).trans (hc₂s w).symm)
  · rcases (hM₂ d).mp hd with ⟨v, ⟨E₂, hE₂, hsat₂⟩, hds⟩
    have hbin₂ : ∀ i, IsBinRelOn mem B (E₂ i) := encodes_bin B hE₂
    -- Pull back E₂ along f to A
    have pull_ex : ∀ i, ∃ R, IsBinRelOn mem A R ∧ PushRel R (E₂ i) := fun i => by
      rcases zf_sep hZF (prodV hZF A A)
        (P := fun p => ∃ x y x' y', mem x A ∧ mem y A ∧ MapsTo mem f x x' ∧ MapsTo mem f y y' ∧
          IsOPair mem x y p ∧ MapsTo mem (E₂ i) x' y')
        (isDef_ex (isDef_ex (isDef_ex (isDef_ex
          (isDef_and (isDef_mem_const 3 A) (isDef_and (isDef_mem_const 2 A)
            (isDef_and (isDef_withC f (isDef_mapsTo 0 4 2))
              (isDef_and (isDef_withC f (isDef_mapsTo 0 3 1))
                (isDef_and (isDef_isOPair 3 2 4)
                  (isDef_withC (E₂ i) (isDef_mapsTo 0 2 1)))))))))))
        with ⟨R, hR⟩
      refine ⟨R, fun p hp => ?_, hbin₂ i, fun x y x' y' hx hy hxx hyy => ?_⟩
      · rcases (mem_prod hZF).mp ((hR p).mp hp).1 with ⟨x, hx, y, hy, rfl⟩
        exact ⟨x, y, hx, hy, opair_spec hZF x y⟩
      · rw [mapsTo_iff hZF (f := R), hR, mem_prod hZF]
        refine ⟨fun ⟨_, a, b, a', b', ha, hb, haa, hbb, ho, hr⟩ => ?_,
          fun hr => ⟨⟨x, hx, y, hy, rfl⟩, x, y, x', y', hx, hy, hxx, hyy, opair_spec hZF x y, hr⟩⟩
        rcases opair_inj hZF ((isOPair_iff hZF).mp ho).symm with ⟨rfl, rfl⟩
        rwa [func_unique hZF hf.1.1 ha hxx haa, func_unique hZF hf.1.1 hb hyy hbb]
    let E₁ : Fin r → V := fun i => (pull_ex i).choose
    rcases encodes_ex hZF A E₁ (fun i => (pull_ex i).choose_spec.1) with ⟨u, hE₁⟩
    have hu : IsModelOn mem A φ u := ⟨E₁, hE₁,
      (evalOn_iso hZF hf (fun i => (pull_ex i).choose_spec.2.2) φ Fin.elim0 Fin.elim0
        fun j => j.elim0).mpr hsat₂⟩
    rcases isoClass_ex hZF A φ u with ⟨c, hc⟩
    have hcM : mem c M₁ := (hM₁ c).mpr ⟨u, hu, hc⟩
    exact ⟨c, hcM, (hmF c d).mpr ⟨hcM, hd, u, v,
      (hc u).mpr ⟨hu, areIso_refl hZF hE₁⟩,
      (hds v).mpr ⟨⟨E₂, hE₂, hsat₂⟩, areIso_refl hZF hE₂⟩,
      E₁, E₂, hE₁, hE₂, fun i => (pull_ex i).choose_spec.2⟩⟩

-- Canonical bijection n ≃ [n] for every n ∈ ω (via k ↦ succ k)
private theorem finInterval_ex_bij (hZF : ModelsZF mem) {ω n : V} (hω : IsOmega mem ω)
    (hn : mem n ω) : ∃ I f, IsFinInterval mem n I ∧ IsBijFunc mem f n I := by
  rcases zf_sep hZF (succV hZF n) (P := fun x => ¬ IsEmpty mem x)
    (isDef_not (isDef_isEmpty 0)) with ⟨I, hI⟩
  have hIf : IsFinInterval mem n I := fun x => (hI x).trans (and_congr_left' (mem_succ hZF))
  have succ_ne : ∀ k, ¬ IsEmpty mem (succV hZF k) := fun k he =>
    he k ((mem_succ hZF).mpr (Or.inr rfl))
  have succ_in : ∀ k, mem k n → mem (succV hZF k) I := fun k hk =>
    (hIf _).mpr ⟨succ_le_of_mem hZF hω hn hk, succ_ne k⟩
  rcases mk_func hZF n I (R := fun k x => IsSucc mem k x) (isDef_isSucc 1 0)
    (fun k hk => ⟨succV hZF k, succ_in k hk, (isSucc_iff hZF).mpr rfl,
      fun _ h => (isSucc_iff hZF).mp h⟩) with ⟨f, hf, hm⟩
  refine ⟨I, f, hIf, ⟨hf, fun k₁ k₂ x _ _ h₁ h₂ => ?_⟩, fun x hx => ?_⟩
  · exact succ_inj hZF (((isSucc_iff hZF).mp ((hm k₁ x).mp h₁).2).symm.trans
      ((isSucc_iff hZF).mp ((hm k₂ x).mp h₂).2))
  · rcases (hIf x).mp hx with ⟨hxn, hne⟩
    have hxw : mem x ω := hxn.elim (omega_mem_omega hZF hω hn) (fun e => e ▸ hn)
    rcases omega_cases hZF hω hxw with rfl | ⟨k, _, rfl⟩
    · exact (hne (empV_spec hZF)).elim
    · have hkn : mem k n := by
        rcases hxn with h1 | h2
        · exact omega_trans hZF hω hn h1 ((mem_succ hZF).mpr (Or.inr rfl))
        · rw [← h2]; exact (mem_succ hZF).mpr (Or.inr rfl)
      exact ⟨k, hkn, (hm k _).mpr ⟨hkn, (isSucc_iff hZF).mpr rfl⟩⟩

-- Simplified reflection bridge: transfers |M_X(φ)| ≤ |M_X(ψ)| ↔ {n ∈ ω : n ≠ 0 ∧ |M_n(φ)| ≤ |M_n(ψ)|} ∈ F
private theorem reflect_cardLE (hZF : ModelsZF mem) {ω X F : V} (hω : IsOmega mem ω)
    (hRefl : IsGammaErSpeciesReflecting mem ω X F)
    {r₁ r₂ : ℕ} {φ : RelSentence r₁} {ψ : RelSentence r₂}
    (hφ : InGammaEr φ) (hψ : InGammaEr ψ) :
    (∀ M₁ M₂, IsIsoTypeSet mem X φ M₁ → IsIsoTypeSet mem X ψ M₂ → CardLE mem M₁ M₂) ↔
    ∃ S, (∀ n, mem n S ↔ mem n ω ∧
      ∃ M₁ M₂, IsIsoTypeSet mem n φ M₁ ∧ IsIsoTypeSet mem n ψ M₂ ∧ CardLE mem M₁ M₂) ∧ mem S F := by
  have iso_uniq : ∀ {r} {A : V} {θ : RelSentence r} {M M'},
      IsIsoTypeSet mem A θ M → IsIsoTypeSet mem A θ M' → M = M' :=
    fun h₁ h₂ => zf_ext hZF fun c => (h₁ c).trans (h₂ c).symm
  have card_n_iff : ∀ n, mem n ω →
      ((∃ I M₁ M₂, IsFinInterval mem n I ∧ IsIsoTypeSet mem I φ M₁ ∧
          IsIsoTypeSet mem I ψ M₂ ∧ CardLE mem M₁ M₂) ↔
       (∃ M₁ M₂, IsIsoTypeSet mem n φ M₁ ∧ IsIsoTypeSet mem n ψ M₂ ∧ CardLE mem M₁ M₂)) := by
    intro n hn
    rcases finInterval_ex_bij hZF hω hn with ⟨I, f, hI, hf⟩
    rcases isoTypeSet_ex hZF I φ with ⟨MI₁, hMI₁, _⟩
    rcases isoTypeSet_ex hZF I ψ with ⟨MI₂, hMI₂, _⟩
    rcases isoTypeSet_ex hZF n φ with ⟨Mn₁, hMn₁, _⟩
    rcases isoTypeSet_ex hZF n ψ with ⟨Mn₂, hMn₂, _⟩
    rcases isoTypeSet_bij hZF hf φ hMn₁ hMI₁ with ⟨F₁, hF₁⟩
    rcases isoTypeSet_bij hZF hf ψ hMn₂ hMI₂ with ⟨F₂, hF₂⟩
    refine ⟨fun ⟨I', M₁, M₂, hI', h₁, h₂, g, hg⟩ => ?_,
            fun ⟨M₁, M₂, h₁, h₂, g, hg⟩ => ?_⟩
    · have eI : I' = I := zf_ext hZF fun z => (hI' z).trans (hI z).symm
      subst eI; cases iso_uniq h₁ hMI₁; cases iso_uniq h₂ hMI₂
      rcases bij_symm hZF hF₂ with ⟨F₂i, hF₂i, _⟩
      rcases inj_comp hZF hF₁.1 hg with ⟨t, ht, _⟩
      rcases inj_comp hZF ht hF₂i.1 with ⟨h, hh, _⟩
      exact ⟨Mn₁, Mn₂, hMn₁, hMn₂, h, hh⟩
    · cases iso_uniq h₁ hMn₁; cases iso_uniq h₂ hMn₂
      rcases bij_symm hZF hF₁ with ⟨F₁i, hF₁i, _⟩
      rcases inj_comp hZF hF₁i.1 hg with ⟨t, ht, _⟩
      rcases inj_comp hZF ht hF₂.1 with ⟨h, hh, _⟩
      exact ⟨I, MI₁, MI₂, hI, hMI₁, hMI₂, h, hh⟩
  refine ⟨fun h => ?_, fun ⟨S, hS, hSF⟩ M₁ M₂ hM₁ hM₂ => ?_⟩
  · rcases isoTypeSet_ex hZF X φ with ⟨M₁, hM₁, _⟩
    rcases isoTypeSet_ex hZF X ψ with ⟨M₂, hM₂, _⟩
    rcases (hRefl r₁ φ r₂ ψ hφ hψ).mp ⟨M₁, M₂, hM₁, hM₂, h M₁ M₂ hM₁ hM₂⟩ with ⟨S, hS, hSF⟩
    exact ⟨S, fun n => (hS n).trans (and_congr_right fun hn => card_n_iff n hn), hSF⟩
  · rcases (hRefl r₁ φ r₂ ψ hφ hψ).mpr ⟨S, fun n => (hS n).trans (and_congr_right fun hn =>
      (card_n_iff n hn).symm), hSF⟩ with ⟨M₁', M₂', hM₁', hM₂', hc⟩
    cases iso_uniq hM₁ hM₁'; cases iso_uniq hM₂ hM₂'; exact hc

end ZFBasics

section GammaErLogic

-- Propositional deduction helpers for RelDerives so InGammaEr proofs are 1 line each
private theorem rd_id {r k : ℕ} {Γ : Set (RelFormula r k)} (p : RelFormula r k) :
    RelDerives Γ (.imp p p) :=
  .mp (.mp (.axS p (.imp p p) p) (.axK p (.imp p p))) (.axK p p)

private theorem rd_imp_trans {r k : ℕ} {Γ : Set (RelFormula r k)} {p q s : RelFormula r k}
    (h₁ : RelDerives Γ (.imp p q)) (h₂ : RelDerives Γ (.imp q s)) :
    RelDerives Γ (.imp p s) :=
  .mp (.mp (.axS p q s) (.mp (.axK _ p) h₂)) h₁

private theorem rd_exfalso {r k : ℕ} {Γ : Set (RelFormula r k)} (p : RelFormula r k) :
    RelDerives Γ (.imp .bot p) :=
  rd_imp_trans (.axK .bot (.imp p .bot)) (.dne p)

private theorem rd_conj_left {r k : ℕ} {Γ : Set (RelFormula r k)} {p q : RelFormula r k}
    (h : RelDerives Γ (p.conj q)) : RelDerives Γ p := by
  have h1 : RelDerives Γ (.imp (.imp p .bot) (.imp p (.imp q .bot))) :=
    .mp (.mp (.axS (.imp p .bot) (.imp p .bot) (.imp p (.imp q .bot)))
      (.mp (.axK _ _) (.mp (.axS p .bot (.imp q .bot)) (.mp (.axK _ _) (rd_exfalso _)))))
      (rd_id _)
  have h2 : RelDerives Γ (.imp (.imp p .bot) .bot) := rd_imp_trans h1 h
  exact .mp (.dne p) h2

private theorem rd_conj_right {r k : ℕ} {Γ : Set (RelFormula r k)} {p q : RelFormula r k}
    (h : RelDerives Γ (p.conj q)) : RelDerives Γ q :=
  .mp (.dne q) (rd_imp_trans (.axK (.imp q .bot) p) h)

-- Formula combinators on RelFormula and their EvalOn simplification lemmas
private def rfNot {r k : ℕ} (p : RelFormula r k) : RelFormula r k := .imp p .bot
private def rfOr {r k : ℕ} (p q : RelFormula r k) : RelFormula r k := .imp (rfNot p) q
private def rfEx {r k : ℕ} (p : RelFormula r (k + 1)) : RelFormula r k := rfNot (.all (rfNot p))

private theorem eval_conj {V : Type} {mem : V → V → Prop} {A : V} {r k : ℕ}
    {E : Fin r → V} {v : Fin k → V} {p q : RelFormula r k} :
    (p.conj q).EvalOn mem A E v ↔ p.EvalOn mem A E v ∧ q.EvalOn mem A E v := by
  simp only [RelFormula.conj, RelFormula.EvalOn]; tauto

private theorem eval_not {V : Type} {mem : V → V → Prop} {A : V} {r k : ℕ}
    {E : Fin r → V} {v : Fin k → V} {p : RelFormula r k} :
    (rfNot p).EvalOn mem A E v ↔ ¬ p.EvalOn mem A E v := Iff.rfl

private theorem eval_or {V : Type} {mem : V → V → Prop} {A : V} {r k : ℕ}
    {E : Fin r → V} {v : Fin k → V} {p q : RelFormula r k} :
    (rfOr p q).EvalOn mem A E v ↔ p.EvalOn mem A E v ∨ q.EvalOn mem A E v := by
  simp only [rfOr, rfNot, RelFormula.EvalOn]; tauto

private theorem eval_ex {V : Type} {mem : V → V → Prop} {A : V} {r k : ℕ}
    {E : Fin r → V} {v : Fin k → V} {p : RelFormula r (k + 1)} :
    (rfEx p).EvalOn mem A E v ↔ ∃ x, mem x A ∧ p.EvalOn mem A E (Fin.cases x v) := by
  exact ⟨fun h => Classical.byContradiction fun hn => h fun x hx hp => hn ⟨x, hx, hp⟩,
         fun ⟨x, hx, hp⟩ h => h x hx hp⟩

private def IsEqRelOn {V : Type} (mem : V → V → Prop) (A R : V) : Prop :=
  (∀ x, mem x A → MapsTo mem R x x) ∧
  (∀ x y, mem x A → mem y A → MapsTo mem R x y → MapsTo mem R y x) ∧
  (∀ x y z, mem x A → mem y A → mem z A → MapsTo mem R x y → MapsTo mem R y z → MapsTo mem R x z)

private theorem eval_eqRel {V : Type} {mem : V → V → Prop} {A : V} {r : ℕ}
    {E : Fin r → V} (i : Fin r) :
    (eqRelSentence i).EvalOn mem A E Fin.elim0 ↔ IsEqRelOn mem A (E i) := by
  simp only [eqRelSentence, eval_conj, RelFormula.EvalOn]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun x y hx hy => h2 x hx y hy,
      fun x y z hx hy hz => h3 x hx y hy z hz⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun x hx y hy => h2 x y hx hy,
      fun x hx y hy z hz => h3 x y z hx hy hz⟩⟩

-- Sentences β₁, β₂ ∈ Γ_{er}: equivalence relation with ≤ 2 classes (and β₂ forbids singletons)
private def atMostTwoClasses : RelSentence 1 :=
  .all (.all (.all (rfOr (.rel 0 2 1) (rfOr (.rel 0 2 0) (.rel 0 1 0)))))

private def noSingleton : RelSentence 1 :=
  .all (rfEx (RelFormula.conj (rfNot (.eq 1 0)) (.rel 0 1 0)))

private def beta1 : RelSentence 1 := (eqRelSentence 0).conj atMostTwoClasses
private def beta2 : RelSentence 1 := (eqRelSentence 0).conj (atMostTwoClasses.conj noSingleton)

private theorem beta1_in : InGammaEr beta1 := fun i => by
  rw [Fin.eq_zero i]; exact rd_conj_left (.ax rfl)

private theorem beta2_in : InGammaEr beta2 := fun i => by
  rw [Fin.eq_zero i]; exact rd_conj_left (.ax rfl)

private theorem bot_in : InGammaEr (.bot : RelSentence 0) := fun i => i.elim0

private def Beta1Spec {V : Type} (mem : V → V → Prop) (A R : V) : Prop :=
  IsEqRelOn mem A R ∧
  ∀ x y z, mem x A → mem y A → mem z A →
    MapsTo mem R x y ∨ MapsTo mem R x z ∨ MapsTo mem R y z

private def Beta2Spec {V : Type} (mem : V → V → Prop) (A R : V) : Prop :=
  Beta1Spec mem A R ∧ ∀ x, mem x A → ∃ y, mem y A ∧ x ≠ y ∧ MapsTo mem R x y

private theorem eval_beta1 {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 1 → V} :
    beta1.EvalOn mem A E Fin.elim0 ↔ Beta1Spec mem A (E 0) := by
  simp only [beta1, eval_conj, eval_eqRel, atMostTwoClasses, RelFormula.EvalOn, eval_or]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x y z hx hy hz => h2 x hx y hy z hz⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun x hx y hy z hz => h2 x y z hx hy hz⟩⟩

private theorem eval_beta2 {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 1 → V} :
    beta2.EvalOn mem A E Fin.elim0 ↔ Beta2Spec mem A (E 0) := by
  simp only [beta2, eval_conj, eval_eqRel, atMostTwoClasses, noSingleton,
    RelFormula.EvalOn, eval_or, eval_ex, eval_not]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun x y z hx hy hz => h2 x hx y hy z hz⟩,
           fun x hx => by rcases h3 x hx with ⟨y, hy, hne, hr⟩; exact ⟨y, hy, hne, hr⟩⟩,
         fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun x hx y hy z hz => h2 x y z hx hy hz,
           fun x hx => by rcases h3 x hx with ⟨y, hy, hne, hr⟩; exact ⟨y, hy, hne, hr⟩⟩⟩

-- Helper: construct internal 2-block equivalence relation on A from definable subset S ⊆ A
private theorem twoBlockRel_ex {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem) (A S : V) :
    ∃ R, IsBinRelOn mem A R ∧ Beta1Spec mem A R ∧
      ∀ x y, MapsTo mem R x y ↔ mem x A ∧ mem y A ∧ (mem x S ↔ mem y S) := by
  rcases zf_sep hZF (prodV hZF A A)
    (P := fun p => ∃ x y, IsOPair mem x y p ∧ (mem x S ↔ mem y S))
    (isDef_ex (isDef_ex (isDef_and (isDef_isOPair 1 0 2)
      (isDef_iff (isDef_mem_const 1 S) (isDef_mem_const 0 S))))) with ⟨R, hR⟩
  have hm : ∀ x y, MapsTo mem R x y ↔ mem x A ∧ mem y A ∧ (mem x S ↔ mem y S) := fun x y => by
    rw [mapsTo_iff hZF, hR, mem_prod hZF]
    refine ⟨fun ⟨⟨a, ha, b, hb, ep⟩, x', y', ho, hiff⟩ => ?_,
      fun ⟨hx, hy, hiff⟩ => ⟨⟨x, hx, y, hy, rfl⟩, x, y, opair_spec hZF x y, hiff⟩⟩
    rcases opair_inj hZF ep with ⟨rfl, rfl⟩
    rcases opair_inj hZF ((isOPair_iff hZF).mp ho).symm with ⟨rfl, rfl⟩
    exact ⟨ha, hb, hiff⟩
  refine ⟨R, fun p hp => ?_, ⟨⟨fun x hx => (hm x x).mpr ⟨hx, hx, Iff.rfl⟩,
    fun x y hx hy h => (hm y x).mpr ⟨hy, hx, ((hm x y).mp h).2.2.symm⟩,
    fun x y z hx _ hz h₁ h₂ => (hm x z).mpr ⟨hx, hz, ((hm x y).mp h₁).2.2.trans ((hm y z).mp h₂).2.2⟩⟩,
    fun x y z hx hy hz => ?_⟩, hm⟩
  · rcases (mem_prod hZF).mp ((hR p).mp hp).1 with ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, hx, hy, opair_spec hZF x y⟩
  · simp only [hm]; by_cases hxs : mem x S <;> by_cases hys : mem y S <;>
      by_cases hzs : mem z S <;> tauto

-- Step 1: Every Γ_{er}-species-reflecting infinite set X is Dedekind-finite in (V, mem)
set_option maxHeartbeats 800000 in
private theorem dedekind_finite_of_reflect {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {ω X F : V} (hω : IsOmega mem ω) (hInf : IsInfiniteSet mem ω X)
    (hF : IsFrechetFilter mem ω F) (hRefl : IsGammaErSpeciesReflecting mem ω X F) :
    ¬ ∃ f, IsInjFunc mem f ω X := by
  let n0 := empV hZF
  let n1 := succV hZF n0
  let n2 := succV hZF n1
  let n3 := succV hZF n2
  have hn3 : mem n3 ω :=
    succ_mem_omega hZF hω (succ_mem_omega hZF hω (succ_mem_omega hZF hω (emp_mem_omega hZF hω)))
  -- First show M_A(beta2) ⊆ M_A(beta1) identically for any A
  have b2_sub_b1 : ∀ A u, IsModelOn mem A beta2 u → IsModelOn mem A beta1 u := by
    rintro A u ⟨E, hE, hs⟩
    exact ⟨E, hE, eval_beta1.mpr (eval_beta2.mp hs).1⟩
  have iso_sub : ∀ A M₁ M₂, IsIsoTypeSet mem A beta1 M₁ → IsIsoTypeSet mem A beta2 M₂ →
      ∀ c, mem c M₂ → mem c M₁ := by
    intro A M₁ M₂ hM₁ hM₂ c hc
    rcases (hM₂ c).mp hc with ⟨u, hu, hcu⟩
    refine (hM₁ c).mpr ⟨u, b2_sub_b1 A u hu, fun u' => (hcu u').trans
      ⟨fun ⟨h, hi⟩ => ⟨b2_sub_b1 A u' h, hi⟩, fun ⟨⟨E', hE', _⟩, hi⟩ => ?_⟩⟩
    rcases hi with ⟨E₁, E₂, g, he₁, he₂, hg, hrg⟩
    rcases hu with ⟨Eu, hEu, hsu⟩
    cases encodes_inj hZF A hEu he₁; cases encodes_inj hZF A hE' he₂
    exact ⟨⟨E', hE', (evalOn_iso hZF hg hrg beta2 Fin.elim0 Fin.elim0 fun j => j.elim0).mp hsu⟩,
      _, _, g, he₁, he₂, hg, hrg⟩
  -- For every n ∈ ω with n ≥ 3, ¬ CardLE M_n(beta1) M_n(beta2)
  have fin_strict : ∀ n, mem n ω → mem n3 n ∨ n = n3 →
      ∀ M₁ M₂, IsIsoTypeSet mem n beta1 M₁ → IsIsoTypeSet mem n beta2 M₂ →
        ¬ CardLE mem M₁ M₂ := by
    intro n hn h3n M₁ M₂ hM₁ hM₂
    have sub3 : ∀ z, mem z n3 → mem z n := fun z hz =>
      h3n.elim (fun h => omega_trans hZF hω hn h hz) (fun e => e ▸ hz)
    have h0n : mem n0 n := sub3 n0 ((mem_succ hZF).mpr (Or.inl ((mem_succ hZF).mpr
      (Or.inl ((mem_succ hZF).mpr (Or.inr rfl))))))
    rcases twoBlockRel_ex hZF n (upairV hZF n0 n0) with ⟨R, hRb, hR1, hRm⟩
    rcases encodes_ex hZF n (fun _ : Fin 1 => R) (fun _ => hRb) with ⟨u, hu⟩
    have hu1 : IsModelOn mem n beta1 u := ⟨_, hu, eval_beta1.mpr hR1⟩
    have hnu2 : ¬ IsModelOn mem n beta2 u := by
      rintro ⟨E, hE, hs⟩
      cases encodes_inj hZF n hu hE
      rcases (eval_beta2.mp hs).2 n0 h0n with ⟨y, _, hne, hry⟩
      have hy0 : mem y (upairV hZF n0 n0) :=
        ((hRm n0 y).mp hry).2.2.mp ((mem_upair hZF).mpr (Or.inl rfl))
      exact hne ((mem_upair hZF).mp hy0 |>.elim id id).symm
    rcases isoClass_ex hZF n beta1 u with ⟨c₀, hc₀⟩
    have hc₀1 : mem c₀ M₁ := (hM₁ c₀).mpr ⟨u, hu1, hc₀⟩
    have hnc₀2 : ¬ mem c₀ M₂ := fun hc2 => by
      rcases (hM₂ c₀).mp hc2 with ⟨_, _, hcs⟩
      exact hnu2 ((hcs u).mp ((hc₀ u).mpr ⟨hu1, areIso_refl hZF hu⟩)).1
    rcases isoTypeSet_ex hZF n beta2 with ⟨M₂', hM₂', hM₂'sub⟩
    have eM : M₂ = M₂' := zf_ext hZF fun z => (hM₂ z).trans (hM₂' z).symm
    have hfinN : IsVFin mem ω n := ⟨n, (bij_id hZF n).choose, hn, (bij_id hZF n).choose_spec.1⟩
    have hfinM₂ : IsVFin mem ω M₂ := vfin_subset hZF hω
      (vfin_pow hZF hω (vfin_tupleSpace hZF hω hfinN 1)) (fun z hz => hM₂'sub z (eM ▸ hz))
    exact vfin_not_cardLE_ssubset hZF hω hfinM₂ (iso_sub n M₁ M₂ hM₁ hM₂) hc₀1 hnc₀2
  -- Hence ¬ CardLE M_X(beta1) M_X(beta2)
  rcases isoTypeSet_ex hZF X beta1 with ⟨MX₁, hMX₁, _⟩
  rcases isoTypeSet_ex hZF X beta2 with ⟨MX₂, hMX₂, _⟩
  have hnotLE : ¬ CardLE mem MX₁ MX₂ := fun hle => by
    rcases (reflect_cardLE hZF hω hRefl beta1_in beta2_in).mp
      (fun M₁ M₂ h₁ h₂ => by
        have e₁ : M₁ = MX₁ := zf_ext hZF fun z => (h₁ z).trans (hMX₁ z).symm
        have e₂ : M₂ = MX₂ := zf_ext hZF fun z => (h₂ z).trans (hMX₂ z).symm
        rwa [e₁, e₂]) with ⟨S, hS, hSF⟩
    exact frechet_not_mem hZF hF hn3 (fun n hnS h3n => by
      rcases (hS n).mp hnS with ⟨hn, M₁, M₂, h₁, h₂, hc⟩
      exact fin_strict n hn h3n M₁ M₂ h₁ h₂ hc) hSF
  -- Now assume f : ω ↪ X and construct an internal Hilbert-hotel injection MX₁ ↪ MX₂
  rintro ⟨f, hf⟩
  have two_outside : ∀ A, IsVFin mem ω A → ∃ y₁ y₂, mem y₁ X ∧ mem y₂ X ∧
      ¬ mem y₁ A ∧ ¬ mem y₂ A ∧ y₁ ≠ y₂ := fun A hA => by
    have ex_out : ∀ B, IsVFin mem ω B → ∃ y, mem y X ∧ ¬ mem y B := fun B hB => by
      by_contra h
      push Not at h
      rcases vfin_subset hZF hω hB h with ⟨n, g, hn, hg⟩
      exact hInf ⟨n, g, hn, hg⟩
    rcases ex_out A hA with ⟨y₁, hy₁, hny₁⟩
    rcases ex_out (insV hZF y₁ A) (vfin_ins hZF hω hA) with ⟨y₂, hy₂, hny₂⟩
    rw [mem_ins hZF] at hny₂
    exact ⟨y₁, y₂, hy₁, hy₂, hny₁, fun h => hny₂ (Or.inl h), fun e => hny₂ (Or.inr e.symm)⟩
  -- For each k ∈ ω with k ≠ ∅, let A_k = f '' k and R_k the 2-block eq rel (A_k, X \ A_k)
  let IsRk (k R : V) : Prop :=
    IsBinRelOn mem X R ∧ ∀ x y, MapsTo mem R x y ↔ mem x X ∧ mem y X ∧
      ((∃ i, mem i k ∧ MapsTo mem f i x) ↔ (∃ i, mem i k ∧ MapsTo mem f i y))
  let IsCk (k c : V) : Prop :=
    mem k ω ∧ k ≠ n0 ∧ mem c MX₁ ∧
      ∃ u R, IsRk k R ∧ EncodesRelTuple mem X (fun _ : Fin 1 => R) u ∧ mem u c
  have hCkDef : IsDef mem (m := 2) (fun xs => IsCk (xs 1) (xs 0)) :=
    isDef_and (isDef_mem_const 1 ω) (isDef_and (isDef_not (isDef_const 1 n0))
      (isDef_and (isDef_mem_const 0 MX₁)
        (isDef_ex (isDef_ex (isDef_and
          (isDef_and (isDef_withC X (isDef_isBinRelOn 0 1))
            (isDef_all (isDef_all (isDef_iff (isDef_mapsTo 2 1 0)
              (isDef_and (isDef_mem_const 1 X) (isDef_and (isDef_mem_const 0 X)
                (isDef_iff
                  (isDef_ex (isDef_and (isDef_mem 0 6) (isDef_withC f (isDef_mapsTo 0 1 3))))
                  (isDef_ex (isDef_and (isDef_mem 0 6) (isDef_withC f (isDef_mapsTo 0 1 2)))))))))))
          (isDef_and (isDef_withC X (isDef_encodes (r := 1) 0 (fun _ => 1) 2))
            (isDef_mem 1 2)))))))
  have ck_ex : ∀ k, mem k ω → k ≠ n0 →
      ∃ c, IsCk k c ∧ (k ≠ n1 → mem c MX₂) ∧ ∀ c', IsCk k c' → c' = c := by
    intro k hk hkne
    rcases zf_sep hZF X (P := fun x => ∃ i, mem i k ∧ MapsTo mem f i x)
      (isDef_ex (isDef_and (isDef_mem_const 0 k) (isDef_withC f (isDef_mapsTo 0 1 2))))
      with ⟨Ak, hAk⟩
    have hAk_iff : ∀ x, mem x X → (mem x Ak ↔ ∃ i, mem i k ∧ MapsTo mem f i x) :=
      fun x hx => (hAk x).trans ⟨And.right, fun h => ⟨hx, h⟩⟩
    rcases twoBlockRel_ex hZF X Ak with ⟨R, hRb, hR1, hRm⟩
    have hRk : IsRk k R := ⟨hRb, fun x y => (hRm x y).trans
      (and_congr_right fun hx => and_congr_right fun hy =>
        iff_congr (hAk_iff x hx) (hAk_iff y hy))⟩
    rcases encodes_ex hZF X (fun _ : Fin 1 => R) (fun _ => hRb) with ⟨u, hu⟩
    have hu1 : IsModelOn mem X beta1 u := ⟨_, hu, eval_beta1.mpr hR1⟩
    rcases isoClass_ex hZF X beta1 u with ⟨c, hc⟩
    have hc1 : mem c MX₁ := (hMX₁ c).mpr ⟨u, hu1, hc⟩
    have hfinAk : IsVFin mem ω Ak := by
      rcases zf_sep hZF f (P := fun p => ∃ i, mem i k ∧ ∃ x, IsOPair mem i x p)
        (isDef_ex (isDef_and (isDef_mem_const 0 k) (isDef_ex (isDef_isOPair 1 0 2))))
        with ⟨fk, hfk⟩
      have hfm : ∀ i x, MapsTo mem fk i x ↔ mem i k ∧ MapsTo mem f i x := fun i x => by
        rw [mapsTo_iff hZF, mapsTo_iff hZF, hfk]
        exact ⟨fun ⟨h, i', hi', _, ho⟩ =>
          ⟨(opair_inj hZF ((isOPair_iff hZF).mp ho).symm).1 ▸ hi', h⟩,
          fun ⟨hi, h⟩ => ⟨h, i, hi, x, opair_spec hZF i x⟩⟩
      refine ⟨k, fk, hk, ⟨⟨fun p hp => ?_, fun i hi => ?_⟩, fun i₁ i₂ x hi₁ hi₂ h₁ h₂ => ?_⟩,
        fun x hx => ?_⟩
      · rcases (hfk p).mp hp with ⟨hpf, i, hi, x, ho⟩
        have hix : MapsTo mem f i x := ⟨p, hpf, ho⟩
        rcases hf.1.2 i (omega_mem_omega hZF hω hk hi) with ⟨x₀, hx₀, _, hux⟩
        exact ⟨i, x, hi, (hAk x).mpr ⟨hux x hix ▸ hx₀, i, hi, hix⟩, ho⟩
      · rcases hf.1.2 i (omega_mem_omega hZF hω hk hi) with ⟨x, hx, hix, hux⟩
        exact ⟨x, (hAk x).mpr ⟨hx, i, hi, hix⟩, (hfm i x).mpr ⟨hi, hix⟩,
          fun x' hx' => hux x' ((hfm i x').mp hx').2⟩
      · exact hf.2 i₁ i₂ x (omega_mem_omega hZF hω hk hi₁) (omega_mem_omega hZF hω hk hi₂)
          ((hfm i₁ x).mp h₁).2 ((hfm i₂ x).mp h₂).2
      · rcases (hAk x).mp hx with ⟨_, i, hi, hix⟩
        exact ⟨i, hi, (hfm i x).mpr ⟨hi, hix⟩⟩
    have hc2 : k ≠ n1 → mem c MX₂ := fun hkn1 => by
      have h0k : mem n0 k := (emp_le_omega hZF hω hk).elim id (fun e => (hkne e).elim)
      have h1k : mem n1 k := (succ_le_of_mem hZF hω hk h0k).elim id (fun e => (hkn1 e.symm).elim)
      have hu2 : IsModelOn mem X beta2 u := ⟨_, hu, eval_beta2.mpr ⟨hR1, fun x hx => by
        by_cases hxA : mem x Ak
        · rcases hf.1.2 n0 (emp_mem_omega hZF hω) with ⟨x₀, hx₀, hf₀, _⟩
          rcases hf.1.2 n1 (succ_mem_omega hZF hω (emp_mem_omega hZF hω)) with ⟨x₁, hx₁, hf₁, _⟩
          have hx₀A : mem x₀ Ak := (hAk x₀).mpr ⟨hx₀, n0, h0k, hf₀⟩
          have hx₁A : mem x₁ Ak := (hAk x₁).mpr ⟨hx₁, n1, h1k, hf₁⟩
          have h01 : x₀ ≠ x₁ := fun e => by
            have en : n0 = n1 := hf.2 n0 n1 x₀ (emp_mem_omega hZF hω)
              (succ_mem_omega hZF hω (emp_mem_omega hZF hω)) hf₀ (e ▸ hf₁)
            have hm : mem n0 n1 := (mem_succ hZF).mpr (Or.inr rfl)
            rw [← en] at hm; exact not_mem_emp hZF n0 hm
          by_cases ex : x = x₀
          · exact ⟨x₁, hx₁, ex ▸ h01, (hRm x x₁).mpr ⟨hx, hx₁, ⟨fun _ => hx₁A, fun _ => hxA⟩⟩⟩
          · exact ⟨x₀, hx₀, ex, (hRm x x₀).mpr ⟨hx, hx₀, ⟨fun _ => hx₀A, fun _ => hxA⟩⟩⟩
        · rcases two_outside Ak hfinAk with ⟨y₁, y₂, hy₁, hy₂, hny₁, hny₂, h12⟩
          by_cases ey : x = y₁
          · exact ⟨y₂, hy₂, ey ▸ h12, (hRm x y₂).mpr ⟨hx, hy₂, by tauto⟩⟩
          · exact ⟨y₁, hy₁, ey, (hRm x y₁).mpr ⟨hx, hy₁, by tauto⟩⟩⟩⟩
      refine (hMX₂ c).mpr ⟨u, hu2, fun u' => (hc u').trans
        ⟨fun ⟨⟨E', hE', _⟩, hi⟩ => ?_, fun ⟨h, hi⟩ => ⟨b2_sub_b1 X u' h, hi⟩⟩⟩
      rcases hi with ⟨E₁, E₂, g, he₁, he₂, hg, hrg⟩
      cases encodes_inj hZF X hu he₁; cases encodes_inj hZF X hE' he₂
      exact ⟨⟨E', hE', (evalOn_iso hZF hg hrg beta2 Fin.elim0 Fin.elim0 fun j => j.elim0).mp
        (by rcases hu2 with ⟨E₂', hE₂', hs2⟩; cases encodes_inj hZF X hu hE₂'; exact hs2)⟩,
        _, _, g, he₁, he₂, hg, hrg⟩
    refine ⟨c, ⟨hk, hkne, hc1, u, R, hRk, hu, (hc u).mpr ⟨hu1, areIso_refl hZF hu⟩⟩, hc2,
      fun c' ⟨_, _, hc'1, u', R', hRk', hu', hu'c⟩ => ?_⟩
    have eR : R' = R := zf_ext hZF fun p => by
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · rcases hRk'.1 p hp with ⟨x, y, _, _, ho⟩
        have := (hRk.2 x y).mpr ((hRk'.2 x y).mp ⟨p, hp, ho⟩)
        rwa [(isOPair_iff hZF).mp ho, ← mapsTo_iff hZF]
      · rcases hRk.1 p hp with ⟨x, y, _, _, ho⟩
        have := (hRk'.2 x y).mpr ((hRk.2 x y).mp ⟨p, hp, ho⟩)
        rwa [(isOPair_iff hZF).mp ho, ← mapsTo_iff hZF]
    subst eR
    have eu : u' = u := by
      rcases hu with ⟨_, t₁, ht₁, ho₁⟩; rcases hu' with ⟨_, t₂, ht₂, ho₂⟩
      have et : t₂ = t₁ := (eq_emp hZF ht₂).trans (eq_emp hZF ht₁).symm
      subst et; exact ((isOPair_iff hZF).mp ho₂).trans ((isOPair_iff hZF).mp ho₁).symm
    subst u'
    rcases (hMX₁ c').mp hc'1 with ⟨u₀, _, hc's⟩
    have hi₀ : AreIsoOn (r := 1) mem X u₀ u := ((hc's u).mp hu'c).2
    exact zf_ext hZF fun w => (hc's w).trans ((and_congr_right fun _ =>
      ⟨fun h => areIso_trans hZF (areIso_symm hZF hi₀) h,
       fun h => areIso_trans hZF hi₀ h⟩).trans (hc w).symm)
  -- Injectivity of k ↦ c_k: IsCk k₁ c ∧ IsCk k₂ c → k₁ = k₂
  have ck_inj : ∀ k₁ k₂ c, IsCk k₁ c → IsCk k₂ c → k₁ = k₂ := by
    rintro k₁ k₂ c ⟨hk₁, hne₁, _, u₁, R₁, hR₁, hu₁, huc₁⟩ ⟨hk₂, hne₂, _, u₂, R₂, hR₂, hu₂, huc₂⟩
    rcases (hMX₁ c).mp ‹mem c MX₁› with ⟨u₀, _, hcs⟩
    have hiso : AreIsoOn (r := 1) mem X u₁ u₂ :=
      areIso_trans hZF (areIso_symm hZF ((hcs u₁).mp huc₁).2) ((hcs u₂).mp huc₂).2
    rcases hiso with ⟨E₁, E₂, g, he₁, he₂, hg, hrg⟩
    cases encodes_inj hZF X hu₁ he₁; cases encodes_inj hZF X hu₂ he₂
    have h0k₁ : mem n0 k₁ := (emp_le_omega hZF hω hk₁).elim id (fun e => (hne₁ e).elim)
    have h0k₂ : mem n0 k₂ := (emp_le_omega hZF hω hk₂).elim id (fun e => (hne₂ e).elim)
    rcases hf.1.2 n0 (emp_mem_omega hZF hω) with ⟨x₀, hx₀, hf₀, _⟩
    rcases hg.1.1.2 x₀ hx₀ with ⟨y₀, hy₀, hxy₀, _⟩
    let inA (k x : V) : Prop := ∃ i, mem i k ∧ MapsTo mem f i x
    have hx₀1 : inA k₁ x₀ := ⟨n0, h0k₁, hf₀⟩
    have g_pres : ∀ x y, mem x X → mem y X → MapsTo mem g x y → (inA k₁ x ↔ inA k₂ y) := by
      -- First prove g maps A_{k₁} into A_{k₂} (not into X \ A_{k₂}, since X \ A_{k₂} is infinite)
      have hy₀2 : inA k₂ y₀ := by
        by_contra hny₀2
        -- Then every z ∈ X \ A_{k₂} is g-image of some x ∈ A_{k₁}, making X finite!
        rcases zf_sep hZF X (P := fun x => inA k₁ x)
          (isDef_ex (isDef_and (isDef_mem_const 0 k₁) (isDef_withC f (isDef_mapsTo 0 1 2))))
          with ⟨A₁, hA₁⟩
        rcases zf_sep hZF X (P := fun x => inA k₂ x)
          (isDef_ex (isDef_and (isDef_mem_const 0 k₂) (isDef_withC f (isDef_mapsTo 0 1 2))))
          with ⟨A₂, hA₂⟩
        have hfA : ∀ k, mem k ω → ∀ A, (∀ x, mem x A ↔ mem x X ∧ inA k x) → IsVFin mem ω A :=
          fun k hk A hA => vfin_rep hZF hω ⟨k, (bij_id hZF k).choose, hk, (bij_id hZF k).choose_spec.1⟩
            (R := fun i x => MapsTo mem f i x) (isDef_withC f (isDef_mapsTo 0 2 1))
            (fun i hi _ _ h₁ h₂ => func_unique hZF hf.1 (omega_mem_omega hZF hω hk hi) h₁ h₂)
            (fun x => (hA x).trans ⟨And.right, fun ⟨i, hi, hix⟩ => by
              rcases hf.1.2 i (omega_mem_omega hZF hω hk hi) with ⟨b, hb, _, hu⟩
              exact ⟨hu x hix ▸ hb, i, hi, hix⟩⟩)
        rcases zf_rep hZF A₁ (R := fun x y => MapsTo mem g x y)
          (isDef_withC g (isDef_mapsTo 0 2 1))
          (fun x hx _ _ h₁ h₂ => func_unique hZF hg.1.1 ((hA₁ x).mp hx).1 h₁ h₂) with ⟨G₁, hG₁⟩
        have hfinG₁ : IsVFin mem ω G₁ := vfin_rep hZF hω (hfA k₁ hk₁ A₁ hA₁)
          (isDef_withC g (isDef_mapsTo 0 2 1))
          (fun x hx _ _ h₁ h₂ => func_unique hZF hg.1.1 ((hA₁ x).mp hx).1 h₁ h₂) hG₁
        have hXsub : ∀ z, mem z X → mem z (bunionV hZF A₂ G₁) := fun z hz => by
          rw [mem_bunion hZF]
          by_cases hz2 : inA k₂ z
          · exact Or.inl ((hA₂ z).mpr ⟨hz, hz2⟩)
          · rcases hg.2 z hz with ⟨x, hx, hxz⟩
            have hrel2 : MapsTo mem R₂ y₀ z := (hR₂.2 y₀ z).mpr ⟨hy₀, hz, ⟨fun h => (hny₀2 h).elim, fun h => (hz2 h).elim⟩⟩
            have hrel1 : MapsTo mem R₁ x₀ x := (hrg 0 x₀ x y₀ z hx₀ hx hxy₀ hxz).mpr hrel2
            exact Or.inr ((hG₁ z).mpr ⟨x, (hA₁ x).mpr ⟨hx, ((hR₁.2 x₀ x).mp hrel1).2.2.mp hx₀1⟩, hxz⟩)
        rcases vfin_subset hZF hω (vfin_bunion hZF hω (hfA k₂ hk₂ A₂ hA₂) hfinG₁) hXsub with
          ⟨n, h, hn, hh⟩
        exact hInf ⟨n, h, hn, hh⟩
      intro x y hx hy hxy
      have := hrg 0 x₀ x y₀ y hx₀ hx hxy₀ hxy
      rw [hR₁.2 x₀ x, hR₂.2 y₀ y] at this
      exact ⟨fun hx1 => (this.mp ⟨hx₀, hx, ⟨fun _ => hx1, fun _ => hx₀1⟩⟩).2.2.mp hy₀2,
             fun hy2 => (this.mpr ⟨hy₀, hy, ⟨fun _ => hy2, fun _ => hy₀2⟩⟩).2.2.mp hx₀1⟩
    -- Build internal bijection k₁ ≃ k₂ via f⁻¹ ∘ g ∘ f
    rcases mk_func hZF k₁ k₂ (R := fun i j => mem j k₂ ∧
        ∃ x y, MapsTo mem f i x ∧ MapsTo mem g x y ∧ MapsTo mem f j y)
      (isDef_and (isDef_mem_const 0 k₂) (isDef_ex (isDef_ex
        (isDef_and (isDef_withC f (isDef_mapsTo 0 4 2))
          (isDef_and (isDef_withC g (isDef_mapsTo 0 2 1))
            (isDef_withC f (isDef_mapsTo 0 3 1)))))))
      (fun i hi => by
        rcases hf.1.2 i (omega_mem_omega hZF hω hk₁ hi) with ⟨x, hx, hix, hux⟩
        rcases hg.1.1.2 x hx with ⟨y, hy, hxy, huy⟩
        rcases (g_pres x y hx hy hxy).mp ⟨i, hi, hix⟩ with ⟨j, hj, hjy⟩
        refine ⟨j, hj, ⟨hj, x, y, hix, hxy, hjy⟩, fun j' ⟨hj', x', y', hix', hxy', hj'y'⟩ => ?_⟩
        cases hux x' hix'; cases huy y' hxy'
        exact hf.2 j' j y (omega_mem_omega hZF hω hk₂ hj') (omega_mem_omega hZF hω hk₂ hj) hj'y' hjy)
      with ⟨h, hh, hmh⟩
    refine omega_bij_eq hZF hω hk₁ hk₂ ⟨⟨hh, fun i₁ i₂ j hi₁ hi₂ h₁ h₂ => ?_⟩, fun j hj => ?_⟩
    · rcases ((hmh i₁ j).mp h₁).2 with ⟨hj, x₁, y₁, hf₁, hg₁, hj₁⟩
      rcases ((hmh i₂ j).mp h₂).2 with ⟨_, x₂, y₂, hf₂, hg₂, hj₂⟩
      cases func_unique hZF hf.1 (omega_mem_omega hZF hω hk₂ hj) hj₁ hj₂
      have hx₁ : mem x₁ X := by
        rcases hf.1.2 i₁ (omega_mem_omega hZF hω hk₁ hi₁) with ⟨a, ha, _, hu⟩; exact hu x₁ hf₁ ▸ ha
      have hx₂ : mem x₂ X := by
        rcases hf.1.2 i₂ (omega_mem_omega hZF hω hk₁ hi₂) with ⟨a, ha, _, hu⟩; exact hu x₂ hf₂ ▸ ha
      cases hg.1.2 x₁ x₂ y₁ hx₁ hx₂ hg₁ hg₂
      exact hf.2 i₁ i₂ x₁ (omega_mem_omega hZF hω hk₁ hi₁) (omega_mem_omega hZF hω hk₁ hi₂) hf₁ hf₂
    · rcases hf.1.2 j (omega_mem_omega hZF hω hk₂ hj) with ⟨y, hy, hjy, _⟩
      rcases hg.2 y hy with ⟨x, hx, hxy⟩
      rcases (g_pres x y hx hy hxy).mpr ⟨j, hj, hjy⟩ with ⟨i, hi, hix⟩
      exact ⟨i, hi, (hmh i j).mpr ⟨hi, hj, x, y, hix, hxy, hjy⟩⟩
  -- Every c ∈ MX₁ \ MX₂ satisfies IsCk n1 c (transposition swapping x₀ and f(0))
  have missing_is_c1 : ∀ c, mem c MX₁ → ¬ mem c MX₂ → IsCk n1 c := by
    intro c hc1 hnc2
    rcases (hMX₁ c).mp hc1 with ⟨u, ⟨E, hE, hs1⟩, hcs⟩
    have hb1 : Beta1Spec mem X (E 0) := eval_beta1.mp hs1
    have hnb2 : ¬ ∀ x, mem x X → ∃ y, mem y X ∧ x ≠ y ∧ MapsTo mem (E 0) x y := fun h => by
      have hu2 : IsModelOn mem X beta2 u := ⟨E, hE, eval_beta2.mpr ⟨hb1, h⟩⟩
      refine hnc2 ((hMX₂ c).mpr ⟨u, hu2, fun u' => (hcs u').trans
        ⟨fun ⟨⟨E', hE', _⟩, hi⟩ => ?_, fun ⟨hm, hi⟩ => ⟨b2_sub_b1 X u' hm, hi⟩⟩⟩)
      rcases hi with ⟨E₁, E₂, g, he₁, he₂, hg, hrg⟩
      cases encodes_inj hZF X hE he₁; cases encodes_inj hZF X hE' he₂
      exact ⟨⟨E', hE', (evalOn_iso hZF hg hrg beta2 Fin.elim0 Fin.elim0 fun j => j.elim0).mp
        (by rcases hu2 with ⟨E₂', hE₂', hs2⟩; cases encodes_inj hZF X hE hE₂'; exact hs2)⟩,
        _, _, g, he₁, he₂, hg, hrg⟩
    push Not at hnb2
    rcases hnb2 with ⟨a₀, ha₀, hsing⟩
    -- So MapsTo (E 0) x y ↔ (x = a₀ ↔ y = a₀) for x, y ∈ X
    have hE0_iff : ∀ x y, mem x X → mem y X → (MapsTo mem (E 0) x y ↔ (x = a₀ ↔ y = a₀)) := by
      intro x y hx hy
      refine ⟨fun h => ⟨fun ex => (by_contra fun ey => hsing y hy (Ne.symm (ex ▸ ey)) (ex ▸ h)),
        fun ey => (by_contra fun ex => hsing x hx (Ne.symm ex) (ey ▸ hb1.1.2.1 x y hx hy h))⟩,
        fun h => ?_⟩
      by_cases ex : x = a₀
      · have ey : y = a₀ := h.mp ex; subst x; subst y; exact hb1.1.1 a₀ ha₀
      · have ey : y ≠ a₀ := fun e => ex (h.mpr e)
        rcases hb1.2 a₀ x y ha₀ hx hy with h1 | h2 | h3
        · exact (hsing x hx (Ne.symm ex) h1).elim
        · exact (hsing y hy (Ne.symm ey) h2).elim
        · exact h3
    have hn1w : mem n1 ω := succ_mem_omega hZF hω (emp_mem_omega hZF hω)
    have hn1ne : n1 ≠ n0 := fun e => by have hm : mem n0 n1 := (mem_succ hZF).mpr (Or.inr rfl); rw [e] at hm; exact not_mem_emp hZF n0 hm
    rcases hf.1.2 n0 (emp_mem_omega hZF hω) with ⟨b₀, hb₀, hfb₀, hub₀⟩
    rcases ck_ex n1 hn1w hn1ne with ⟨c₁, ⟨_, _, _, u₁, R₁, hR₁, hu₁, hu₁c⟩, _, _⟩
    -- Build transposition g swapping a₀ and b₀ on X
    rcases mk_func hZF X X
      (R := fun x y => (x = a₀ ∧ y = b₀) ∨ (x = b₀ ∧ y = a₀) ∨ (x ≠ a₀ ∧ x ≠ b₀ ∧ y = x))
      (isDef_or (isDef_and (isDef_const 1 a₀) (isDef_const 0 b₀))
        (isDef_or (isDef_and (isDef_const 1 b₀) (isDef_const 0 a₀))
          (isDef_and (isDef_not (isDef_const 1 a₀))
            (isDef_and (isDef_not (isDef_const 1 b₀)) (isDef_eq 0 1)))))
      (fun x hx => by
        by_cases ea : x = a₀
        · exact ⟨b₀, hb₀, Or.inl ⟨ea, rfl⟩, fun y' h => by rcases h with ⟨_, e⟩ | ⟨eb, e⟩ | ⟨na, _⟩; exact e; exact (ea.symm.trans eb) ▸ e; exact (na ea).elim⟩
        · by_cases eb : x = b₀
          · exact ⟨a₀, ha₀, Or.inr (Or.inl ⟨eb, rfl⟩), fun y' h => by rcases h with ⟨ea', _⟩ | ⟨_, e⟩ | ⟨_, nb, _⟩; exact (ea ea').elim; exact e; exact (nb eb).elim⟩
          · exact ⟨x, hx, Or.inr (Or.inr ⟨ea, eb, rfl⟩), fun y' h => by rcases h with ⟨ea', _⟩ | ⟨eb', _⟩ | ⟨_, _, e⟩; exact (ea ea').elim; exact (eb eb').elim; exact e⟩)
      with ⟨g, hg, hmg⟩
    have hinv : ∀ x y, MapsTo mem g x y → MapsTo mem g y x := fun x y h => by
      rcases (hmg x y).mp h with ⟨hx, ⟨ea, eb⟩ | ⟨ea, eb⟩ | ⟨na, nb, ey⟩⟩
      · rw [ea, eb]; exact (hmg b₀ a₀).mpr ⟨hb₀, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [ea, eb]; exact (hmg a₀ b₀).mpr ⟨ha₀, Or.inl ⟨rfl, rfl⟩⟩
      · rw [ey]; exact (hmg x x).mpr ⟨hx, Or.inr (Or.inr ⟨na, nb, rfl⟩)⟩
    have hgb : IsBijFunc mem g X X := ⟨⟨hg, fun x₁ x₂ y _ _ h₁ h₂ => by
      have hy : mem y X := by rcases hg.2 x₁ ‹mem x₁ X› with ⟨t, ht, _, hu⟩; exact hu y h₁ ▸ ht
      exact func_unique hZF hg hy (hinv x₁ y h₁) (hinv x₂ y h₂)⟩,
      fun y hy => by rcases hg.2 y hy with ⟨x, hx, hyx, _⟩; exact ⟨x, hx, hinv y x hyx⟩⟩
    have in1 : ∀ z, (∃ i, mem i n1 ∧ MapsTo mem f i z) ↔ z = b₀ := fun z =>
      ⟨fun ⟨i, hi, hiz⟩ => by
        have ei : i = n0 := (mem_succ hZF).mp hi |>.elim (fun h => (not_mem_emp hZF i h).elim) id
        exact hub₀ z (ei ▸ hiz),
       fun ez => ⟨n0, (mem_succ hZF).mpr (Or.inr rfl), ez ▸ hfb₀⟩⟩
    have hrel_g : ∀ (i : Fin 1) (x y x' y' : V), mem x X → mem y X →
        MapsTo mem g x x' → MapsTo mem g y y' →
        (MapsTo mem (E i) x y ↔ MapsTo mem R₁ x' y') :=
      fun i x y x' y' hx hy hxx hyy => by
        rw [Fin.eq_zero i, hE0_iff x y hx hy, hR₁.2 x' y', in1 x', in1 y']
        have hx' : mem x' X := by rcases hg.2 x hx with ⟨t, ht, _, hu⟩; exact hu x' hxx ▸ ht
        have hy' : mem y' X := by rcases hg.2 y hy with ⟨t, ht, _, hu⟩; exact hu y' hyy ▸ ht
        have ax : x = a₀ ↔ x' = b₀ :=
          ⟨fun e => func_unique hZF hg hx hxx ((hmg x b₀).mpr ⟨hx, Or.inl ⟨e, rfl⟩⟩),
           fun e => func_unique hZF hg hx' (hinv x x' hxx)
             ((hmg x' a₀).mpr ⟨hx', Or.inr (Or.inl ⟨e, rfl⟩)⟩)⟩
        have ay : y = a₀ ↔ y' = b₀ :=
          ⟨fun e => func_unique hZF hg hy hyy ((hmg y b₀).mpr ⟨hy, Or.inl ⟨e, rfl⟩⟩),
           fun e => func_unique hZF hg hy' (hinv y y' hyy)
             ((hmg y' a₀).mpr ⟨hy', Or.inr (Or.inl ⟨e, rfl⟩)⟩)⟩
        exact ⟨fun h => ⟨hx', hy', ax.symm.trans (h.trans ay)⟩,
               fun ⟨_, _, h⟩ => ax.trans (h.trans ay.symm)⟩
    have hiso : AreIsoOn (r := 1) mem X u u₁ := ⟨E, fun _ => R₁, g, hE, hu₁, hgb, hrel_g⟩
    exact ⟨hn1w, hn1ne, hc1, u₁, R₁, hR₁, hu₁,
      (hcs u₁).mpr ⟨⟨_, hu₁, (evalOn_iso hZF hgb hrel_g
        beta1 Fin.elim0 Fin.elim0 fun j => j.elim0).mp hs1⟩, hiso⟩⟩
  -- Hilbert-hotel injection MX₁ ↪ MX₂: c_k ↦ c_{succ k}, all other c ↦ c
  let HRel (c d : V) : Prop :=
    (∃ k s, IsCk k c ∧ IsSucc mem k s ∧ IsCk s d) ∨ ((¬ ∃ k, IsCk k c) ∧ d = c)
  rcases mk_func hZF MX₁ MX₂ (R := HRel)
    (isDef_or
      (isDef_ex (isDef_ex (isDef_and (isDef_comp (Fin.cases 3 (fun _ => 1)) hCkDef)
        (isDef_and (isDef_isSucc 1 0) (isDef_comp (Fin.cases 2 (fun _ => 0)) hCkDef)))))
      (isDef_and (isDef_not (isDef_ex (isDef_comp (Fin.cases 2 (fun _ => 0)) hCkDef)))
        (isDef_eq 0 1)))
    (fun c hc => by
      by_cases hex : ∃ k, IsCk k c
      · rcases hex with ⟨k, hkc⟩
        have hsw : mem (succV hZF k) ω := succ_mem_omega hZF hω hkc.1
        have hs0 : succV hZF k ≠ n0 := fun e => by
          have hm : mem k (succV hZF k) := (mem_succ hZF).mpr (Or.inr rfl); rw [e] at hm; exact not_mem_emp hZF k hm
        have hs1 : succV hZF k ≠ n1 := fun e => hkc.2.1 (succ_inj hZF e)
        rcases ck_ex (succV hZF k) hsw hs0 with ⟨d, hsd, hd2, hud⟩
        refine ⟨d, hd2 hs1, Or.inl ⟨k, _, hkc, (isSucc_iff hZF).mpr rfl, hsd⟩, fun d' hd' => ?_⟩
        rcases hd' with ⟨k', s', hk'c, hks', hs'd'⟩ | ⟨hn, _⟩
        · cases ck_inj k' k c hk'c hkc
          rw [isSucc_iff hZF] at hks'; subst hks'
          exact hud d' hs'd'
        · exact (hn ⟨k, hkc⟩).elim
      · have hc2 : mem c MX₂ := by_contra fun h => hex ⟨n1, missing_is_c1 c hc h⟩
        exact ⟨c, hc2, Or.inr ⟨hex, rfl⟩, fun d' hd' =>
          hd'.elim (fun h => by rcases h with ⟨k, _, hkc, _⟩; exact (hex ⟨k, hkc⟩).elim) And.right⟩)
    with ⟨ι, hι, hmι⟩
  refine hnotLE ⟨ι, hι, fun c₁ c₂ d _ _ h₁ h₂ => ?_⟩
  rcases ((hmι c₁ d).mp h₁).2 with ⟨k₁, s₁, hk₁, hs₁, hd₁⟩ | ⟨hn₁, rfl⟩ <;>
  rcases ((hmι c₂ _).mp h₂).2 with ⟨k₂, s₂, hk₂, hs₂, hd₂⟩ | ⟨hn₂, ed⟩
  · rw [isSucc_iff hZF] at hs₁ hs₂; subst hs₁; subst hs₂
    cases succ_inj hZF (ck_inj _ _ d hd₁ hd₂)
    exact (ck_ex k₁ hk₁.1 hk₁.2.1).choose_spec.2.2 c₁ hk₁ |>.trans
      ((ck_ex k₁ hk₁.1 hk₁.2.1).choose_spec.2.2 c₂ hk₂).symm
  · exact (hn₂ ⟨s₁, ed ▸ hd₁⟩).elim
  · exact (hn₁ ⟨s₂, hd₂⟩).elim
  · exact ed

-- Step 2: The sentence λ_{er} ∈ Γ_{er} over 4 equivalence relations {E₀, E₁, E₂, E₃}
-- E₀ = block partition, E₁ = odd→even matching, E₂ = even→odd matching, E₃ = 2-class parity
private def fLink (i : Fin 4) {k : ℕ} (x : Fin k) : RelFormula 4 k :=
  rfEx (RelFormula.conj (rfNot (.eq 0 x.succ)) (.rel i x.succ 0))

private def fSing (i : Fin 4) {k : ℕ} (x : Fin k) : RelFormula 4 k := rfNot (fLink i x)

private def fBot {k : ℕ} (x : Fin k) : RelFormula 4 k :=
  .all (.imp (.rel 0 x.succ 0) (RelFormula.conj (fLink 1 0) (fSing 2 0)))

private def fOdd {k : ℕ} (x : Fin k) : RelFormula 4 k :=
  rfEx (RelFormula.conj (fBot 0) (.rel 3 x.succ 0))

private def fTop {k : ℕ} (x : Fin k) : RelFormula 4 k :=
  rfOr (RelFormula.conj (fOdd x) (fSing 1 x)) (RelFormula.conj (rfNot (fOdd x)) (fSing 2 x))

private def fInSing {k : ℕ} (x : Fin k) : RelFormula 4 k :=
  RelFormula.conj (rfNot (fBot x))
    (rfOr (RelFormula.conj (rfNot (fOdd x)) (fSing 1 x))
          (RelFormula.conj (fOdd x) (fSing 2 x)))

private def fClassLE2 (i : Fin 4) : RelSentence 4 :=
  .all (.all (.all (.imp (.rel i 2 1) (.imp (.rel i 2 0)
    (rfOr (.eq 1 0) (rfOr (.eq 2 1) (.eq 2 0)))))))

private def fCross (i : Fin 4) : RelSentence 4 :=
  .all (.all (.imp (rfNot (.eq 1 0)) (.imp (.rel i 1 0) (rfNot (.rel 3 1 0)))))

private def fCohere (i : Fin 4) : RelSentence 4 :=
  .all (.all (.all (.all
    (.imp (.rel 0 3 2) (.imp (rfNot (.eq 3 1)) (.imp (.rel i 3 1)
      (.imp (rfNot (.eq 2 0)) (.imp (.rel i 2 0) (.rel 0 1 0)))))))))

private def lambdaBody : RelSentence 4 :=
  -- (a) E₁, E₂ classes have size ≤ 2; nontrivial E₁/E₂ links cross E₃
  RelFormula.conj (fClassLE2 1) <|
  RelFormula.conj (fClassLE2 2) <|
  RelFormula.conj (fCross 1) <|
  RelFormula.conj (fCross 2) <|
  -- (b) E₃ is E₀-invariant and has ≤ 2 classes
  RelFormula.conj (.all (.all (.imp (.rel 0 1 0) (.rel 3 1 0)))) <|
  RelFormula.conj (.all (.all (.all (rfOr (.rel 3 2 1) (rfOr (.rel 3 2 0) (.rel 3 1 0)))))) <|
  -- (c) E₁, E₂ coherence across E₀-classes
  RelFormula.conj (fCohere 1) <|
  RelFormula.conj (fCohere 2) <|
  -- (d) Bot is nonempty, forms a single E₀-class, and has size ≤ 2
  RelFormula.conj (rfEx (fBot 0)) <|
  RelFormula.conj (.all (.all (.imp (fBot 1) (.imp (fBot 0) (.rel 0 1 0))))) <|
  RelFormula.conj (.all (.all (.all (.imp (fBot 2) (.imp (fBot 1) (.imp (fBot 0)
    (rfOr (.eq 2 1) (rfOr (.eq 2 0) (.eq 1 0))))))))) <|
  -- (e) Top lies in at most one E₀-class and is E₀-invariant
  RelFormula.conj (.all (.all (.imp (fTop 1) (.imp (fTop 0) (.rel 0 1 0))))) <|
  RelFormula.conj (.all (.all (.imp (fTop 1) (.imp (.rel 0 1 0) (fTop 0))))) <|
  -- (f) Every non-Bot class has ≥ 1 incoming link, ≥ 1 incoming singleton, ≤ 2 incoming singletons,
  -- and at most one E₀-class has 2 distinct incoming singletons
  RelFormula.conj (.all (.imp (rfNot (fBot 0))
    (RelFormula.conj
      (rfEx (RelFormula.conj (.rel 0 1 0)
        (rfOr (RelFormula.conj (rfNot (fOdd 0)) (fLink 1 0))
              (RelFormula.conj (fOdd 0) (fLink 2 0)))))
      (rfEx (RelFormula.conj (.rel 0 1 0) (fInSing 0)))))) <|
  RelFormula.conj (.all (.all (.all
    (.imp (.rel 0 2 1) (.imp (.rel 0 2 0)
      (.imp (fInSing 2) (.imp (fInSing 1) (.imp (fInSing 0)
        (rfOr (.eq 2 1) (rfOr (.eq 2 0) (.eq 1 0))))))))))) <|
  (.all (.all (.all (.all
    (.imp (.rel 0 3 2) (.imp (rfNot (.eq 3 2)) (.imp (fInSing 3) (.imp (fInSing 2)
      (.imp (.rel 0 1 0) (.imp (rfNot (.eq 1 0)) (.imp (fInSing 1) (.imp (fInSing 0)
        (.rel 0 3 1)))))))))))))

private def lambdaEr : RelSentence 4 :=
  RelFormula.conj (eqRelSentence 0) <|
  RelFormula.conj (eqRelSentence 1) <|
  RelFormula.conj (eqRelSentence 2) <|
  RelFormula.conj (eqRelSentence 3) lambdaBody

private theorem lambdaEr_in : InGammaEr lambdaEr := fun i => by
  have h0 : RelDerives {lambdaEr} _ := .ax rfl
  match i with
  | ⟨0, _⟩ => exact rd_conj_left h0
  | ⟨1, _⟩ => exact rd_conj_left (rd_conj_right h0)
  | ⟨2, _⟩ => exact rd_conj_left (rd_conj_right (rd_conj_right h0))
  | ⟨3, _⟩ => exact rd_conj_left (rd_conj_right (rd_conj_right (rd_conj_right h0)))

private def sLnk {V : Type} (mem : V → V → Prop) (A : V) (r : V → V → Prop) (x : V) : Prop :=
  ∃ z, mem z A ∧ z ≠ x ∧ r x z

private def sBot {V : Type} (mem : V → V → Prop) (A : V) (r0 r1 r2 : V → V → Prop) (x : V) : Prop :=
  ∀ y, mem y A → r0 x y → sLnk mem A r1 y ∧ ¬ sLnk mem A r2 y

private def sOdd {V : Type} (mem : V → V → Prop) (A : V) (r0 r1 r2 r3 : V → V → Prop) (x : V) :
    Prop :=
  ∃ b, mem b A ∧ sBot mem A r0 r1 r2 b ∧ r3 x b

private def sTop {V : Type} (mem : V → V → Prop) (A : V) (r0 r1 r2 r3 : V → V → Prop) (x : V) :
    Prop :=
  (sOdd mem A r0 r1 r2 r3 x ∧ ¬ sLnk mem A r1 x) ∨
  (¬ sOdd mem A r0 r1 r2 r3 x ∧ ¬ sLnk mem A r2 x)

private def sInS {V : Type} (mem : V → V → Prop) (A : V) (r0 r1 r2 r3 : V → V → Prop) (x : V) :
    Prop :=
  ¬ sBot mem A r0 r1 r2 x ∧
  ((¬ sOdd mem A r0 r1 r2 r3 x ∧ ¬ sLnk mem A r1 x) ∨
   (sOdd mem A r0 r1 r2 r3 x ∧ ¬ sLnk mem A r2 x))

private def SatLambda {V : Type} (mem : V → V → Prop) (A : V) (E : Fin 4 → V) : Prop :=
  let r (i : Fin 4) := MapsTo mem (E i)
  IsEqRelOn mem A (E 0) ∧ IsEqRelOn mem A (E 1) ∧ IsEqRelOn mem A (E 2) ∧ IsEqRelOn mem A (E 3) ∧
  (∀ x y z, mem x A → mem y A → mem z A → r 1 x y → r 1 x z → y = z ∨ x = y ∨ x = z) ∧
  (∀ x y z, mem x A → mem y A → mem z A → r 2 x y → r 2 x z → y = z ∨ x = y ∨ x = z) ∧
  (∀ x y, mem x A → mem y A → x ≠ y → r 1 x y → ¬ r 3 x y) ∧
  (∀ x y, mem x A → mem y A → x ≠ y → r 2 x y → ¬ r 3 x y) ∧
  (∀ x y, mem x A → mem y A → r 0 x y → r 3 x y) ∧
  (∀ x y z, mem x A → mem y A → mem z A → r 3 x y ∨ r 3 x z ∨ r 3 y z) ∧
  (∀ x x' y y', mem x A → mem x' A → mem y A → mem y' A →
    r 0 x x' → x ≠ y → r 1 x y → x' ≠ y' → r 1 x' y' → r 0 y y') ∧
  (∀ x x' y y', mem x A → mem x' A → mem y A → mem y' A →
    r 0 x x' → x ≠ y → r 2 x y → x' ≠ y' → r 2 x' y' → r 0 y y') ∧
  (∃ b, mem b A ∧ sBot mem A (r 0) (r 1) (r 2) b) ∧
  (∀ x y, mem x A → mem y A → sBot mem A (r 0) (r 1) (r 2) x →
    sBot mem A (r 0) (r 1) (r 2) y → r 0 x y) ∧
  (∀ x y z, mem x A → mem y A → mem z A → sBot mem A (r 0) (r 1) (r 2) x →
    sBot mem A (r 0) (r 1) (r 2) y → sBot mem A (r 0) (r 1) (r 2) z →
    x = y ∨ x = z ∨ y = z) ∧
  (∀ x y, mem x A → mem y A → sTop mem A (r 0) (r 1) (r 2) (r 3) x →
    sTop mem A (r 0) (r 1) (r 2) (r 3) y → r 0 x y) ∧
  (∀ x y, mem x A → mem y A → sTop mem A (r 0) (r 1) (r 2) (r 3) x → r 0 x y →
    sTop mem A (r 0) (r 1) (r 2) (r 3) y) ∧
  (∀ x, mem x A → ¬ sBot mem A (r 0) (r 1) (r 2) x →
    (∃ y, mem y A ∧ r 0 x y ∧
      ((¬ sOdd mem A (r 0) (r 1) (r 2) (r 3) y ∧ sLnk mem A (r 1) y) ∨
       (sOdd mem A (r 0) (r 1) (r 2) (r 3) y ∧ sLnk mem A (r 2) y))) ∧
    (∃ y, mem y A ∧ r 0 x y ∧ sInS mem A (r 0) (r 1) (r 2) (r 3) y)) ∧
  (∀ x y z, mem x A → mem y A → mem z A → r 0 x y → r 0 x z →
    sInS mem A (r 0) (r 1) (r 2) (r 3) x → sInS mem A (r 0) (r 1) (r 2) (r 3) y →
    sInS mem A (r 0) (r 1) (r 2) (r 3) z → x = y ∨ x = z ∨ y = z) ∧
  (∀ x₁ x₂ y₁ y₂, mem x₁ A → mem x₂ A → mem y₁ A → mem y₂ A →
    r 0 x₁ x₂ → x₁ ≠ x₂ → sInS mem A (r 0) (r 1) (r 2) (r 3) x₁ →
    sInS mem A (r 0) (r 1) (r 2) (r 3) x₂ →
    r 0 y₁ y₂ → y₁ ≠ y₂ → sInS mem A (r 0) (r 1) (r 2) (r 3) y₁ →
    sInS mem A (r 0) (r 1) (r 2) (r 3) y₂ → r 0 x₁ y₁)

private theorem eval_fLink {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} (i : Fin 4) (x : Fin k) :
    (fLink i x).EvalOn mem A E v ↔ sLnk mem A (MapsTo mem (E i)) (v x) := by
  simp only [fLink, eval_ex, eval_conj, eval_not, RelFormula.EvalOn]; rfl

private theorem eval_fBot {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} (x : Fin k) :
    (fBot x).EvalOn mem A E v ↔
      sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (v x) := by
  simp only [fBot, RelFormula.EvalOn, eval_conj, fSing, eval_not, eval_fLink]; rfl

private theorem eval_fOdd {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} (x : Fin k) :
    (fOdd x).EvalOn mem A E v ↔
      sOdd mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) (v x) := by
  simp only [fOdd, eval_ex, eval_conj, eval_fBot, RelFormula.EvalOn]; rfl

private theorem eval_fTop {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} (x : Fin k) :
    (fTop x).EvalOn mem A E v ↔
      sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) (v x) := by
  simp only [fTop, eval_or, eval_conj, eval_not, eval_fOdd, fSing, eval_fLink]; rfl

private theorem eval_fInSing {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V}
    {k : ℕ} {v : Fin k → V} (x : Fin k) :
    (fInSing x).EvalOn mem A E v ↔
      sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) (v x) := by
  simp only [fInSing, eval_conj, eval_or, eval_not, eval_fBot, eval_fOdd, fSing, eval_fLink]; rfl

private theorem eval_lambdaEr {V : Type} {mem : V → V → Prop} {A : V} {E : Fin 4 → V} :
    lambdaEr.EvalOn mem A E Fin.elim0 ↔ SatLambda mem A E := by
  have sw : ∀ {α : Type} {P : Prop} {Q : α → Prop}, (P → ∀ x, Q x) ↔ (∀ x, P → Q x) :=
    ⟨fun h x p => h p x, fun h p x => h x p⟩
  simp only [lambdaEr, lambdaBody, fClassLE2, fCross, fCohere, eval_conj, eval_eqRel,
    eval_fTop, eval_fInSing, eval_fBot, eval_fOdd, eval_fLink, eval_or, eval_ex,
    eval_not, RelFormula.EvalOn, SatLambda, sw]
  rfl

private def LambdaGood {V : Type} (mem : V → V → Prop) (A u : V) : Prop :=
  ∃ E : Fin 4 → V, EncodesRelTuple mem A E u ∧ SatLambda mem A E ∧
    (∃ t, mem t A ∧ sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1))
      (MapsTo mem (E 2)) (MapsTo mem (E 3)) t) ∧
    ((∃ x₁ x₂, mem x₁ A ∧ mem x₂ A ∧ MapsTo mem (E 0) x₁ x₂ ∧ x₁ ≠ x₂ ∧
        sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₁ ∧
        sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₂) →
      ∀ b₁ b₂, mem b₁ A → mem b₂ A →
        sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁ →
        sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₂ → b₁ = b₂)

private theorem packLambdaGood {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    (A : V) (R : Fin 4 → V → V → Prop)
    (hRd : ∀ i, IsDef mem (m := 2) (fun xs => R i (xs 1) (xs 0)))
    (hok : ∀ (E : Fin 4 → V),
      (∀ i x y, MapsTo mem (E i) x y ↔ mem x A ∧ mem y A ∧ R i x y) →
      SatLambda mem A E ∧
      (∃ t, mem t A ∧ sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1))
        (MapsTo mem (E 2)) (MapsTo mem (E 3)) t) ∧
      ((∃ x₁ x₂, mem x₁ A ∧ mem x₂ A ∧ MapsTo mem (E 0) x₁ x₂ ∧ x₁ ≠ x₂ ∧
          sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₁ ∧
          sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₂) →
        ∀ b₁ b₂, mem b₁ A → mem b₂ A →
          sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁ →
          sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₂ → b₁ = b₂)) :
    ∃ u, LambdaGood mem A u := by
  have mkRel : ∀ i, ∃ Ei, IsBinRelOn mem A Ei ∧
      ∀ x y, MapsTo mem Ei x y ↔ mem x A ∧ mem y A ∧ R i x y := fun i => by
    rcases zf_sep hZF (prodV hZF A A) (P := fun p => ∃ x y, IsOPair mem x y p ∧ R i x y)
      (isDef_ex (isDef_ex (isDef_and (isDef_isOPair 1 0 2)
        (isDef_comp (Fin.cases 0 (fun _ => 1)) (hRd i))))) with ⟨Ei, hEi⟩
    refine ⟨Ei, fun p hp => ?_, fun x y => ?_⟩
    · rcases (mem_prod hZF).mp ((hEi p).mp hp).1 with ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, hx, hy, opair_spec hZF x y⟩
    · rw [mapsTo_iff hZF, hEi, mem_prod hZF]
      refine ⟨fun ⟨⟨a, ha, b, hb, ep⟩, x', y', ho, hr⟩ => ?_,
        fun ⟨hx, hy, hr⟩ => ⟨⟨x, hx, y, hy, rfl⟩, x, y, opair_spec hZF x y, hr⟩⟩
      rcases opair_inj hZF ep with ⟨rfl, rfl⟩
      rcases opair_inj hZF ((isOPair_iff hZF).mp ho).symm with ⟨rfl, rfl⟩
      exact ⟨ha, hb, hr⟩
  let E : Fin 4 → V := fun i => (mkRel i).choose
  rcases encodes_ex hZF A E (fun i => (mkRel i).choose_spec.1) with ⟨u, hu⟩
  rcases hok E (fun i => (mkRel i).choose_spec.2) with ⟨h1, h2, h3⟩
  exact ⟨u, E, hu, h1, h2, h3⟩

-- Shared micro-helpers for extending an equivalence relation from A to A' = A ∪ {z} (z ∉ A)
private theorem extMerge_eqRel {V : Type} {mem : V → V → Prop} {A A' z p E E' : V}
    (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (hz : ¬ mem z A) (hp : mem p A)
    (heq : IsEqRelOn mem A E)
    (hE' : ∀ x y, MapsTo mem E' x y ↔ mem x A' ∧ mem y A' ∧
      ((mem x A ∧ mem y A ∧ MapsTo mem E x y) ∨ (x = z ∧ mem y A ∧ MapsTo mem E p y) ∨
       (mem x A ∧ y = z ∧ MapsTo mem E p x) ∨ (x = z ∧ y = z))) :
    open Classical in
    IsEqRelOn mem A' E' ∧ (∀ x y, mem x A' → mem y A' →
      (MapsTo mem E' x y ↔ MapsTo mem E (if x = z then p else x) (if y = z then p else y))) := by
  classical
  have nz : ∀ {a}, mem a A → a ≠ z := fun ha e => hz (e ▸ ha)
  have hiff : ∀ x y, mem x A' → mem y A' → (MapsTo mem E' x y ↔
      MapsTo mem E (if x = z then p else x) (if y = z then p else y)) := by
    intro x y hx' hy'; rw [hE' x y]
    refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => ⟨hx', hy', ?_⟩⟩
    · rcases h with ⟨hx, hy, hr⟩ | ⟨ex, hy, hr⟩ | ⟨hx, ey, hr⟩ | ⟨ex, ey⟩
      · rw [if_neg (nz hx), if_neg (nz hy)]; exact hr
      · rw [if_pos ex, if_neg (nz hy)]; exact hr
      · rw [if_neg (nz hx), if_pos ey]; exact heq.2.1 p x hp hx hr
      · rw [if_pos ex, if_pos ey]; exact heq.1 p hp
    · rcases (hA' x).mp hx' with hx | ex <;> rcases (hA' y).mp hy' with hy | ey
      · rw [if_neg (nz hx), if_neg (nz hy)] at h; exact Or.inl ⟨hx, hy, h⟩
      · rw [if_neg (nz hx), if_pos ey] at h; exact Or.inr (Or.inr (Or.inl ⟨hx, ey, heq.2.1 x p hx hp h⟩))
      · rw [if_pos ex, if_neg (nz hy)] at h; exact Or.inr (Or.inl ⟨ex, hy, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨ex, ey⟩))
  have hm : ∀ x, mem x A' → mem (if x = z then p else x) A := fun x hx' => by
    by_cases e : x = z; rw [if_pos e]; exact hp; rw [if_neg e]; exact ((hA' x).mp hx').resolve_right e
  exact ⟨⟨fun x hx => (hiff x x hx hx).mpr (heq.1 _ (hm x hx)),
    fun x y hx hy h => (hiff y x hy hx).mpr (heq.2.1 _ _ (hm x hx) (hm y hy) ((hiff x y hx hy).mp h)),
    fun x y w hx hy hw h₁ h₂ => (hiff x w hx hw).mpr
      (heq.2.2 _ _ _ (hm x hx) (hm y hy) (hm w hw) ((hiff x y hx hy).mp h₁) ((hiff y w hy hw).mp h₂))⟩, hiff⟩

private theorem extIso_eqRel {V : Type} {mem : V → V → Prop} {A A' z E E' : V}
    (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (heq : IsEqRelOn mem A E)
    (hE' : ∀ x y, MapsTo mem E' x y ↔ mem x A' ∧ mem y A' ∧
      ((mem x A ∧ mem y A ∧ MapsTo mem E x y) ∨ (x = z ∧ y = z))) :
    IsEqRelOn mem A' E' ∧
    ((∀ x y w, mem x A → mem y A → mem w A → MapsTo mem E x y → MapsTo mem E x w →
        y = w ∨ x = y ∨ x = w) →
      ∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem E' x y → MapsTo mem E' x w →
        y = w ∨ x = y ∨ x = w) ∧
    (∀ x, mem x A' → (sLnk mem A' (MapsTo mem E') x ↔ mem x A ∧ sLnk mem A (MapsTo mem E) x)) := by
  refine ⟨⟨fun x hx => (hE' x x).mpr ⟨hx, hx, ((hA' x).mp hx).elim (fun h => Or.inl ⟨h, h, heq.1 x h⟩)
      (fun e => Or.inr ⟨e, e⟩)⟩,
    fun x y hx hy h => (hE' y x).mpr ⟨hy, hx, ((hE' x y).mp h).2.2.elim
      (fun ⟨ax, ay, r⟩ => Or.inl ⟨ay, ax, heq.2.1 x y ax ay r⟩) (fun ⟨ex, ey⟩ => Or.inr ⟨ey, ex⟩)⟩,
    fun x y w hx hy hw h₁ h₂ => (hE' x w).mpr ⟨hx, hw, by
      rcases ((hE' x y).mp h₁).2.2 with ⟨ax, ay, r₁⟩ | ⟨ex, ey⟩ <;>
      rcases ((hE' y w).mp h₂).2.2 with ⟨ay', aw, r₂⟩ | ⟨ey', ew⟩
      · exact Or.inl ⟨ax, aw, heq.2.2 x y w ax ay aw r₁ r₂⟩
      · rw [ew, ← ey']; exact Or.inl ⟨ax, ay, r₁⟩
      · rw [ex, ← ey]; exact Or.inl ⟨ay', aw, r₂⟩
      · exact Or.inr ⟨ex, ew⟩⟩⟩,
    fun hle x y w _ _ _ h₁ h₂ => by
      rcases ((hE' x y).mp h₁).2.2 with ⟨ax, ay, r₁⟩ | ⟨ex, ey⟩
      · rcases ((hE' x w).mp h₂).2.2 with ⟨_, aw, r₂⟩ | ⟨ex, ew⟩
        · exact hle x y w ax ay aw r₁ r₂
        · exact Or.inr (Or.inr (ex.trans ew.symm))
      · exact Or.inr (Or.inl (ex.trans ey.symm)),
    fun x hx' => ⟨fun ⟨y, _, hne, h⟩ => by
        rcases ((hE' x y).mp h).2.2 with ⟨ax, ay, r⟩ | ⟨ex, ey⟩
        · exact ⟨ax, y, ay, hne, r⟩
        · exact (hne (ey.trans ex.symm)).elim,
      fun ⟨ax, y, ay, hne, r⟩ =>
        ⟨y, (hA' y).mpr (Or.inl ay), hne, (hE' x y).mpr ⟨hx', (hA' y).mpr (Or.inl ay), Or.inl ⟨ax, ay, r⟩⟩⟩⟩⟩

private theorem extPair_eqRel {V : Type} {mem : V → V → Prop} {A A' z s E E' : V}
    (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (hz : ¬ mem z A) (hs : mem s A)
    (hns : ¬ sLnk mem A (MapsTo mem E) s) (heq : IsEqRelOn mem A E)
    (hle : ∀ x y w, mem x A → mem y A → mem w A → MapsTo mem E x y → MapsTo mem E x w →
      y = w ∨ x = y ∨ x = w)
    (hE' : ∀ x y, MapsTo mem E' x y ↔ mem x A' ∧ mem y A' ∧
      ((mem x A ∧ mem y A ∧ MapsTo mem E x y) ∨ (x = s ∧ y = z) ∨
       (x = z ∧ y = s) ∨ (x = z ∧ y = z))) :
    IsEqRelOn mem A' E' ∧
    (∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem E' x y → MapsTo mem E' x w →
      y = w ∨ x = y ∨ x = w) ∧
    (∀ x, mem x A' → (sLnk mem A' (MapsTo mem E') x ↔
      (mem x A ∧ sLnk mem A (MapsTo mem E) x) ∨ x = s ∨ x = z)) := by
  have hs_eq : ∀ y, mem y A → MapsTo mem E s y → y = s :=
    fun y hy hr => by_contra fun hne => hns ⟨y, hy, hne, hr⟩
  have hs_eq' : ∀ x, mem x A → MapsTo mem E x s → x = s :=
    fun x hx hr => hs_eq x hx (heq.2.1 x s hx hs hr)
  have hsz : s ≠ z := fun e => hz (e ▸ hs)
  refine ⟨⟨fun x hx => (hE' x x).mpr ⟨hx, hx, ((hA' x).mp hx).elim
      (fun h => Or.inl ⟨h, h, heq.1 x h⟩) (fun e => Or.inr (Or.inr (Or.inr ⟨e, e⟩)))⟩,
    fun x y hx hy h => (hE' y x).mpr ⟨hy, hx, by
      rcases ((hE' x y).mp h).2.2 with ⟨ax, ay, r⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨ay, ax, heq.2.1 x y ax ay r⟩
      · exact Or.inr (Or.inr (Or.inl ⟨e2, e1⟩))
      · exact Or.inr (Or.inl ⟨e2, e1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨e2, e1⟩))⟩,
    fun x y w hx hy hw h₁ h₂ => (hE' x w).mpr ⟨hx, hw, by
      rcases ((hE' x y).mp h₁).2.2 with ⟨ax, ay, r₁⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ <;>
      rcases ((hE' y w).mp h₂).2.2 with ⟨ay', aw, r₂⟩ | ⟨ey', ew⟩ | ⟨ey', ew⟩ | ⟨ey', ew⟩
      · exact Or.inl ⟨ax, aw, heq.2.2 x y w ax ay aw r₁ r₂⟩
      · exact Or.inr (Or.inl ⟨hs_eq' x ax (ey' ▸ r₁), ew⟩)
      · exact (hz (ey' ▸ ay)).elim
      · exact (hz (ey' ▸ ay)).elim
      · exact (hz (ey ▸ ay')).elim
      · exact (hsz (ey'.symm.trans ey)).elim
      · rw [ex, ew]; exact Or.inl ⟨hs, hs, heq.1 s hs⟩
      · exact Or.inr (Or.inl ⟨ex, ew⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ex, hs_eq w aw (ey ▸ r₂)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ex, ew⟩))
      · exact (hsz (ey.symm.trans ey')).elim
      · exact (hsz (ey.symm.trans ey')).elim
      · exact (hz (ey ▸ ay')).elim
      · exact (hsz (ey'.symm.trans ey)).elim
      · exact Or.inr (Or.inr (Or.inl ⟨ex, ew⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ex, ew⟩))⟩⟩,
    fun x y w _ _ _ h₁ h₂ => by
      rcases ((hE' x y).mp h₁).2.2 with ⟨ax, ay, r₁⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ <;>
      rcases ((hE' x w).mp h₂).2.2 with ⟨ax', aw, r₂⟩ | ⟨ex', ew⟩ | ⟨ex', ew⟩ | ⟨ex', ew⟩
      · exact hle x y w ax ay aw r₁ r₂
      · exact Or.inr (Or.inl (ex'.trans (hs_eq y ay (ex' ▸ r₁)).symm))
      · exact (hz (ex' ▸ ax)).elim
      · exact (hz (ex' ▸ ax)).elim
      · exact Or.inr (Or.inr (ex.trans (hs_eq w aw (ex ▸ r₂)).symm))
      · exact Or.inl (ey.trans ew.symm)
      · exact (hsz (ex.symm.trans ex')).elim
      · exact (hsz (ex.symm.trans ex')).elim
      · exact (hz (ex ▸ ax')).elim
      · exact (hsz (ex'.symm.trans ex)).elim
      · exact Or.inl (ey.trans ew.symm)
      · exact Or.inr (Or.inr (ex.trans ew.symm))
      · exact Or.inr (Or.inl (ex.trans ey.symm))
      · exact Or.inr (Or.inl (ex.trans ey.symm))
      · exact Or.inr (Or.inl (ex.trans ey.symm))
      · exact Or.inr (Or.inl (ex.trans ey.symm)),
    fun x hx' => ⟨fun ⟨y, _, hne, h⟩ => by
        rcases ((hE' x y).mp h).2.2 with ⟨ax, ay, r⟩ | ⟨ex, _⟩ | ⟨ex, _⟩ | ⟨ex, ey⟩
        · exact Or.inl ⟨ax, y, ay, hne, r⟩
        · exact Or.inr (Or.inl ex)
        · exact Or.inr (Or.inr ex)
        · exact (hne (ey.trans ex.symm)).elim,
      fun h => by
        have hz' : mem z A' := (hA' z).mpr (Or.inr rfl)
        have hs' : mem s A' := (hA' s).mpr (Or.inl hs)
        rcases h with ⟨ax, y, ay, hne, r⟩ | ex | ex
        · exact ⟨y, (hA' y).mpr (Or.inl ay), hne,
            (hE' x y).mpr ⟨hx', (hA' y).mpr (Or.inl ay), Or.inl ⟨ax, ay, r⟩⟩⟩
        · rw [ex]; exact ⟨z, hz', hsz.symm, (hE' s z).mpr ⟨hs', hz', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        · rw [ex]; exact ⟨s, hs', hsz, (hE' z s).mpr ⟨hz', hs', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩⟩⟩

private theorem isDefExtMerge {V : Type} {mem : V → V → Prop} (A z p E : V) :
    IsDef mem (m := 2) (fun xs =>
      (mem (xs 1) A ∧ mem (xs 0) A ∧ MapsTo mem E (xs 1) (xs 0)) ∨
      (xs 1 = z ∧ mem (xs 0) A ∧ MapsTo mem E p (xs 0)) ∨
      (mem (xs 1) A ∧ xs 0 = z ∧ MapsTo mem E p (xs 1)) ∨
      (xs 1 = z ∧ xs 0 = z)) :=
  isDef_or (isDef_and (isDef_mem_const 1 A) (isDef_and (isDef_mem_const 0 A)
      (isDef_withC E (isDef_mapsTo 0 2 1))))
    (isDef_or (isDef_and (isDef_const 1 z) (isDef_and (isDef_mem_const 0 A)
        (isDef_withC E (isDef_withC p (isDef_mapsTo 1 0 2)))))
      (isDef_or (isDef_and (isDef_mem_const 1 A) (isDef_and (isDef_const 0 z)
          (isDef_withC E (isDef_withC p (isDef_mapsTo 1 0 3)))))
        (isDef_and (isDef_const 1 z) (isDef_const 0 z))))

private theorem isDefExtIso {V : Type} {mem : V → V → Prop} (A z E : V) :
    IsDef mem (m := 2) (fun xs =>
      (mem (xs 1) A ∧ mem (xs 0) A ∧ MapsTo mem E (xs 1) (xs 0)) ∨ (xs 1 = z ∧ xs 0 = z)) :=
  isDef_or (isDef_and (isDef_mem_const 1 A) (isDef_and (isDef_mem_const 0 A)
    (isDef_withC E (isDef_mapsTo 0 2 1)))) (isDef_and (isDef_const 1 z) (isDef_const 0 z))

private theorem isDefExtPair {V : Type} {mem : V → V → Prop} (A z s E : V) :
    IsDef mem (m := 2) (fun xs =>
      (mem (xs 1) A ∧ mem (xs 0) A ∧ MapsTo mem E (xs 1) (xs 0)) ∨
      (xs 1 = s ∧ xs 0 = z) ∨ (xs 1 = z ∧ xs 0 = s) ∨ (xs 1 = z ∧ xs 0 = z)) :=
  isDef_or (isDef_and (isDef_mem_const 1 A) (isDef_and (isDef_mem_const 0 A)
      (isDef_withC E (isDef_mapsTo 0 2 1))))
    (isDef_or (isDef_and (isDef_const 1 s) (isDef_const 0 z))
      (isDef_or (isDef_and (isDef_const 1 z) (isDef_const 0 s))
        (isDef_and (isDef_const 1 z) (isDef_const 0 z))))

-- Case 1: Jump-2 class exists (s₁ ≠ s₂ with E₀ s₁ s₂, InS s₁, InS s₂) and Bot is a singleton.
-- Parameterized uniformly over incoming index j ∈ {1, 2} (j = 2 if Odd s₁, j = 1 if Even s₁).
set_option maxHeartbeats 800000 in
private theorem lambdaGood_step_jump2 {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {A A' z : V} (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (hz : ¬ mem z A)
    {E : Fin 4 → V} (hS : SatLambda mem A E)
    {t₀ : V} (ht₀A : mem t₀ A)
    (ht₀ : sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) t₀)
    (hBot1 : ∀ b₁ b₂, mem b₁ A → mem b₂ A →
      sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁ →
      sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₂ → b₁ = b₂)
    {s₁ s₂ : V} (hs₁A : mem s₁ A) (hs₂A : mem s₂ A) (hs₁₂ : MapsTo mem (E 0) s₁ s₂) (hsne : s₁ ≠ s₂)
    (hs₁ : sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) s₁)
    (hs₂ : sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) s₂) :
    ∃ u', LambdaGood mem A' u' := by
  classical
  let r (k : Fin 4) := MapsTo mem (E k)
  let Bot := sBot mem A (r 0) (r 1) (r 2)
  let Odd := sOdd mem A (r 0) (r 1) (r 2) (r 3)
  let Top := sTop mem A (r 0) (r 1) (r 2) (r 3)
  let InS := sInS mem A (r 0) (r 1) (r 2) (r 3)
  rcases hS with ⟨eq0, eq1, eq2, eq3, le1, le2, cr1, cr2, inv3, two3, coh1, coh2,
    ⟨b₀, hb₀A, hb₀⟩, bot_cl, _, top_cl, top_inv, in_ex, in_le2, in_uniq2⟩
  have odd_b : ∀ x, mem x A → (Odd x ↔ r 3 x b₀) := fun x _ =>
    ⟨fun ⟨b, hb, hbb, h3⟩ => hBot1 b b₀ hb hb₀A hbb hb₀ ▸ h3, fun h => ⟨b₀, hb₀A, hb₀, h⟩⟩
  have odd_inv : ∀ x y, mem x A → mem y A → r 0 x y → (Odd x ↔ Odd y) := fun x y hx hy h => by
    rw [odd_b x hx, odd_b y hy]
    exact ⟨fun a => eq3.2.2 y x b₀ hy hx hb₀A (eq3.2.1 x y hx hy (inv3 x y hx hy h)) a,
           fun a => eq3.2.2 x y b₀ hx hy hb₀A (inv3 x y hx hy h) a⟩
  have bot_eq : ∀ x, mem x A → (Bot x ↔ x = b₀) :=
    fun x hx => ⟨fun h => hBot1 x b₀ hx hb₀A h hb₀, fun e => e ▸ hb₀⟩
  have bot_inv : ∀ x y, mem x A → mem y A → Bot x → r 0 x y → Bot y :=
    fun x y hx hy hbx hxy w hw hyw => hbx w hw (eq0.2.2 x y w hx hy hw hxy hyw)
  -- Choose incoming index j (2 if Odd s₁, 1 if ¬ Odd s₁) and outgoing index i (3 - j)
  have hji : ∃ (j : Fin 4), ((Odd s₁ ∧ j = 2) ∨ (¬ Odd s₁ ∧ j = 1)) ∧
      ¬ sLnk mem A (r j) s₁ ∧ ∃ y₀ p₀, mem y₀ A ∧ mem p₀ A ∧ r 0 s₁ y₀ ∧ p₀ ≠ y₀ ∧ r j y₀ p₀ := by
    rcases (in_ex s₁ hs₁A hs₁.1).1 with ⟨y₀, hy₀A, hsy₀, ⟨hno, p₀, hp₀A, hpy, hrp⟩ | ⟨ho, p₀, hp₀A, hpy, hrp⟩⟩
    · have hns : ¬ Odd s₁ := fun h => hno ((odd_inv s₁ y₀ hs₁A hy₀A hsy₀).mp h)
      exact ⟨1, Or.inr ⟨hns, rfl⟩, hs₁.2.elim And.right (fun h => (hns h.1).elim),
        y₀, p₀, hy₀A, hp₀A, hsy₀, hpy, hrp⟩
    · have hos : Odd s₁ := (odd_inv s₁ y₀ hs₁A hy₀A hsy₀).mpr ho
      exact ⟨2, Or.inl ⟨hos, rfl⟩, hs₁.2.elim (fun h => (h.1 hos).elim) And.right,
        y₀, p₀, hy₀A, hp₀A, hsy₀, hpy, hrp⟩
  rcases hji with ⟨j, hpar, hns₁j, y₀, p₀, hy₀A, hp₀A, hsy₀, hpy, hy₀p₀⟩
  have hcrj : ∀ x y, mem x A → mem y A → x ≠ y → r j x y → ¬ r 3 x y :=
    by rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact cr2; exact cr1
  have hcohj : ∀ x x' y y', mem x A → mem x' A → mem y A → mem y' A →
      r 0 x x' → x ≠ y → r j x y → x' ≠ y' → r j x' y' → r 0 y y' :=
    by rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact coh2; exact coh1
  have heqj : IsEqRelOn mem A (E j) := by rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact eq2; exact eq1
  have hnr3_sp : ¬ r 3 s₁ p₀ := fun h => hcrj y₀ p₀ hy₀A hp₀A hpy.symm hy₀p₀
    (eq3.2.2 y₀ s₁ p₀ hy₀A hs₁A hp₀A (eq3.2.1 s₁ y₀ hs₁A hy₀A (inv3 s₁ y₀ hs₁A hy₀A hsy₀)) h)
  have hp₀_odd : Odd p₀ ↔ ¬ Odd s₁ := by
    rw [odd_b p₀ hp₀A, odd_b s₁ hs₁A]
    exact ⟨fun a b => hnr3_sp (eq3.2.2 s₁ b₀ p₀ hs₁A hb₀A hp₀A b (eq3.2.1 p₀ b₀ hp₀A hb₀A a)),
      fun a => (two3 s₁ p₀ b₀ hs₁A hp₀A hb₀A).elim (fun h => (hnr3_sp h).elim)
        (fun h => h.elim (fun b => (a b).elim) id)⟩
  have hnp₀s : ¬ r 0 p₀ s₁ := fun h => hnr3_sp (eq3.2.1 p₀ s₁ hp₀A hs₁A (inv3 p₀ s₁ hp₀A hs₁A h))
  have hp₀lj : sLnk mem A (r j) p₀ := ⟨y₀, hy₀A, hpy.symm, heqj.2.1 y₀ p₀ hy₀A hp₀A hy₀p₀⟩
  have hp₀_ntop : ¬ Top p₀ := by
    rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hp₀_odd.mp h hos; exact h hp₀lj
    · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h hp₀lj; exact h (hp₀_odd.mpr hns)
  let R : Fin 4 → V → V → Prop
    | ⟨0, _⟩, x, y => (mem x A ∧ mem y A ∧ r 0 x y) ∨ (x = z ∧ mem y A ∧ r 0 p₀ y) ∨
        (mem x A ∧ y = z ∧ r 0 p₀ x) ∨ (x = z ∧ y = z)
    | ⟨1, _⟩, x, y => if j = 1 then
        (mem x A ∧ mem y A ∧ r 1 x y) ∨ (x = s₁ ∧ y = z) ∨ (x = z ∧ y = s₁) ∨ (x = z ∧ y = z)
      else (mem x A ∧ mem y A ∧ r 1 x y) ∨ (x = z ∧ y = z)
    | ⟨2, _⟩, x, y => if j = 2 then
        (mem x A ∧ mem y A ∧ r 2 x y) ∨ (x = s₁ ∧ y = z) ∨ (x = z ∧ y = s₁) ∨ (x = z ∧ y = z)
      else (mem x A ∧ mem y A ∧ r 2 x y) ∨ (x = z ∧ y = z)
    | ⟨3, _⟩, x, y => (mem x A ∧ mem y A ∧ r 3 x y) ∨ (x = z ∧ mem y A ∧ r 3 p₀ y) ∨
        (mem x A ∧ y = z ∧ r 3 p₀ x) ∨ (x = z ∧ y = z)
  refine packLambdaGood hZF A' R (fun ⟨k, hk⟩ =>
    match k, hk with
    | 0, _ => isDefExtMerge A z p₀ (E 0)
    | 1, _ => by dsimp only [R]; split_ifs; exact isDefExtPair A z s₁ (E 1); exact isDefExtIso A z (E 1)
    | 2, _ => by dsimp only [R]; split_ifs; exact isDefExtPair A z s₁ (E 2); exact isDefExtIso A z (E 2)
    | 3, _ => isDefExtMerge A z p₀ (E 3)) fun E' hE' => ?_
  have hz' : mem z A' := (hA' z).mpr (Or.inr rfl)
  have memA : ∀ {x}, mem x A → mem x A' := fun h => (hA' _).mpr (Or.inl h)
  have ne_z : ∀ {x}, mem x A → x ≠ z := fun h e => hz (e ▸ h)
  rcases extMerge_eqRel hA' hz hp₀A eq0 (hE' 0) with ⟨eq0', r0_rep⟩
  rcases extMerge_eqRel hA' hz hp₀A eq3 (hE' 3) with ⟨eq3', r3_rep⟩
  have repA : ∀ x, mem x A' → mem (if x = z then p₀ else x) A := fun x hx => by
    by_cases e : x = z; rw [if_pos e]; exact hp₀A; rw [if_neg e]; exact ((hA' x).mp hx).resolve_right e
  -- Uniform properties for an isolated relation vs the paired relation j
  have pairProps : ∀ (k : Fin 4), k = j →
      (∀ x y, MapsTo mem (E' k) x y ↔ mem x A' ∧ mem y A' ∧
        ((mem x A ∧ mem y A ∧ r k x y) ∨ (x = s₁ ∧ y = z) ∨ (x = z ∧ y = s₁) ∨ (x = z ∧ y = z))) →
      IsEqRelOn mem A' (E' k) ∧
      (∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem (E' k) x y → MapsTo mem (E' k) x w → y = w ∨ x = y ∨ x = w) ∧
      (∀ x, mem x A' → (sLnk mem A' (MapsTo mem (E' k)) x ↔ (mem x A ∧ sLnk mem A (r k) x) ∨ x = s₁ ∨ x = z)) ∧
      (∀ x y, mem x A' → mem y A' → x ≠ y → MapsTo mem (E' k) x y → ¬ MapsTo mem (E' 3) x y) ∧
      (∀ x x' y y', mem x A' → mem x' A' → mem y A' → mem y' A' →
        MapsTo mem (E' 0) x x' → x ≠ y → MapsTo mem (E' k) x y → x' ≠ y' → MapsTo mem (E' k) x' y' → MapsTo mem (E' 0) y y') := by
    intro k hk_eq hk; subst k
    have hle : ∀ x y w, mem x A → mem y A → mem w A → r j x y → r j x w → y = w ∨ x = y ∨ x = w :=
      by rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact le2; exact le1
    rcases extPair_eqRel hA' hz hs₁A hns₁j heqj hle hk with ⟨heq', hle', hlnk'⟩
    refine ⟨heq', hle', hlnk', fun x y hx hy hne hxy h3 => ?_,
      fun x x' y y' hx hx' hy hy' h0 hne hxy hne' hxy' => ?_⟩
    · rw [r3_rep x y hx hy] at h3
      rcases ((hk x y).mp hxy).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [if_neg (ne_z ax), if_neg (ne_z ay)] at h3; exact hcrj x y ax ay hne hr h3
      · rw [e1, e2, if_neg (ne_z hs₁A), if_pos rfl] at h3; exact hnr3_sp h3
      · rw [e1, e2, if_pos rfl, if_neg (ne_z hs₁A)] at h3; exact hnr3_sp (eq3.2.1 p₀ s₁ hp₀A hs₁A h3)
      · exact hne (e1.trans e2.symm)
    · rw [r0_rep x x' hx hx'] at h0; rw [r0_rep y y' hy hy']
      have step : ∀ a b, MapsTo mem (E' j) a b → a ≠ b →
          (mem a A ∧ mem b A ∧ r j a b) ∨ (a = s₁ ∧ b = z) ∨ (a = z ∧ b = s₁) := fun a b h ne => by
        rcases ((hk a b).mp h).2.2 with h1 | h2 | h3 | ⟨e1, e2⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
        · exact (ne (e1.trans e2.symm)).elim
      have hpy_r : r j p₀ y₀ := heqj.2.1 y₀ p₀ hy₀A hp₀A hy₀p₀
      rcases step x y hxy hne with ⟨ax, ay, hr⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ <;>
      rcases step x' y' hxy' hne' with ⟨ax', ay', hr'⟩ | ⟨ex', ey'⟩ | ⟨ex', ey'⟩
      · rw [if_neg (ne_z ax), if_neg (ne_z ax')] at h0; rw [if_neg (ne_z ay), if_neg (ne_z ay')]
        exact hcohj x x' y y' ax ax' ay ay' h0 hne hr hne' hr'
      · rw [if_neg (ne_z ax), ex', if_neg (ne_z hs₁A)] at h0; rw [if_neg (ne_z ay), ey', if_pos rfl]
        exact hcohj x y₀ y p₀ ax hy₀A ay hp₀A (eq0.2.2 x s₁ y₀ ax hs₁A hy₀A h0 hsy₀) hne hr hpy.symm hy₀p₀
      · rw [if_neg (ne_z ax), ex', if_pos rfl] at h0; rw [if_neg (ne_z ay), ey', if_neg (ne_z hs₁A)]
        exact eq0.2.2 y y₀ s₁ ay hy₀A hs₁A (hcohj x p₀ y y₀ ax hp₀A ay hy₀A h0 hne hr hpy hpy_r)
          (eq0.2.1 s₁ y₀ hs₁A hy₀A hsy₀)
      · rw [ex, if_neg (ne_z hs₁A), if_neg (ne_z ax')] at h0; rw [ey, if_pos rfl, if_neg (ne_z ay')]
        exact hcohj y₀ x' p₀ y' hy₀A ax' hp₀A ay'
          (eq0.2.2 y₀ s₁ x' hy₀A hs₁A ax' (eq0.2.1 s₁ y₀ hs₁A hy₀A hsy₀) h0) hpy.symm hy₀p₀ hne' hr'
      · rw [ey, ey', if_pos rfl]; exact eq0.1 p₀ hp₀A
      · rw [ex, if_neg (ne_z hs₁A), ex', if_pos rfl] at h0; exact (hnp₀s (eq0.2.1 s₁ p₀ hs₁A hp₀A h0)).elim
      · rw [ex, if_pos rfl, if_neg (ne_z ax')] at h0; rw [ey, if_neg (ne_z hs₁A), if_neg (ne_z ay')]
        exact eq0.2.2 s₁ y₀ y' hs₁A hy₀A ay' hsy₀ (hcohj p₀ x' y₀ y' hp₀A ax' hy₀A ay' h0 hpy hpy_r hne' hr')
      · rw [ex, if_pos rfl, ex', if_neg (ne_z hs₁A)] at h0; exact (hnp₀s h0).elim
      · rw [ey, ey', if_neg (ne_z hs₁A)]; exact eq0.1 s₁ hs₁A
  have isoProps : ∀ (k : Fin 4), (k = 1 ∨ k = 2) →
      (∀ x y, MapsTo mem (E' k) x y ↔ mem x A' ∧ mem y A' ∧ ((mem x A ∧ mem y A ∧ r k x y) ∨ (x = z ∧ y = z))) →
      IsEqRelOn mem A' (E' k) ∧
      (∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem (E' k) x y → MapsTo mem (E' k) x w → y = w ∨ x = y ∨ x = w) ∧
      (∀ x, mem x A' → (sLnk mem A' (MapsTo mem (E' k)) x ↔ mem x A ∧ sLnk mem A (r k) x)) ∧
      (∀ x y, mem x A' → mem y A' → x ≠ y → MapsTo mem (E' k) x y → ¬ MapsTo mem (E' 3) x y) ∧
      (∀ x x' y y', mem x A' → mem x' A' → mem y A' → mem y' A' →
        MapsTo mem (E' 0) x x' → x ≠ y → MapsTo mem (E' k) x y → x' ≠ y' → MapsTo mem (E' k) x' y' → MapsTo mem (E' 0) y y') := by
    intro k hk hiff
    have heqk : IsEqRelOn mem A (E k) := hk.elim (fun e => e ▸ eq1) (fun e => e ▸ eq2)
    have hlek : ∀ x y w, mem x A → mem y A → mem w A → r k x y → r k x w → y = w ∨ x = y ∨ x = w :=
      hk.elim (fun e => e ▸ le1) (fun e => e ▸ le2)
    have hcrk : ∀ x y, mem x A → mem y A → x ≠ y → r k x y → ¬ r 3 x y :=
      hk.elim (fun e => e ▸ cr1) (fun e => e ▸ cr2)
    have hcohk : ∀ x x' y y', mem x A → mem x' A → mem y A → mem y' A →
        r 0 x x' → x ≠ y → r k x y → x' ≠ y' → r k x' y' → r 0 y y' :=
      hk.elim (fun e => e ▸ coh1) (fun e => e ▸ coh2)
    rcases extIso_eqRel hA' heqk hiff with ⟨e', l', lnk'⟩
    refine ⟨e', l' hlek, lnk', fun x y hx hy hne h h3 => ?_,
      fun x x' y y' hx hx' hy hy' h0 hne h hne' h' => ?_⟩
    · rcases ((hiff x y).mp h).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rw [r3_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at h3; exact hcrk x y ax ay hne hr h3
      · exact hne (e1.trans e2.symm)
    · rcases ((hiff x y).mp h).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rcases ((hiff x' y').mp h').2.2 with ⟨ax', ay', hr'⟩ | ⟨e1, e2⟩
        · rw [r0_rep x x' hx hx', if_neg (ne_z ax), if_neg (ne_z ax')] at h0
          rw [r0_rep y y' hy hy', if_neg (ne_z ay), if_neg (ne_z ay')]
          exact hcohk x x' y y' ax ax' ay ay' h0 hne hr hne' hr'
        · exact (hne' (e1.trans e2.symm)).elim
      · exact (hne (e1.trans e2.symm)).elim
  have h12 : (IsEqRelOn mem A' (E' 1) ∧ IsEqRelOn mem A' (E' 2)) ∧
      ((∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem (E' 1) x y → MapsTo mem (E' 1) x w → y = w ∨ x = y ∨ x = w) ∧
       (∀ x y w, mem x A' → mem y A' → mem w A' → MapsTo mem (E' 2) x y → MapsTo mem (E' 2) x w → y = w ∨ x = y ∨ x = w)) ∧
      ((∀ x y, mem x A' → mem y A' → x ≠ y → MapsTo mem (E' 1) x y → ¬ MapsTo mem (E' 3) x y) ∧
       (∀ x y, mem x A' → mem y A' → x ≠ y → MapsTo mem (E' 2) x y → ¬ MapsTo mem (E' 3) x y)) ∧
      ((∀ x x' y y', mem x A' → mem x' A' → mem y A' → mem y' A' →
          MapsTo mem (E' 0) x x' → x ≠ y → MapsTo mem (E' 1) x y → x' ≠ y' → MapsTo mem (E' 1) x' y' → MapsTo mem (E' 0) y y') ∧
       (∀ x x' y y', mem x A' → mem x' A' → mem y A' → mem y' A' →
          MapsTo mem (E' 0) x x' → x ≠ y → MapsTo mem (E' 2) x y → x' ≠ y' → MapsTo mem (E' 2) x' y' → MapsTo mem (E' 0) y y')) ∧
      (∀ x, mem x A' → (sLnk mem A' (MapsTo mem (E' 1)) x ↔
        (mem x A ∧ sLnk mem A (r 1) x) ∨ (j = 1 ∧ (x = s₁ ∨ x = z)))) ∧
      (∀ x, mem x A' → (sLnk mem A' (MapsTo mem (E' 2)) x ↔
        (mem x A ∧ sLnk mem A (r 2) x) ∨ (j = 2 ∧ (x = s₁ ∨ x = z)))) := by
    have j12 : (1 : Fin 4) ≠ 2 := by decide
    rcases hpar with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have p1 := isoProps 1 (Or.inl rfl) (fun x y => by simpa only [R, if_neg j12.symm] using hE' 1 x y)
      have p2 := pairProps 2 rfl (fun x y => by simpa only [R, if_pos rfl, ite_true] using hE' 2 x y)
      exact ⟨⟨p1.1, p2.1⟩, ⟨p1.2.1, p2.2.1⟩, ⟨p1.2.2.2.1, p2.2.2.2.1⟩, ⟨p1.2.2.2.2, p2.2.2.2.2⟩,
        fun x hx => by simp [p1.2.2.1 x hx, j12.symm], fun x hx => by simpa using p2.2.2.1 x hx⟩
    · have p1 := pairProps 1 rfl (fun x y => by simpa only [R, if_pos rfl, ite_true] using hE' 1 x y)
      have p2 := isoProps 2 (Or.inr rfl) (fun x y => by simpa only [R, if_neg j12] using hE' 2 x y)
      exact ⟨⟨p1.1, p2.1⟩, ⟨p1.2.1, p2.2.1⟩, ⟨p1.2.2.2.1, p2.2.2.2.1⟩, ⟨p1.2.2.2.2, p2.2.2.2.2⟩,
        fun x hx => by simpa using p1.2.2.1 x hx, fun x hx => by simp [p2.2.2.1 x hx, j12]⟩
  rcases h12 with ⟨⟨eq1', eq2'⟩, ⟨le1', le2'⟩, ⟨cr1', cr2'⟩, ⟨coh1', coh2'⟩, lnk1', lnk2'⟩
  -- Characterize Bot', Odd', Top', InS' cleanly via (if x = z then p₀ else x)
  have bot' : ∀ x, mem x A' →
      (sBot mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) x ↔ Bot (if x = z then p₀ else x)) := fun x hx => by
    set u := if x = z then p₀ else x
    have huA : mem u A := repA x hx
    have hxu : MapsTo mem (E' 0) x (if x = z then p₀ else x) := by
      rw [r0_rep x u hx (memA huA), if_neg (ne_z huA)]; exact eq0.1 u huA
    refine ⟨fun h => ?_, fun hbu w hw hxw => ?_⟩
    · by_contra hnbu
      rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
      · -- j = 2: if u ~₀ p₀ then z has ¬ sLnk 1; if u ~₀ s₁ then s₁ has sLnk 2; else [u]₀ untouched
        by_cases hup : r 0 u p₀
        · have hxz : MapsTo mem (E' 0) x z := by rw [r0_rep x z hx hz', if_pos rfl]; exact hup
          rcases (lnk1' z hz').mp (h z hz' hxz).1 with ⟨az, _⟩ | ⟨e, _⟩
          · exact hz az
          · exact absurd e (by decide)
        · have : ∃ w, mem w A ∧ r 0 u w ∧ (¬ sLnk mem A (r 1) w ∨ sLnk mem A (r 2) w) := by
            by_contra hall; apply hnbu; intro w hw huw
            exact ⟨by_contra fun a => hall ⟨w, hw, huw, Or.inl a⟩,
                   fun b => hall ⟨w, hw, huw, Or.inr b⟩⟩
          rcases this with ⟨w, hw, huw, h1 | h2⟩
          · have hxw : MapsTo mem (E' 0) x w := by rw [r0_rep x w hx (memA hw), if_neg (ne_z hw)]; exact huw
            rcases (lnk1' w (memA hw)).mp (h w (memA hw) hxw).1 with ⟨_, l⟩ | ⟨e, _⟩
            · exact h1 l
            · exact absurd e (by decide)
          · have hxw : MapsTo mem (E' 0) x w := by rw [r0_rep x w hx (memA hw), if_neg (ne_z hw)]; exact huw
            exact (h w (memA hw) hxw).2 ((lnk2' w (memA hw)).mpr (Or.inl ⟨hw, h2⟩))
      · -- j = 1: if u ~₀ s₁ then s₂ ≠ s₁ has ¬ sLnk 1; else every w ~₀ u has w ≠ s₁
        by_cases hus : r 0 u s₁
        · have hxs₂ : MapsTo mem (E' 0) x s₂ := by
            rw [r0_rep x s₂ hx (memA hs₂A), if_neg (ne_z hs₂A)]
            exact eq0.2.2 u s₁ s₂ huA hs₁A hs₂A hus hs₁₂
          have hns₂ : ¬ Odd s₂ := fun ho => hns ((odd_inv s₁ s₂ hs₁A hs₂A hs₁₂).mpr ho)
          have hnl₂ : ¬ sLnk mem A (r 1) s₂ := hs₂.2.elim And.right (fun c => (hns₂ c.1).elim)
          rcases (lnk1' s₂ (memA hs₂A)).mp (h s₂ (memA hs₂A) hxs₂).1 with ⟨_, l⟩ | ⟨_, e | e⟩
          · exact hnl₂ l
          · exact hsne e.symm
          · exact ne_z hs₂A e
        · apply hnbu; intro w hw huw
          have hxw : MapsTo mem (E' 0) x w := by rw [r0_rep x w hx (memA hw), if_neg (ne_z hw)]; exact huw
          have hws : w ≠ s₁ := fun e => hus (e ▸ huw)
          refine ⟨?_, fun l2 => (h w (memA hw) hxw).2 ((lnk2' w (memA hw)).mpr (Or.inl ⟨hw, l2⟩))⟩
          rcases (lnk1' w (memA hw)).mp (h w (memA hw) hxw).1 with ⟨_, l1⟩ | ⟨_, e | e⟩
          · exact l1
          · exact (hws e).elim
          · exact (ne_z hw e).elim
    · rw [r0_rep x w hx hw] at hxw
      have hbw : Bot (if w = z then p₀ else w) := bot_inv u _ huA (repA w hw) hbu hxw
      have hws : w ≠ s₁ := fun e => by
        rw [e, if_neg (ne_z hs₁A)] at hbw; exact hs₁.1 hbw
      rcases (hA' w).mp hw with aw | rfl
      · rw [if_neg (ne_z aw)] at hbw
        exact ⟨(lnk1' w hw).mpr (Or.inl ⟨aw, (hbw w aw (eq0.1 w aw)).1⟩),
          fun l => by
            rcases (lnk2' w hw).mp l with ⟨_, l2⟩ | ⟨_, e | e⟩
            · exact (hbw w aw (eq0.1 w aw)).2 l2
            · exact hws e
            · exact ne_z aw e⟩
      · rw [if_pos rfl] at hbw
        have hj1 : j = 1 := by
          rcases hpar with ⟨hos, rfl⟩ | ⟨_, rfl⟩
          · exact (hp₀_odd.mp ⟨p₀, hp₀A, hbw, eq3.1 p₀ hp₀A⟩ hos).elim
          · rfl
        exact ⟨(lnk1' _ hw).mpr (Or.inr ⟨hj1, Or.inr rfl⟩),
          fun l => by
            rcases (lnk2' _ hw).mp l with ⟨az, _⟩ | ⟨e, _⟩
            · exact hz az
            · exact absurd (hj1.symm.trans e) (by decide)⟩
  have hb₀' : sBot mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) b₀ := by
    rw [bot' b₀ (memA hb₀A), if_neg (ne_z hb₀A)]; exact hb₀
  have odd' : ∀ x, mem x A' →
      (sOdd mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ Odd (if x = z then p₀ else x)) := fun x hx => by
    rw [odd_b _ (repA x hx)]
    refine ⟨fun ⟨b, hb, hbb, h3⟩ => ?_, fun h => ⟨b₀, memA hb₀A, hb₀', ?_⟩⟩
    · rw [bot' b hb, bot_eq _ (repA b hb)] at hbb
      rw [r3_rep x b hx hb, hbb] at h3; exact h3
    · rw [r3_rep x b₀ hx (memA hb₀A), if_neg (ne_z hb₀A)]; exact h
  have top' : ∀ x, mem x A' →
      (sTop mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ mem x A ∧ Top x) := fun x hx => by
    simp only [sTop, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · rw [if_neg (ne_z ax)]
      by_cases es : x = s₁
      · rw [es]
        rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
        · simp [Top, sTop, hs₁A]; exact ⟨Or.inl, fun h => h.elim id fun c => (c.1 hos).elim⟩
        · simp [Top, sTop, hs₁A]; exact ⟨Or.inr, fun h => h.elim (fun c => (hns c.1).elim) id⟩
      · simp [Top, sTop, ax, es, ne_z ax]; rfl
    · rw [ex, if_pos rfl]
      rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
      · have hnp : ¬ Odd p₀ := fun h => hp₀_odd.mp h hos; simp [hz, hnp]
      · have hop : Odd p₀ := hp₀_odd.mpr hns; simp [hz, hop]
  have ins' : ∀ x, mem x A' →
      (sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔
        (mem x A ∧ InS x ∧ x ≠ s₁) ∨ (x = z ∧ ¬ Bot p₀)) := fun x hx => by
    simp only [sInS, bot' x hx, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · rw [if_neg (ne_z ax)]
      by_cases es : x = s₁
      · rw [es]
        rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
        · simp [hos, ne_z hs₁A]
        · simp [hns, ne_z hs₁A]
      · simp [InS, sInS, ax, es, ne_z ax]; rfl
    · rw [ex, if_pos rfl]
      rcases hpar with ⟨hos, rfl⟩ | ⟨hns, rfl⟩
      · have hnp : ¬ Odd p₀ := fun h => hp₀_odd.mp h hos
        have j21 : (2 : Fin 4) ≠ 1 := by decide
        simp [hz, hnp, j21]
      · have hop : Odd p₀ := hp₀_odd.mpr hns
        have j12 : (1 : Fin 4) ≠ 2 := by decide
        simp [hz, hop, j12]
  -- Uniqueness of old InS outside s₁: if x, y ∈ A \ {s₁} with r 0 x y and InS x, InS y then x = y!
  have old_ins_uniq : ∀ x y, mem x A → mem y A → r 0 x y →
      InS x → InS y → x ≠ s₁ → y ≠ s₁ → x = y := fun x y ax ay hxy ix iy nxs nys => by
    by_contra hne
    have hxs₁ : r 0 x s₁ := in_uniq2 x y s₁ s₂ ax ay hs₁A hs₂A hxy hne ix iy hs₁₂ hsne hs₁ hs₂
    rcases in_le2 s₁ x y hs₁A ax ay (eq0.2.1 x s₁ ax hs₁A hxs₁)
      (eq0.2.2 s₁ x y hs₁A ax ay (eq0.2.1 x s₁ ax hs₁A hxs₁) hxy) hs₁ ix iy with e | e | e
    · exact nxs e.symm
    · exact nys e.symm
    · exact hne e
  dsimp only [SatLambda]; refine ⟨⟨eq0', eq1', eq2', eq3', le1', le2', cr1', cr2',
    fun x y hx hy h => by
      rw [r0_rep x y hx hy] at h; rw [r3_rep x y hx hy]; exact inv3 _ _ (repA x hx) (repA y hy) h,
    fun x y w hx hy hw => by
      rw [r3_rep x y hx hy, r3_rep x w hx hw, r3_rep y w hy hw]
      exact two3 _ _ _ (repA x hx) (repA y hy) (repA w hw),
    coh1', coh2', ⟨b₀, memA hb₀A, hb₀'⟩,
    fun x y hx hy hbx hby => by
      rw [bot' x hx, bot_eq _ (repA x hx)] at hbx
      rw [bot' y hy, bot_eq _ (repA y hy)] at hby
      rw [r0_rep x y hx hy, hbx, hby]; exact eq0.1 b₀ hb₀A,
    fun x y w hx hy hw hbx hby hbw => by
      rw [bot' x hx, bot_eq _ (repA x hx)] at hbx
      rw [bot' y hy, bot_eq _ (repA y hy)] at hby
      rw [bot' w hw, bot_eq _ (repA w hw)] at hbw
      have two : ∀ a, mem a A' → (if a = z then p₀ else a) = b₀ → a = b₀ ∨ a = z := fun a _ e => by
        by_cases az : a = z; exact Or.inr az; rw [if_neg az] at e; exact Or.inl e
      rcases two x hx hbx with rfl | rfl <;> rcases two y hy hby with rfl | rfl <;>
      rcases two w hw hbw with rfl | rfl <;> simp,
    fun x y hx hy htx hty => by
      rcases (top' x hx).mp htx with ⟨ax, tx⟩; rcases (top' y hy).mp hty with ⟨ay, ty⟩
      rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)]; exact top_cl x y ax ay tx ty,
    fun x y hx hy htx h0 => by
      rcases (top' x hx).mp htx with ⟨ax, tx⟩
      rw [r0_rep x y hx hy, if_neg (ne_z ax)] at h0
      have ty : Top (if y = z then p₀ else y) := top_inv x _ ax (repA y hy) tx h0
      have ynz : y ≠ z := fun e => hp₀_ntop (by rwa [if_pos e] at ty)
      rw [if_neg ynz] at ty
      exact (top' y hy).mpr ⟨((hA' y).mp hy).resolve_right ynz, ty⟩,
    fun x hx hnb => by
      rw [bot' x hx] at hnb
      set u := if x = z then p₀ else x
      have huA : mem u A := repA x hx
      rcases in_ex u huA hnb with ⟨⟨w₁, hw₁, huw₁, hl₁⟩, ⟨w₂, hw₂, huw₂, hi₂⟩⟩
      have hxw₁ : MapsTo mem (E' 0) x w₁ := by rw [r0_rep x w₁ hx (memA hw₁), if_neg (ne_z hw₁)]; exact huw₁
      refine ⟨⟨w₁, memA hw₁, hxw₁, ?_⟩, ?_⟩
      · rw [odd' w₁ (memA hw₁), if_neg (ne_z hw₁), lnk1' w₁ (memA hw₁), lnk2' w₁ (memA hw₁)]
        exact hl₁.imp (fun ⟨a, b⟩ => ⟨a, Or.inl ⟨hw₁, b⟩⟩) (fun ⟨a, b⟩ => ⟨a, Or.inl ⟨hw₁, b⟩⟩)
      · by_cases ew : w₂ = s₁
        · refine ⟨s₂, memA hs₂A, ?_, (ins' s₂ (memA hs₂A)).mpr (Or.inl ⟨hs₂A, hs₂, hsne.symm⟩)⟩
          rw [r0_rep x s₂ hx (memA hs₂A), if_neg (ne_z hs₂A)]
          exact eq0.2.2 u s₁ s₂ huA hs₁A hs₂A (ew ▸ huw₂) hs₁₂
        · refine ⟨w₂, memA hw₂, ?_, (ins' w₂ (memA hw₂)).mpr (Or.inl ⟨hw₂, hi₂, ew⟩)⟩
          rw [r0_rep x w₂ hx (memA hw₂), if_neg (ne_z hw₂)]; exact huw₂,
    fun x y w hx hy hw hxy hxw ix iy iw => by
      rcases (ins' x hx).mp ix with ⟨ax, ix, nxs⟩ | ⟨ex, _⟩ <;>
      rcases (ins' y hy).mp iy with ⟨ay, iy, nys⟩ | ⟨ey, _⟩ <;>
      rcases (ins' w hw).mp iw with ⟨aw, iw, nws⟩ | ⟨ew, _⟩
      · rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at hxy
        exact Or.inl (old_ins_uniq x y ax ay hxy ix iy nxs nys)
      · rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at hxy
        exact Or.inl (old_ins_uniq x y ax ay hxy ix iy nxs nys)
      · rw [r0_rep x w hx hw, if_neg (ne_z ax), if_neg (ne_z aw)] at hxw
        exact Or.inr (Or.inl (old_ins_uniq x w ax aw hxw ix iw nxs nws))
      · exact Or.inr (Or.inr (ey.trans ew.symm))
      · rw [r0_rep x y hx hy, if_pos ex, if_neg (ne_z ay)] at hxy
        rw [r0_rep x w hx hw, if_pos ex, if_neg (ne_z aw)] at hxw
        exact Or.inr (Or.inr (old_ins_uniq y w ay aw
          (eq0.2.2 y p₀ w ay hp₀A aw (eq0.2.1 p₀ y hp₀A ay hxy) hxw) iy iw nys nws))
      · exact Or.inr (Or.inl (ex.trans ew.symm))
      · exact Or.inl (ex.trans ey.symm)
      · exact Or.inl (ex.trans ey.symm),
    fun x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hrx hnx ix₁ ix₂ hry hny iy₁ iy₂ => by
      have to_p : ∀ a b, mem a A' → mem b A' → MapsTo mem (E' 0) a b → a ≠ b →
          sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) a →
          sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) b → MapsTo mem (E' 0) a z := fun a b ha hb hab hne ia ib => by
        rcases (ins' a ha).mp ia with ⟨aa, ia, nas⟩ | ⟨rfl, _⟩ <;>
        rcases (ins' b hb).mp ib with ⟨ab, ib, nbs⟩ | ⟨rfl, _⟩
        · rw [r0_rep a b ha hb, if_neg (ne_z aa), if_neg (ne_z ab)] at hab
          exact (hne (old_ins_uniq a b aa ab hab ia ib nas nbs)).elim
        · exact hab
        · exact eq0'.1 _ ha
        · exact (hne rfl).elim
      exact eq0'.2.2 x₁ z y₁ hx₁ hz' hy₁ (to_p x₁ x₂ hx₁ hx₂ hrx hnx ix₁ ix₂)
        (eq0'.2.1 y₁ z hy₁ hz' (to_p y₁ y₂ hy₁ hy₂ hry hny iy₁ iy₂))⟩,
    ⟨t₀, memA ht₀A, (top' t₀ (memA ht₀A)).mpr ⟨ht₀A, ht₀⟩⟩,
    fun ⟨x₁, x₂, hx₁, hx₂, hrx, hnx, ix₁, ix₂⟩ b₁ b₂ hb₁ hb₂ h₁ h₂ => by
      have hnbp : ¬ Bot p₀ := by
        rcases (ins' x₁ hx₁).mp ix₁ with ⟨a1, i1, n1⟩ | ⟨_, h⟩
        · rcases (ins' x₂ hx₂).mp ix₂ with ⟨a2, i2, n2⟩ | ⟨_, h⟩
          · rw [r0_rep x₁ x₂ hx₁ hx₂, if_neg (ne_z a1), if_neg (ne_z a2)] at hrx
            exact (hnx (old_ins_uniq x₁ x₂ a1 a2 hrx i1 i2 n1 n2)).elim
          · exact h
        · exact h
      have b_eq : ∀ b, mem b A' → sBot mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) b → b = b₀ := fun b hb h => by
        rw [bot' b hb] at h
        have bnz : b ≠ z := fun e => hnbp (by rwa [if_pos e] at h)
        rw [if_neg bnz] at h
        exact (bot_eq b (((hA' b).mp hb).resolve_right bnz)).mp h
      exact (b_eq b₁ hb₁ h₁).trans (b_eq b₂ hb₂ h₂).symm⟩

-- Case 2: No jump-2 class, and Bot has 2 distinct elements b₀ ≠ b₁.
-- Prepend a new singleton Bot class {z}, swap E₁ ↔ E₂, and link (z, b₀) in new E₁!
set_option maxHeartbeats 800000 in
private theorem lambdaGood_step_bot2 {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {A A' z : V} (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (hz : ¬ mem z A)
    {E : Fin 4 → V} (hS : SatLambda mem A E)
    {t₀ : V} (ht₀A : mem t₀ A)
    (ht₀ : sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) t₀)
    (hNoJ2 : ∀ x₁ x₂, mem x₁ A → mem x₂ A → MapsTo mem (E 0) x₁ x₂ →
      sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₁ →
      sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₂ →
      x₁ = x₂)
    {b₀ b₁ : V} (hb₀A : mem b₀ A) (hb₁A : mem b₁ A) (hbne : b₀ ≠ b₁)
    (hb₀ : sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₀)
    (hb₁ : sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁) :
    ∃ u', LambdaGood mem A' u' := by
  classical
  let r (k : Fin 4) := MapsTo mem (E k)
  let Bot := sBot mem A (r 0) (r 1) (r 2)
  let Odd := sOdd mem A (r 0) (r 1) (r 2) (r 3)
  let Top := sTop mem A (r 0) (r 1) (r 2) (r 3)
  let InS := sInS mem A (r 0) (r 1) (r 2) (r 3)
  rcases hS with ⟨eq0, eq1, eq2, eq3, le1, le2, cr1, cr2, inv3, two3, coh1, coh2,
    _, bot_cl, bot_le2, top_cl, top_inv, in_ex, _, _⟩
  have odd_b : ∀ x, mem x A → (Odd x ↔ r 3 x b₀) := fun x hx =>
    ⟨fun ⟨b, hb, hbb, h3⟩ => eq3.2.2 x b b₀ hx hb hb₀A h3 (inv3 b b₀ hb hb₀A (bot_cl b b₀ hb hb₀A hbb hb₀)),
     fun h => ⟨b₀, hb₀A, hb₀, h⟩⟩
  let R : Fin 4 → V → V → Prop
    | ⟨0, _⟩, x, y => (mem x A ∧ mem y A ∧ r 0 x y) ∨ (x = z ∧ y = z)
    | ⟨1, _⟩, x, y => (mem x A ∧ mem y A ∧ r 2 x y) ∨ (x = b₀ ∧ y = z) ∨
        (x = z ∧ y = b₀) ∨ (x = z ∧ y = z)
    | ⟨2, _⟩, x, y => (mem x A ∧ mem y A ∧ r 1 x y) ∨ (x = z ∧ y = z)
    | ⟨3, _⟩, x, y => (mem x A ∧ r 3 x b₀) ↔ (mem y A ∧ r 3 y b₀)
  refine packLambdaGood hZF A' R (fun ⟨k, hk⟩ =>
    match k, hk with
    | 0, _ => isDefExtIso A z (E 0)
    | 1, _ => isDefExtPair A z b₀ (E 2)
    | 2, _ => isDefExtIso A z (E 1)
    | 3, _ => isDef_iff
        (isDef_and (isDef_mem_const 1 A) (isDef_withC (E 3) (isDef_withC b₀ (isDef_mapsTo 1 3 0))))
        (isDef_and (isDef_mem_const 0 A) (isDef_withC (E 3) (isDef_withC b₀ (isDef_mapsTo 1 2 0)))))
    fun E' hE' => ?_
  have hz' : mem z A' := (hA' z).mpr (Or.inr rfl)
  have memA : ∀ {x}, mem x A → mem x A' := fun h => (hA' _).mpr (Or.inl h)
  have ne_z : ∀ {x}, mem x A → x ≠ z := fun h e => hz (e ▸ h)
  rcases extIso_eqRel hA' eq0 (hE' 0) with ⟨eq0', _, _⟩
  rcases extPair_eqRel hA' hz hb₀A (hb₀ b₀ hb₀A (eq0.1 b₀ hb₀A)).2 eq2 le2 (hE' 1) with ⟨eq1', le1', lnk1'⟩
  rcases extIso_eqRel hA' eq1 (hE' 2) with ⟨eq2', le2'_, lnk2'⟩
  have r3_old : ∀ x y, mem x A → mem y A → (r 3 x y ↔ (r 3 x b₀ ↔ r 3 y b₀)) := fun x y ax ay =>
    ⟨fun h => ⟨fun a => eq3.2.2 y x b₀ ay ax hb₀A (eq3.2.1 x y ax ay h) a,
               fun a => eq3.2.2 x y b₀ ax ay hb₀A h a⟩,
     fun h => by
       by_cases hx : r 3 x b₀
       · exact eq3.2.2 x b₀ y ax hb₀A ay hx (eq3.2.1 y b₀ ay hb₀A (h.mp hx))
       · exact (two3 x y b₀ ax ay hb₀A).elim id fun c => c.elim (fun a => (hx a).elim)
           (fun a => (hx (h.mpr a)).elim)⟩
  have eq3' : IsEqRelOn mem A' (E' 3) :=
    ⟨fun x hx => (hE' 3 x x).mpr ⟨hx, hx, Iff.rfl⟩,
     fun x y hx hy h => (hE' 3 y x).mpr ⟨hy, hx, ((hE' 3 x y).mp h).2.2.symm⟩,
     fun x y w hx _ hw h₁ h₂ => (hE' 3 x w).mpr ⟨hx, hw, ((hE' 3 x y).mp h₁).2.2.trans ((hE' 3 y w).mp h₂).2.2⟩⟩
  have bot' : ∀ x, mem x A' → (sBot mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) x ↔ x = z) := fun x hx => by
    refine ⟨fun h => ?_, fun e => ?_⟩
    · rcases (hA' x).mp hx with ax | rfl
      · exfalso
        by_cases hbx : Bot x
        · exact (h x hx (eq0'.1 x hx)).2 ((lnk2' x hx).mpr ⟨ax, (hbx x ax (eq0.1 x ax)).1⟩)
        · rcases in_ex x ax hbx with ⟨⟨w₁, hw₁, hxw₁, ⟨_, l1⟩ | ⟨ho₁, _⟩⟩, ⟨w₂, hw₂, hxw₂, hi₂⟩⟩
          · have h0' : MapsTo mem (E' 0) x w₁ := (hE' 0 x w₁).mpr ⟨hx, memA hw₁, Or.inl ⟨ax, hw₁, hxw₁⟩⟩
            exact (h w₁ (memA hw₁) h0').2 ((lnk2' w₁ (memA hw₁)).mpr ⟨hw₁, l1⟩)
          · have h0' : MapsTo mem (E' 0) x w₂ := (hE' 0 x w₂).mpr ⟨hx, memA hw₂, Or.inl ⟨ax, hw₂, hxw₂⟩⟩
            have ho₂ : Odd w₂ := by
              rw [odd_b w₂ hw₂]; have ho₁' := (odd_b w₁ hw₁).mp ho₁
              exact eq3.2.2 w₂ x b₀ hw₂ ax hb₀A (eq3.2.1 x w₂ ax hw₂ (inv3 x w₂ ax hw₂ hxw₂))
                (eq3.2.2 x w₁ b₀ ax hw₁ hb₀A (inv3 x w₁ ax hw₁ hxw₁) ho₁')
            have hnl₂ : ¬ sLnk mem A (r 2) w₂ := hi₂.2.elim (fun c => (c.1 ho₂).elim) And.right
            rcases (lnk1' w₂ (memA hw₂)).mp (h w₂ (memA hw₂) h0').1 with ⟨_, l⟩ | e | e
            · exact hnl₂ l
            · exact hi₂.1 (e ▸ hb₀)
            · exact ne_z hw₂ e
      · rfl
    · intro y hy hzy; rw [e] at hzy
      have ey : y = z := by
        rcases ((hE' 0 z y).mp hzy).2.2 with ⟨az, _⟩ | ⟨_, e'⟩; exact (hz az).elim; exact e'
      rw [ey]
      exact ⟨(lnk1' z hz').mpr (Or.inr (Or.inr rfl)), fun l => hz ((lnk2' z hz').mp l).1⟩
  have odd' : ∀ x, mem x A' →
      (sOdd mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ (x = z ∨ (mem x A ∧ ¬ Odd x))) := fun x hx => by
    refine ⟨fun ⟨b, hb, hbb, h3⟩ => ?_, fun h => ⟨z, hz', (bot' z hz').mpr rfl, ?_⟩⟩
    · rw [(bot' b hb).mp hbb] at h3
      have hn : ¬ (mem x A ∧ r 3 x b₀) := fun c => hz (((hE' 3 x z).mp h3).2.2.mp c).1
      exact ((hA' x).mp hx).elim (fun ax => Or.inr ⟨ax, fun ho => hn ⟨ax, (odd_b x ax).mp ho⟩⟩) Or.inl
    · refine (hE' 3 x z).mpr ⟨hx, hz', ⟨fun ⟨ax, hr⟩ => False.elim ?_, fun ⟨az, _⟩ => (hz az).elim⟩⟩
      rcases h with ex | ⟨_, hno⟩; exact (ne_z ax ex).elim; exact hno ((odd_b x ax).mpr hr)
  have top' : ∀ x, mem x A' →
      (sTop mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ mem x A ∧ Top x) := fun x hx => by
    simp only [sTop, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · by_cases eb : x = b₀
      · rw [eb]
        have ho : Odd b₀ := (odd_b b₀ hb₀A).mpr (eq3.1 b₀ hb₀A)
        have hl : sLnk mem A (r 1) b₀ := (hb₀ b₀ hb₀A (eq0.1 b₀ hb₀A)).1
        simp [Top, sTop, hb₀A, ne_z hb₀A, ho, hl]; exact ⟨fun h => (h hl).elim, fun h => (h.1 ho).elim⟩
      · simp only [Top, sTop, ax, ne_z ax, eb, false_or, or_false, true_and, r]; tauto
    · rw [ex]; simp [hz]
  have ins' : ∀ x, mem x A' →
      (sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔
        (mem x A ∧ InS x) ∨ (mem x A ∧ Bot x ∧ x ≠ b₀)) := fun x hx => by
    simp only [sInS, bot' x hx, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · by_cases hbx : Bot x
      · have ho : Odd x := (odd_b x ax).mpr (inv3 x b₀ ax hb₀A (bot_cl x b₀ ax hb₀A hbx hb₀))
        have hnl2 : ¬ sLnk mem A (r 2) x := (hbx x ax (eq0.1 x ax)).2
        have hni : ¬ InS x := fun c => c.1 hbx
        by_cases eb : x = b₀
        · simp [eb, hb₀A, ne_z hb₀A, eb ▸ ho, eb ▸ hni]
        · simp [ax, ne_z ax, hbx, ho, hni, eb]; exact hnl2
      · have neb : x ≠ b₀ := fun e => hbx (e ▸ hb₀)
        simp only [InS, sInS, ax, ne_z ax, hbx, neb, false_or, or_false, true_and, not_false_eq_true, false_and, r]
        tauto
    · rw [ex]; simp [hz]
  have ins'_uniq : ∀ x y, mem x A' → mem y A' → MapsTo mem (E' 0) x y →
      sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x →
      sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) y → x = y := fun x y hx hy h0 ix iy => by
    have h0a : ∀ {a b}, mem a A → mem b A → MapsTo mem (E' 0) a b → r 0 a b := fun ha _ h =>
      (((hE' 0 _ _).mp h).2.2.resolve_right fun c => ne_z ha c.1).2.2
    rcases (ins' x hx).mp ix with ⟨ax, ix⟩ | ⟨ax, bx, nxb⟩ <;>
    rcases (ins' y hy).mp iy with ⟨ay, iy⟩ | ⟨ay, by_, nyb⟩
    · exact hNoJ2 x y ax ay (h0a ax ay h0) ix iy
    · exact (ix.1 fun w hw hxw => by_ w hw (eq0.2.2 y x w ay ax hw
        (eq0.2.1 x y ax ay (h0a ax ay h0)) hxw)).elim
    · exact (iy.1 fun w hw hyw => bx w hw (eq0.2.2 x y w ax ay hw (h0a ax ay h0) hyw)).elim
    · rcases bot_le2 b₀ x y hb₀A ax ay hb₀ bx by_ with e | e | e
      · exact (nxb e.symm).elim
      · exact (nyb e.symm).elim
      · exact e
  dsimp only [SatLambda]; refine ⟨⟨eq0', eq1', eq2', eq3', le1', le2'_ le1,
    fun x y _ _ hne h1 h3 => by
      have e3 := ((hE' 3 x y).mp h3).2.2
      rcases ((hE' 1 x y).mp h1).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact cr2 x y ax ay hne hr ((r3_old x y ax ay).mpr ⟨fun a => (e3.mp ⟨ax, a⟩).2, fun a => (e3.mpr ⟨ay, a⟩).2⟩)
      · rw [e1, e2] at e3; exact hz (e3.mp ⟨hb₀A, eq3.1 b₀ hb₀A⟩).1
      · rw [e1, e2] at e3; exact hz (e3.mpr ⟨hb₀A, eq3.1 b₀ hb₀A⟩).1
      · exact hne (e1.trans e2.symm),
    fun x y _ _ hne h2 h3 => by
      have e3 := ((hE' 3 x y).mp h3).2.2
      rcases ((hE' 2 x y).mp h2).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · exact cr1 x y ax ay hne hr ((r3_old x y ax ay).mpr ⟨fun a => (e3.mp ⟨ax, a⟩).2, fun a => (e3.mpr ⟨ay, a⟩).2⟩)
      · exact hne (e1.trans e2.symm),
    fun x y hx hy h0 => (hE' 3 x y).mpr ⟨hx, hy, by
      rcases ((hE' 0 x y).mp h0).2.2 with ⟨ax, ay, hr⟩ | ⟨ex, ey⟩
      · exact ⟨fun ⟨_, a⟩ => ⟨ay, (r3_old x y ax ay).mp (inv3 x y ax ay hr) |>.mp a⟩,
               fun ⟨_, a⟩ => ⟨ax, (r3_old x y ax ay).mp (inv3 x y ax ay hr) |>.mpr a⟩⟩
      · rw [ex, ey]⟩,
    fun x y w hx hy hw => by simp only [hE' 3, R, hx, hy, hw, true_and]; tauto,
    fun x x' y y' _ _ hy hy' h0 hne h1 hne' h1' => (hE' 0 y y').mpr ⟨hy, hy', by
      rcases ((hE' 1 x y).mp h1).2.2 with ⟨ax, ay, hr⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨e1, e2⟩
      · rcases ((hE' 1 x' y').mp h1').2.2 with ⟨ax', ay', hr'⟩ | ⟨ex', _⟩ | ⟨ex', _⟩ | ⟨e1, e2⟩
        · have r0x := (((hE' 0 x x').mp h0).2.2.resolve_right fun c => ne_z ax c.1).2.2
          exact Or.inl ⟨ay, ay', coh2 x x' y y' ax ax' ay ay' r0x hne hr hne' hr'⟩
        · rw [ex'] at h0
          have r0x := (((hE' 0 x b₀).mp h0).2.2.resolve_right fun c => ne_z ax c.1).2.2
          exact ((hb₀ x ax (eq0.2.1 x b₀ ax hb₀A r0x)).2 ⟨y, ay, hne.symm, hr⟩).elim
        · rw [ex'] at h0; exact (hz (((hE' 0 x z).mp h0).2.2.resolve_right fun c => ne_z ax c.1).2.1).elim
        · exact (hne' (e1.trans e2.symm)).elim
      · rw [ex] at h0
        rcases ((hE' 1 x' y').mp h1').2.2 with ⟨ax', ay', hr'⟩ | ⟨_, ey'⟩ | ⟨ex', _⟩ | ⟨e1, e2⟩
        · have r0x := (((hE' 0 b₀ x').mp h0).2.2.resolve_right fun c => ne_z hb₀A c.1).2.2
          exact ((hb₀ x' ax' r0x).2 ⟨y', ay', hne'.symm, hr'⟩).elim
        · exact Or.inr ⟨ey, ey'⟩
        · rw [ex'] at h0; exact (hz (((hE' 0 b₀ z).mp h0).2.2.resolve_right fun c => ne_z hb₀A c.1).2.1).elim
        · exact (hne' (e1.trans e2.symm)).elim
      · rw [ex] at h0
        have ex' : x' = z := (((hE' 0 z x').mp h0).2.2.resolve_left fun c => hz c.1).2
        rw [ex'] at h1' hne'
        rcases ((hE' 1 z y').mp h1').2.2 with ⟨az, _⟩ | ⟨ez, _⟩ | ⟨_, ey'⟩ | ⟨_, ey'⟩
        · exact (hz az).elim
        · exact (ne_z hb₀A ez.symm).elim
        · rw [ey, ey']; exact Or.inl ⟨hb₀A, hb₀A, eq0.1 b₀ hb₀A⟩
        · exact (hne' ey'.symm).elim
      · exact (hne (e1.trans e2.symm)).elim⟩,
    fun x x' y y' _ _ hy hy' h0 hne h2 hne' h2' => (hE' 0 y y').mpr ⟨hy, hy', by
      rcases ((hE' 2 x y).mp h2).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rcases ((hE' 2 x' y').mp h2').2.2 with ⟨ax', ay', hr'⟩ | ⟨e1, e2⟩
        · have r0x := (((hE' 0 x x').mp h0).2.2.resolve_right fun c => ne_z ax c.1).2.2
          exact Or.inl ⟨ay, ay', coh1 x x' y y' ax ax' ay ay' r0x hne hr hne' hr'⟩
        · exact (hne' (e1.trans e2.symm)).elim
      · exact (hne (e1.trans e2.symm)).elim⟩,
    ⟨z, hz', (bot' z hz').mpr rfl⟩,
    fun x y hx hy bx by_ => by rw [(bot' x hx).mp bx, (bot' y hy).mp by_]; exact eq0'.1 z hz',
    fun x y _ hx hy _ bx by_ _ => Or.inl (((bot' x hx).mp bx).trans ((bot' y hy).mp by_).symm),
    fun x y hx hy tx ty => by
      rcases (top' x hx).mp tx with ⟨ax, tx⟩; rcases (top' y hy).mp ty with ⟨ay, ty⟩
      exact (hE' 0 x y).mpr ⟨hx, hy, Or.inl ⟨ax, ay, top_cl x y ax ay tx ty⟩⟩,
    fun x y hx hy tx h0 => by
      rcases (top' x hx).mp tx with ⟨ax, tx⟩
      rcases ((hE' 0 x y).mp h0).2.2 with ⟨_, ay, hr⟩ | ⟨ex, _⟩
      · exact (top' y hy).mpr ⟨ay, top_inv x y ax ay tx hr⟩
      · exact (ne_z ax ex).elim,
    fun x hx hnb => by
      have ax : mem x A := ((hA' x).mp hx).resolve_right fun e => hnb ((bot' x hx).mpr e)
      by_cases hbx : Bot x
      · refine ⟨⟨b₀, memA hb₀A, (hE' 0 x b₀).mpr ⟨hx, memA hb₀A, Or.inl ⟨ax, hb₀A, bot_cl x b₀ ax hb₀A hbx hb₀⟩⟩,
            Or.inl ⟨?_, (lnk1' b₀ (memA hb₀A)).mpr (Or.inr (Or.inl rfl))⟩⟩,
          ⟨b₁, memA hb₁A, (hE' 0 x b₁).mpr ⟨hx, memA hb₁A, Or.inl ⟨ax, hb₁A, bot_cl x b₁ ax hb₁A hbx hb₁⟩⟩,
            (ins' b₁ (memA hb₁A)).mpr (Or.inr ⟨hb₁A, hb₁, hbne.symm⟩)⟩⟩
        rw [odd' b₀ (memA hb₀A)]; rintro (e | ⟨_, hno⟩)
        · exact ne_z hb₀A e
        · exact hno ((odd_b b₀ hb₀A).mpr (eq3.1 b₀ hb₀A))
      · rcases in_ex x ax hbx with ⟨⟨w₁, hw₁, hxw₁, ⟨hno, l1⟩ | ⟨ho, l2⟩⟩, ⟨w₂, hw₂, hxw₂, hi₂⟩⟩
        · exact ⟨⟨w₁, memA hw₁, (hE' 0 x w₁).mpr ⟨hx, memA hw₁, Or.inl ⟨ax, hw₁, hxw₁⟩⟩,
              Or.inr ⟨(odd' w₁ (memA hw₁)).mpr (Or.inr ⟨hw₁, hno⟩), (lnk2' w₁ (memA hw₁)).mpr ⟨hw₁, l1⟩⟩⟩,
            ⟨w₂, memA hw₂, (hE' 0 x w₂).mpr ⟨hx, memA hw₂, Or.inl ⟨ax, hw₂, hxw₂⟩⟩,
              (ins' w₂ (memA hw₂)).mpr (Or.inl ⟨hw₂, hi₂⟩)⟩⟩
        · refine ⟨⟨w₁, memA hw₁, (hE' 0 x w₁).mpr ⟨hx, memA hw₁, Or.inl ⟨ax, hw₁, hxw₁⟩⟩,
              Or.inl ⟨?_, (lnk1' w₁ (memA hw₁)).mpr (Or.inl ⟨hw₁, l2⟩)⟩⟩,
            ⟨w₂, memA hw₂, (hE' 0 x w₂).mpr ⟨hx, memA hw₂, Or.inl ⟨ax, hw₂, hxw₂⟩⟩,
              (ins' w₂ (memA hw₂)).mpr (Or.inl ⟨hw₂, hi₂⟩)⟩⟩
          rw [odd' w₁ (memA hw₁)]; rintro (e | ⟨_, hno⟩); exact ne_z hw₁ e; exact hno ho,
    fun x y _ hx hy _ hxy _ ix iy _ => Or.inl (ins'_uniq x y hx hy hxy ix iy),
    fun x₁ x₂ _ _ hx₁ hx₂ _ _ hrx hnx ix₁ ix₂ _ _ _ _ =>
      (hnx (ins'_uniq x₁ x₂ hx₁ hx₂ hrx ix₁ ix₂)).elim⟩,
    ⟨t₀, memA ht₀A, (top' t₀ (memA ht₀A)).mpr ⟨ht₀A, ht₀⟩⟩,
    fun _ b₁' b₂' hb₁' hb₂' h₁ h₂ => ((bot' b₁' hb₁').mp h₁).trans ((bot' b₂' hb₂').mp h₂).symm⟩

-- Case 3: No jump-2 class, and Bot is a singleton. Add z (isolated in E₁, E₂) directly into Top!
set_option maxHeartbeats 800000 in
private theorem lambdaGood_step_bot1 {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {A A' z : V} (hA' : ∀ x, mem x A' ↔ mem x A ∨ x = z) (hz : ¬ mem z A)
    {E : Fin 4 → V} (hS : SatLambda mem A E)
    {t₀ : V} (ht₀A : mem t₀ A)
    (ht₀ : sTop mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) t₀)
    (hNoJ2 : ∀ x₁ x₂, mem x₁ A → mem x₂ A → MapsTo mem (E 0) x₁ x₂ →
      sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₁ →
      sInS mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₂ →
      x₁ = x₂)
    (hBot1 : ∀ b₁ b₂, mem b₁ A → mem b₂ A →
      sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁ →
      sBot mem A (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₂ → b₁ = b₂) :
    ∃ u', LambdaGood mem A' u' := by
  classical
  let r (k : Fin 4) := MapsTo mem (E k)
  let Bot := sBot mem A (r 0) (r 1) (r 2)
  let Odd := sOdd mem A (r 0) (r 1) (r 2) (r 3)
  let Top := sTop mem A (r 0) (r 1) (r 2) (r 3)
  let InS := sInS mem A (r 0) (r 1) (r 2) (r 3)
  rcases hS with ⟨eq0, eq1, eq2, eq3, le1, le2, cr1, cr2, inv3, two3, coh1, coh2,
    ⟨b₀, hb₀A, hb₀⟩, bot_cl, _, top_cl, top_inv, in_ex, _, _⟩
  have hnt₀b : ¬ Bot t₀ := fun hb => by
    have ho : Odd t₀ := ⟨t₀, ht₀A, hb, eq3.1 t₀ ht₀A⟩
    have hl : sLnk mem A (r 1) t₀ := (hb t₀ ht₀A (eq0.1 t₀ ht₀A)).1
    exact ht₀.elim (fun c => c.2 hl) (fun c => c.1 ho)
  let R : Fin 4 → V → V → Prop
    | ⟨0, _⟩, x, y => (mem x A ∧ mem y A ∧ r 0 x y) ∨ (x = z ∧ mem y A ∧ r 0 t₀ y) ∨
        (mem x A ∧ y = z ∧ r 0 t₀ x) ∨ (x = z ∧ y = z)
    | ⟨1, _⟩, x, y => (mem x A ∧ mem y A ∧ r 1 x y) ∨ (x = z ∧ y = z)
    | ⟨2, _⟩, x, y => (mem x A ∧ mem y A ∧ r 2 x y) ∨ (x = z ∧ y = z)
    | ⟨3, _⟩, x, y => (mem x A ∧ mem y A ∧ r 3 x y) ∨ (x = z ∧ mem y A ∧ r 3 t₀ y) ∨
        (mem x A ∧ y = z ∧ r 3 t₀ x) ∨ (x = z ∧ y = z)
  refine packLambdaGood hZF A' R (fun ⟨k, hk⟩ =>
    match k, hk with
    | 0, _ => isDefExtMerge A z t₀ (E 0)
    | 1, _ => isDefExtIso A z (E 1)
    | 2, _ => isDefExtIso A z (E 2)
    | 3, _ => isDefExtMerge A z t₀ (E 3)) fun E' hE' => ?_
  have hz' : mem z A' := (hA' z).mpr (Or.inr rfl)
  have memA : ∀ {x}, mem x A → mem x A' := fun h => (hA' _).mpr (Or.inl h)
  have ne_z : ∀ {x}, mem x A → x ≠ z := fun h e => hz (e ▸ h)
  rcases extMerge_eqRel hA' hz ht₀A eq0 (hE' 0) with ⟨eq0', r0_rep⟩
  rcases extMerge_eqRel hA' hz ht₀A eq3 (hE' 3) with ⟨eq3', r3_rep⟩
  rcases extIso_eqRel hA' eq1 (hE' 1) with ⟨eq1', le1', lnk1'⟩
  rcases extIso_eqRel hA' eq2 (hE' 2) with ⟨eq2', le2', lnk2'⟩
  have repA : ∀ x, mem x A' → mem (if x = z then t₀ else x) A := fun x hx => by
    by_cases e : x = z; rw [if_pos e]; exact ht₀A; rw [if_neg e]; exact ((hA' x).mp hx).resolve_right e
  have bot' : ∀ x, mem x A' → (sBot mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) x ↔ mem x A ∧ Bot x) := fun x hx => by
    refine ⟨fun h => ?_, fun ⟨ax, bx⟩ w hw hxw => ?_⟩
    · rcases (hA' x).mp hx with ax | rfl
      · refine ⟨ax, fun w hw hxw => ?_⟩
        have h0' : MapsTo mem (E' 0) x w := by rw [r0_rep x w hx (memA hw), if_neg (ne_z ax), if_neg (ne_z hw)]; exact hxw
        exact ⟨((lnk1' w (memA hw)).mp (h w (memA hw) h0').1).2,
               fun l2 => (h w (memA hw) h0').2 ((lnk2' w (memA hw)).mpr ⟨hw, l2⟩)⟩
      · exact (hz ((lnk1' _ hx).mp (h _ hx (eq0'.1 _ hx)).1).1).elim
    · rw [r0_rep x w hx hw, if_neg (ne_z ax)] at hxw
      have wnz : w ≠ z := fun e => hnt₀b fun u hu htu =>
        bx u hu (eq0.2.2 x t₀ u ax ht₀A hu (by rwa [if_pos e] at hxw) htu)
      have aw : mem w A := ((hA' w).mp hw).resolve_right wnz
      rw [if_neg wnz] at hxw
      exact ⟨(lnk1' w hw).mpr ⟨aw, (bx w aw hxw).1⟩, fun l => (bx w aw hxw).2 ((lnk2' w hw).mp l).2⟩
  have odd' : ∀ x, mem x A' →
      (sOdd mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ Odd (if x = z then t₀ else x)) := fun x hx =>
    ⟨fun ⟨b, hb, hbb, h3⟩ => by
      rcases (bot' b hb).mp hbb with ⟨ab, bb⟩
      rw [r3_rep x b hx hb, if_neg (ne_z ab)] at h3; exact ⟨b, ab, bb, h3⟩,
     fun ⟨b, ab, bb, h3⟩ => ⟨b, memA ab, (bot' b (memA ab)).mpr ⟨ab, bb⟩, by
      rw [r3_rep x b hx (memA ab), if_neg (ne_z ab)]; exact h3⟩⟩
  have top' : ∀ x, mem x A' →
      (sTop mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ Top (if x = z then t₀ else x)) := fun x hx => by
    simp only [sTop, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · rw [if_neg (ne_z ax)]; simp only [Top, sTop, ax, true_and]; rfl
    · rw [ex, if_pos rfl]; simp only [hz, false_and, not_false_eq_true, and_true]; exact ⟨fun _ => ht₀, fun _ => Classical.em _⟩
  have ins' : ∀ x, mem x A' →
      (sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) x ↔ (mem x A ∧ InS x) ∨ x = z) := fun x hx => by
    simp only [sInS, bot' x hx, odd' x hx, lnk1' x hx, lnk2' x hx]
    rcases (hA' x).mp hx with ax | ex
    · rw [if_neg (ne_z ax)]; simp only [InS, sInS, ax, ne_z ax, true_and, or_false]; rfl
    · rw [ex, if_pos rfl]; simp only [hz, false_and, not_false_eq_true, and_true, true_and, or_true, iff_true]; exact (Classical.em _).symm
  dsimp only [SatLambda]; refine ⟨⟨eq0', eq1', eq2', eq3', le1' le1, le2' le2,
    fun x y hx hy hne h1 h3 => by
      rcases ((hE' 1 x y).mp h1).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rw [r3_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at h3; exact cr1 x y ax ay hne hr h3
      · exact hne (e1.trans e2.symm),
    fun x y hx hy hne h2 h3 => by
      rcases ((hE' 2 x y).mp h2).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rw [r3_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at h3; exact cr2 x y ax ay hne hr h3
      · exact hne (e1.trans e2.symm),
    fun x y hx hy h0 => by
      rw [r0_rep x y hx hy] at h0; rw [r3_rep x y hx hy]; exact inv3 _ _ (repA x hx) (repA y hy) h0,
    fun x y w hx hy hw => by
      rw [r3_rep x y hx hy, r3_rep x w hx hw, r3_rep y w hy hw]
      exact two3 _ _ _ (repA x hx) (repA y hy) (repA w hw),
    fun x x' y y' hx hx' hy hy' h0 hne h1 hne' h1' => by
      rcases ((hE' 1 x y).mp h1).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rcases ((hE' 1 x' y').mp h1').2.2 with ⟨ax', ay', hr'⟩ | ⟨e1, e2⟩
        · rw [r0_rep x x' hx hx', if_neg (ne_z ax), if_neg (ne_z ax')] at h0
          rw [r0_rep y y' hy hy', if_neg (ne_z ay), if_neg (ne_z ay')]
          exact coh1 x x' y y' ax ax' ay ay' h0 hne hr hne' hr'
        · exact (hne' (e1.trans e2.symm)).elim
      · exact (hne (e1.trans e2.symm)).elim,
    fun x x' y y' hx hx' hy hy' h0 hne h2 hne' h2' => by
      rcases ((hE' 2 x y).mp h2).2.2 with ⟨ax, ay, hr⟩ | ⟨e1, e2⟩
      · rcases ((hE' 2 x' y').mp h2').2.2 with ⟨ax', ay', hr'⟩ | ⟨e1, e2⟩
        · rw [r0_rep x x' hx hx', if_neg (ne_z ax), if_neg (ne_z ax')] at h0
          rw [r0_rep y y' hy hy', if_neg (ne_z ay), if_neg (ne_z ay')]
          exact coh2 x x' y y' ax ax' ay ay' h0 hne hr hne' hr'
        · exact (hne' (e1.trans e2.symm)).elim
      · exact (hne (e1.trans e2.symm)).elim,
    ⟨b₀, memA hb₀A, (bot' b₀ (memA hb₀A)).mpr ⟨hb₀A, hb₀⟩⟩,
    fun x y hx hy bx by_ => by
      rcases (bot' x hx).mp bx with ⟨ax, bx⟩; rcases (bot' y hy).mp by_ with ⟨ay, by_⟩
      rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)]; exact bot_cl x y ax ay bx by_,
    fun x y _ hx hy _ bx by_ _ => by
      rcases (bot' x hx).mp bx with ⟨ax, bx⟩; rcases (bot' y hy).mp by_ with ⟨ay, by_⟩
      exact Or.inl (hBot1 x y ax ay bx by_),
    fun x y hx hy tx ty => by
      rw [top' x hx] at tx; rw [top' y hy] at ty; rw [r0_rep x y hx hy]
      exact top_cl _ _ (repA x hx) (repA y hy) tx ty,
    fun x y hx hy tx h0 => by
      rw [top' x hx] at tx; rw [top' y hy]; rw [r0_rep x y hx hy] at h0
      exact top_inv _ _ (repA x hx) (repA y hy) tx h0,
    fun x hx hnb => by
      set u := if x = z then t₀ else x
      have huA : mem u A := repA x hx
      have hnbu : ¬ Bot u := by
        by_cases e : x = z
        · simp only [u, if_pos e]; exact hnt₀b
        · simp only [u, if_neg e]; exact fun b => hnb ((bot' x hx).mpr ⟨((hA' x).mp hx).resolve_right e, b⟩)
      rcases in_ex u huA hnbu with ⟨⟨w₁, hw₁, huw₁, hl₁⟩, ⟨w₂, hw₂, huw₂, hi₂⟩⟩
      exact ⟨⟨w₁, memA hw₁, by rw [r0_rep x w₁ hx (memA hw₁), if_neg (ne_z hw₁)]; exact huw₁, by
          rw [odd' w₁ (memA hw₁), if_neg (ne_z hw₁), lnk1' w₁ (memA hw₁), lnk2' w₁ (memA hw₁)]
          exact hl₁.imp (fun ⟨a, b⟩ => ⟨a, hw₁, b⟩) (fun ⟨a, b⟩ => ⟨a, hw₁, b⟩)⟩,
        ⟨w₂, memA hw₂, by rw [r0_rep x w₂ hx (memA hw₂), if_neg (ne_z hw₂)]; exact huw₂,
          (ins' w₂ (memA hw₂)).mpr (Or.inl ⟨hw₂, hi₂⟩)⟩⟩,
    fun x y w hx hy hw hxy hxw ix iy iw => by
      rcases (ins' x hx).mp ix with ⟨ax, ix⟩ | ex <;>
      rcases (ins' y hy).mp iy with ⟨ay, iy⟩ | ey <;>
      rcases (ins' w hw).mp iw with ⟨aw, iw⟩ | ew
      · rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at hxy
        exact Or.inl (hNoJ2 x y ax ay hxy ix iy)
      · rw [r0_rep x y hx hy, if_neg (ne_z ax), if_neg (ne_z ay)] at hxy
        exact Or.inl (hNoJ2 x y ax ay hxy ix iy)
      · rw [r0_rep x w hx hw, if_neg (ne_z ax), if_neg (ne_z aw)] at hxw
        exact Or.inr (Or.inl (hNoJ2 x w ax aw hxw ix iw))
      · exact Or.inr (Or.inr (ey.trans ew.symm))
      · rw [r0_rep x y hx hy, if_pos ex, if_neg (ne_z ay)] at hxy
        rw [r0_rep x w hx hw, if_pos ex, if_neg (ne_z aw)] at hxw
        exact Or.inr (Or.inr (hNoJ2 y w ay aw
          (eq0.2.2 y t₀ w ay ht₀A aw (eq0.2.1 t₀ y ht₀A ay hxy) hxw) iy iw))
      · exact Or.inr (Or.inl (ex.trans ew.symm))
      · exact Or.inl (ex.trans ey.symm)
      · exact Or.inl (ex.trans ey.symm),
    fun x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hrx hnx ix₁ ix₂ hry hny iy₁ iy₂ => by
      have to_z : ∀ a b, mem a A' → mem b A' → MapsTo mem (E' 0) a b → a ≠ b →
          sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) a →
          sInS mem A' (MapsTo mem (E' 0)) (MapsTo mem (E' 1)) (MapsTo mem (E' 2)) (MapsTo mem (E' 3)) b → MapsTo mem (E' 0) a z := fun a b ha hb hab hne ia ib => by
        rcases (ins' a ha).mp ia with ⟨aa, ia⟩ | rfl <;> rcases (ins' b hb).mp ib with ⟨ab, ib⟩ | rfl
        · rw [r0_rep a b ha hb, if_neg (ne_z aa), if_neg (ne_z ab)] at hab
          exact (hne (hNoJ2 a b aa ab hab ia ib)).elim
        · exact hab
        · exact eq0'.1 _ ha
        · exact (hne rfl).elim
      exact eq0'.2.2 x₁ z y₁ hx₁ hz' hy₁ (to_z x₁ x₂ hx₁ hx₂ hrx hnx ix₁ ix₂)
        (eq0'.2.1 y₁ z hy₁ hz' (to_z y₁ y₂ hy₁ hy₂ hry hny iy₁ iy₂))⟩,
    ⟨t₀, memA ht₀A, by rw [top' t₀ (memA ht₀A), if_neg (ne_z ht₀A)]; exact ht₀⟩,
    fun _ b₁ b₂ hb₁ hb₂ h₁ h₂ => by
      rcases (bot' b₁ hb₁).mp h₁ with ⟨a1, h1⟩; rcases (bot' b₂ hb₂).mp h₂ with ⟨a2, h2⟩
      exact hBot1 b₁ b₂ a1 a2 h1 h2⟩

-- Step 3: For every n ∈ ω with n ≥ 3, there exists an internal model of lambdaEr on n.
private theorem lambdaEr_fin_nonempty {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {ω : V} (hω : IsOmega mem ω) :
    let n3 := succV hZF (succV hZF (succV hZF (empV hZF)))
    ∀ n, mem n ω → mem n3 n ∨ n = n3 → ∃ u, IsModelOn mem n lambdaEr u := by
  let n0 := empV hZF; let n1 := succV hZF n0; let n2 := succV hZF n1; let n3 := succV hZF n2
  have hGoodDef : IsDef mem (m := 1)
      (fun xs => (mem n3 (xs 0) ∨ xs 0 = n3) → ∃ u, LambdaGood mem (xs 0) u) := by
    refine isDef_imp (isDef_or (isDef_const_mem n3 0) (isDef_const 0 n3))
      (isDef_ex (P := fun ys => LambdaGood mem (ys 1) (ys 0)) ?_)
    let extraSent : RelSentence 4 :=
      RelFormula.conj lambdaEr <| RelFormula.conj (rfEx (fTop 0)) <|
      .imp (rfEx (rfEx (RelFormula.conj (.rel 0 1 0) (RelFormula.conj (rfNot (.eq 1 0))
        (RelFormula.conj (fInSing 1) (fInSing 0))))))
        (.all (.all (.imp (fBot 1) (.imp (fBot 0) (.eq 1 0)))))
    refine isDef_iff_of_eq (fun ys => exists_congr fun E => and_congr_right fun _ => ?_)
      (isDef_isModelOn 1 0 extraSent)
    simp only [extraSent, eval_conj, eval_lambdaEr, eval_ex, eval_fTop, eval_fInSing,
      eval_fBot, eval_not, RelFormula.EvalOn]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ⟨x₁, x₂, hx₁, hx₂, hr, hne, hi₁, hi₂⟩ b₁ b₂ hb₁ hb₂ h₁ h₂ =>
        h3 ⟨x₁, hx₁, x₂, hx₂, hr, hne, hi₁, hi₂⟩ b₁ hb₁ b₂ hb₂ h₁ h₂⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ⟨x₁, hx₁, x₂, hx₂, hr, hne, hi₁, hi₂⟩ b₁ hb₁ b₂ hb₂ h₁ h₂ =>
        h3 ⟨x₁, x₂, hx₁, hx₂, hr, hne, hi₁, hi₂⟩ b₁ b₂ hb₁ hb₂ h₁ h₂⟩⟩
  -- Base case: n = 3 = {0, 1, 2}, blocks {0} and {1, 2}, E₁ pairs (0, 1), E₂ discrete
  have hbase : ∃ u, LambdaGood mem n3 u := by
    have h01 : n0 ≠ n1 := fun e => by have h : mem n0 n1 := (mem_succ hZF).mpr (Or.inr rfl); rw [← e] at h; exact not_mem_emp hZF n0 h
    have h02 : n0 ≠ n2 := fun e => by have h : mem n1 n2 := (mem_succ hZF).mpr (Or.inr rfl); rw [← e] at h; exact not_mem_emp hZF n1 h
    have h12 : n1 ≠ n2 := fun e => by have h : mem n1 n2 := (mem_succ hZF).mpr (Or.inr rfl); rw [← e] at h; exact mem_irrefl hZF n1 h
    have mem3 : ∀ x, mem x n3 ↔ x = n0 ∨ x = n1 ∨ x = n2 := fun x => by
      simp only [n3, n2, n1, mem_succ hZF]
      exact ⟨fun h => by
        rcases h with ((h | rfl) | rfl) | rfl
        · exact (not_mem_emp hZF x h).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl), fun h => by rcases h with rfl | rfl | rfl <;> tauto⟩
    let R : Fin 4 → V → V → Prop
      | ⟨0, _⟩, x, y => (x = n0 ↔ y = n0)
      | ⟨1, _⟩, x, y => x = y ∨ (x = n0 ∧ y = n1) ∨ (x = n1 ∧ y = n0)
      | ⟨2, _⟩, x, y => x = y
      | ⟨3, _⟩, x, y => (x = n0 ↔ y = n0)
    refine packLambdaGood hZF n3 R (fun ⟨k, hk⟩ =>
      match k, hk with
      | 0, _ => isDef_iff (isDef_const 1 n0) (isDef_const 0 n0)
      | 1, _ => isDef_or (isDef_eq 1 0) (isDef_or (isDef_and (isDef_const 1 n0) (isDef_const 0 n1))
          (isDef_and (isDef_const 1 n1) (isDef_const 0 n0)))
      | 2, _ => isDef_eq 1 0
      | 3, _ => isDef_iff (isDef_const 1 n0) (isDef_const 0 n0)) fun E hE => ?_
    have m0 : mem n0 n3 := (mem3 n0).mpr (Or.inl rfl)
    have m1 : mem n1 n3 := (mem3 n1).mpr (Or.inr (Or.inl rfl))
    have m2 : mem n2 n3 := (mem3 n2).mpr (Or.inr (Or.inr rfl))
    have lnk1 : ∀ x, mem x n3 → (sLnk mem n3 (MapsTo mem (E 1)) x ↔ x = n0 ∨ x = n1) := fun x _ =>
      ⟨fun ⟨w, _, hne, h⟩ => by
        rcases ((hE 1 x w).mp h).2.2 with rfl | ⟨e, _⟩ | ⟨e, _⟩
        · exact (hne rfl).elim
        · exact Or.inl e
        · exact Or.inr e,
       fun h => h.elim
        (fun e => e ▸ ⟨n1, m1, h01.symm, (hE 1 n0 n1).mpr ⟨m0, m1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩)
        (fun e => e ▸ ⟨n0, m0, h01, (hE 1 n1 n0).mpr ⟨m1, m0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩)⟩
    have lnk2 : ∀ x, ¬ sLnk mem n3 (MapsTo mem (E 2)) x :=
      fun _ ⟨_, _, hne, h⟩ => hne ((hE 2 _ _).mp h).2.2.symm
    have bot_iff : ∀ x, mem x n3 →
        (sBot mem n3 (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) x ↔ x = n0) := fun x hx =>
      ⟨fun hb => by_contra fun hn0 =>
        ((lnk1 n2 m2).mp (hb n2 m2 ((hE 0 x n2).mpr ⟨hx, m2,
          ⟨fun e => (hn0 e).elim, fun e => (h02.symm e).elim⟩⟩)).1).elim h02.symm h12.symm,
       fun e y hy h => ⟨(lnk1 y hy).mpr (Or.inl (((hE 0 x y).mp h).2.2.mp e)), lnk2 y⟩⟩
    have odd_iff : ∀ x, mem x n3 →
        (sOdd mem n3 (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x ↔ x = n0) :=
      fun x hx => ⟨fun ⟨b, hb, hbb, h3⟩ => ((hE 3 x b).mp h3).2.2.mpr ((bot_iff b hb).mp hbb),
        fun e => ⟨n0, m0, (bot_iff n0 m0).mpr rfl, (hE 3 x n0).mpr ⟨hx, m0, ⟨fun _ => rfl, fun _ => e⟩⟩⟩⟩
    have top_iff : ∀ x, mem x n3 →
        (sTop mem n3 (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x ↔ x ≠ n0) :=
      fun x hx => by simp only [sTop, odd_iff x hx, lnk1 x hx, lnk2 x]; tauto
    have ins_iff : ∀ x, mem x n3 →
        (sInS mem n3 (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x ↔ x = n2) :=
      fun x hx => by
        simp only [sInS, bot_iff x hx, odd_iff x hx, lnk1 x hx, lnk2 x]
        rcases (mem3 x).mp hx with rfl | rfl | rfl <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
    have eq03 : ∀ (k : Fin 4), (∀ x y, R k x y ↔ (x = n0 ↔ y = n0)) → IsEqRelOn mem n3 (E k) :=
      fun k hk => ⟨fun x hx => (hE k x x).mpr ⟨hx, hx, (hk x x).mpr Iff.rfl⟩,
        fun x y hx hy h => (hE k y x).mpr ⟨hy, hx, (hk y x).mpr (((hk x y).mp ((hE k x y).mp h).2.2).symm)⟩,
        fun x y w hx _ hw h₁ h₂ => (hE k x w).mpr ⟨hx, hw, (hk x w).mpr
          (((hk x y).mp ((hE k x y).mp h₁).2.2).trans ((hk y w).mp ((hE k y w).mp h₂).2.2))⟩⟩
    refine ⟨⟨eq03 0 (fun _ _ => Iff.rfl),
      ⟨fun x hx => (hE 1 x x).mpr ⟨hx, hx, Or.inl rfl⟩,
       fun x y hx hy h => (hE 1 y x).mpr ⟨hy, hx, by
         rcases ((hE 1 x y).mp h).2.2 with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
         · exact Or.inl e.symm
         · exact Or.inr (Or.inr ⟨e2, e1⟩)
         · exact Or.inr (Or.inl ⟨e2, e1⟩)⟩,
       fun x y w hx _ hw h₁ h₂ => (hE 1 x w).mpr ⟨hx, hw, by
         rcases ((hE 1 x y).mp h₁).2.2 with ex | ⟨ex, ey⟩ | ⟨ex, ey⟩ <;>
         rcases ((hE 1 y w).mp h₂).2.2 with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
         · exact Or.inl (ex.trans e)
         · exact Or.inr (Or.inl ⟨ex.trans e1, e2⟩)
         · exact Or.inr (Or.inr ⟨ex.trans e1, e2⟩)
         · exact Or.inr (Or.inl ⟨ex, e.symm.trans ey⟩)
         · exact (h01 (e1.symm.trans ey)).elim
         · exact Or.inl (ex.trans e2.symm)
         · exact Or.inr (Or.inr ⟨ex, e.symm.trans ey⟩)
         · exact Or.inl (ex.trans e2.symm)
         · exact (h01 (ey.symm.trans e1)).elim⟩⟩,
      ⟨fun x hx => (hE 2 x x).mpr ⟨hx, hx, rfl⟩,
       fun x y hx hy h => (hE 2 y x).mpr ⟨hy, hx, ((hE 2 x y).mp h).2.2.symm⟩,
       fun x y w hx _ hw h₁ h₂ => (hE 2 x w).mpr ⟨hx, hw, ((hE 2 x y).mp h₁).2.2.trans ((hE 2 y w).mp h₂).2.2⟩⟩,
      eq03 3 (fun _ _ => Iff.rfl),
      fun x y w _ _ _ h₁ h₂ => by
        rcases ((hE 1 x y).mp h₁).2.2 with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr (Or.inl e)
        · rcases ((hE 1 x w).mp h₂).2.2 with e | ⟨_, f2⟩ | ⟨f1, _⟩
          · exact Or.inr (Or.inr e)
          · exact Or.inl (e2.trans f2.symm)
          · exact (h01 (e1.symm.trans f1)).elim
        · rcases ((hE 1 x w).mp h₂).2.2 with e | ⟨f1, _⟩ | ⟨_, f2⟩
          · exact Or.inr (Or.inr e)
          · exact (h01 (f1.symm.trans e1)).elim
          · exact Or.inl (e2.trans f2.symm),
      fun x y _ _ _ _ h _ => Or.inr (Or.inl ((hE 2 x y).mp h).2.2),
      fun x y _ _ hne h1 h3 => by
        have e3 : x = n0 ↔ y = n0 := ((hE 3 x y).mp h3).2.2
        rcases ((hE 1 x y).mp h1).2.2 with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hne e
        · exact h01 ((e3.mp e1).symm.trans e2)
        · exact h01 ((e3.mpr e2).symm.trans e1),
      fun x y _ _ hne h2 _ => hne ((hE 2 x y).mp h2).2.2,
      fun x y hx hy h0 => (hE 3 x y).mpr ⟨hx, hy, ((hE 0 x y).mp h0).2.2⟩,
      fun x y w hx hy hw => by simp only [hE 3, R, hx, hy, hw, true_and]; tauto,
      fun x x' y y' _ _ hy hy' h0 hne h1 hne' h1' => (hE 0 y y').mpr ⟨hy, hy', by
        have e0 : x = n0 ↔ x' = n0 := ((hE 0 x x').mp h0).2.2
        rcases ((hE 1 x y).mp h1).2.2 with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact (hne e).elim
        · rcases ((hE 1 x' y').mp h1').2.2 with e | ⟨_, f2⟩ | ⟨f1, _⟩
          · exact (hne' e).elim
          · rw [e2, f2]
          · exact (h01 ((e0.mp e1).symm.trans f1)).elim
        · rcases ((hE 1 x' y').mp h1').2.2 with e | ⟨f1, _⟩ | ⟨_, f2⟩
          · exact (hne' e).elim
          · exact (h01 ((e0.mpr f1).symm.trans e1)).elim
          · rw [e2, f2]⟩,
      fun x _ y _ _ _ _ _ _ hne h2 => (hne ((hE 2 x y).mp h2).2.2).elim,
      ⟨n0, m0, (bot_iff n0 m0).mpr rfl⟩,
      fun x y hx hy bx by_ => (hE 0 x y).mpr ⟨hx, hy, by rw [(bot_iff x hx).mp bx, (bot_iff y hy).mp by_]⟩,
      fun x y _ hx hy _ bx by_ _ => Or.inl (((bot_iff x hx).mp bx).trans ((bot_iff y hy).mp by_).symm),
      fun x y hx hy tx ty => (hE 0 x y).mpr ⟨hx, hy,
        ⟨fun e => ((top_iff x hx).mp tx e).elim, fun e => ((top_iff y hy).mp ty e).elim⟩⟩,
      fun x y hx hy tx h0 => (top_iff y hy).mpr fun e => (top_iff x hx).mp tx (((hE 0 x y).mp h0).2.2.mpr e),
      fun x hx hnb => by
        have hn0 : x ≠ n0 := fun e => hnb ((bot_iff x hx).mpr e)
        exact ⟨⟨n1, m1, (hE 0 x n1).mpr ⟨hx, m1, ⟨fun e => (hn0 e).elim, fun e => (h01.symm e).elim⟩⟩,
            Or.inl ⟨fun h => h01.symm ((odd_iff n1 m1).mp h), (lnk1 n1 m1).mpr (Or.inr rfl)⟩⟩,
          ⟨n2, m2, (hE 0 x n2).mpr ⟨hx, m2, ⟨fun e => (hn0 e).elim, fun e => (h02.symm e).elim⟩⟩,
            (ins_iff n2 m2).mpr rfl⟩⟩,
      fun x y _ hx hy _ _ _ ix iy _ => Or.inl (((ins_iff x hx).mp ix).trans ((ins_iff y hy).mp iy).symm),
      fun x₁ x₂ _ _ hx₁ hx₂ _ _ _ hnx ix₁ ix₂ _ _ _ _ =>
        (hnx (((ins_iff x₁ hx₁).mp ix₁).trans ((ins_iff x₂ hx₂).mp ix₂).symm)).elim⟩,
      ⟨n1, m1, (top_iff n1 m1).mpr h01.symm⟩,
      fun _ b₁ b₂ hb₁ hb₂ h₁ h₂ => ((bot_iff b₁ hb₁).mp h₁).trans ((bot_iff b₂ hb₂).mp h₂).symm⟩
  -- Inductive step via the 3 clean surgical lemmas!
  have ind := omega_ind hZF hω (P := fun k => (mem n3 k ∨ k = n3) → ∃ u, LambdaGood mem k u) hGoodDef
    (fun h => by
      have : mem n2 n3 := (mem_succ hZF).mpr (Or.inr rfl)
      rcases h with h | h
      · exact (not_mem_emp hZF n3 h).elim
      · rw [← h] at this; exact (not_mem_emp hZF n2 this).elim)
    (fun n hn ih hge => by
      rcases hge with hlt | heq
      · rcases ih (((mem_succ hZF).mp hlt).imp id Eq.symm) with ⟨u, E, hu, hS, ⟨t₀, ht₀A, ht₀⟩, hJ2B⟩
        have hA' : ∀ x, mem x (succV hZF n) ↔ mem x n ∨ x = n := fun _ => mem_succ hZF
        have hz : ¬ mem n n := mem_irrefl hZF n
        by_cases hJ2 : ∃ s₁ s₂, mem s₁ n ∧ mem s₂ n ∧ MapsTo mem (E 0) s₁ s₂ ∧ s₁ ≠ s₂ ∧
            sInS mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) s₁ ∧
            sInS mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) s₂
        · rcases hJ2 with ⟨s₁, s₂, hs₁A, hs₂A, hs₁₂, hsne, hs₁, hs₂⟩
          exact lambdaGood_step_jump2 hZF hA' hz hS ht₀A ht₀ (hJ2B ⟨s₁, s₂, hs₁A, hs₂A, hs₁₂, hsne, hs₁, hs₂⟩)
            hs₁A hs₂A hs₁₂ hsne hs₁ hs₂
        · have hNoJ2 : ∀ x₁ x₂, mem x₁ n → mem x₂ n → MapsTo mem (E 0) x₁ x₂ →
              sInS mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₁ →
              sInS mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) (MapsTo mem (E 3)) x₂ →
              x₁ = x₂ := fun x₁ x₂ a1 a2 hr i1 i2 =>
            by_contra fun hne => hJ2 ⟨x₁, x₂, a1, a2, hr, hne, i1, i2⟩
          by_cases hB2 : ∃ b₀ b₁, mem b₀ n ∧ mem b₁ n ∧ b₀ ≠ b₁ ∧
              sBot mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₀ ∧
              sBot mem n (MapsTo mem (E 0)) (MapsTo mem (E 1)) (MapsTo mem (E 2)) b₁
          · rcases hB2 with ⟨b₀, b₁, a0, a1, hne, b0, b1⟩
            exact lambdaGood_step_bot2 hZF hA' hz hS ht₀A ht₀ hNoJ2 a0 a1 hne b0 b1
          · exact lambdaGood_step_bot1 hZF hA' hz hS ht₀A ht₀ hNoJ2
              (fun b₀ b₁ a0 a1 b0 b1 => by_contra fun hne => hB2 ⟨b₀, b₁, a0, a1, hne, b0, b1⟩)
      · exact heq ▸ hbase)
  intro _ n hn hge
  rcases ind n hn hge with ⟨u, E, hu, hS, _, _⟩
  exact ⟨u, E, hu, eval_lambdaEr.mpr hS⟩

private theorem dedekind_infinite_of_lambdaEr {V : Type} {mem : V → V → Prop} (hZF : ModelsZF mem)
    {ω X u : V} (hω : IsOmega mem ω) (hInf : IsInfiniteSet mem ω X)
    (hu : IsModelOn mem X lambdaEr u) : ∃ f, IsInjFunc mem f ω X := by
  rcases hu with ⟨E, _, hsat⟩
  rcases eval_lambdaEr.mp hsat with ⟨eq0, eq1, eq2, eq3, le1, le2, cr1, cr2, inv3, two3,
    coh1, coh2, ⟨b₀, hb₀X, hb₀Bot⟩, bot_cl, bot_le2, top_cl, top_inv, in_ex, in_le2, in_uniq2⟩
  let r (i : Fin 4) := MapsTo mem (E i)
  let Bot := sBot mem X (r 0) (r 1) (r 2)
  let Odd := sOdd mem X (r 0) (r 1) (r 2) (r 3)
  let Top := sTop mem X (r 0) (r 1) (r 2) (r 3)
  let InS := sInS mem X (r 0) (r 1) (r 2) (r 3)
  have bot_iff : ∀ x, mem x X → (Bot x ↔ r 0 b₀ x) := fun x hx =>
    ⟨fun h => bot_cl b₀ x hb₀X hx hb₀Bot h,
     fun h y hy hxy => hb₀Bot y hy (eq0.2.2 b₀ x y hb₀X hx hy h hxy)⟩
  have odd_iff : ∀ x, mem x X → (Odd x ↔ r 3 x b₀) := fun x hx =>
    ⟨fun ⟨b, hb, hbb, hxb⟩ => eq3.2.2 x b b₀ hx hb hb₀X hxb
      (eq3.2.1 b₀ b hb₀X hb (inv3 b₀ b hb₀X hb ((bot_iff b hb).mp hbb))),
     fun h => ⟨b₀, hb₀X, hb₀Bot, h⟩⟩
  have odd_inv : ∀ x y, mem x X → mem y X → r 0 x y → (Odd x ↔ Odd y) := fun x y hx hy h => by
    rw [odd_iff x hx, odd_iff y hy]
    exact ⟨fun a => eq3.2.2 y x b₀ hy hx hb₀X (eq3.2.1 x y hx hy (inv3 x y hx hy h)) a,
           fun a => eq3.2.2 x y b₀ hx hy hb₀X (inv3 x y hx hy h) a⟩
  have link_flip : ∀ i : Fin 4, (i = 1 ∨ i = 2) → ∀ x y, mem x X → mem y X →
      x ≠ y → r i x y → (Odd x ↔ ¬ Odd y) := fun i hi x y hx hy hne hxy => by
    have hnr3 : ¬ r 3 x y := hi.elim (fun e => cr1 x y hx hy hne (e ▸ hxy))
      (fun e => cr2 x y hx hy hne (e ▸ hxy))
    rw [odd_iff x hx, odd_iff y hy]
    refine ⟨fun a b => hnr3 (eq3.2.2 x b₀ y hx hb₀X hy a (eq3.2.1 y b₀ hy hb₀X b)),
      fun a => ?_⟩
    rcases two3 x y b₀ hx hy hb₀X with h | h | h
    · exact (hnr3 h).elim
    · exact h
    · exact (a h).elim
  -- Forward partner relation Fwd x y: for non-Top x, y is its unique E₁ (if Odd) or E₂ (if Even) partner
  let Fwd (x y : V) : Prop :=
    mem x X ∧ mem y X ∧ y ≠ x ∧ ((r 3 x b₀ ∧ r 1 x y) ∨ (¬ r 3 x b₀ ∧ r 2 x y))
  have hFwdDef : IsDef mem (m := 2) (fun xs => Fwd (xs 1) (xs 0)) :=
    isDef_and (isDef_mem_const 1 X) (isDef_and (isDef_mem_const 0 X)
      (isDef_and (isDef_not (isDef_eq 0 1))
        (isDef_or (isDef_and (isDef_withC (E 3) (isDef_withC b₀ (isDef_mapsTo 1 3 0)))
            (isDef_withC (E 1) (isDef_mapsTo 0 2 1)))
          (isDef_and (isDef_not (isDef_withC (E 3) (isDef_withC b₀ (isDef_mapsTo 1 3 0))))
            (isDef_withC (E 2) (isDef_mapsTo 0 2 1))))))
  have fwd_ex : ∀ x, mem x X → ¬ Top x → ∃ y, Fwd x y ∧ ∀ y', Fwd x y' → y' = y := fun x hx hnt => by
    by_cases hox : r 3 x b₀
    · have hl : sLnk mem X (r 1) x := by_contra fun h => hnt (Or.inl ⟨(odd_iff x hx).mpr hox, h⟩)
      rcases hl with ⟨y, hy, hyx, hxy⟩
      refine ⟨y, ⟨hx, hy, hyx, Or.inl ⟨hox, hxy⟩⟩, fun y' ⟨_, hy', hy'x, h'⟩ => ?_⟩
      have hxy' : r 1 x y' := h'.elim And.right fun t => (t.1 hox).elim
      rcases le1 x y' y hx hy' hy hxy' hxy with e | e | e
      · exact e
      · exact (hy'x e.symm).elim
      · exact (hyx e.symm).elim
    · have hl : sLnk mem X (r 2) x := by_contra fun h => hnt (Or.inr ⟨fun o => hox ((odd_iff x hx).mp o), h⟩)
      rcases hl with ⟨y, hy, hyx, hxy⟩
      refine ⟨y, ⟨hx, hy, hyx, Or.inr ⟨hox, hxy⟩⟩, fun y' ⟨_, hy', hy'x, h'⟩ => ?_⟩
      have hxy' : r 2 x y' := h'.elim (fun t => (hox t.1).elim) And.right
      rcases le2 x y' y hx hy' hy hxy' hxy with e | e | e
      · exact e
      · exact (hy'x e.symm).elim
      · exact (hyx e.symm).elim
  have fwd_inj : ∀ x₁ x₂ y, Fwd x₁ y → Fwd x₂ y → x₁ = x₂ := by
    rintro x₁ x₂ y ⟨hx₁, hy, hy1, h1⟩ ⟨hx₂, _, hy2, h2⟩
    rcases h1 with ⟨ho1, r11⟩ | ⟨he1, r21⟩ <;> rcases h2 with ⟨ho2, r12⟩ | ⟨he2, r22⟩
    · rcases le1 y x₁ x₂ hy hx₁ hx₂ (eq1.2.1 x₁ y hx₁ hy r11) (eq1.2.1 x₂ y hx₂ hy r12) with e | e | e
      · exact e
      · exact (hy1 e).elim
      · exact (hy2 e).elim
    · have hny : ¬ Odd y := (link_flip 1 (Or.inl rfl) x₁ y hx₁ hy hy1.symm r11).mp ((odd_iff x₁ hx₁).mpr ho1)
      have hyo : Odd y := by_contra fun h => he2 ((odd_iff x₂ hx₂).mp ((link_flip 2 (Or.inr rfl) x₂ y hx₂ hy hy2.symm r22).mpr h))
      exact (hny hyo).elim
    · have hny : ¬ Odd y := (link_flip 1 (Or.inl rfl) x₂ y hx₂ hy hy2.symm r12).mp ((odd_iff x₂ hx₂).mpr ho2)
      have hyo : Odd y := by_contra fun h => he1 ((odd_iff x₁ hx₁).mp ((link_flip 2 (Or.inr rfl) x₁ y hx₁ hy hy1.symm r21).mpr h))
      exact (hny hyo).elim
    · rcases le2 y x₁ x₂ hy hx₁ hx₂ (eq2.2.1 x₁ y hx₁ hy r21) (eq2.2.1 x₂ y hx₂ hy r22) with e | e | e
      · exact e
      · exact (hy1 e).elim
      · exact (hy2 e).elim
  have fwd_coh : ∀ x₁ x₂ y₁ y₂, r 0 x₁ x₂ → Fwd x₁ y₁ → Fwd x₂ y₂ → r 0 y₁ y₂ := by
    rintro x₁ x₂ y₁ y₂ h0 ⟨hx₁, hy₁, hn₁, h₁⟩ ⟨hx₂, hy₂, hn₂, h₂⟩
    have eo : r 3 x₁ b₀ ↔ r 3 x₂ b₀ := by rw [← odd_iff x₁ hx₁, ← odd_iff x₂ hx₂]; exact odd_inv x₁ x₂ hx₁ hx₂ h0
    rcases h₁ with ⟨o1, r11⟩ | ⟨e1, r21⟩ <;> rcases h₂ with ⟨_, r12⟩ | ⟨e2, r22⟩
    · exact coh1 x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h0 hn₁.symm r11 hn₂.symm r12
    · exact (e2 (eo.mp o1)).elim
    · exact (e1 (eo.mpr ‹r 3 x₂ b₀›)).elim
    · exact coh2 x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h0 hn₁.symm r21 hn₂.symm r22
  have fwd_flip : ∀ x y, Fwd x y → (Odd x ↔ ¬ Odd y) := by
    rintro x y ⟨hx, hy, hn, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact link_flip 1 (Or.inl rfl) x y hx hy hn.symm h
    · exact link_flip 2 (Or.inr rfl) x y hx hy hn.symm h
  have fwd_not_bot : ∀ x y, Fwd x y → ¬ Bot y := by
    rintro x y ⟨hx, hy, hn, ⟨o1, h⟩ | ⟨_, h⟩⟩ hby
    · exact ((link_flip 1 (Or.inl rfl) x y hx hy hn.symm h).mp ((odd_iff x hx).mpr o1))
        ((odd_iff y hy).mpr (eq3.2.1 b₀ y hb₀X hy (inv3 b₀ y hb₀X hy ((bot_iff y hy).mp hby))))
    · exact (hby y hy (eq0.1 y hy)).2 ⟨x, hx, hn.symm, eq2.2.1 x y hx hy h⟩
  have fwd_not_inS : ∀ x y, Fwd x y → ¬ InS y := by
    rintro x y ⟨hx, hy, hn, ⟨o1, h⟩ | ⟨e1, h⟩⟩ ⟨_, hi⟩
    · have hny : ¬ Odd y := (link_flip 1 (Or.inl rfl) x y hx hy hn.symm h).mp ((odd_iff x hx).mpr o1)
      rcases hi with ⟨_, hnl⟩ | ⟨oy, _⟩
      · exact hnl ⟨x, hx, hn.symm, eq1.2.1 x y hx hy h⟩
      · exact hny oy
    · have oy : Odd y := by_contra fun hny => e1 ((odd_iff x hx).mp ((link_flip 2 (Or.inr rfl) x y hx hy hn.symm h).mpr hny))
      rcases hi with ⟨hny, _⟩ | ⟨_, hnl⟩
      · exact hny oy
      · exact hnl ⟨x, hx, hn.symm, eq2.2.1 x y hx hy h⟩
  -- Quotient Q = X / E₀ ∈ V and total Next : Q → Q (fixing Top class)
  have cl_ex : ∀ x, mem x X → ∃ C, mem C (powV hZF X) ∧ ∀ y, mem y C ↔ mem y X ∧ r 0 x y := fun x _ => by
    rcases zf_sep hZF X (P := fun y => r 0 x y) (isDef_withC (E 0) (isDef_withC x (isDef_mapsTo 1 0 2))) with ⟨C, hC⟩
    exact ⟨C, (mem_pow hZF).mpr fun y hy => ((hC y).mp hy).1, hC⟩
  rcases zf_sep hZF (powV hZF X)
    (P := fun C => ∃ x, mem x X ∧ ∀ y, mem y C ↔ mem y X ∧ r 0 x y)
    (isDef_ex (isDef_and (isDef_mem_const 0 X)
      (isDef_all (isDef_iff (isDef_mem 0 2)
        (isDef_and (isDef_mem_const 0 X) (isDef_withC (E 0) (isDef_mapsTo 0 2 1)))))))
    with ⟨Q, hQ⟩
  have memQ : ∀ C, mem C Q ↔ ∃ x, mem x X ∧ ∀ y, mem y C ↔ mem y X ∧ r 0 x y := fun C =>
    (hQ C).trans ⟨And.right, fun ⟨x, hx, hC⟩ => ⟨(mem_pow hZF).mpr fun y hy => ((hC y).mp hy).1, x, hx, hC⟩⟩
  have q_eq : ∀ {C₁ C₂ x}, mem C₁ Q → mem C₂ Q → mem x C₁ → mem x C₂ → C₁ = C₂ := by
    intro C₁ C₂ x h1 h2 hx1 hx2
    rcases (memQ C₁).mp h1 with ⟨a₁, ha₁, hc₁⟩; rcases (memQ C₂).mp h2 with ⟨a₂, ha₂, hc₂⟩
    have ha : r 0 a₁ a₂ := eq0.2.2 a₁ x a₂ ha₁ ((hc₁ x).mp hx1).1 ha₂ ((hc₁ x).mp hx1).2
      (eq0.2.1 a₂ x ha₂ ((hc₁ x).mp hx1).1 ((hc₂ x).mp hx2).2)
    exact zf_ext hZF fun y => (hc₁ y).trans ((and_congr_right fun hy =>
      ⟨fun h => eq0.2.2 a₂ a₁ y ha₂ ha₁ hy (eq0.2.1 a₁ a₂ ha₁ ha₂ ha) h,
       fun h => eq0.2.2 a₁ a₂ y ha₁ ha₂ hy ha h⟩).trans (hc₂ y).symm)
  let CTop (C : V) : Prop := ∃ x, mem x C ∧ Top x
  let NextC (C D : V) : Prop :=
    mem D Q ∧ ((∃ x y, mem x C ∧ mem y D ∧ Fwd x y) ∨ ((¬ ∃ x y, mem x C ∧ Fwd x y) ∧ D = C))
  have hNextDef : IsDef mem (m := 2) (fun xs => NextC (xs 1) (xs 0)) :=
    isDef_and (isDef_mem_const 0 Q)
      (isDef_or (isDef_ex (isDef_ex (isDef_and (isDef_mem 1 3) (isDef_and (isDef_mem 0 2)
          (isDef_comp (Fin.cases 0 (fun _ => 1)) hFwdDef)))))
        (isDef_and (isDef_not (isDef_ex (isDef_ex (isDef_and (isDef_mem 1 3)
            (isDef_comp (Fin.cases 0 (fun _ => 1)) hFwdDef)))))
          (isDef_eq 0 1)))
  have next_tot : ∀ C, mem C Q → ∃ D, mem D Q ∧ NextC C D ∧ ∀ D', NextC C D' → D' = D := by
    intro C hC
    rcases (memQ C).mp hC with ⟨a, ha, hCa⟩
    have haC : mem a C := (hCa a).mpr ⟨ha, eq0.1 a ha⟩
    by_cases hta : Top a
    · have hnof : ¬ ∃ x y, mem x C ∧ Fwd x y := by
        rintro ⟨x, y, hxC, hxy⟩
        have hx := ((hCa x).mp hxC).1
        have htx : Top x := top_inv a x ha hx hta ((hCa x).mp hxC).2
        rcases hxy with ⟨_, hy, hn, ⟨o, r1⟩ | ⟨e, r2⟩⟩
        · exact htx.elim (fun t => t.2 ⟨y, hy, hn, r1⟩) (fun t => t.1 ((odd_iff x hx).mpr o))
        · exact htx.elim (fun t => e ((odd_iff x hx).mp t.1)) (fun t => t.2 ⟨y, hy, hn, r2⟩)
      exact ⟨C, hC, ⟨hC, Or.inr ⟨hnof, rfl⟩⟩, fun D' ⟨_, h⟩ =>
        h.elim (fun ⟨x, y, hx, _, hf⟩ => (hnof ⟨x, y, hx, hf⟩).elim) And.right⟩
    · rcases fwd_ex a ha hta with ⟨b, hab, _⟩
      rcases cl_ex b hab.2.1 with ⟨D, _, hDb⟩
      have hDQ : mem D Q := (memQ D).mpr ⟨b, hab.2.1, hDb⟩
      have hbD : mem b D := (hDb b).mpr ⟨hab.2.1, eq0.1 b hab.2.1⟩
      refine ⟨D, hDQ, ⟨hDQ, Or.inl ⟨a, b, haC, hbD, hab⟩⟩, fun D' ⟨hD'Q, h⟩ => ?_⟩
      rcases h with ⟨x, y, hxC, hyD', hxy⟩ | ⟨hnof, _⟩
      · have hby : r 0 b y := fwd_coh a x b y ((hCa x).mp hxC).2 hab hxy
        exact q_eq hD'Q hDQ hyD' ((hDb y).mpr ⟨hxy.2.1, hby⟩)
      · exact (hnof ⟨a, b, haC, hab⟩).elim
  have next_inj : ∀ {C₁ C₂ D}, mem C₁ Q → mem C₂ Q → ¬ CTop C₁ → ¬ CTop C₂ →
      NextC C₁ D → NextC C₂ D → C₁ = C₂ := by
    intro C₁ C₂ D hC₁ hC₂ hnt₁ hnt₂ h₁ h₂
    have get_f : ∀ {C}, mem C Q → ¬ CTop C → NextC C D → ∃ x y, mem x C ∧ mem y D ∧ Fwd x y := by
      intro C hC hnt ⟨_, h⟩
      refine h.elim id fun ⟨hnof, _⟩ => ?_
      rcases (memQ C).mp hC with ⟨a, ha, hCa⟩
      have haC := (hCa a).mpr ⟨ha, eq0.1 a ha⟩
      rcases fwd_ex a ha (fun t => hnt ⟨a, haC, t⟩) with ⟨b, hab, _⟩
      exact (hnof ⟨a, b, haC, hab⟩).elim
    rcases get_f hC₁ hnt₁ h₁ with ⟨x₁, y₁, hx₁, hy₁, hf₁⟩
    rcases get_f hC₂ hnt₂ h₂ with ⟨x₂, y₂, hx₂, hy₂, hf₂⟩
    rcases (memQ D).mp h₁.1 with ⟨d, hd, hDd⟩
    have hy : r 0 y₁ y₂ := eq0.2.2 y₁ d y₂ hf₁.2.1 hd hf₂.2.1
      (eq0.2.1 d y₁ hd hf₁.2.1 ((hDd y₁).mp hy₁).2) ((hDd y₂).mp hy₂).2
    have eo : Odd y₁ ↔ Odd y₂ := odd_inv y₁ y₂ hf₁.2.1 hf₂.2.1 hy
    have ex12 : r 0 x₁ x₂ := by
      rcases hf₁ with ⟨ax₁, ay₁, hn₁, ⟨o1, r11⟩ | ⟨e1, r21⟩⟩ <;>
      rcases hf₂ with ⟨ax₂, ay₂, hn₂, ⟨o2, r12⟩ | ⟨e2, r22⟩⟩
      · exact coh1 y₁ y₂ x₁ x₂ ay₁ ay₂ ax₁ ax₂ hy hn₁ (eq1.2.1 x₁ y₁ ax₁ ay₁ r11) hn₂ (eq1.2.1 x₂ y₂ ax₂ ay₂ r12)
      · have hny₁ := (link_flip 1 (Or.inl rfl) x₁ y₁ ax₁ ay₁ hn₁.symm r11).mp ((odd_iff x₁ ax₁).mpr o1)
        have oy₂ : Odd y₂ := by_contra fun h => e2 ((odd_iff x₂ ax₂).mp ((link_flip 2 (Or.inr rfl) x₂ y₂ ax₂ ay₂ hn₂.symm r22).mpr h))
        exact (hny₁ (eo.mpr oy₂)).elim
      · have hny₂ := (link_flip 1 (Or.inl rfl) x₂ y₂ ax₂ ay₂ hn₂.symm r12).mp ((odd_iff x₂ ax₂).mpr o2)
        have oy₁ : Odd y₁ := by_contra fun h => e1 ((odd_iff x₁ ax₁).mp ((link_flip 2 (Or.inr rfl) x₁ y₁ ax₁ ay₁ hn₁.symm r21).mpr h))
        exact (hny₂ (eo.mp oy₁)).elim
      · exact coh2 y₁ y₂ x₁ x₂ ay₁ ay₂ ax₁ ax₂ hy hn₁ (eq2.2.1 x₁ y₁ ax₁ ay₁ r21) hn₂ (eq2.2.1 x₂ y₂ ax₂ ay₂ r22)
    rcases (memQ C₁).mp hC₁ with ⟨a₁, ha₁, hCa₁⟩
    exact q_eq hC₁ hC₂ ((hCa₁ x₂).mpr ⟨((memQ C₂).mp hC₂ |> fun ⟨_, _, h⟩ => ((h x₂).mp hx₂).1),
      eq0.2.2 a₁ x₁ x₂ ha₁ ((hCa₁ x₁).mp hx₁).1
        ((memQ C₂).mp hC₂ |> fun ⟨_, _, h⟩ => ((h x₂).mp hx₂).1) ((hCa₁ x₁).mp hx₁).2 ex12⟩) hx₂
  rcases cl_ex b₀ hb₀X with ⟨CBot, _, hCBot⟩
  have hCBotQ : mem CBot Q := (memQ CBot).mpr ⟨b₀, hb₀X, hCBot⟩
  have hb₀CB : mem b₀ CBot := (hCBot b₀).mpr ⟨hb₀X, eq0.1 b₀ hb₀X⟩
  have next_ne_bot : ∀ {C D}, mem C Q → ¬ CTop C → NextC C D → D ≠ CBot := by
    intro C D hC hnt ⟨_, h⟩ eD
    rcases (memQ C).mp hC with ⟨a, ha, hCa⟩
    rcases fwd_ex a ha (fun t => hnt ⟨a, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, t⟩) with ⟨b, hab, _⟩
    rcases h with ⟨x, y, _, hyD, hxy⟩ | ⟨hnof, _⟩
    · exact fwd_not_bot x y hxy ((bot_iff y hxy.2.1).mpr ((hCBot y).mp (eD ▸ hyD)).2)
    · exact hnof ⟨a, b, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, hab⟩
  -- Shared extraction: from any sequence g : ω → Q of pairwise distinct non-Bot classes, build ω ↪ X!
  have isDef_rf1 : ∀ (φ : RelFormula 4 1),
      IsDef mem (m := 1) (fun xs => φ.EvalOn mem X E (fun _ => xs 0)) := fun φ =>
    isDef_iff_of_eq (fun xs => by
      have : (Fin.cases (E 3) (Fin.cases (E 2) (Fin.cases (E 1) (Fin.cases (E 0) (Fin.cases X xs)))) ∘
          Fin.cases (3 : Fin 6) (Fin.cases 2 (Fin.cases 1 (fun _ => 0)))) = E := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      exact this ▸ Iff.rfl)
      (isDef_withC X (isDef_withC (E 0) (isDef_withC (E 1) (isDef_withC (E 2) (isDef_withC (E 3)
        (isDef_evalOn 4 (Fin.cases 3 (Fin.cases 2 (Fin.cases 1 (fun _ => 0)))) (fun _ => 5) φ))))))
  have hInSDef : IsDef mem (m := 1) (fun xs => mem (xs 0) X ∧ InS (xs 0)) :=
    isDef_and (isDef_mem_const 0 X)
      (isDef_iff_of_eq (fun ys => (eval_fInSing (A := X) (E := E) (v := fun _ => ys 0) 0).symm)
        (isDef_rf1 (fInSing 0)))
  have inj_of_ray : ∀ g, IsFunc mem g ω Q →
      (∀ n C, mem n ω → MapsTo mem g n C → C ≠ CBot) →
      (∀ n₁ n₂ C, mem n₁ ω → mem n₂ ω → MapsTo mem g n₁ C → MapsTo mem g n₂ C → n₁ = n₂) →
      ∃ f, IsInjFunc mem f ω X := by
    intro g hg hnbot hginj
    let n0 := empV hZF
    -- At most one m₀ ∈ ω has g(m₀) containing 2 distinct InS elements; pick start a > m₀ (or n0)
    have ex_start : ∃ a, mem a ω ∧ ∀ n C, mem n ω → (mem a n ∨ n = a) → MapsTo mem g n C →
        ∃ s, mem s C ∧ InS s ∧ ∀ s', mem s' C → InS s' → s' = s := by
      have c_has_ins : ∀ n C, mem n ω → MapsTo mem g n C → ∃ s, mem s C ∧ InS s := fun n C hn hnc => by
        have hCQ : mem C Q := by rcases hg.2 n hn with ⟨d, hd, _, hu⟩; exact hu C hnc ▸ hd
        rcases (memQ C).mp hCQ with ⟨x, hx, hCx⟩
        have hnbx : ¬ Bot x := fun hbx => hnbot n C hn hnc
          (q_eq hCQ hCBotQ ((hCx x).mpr ⟨hx, eq0.1 x hx⟩) ((hCBot x).mpr ⟨hx, (bot_iff x hx).mp hbx⟩))
        rcases (in_ex x hx hnbx).2 with ⟨s, hs, hxs, his⟩
        exact ⟨s, (hCx s).mpr ⟨hs, hxs⟩, his⟩
      by_cases h2 : ∃ m C s₁ s₂, mem m ω ∧ MapsTo mem g m C ∧ mem s₁ C ∧ mem s₂ C ∧ s₁ ≠ s₂ ∧ InS s₁ ∧ InS s₂
      · rcases h2 with ⟨m₀, C₀, s₁, s₂, hm₀, hm₀C, hs₁, hs₂, hsne, hi₁, hi₂⟩
        have hC₀Q : mem C₀ Q := by rcases hg.2 m₀ hm₀ with ⟨d, hd, _, hu⟩; exact hu C₀ hm₀C ▸ hd
        rcases (memQ C₀).mp hC₀Q with ⟨a₀, ha₀, hCa₀⟩
        refine ⟨succV hZF m₀, succ_mem_omega hZF hω hm₀, fun n C hn han hnc => ?_⟩
        rcases c_has_ins n C hn hnc with ⟨s, hs, his⟩
        refine ⟨s, hs, his, fun s' hs' his' => by_contra fun hne => ?_⟩
        have hCQ : mem C Q := by rcases hg.2 n hn with ⟨d, hd, _, hu⟩; exact hu C hnc ▸ hd
        rcases (memQ C).mp hCQ with ⟨a, ha, hCa⟩
        have hr0 : r 0 s₁ s := in_uniq2 s₁ s₂ s s' ((hCa₀ s₁).mp hs₁).1 ((hCa₀ s₂).mp hs₂).1
          ((hCa s).mp hs).1 ((hCa s').mp hs').1
          (eq0.2.2 s₁ a₀ s₂ ((hCa₀ s₁).mp hs₁).1 ha₀ ((hCa₀ s₂).mp hs₂).1
            (eq0.2.1 a₀ s₁ ha₀ ((hCa₀ s₁).mp hs₁).1 ((hCa₀ s₁).mp hs₁).2) ((hCa₀ s₂).mp hs₂).2)
          hsne hi₁ hi₂
          (eq0.2.2 s a s' ((hCa s).mp hs).1 ha ((hCa s').mp hs').1
            (eq0.2.1 a s ha ((hCa s).mp hs).1 ((hCa s).mp hs).2) ((hCa s').mp hs').2)
          (Ne.symm hne) his his'
        have eC : C = C₀ := q_eq hCQ hC₀Q hs ((hCa₀ s).mpr ⟨((hCa s).mp hs).1,
          eq0.2.2 a₀ s₁ s ha₀ ((hCa₀ s₁).mp hs₁).1 ((hCa s).mp hs).1 ((hCa₀ s₁).mp hs₁).2 hr0⟩)
        have en : n = m₀ := hginj n m₀ C₀ hn hm₀ (eC ▸ hnc) hm₀C
        subst en
        rcases han with h | h
        · exact mem_asymm hZF h ((mem_succ hZF).mpr (Or.inr rfl))
        · have hm : mem n (succV hZF n) := (mem_succ hZF).mpr (Or.inr rfl); rw [← h] at hm; exact mem_irrefl hZF n hm
      · refine ⟨n0, emp_mem_omega hZF hω, fun n C hn _ hnc => ?_⟩
        rcases c_has_ins n C hn hnc with ⟨s, hs, his⟩
        exact ⟨s, hs, his, fun s' hs' his' => by_contra fun hne =>
          h2 ⟨n, C, s', s, hn, hnc, hs', hs, hne, his', his⟩⟩
    rcases ex_start with ⟨a, ha, huniq⟩
    -- Define shift sh : ω → ω by sh(0) = a, sh(succ t) = succ(sh(t))
    rcases omega_rec hZF hω ω a ha (Step := fun u v => IsSucc mem u v) (isDef_isSucc 1 0)
      (fun u hu => ⟨succV hZF u, succ_mem_omega hZF hω hu, (isSucc_iff hZF).mpr rfl,
        fun _ h => (isSucc_iff hZF).mp h⟩) with ⟨sh, hsh, hsh0, hshs⟩
    have sh_ge : ∀ t u, mem t ω → MapsTo mem sh t u → mem u ω ∧ (mem a u ∨ u = a) := by
      have ind := omega_ind hZF hω
        (P := fun t => ∀ u, MapsTo mem sh t u → mem u ω ∧ (mem a u ∨ u = a))
        (isDef_all (isDef_imp (isDef_withC sh (isDef_mapsTo 0 2 1))
          (isDef_and (isDef_mem_const 0 ω) (isDef_or (isDef_const_mem a 0) (isDef_const 0 a)))))
        (fun u hu => by rw [func_unique hZF hsh (emp_mem_omega hZF hω) hu hsh0]; exact ⟨ha, Or.inr rfl⟩)
        (fun t ht ih u hu => by
          rcases hsh.2 t ht with ⟨w, hw, htw, _⟩
          rcases hshs t w ht htw with ⟨v, hv, htv⟩
          rw [func_unique hZF hsh (succ_mem_omega hZF hω ht) hu htv, (isSucc_iff hZF).mp hv]
          exact ⟨succ_mem_omega hZF hω hw, Or.inl ((mem_succ hZF).mpr ((ih w htw).2.imp id Eq.symm))⟩)
      exact fun t u ht hu => ind t ht u hu
    have sh_inj : ∀ t₁ t₂ u, mem t₁ ω → mem t₂ ω → MapsTo mem sh t₁ u → MapsTo mem sh t₂ u → t₁ = t₂ := by
      have ind := omega_ind hZF hω
        (P := fun t₁ => ∀ t₂ u, mem t₂ ω → MapsTo mem sh t₁ u → MapsTo mem sh t₂ u → t₁ = t₂)
        (isDef_all (isDef_all (isDef_imp (isDef_mem_const 1 ω)
          (isDef_imp (isDef_withC sh (isDef_mapsTo 0 3 1))
            (isDef_imp (isDef_withC sh (isDef_mapsTo 0 2 1)) (isDef_eq 2 1))))))
        (fun t₂ u ht₂ h₁ h₂ => by
          have eu : u = a := func_unique hZF hsh (emp_mem_omega hZF hω) h₁ hsh0
          rcases omega_cases hZF hω ht₂ with rfl | ⟨k, hk, rfl⟩
          · rfl
          · rcases hsh.2 k hk with ⟨w, _, hkw, _⟩
            rcases hshs k w hk hkw with ⟨v, hv, hkv⟩
            have ev : a = succV hZF w := eu.symm.trans (func_unique hZF hsh ht₂ h₂ hkv) |>.trans ((isSucc_iff hZF).mp hv)
            have haw := (sh_ge k w hk hkw).2
            rcases haw with h | h
            · exact (mem_asymm hZF h (ev ▸ (mem_succ hZF).mpr (Or.inr rfl))).elim
            · have hm : mem w a := ev ▸ (mem_succ hZF).mpr (Or.inr rfl); rw [h] at hm; exact (mem_irrefl hZF a hm).elim)
        (fun t₁ ht₁ ih t₂ u ht₂ h₁ h₂ => by
          rcases hsh.2 t₁ ht₁ with ⟨w₁, _, htw₁, _⟩
          rcases hshs t₁ w₁ ht₁ htw₁ with ⟨v₁, hv₁, htv₁⟩
          have eu₁ : u = succV hZF w₁ := func_unique hZF hsh (succ_mem_omega hZF hω ht₁) h₁ htv₁ |>.trans ((isSucc_iff hZF).mp hv₁)
          rcases omega_cases hZF hω ht₂ with rfl | ⟨t₂', ht₂', rfl⟩
          · have eu₂ : u = a := func_unique hZF hsh ht₂ h₂ hsh0
            have ev : a = succV hZF w₁ := eu₂.symm.trans eu₁
            rcases (sh_ge t₁ w₁ ht₁ htw₁).2 with h | h
            · exact (mem_asymm hZF h (ev ▸ (mem_succ hZF).mpr (Or.inr rfl))).elim
            · have hm : mem w₁ a := ev ▸ (mem_succ hZF).mpr (Or.inr rfl); rw [h] at hm; exact (mem_irrefl hZF a hm).elim
          · rcases hsh.2 t₂' ht₂' with ⟨w₂, _, htw₂, _⟩
            rcases hshs t₂' w₂ ht₂' htw₂ with ⟨v₂, hv₂, htv₂⟩
            have eu₂ : u = succV hZF w₂ := func_unique hZF hsh ht₂ h₂ htv₂ |>.trans ((isSucc_iff hZF).mp hv₂)
            have ew : w₁ = w₂ := succ_inj hZF (eu₁.symm.trans eu₂)
            rw [ih t₂' w₁ ht₂' htw₁ (ew ▸ htw₂)])
      exact fun t₁ t₂ u ht₁ ht₂ h₁ h₂ => ind t₁ ht₁ t₂ u ht₂ h₁ h₂
    rcases mk_func hZF ω X
      (R := fun t s => ∃ n C, MapsTo mem sh t n ∧ MapsTo mem g n C ∧ mem s C ∧ mem s X ∧ InS s)
      (isDef_ex (isDef_ex (isDef_and (isDef_withC sh (isDef_mapsTo 0 4 2))
        (isDef_and (isDef_withC g (isDef_mapsTo 0 2 1))
          (isDef_and (isDef_mem 2 0) (isDef_comp (fun _ => 2) hInSDef))))))
      (fun t ht => by
        rcases hsh.2 t ht with ⟨n, hn, htn, hun⟩
        rcases hg.2 n hn with ⟨C, hCQ, hnc, huc⟩
        rcases huniq n C hn (sh_ge t n ht htn).2 hnc with ⟨s, hsC, his, hus⟩
        have hsX : mem s X := (mem_pow hZF).mp ((hQ C).mp hCQ).1 s hsC
        exact ⟨s, hsX, ⟨n, C, htn, hnc, hsC, hsX, his⟩,
          fun s' ⟨n', C', htn', hnc', hs'C, _, his'⟩ => by
            cases hun n' htn'; cases huc C' hnc'; exact hus s' hs'C his'⟩)
      with ⟨f, hf, hmf⟩
    refine ⟨f, hf, fun t₁ t₂ s ht₁ ht₂ h₁ h₂ => ?_⟩
    rcases ((hmf t₁ s).mp h₁).2 with ⟨n₁, C₁, hsh₁, hg₁, hs₁, _, _⟩
    rcases ((hmf t₂ s).mp h₂).2 with ⟨n₂, C₂, hsh₂, hg₂, hs₂, _, _⟩
    have hn₁ := (sh_ge t₁ n₁ ht₁ hsh₁).1; have hn₂ := (sh_ge t₂ n₂ ht₂ hsh₂).1
    have hC₁Q : mem C₁ Q := by rcases hg.2 n₁ hn₁ with ⟨d, hd, _, hu⟩; exact hu C₁ hg₁ ▸ hd
    have hC₂Q : mem C₂ Q := by rcases hg.2 n₂ hn₂ with ⟨d, hd, _, hu⟩; exact hu C₂ hg₂ ▸ hd
    have eC : C₁ = C₂ := q_eq hC₁Q hC₂Q hs₁ hs₂
    have en : n₁ = n₂ := hginj n₁ n₂ C₂ hn₁ hn₂ (eC ▸ hg₁) hg₂
    exact sh_inj t₁ t₂ n₂ ht₁ ht₂ (en ▸ hsh₁) hsh₂
  -- Define Cseq : ω → Q starting at Cseq(0) = CBot, Cseq(succ n) = NextC(Cseq(n))
  rcases omega_rec hZF hω Q CBot hCBotQ hNextDef next_tot with ⟨Cseq, hCs, hCs0, hCss⟩
  have ctop_def_iff : ∀ n, (∃ C, MapsTo mem Cseq n C ∧ ∃ x, mem x C ∧ mem x X ∧ Top x) ↔
      (∃ C, MapsTo mem Cseq n C ∧ CTop C) := fun n =>
    exists_congr fun C => and_congr_right fun hnc => exists_congr fun x => and_congr_right fun hxC =>
      ⟨And.right, fun ht => by
        rcases hnc with ⟨p, hp, ho⟩; rcases hCs.1 p hp with ⟨_, C', _, hC'Q, ho'⟩
        cases (isOPair_inj hZF ho ho').2
        exact ⟨(mem_pow hZF).mp ((hQ C).mp hC'Q).1 x hxC, ht⟩⟩
  by_cases hHit : ∃ n C, mem n ω ∧ MapsTo mem Cseq n C ∧ CTop C
  · -- Case 2: Cseq hits the unique Top class at a least M ∈ ω!
    rcases hHit with ⟨nH, CH, hnH, hnHC, hCHTop⟩
    rcases omega_min hZF hω (P := fun n => ∃ C, MapsTo mem Cseq n C ∧ CTop C)
      (isDef_iff_of_eq (fun xs => (ctop_def_iff (xs 0)).symm)
        (isDef_ex (isDef_and (isDef_withC Cseq (isDef_mapsTo 0 2 1))
          (isDef_ex (isDef_and (isDef_mem 0 1)
            (isDef_and (isDef_mem_const 0 X)
              (isDef_comp (fun _ => 0)
                (isDef_iff_of_eq (fun ys => (eval_fTop (A := X) (E := E) (v := fun _ => ys 0) 0).symm)
                  (isDef_rf1 (fTop 0))))))))))
      hnH ⟨CH, hnHC, hCHTop⟩ with ⟨M, hMw, ⟨CT, hMCT, hCTTop⟩, hMmin⟩
    have hCTQ : mem CT Q := by rcases hCs.2 M hMw with ⟨d, hd, _, hu⟩; exact hu CT hMCT ▸ hd
    have ctop_eq : ∀ {C}, mem C Q → CTop C → C = CT := by
      rintro C hCQ ⟨x, hx, htx⟩
      rcases hCTTop with ⟨t, ht, htt⟩
      have hxX := (mem_pow hZF).mp ((hQ C).mp hCQ).1 x hx
      have htX := (mem_pow hZF).mp ((hQ CT).mp hCTQ).1 t ht
      rcases (memQ CT).mp hCTQ with ⟨a, ha, hCa⟩
      exact q_eq hCQ hCTQ hx ((hCa x).mpr ⟨hxX, eq0.2.2 a t x ha htX hxX ((hCa t).mp ht).2 (top_cl t x htX hxX htt htx)⟩)
    -- Show every Cseq(m) for m ≤ M is V-finite, and ⋃_{i ≤ m} Cseq(i) is V-finite!
    have hfinBot : IsVFin mem ω CBot := by
      by_cases h2b : ∃ b₁, mem b₁ CBot ∧ b₁ ≠ b₀
      · rcases h2b with ⟨b₁, hb₁, hb₁ne⟩
        have : CBot = insV hZF b₁ (insV hZF b₀ (empV hZF)) := zf_ext hZF fun x => by
          rw [mem_ins hZF, mem_ins hZF]
          refine ⟨fun hx => ?_, fun h => ?_⟩
          · rcases bot_le2 x b₀ b₁ ((hCBot x).mp hx).1 hb₀X ((hCBot b₁).mp hb₁).1
              ((bot_iff x ((hCBot x).mp hx).1).mpr ((hCBot x).mp hx).2) hb₀Bot
              ((bot_iff b₁ ((hCBot b₁).mp hb₁).1).mpr ((hCBot b₁).mp hb₁).2) with rfl | rfl | e
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
            · exact (hb₁ne e.symm).elim
          · rcases h with (h | rfl) | rfl
            · exact (not_mem_emp hZF x h).elim
            · exact hb₀CB
            · exact hb₁
        rw [this]; exact vfin_ins hZF hω (vfin_ins hZF hω (vfin_emp hZF hω))
      · have : CBot = insV hZF b₀ (empV hZF) := zf_ext hZF fun x => by
          rw [mem_ins hZF]
          exact ⟨fun hx => Or.inr (by_contra fun e => h2b ⟨x, hx, e⟩),
            fun h => h.elim (fun e => (not_mem_emp hZF x e).elim) (fun e => e ▸ hb₀CB)⟩
        rw [this]; exact vfin_ins hZF hω (vfin_emp hZF hω)
    have cfin_step : ∀ C D, mem C Q → ¬ CTop C → NextC C D → IsVFin mem ω C → IsVFin mem ω D := by
      intro C D hCQ hnt hnd hfinC
      have hDQ := hnd.1
      have hDnb : D ≠ CBot := next_ne_bot hCQ hnt hnd
      rcases zf_rep hZF C (R := Fwd) hFwdDef
        (fun x hx y₁ y₂ h₁ h₂ => (fwd_ex x h₁.1 (fun t => hnt ⟨x, hx, t⟩)).choose_spec.2 y₁ h₁ |>.trans
          ((fwd_ex x h₁.1 (fun t => hnt ⟨x, hx, t⟩)).choose_spec.2 y₂ h₂).symm)
        with ⟨Im, hIm⟩
      have hfinIm : IsVFin mem ω Im := vfin_rep hZF hω hfinC hFwdDef
        (fun x hx y₁ y₂ h₁ h₂ => (fwd_ex x h₁.1 (fun t => hnt ⟨x, hx, t⟩)).choose_spec.2 y₁ h₁ |>.trans
          ((fwd_ex x h₁.1 (fun t => hnt ⟨x, hx, t⟩)).choose_spec.2 y₂ h₂).symm) hIm
      -- Every y ∈ D \ Im satisfies InS y!
      rcases (memQ D).mp hDQ with ⟨d, hd, hDd⟩
      have hnbd : ¬ Bot d := fun hbd => hDnb (q_eq hDQ hCBotQ ((hDd d).mpr ⟨hd, eq0.1 d hd⟩)
        ((hCBot d).mpr ⟨hd, (bot_iff d hd).mp hbd⟩))
      rcases (in_ex d hd hnbd).2 with ⟨s₁, hs₁X, hds₁, his₁⟩
      have hs₁D : mem s₁ D := (hDd s₁).mpr ⟨hs₁X, hds₁⟩
      have rem_ins : ∀ y, mem y D → ¬ mem y Im → InS y := fun y hyD hny => by
        rcases (hDd y).mp hyD with ⟨hyX, hdy⟩
        have hnby : ¬ Bot y := fun hby => hnbd ((bot_iff d hd).mpr
          (eq0.2.2 b₀ y d hb₀X hyX hd ((bot_iff y hyX).mp hby) (eq0.2.1 d y hd hyX hdy)))
        refine ⟨hnby, ?_⟩
        rcases hnd.2 with ⟨x₀, y₀, hx₀C, hy₀D, hxy₀⟩ | ⟨hnof, _⟩
        swap
        · rcases (memQ C).mp hCQ with ⟨a, ha, hCa⟩
          rcases fwd_ex a ha (fun t => hnt ⟨a, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, t⟩) with ⟨b, hab, _⟩
          exact (hnof ⟨a, b, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, hab⟩).elim
        by_cases hoy : Odd y
        · refine Or.inr ⟨hoy, fun ⟨x, hxX, hxy, hyx⟩ => hny ((hIm y).mpr ⟨x, ?_, ?_⟩)⟩
          · have hnx : ¬ Odd x := fun ox =>
              ((link_flip 2 (Or.inr rfl) y x hyX hxX hxy.symm hyx).mp hoy) ox
            have hfx : Fwd x y := ⟨hxX, hyX, hxy.symm, Or.inr ⟨fun h => hnx ((odd_iff x hxX).mpr h), eq2.2.1 y x hyX hxX hyx⟩⟩
            have hyy₀ : r 0 y y₀ := eq0.2.2 y d y₀ hyX hd hxy₀.2.1 (eq0.2.1 d y hd hyX hdy) ((hDd y₀).mp hy₀D).2
            have hoy₀ : Odd y₀ := (odd_inv y y₀ hyX hxy₀.2.1 hyy₀).mp hoy
            have hr2₀ : r 2 x₀ y₀ := hxy₀.2.2.2.elim (fun t => ((fwd_flip x₀ y₀ hxy₀).mp ((odd_iff x₀ hxy₀.1).mpr t.1) hoy₀).elim) And.right
            have hxx₀ : r 0 x x₀ := coh2 y y₀ x x₀ hyX hxy₀.2.1 hxX hxy₀.1 hyy₀ hxy.symm hyx hxy₀.2.2.1 (eq2.2.1 x₀ y₀ hxy₀.1 hxy₀.2.1 hr2₀)
            rcases (memQ C).mp hCQ with ⟨a, ha, hCa⟩
            exact (hCa x).mpr ⟨hxX, eq0.2.2 a x₀ x ha hxy₀.1 hxX ((hCa x₀).mp hx₀C).2 (eq0.2.1 x x₀ hxX hxy₀.1 hxx₀)⟩
          · have hnx : ¬ r 3 x b₀ := fun h =>
              ((link_flip 2 (Or.inr rfl) y x hyX hxX hxy.symm hyx).mp hoy) ((odd_iff x hxX).mpr h)
            exact ⟨hxX, hyX, hxy.symm, Or.inr ⟨hnx, eq2.2.1 y x hyX hxX hyx⟩⟩
        · refine Or.inl ⟨hoy, fun ⟨x, hxX, hxy, hyx⟩ => hny ((hIm y).mpr ⟨x, ?_, ?_⟩)⟩
          · have ox : Odd x := by_contra fun hnx =>
              hoy (by_contra fun hny => hnx ((link_flip 1 (Or.inl rfl) x y hxX hyX hxy (eq1.2.1 y x hyX hxX hyx)).mpr hny))
            have hyy₀ : r 0 y y₀ := eq0.2.2 y d y₀ hyX hd hxy₀.2.1 (eq0.2.1 d y hd hyX hdy) ((hDd y₀).mp hy₀D).2
            have hny₀ : ¬ Odd y₀ := fun h => hoy ((odd_inv y y₀ hyX hxy₀.2.1 hyy₀).mpr h)
            have hr1₀ : r 1 x₀ y₀ := hxy₀.2.2.2.elim And.right fun t =>
              (t.1 ((odd_iff x₀ hxy₀.1).mp ((fwd_flip x₀ y₀ hxy₀).mpr hny₀))).elim
            have hxx₀ : r 0 x x₀ := coh1 y y₀ x x₀ hyX hxy₀.2.1 hxX hxy₀.1 hyy₀ hxy.symm hyx hxy₀.2.2.1 (eq1.2.1 x₀ y₀ hxy₀.1 hxy₀.2.1 hr1₀)
            rcases (memQ C).mp hCQ with ⟨a, ha, hCa⟩
            exact (hCa x).mpr ⟨hxX, eq0.2.2 a x₀ x ha hxy₀.1 hxX ((hCa x₀).mp hx₀C).2 (eq0.2.1 x x₀ hxX hxy₀.1 hxx₀)⟩
          · have ox : Odd x := by_contra fun hnx =>
              hoy (by_contra fun hny => hnx ((link_flip 1 (Or.inl rfl) x y hxX hyX hxy (eq1.2.1 y x hyX hxX hyx)).mpr hny))
            exact ⟨hxX, hyX, hxy.symm, Or.inl ⟨(odd_iff x hxX).mp ox, eq1.2.1 y x hyX hxX hyx⟩⟩
      -- Since D has at most 2 InS elements, D ⊆ ins s₂ (ins s₁ Im), hence D is V-finite!
      by_cases h2s : ∃ s₂, mem s₂ D ∧ InS s₂ ∧ s₂ ≠ s₁
      · rcases h2s with ⟨s₂, hs₂D, his₂, hsne⟩
        refine vfin_subset hZF hω (vfin_ins hZF hω (a := s₂) (vfin_ins hZF hω (a := s₁) hfinIm)) fun y hyD => ?_
        rw [mem_ins hZF, mem_ins hZF]
        by_cases hyI : mem y Im
        · exact Or.inl (Or.inl hyI)
        · have hiy := rem_ins y hyD hyI
          have hyX := ((hDd y).mp hyD).1
          have hs₁y : r 0 s₁ y := eq0.2.2 s₁ d y hs₁X hd hyX (eq0.2.1 d s₁ hd hs₁X hds₁) ((hDd y).mp hyD).2
          have hs₁₂ : r 0 s₁ s₂ := eq0.2.2 s₁ d s₂ hs₁X hd ((hDd s₂).mp hs₂D).1 (eq0.2.1 d s₁ hd hs₁X hds₁) ((hDd s₂).mp hs₂D).2
          rcases in_le2 s₁ s₂ y hs₁X ((hDd s₂).mp hs₂D).1 hyX hs₁₂ hs₁y his₁ his₂ hiy with e | e | e
          · exact (hsne e.symm).elim
          · exact Or.inl (Or.inr e.symm)
          · exact Or.inr e.symm
      · refine vfin_subset hZF hω (vfin_ins hZF hω (a := s₁) hfinIm) fun y hyD => ?_
        rw [mem_ins hZF]
        exact (Classical.em (mem y Im)).elim Or.inl fun hyI =>
          Or.inr (by_contra fun e => h2s ⟨y, hyD, rem_ins y hyD hyI, e⟩)
    -- Prove U_M = {x ∈ X : ∃ i ≤ M, ∃ C, Cseq(i) = C ∧ x ∈ C} is V-finite by ω-induction!
    have ufin : ∀ m, mem m ω → (mem m M ∨ m = M) →
        ∀ U, (∀ x, mem x U ↔ mem x X ∧ ∃ i C, (mem i m ∨ i = m) ∧ MapsTo mem Cseq i C ∧ mem x C) →
          IsVFin mem ω U :=
      omega_ind hZF hω
        (P := fun m => (mem m M ∨ m = M) →
          ∀ U, (∀ x, mem x U ↔ mem x X ∧ ∃ i C, (mem i m ∨ i = m) ∧ MapsTo mem Cseq i C ∧ mem x C) →
            IsVFin mem ω U)
        (isDef_imp (isDef_or (isDef_mem_const 0 M) (isDef_const 0 M))
          (isDef_all (isDef_imp (isDef_all (isDef_iff (isDef_mem 0 1)
            (isDef_and (isDef_mem_const 0 X)
              (isDef_ex (isDef_ex (isDef_and (isDef_or (isDef_mem 1 4) (isDef_eq 1 4))
                (isDef_and (isDef_withC Cseq (isDef_mapsTo 0 2 1)) (isDef_mem 2 0))))))))
            (isDef_isVFin ω 0))))
        (fun _ U hU => vfin_subset hZF hω hfinBot fun x hx => by
          rcases ((hU x).mp hx).2 with ⟨i, C, hi, hic, hxC⟩
          have ei : i = empV hZF := hi.elim (fun h => (not_mem_emp hZF i h).elim) id
          subst ei
          rwa [func_unique hZF hCs (emp_mem_omega hZF hω) hic hCs0] at hxC)
        (fun m hm ih hsmM U hU => by
          have hmM : mem m M := hsmM.elim
            (fun h => omega_trans hZF hω hMw h ((mem_succ hZF).mpr (Or.inr rfl)))
            (fun e => e ▸ (mem_succ hZF).mpr (Or.inr rfl))
          rcases zf_sep hZF X
            (P := fun x => ∃ i C, (mem i m ∨ i = m) ∧ MapsTo mem Cseq i C ∧ mem x C)
            (isDef_ex (isDef_ex (isDef_and (isDef_or (isDef_mem_const 1 m) (isDef_const 1 m))
              (isDef_and (isDef_withC Cseq (isDef_mapsTo 0 2 1)) (isDef_mem 2 0)))))
            with ⟨Um, hUm⟩
          have hfinUm : IsVFin mem ω Um := ih (Or.inl hmM) Um hUm
          rcases hCs.2 m hm with ⟨Cm, hCmQ, hmC, _⟩
          have hfinCm : IsVFin mem ω Cm := vfin_subset hZF hω hfinUm fun x hx =>
            (hUm x).mpr ⟨(mem_pow hZF).mp ((hQ Cm).mp hCmQ).1 x hx, m, Cm, Or.inr rfl, hmC, hx⟩
          have hntCm : ¬ CTop Cm := fun t => hMmin m hmM ⟨Cm, hmC, t⟩
          rcases hCss m Cm hm hmC with ⟨D, hnd, hsmD⟩
          have hfinD : IsVFin mem ω D := cfin_step Cm D hCmQ hntCm hnd hfinCm
          refine vfin_subset hZF hω (vfin_bunion hZF hω hfinUm hfinD) fun x hx => ?_
          rw [mem_bunion hZF]
          rcases (hU x).mp hx with ⟨hxX, i, C, his, hic, hxC⟩
          rcases his with his | rfl
          · exact Or.inl ((hUm x).mpr ⟨hxX, i, C, (mem_succ hZF).mp his, hic, hxC⟩)
          · rw [func_unique hZF hCs (succ_mem_omega hZF hω hm) hic hsmD] at hxC
            exact Or.inr hxC)
    rcases zf_sep hZF X
      (P := fun x => ∃ i C, (mem i M ∨ i = M) ∧ MapsTo mem Cseq i C ∧ mem x C)
      (isDef_ex (isDef_ex (isDef_and (isDef_or (isDef_mem_const 1 M) (isDef_const 1 M))
        (isDef_and (isDef_withC Cseq (isDef_mapsTo 0 2 1)) (isDef_mem 2 0)))))
      with ⟨UM, hUM⟩
    have hfinUM : IsVFin mem ω UM := ufin M hMw (Or.inr rfl) UM hUM
    -- Since X is infinite and UM is V-finite, pick x₀ ∈ X \ UM!
    have hx₀_ex : ∃ x₀, mem x₀ X ∧ ¬ mem x₀ UM := by
      by_contra h; push Not at h
      rcases vfin_subset hZF hω hfinUM h with ⟨n, g, hn, hg⟩
      exact hInf ⟨n, g, hn, hg⟩
    rcases hx₀_ex with ⟨x₀, hx₀X, hnx₀⟩
    rcases cl_ex x₀ hx₀X with ⟨D₀, _, hD₀⟩
    have hD₀Q : mem D₀ Q := (memQ D₀).mpr ⟨x₀, hx₀X, hD₀⟩
    rcases omega_rec hZF hω Q D₀ hD₀Q hNextDef next_tot with ⟨Dseq, hDs, hDs0, hDss⟩
    -- By ω-induction, Dseq(n) never equals Cseq(i) for any i ≤ M (so never CBot and never CTop!)
    have d_disj : ∀ n, mem n ω → ∀ i D C, (mem i M ∨ i = M) →
        MapsTo mem Dseq n D → MapsTo mem Cseq i C → D ≠ C :=
      omega_ind hZF hω
        (P := fun n => ∀ i D C, (mem i M ∨ i = M) →
          MapsTo mem Dseq n D → MapsTo mem Cseq i C → D ≠ C)
        (isDef_all (isDef_all (isDef_all
          (isDef_imp (isDef_or (isDef_mem_const 2 M) (isDef_const 2 M))
            (isDef_imp (isDef_withC Dseq (isDef_mapsTo 0 4 2))
              (isDef_imp (isDef_withC Cseq (isDef_mapsTo 0 3 1)) (isDef_not (isDef_eq 1 0))))))))
        (fun i D C hiM hD hC e => by
          have eD : D = D₀ := func_unique hZF hDs (emp_mem_omega hZF hω) hD hDs0
          exact hnx₀ ((hUM x₀).mpr ⟨hx₀X, i, C, hiM, hC, e ▸ eD ▸ (hD₀ x₀).mpr ⟨hx₀X, eq0.1 x₀ hx₀X⟩⟩))
        (fun n hn ih i D C hiM hD hC e => by
          rcases hDs.2 n hn with ⟨Dn, hDnQ, hnD, _⟩
          have hntDn : ¬ CTop Dn := fun t =>
            ih M Dn CT (Or.inr rfl) hnD hMCT (ctop_eq hDnQ t)
          rcases hDss n Dn hn hnD with ⟨D', hnd, hsnD'⟩
          have eD' : D' = C := (func_unique hZF hDs (succ_mem_omega hZF hω hn) hsnD' hD).trans e
          subst eD'
          have hiw : mem i ω := hiM.elim (omega_mem_omega hZF hω hMw) (fun ei => ei ▸ hMw)
          rcases omega_cases hZF hω hiw with rfl | ⟨i', hi', rfl⟩
          · exact next_ne_bot hDnQ hntDn hnd (func_unique hZF hCs hiw hC hCs0)
          · have hi'M : mem i' M := hiM.elim
              (fun h => omega_trans hZF hω hMw h ((mem_succ hZF).mpr (Or.inr rfl)))
              (fun ei => ei ▸ (mem_succ hZF).mpr (Or.inr rfl))
            rcases hCs.2 i' hi' with ⟨Ci', hCi'Q, hi'C, _⟩
            have hntCi' : ¬ CTop Ci' := fun t => hMmin i' hi'M ⟨Ci', hi'C, t⟩
            rcases hCss i' Ci' hi' hi'C with ⟨C', hnc, hsi'C'⟩
            have eC' : C' = D' := func_unique hZF hCs hiw hsi'C' hC
            exact ih i' Dn Ci' (Or.inl hi'M) hnD hi'C (next_inj hDnQ hCi'Q hntDn hntCi' hnd (eC' ▸ hnc)))
    have d_nbot : ∀ n D, mem n ω → MapsTo mem Dseq n D → D ≠ CBot := fun n D hn hD =>
      d_disj n hn (empV hZF) D CBot ((emp_le_omega hZF hω hMw).imp id Eq.symm) hD hCs0
    have d_ntop : ∀ n D, mem n ω → MapsTo mem Dseq n D → ¬ CTop D := fun n D hn hD ht => by
      have hDQ : mem D Q := by rcases hDs.2 n hn with ⟨q, hq, _, hu⟩; exact hu D hD ▸ hq
      exact d_disj n hn M D CT (Or.inr rfl) hD hMCT (ctop_eq hDQ ht)
    -- Either Dseq is injective (ray → ω ↪ X) or Dseq has a cycle Dseq(j) = Dseq(m) with j ∈ m!
    by_cases hCyc : ∃ j m D, mem j ω ∧ mem m ω ∧ mem j m ∧ MapsTo mem Dseq j D ∧ MapsTo mem Dseq m D
    · rcases hCyc with ⟨j₀, m₀, Dj₀, hj₀, hm₀, hjm₀, hDj₀, hDm₀⟩
      -- Any class D = Dseq(n) flips parity under NextC, so m₀ ≠ succ j₀!
      have d_step_pair : ∀ n D₁ D₂, mem n ω → MapsTo mem Dseq n D₁ →
          MapsTo mem Dseq (succV hZF n) D₂ → NextC D₁ D₂ := fun n D₁ D₂ hn h₁ h₂ => by
        rcases hDss n D₁ hn h₁ with ⟨D', hnd, hsn⟩
        rwa [func_unique hZF hDs (succ_mem_omega hZF hω hn) hsn h₂] at hnd
      have hm_ne_sj : succV hZF j₀ ≠ m₀ := fun es => by
        have hnd := d_step_pair j₀ Dj₀ Dj₀ hj₀ hDj₀ (es.symm ▸ hDm₀)
        have hDQ : mem Dj₀ Q := hnd.1
        rcases hnd.2 with ⟨x, y, hx, hy, hxy⟩ | ⟨hnof, _⟩
        · rcases (memQ Dj₀).mp hDQ with ⟨a, ha, hCa⟩
          have hxy0 : r 0 x y := eq0.2.2 x a y hxy.1 ha hxy.2.1
            (eq0.2.1 a x ha hxy.1 ((hCa x).mp hx).2) ((hCa y).mp hy).2
          have e1 := odd_inv x y hxy.1 hxy.2.1 hxy0
          have e2 := fwd_flip x y hxy
          tauto
        · rcases (memQ Dj₀).mp hDQ with ⟨a, ha, hCa⟩
          rcases fwd_ex a ha (fun t => d_ntop j₀ Dj₀ hj₀ hDj₀ ⟨a, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, t⟩) with ⟨b, hab, _⟩
          exact hnof ⟨a, b, (hCa a).mpr ⟨ha, eq0.1 a ha⟩, hab⟩
      -- Hence Dj₀ ≠ Dseq(succ j₀), so at least one of (j₀, m₀) or (succ j₀, succ m₀) has an InS element
      -- (in fact every non-Bot class has an InS element s* ∉ range(Fwd)!! We don't even need uniqueness of s*!!)
      have hDjQ : mem Dj₀ Q := by rcases hDs.2 j₀ hj₀ with ⟨q, hq, _, hu⟩; exact hu Dj₀ hDj₀ ▸ hq
      rcases (memQ Dj₀).mp hDjQ with ⟨a₀, ha₀, hDa₀⟩
      have hnba₀ : ¬ Bot a₀ := fun h => d_nbot j₀ Dj₀ hj₀ hDj₀
        (q_eq hDjQ hCBotQ ((hDa₀ a₀).mpr ⟨ha₀, eq0.1 a₀ ha₀⟩) ((hCBot a₀).mpr ⟨ha₀, (bot_iff a₀ ha₀).mp h⟩))
      rcases (in_ex a₀ ha₀ hnba₀).2 with ⟨s₀, hs₀X, has₀, his₀⟩
      have hs₀D : mem s₀ Dj₀ := (hDa₀ s₀).mpr ⟨hs₀X, has₀⟩
      -- Note every x ∈ X with ¬Top x has a unique Fwd-partner; compose Fwd around the cycle (m₀ steps from j₀)!
      -- Even simpler: total function stepX : X → X sending non-Top x to Fwd(x) and Top x to x!
      rcases mk_func hZF X X
        (R := fun x y => Fwd x y ∨ ((¬ ∃ w, Fwd x w) ∧ y = x))
        (isDef_or hFwdDef (isDef_and (isDef_not (isDef_ex (isDef_comp (Fin.cases 0 (fun _ => 2)) hFwdDef)))
          (isDef_eq 0 1)))
        (fun x hx => by
          by_cases hfx : ∃ w, Fwd x w
          · rcases hfx with ⟨y, hxy⟩
            have hnt : ¬ Top x := fun ht => by
              rcases hxy with ⟨_, hy, hn, ⟨o, r1⟩ | ⟨e, r2⟩⟩
              · exact ht.elim (fun t => t.2 ⟨y, hy, hn, r1⟩) (fun t => t.1 ((odd_iff x hx).mpr o))
              · exact ht.elim (fun t => e ((odd_iff x hx).mp t.1)) (fun t => t.2 ⟨y, hy, hn, r2⟩)
            rcases fwd_ex x hx hnt with ⟨y₀, hxy₀, hu⟩
            exact ⟨y₀, hxy₀.2.1, Or.inl hxy₀, fun y' hy' =>
              hy'.elim (hu y') fun t => (t.1 ⟨y₀, hxy₀⟩).elim⟩
          · exact ⟨x, hx, Or.inr ⟨hfx, rfl⟩, fun y' hy' =>
              hy'.elim (fun t => (hfx ⟨y', t⟩).elim) And.right⟩)
        with ⟨stX, hstX, hmst⟩
      -- Define f : ω → X directly by ω-recursion: f(0) = s₀, f(succ n) = stX(f(n))!!
      -- Since Dseq(j₀ + k) is NEVER Top (in fact periodic of period m₀ - j₀!), every step is Fwd (injective!),
      -- and f(n) ∈ Dseq(j₀) with n > 0 means f(n) = Fwd(f(n-1)), so f(n) ≠ s₀ (since InS s₀)!!
      let _ := hm_ne_sj
      rcases omega_rec hZF hω X s₀ hs₀X (Step := fun x y => MapsTo mem stX x y)
        (isDef_withC stX (isDef_mapsTo 0 2 1))
        (fun x hx => by rcases hstX.2 x hx with ⟨y, hy, hxy, hu⟩; exact ⟨y, hy, hxy, hu⟩)
        with ⟨f, hf, hf0, hfs⟩
      -- By ω-induction on n: f(n) ∈ some D with Dseq(k) = D (k ∈ ω), hence ¬Top(f(n))!
      have f_in_d : ∀ n x, mem n ω → MapsTo mem f n x →
          ∃ k D, mem k ω ∧ MapsTo mem Dseq k D ∧ mem x D := by
        have ind := omega_ind hZF hω
          (P := fun n => ∀ x, MapsTo mem f n x → ∃ k D, mem k ω ∧ MapsTo mem Dseq k D ∧ mem x D)
          (isDef_all (isDef_imp (isDef_withC f (isDef_mapsTo 0 2 1))
            (isDef_ex (isDef_ex (isDef_and (isDef_mem_const 1 ω)
              (isDef_and (isDef_withC Dseq (isDef_mapsTo 0 2 1)) (isDef_mem 2 0)))))))
          (fun x hx => by
            rw [func_unique hZF hf (emp_mem_omega hZF hω) hx hf0]
            exact ⟨j₀, Dj₀, hj₀, hDj₀, hs₀D⟩)
          (fun n hn ih x hx => by
            rcases hf.2 n hn with ⟨u, huX, hnu, _⟩
            rcases ih u hnu with ⟨k, D, hk, hkD, huD⟩
            have hntu : ¬ Top u := fun t => d_ntop k D hk hkD ⟨u, huD, t⟩
            rcases fwd_ex u huX hntu with ⟨v, huv, _⟩
            rcases hfs n u hn hnu with ⟨v', hstv, hsnv⟩
            have ev : x = v := (func_unique hZF hf (succ_mem_omega hZF hω hn) hx hsnv).trans
              (func_unique hZF hstX huX hstv ((hmst u v).mpr ⟨huX, Or.inl huv⟩))
            subst ev
            rcases hDss k D hk hkD with ⟨D', hnd, hskD'⟩
            have hDQ : mem D Q := by rcases hDs.2 k hk with ⟨q, hq, _, hu⟩; exact hu D hkD ▸ hq
            rcases hnd.2 with ⟨x₁, y₁, hx₁D, hy₁D', hf₁⟩ | ⟨hnof, _⟩
            · rcases (memQ D).mp hDQ with ⟨a, ha, hDa⟩
              rcases (memQ D').mp hnd.1 with ⟨b, hb, hD'b⟩
              have hux₁ : r 0 x₁ u := eq0.2.2 x₁ a u hf₁.1 ha huX
                (eq0.2.1 a x₁ ha hf₁.1 ((hDa x₁).mp hx₁D).2) ((hDa u).mp huD).2
              exact ⟨succV hZF k, D', succ_mem_omega hZF hω hk, hskD',
                (hD'b x).mpr ⟨huv.2.1, eq0.2.2 b y₁ x hb hf₁.2.1 huv.2.1 ((hD'b y₁).mp hy₁D').2
                  (fwd_coh x₁ u y₁ x hux₁ hf₁ huv)⟩⟩
            · exact (hnof ⟨u, x, huD, huv⟩).elim)
        exact fun n x ht hx => ind n ht x hx
      have f_step_fwd : ∀ n u v, mem n ω → MapsTo mem f n u → MapsTo mem f (succV hZF n) v →
          Fwd u v := fun n u v hn hu hv => by
        rcases f_in_d n u hn hu with ⟨k, D, hk, hkD, huD⟩
        have huX : mem u X := by rcases hf.2 n hn with ⟨b, hb, _, h⟩; exact h u hu ▸ hb
        rcases fwd_ex u huX (fun t => d_ntop k D hk hkD ⟨u, huD, t⟩) with ⟨w, huw, _⟩
        rcases hfs n u hn hu with ⟨v', hstv, hsnv⟩
        have ev : v = w := (func_unique hZF hf (succ_mem_omega hZF hω hn) hv hsnv).trans
          (func_unique hZF hstX huX hstv ((hmst u w).mpr ⟨huX, Or.inl huw⟩))
        exact ev ▸ huw
      -- f is injective by ω-induction! (f(0) = s₀ cannot equal f(succ m) = Fwd(f(m)) since InS s₀;
      -- and f(succ n₁) = f(succ n₂) implies f(n₁) = f(n₂) by fwd_inj!)
      have f_inj : ∀ n₁ n₂ x, mem n₁ ω → mem n₂ ω → MapsTo mem f n₁ x → MapsTo mem f n₂ x → n₁ = n₂ := by
        have ind := omega_ind hZF hω
          (P := fun n₁ => ∀ n₂ x, mem n₂ ω → MapsTo mem f n₁ x → MapsTo mem f n₂ x → n₁ = n₂)
          (isDef_all (isDef_all (isDef_imp (isDef_mem_const 1 ω)
            (isDef_imp (isDef_withC f (isDef_mapsTo 0 3 1))
              (isDef_imp (isDef_withC f (isDef_mapsTo 0 2 1)) (isDef_eq 2 1))))))
          (fun n₂ x hn₂ h₁ h₂ => by
            have ex : x = s₀ := func_unique hZF hf (emp_mem_omega hZF hω) h₁ hf0
            rcases omega_cases hZF hω hn₂ with rfl | ⟨k, hk, rfl⟩
            · rfl
            · rcases hf.2 k hk with ⟨u, _, hku, _⟩
              exact (fwd_not_inS u s₀ (ex ▸ f_step_fwd k u x hk hku h₂) his₀).elim)
          (fun n₁ hn₁ ih n₂ x hn₂ h₁ h₂ => by
            rcases hf.2 n₁ hn₁ with ⟨u₁, _, hnu₁, _⟩
            have hfw₁ := f_step_fwd n₁ u₁ x hn₁ hnu₁ h₁
            rcases omega_cases hZF hω hn₂ with rfl | ⟨n₂', hn₂', rfl⟩
            · have ex : x = s₀ := func_unique hZF hf hn₂ h₂ hf0
              exact (fwd_not_inS u₁ s₀ (ex ▸ hfw₁) his₀).elim
            · rcases hf.2 n₂' hn₂' with ⟨u₂, _, hnu₂, _⟩
              have hfw₂ := f_step_fwd n₂' u₂ x hn₂' hnu₂ h₂
              have eu : u₁ = u₂ := fwd_inj u₁ u₂ x hfw₁ hfw₂
              rw [ih n₂' u₁ hn₂' hnu₁ (eu ▸ hnu₂)])
        exact fun n₁ n₂ x hn₁ hn₂ h₁ h₂ => ind n₁ hn₁ n₂ x hn₂ h₁ h₂
      let _ := hjm₀; let _ := hm₀
      exact ⟨f, hf, fun n₁ n₂ x hn₁ hn₂ h₁ h₂ => f_inj n₁ n₂ x hn₁ hn₂ h₁ h₂⟩
    · -- Dseq is injective!
      refine inj_of_ray Dseq hDs d_nbot fun n₁ n₂ D hn₁ hn₂ h₁ h₂ => ?_
      rcases omega_trichotomy hZF hω hn₁ hn₂ with h | h | h
      · exact (hCyc ⟨n₁, n₂, D, hn₁, hn₂, h, h₁, h₂⟩).elim
      · exact h
      · exact (hCyc ⟨n₂, n₁, D, hn₂, hn₁, h, h₂, h₁⟩).elim
  · -- Case 1: Cseq never hits Top! Shift by 1 so Cseq'(n) = Cseq(succ n) ≠ CBot, injective!
    have cs_ntop : ∀ n C, mem n ω → MapsTo mem Cseq n C → ¬ CTop C :=
      fun n C hn hc ht => hHit ⟨n, C, hn, hc, ht⟩
    have cs_inj : ∀ n₁ n₂ C, mem n₁ ω → mem n₂ ω → MapsTo mem Cseq n₁ C → MapsTo mem Cseq n₂ C → n₁ = n₂ := by
      have ind := omega_ind hZF hω
        (P := fun n₁ => ∀ n₂ C, mem n₂ ω → MapsTo mem Cseq n₁ C → MapsTo mem Cseq n₂ C → n₁ = n₂)
        (isDef_all (isDef_all (isDef_imp (isDef_mem_const 1 ω)
          (isDef_imp (isDef_withC Cseq (isDef_mapsTo 0 3 1))
            (isDef_imp (isDef_withC Cseq (isDef_mapsTo 0 2 1)) (isDef_eq 2 1))))))
        (fun n₂ C hn₂ h₁ h₂ => by
          have eC : C = CBot := func_unique hZF hCs (emp_mem_omega hZF hω) h₁ hCs0
          rcases omega_cases hZF hω hn₂ with rfl | ⟨k, hk, rfl⟩
          · rfl
          · rcases hCs.2 k hk with ⟨Ck, hCkQ, hkC, _⟩
            rcases hCss k Ck hk hkC with ⟨D, hnd, hskD⟩
            exact (next_ne_bot hCkQ (cs_ntop k Ck hk hkC) hnd
              ((func_unique hZF hCs hn₂ hskD h₂).trans eC)).elim)
        (fun n₁ hn₁ ih n₂ C hn₂ h₁ h₂ => by
          rcases hCs.2 n₁ hn₁ with ⟨C₁, hC₁Q, hn₁C, _⟩
          rcases hCss n₁ C₁ hn₁ hn₁C with ⟨D₁, hnd₁, hs₁D⟩
          have eD₁ : D₁ = C := func_unique hZF hCs (succ_mem_omega hZF hω hn₁) hs₁D h₁
          rcases omega_cases hZF hω hn₂ with rfl | ⟨n₂', hn₂', rfl⟩
          · exact (next_ne_bot hC₁Q (cs_ntop n₁ C₁ hn₁ hn₁C) hnd₁
              (eD₁.trans (func_unique hZF hCs hn₂ h₂ hCs0))).elim
          · rcases hCs.2 n₂' hn₂' with ⟨C₂, hC₂Q, hn₂C, _⟩
            rcases hCss n₂' C₂ hn₂' hn₂C with ⟨D₂, hnd₂, hs₂D⟩
            have eD₂ : D₂ = C := func_unique hZF hCs hn₂ hs₂D h₂
            have eC : C₁ = C₂ := next_inj hC₁Q hC₂Q (cs_ntop n₁ C₁ hn₁ hn₁C)
              (cs_ntop n₂' C₂ hn₂' hn₂C) (eD₁ ▸ hnd₁) (eD₂ ▸ hnd₂)
            rw [ih n₂' C₁ hn₂' hn₁C (eC ▸ hn₂C)])
      exact fun n₁ n₂ C hn₁ hn₂ h₁ h₂ => ind n₁ hn₁ n₂ C hn₂ h₁ h₂
    rcases mk_func hZF ω Q (R := fun n C => ∃ s, IsSucc mem n s ∧ MapsTo mem Cseq s C)
      (isDef_ex (isDef_and (isDef_isSucc 2 0) (isDef_withC Cseq (isDef_mapsTo 0 1 2))))
      (fun n hn => by
        rcases hCs.2 (succV hZF n) (succ_mem_omega hZF hω hn) with ⟨C, hCQ, hsc, huc⟩
        exact ⟨C, hCQ, ⟨_, (isSucc_iff hZF).mpr rfl, hsc⟩, fun C' ⟨s, hs, hsc'⟩ =>
          huc C' ((isSucc_iff hZF).mp hs ▸ hsc')⟩)
      with ⟨g, hg, hmg⟩
    refine inj_of_ray g hg (fun n C hn hnc => ?_) (fun n₁ n₂ C hn₁ hn₂ h₁ h₂ => ?_)
    · rcases ((hmg n C).mp hnc).2 with ⟨s, hs, hsc⟩
      rw [isSucc_iff hZF] at hs; subst hs
      rcases hCs.2 n hn with ⟨Cn, hCnQ, hnC, _⟩
      rcases hCss n Cn hn hnC with ⟨D, hnd, hsD⟩
      exact next_ne_bot hCnQ (cs_ntop n Cn hn hnC)
        (func_unique hZF hCs (succ_mem_omega hZF hω hn) hsD hsc ▸ hnd)
    · rcases ((hmg n₁ C).mp h₁).2 with ⟨s₁, hs₁, hsc₁⟩
      rcases ((hmg n₂ C).mp h₂).2 with ⟨s₂, hs₂, hsc₂⟩
      rw [isSucc_iff hZF] at hs₁ hs₂; subst hs₁; subst hs₂
      exact succ_inj hZF (cs_inj _ _ C (succ_mem_omega hZF hω hn₁) (succ_mem_omega hZF hω hn₂) hsc₁ hsc₂)

-- Final Assembly: ZF refutes the existence of any infinite Γ_{er}-species-reflecting set!
theorem no_gammaEr_species_reflecting :
    ¬ ∃ (V : Type) (mem : V → V → Prop),
      ModelsZF mem ∧
      ∃ ω X F : V,
        IsOmega mem ω ∧
        IsInfiniteSet mem ω X ∧
        IsFrechetFilter mem ω F ∧
        IsGammaErSpeciesReflecting mem ω X F := by
  rintro ⟨V, mem, hZF, ω, X, F, hω, hInf, hF, hRefl⟩
  have hDF : ¬ ∃ f, IsInjFunc mem f ω X := dedekind_finite_of_reflect hZF hω hInf hF hRefl
  -- If M_X(lambdaEr) were empty, then |M_X(lambdaEr)| ≤ |M_X(⊥)| = 0, contradicting
  -- |M_n(lambdaEr)| ≥ 1 > 0 = |M_n(⊥)| for all n ≥ 3!
  have bot_empty : ∀ A M, IsIsoTypeSet mem A (.bot : RelSentence 0) M → IsEmpty mem M :=
    fun _ _ hM c hc => by rcases (hM c).mp hc with ⟨_, ⟨_, _, h⟩, _⟩; exact h
  have hModX : ∃ u, IsModelOn mem X lambdaEr u := by
    by_contra hno
    have hleX : ∀ M₁ M₂, IsIsoTypeSet mem X lambdaEr M₁ →
        IsIsoTypeSet mem X (.bot : RelSentence 0) M₂ → CardLE mem M₁ M₂ := by
      intro M₁ M₂ hM₁ hM₂
      have e₁ : M₁ = empV hZF := eq_emp hZF fun c hc => by
        rcases (hM₁ c).mp hc with ⟨u, hu, _⟩; exact hno ⟨u, hu⟩
      have e₂ : M₂ = empV hZF := eq_emp hZF (bot_empty X M₂ hM₂)
      rw [e₁, e₂]; exact ⟨_, (bij_id hZF (empV hZF)).choose_spec.1.1⟩
    rcases (reflect_cardLE hZF hω hRefl lambdaEr_in bot_in).mp hleX with ⟨S, hS, hSF⟩
    let n3 := succV hZF (succV hZF (succV hZF (empV hZF)))
    have hn3 : mem n3 ω :=
      succ_mem_omega hZF hω (succ_mem_omega hZF hω (succ_mem_omega hZF hω (emp_mem_omega hZF hω)))
    refine frechet_not_mem hZF hF hn3 (fun n hnS h3n => ?_) hSF
    rcases (hS n).mp hnS with ⟨hn, M₁, M₂, hM₁, hM₂, g, hg⟩
    rcases lambdaEr_fin_nonempty hZF hω n hn h3n with ⟨u, hu⟩
    rcases isoClass_ex hZF n lambdaEr u with ⟨c, hc⟩
    rcases hg.1.2 c ((hM₁ c).mpr ⟨u, hu, hc⟩) with ⟨d, hd, _⟩
    exact bot_empty n M₂ hM₂ d hd
  rcases hModX with ⟨u, hu⟩
  exact hDF (dedekind_infinite_of_lambdaEr hZF hω hInf hu)

end GammaErLogic

end Mo424229Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424229.main) :=
  Mo424229Proof.no_gammaEr_species_reflecting
