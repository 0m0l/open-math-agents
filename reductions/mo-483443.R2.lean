import OMAStatements.S_mo_483443
import Mathlib.Computability.RE
import Mathlib.ModelTheory.Satisfiability

-- Reduction mo-483443.R2 of Is there a decidable theory of arithmetic with a non-collapsing quantifier hierarchy?
-- Credit: @Shoomie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_483443_R2

open FirstOrder OMA.S_mo_483443

/-- Any finite-language structure on `ℕ` admitting a complete, recursively enumerable
subtheory has a computable complete theory (by decoding sentence codes and dovetailing
proof search against completeness). -/
def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) (M : L.Structure ℕ),
    letI : L.Structure ℕ := M
    Finite (Σ k, L.Functions k) →
    Finite (Σ k, L.Relations k) →
    ∀ (T : L.Theory)
      (functionId : (k : ℕ) → L.Functions k → ℕ)
      (relationId : (k : ℕ) → L.Relations k → ℕ),
      (∀ k, Function.Injective (functionId k)) →
      (∀ k, Function.Injective (relationId k)) →
      ℕ ⊨ T →
      T.IsComplete →
      REPred (fun code : List ℕ => ∃ φ ∈ T, sentenceCode functionId relationId φ = code) →
      hasComputableCompleteTheory M

/-- Existence of a finite-language expansion of `(ℕ; +)` with a complete r.e. axiomatization
`T` such that, for every `n : ℕ`, some prenex unary formula of exact quantifier-block rank `n`
(with free variable `0`) separates two elements `a, b` of some model `N ⊨ T` that are
indistinguishable in the `(n - 1)`-block alternation Ehrenfeucht-Fraïssé game (both `∀`-first
and `∃`-first directions `a → b`). -/
def H2 : Prop :=
  ∃ (L : FirstOrder.Language.{0, 0}) (add : L.Functions 2) (M : L.Structure ℕ),
    letI : L.Structure ℕ := M
    Finite (Σ k, L.Functions k) ∧
    Finite (Σ k, L.Relations k) ∧
    (∀ a : Fin 2 → ℕ, M.funMap add a = a 0 + a 1) ∧
    ∃ (T : L.Theory)
      (functionId : (k : ℕ) → L.Functions k → ℕ)
      (relationId : (k : ℕ) → L.Relations k → ℕ),
      (∀ k, Function.Injective (functionId k)) ∧
      (∀ k, Function.Injective (relationId k)) ∧
      ℕ ⊨ T ∧
      T.IsComplete ∧
      REPred (fun code : List ℕ => ∃ φ ∈ T, sentenceCode functionId relationId φ = code) ∧
      ∀ n : ℕ, ∃ (φ : L.Formula (Fin 1)) (X : Type) (N : L.Structure X) (a b : X),
        letI : L.Structure X := N
        (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
        X ⊨ T ∧ (φ.Realize fun _ => a) ∧ ¬ (φ.Realize fun _ => b) ∧
        ∀ r : ℕ, n = r + 1 →
          let atEq := fun {k : ℕ} (u v : Fin k → X) =>
            (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
              t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
              t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
            (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
          let game := Nat.rec
            (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
            (fun _ _ u v => atEq u v)
            (fun _ ih startAll k u v =>
              if startAll then
                ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
                  ih false (k + m) (Fin.append u z) (Fin.append v w)
              else
                ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
                  ih true (k + m) (Fin.append u z) (Fin.append v w))
          game r true 0 Fin.elim0 Fin.elim0 ∧ game r false 0 Fin.elim0 Fin.elim0

section

private lemma atEq_iff_isQF {L : FirstOrder.Language.{0, 0}} {X : Type} [N : L.Structure X]
    {a b : X} {k : ℕ} {u v : Fin k → X}
    (hat :
      (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
        t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
        t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
      (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
        N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
        N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v))))
    {ψ : L.BoundedFormula (Fin 1) k} (hψ : ψ.IsQF) :
    ψ.Realize (fun _ => a) u ↔ ψ.Realize (fun _ => b) v := by
  induction hψ with
  | falsum => rfl
  | of_isAtomic ha =>
      cases ha with
      | equal t₁ t₂ => exact hat.1 t₁ t₂
      | rel rel ts => exact hat.2 _ rel ts
  | imp _ _ ih₁ ih₂ =>
      simp only [FirstOrder.Language.BoundedFormula.realize_imp, ih₁, ih₂]

private lemma game_to_atEq {L : FirstOrder.Language.{0, 0}} {X : Type} [N : L.Structure X]
    {a b : X} :
    ∀ (r : ℕ) (startAll : Bool) {k : ℕ} {u v : Fin k → X},
      (Nat.rec
        (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
        (fun _ k u v =>
          (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
            t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
            t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
          (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
            N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
            N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v))))
        (fun _ ih startAll k u v =>
          if startAll then
            ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
              ih false (k + m) (Fin.append u z) (Fin.append v w)
          else
            ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
              ih true (k + m) (Fin.append u z) (Fin.append v w))
        r startAll k u v) →
      (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
        t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
        t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
      (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
        N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
        N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v))) := by
  intro r
  induction r with
  | zero =>
      intro _ _ _ _ h
      exact h
  | succ s ih =>
      intro startAll k u v h
      have hres :
          (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin (k + 0)),
            t₁.realize (Sum.elim (fun _ => a) (Fin.append u Fin.elim0)) =
              t₂.realize (Sum.elim (fun _ => a) (Fin.append u Fin.elim0)) ↔
            t₁.realize (Sum.elim (fun _ => b) (Fin.append v Fin.elim0)) =
              t₂.realize (Sum.elim (fun _ => b) (Fin.append v Fin.elim0))) ∧
          (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin (k + 0))),
            N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) (Fin.append u Fin.elim0))) ↔
            N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) (Fin.append v Fin.elim0)))) := by
        cases startAll with
        | true =>
            obtain ⟨z, hz⟩ := h 0 Fin.elim0
            have hz' : z = Fin.elim0 := funext fun i => i.elim0
            subst hz'
            exact ih false hz
        | false =>
            obtain ⟨w, hw⟩ := h 0 Fin.elim0
            have hw' : w = Fin.elim0 := funext fun i => i.elim0
            subst hw'
            exact ih true hw
      have hu : Fin.append u (Fin.elim0 : Fin 0 → X) = u := by
        funext i
        have hi : i = Fin.castAdd 0 i := Fin.ext (by simp)
        calc Fin.append u (Fin.elim0 : Fin 0 → X) i
            = Fin.append u (Fin.elim0 : Fin 0 → X) (Fin.castAdd 0 i) := by rw [← hi]
          _ = u i := Fin.append_left u Fin.elim0 i
      have hv : Fin.append v (Fin.elim0 : Fin 0 → X) = v := by
        funext i
        have hi : i = Fin.castAdd 0 i := Fin.ext (by simp)
        calc Fin.append v (Fin.elim0 : Fin 0 → X) i
            = Fin.append v (Fin.elim0 : Fin 0 → X) (Fin.castAdd 0 i) := by rw [← hi]
          _ = v i := Fin.append_left v Fin.elim0 i
      change (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
        t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
        t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
        (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
          N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
          N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
      rw [hu, hv] at hres
      exact hres

private lemma fin_append_snoc_eq {X : Type} {k m : ℕ} (u : Fin k → X) (x : X) (z : Fin m → X) :
    Fin.append (Fin.snoc u x) z =
      fun i : Fin (k + 1 + m) =>
        Fin.append u (Fin.cons x z) (i.cast (by omega)) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
      induction j using Fin.lastCases with
      | last =>
          simp only [Fin.append_left, Fin.snoc_last]
          have : (Fin.castAdd m (Fin.last k)).cast (by omega : k + 1 + m = k + (m + 1)) =
              Fin.natAdd k (0 : Fin (m + 1)) := by
            ext; simp
          rw [this, Fin.append_right, Fin.cons_zero]
      | cast j' =>
          simp only [Fin.append_left, Fin.snoc_castSucc]
          have : (Fin.castAdd m j'.castSucc).cast (by omega : k + 1 + m = k + (m + 1)) =
              Fin.castAdd (m + 1) j' := by
            ext; simp
          rw [this, Fin.append_left]
  | right j =>
      simp only [Fin.append_right]
      have : (Fin.natAdd (k + 1) j).cast (by omega : k + 1 + m = k + (m + 1)) =
          Fin.natAdd k j.succ := by
        ext; simp [Nat.add_left_comm, Nat.add_comm]
      rw [this, Fin.append_right, Fin.cons_succ]

private lemma cast_realize {L : FirstOrder.Language.{0, 0}} {X : Type} [N : L.Structure X]
    {α : Type} {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (φ : L.BoundedFormula α k₁) (v : α → X) (u : Fin k₂ → X) :
    (φ.castLE h.le).Realize v u ↔ φ.Realize v (fun i => u (i.cast h)) := by
  subst h
  have : φ.castLE (le_refl k₁) = φ := by simp
  rw [this]
  rfl

private lemma quantifierBlocks_castLE {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (prev : Option Quantifier)
    (φ : L.BoundedFormula α k₁) :
    quantifierBlocks prev (φ.castLE h.le) = quantifierBlocks prev φ := by
  subst h
  simp

private lemma isPrenex_castLE {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (φ : L.BoundedFormula α k₁) :
    (φ.castLE h.le).IsPrenex ↔ φ.IsPrenex := by
  subst h
  simp

private lemma castLE_ne_all {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {φ : L.BoundedFormula α k₁}
    (hnot : ∀ θ, φ ≠ .all θ) : ∀ θ, φ.castLE h.le ≠ .all θ := by
  subst h
  simpa using hnot

private lemma castLE_ne_ex {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {φ : L.BoundedFormula α k₁}
    (hnot : ∀ θ, φ ≠ .ex θ) : ∀ θ, φ.castLE h.le ≠ .ex θ := by
  subst h
  simpa using hnot

private lemma quantifierBlocks_none_of_not_all {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k : ℕ} {φ : L.BoundedFormula α k} (hnot : ∀ χ, φ ≠ .all χ) :
    quantifierBlocks (some .universal) φ = quantifierBlocks none φ := by
  cases φ with
  | falsum => simp [quantifierBlocks]
  | equal _ _ => simp [quantifierBlocks]
  | rel _ _ => simp [quantifierBlocks]
  | all χ => exact absurd rfl (hnot χ)
  | imp φ₁ φ₂ =>
      cases φ₁ with
      | all φ₁' =>
          cases φ₁' with
          | imp φ₁'' φ₁''' =>
              cases φ₁''' with
              | falsum =>
                  cases φ₂ with
                  | falsum => simp [quantifierBlocks]
                  | _ => simp [quantifierBlocks]
              | _ => simp [quantifierBlocks]
          | _ => simp [quantifierBlocks]
      | _ => simp [quantifierBlocks]

private lemma quantifierBlocks_none_of_not_ex {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k : ℕ} {φ : L.BoundedFormula α k} (hnot : ∀ χ, φ ≠ .ex χ) :
    quantifierBlocks (some .existential) φ = quantifierBlocks none φ := by
  cases φ with
  | falsum => simp [quantifierBlocks]
  | equal _ _ => simp [quantifierBlocks]
  | rel _ _ => simp [quantifierBlocks]
  | all χ => simp [quantifierBlocks]
  | imp φ₁ φ₂ =>
      cases φ₁ with
      | all φ₁' =>
          cases φ₁' with
          | imp φ₁'' φ₁''' =>
              cases φ₁''' with
              | falsum =>
                  cases φ₂ with
                  | falsum => exact absurd rfl (hnot φ₁'')
                  | _ => simp [quantifierBlocks]
              | _ => simp [quantifierBlocks]
          | _ => simp [quantifierBlocks]
      | _ => simp [quantifierBlocks]

private lemma isPrenex_cases {L : FirstOrder.Language.{0, 0}} {α : Type}
    {k : ℕ} {φ : L.BoundedFormula α k} (h : φ.IsPrenex) :
    φ.IsQF ∨
    (∃ χ : L.BoundedFormula α (k + 1), χ.IsPrenex ∧ φ = .all χ) ∨
    (∃ χ : L.BoundedFormula α (k + 1), χ.IsPrenex ∧ φ = .ex χ) := by
  cases h with
  | of_isQF hqf => exact Or.inl hqf
  | all hχ => exact Or.inr (Or.inl ⟨_, hχ, rfl⟩)
  | ex hχ => exact Or.inr (Or.inr ⟨_, hχ, rfl⟩)

private lemma fin_append_elim0 {X : Type} {k : ℕ} (u : Fin k → X) :
    Fin.append u (Fin.elim0 : Fin 0 → X) = u := by
  funext i
  have hi : i = Fin.castAdd 0 i := Fin.ext (by simp)
  calc Fin.append u (Fin.elim0 : Fin 0 → X) i
      = Fin.append u (Fin.elim0 : Fin 0 → X) (Fin.castAdd 0 i) := by rw [← hi]
    _ = u i := Fin.append_left u Fin.elim0 i

private lemma peel_all {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {k : ℕ} {ψ : L.BoundedFormula α k}, ψ.IsPrenex →
      ∃ (m : ℕ) (χ : L.BoundedFormula α (k + m)),
        χ.IsPrenex ∧
        (∀ φ, χ ≠ .all φ) ∧
        (∀ (X : Type) [L.Structure X] (v : α → X) (u : Fin k → X),
          ψ.Realize v u ↔ ∀ z : Fin m → X, χ.Realize v (Fin.append u z)) ∧
        quantifierBlocks (some .universal) ψ = quantifierBlocks none χ := by
  intro k ψ hψ
  induction hψ with
  | of_isQF hqf =>
      refine ⟨0, _, hqf.isPrenex, ?_, ?_, ?_⟩
      · intro φ h; exact FirstOrder.Language.BoundedFormula.not_all_isQF φ (h ▸ hqf)
      · intro X _ v u
        constructor
        · intro h z; rw [show z = Fin.elim0 from funext fun i => i.elim0, fin_append_elim0]; exact h
        · intro h; have := h Fin.elim0; rw [fin_append_elim0] at this; exact this
      · exact quantifierBlocks_none_of_not_all fun φ h =>
          FirstOrder.Language.BoundedFormula.not_all_isQF φ (h ▸ hqf)
  | ex hχ _ =>
      refine ⟨0, _, hχ.ex, ?_, ?_, ?_⟩
      · intro φ h; cases h
      · intro X _ v u
        constructor
        · intro h z; rw [show z = Fin.elim0 from funext fun i => i.elim0, fin_append_elim0]; exact h
        · intro h; have := h Fin.elim0; rw [fin_append_elim0] at this; exact this
      · simp [quantifierBlocks]
  | @all n φ hφ ih =>
      obtain ⟨m, χ, hχP, hnot, hreal, hqb⟩ := ih
      have heq : n + 1 + m = n + (m + 1) := by omega
      refine ⟨m + 1, χ.castLE heq.le, (isPrenex_castLE heq χ).mpr hχP,
        castLE_ne_all heq hnot, ?_, ?_⟩
      · intro X _ v u
        simp only [FirstOrder.Language.BoundedFormula.realize_all]
        constructor
        · intro h z
          rw [cast_realize heq]
          have := (hreal X v (Fin.snoc u (z 0))).mp (h (z 0)) (Fin.tail z)
          convert this using 1
          have hf := fin_append_snoc_eq u (z 0) (Fin.tail z)
          rw [Fin.cons_self_tail] at hf
          exact hf.symm
        · intro h x
          apply (hreal X v (Fin.snoc u x)).mpr
          intro z'
          have := h (Fin.cons x z')
          rw [cast_realize heq] at this
          convert this using 1
          exact fin_append_snoc_eq u x z'
      · have h1 : quantifierBlocks (some .universal) φ.all =
            quantifierBlocks (some .universal) φ := by simp [quantifierBlocks]
        rw [h1, quantifierBlocks_castLE heq none χ, hqb]

private lemma peel_ex {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {k : ℕ} {ψ : L.BoundedFormula α k}, ψ.IsPrenex →
      ∃ (m : ℕ) (χ : L.BoundedFormula α (k + m)),
        χ.IsPrenex ∧
        (∀ φ, χ ≠ .ex φ) ∧
        (∀ (X : Type) [L.Structure X] (v : α → X) (u : Fin k → X),
          ψ.Realize v u ↔ ∃ z : Fin m → X, χ.Realize v (Fin.append u z)) ∧
        quantifierBlocks (some .existential) ψ = quantifierBlocks none χ := by
  intro k ψ hψ
  induction hψ with
  | of_isQF hqf =>
      refine ⟨0, _, hqf.isPrenex, ?_, ?_, ?_⟩
      · intro φ h; exact FirstOrder.Language.BoundedFormula.not_ex_isQF φ (h ▸ hqf)
      · intro X _ v u
        constructor
        · intro h; exact ⟨Fin.elim0, by rw [fin_append_elim0]; exact h⟩
        · rintro ⟨z, h⟩; rw [show z = Fin.elim0 from funext fun i => i.elim0, fin_append_elim0] at h; exact h
      · exact quantifierBlocks_none_of_not_ex fun φ h =>
          FirstOrder.Language.BoundedFormula.not_ex_isQF φ (h ▸ hqf)
  | all hχ _ =>
      refine ⟨0, _, hχ.all, ?_, ?_, ?_⟩
      · intro φ h; cases h
      · intro X _ v u
        constructor
        · intro h; exact ⟨Fin.elim0, by rw [fin_append_elim0]; exact h⟩
        · rintro ⟨z, h⟩; rw [show z = Fin.elim0 from funext fun i => i.elim0, fin_append_elim0] at h; exact h
      · simp [quantifierBlocks]
  | @ex n φ hφ ih =>
      obtain ⟨m, χ, hχP, hnot, hreal, hqb⟩ := ih
      have heq : n + 1 + m = n + (m + 1) := by omega
      refine ⟨m + 1, χ.castLE heq.le, (isPrenex_castLE heq χ).mpr hχP,
        castLE_ne_ex heq hnot, ?_, ?_⟩
      · intro X _ v u
        simp only [FirstOrder.Language.BoundedFormula.realize_ex]
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨z', hz'⟩ := (hreal X v (Fin.snoc u x)).mp hx
          refine ⟨Fin.cons x z', ?_⟩
          rw [cast_realize heq]
          convert hz' using 1
          exact (fin_append_snoc_eq u x z').symm
        · rintro ⟨z, hz⟩
          rw [cast_realize heq] at hz
          refine ⟨z 0, (hreal X v (Fin.snoc u (z 0))).mpr ⟨Fin.tail z, ?_⟩⟩
          convert hz using 1
          have hf := fin_append_snoc_eq u (z 0) (Fin.tail z)
          rw [Fin.cons_self_tail] at hf
          exact hf
      · have h1 : quantifierBlocks (some .existential) φ.ex =
            quantifierBlocks (some .existential) φ := by
          simp [quantifierBlocks]
        rw [h1, quantifierBlocks_castLE heq none χ, hqb]

private lemma game_sound {L : FirstOrder.Language.{0, 0}} {X : Type} [N : L.Structure X]
    {a b : X} :
    ∀ (r : ℕ) {k : ℕ} {u v : Fin k → X} {ψ : L.BoundedFormula (Fin 1) k},
      ψ.IsPrenex →
      quantifierBlocks none ψ ≤ r →
      (∀ startAll : Bool,
        ((∃ φ, ψ = .all φ) → startAll = true) →
        ((∃ φ, ψ = .ex φ) → startAll = false) →
        Nat.rec
          (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
          (fun _ k u v =>
            (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
              t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
              t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
            (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v))))
          (fun _ ih startAll k u v =>
            if startAll then
              ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
                ih false (k + m) (Fin.append u z) (Fin.append v w)
            else
              ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
                ih true (k + m) (Fin.append u z) (Fin.append v w))
          r startAll k u v) →
      (ψ.Realize (fun _ => a) u → ψ.Realize (fun _ => b) v) := by
  intro r
  induction r with
  | zero =>
      intro k u v ψ hP hqb hgame hreal
      rcases isPrenex_cases hP with hqf | ⟨φ, _, rfl⟩ | ⟨φ, _, rfl⟩
      · exact (atEq_iff_isQF
          (hgame true (fun _ => rfl) (by
            rintro ⟨χ, h⟩; exact absurd (h ▸ hqf) (FirstOrder.Language.BoundedFormula.not_ex_isQF χ)))
          hqf).mp hreal
      · simp [quantifierBlocks] at hqb
      · simp [quantifierBlocks] at hqb
  | succ s ih =>
      intro k u v ψ hP hqb hgame hreal
      rcases isPrenex_cases hP with hqf | ⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩
      · have hg := hgame true (fun _ => rfl) (by
          rintro ⟨χ, h⟩; exact absurd (h ▸ hqf) (FirstOrder.Language.BoundedFormula.not_ex_isQF χ))
        exact (atEq_iff_isQF (game_to_atEq (s + 1) true hg) hqf).mp hreal
      · have hg := hgame true (fun _ => rfl) (by rintro ⟨_, h⟩; cases h)
        obtain ⟨m, χ, hχP, hnotAll, hχReal, hχqb⟩ := peel_all hP
        have hqbχ : quantifierBlocks none χ ≤ s := by
          have : quantifierBlocks none φ.all = 1 + quantifierBlocks (some .universal) φ.all := by
            simp [quantifierBlocks]
          omega
        refine (hχReal X (fun _ => b) v).mpr ?_
        intro w
        obtain ⟨z, hz⟩ := hg m w
        have hza : χ.Realize (fun _ => a) (Fin.append u z) :=
          (hχReal X (fun _ => a) u).mp hreal z
        rcases isPrenex_cases hχP with hqf | ⟨θ, _, rfl⟩ | ⟨θ, _, hχeq⟩
        · exact (atEq_iff_isQF (game_to_atEq s false hz) hqf).mp hza
        · exact absurd rfl (hnotAll θ)
        · subst hχeq
          exact ih hχP hqbχ
            (fun startAll _ h2 => by
              cases startAll with
              | false => exact hz
              | true =>
                  have := h2 ⟨θ, rfl⟩
                  cases this)
            hza
      · have hg := hgame false (by rintro ⟨_, h⟩; cases h) (fun _ => rfl)
        obtain ⟨m, χ, hχP, hnotEx, hχReal, hχqb⟩ := peel_ex hP
        have hqbχ : quantifierBlocks none χ ≤ s := by
          have : quantifierBlocks none φ.ex = 1 + quantifierBlocks (some .existential) φ.ex := by
            simp [quantifierBlocks]
          omega
        refine (hχReal X (fun _ => b) v).mpr ?_
        obtain ⟨z, hza⟩ := (hχReal X (fun _ => a) u).mp hreal
        obtain ⟨w, hw⟩ := hg m z
        refine ⟨w, ?_⟩
        rcases isPrenex_cases hχP with hqf | ⟨θ, _, hχeq⟩ | ⟨θ, _, rfl⟩
        · exact (atEq_iff_isQF (game_to_atEq s true hw) hqf).mp hza
        · subst hχeq
          exact ih hχP hqbχ
            (fun startAll h1 _ => by
              cases startAll with
              | true => exact hw
              | false =>
                  have := h1 ⟨θ, rfl⟩
                  cases this)
            hza
        · exact absurd rfl (hnotEx θ)

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_483443.main := by
  intro decideTheory construct
  obtain ⟨L, add, M, hFun, hRel, hAdd, T, fId, rId, hfInj, hrInj, hMT, hTComp, hTRE, hLevels⟩ := construct
  letI : L.Structure ℕ := M
  refine ⟨L, add, M, hFun, hRel, hAdd,
    decideTheory L M hFun hRel T fId rId hfInj hrInj hMT hTComp hTRE, ?_⟩
  intro n
  obtain ⟨φ, X, N, a, b, hFree, hPrenex, hRank, hNT, ha, hb, hGame⟩ := hLevels n
  letI : L.Structure X := N
  refine ⟨φ, hFree, hPrenex, hRank, ?_⟩
  intro ψ hψ agree
  let sentence : L.Sentence :=
    FirstOrder.Language.BoundedFormula.all
      (FirstOrder.Language.BoundedFormula.relabel
        (fun (_ : Fin 1) => (Sum.inr (0 : Fin 1) : Empty ⊕ Fin 1)) (φ.iff ψ))
  have hArg : ∀ (Y : Type) (x : Y),
      (Sum.elim (default : Empty → Y) (Fin.snoc (default : Fin 0 → Y) x ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 => Sum.inr (0 : Fin 1)) = (fun _ : Fin 1 => x) := by
    intro Y x; funext _; simp [Fin.castAdd_zero, Fin.snoc]
  have hArg2 : ∀ (Y : Type) (x : Y),
      (Fin.snoc (default : Fin 0 → Y) x ∘ Fin.natAdd 1 : Fin 0 → Y) = default := by
    intro Y x; funext i; exact i.elim0
  have hSentM : sentence ∈ L.completeTheory ℕ := by
    rw [FirstOrder.Language.mem_completeTheory]
    simp only [sentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_relabel]
    intro x
    have hx : FirstOrder.Language.Formula.Realize (φ.iff ψ) (fun _ => x) :=
      (FirstOrder.Language.Formula.realize_iff).mpr (agree x)
    rw [hArg ℕ x, hArg2 ℕ x]
    exact hx
  have hThEq : L.completeTheory ℕ = L.completeTheory X := by
    have : Nonempty X := ⟨a⟩
    rw [← hTComp.eq_complete_theory ℕ, ← hTComp.eq_complete_theory X]
  have hSentX : sentence ∈ L.completeTheory X := hThEq ▸ hSentM
  have hAgreeX : ∀ x : X, (φ.Realize fun _ => x) ↔ (ψ.Realize fun _ => x) := by
    intro x
    rw [FirstOrder.Language.mem_completeTheory] at hSentX
    simp only [sentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_relabel] at hSentX
    have hx := hSentX x
    rw [hArg X x, hArg2 X x] at hx
    exact (FirstOrder.Language.Formula.realize_iff).mp hx
  have hψa : ψ.Realize fun _ => a := (hAgreeX a).mp ha
  have hψb : ¬ (ψ.Realize fun _ => b) := fun h => hb ((hAgreeX b).mpr h)
  cases n with
  | zero => exact absurd hψ.2 (Nat.not_lt_zero _)
  | succ r =>
      obtain ⟨hTrue, hFalse⟩ := hGame r rfl
      have hψa' : FirstOrder.Language.BoundedFormula.Realize ψ (fun _ => a) Fin.elim0 := by
        simpa [FirstOrder.Language.Formula.Realize, Subsingleton.elim (Fin.elim0 : Fin 0 → X) default] using hψa
      have himp :
          FirstOrder.Language.BoundedFormula.Realize ψ (fun _ => a) Fin.elim0 →
          FirstOrder.Language.BoundedFormula.Realize ψ (fun _ => b) Fin.elim0 :=
        game_sound r (k := 0) (u := Fin.elim0) (v := Fin.elim0) hψ.1
          (Nat.le_of_lt_succ hψ.2)
          (fun startAll _ _ => by cases startAll <;> assumption)
      have hψb' : ψ.Realize fun _ => b := by
        simpa [FirstOrder.Language.Formula.Realize, Subsingleton.elim (Fin.elim0 : Fin 0 → X) default] using himp hψa'
      exact hψb hψb'

end OMA.R_mo_483443_R2
