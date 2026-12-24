import OMAStatements.S_mo_472614
import Mathlib.Data.Fin.VecNotation

open OMA.S_mo_472614

namespace Mo472614Proof

universe u

section Formulas

/-- Variable renaming on first-order `{∈}`-formulas. -/
def liftRen {m k : ℕ} (σ : Fin m → Fin k) : Fin (m + 1) → Fin (k + 1) :=
  Fin.cases 0 (fun i => (σ i).succ)

def renFormula : {m k : ℕ} → (Fin m → Fin k) → SetFormula m → SetFormula k
  | _, _, σ, .mem i j => .mem (σ i) (σ j)
  | _, _, σ, .eq i j => .eq (σ i) (σ j)
  | _, _, _, .bot => .bot
  | _, _, σ, .imp φ ψ => .imp (renFormula σ φ) (renFormula σ ψ)
  | _, _, σ, .all φ => .all (renFormula (liftRen σ) φ)

lemma cons_comp_liftRen {V : Type u} {m k : ℕ} (σ : Fin m → Fin k)
    (x : V) (env : Fin k → V) :
    Fin.cons x env ∘ liftRen σ = Fin.cons x (env ∘ σ) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

lemma holds_renFormula {V : Type u} (E : V → V → Prop) :
    ∀ {m k : ℕ} (σ : Fin m → Fin k) (φ : SetFormula m) (env : Fin k → V),
      (renFormula σ φ).Holds E env ↔ φ.Holds E (env ∘ σ)
  | _, _, _, .mem _ _, _ => Iff.rfl
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, σ, .imp φ ψ, env => by
      simp only [renFormula, SetFormula.Holds, holds_renFormula E σ φ env,
        holds_renFormula E σ ψ env]
  | _, _, σ, .all φ, env => by
      simp only [renFormula, SetFormula.Holds]
      refine forall_congr' fun x => ?_
      rw [holds_renFormula E (liftRen σ) φ (Fin.cons x env), cons_comp_liftRen]

/-- First-order `{∈}`-definability of a `k`-ary predicate on `V`. -/
def FODef {V : Type u} (E : V → V → Prop) {k : ℕ} (P : (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetFormula k, ∀ env : Fin k → V, φ.Holds E env ↔ P env

variable {V : Type u} {E : V → V → Prop}

lemma fo_mem {k : ℕ} (i j : Fin k) : FODef E (fun env => E (env i) (env j)) :=
  ⟨.mem i j, fun _ => Iff.rfl⟩

lemma fo_eq {k : ℕ} (i j : Fin k) : FODef E (fun env => env i = env j) :=
  ⟨.eq i j, fun _ => Iff.rfl⟩

lemma fo_false {k : ℕ} : FODef E (k := k) (fun _ => False) :=
  ⟨.bot, fun _ => Iff.rfl⟩

lemma fo_imp {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FODef E P) (hQ : FODef E Q) :
    FODef E (fun env => P env → Q env) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hQ with ⟨ψ, hψ⟩
  exact ⟨.imp φ ψ, fun env => imp_congr (hφ env) (hψ env)⟩

lemma fo_not {k : ℕ} {P : (Fin k → V) → Prop} (hP : FODef E P) :
    FODef E (fun env => ¬ P env) :=
  fo_imp hP fo_false

lemma fo_or {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FODef E P) (hQ : FODef E Q) :
    FODef E (fun env => P env ∨ Q env) := by
  rcases fo_imp (fo_not hP) hQ with ⟨φ, hφ⟩
  refine ⟨φ, fun env => (hφ env).trans ?_⟩
  exact ⟨fun h => Classical.byCases Or.inl (fun hn => Or.inr (h hn)),
    fun h hn => h.elim (fun hp => False.elim (hn hp)) id⟩

lemma fo_and {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FODef E P) (hQ : FODef E Q) :
    FODef E (fun env => P env ∧ Q env) := by
  rcases fo_not (fo_imp hP (fo_not hQ)) with ⟨φ, hφ⟩
  refine ⟨φ, fun env => (hφ env).trans ?_⟩
  exact ⟨fun h => ⟨Classical.byContradiction fun hn => h fun hp _ => hn hp,
      Classical.byContradiction fun hn => h fun _ => hn⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩

lemma fo_iff {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FODef E P) (hQ : FODef E Q) :
    FODef E (fun env => P env ↔ Q env) := by
  rcases fo_and (fo_imp hP hQ) (fo_imp hQ hP) with ⟨φ, hφ⟩
  exact ⟨φ, fun env => (hφ env).trans ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩⟩

lemma fo_all {k : ℕ} {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P) :
    FODef E (fun env => ∀ x : V, P (Fin.cons x env)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨.all φ, fun env => forall_congr' fun x => hφ (Fin.cons x env)⟩

lemma fo_ex {k : ℕ} {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P) :
    FODef E (fun env => ∃ x : V, P (Fin.cons x env)) := by
  rcases fo_not (fo_all (fo_not hP)) with ⟨φ, hφ⟩
  exact ⟨φ, fun env => (hφ env).trans not_forall_not⟩

lemma fo_ren {m k : ℕ} (σ : Fin m → Fin k) {P : (Fin m → V) → Prop} (hP : FODef E P) :
    FODef E (fun env => P (env ∘ σ)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨renFormula σ φ, fun env => (holds_renFormula E σ φ env).trans (hφ (env ∘ σ))⟩

lemma fo_congr {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FODef E P)
    (h : ∀ env, P env ↔ Q env) : FODef E Q := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨φ, fun env => (hφ env).trans (h env)⟩

/-- Separation and Replacement wrappers using `FODef`. -/
lemma zf_sep (hM : IsZFModel E) {k : ℕ} (env : Fin k → V) (a : V)
    {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P) :
    ∃ s : V, ∀ z : V, E z s ↔ E z a ∧ P (Fin.cons z env) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hM.separation k φ env a with ⟨s, hs⟩
  exact ⟨s, fun z => (hs z).trans (and_congr_right fun _ => hφ (Fin.cons z env))⟩

lemma zf_rep (hM : IsZFModel E) {k : ℕ} (env : Fin k → V) (a : V)
    {P : (Fin (k + 2) → V) → Prop} (hP : FODef E P)
    (huniq : ∀ x : V, E x a → ∀ y₁ y₂ : V,
      P (Fin.cons y₁ (Fin.cons x env)) → P (Fin.cons y₂ (Fin.cons x env)) → y₁ = y₂) :
    ∃ b : V, ∀ y : V, E y b ↔ ∃ x : V, E x a ∧ P (Fin.cons y (Fin.cons x env)) := by
  rcases hP with ⟨φ, hφ⟩
  have hu : ∀ x : V, E x a → ∀ y₁ y₂ : V,
      φ.Holds E (Fin.cons y₁ (Fin.cons x env)) →
      φ.Holds E (Fin.cons y₂ (Fin.cons x env)) → y₁ = y₂ :=
    fun x hx y₁ y₂ h1 h2 => huniq x hx y₁ y₂ ((hφ _).mp h1) ((hφ _).mp h2)
  rcases hM.replacement k φ env a hu with ⟨b, hb⟩
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hφ _)⟩

/-- Graph application `App E f x y`: the Kuratowski pair `(x, y)` lies in `f`. -/
def App (E : V → V → Prop) (f x y : V) : Prop :=
  ∃ p : V, E p f ∧ IsOrderedPair E x y p

/-! ### First-order definability of all internal set-theoretic predicates -/

lemma fo_subset {k : ℕ} (i j : Fin k) : FODef E (fun env => IsSubset E (env i) (env j)) :=
  fo_all (fo_imp (fo_mem 0 i.succ) (fo_mem 0 j.succ))

lemma fo_transitive {k : ℕ} (i : Fin k) :
    FODef E (fun env => IsTransitiveSet E (env i)) :=
  fo_all (fo_all (fo_imp (fo_mem 0 1) (fo_imp (fo_mem 1 i.succ.succ) (fo_mem 0 i.succ.succ))))

lemma fo_ordinal {k : ℕ} (i : Fin k) : FODef E (fun env => IsOrdinal E (env i)) :=
  fo_and (fo_transitive i) (fo_all (fo_imp (fo_mem 0 i.succ) (fo_transitive 0)))

lemma fo_succSet {k : ℕ} (i j : Fin k) : FODef E (fun env => IsSuccSet E (env i) (env j)) :=
  fo_all (fo_iff (fo_mem 0 j.succ) (fo_or (fo_mem 0 i.succ) (fo_eq 0 i.succ)))

lemma fo_limitOrd {k : ℕ} (i : Fin k) : FODef E (fun env => IsLimitOrdinal E (env i)) :=
  fo_and (fo_ordinal i)
    (fo_and (fo_ex (fo_mem 0 i.succ))
      (fo_all (fo_imp (fo_mem 0 i.succ)
        (fo_ex (fo_and (fo_succSet 1 0) (fo_mem 0 i.succ.succ))))))

lemma fo_natOrd {k : ℕ} (i : Fin k) : FODef E (fun env => IsNatOrdinal E (env i)) :=
  fo_and (fo_ordinal i)
    (fo_and (fo_not (fo_limitOrd i))
      (fo_all (fo_imp (fo_mem 0 i.succ) (fo_not (fo_limitOrd 0)))))

lemma fo_orderedPair {k : ℕ} (a b p : Fin k) :
    FODef E (fun env => IsOrderedPair E (env a) (env b) (env p)) :=
  fo_all (fo_iff (fo_mem 0 p.succ)
    (fo_or
      (fo_all (fo_iff (fo_mem 0 1) (fo_eq 0 a.succ.succ)))
      (fo_all (fo_iff (fo_mem 0 1) (fo_or (fo_eq 0 a.succ.succ) (fo_eq 0 b.succ.succ))))))

lemma fo_app {k : ℕ} (f x y : Fin k) :
    FODef E (fun env => App E (env f) (env x) (env y)) :=
  fo_ex (fo_and (fo_mem 0 f.succ) (fo_orderedPair x.succ y.succ 0))

lemma fo_isFunc {k : ℕ} (f a b : Fin k) :
    FODef E (fun env => IsFunc E (env f) (env a) (env b)) :=
  fo_and
    (fo_all (fo_imp (fo_mem 0 f.succ)
      (fo_ex (fo_ex (fo_and (fo_mem 1 a.succ.succ.succ)
        (fo_and (fo_mem 0 b.succ.succ.succ) (fo_orderedPair 1 0 2)))))))
    (fo_all (fo_imp (fo_mem 0 a.succ)
      (fo_and
        (fo_ex (fo_and (fo_mem 0 b.succ.succ) (fo_app f.succ.succ 1 0)))
        (fo_all (fo_all (fo_imp (fo_app f.succ.succ.succ 2 1)
          (fo_imp (fo_app f.succ.succ.succ 2 0) (fo_eq 1 0))))))))

lemma fo_isInj {k : ℕ} (f a b : Fin k) :
    FODef E (fun env => IsInj E (env f) (env a) (env b)) :=
  fo_and (fo_isFunc f a b)
    (fo_all (fo_all (fo_all
      (fo_imp (fo_mem 2 a.succ.succ.succ)
        (fo_imp (fo_mem 1 a.succ.succ.succ)
          (fo_imp (fo_app f.succ.succ.succ 2 0)
            (fo_imp (fo_app f.succ.succ.succ 1 0) (fo_eq 2 1))))))))

lemma fo_isBij {k : ℕ} (f a b : Fin k) :
    FODef E (fun env => IsBij E (env f) (env a) (env b)) :=
  fo_and (fo_isInj f a b)
    (fo_all (fo_imp (fo_mem 0 b.succ)
      (fo_ex (fo_and (fo_mem 0 a.succ.succ) (fo_app f.succ.succ 0 1)))))

lemma fo_equinum {k : ℕ} (a b : Fin k) :
    FODef E (fun env => Equinumerous E (env a) (env b)) :=
  fo_ex (fo_isBij 0 a.succ b.succ)

lemma fo_embeds {k : ℕ} (a b : Fin k) :
    FODef E (fun env => Embeds E (env a) (env b)) :=
  fo_ex (fo_isInj 0 a.succ b.succ)

lemma fo_vnStage {k : ℕ} (a v : Fin k) :
    FODef E (fun env => IsVonNeumannStage E (env a) (env v)) := by
  have hbody : FODef E (k := k + 3) (fun e =>
      IsSuccSet E (e a.succ.succ.succ) (e 2) ∧
      IsFunc E (e 0) (e 2) (e 1) ∧
      App E (e 0) (e a.succ.succ.succ) (e v.succ.succ.succ) ∧
      ∀ β vb : V, E β (e 2) → App E (e 0) β vb →
        ∀ z : V, E z vb ↔
          ∃ γ vg : V, E γ β ∧ App E (e 0) γ vg ∧ IsSubset E z vg) :=
    fo_and (fo_succSet a.succ.succ.succ 2)
      (fo_and (fo_isFunc 0 2 1)
        (fo_and (fo_app 0 a.succ.succ.succ v.succ.succ.succ)
          (fo_all (fo_all (fo_imp (fo_mem 1 4) (fo_imp (fo_app 2 1 0)
            (fo_all (fo_iff (fo_mem 0 1)
              (fo_ex (fo_ex (fo_and (fo_mem 1 4)
                (fo_and (fo_app 5 1 0) (fo_subset 2 0)))))))))))))
  exact fo_and (fo_ordinal a) (fo_ex (fo_ex (fo_ex hbody)))

lemma fo_hasRank {k : ℕ} (x a : Fin k) :
    FODef E (fun env => HasRank E (env x) (env a)) :=
  fo_and (fo_ordinal a)
    (fo_and
      (fo_ex (fo_and (fo_vnStage a.succ 0) (fo_subset x.succ 0)))
      (fo_all (fo_all (fo_imp (fo_mem 1 a.succ.succ)
        (fo_imp (fo_vnStage 1 0) (fo_not (fo_subset x.succ.succ 0)))))))

end Formulas

/-! ## Section 2: Basic internal set constructions and cardinal arithmetic in `ZF` -/

section BasicSets

variable {V : Type u} {E : V → V → Prop}

noncomputable def zEmpty (hM : IsZFModel E) : V := Classical.choose hM.empty

lemma mem_zEmpty (hM : IsZFModel E) (z : V) : ¬ E z (zEmpty hM) :=
  Classical.choose_spec hM.empty z

lemma eq_zEmpty (hM : IsZFModel E) {x : V} (h : ∀ z, ¬ E z x) : x = zEmpty hM :=
  hM.ext x (zEmpty hM) fun z => ⟨fun hz => False.elim (h z hz),
    fun hz => False.elim (mem_zEmpty hM z hz)⟩

noncomputable def zPair (hM : IsZFModel E) (a b : V) : V :=
  Classical.choose (hM.pair a b)

lemma mem_zPair (hM : IsZFModel E) (a b z : V) : E z (zPair hM a b) ↔ z = a ∨ z = b :=
  Classical.choose_spec (hM.pair a b) z

noncomputable def zSng (hM : IsZFModel E) (a : V) : V := zPair hM a a

lemma mem_zSng (hM : IsZFModel E) (a z : V) : E z (zSng hM a) ↔ z = a :=
  (mem_zPair hM a a z).trans (or_self_iff)

noncomputable def zSUnion (hM : IsZFModel E) (x : V) : V :=
  Classical.choose (hM.union x)

lemma mem_zSUnion (hM : IsZFModel E) (x z : V) :
    E z (zSUnion hM x) ↔ ∃ y : V, E z y ∧ E y x :=
  Classical.choose_spec (hM.union x) z

noncomputable def zBUnion (hM : IsZFModel E) (a b : V) : V :=
  zSUnion hM (zPair hM a b)

lemma mem_zBUnion (hM : IsZFModel E) (a b z : V) :
    E z (zBUnion hM a b) ↔ E z a ∨ E z b := by
  rw [zBUnion, mem_zSUnion hM]
  constructor
  · rintro ⟨y, hzy, hy⟩
    rcases (mem_zPair hM a b y).mp hy with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hz | hz)
    · exact ⟨a, hz, (mem_zPair hM a b a).mpr (Or.inl rfl)⟩
    · exact ⟨b, hz, (mem_zPair hM a b b).mpr (Or.inr rfl)⟩

noncomputable def zSucc (hM : IsZFModel E) (x : V) : V :=
  zBUnion hM x (zSng hM x)

lemma mem_zSucc (hM : IsZFModel E) (x z : V) :
    E z (zSucc hM x) ↔ E z x ∨ z = x := by
  rw [zSucc, mem_zBUnion hM, mem_zSng hM]

lemma isSuccSet_zSucc (hM : IsZFModel E) (x : V) : IsSuccSet E x (zSucc hM x) :=
  mem_zSucc hM x

lemma eq_zSucc (hM : IsZFModel E) {x s : V} (h : IsSuccSet E x s) : s = zSucc hM x :=
  hM.ext s (zSucc hM x) fun z => (h z).trans (mem_zSucc hM x z).symm

noncomputable def zOne (hM : IsZFModel E) : V := zSucc hM (zEmpty hM)
noncomputable def zTwo (hM : IsZFModel E) : V := zSucc hM (zOne hM)

lemma mem_zOne (hM : IsZFModel E) (z : V) : E z (zOne hM) ↔ z = zEmpty hM := by
  rw [zOne, mem_zSucc hM]
  exact ⟨fun h => h.elim (fun hz => False.elim (mem_zEmpty hM z hz)) id, Or.inr⟩

lemma mem_zTwo (hM : IsZFModel E) (z : V) :
    E z (zTwo hM) ↔ z = zEmpty hM ∨ z = zOne hM := by
  rw [zTwo, mem_zSucc hM, mem_zOne hM]

lemma zZero_ne_zOne (hM : IsZFModel E) : zEmpty hM ≠ zOne hM := by
  intro h
  have : E (zEmpty hM) (zOne hM) := (mem_zOne hM _).mpr rfl
  rw [← h] at this
  exact mem_zEmpty hM _ this

lemma isTwoOrdinal_zTwo (hM : IsZFModel E) : IsTwoOrdinal E (zTwo hM) :=
  ⟨zEmpty hM, zOne hM, mem_zEmpty hM, isSuccSet_zSucc hM _, isSuccSet_zSucc hM _⟩

lemma eq_zTwo (hM : IsZFModel E) {t : V} (ht : IsTwoOrdinal E t) : t = zTwo hM := by
  rcases ht with ⟨z0, z1, h0, h1, h2⟩
  have hz0 : z0 = zEmpty hM := eq_zEmpty hM h0
  subst hz0
  have hz1 : z1 = zOne hM := eq_zSucc hM h1
  subst hz1
  exact eq_zSucc hM h2

noncomputable def zPow (hM : IsZFModel E) (x : V) : V :=
  Classical.choose (hM.powerset x)

lemma mem_zPow (hM : IsZFModel E) (x z : V) : E z (zPow hM x) ↔ IsSubset E z x :=
  Classical.choose_spec (hM.powerset x) z

lemma mem_irrefl (hM : IsZFModel E) (x : V) : ¬ E x x := by
  intro hxx
  rcases hM.foundation (zSng hM x) ⟨x, (mem_zSng hM x x).mpr rfl⟩ with ⟨y, hy, hdisj⟩
  have hyx : y = x := (mem_zSng hM x y).mp hy
  subst hyx
  exact hdisj y hxx hy

lemma mem_asymm (hM : IsZFModel E) {x y : V} (hxy : E x y) (hyx : E y x) : False := by
  rcases hM.foundation (zPair hM x y) ⟨x, (mem_zPair hM x y x).mpr (Or.inl rfl)⟩ with
    ⟨z, hz, hdisj⟩
  rcases (mem_zPair hM x y z).mp hz with rfl | rfl
  · exact hdisj y hyx ((mem_zPair hM z y y).mpr (Or.inr rfl))
  · exact hdisj x hxy ((mem_zPair hM x z x).mpr (Or.inl rfl))

/-- Kuratowski ordered pair `{{a}, {a, b}}`. -/
noncomputable def zOPair (hM : IsZFModel E) (a b : V) : V :=
  zPair hM (zSng hM a) (zPair hM a b)

lemma isOrderedPair_zOPair (hM : IsZFModel E) (a b : V) :
    IsOrderedPair E a b (zOPair hM a b) := by
  intro z
  rw [zOPair, mem_zPair hM]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (mem_zSng hM a)
    · exact Or.inr (mem_zPair hM a b)
  · rintro (h | h)
    · exact Or.inl (hM.ext z (zSng hM a) fun w => (h w).trans (mem_zSng hM a w).symm)
    · exact Or.inr (hM.ext z (zPair hM a b) fun w => (h w).trans (mem_zPair hM a b w).symm)

lemma eq_zOPair (hM : IsZFModel E) {a b p : V} (hp : IsOrderedPair E a b p) :
    p = zOPair hM a b :=
  hM.ext p (zOPair hM a b) fun z => (hp z).trans (isOrderedPair_zOPair hM a b z).symm

lemma zOPair_inj (hM : IsZFModel E) {a₁ b₁ a₂ b₂ : V}
    (h : zOPair hM a₁ b₁ = zOPair hM a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : E (zSng hM a₁) (zOPair hM a₂ b₂) := by
    rw [← h, zOPair, mem_zPair hM]; exact Or.inl rfl
  have ha : a₁ = a₂ := by
    rcases (mem_zPair hM _ _ _).mp h1 with hs | hp
    · have : E a₁ (zSng hM a₂) := by rw [← hs, mem_zSng hM]
      exact (mem_zSng hM a₂ a₁).mp this
    · have : E a₂ (zSng hM a₁) := by rw [hp, mem_zPair hM]; exact Or.inl rfl
      exact ((mem_zSng hM a₁ a₂).mp this).symm
  subst ha
  have h2 : E (zPair hM a₁ b₁) (zOPair hM a₁ b₂) := by
    rw [← h, zOPair, mem_zPair hM]; exact Or.inr rfl
  have h3 : E (zPair hM a₁ b₂) (zOPair hM a₁ b₁) := by
    rw [h, zOPair, mem_zPair hM]; exact Or.inr rfl
  refine ⟨rfl, ?_⟩
  rcases (mem_zPair hM _ _ _).mp h2 with hs2 | hp2
  · have hb1 : b₁ = a₁ := by
      have : E b₁ (zSng hM a₁) := by rw [← hs2, mem_zPair hM]; exact Or.inr rfl
      exact (mem_zSng hM a₁ b₁).mp this
    subst hb1
    rcases (mem_zPair hM _ _ _).mp h3 with hs3 | hp3
    · have : E b₂ (zSng hM b₁) := by rw [← hs3, mem_zPair hM]; exact Or.inr rfl
      exact ((mem_zSng hM b₁ b₂).mp this).symm
    · have : E b₂ (zPair hM b₁ b₁) := by rw [← hp3, mem_zPair hM]; exact Or.inr rfl
      rcases (mem_zPair hM b₁ b₁ b₂).mp this with rfl | rfl <;> rfl
  · have : E b₁ (zPair hM a₁ b₂) := by rw [← hp2, mem_zPair hM]; exact Or.inr rfl
    rcases (mem_zPair hM a₁ b₂ b₁).mp this with rfl | hbb
    · have : E b₂ (zPair hM b₁ b₁) := by rw [hp2, mem_zPair hM]; exact Or.inr rfl
      rcases (mem_zPair hM b₁ b₁ b₂).mp this with rfl | rfl <;> rfl
    · exact hbb

lemma app_iff (hM : IsZFModel E) (f x y : V) :
    App E f x y ↔ E (zOPair hM x y) f :=
  ⟨fun ⟨_, hp, hop⟩ => eq_zOPair hM hop ▸ hp,
    fun h => ⟨zOPair hM x y, h, isOrderedPair_zOPair hM x y⟩⟩

/-- Internal Cartesian product `a × b`. -/
lemma exists_zProd (hM : IsZFModel E) (a b : V) :
    ∃ c : V, ∀ z : V, E z c ↔ ∃ x y : V, E x a ∧ E y b ∧ z = zOPair hM x y := by
  have hf : FODef E (k := 3) (fun e =>
      ∃ x y : V, E x (e 1) ∧ E y (e 2) ∧ IsOrderedPair E x y (e 0)) :=
    fo_ex (fo_ex (fo_and (fo_mem 1 3) (fo_and (fo_mem 0 4) (fo_orderedPair 1 0 2))))
  rcases zf_sep hM ![a, b] (zPow hM (zPow hM (zBUnion hM a b))) hf with ⟨c, hc⟩
  refine ⟨c, fun z => (hc z).trans ?_⟩
  constructor
  · rintro ⟨_, x, y, hxa, hyb, hop⟩
    exact ⟨x, y, hxa, hyb, eq_zOPair hM hop⟩
  · rintro ⟨x, y, hxa, hyb, rfl⟩
    refine ⟨(mem_zPow hM _ _).mpr fun u hu => (mem_zPow hM _ _).mpr fun w hw => ?_,
      x, y, hxa, hyb, isOrderedPair_zOPair hM x y⟩
    rcases (mem_zPair hM _ _ u).mp hu with rfl | rfl
    · rw [mem_zSng hM] at hw; subst hw; exact (mem_zBUnion hM a b w).mpr (Or.inl hxa)
    · rcases (mem_zPair hM x y w).mp hw with rfl | rfl
      · exact (mem_zBUnion hM a b w).mpr (Or.inl hxa)
      · exact (mem_zBUnion hM a b w).mpr (Or.inr hyb)

noncomputable def zProd (hM : IsZFModel E) (a b : V) : V :=
  Classical.choose (exists_zProd hM a b)

lemma mem_zProd (hM : IsZFModel E) (a b z : V) :
    E z (zProd hM a b) ↔ ∃ x y : V, E x a ∧ E y b ∧ z = zOPair hM x y :=
  Classical.choose_spec (exists_zProd hM a b) z

lemma opair_mem_zProd (hM : IsZFModel E) {a b x y : V} :
    E (zOPair hM x y) (zProd hM a b) ↔ E x a ∧ E y b := by
  rw [mem_zProd hM]
  exact ⟨fun ⟨x', y', hx, hy, heq⟩ => by
      rcases zOPair_inj hM heq with ⟨rfl, rfl⟩; exact ⟨hx, hy⟩,
    fun ⟨hx, hy⟩ => ⟨x, y, hx, hy, rfl⟩⟩

/-- Internal disjoint union `a ⊔ b = ({0} × a) ∪ ({1} × b)`. -/
noncomputable def zInl (hM : IsZFModel E) (x : V) : V := zOPair hM (zEmpty hM) x
noncomputable def zInr (hM : IsZFModel E) (y : V) : V := zOPair hM (zOne hM) y

noncomputable def zSum (hM : IsZFModel E) (a b : V) : V :=
  zBUnion hM (zProd hM (zSng hM (zEmpty hM)) a) (zProd hM (zSng hM (zOne hM)) b)

lemma zInl_inj (hM : IsZFModel E) {x₁ x₂ : V} (h : zInl hM x₁ = zInl hM x₂) : x₁ = x₂ :=
  (zOPair_inj hM h).2

lemma zInr_inj (hM : IsZFModel E) {y₁ y₂ : V} (h : zInr hM y₁ = zInr hM y₂) : y₁ = y₂ :=
  (zOPair_inj hM h).2

lemma zInl_ne_zInr (hM : IsZFModel E) (x y : V) : zInl hM x ≠ zInr hM y :=
  fun h => zZero_ne_zOne hM (zOPair_inj hM h).1

lemma mem_zSum (hM : IsZFModel E) (a b z : V) :
    E z (zSum hM a b) ↔ (∃ x, E x a ∧ z = zInl hM x) ∨ (∃ y, E y b ∧ z = zInr hM y) := by
  rw [zSum, mem_zBUnion hM, mem_zProd hM, mem_zProd hM]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨t, x, ht, hx, rfl⟩
      rw [mem_zSng hM] at ht; subst ht; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨zEmpty hM, x, (mem_zSng hM _ _).mpr rfl, hx, rfl⟩
  · constructor
    · rintro ⟨t, y, ht, hy, rfl⟩
      rw [mem_zSng hM] at ht; subst ht; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨zOne hM, y, (mem_zSng hM _ _).mpr rfl, hy, rfl⟩

lemma inl_mem_zSum (hM : IsZFModel E) {a b x : V} (hx : E x a) : E (zInl hM x) (zSum hM a b) :=
  (mem_zSum hM a b _).mpr (Or.inl ⟨x, hx, rfl⟩)

lemma inr_mem_zSum (hM : IsZFModel E) {a b y : V} (hy : E y b) : E (zInr hM y) (zSum hM a b) :=
  (mem_zSum hM a b _).mpr (Or.inr ⟨y, hy, rfl⟩)

/-- Internal function space `b^a`. -/
lemma exists_zFuncSet (hM : IsZFModel E) (a b : V) :
    ∃ fn : V, ∀ f : V, E f fn ↔ IsFunc E f a b := by
  rcases zf_sep hM ![a, b] (zPow hM (zProd hM a b)) (fo_isFunc 0 1 2) with ⟨fn, hfn⟩
  refine ⟨fn, fun f => (hfn f).trans ⟨fun h => h.2, fun hf => ⟨(mem_zPow hM _ _).mpr ?_, hf⟩⟩⟩
  intro p hp
  rcases hf.1 p hp with ⟨x, y, hx, hy, hop⟩
  exact (mem_zProd hM a b p).mpr ⟨x, y, hx, hy, eq_zOPair hM hop⟩

noncomputable def zFuncSet (hM : IsZFModel E) (a b : V) : V :=
  Classical.choose (exists_zFuncSet hM a b)

lemma mem_zFuncSet (hM : IsZFModel E) (a b f : V) :
    E f (zFuncSet hM a b) ↔ IsFunc E f a b :=
  Classical.choose_spec (exists_zFuncSet hM a b) f

/-! ### Constructing and manipulating internal functions -/

lemma zf_mkFunc (hM : IsZFModel E) {k : ℕ} (env : Fin k → V) (a b : V)
    {P : (Fin (k + 2) → V) → Prop} (hP : FODef E P)
    (htot : ∀ x, E x a → ∃ y, E y b ∧ P (Fin.cons y (Fin.cons x env)))
    (huniq : ∀ x, E x a → ∀ y₁ y₂,
      E y₁ b → E y₂ b →
      P (Fin.cons y₁ (Fin.cons x env)) → P (Fin.cons y₂ (Fin.cons x env)) → y₁ = y₂) :
    ∃ f : V, IsFunc E f a b ∧
      ∀ x y, E x a → (App E f x y ↔ E y b ∧ P (Fin.cons y (Fin.cons x env))) := by
  let σ : Fin (k + 2) → Fin (k + 3) :=
    Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))
  have hR : FODef E (k := k + 3) (fun e =>
      P (Fin.cons (e 0) (Fin.cons (e 1) (fun i => e i.succ.succ.succ)))) := by
    refine fo_congr (fo_ren (E := E) σ hP) fun e => ?_
    have : e ∘ σ = Fin.cons (e 0) (Fin.cons (e 1) (fun i => e i.succ.succ.succ)) := by
      funext j
      refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    rw [this]
  have hQ : FODef E (k := k + 1) (fun e =>
      ∃ x y : V, IsOrderedPair E x y (e 0) ∧ P (Fin.cons y (Fin.cons x (fun i => e i.succ)))) :=
    fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2) hR))
  rcases zf_sep hM env (zProd hM a b) hQ with ⟨f, hf⟩
  have hmem : ∀ x y, E (zOPair hM x y) f ↔
      E x a ∧ E y b ∧ P (Fin.cons y (Fin.cons x env)) := by
    intro x y
    rw [hf, opair_mem_zProd hM]
    constructor
    · rintro ⟨⟨hx, hy⟩, x', y', hop, hp⟩
      rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
      exact ⟨hx, hy, hp⟩
    · rintro ⟨hx, hy, hp⟩
      exact ⟨⟨hx, hy⟩, x, y, isOrderedPair_zOPair hM x y, hp⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases (mem_zProd hM a b p).mp ((hf p).mp hp).1 with ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, y, hx, hy, isOrderedPair_zOPair hM x y⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rcases htot x hx with ⟨y, hy, hp⟩
      exact ⟨y, hy, (app_iff hM f x y).mpr ((hmem x y).mpr ⟨hx, hy, hp⟩)⟩
    · intro y₁ y₂ h1 h2
      rcases (hmem x y₁).mp ((app_iff hM f x y₁).mp h1) with ⟨_, hy1, hp1⟩
      rcases (hmem x y₂).mp ((app_iff hM f x y₂).mp h2) with ⟨_, hy2, hp2⟩
      exact huniq x hx y₁ y₂ hy1 hy2 hp1 hp2
  · intro x y hx
    rw [app_iff hM, hmem]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx, h.1, h.2⟩⟩

noncomputable def zEval {f a b : V} (hf : IsFunc E f a b) {x : V} (hx : E x a) : V :=
  Classical.choose (hf.2 x hx).1

lemma zEval_mem {f a b : V} (hf : IsFunc E f a b) {x : V} (hx : E x a) :
    E (zEval hf hx) b :=
  (Classical.choose_spec (hf.2 x hx).1).1

lemma zEval_app {f a b : V} (hf : IsFunc E f a b) {x : V} (hx : E x a) :
    App E f x (zEval hf hx) :=
  (Classical.choose_spec (hf.2 x hx).1).2

lemma app_eq_zEval {f a b : V} (hf : IsFunc E f a b) {x y : V} (hx : E x a)
    (hy : App E f x y) : y = zEval hf hx :=
  (hf.2 x hx).2 y (zEval hf hx) hy (zEval_app hf hx)

lemma app_iff_eq_zEval {f a b : V} (hf : IsFunc E f a b) {x y : V} (hx : E x a) :
    App E f x y ↔ y = zEval hf hx :=
  ⟨app_eq_zEval hf hx, fun h => h ▸ zEval_app hf hx⟩

lemma func_ext (hM : IsZFModel E) {f g a b : V} (hf : IsFunc E f a b) (hg : IsFunc E g a b)
    (h : ∀ x (hx : E x a), zEval hf hx = zEval hg hx) : f = g := by
  refine hM.ext f g fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases hf.1 p hp with ⟨x, y, hx, _, hop⟩
    have hp' := eq_zOPair hM hop
    have hy : y = zEval hg hx := (app_eq_zEval hf hx ⟨p, hp, hop⟩).trans (h x hx)
    rw [hp', hy]
    exact (app_iff hM g x _).mp (zEval_app hg hx)
  · rcases hg.1 p hp with ⟨x, y, hx, _, hop⟩
    have hp' := eq_zOPair hM hop
    have hy : y = zEval hf hx := (app_eq_zEval hg hx ⟨p, hp, hop⟩).trans (h x hx).symm
    rw [hp', hy]
    exact (app_iff hM f x _).mp (zEval_app hf hx)

/-- Identity, composition, inverse, equinumerosity and embedding algebra. -/
lemma isBij_id (hM : IsZFModel E) (a : V) : ∃ f, IsBij E f a a := by
  rcases zf_mkFunc hM ![] a a (fo_eq 0 1)
      (fun x hx => ⟨x, hx, rfl⟩)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm) with ⟨f, hf, hspec⟩
  refine ⟨f, ⟨hf, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩, fun y hy => ?_⟩
  · exact ((hspec x₁ y hx1).mp h1).2.symm.trans ((hspec x₂ y hx2).mp h2).2
  · exact ⟨y, hy, (hspec y y hy).mpr ⟨hy, rfl⟩⟩

lemma isInj_of_subset (hM : IsZFModel E) {a b : V} (hab : IsSubset E a b) : Embeds E a b := by
  rcases zf_mkFunc hM ![] a b (fo_eq 0 1)
      (fun x hx => ⟨x, hab x hx, rfl⟩)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm) with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩
  exact ((hspec x₁ y hx1).mp h1).2.symm.trans ((hspec x₂ y hx2).mp h2).2

lemma isFunc_comp (hM : IsZFModel E) {f g a b c : V}
    (hf : IsFunc E f a b) (hg : IsFunc E g b c) :
    ∃ h, IsFunc E h a c ∧
      ∀ x z, E x a → (App E h x z ↔ ∃ y, E y b ∧ App E f x y ∧ App E g y z) := by
  have hP : FODef E (k := 5) (fun e =>
      ∃ y : V, E y (e 4) ∧ App E (e 2) (e 1) y ∧ App E (e 3) y (e 0)) :=
    fo_ex (fo_and (fo_mem 0 5) (fo_and (fo_app 3 2 0) (fo_app 4 0 1)))
  rcases zf_mkFunc hM ![f, g, b] a c hP
      (fun x hx => ⟨zEval hg (zEval_mem hf hx), zEval_mem hg (zEval_mem hf hx),
        zEval hf hx, zEval_mem hf hx, zEval_app hf hx, zEval_app hg (zEval_mem hf hx)⟩)
      (fun x hx z₁ z₂ _ _ ⟨y₁, hy1, hf1, hg1⟩ ⟨y₂, _, hf2, hg2⟩ => by
        have hy : y₁ = y₂ := (hf.2 x hx).2 y₁ y₂ hf1 hf2
        subst hy
        exact (hg.2 y₁ hy1).2 z₁ z₂ hg1 hg2) with ⟨h, hh, hspec⟩
  refine ⟨h, hh, fun x z hx => (hspec x z hx).trans ⟨fun r => r.2, fun r => ⟨?_, r⟩⟩⟩
  rcases r with ⟨y, hy, _, hgz⟩
  exact (app_eq_zEval hg hy hgz) ▸ zEval_mem hg hy

lemma embeds_refl (hM : IsZFModel E) (a : V) : Embeds E a a := by
  rcases isBij_id hM a with ⟨f, hf, _⟩; exact ⟨f, hf⟩

lemma embeds_trans (hM : IsZFModel E) {a b c : V} (h1 : Embeds E a b) (h2 : Embeds E b c) :
    Embeds E a c := by
  rcases h1 with ⟨f, hf, hfinj⟩
  rcases h2 with ⟨g, hg, hginj⟩
  rcases isFunc_comp hM hf hg with ⟨h, hh, hspec⟩
  refine ⟨h, hh, fun x₁ x₂ z hx1 hx2 hz1 hz2 => ?_⟩
  rcases (hspec x₁ z hx1).mp hz1 with ⟨y₁, hy1, hf1, hg1⟩
  rcases (hspec x₂ z hx2).mp hz2 with ⟨y₂, hy2, hf2, hg2⟩
  have hy : y₁ = y₂ := hginj y₁ y₂ z hy1 hy2 hg1 hg2
  subst hy
  exact hfinj x₁ x₂ y₁ hx1 hx2 hf1 hf2

lemma equinum_refl (hM : IsZFModel E) (a : V) : Equinumerous E a a := isBij_id hM a

lemma equinum_symm (hM : IsZFModel E) {a b : V} (h : Equinumerous E a b) :
    Equinumerous E b a := by
  rcases h with ⟨f, ⟨hf, hfinj⟩, hfsurj⟩
  rcases zf_mkFunc hM ![f] b a (fo_app 2 0 1)
      (fun y hy => hfsurj y hy)
      (fun y _ x₁ x₂ hx1 hx2 h1 h2 => hfinj x₁ x₂ y hx1 hx2 h1 h2) with ⟨g, hg, hspec⟩
  refine ⟨g, ⟨hg, fun y₁ y₂ x hy1 hy2 h1 h2 => ?_⟩, fun x hx => ?_⟩
  · have hf1 := ((hspec y₁ x hy1).mp h1).2
    have hf2 := ((hspec y₂ x hy2).mp h2).2
    exact (hf.2 x ((hspec y₁ x hy1).mp h1).1).2 y₁ y₂ hf1 hf2
  · exact ⟨zEval hf hx, zEval_mem hf hx, (hspec _ x (zEval_mem hf hx)).mpr ⟨hx, zEval_app hf hx⟩⟩

lemma equinum_trans (hM : IsZFModel E) {a b c : V}
    (h1 : Equinumerous E a b) (h2 : Equinumerous E b c) : Equinumerous E a c := by
  rcases h1 with ⟨f, ⟨hf, hfinj⟩, hfsurj⟩
  rcases h2 with ⟨g, ⟨hg, hginj⟩, hgsurj⟩
  rcases isFunc_comp hM hf hg with ⟨h, hh, hspec⟩
  refine ⟨h, ⟨hh, fun x₁ x₂ z hx1 hx2 hz1 hz2 => ?_⟩, fun z hz => ?_⟩
  · rcases (hspec x₁ z hx1).mp hz1 with ⟨y₁, hy1, hf1, hg1⟩
    rcases (hspec x₂ z hx2).mp hz2 with ⟨y₂, hy2, hf2, hg2⟩
    have hy : y₁ = y₂ := hginj y₁ y₂ z hy1 hy2 hg1 hg2
    subst hy
    exact hfinj x₁ x₂ y₁ hx1 hx2 hf1 hf2
  · rcases hgsurj z hz with ⟨y, hy, hgy⟩
    rcases hfsurj y hy with ⟨x, hx, hfx⟩
    exact ⟨x, hx, (hspec x z hx).mpr ⟨y, hy, hfx, hgy⟩⟩

lemma embeds_of_equinum {a b : V} (h : Equinumerous E a b) : Embeds E a b := by
  rcases h with ⟨f, hf, _⟩; exact ⟨f, hf⟩

lemma embeds_congr (hM : IsZFModel E) {a a' b b' : V}
    (ha : Equinumerous E a a') (hb : Equinumerous E b b') :
    Embeds E a b ↔ Embeds E a' b' :=
  ⟨fun h => embeds_trans hM (embeds_of_equinum (equinum_symm hM ha))
      (embeds_trans hM h (embeds_of_equinum hb)),
   fun h => embeds_trans hM (embeds_of_equinum ha)
      (embeds_trans hM h (embeds_of_equinum (equinum_symm hM hb)))⟩

/-- Strict cardinal inequality `a < b`. -/
def CardLt (E : V → V → Prop) (a b : V) : Prop :=
  Embeds E a b ∧ ¬ Equinumerous E a b

/-- Choice-free Cantor-Bernstein theorem in `ZF`. -/
lemma cantor_bernstein (hM : IsZFModel E) {a b : V}
    (hab : Embeds E a b) (hba : Embeds E b a) : Equinumerous E a b := by
  rcases hab with ⟨f, hf, hfinj⟩
  rcases hba with ⟨g, hg, hginj⟩
  let closed (s : V) : Prop :=
    (∀ x, E x a → (¬ ∃ y, E y b ∧ App E g y x) → E x s) ∧
      ∀ x y z, E x s → E y b → App E f x y → App E g y z → E z s
  have hClosed : FODef E (k := 6) (fun e =>
      ∀ s : V, E s (e 5) →
        ((∀ x : V, E x (e 1) → (¬ ∃ y : V, E y (e 2) ∧ App E (e 4) y x) → E x s) ∧
         (∀ x y z : V, E x s → E y (e 2) → App E (e 3) x y → App E (e 4) y z → E z s)) →
        E (e 0) s) :=
    fo_all (fo_imp (fo_mem 0 6)
      (fo_imp
        (fo_and
          (fo_all (fo_imp (fo_mem 0 3)
            (fo_imp (fo_not (fo_ex (fo_and (fo_mem 0 5) (fo_app 7 0 1)))) (fo_mem 0 1))))
          (fo_all (fo_all (fo_all (fo_imp (fo_mem 2 3) (fo_imp (fo_mem 1 6)
            (fo_imp (fo_app 7 2 1) (fo_imp (fo_app 8 1 0) (fo_mem 0 3)))))))))
        (fo_mem 1 0)))
  rcases zf_sep hM ![a, b, f, g, zPow hM a] a hClosed with ⟨c, hc⟩
  have hc_sub : IsSubset E c a := fun x hx => ((hc x).mp hx).1
  have hc_cl : closed c := by
    refine ⟨fun x hxa hng => (hc x).mpr ⟨hxa, fun s _ hs => hs.1 x hxa hng⟩,
      fun x y z hxc hyb hfxy hgyz => ?_⟩
    have hza : E z a := (app_eq_zEval hg hyb hgyz) ▸ zEval_mem hg hyb
    exact (hc z).mpr ⟨hza, fun s hsp hs => hs.2 x y z (((hc x).mp hxc).2 s hsp hs) hyb hfxy hgyz⟩
  have hc_cases : ∀ x, E x c →
      (¬ ∃ y, E y b ∧ App E g y x) ∨ (∃ u y, E u c ∧ E y b ∧ App E f u y ∧ App E g y x) := by
    intro x hxc
    by_contra hnot
    rcases zf_sep hM ![x] c (fo_not (fo_eq 0 1)) with ⟨c', hc'⟩
    have hc'p : E c' (zPow hM a) :=
      (mem_zPow hM a c').mpr fun w hw => hc_sub w ((hc' w).mp hw).1
    have hc'cl : closed c' := by
      refine ⟨fun w hwa hng => (hc' w).mpr ⟨hc_cl.1 w hwa hng, fun hwx => ?_⟩,
        fun u y w huc' hyb hfuy hgyw => (hc' w).mpr
          ⟨hc_cl.2 u y w ((hc' u).mp huc').1 hyb hfuy hgyw, fun hwx => ?_⟩⟩
      · change w = x at hwx; subst hwx; exact hnot (Or.inl hng)
      · change w = x at hwx; subst hwx
        exact hnot (Or.inr ⟨u, y, ((hc' u).mp huc').1, hyb, hfuy, hgyw⟩)
    exact ((hc' x).mp (((hc x).mp hxc).2 c' hc'p hc'cl)).2 rfl
  have hP : FODef E (k := 5) (fun e =>
      (E (e 1) (e 4) ∧ App E (e 2) (e 1) (e 0)) ∨
      (¬ E (e 1) (e 4) ∧ App E (e 3) (e 0) (e 1))) :=
    fo_or (fo_and (fo_mem 1 4) (fo_app 2 1 0))
      (fo_and (fo_not (fo_mem 1 4)) (fo_app 3 0 1))
  rcases zf_mkFunc hM ![f, g, c] a b hP
      (fun x hxa => by
        by_cases hxc : E x c
        · exact ⟨zEval hf hxa, zEval_mem hf hxa, Or.inl ⟨hxc, zEval_app hf hxa⟩⟩
        · have hex : ∃ y, E y b ∧ App E g y x :=
            Classical.byContradiction fun hng => hxc (hc_cl.1 x hxa hng)
          rcases hex with ⟨y, hyb, hgyx⟩
          exact ⟨y, hyb, Or.inr ⟨hxc, hgyx⟩⟩)
      (fun x hxa y₁ y₂ hy1 hy2 h1 h2 => by
        rcases h1 with ⟨hxc, hf1⟩ | ⟨hnxc, hg1⟩ <;> rcases h2 with ⟨hxc2, hf2⟩ | ⟨hnxc2, hg2⟩
        · exact (hf.2 x hxa).2 y₁ y₂ hf1 hf2
        · exact False.elim (hnxc2 hxc)
        · exact False.elim (hnxc hxc2)
        · exact hginj y₁ y₂ x hy1 hy2 hg1 hg2) with ⟨h, hh, hspec⟩
  refine ⟨h, ⟨hh, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩, fun y hyb => ?_⟩
  · rcases ((hspec x₁ y hx1).mp h1).2 with ⟨hc1, hf1⟩ | ⟨hnc1, hg1⟩ <;>
    rcases ((hspec x₂ y hx2).mp h2).2 with ⟨hc2, hf2⟩ | ⟨hnc2, hg2⟩
    · exact hfinj x₁ x₂ y hx1 hx2 hf1 hf2
    · exact False.elim (hnc2 (hc_cl.2 x₁ y x₂ hc1 ((hspec x₁ y hx1).mp h1).1 hf1 hg2))
    · exact False.elim (hnc1 (hc_cl.2 x₂ y x₁ hc2 ((hspec x₂ y hx2).mp h2).1 hf2 hg1))
    · exact (hg.2 y ((hspec x₁ y hx1).mp h1).1).2 x₁ x₂ hg1 hg2
  · let z := zEval hg hyb
    have hza : E z a := zEval_mem hg hyb
    have hgyz : App E g y z := zEval_app hg hyb
    by_cases hzc : E z c
    · rcases hc_cases z hzc with hng | ⟨u, y', huc, hy'b, hfuy', hgy'z⟩
      · exact False.elim (hng ⟨y, hyb, hgyz⟩)
      · have hyy : y' = y := hginj y' y z hy'b hyb hgy'z hgyz
        subst hyy
        exact ⟨u, hc_sub u huc, (hspec u y' (hc_sub u huc)).mpr ⟨hy'b, Or.inl ⟨huc, hfuy'⟩⟩⟩
    · exact ⟨z, hza, (hspec z y hza).mpr ⟨hyb, Or.inr ⟨hzc, hgyz⟩⟩⟩

/-- Cantor's theorem in `ZF`: `a < 𝒫(a)`. -/
lemma embeds_zPow (hM : IsZFModel E) (a : V) : Embeds E a (zPow hM a) := by
  have hP : FODef E (k := 2) (fun e => ∀ w : V, E w (e 0) ↔ w = e 1) :=
    fo_all (fo_iff (fo_mem 0 1) (fo_eq 0 2))
  rcases zf_mkFunc hM ![] a (zPow hM a) hP
      (fun x hxa => ⟨zSng hM x, (mem_zPow hM a _).mpr fun w hw => by
          rw [mem_zSng hM] at hw; subst hw; exact hxa, mem_zSng hM x⟩)
      (fun x _ y₁ y₂ _ _ h1 h2 => hM.ext y₁ y₂ fun w => (h1 w).trans (h2 w).symm)
    with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩
  have hm1 := ((hspec x₁ y hx1).mp h1).2 x₁
  have hm2 := ((hspec x₂ y hx2).mp h2).2 x₁
  have h12 : x₁ = x₂ := hm2.mp (hm1.mpr rfl)
  exact h12

lemma not_embeds_zPow_self (hM : IsZFModel E) (a : V) : ¬ Embeds E (zPow hM a) a := by
  rintro ⟨g, hg, hginj⟩
  have hD : FODef E (k := 3) (fun e =>
      ∀ s : V, E s (e 2) → App E (e 1) s (e 0) → ¬ E (e 0) s) :=
    fo_all (fo_imp (fo_mem 0 3) (fo_imp (fo_app 2 0 1) (fo_not (fo_mem 1 0))))
  rcases zf_sep hM ![g, zPow hM a] a hD with ⟨d, hd⟩
  have hdp : E d (zPow hM a) := (mem_zPow hM a d).mpr fun x hx => ((hd x).mp hx).1
  let x := zEval hg hdp
  have hxa : E x a := zEval_mem hg hdp
  have hgdx : App E g d x := zEval_app hg hdp
  by_cases hxd : E x d
  · exact ((hd x).mp hxd).2 d hdp hgdx hxd
  · refine hxd ((hd x).mpr ⟨hxa, fun s hsp hgsx hxs => ?_⟩)
    have hsd : s = d := hginj s d x hsp hdp hgsx hgdx
    subst hsd; exact hxd hxs

lemma cardLt_zPow (hM : IsZFModel E) (a : V) : CardLt E a (zPow hM a) :=
  ⟨embeds_zPow hM a, fun heq =>
    not_embeds_zPow_self hM a (embeds_of_equinum (equinum_symm hM heq))⟩

/-! ### Cardinal arithmetic on `zSum`, `zProd`, `zPow`, `zFuncSet` -/

lemma zSum_embeds (hM : IsZFModel E) {a₁ a₂ b₁ b₂ : V}
    (ha : Embeds E a₁ a₂) (hb : Embeds E b₁ b₂) :
    Embeds E (zSum hM a₁ b₁) (zSum hM a₂ b₂) := by
  rcases ha with ⟨f, hf, hfinj⟩
  rcases hb with ⟨g, hg, hginj⟩
  have hP : FODef E (k := 8) (fun e =>
      (∃ x x', E x (e 4) ∧ IsOrderedPair E (e 6) x (e 1) ∧
        App E (e 2) x x' ∧ IsOrderedPair E (e 6) x' (e 0)) ∨
      (∃ y y', E y (e 5) ∧ IsOrderedPair E (e 7) y (e 1) ∧
        App E (e 3) y y' ∧ IsOrderedPair E (e 7) y' (e 0))) :=
    fo_or
      (fo_ex (fo_ex (fo_and (fo_mem 1 6) (fo_and (fo_orderedPair 8 1 3)
        (fo_and (fo_app 4 1 0) (fo_orderedPair 8 0 2))))))
      (fo_ex (fo_ex (fo_and (fo_mem 1 7) (fo_and (fo_orderedPair 9 1 3)
        (fo_and (fo_app 5 1 0) (fo_orderedPair 9 0 2))))))
  rcases zf_mkFunc hM ![f, g, a₁, b₁, zEmpty hM, zOne hM] (zSum hM a₁ b₁) (zSum hM a₂ b₂) hP
      (fun u hu => by
        rcases (mem_zSum hM a₁ b₁ u).mp hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact ⟨zInl hM (zEval hf hx), inl_mem_zSum hM (zEval_mem hf hx),
            Or.inl ⟨x, zEval hf hx, hx, isOrderedPair_zOPair hM _ _,
              zEval_app hf hx, isOrderedPair_zOPair hM _ _⟩⟩
        · exact ⟨zInr hM (zEval hg hy), inr_mem_zSum hM (zEval_mem hg hy),
            Or.inr ⟨y, zEval hg hy, hy, isOrderedPair_zOPair hM _ _,
              zEval_app hg hy, isOrderedPair_zOPair hM _ _⟩⟩)
      (fun u _ v₁ v₂ _ _ h1 h2 => by
        rcases h1 with ⟨x₁, x₁', hx1, hu1, hf1, hv1⟩ | ⟨y₁, y₁', hy1, hu1, hg1, hv1⟩ <;>
        rcases h2 with ⟨x₂, x₂', _, hu2, hf2, hv2⟩ | ⟨y₂, y₂', _, hu2, hg2, hv2⟩
        · have hx : x₁ = x₂ := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          subst hx
          have hx' : x₁' = x₂' := (hf.2 x₁ hx1).2 x₁' x₂' hf1 hf2
          subst hx'
          exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm
        · exact False.elim (zInl_ne_zInr hM x₁ y₂
            ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
        · exact False.elim (zInl_ne_zInr hM x₂ y₁
            ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
        · have hy : y₁ = y₂ := zInr_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          subst hy
          have hy' : y₁' = y₂' := (hg.2 y₁ hy1).2 y₁' y₂' hg1 hg2
          subst hy'
          exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm) with ⟨h, hh, hspec⟩
  refine ⟨h, hh, fun u₁ u₂ v hu1 hu2 h1 h2 => ?_⟩
  rcases ((hspec u₁ v hu1).mp h1).2 with
    ⟨x₁, x₁', hx1, hp1, hf1, hv1⟩ | ⟨y₁, y₁', hy1, hp1, hg1, hv1⟩ <;>
  rcases ((hspec u₂ v hu2).mp h2).2 with
    ⟨x₂, x₂', hx2, hp2, hf2, hv2⟩ | ⟨y₂, y₂', hy2, hp2, hg2, hv2⟩
  · have hx' : x₁' = x₂' := zInl_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))
    subst hx'
    have hx : x₁ = x₂ := hfinj x₁ x₂ x₁' hx1 hx2 hf1 hf2
    subst hx
    exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm
  · exact False.elim (zInl_ne_zInr hM x₁' y₂' ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2)))
  · exact False.elim (zInl_ne_zInr hM x₂' y₁' ((eq_zOPair hM hv2).symm.trans (eq_zOPair hM hv1)))
  · have hy' : y₁' = y₂' := zInr_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))
    subst hy'
    have hy : y₁ = y₂ := hginj y₁ y₂ y₁' hy1 hy2 hg1 hg2
    subst hy
    exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm

lemma zSum_congr (hM : IsZFModel E) {a₁ a₂ b₁ b₂ : V}
    (ha : Equinumerous E a₁ a₂) (hb : Equinumerous E b₁ b₂) :
    Equinumerous E (zSum hM a₁ b₁) (zSum hM a₂ b₂) :=
  cantor_bernstein hM
    (zSum_embeds hM (embeds_of_equinum ha) (embeds_of_equinum hb))
    (zSum_embeds hM (embeds_of_equinum (equinum_symm hM ha))
      (embeds_of_equinum (equinum_symm hM hb)))

lemma embeds_inl (hM : IsZFModel E) (a b : V) : Embeds E a (zSum hM a b) := by
  rcases zf_mkFunc hM ![zEmpty hM] a (zSum hM a b) (fo_orderedPair 2 1 0)
      (fun x hx => ⟨zInl hM x, inl_mem_zSum hM hx, isOrderedPair_zOPair hM _ _⟩)
      (fun _ _ _ _ _ _ h1 h2 => (eq_zOPair hM h1).trans (eq_zOPair hM h2).symm)
    with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩
  exact zInl_inj hM ((eq_zOPair hM ((hspec x₁ y hx1).mp h1).2).symm.trans
    (eq_zOPair hM ((hspec x₂ y hx2).mp h2).2))

lemma embeds_inr (hM : IsZFModel E) (a b : V) : Embeds E b (zSum hM a b) := by
  rcases zf_mkFunc hM ![zOne hM] b (zSum hM a b) (fo_orderedPair 2 1 0)
      (fun y hy => ⟨zInr hM y, inr_mem_zSum hM hy, isOrderedPair_zOPair hM _ _⟩)
      (fun _ _ _ _ _ _ h1 h2 => (eq_zOPair hM h1).trans (eq_zOPair hM h2).symm)
    with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun y₁ y₂ z hy1 hy2 h1 h2 => ?_⟩
  exact zInr_inj hM ((eq_zOPair hM ((hspec y₁ z hy1).mp h1).2).symm.trans
    (eq_zOPair hM ((hspec y₂ z hy2).mp h2).2))

lemma zProd_embeds (hM : IsZFModel E) {a₁ a₂ b₁ b₂ : V}
    (ha : Embeds E a₁ a₂) (hb : Embeds E b₁ b₂) :
    Embeds E (zProd hM a₁ b₁) (zProd hM a₂ b₂) := by
  rcases ha with ⟨f, hf, hfinj⟩
  rcases hb with ⟨g, hg, hginj⟩
  have hP : FODef E (k := 6) (fun e =>
      ∃ x y x' y', E x (e 4) ∧ E y (e 5) ∧ IsOrderedPair E x y (e 1) ∧
        App E (e 2) x x' ∧ App E (e 3) y y' ∧ IsOrderedPair E x' y' (e 0)) :=
    fo_ex (fo_ex (fo_ex (fo_ex
      (fo_and (fo_mem 3 8) (fo_and (fo_mem 2 9) (fo_and (fo_orderedPair 3 2 5)
        (fo_and (fo_app 6 3 1) (fo_and (fo_app 7 2 0) (fo_orderedPair 1 0 4)))))))))
  rcases zf_mkFunc hM ![f, g, a₁, b₁] (zProd hM a₁ b₁) (zProd hM a₂ b₂) hP
      (fun u hu => by
        rcases (mem_zProd hM a₁ b₁ u).mp hu with ⟨x, y, hx, hy, rfl⟩
        exact ⟨zOPair hM (zEval hf hx) (zEval hg hy),
          (opair_mem_zProd hM).mpr ⟨zEval_mem hf hx, zEval_mem hg hy⟩,
          x, y, zEval hf hx, zEval hg hy, hx, hy, isOrderedPair_zOPair hM x y,
          zEval_app hf hx, zEval_app hg hy, isOrderedPair_zOPair hM _ _⟩)
      (fun _ _ _ _ _ _ ⟨x₁, y₁, x₁', y₁', hx1, hy1, hu1, hf1, hg1, hv1⟩
          ⟨x₂, y₂, x₂', y₂', _, _, hu2, hf2, hg2, hv2⟩ => by
        rcases zOPair_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)) with ⟨rfl, rfl⟩
        have hx' : x₁' = x₂' := (hf.2 x₁ hx1).2 x₁' x₂' hf1 hf2
        have hy' : y₁' = y₂' := (hg.2 y₁ hy1).2 y₁' y₂' hg1 hg2
        subst hx'; subst hy'
        exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm) with ⟨h, hh, hspec⟩
  refine ⟨h, hh, fun u₁ u₂ v hu1 hu2 h1 h2 => ?_⟩
  rcases ((hspec u₁ v hu1).mp h1).2 with ⟨x₁, y₁, x₁', y₁', hx1, hy1, hp1, hf1, hg1, hv1⟩
  rcases ((hspec u₂ v hu2).mp h2).2 with ⟨x₂, y₂, x₂', y₂', hx2, hy2, hp2, hf2, hg2, hv2⟩
  rcases zOPair_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2)) with ⟨rfl, rfl⟩
  have hx : x₁ = x₂ := hfinj x₁ x₂ x₁' hx1 hx2 hf1 hf2
  have hy : y₁ = y₂ := hginj y₁ y₂ y₁' hy1 hy2 hg1 hg2
  subst hx; subst hy
  exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm

lemma zProd_congr (hM : IsZFModel E) {a₁ a₂ b₁ b₂ : V}
    (ha : Equinumerous E a₁ a₂) (hb : Equinumerous E b₁ b₂) :
    Equinumerous E (zProd hM a₁ b₁) (zProd hM a₂ b₂) :=
  cantor_bernstein hM
    (zProd_embeds hM (embeds_of_equinum ha) (embeds_of_equinum hb))
    (zProd_embeds hM (embeds_of_equinum (equinum_symm hM ha))
      (embeds_of_equinum (equinum_symm hM hb)))

lemma embeds_prod_left (hM : IsZFModel E) (a : V) {b y₀ : V} (hy : E y₀ b) :
    Embeds E a (zProd hM a b) := by
  rcases zf_mkFunc hM ![y₀] a (zProd hM a b) (fo_orderedPair 1 2 0)
      (fun x hx => ⟨zOPair hM x y₀, (opair_mem_zProd hM).mpr ⟨hx, hy⟩,
        isOrderedPair_zOPair hM x y₀⟩)
      (fun _ _ _ _ _ _ h1 h2 => (eq_zOPair hM h1).trans (eq_zOPair hM h2).symm)
    with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun x₁ x₂ p hx1 hx2 h1 h2 => ?_⟩
  exact (zOPair_inj hM ((eq_zOPair hM ((hspec x₁ p hx1).mp h1).2).symm.trans
    (eq_zOPair hM ((hspec x₂ p hx2).mp h2).2))).1

lemma embeds_prod_right (hM : IsZFModel E) {a x₀ : V} (hx : E x₀ a) (b : V) :
    Embeds E b (zProd hM a b) := by
  rcases zf_mkFunc hM ![x₀] b (zProd hM a b) (fo_orderedPair 2 1 0)
      (fun y hy => ⟨zOPair hM x₀ y, (opair_mem_zProd hM).mpr ⟨hx, hy⟩,
        isOrderedPair_zOPair hM x₀ y⟩)
      (fun _ _ _ _ _ _ h1 h2 => (eq_zOPair hM h1).trans (eq_zOPair hM h2).symm)
    with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun y₁ y₂ p hy1 hy2 h1 h2 => ?_⟩
  exact (zOPair_inj hM ((eq_zOPair hM ((hspec y₁ p hy1).mp h1).2).symm.trans
    (eq_zOPair hM ((hspec y₂ p hy2).mp h2).2))).2

lemma zSum_self_equinum_two_prod (hM : IsZFModel E) (a : V) :
    Equinumerous E (zSum hM a a) (zProd hM (zTwo hM) a) := by
  suffices heq : zSum hM a a = zProd hM (zTwo hM) a from heq ▸ equinum_refl hM _
  refine hM.ext _ _ fun z => ?_
  rw [mem_zSum hM, mem_zProd hM]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨zEmpty hM, x, (mem_zTwo hM _).mpr (Or.inl rfl), hx, rfl⟩
    · exact ⟨zOne hM, x, (mem_zTwo hM _).mpr (Or.inr rfl), hx, rfl⟩
  · rintro ⟨t, x, ht, hx, rfl⟩
    rcases (mem_zTwo hM t).mp ht with rfl | rfl
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

lemma zSum_mul_right (hM : IsZFModel E) (a b c : V) :
    Equinumerous E (zProd hM (zSum hM a b) c) (zSum hM (zProd hM a c) (zProd hM b c)) := by
  have hP : FODef E (k := 4) (fun e =>
      (∃ x y p u, IsOrderedPair E (e 2) x u ∧ IsOrderedPair E u y (e 1) ∧
        IsOrderedPair E x y p ∧ IsOrderedPair E (e 2) p (e 0)) ∨
      (∃ x y p u, IsOrderedPair E (e 3) x u ∧ IsOrderedPair E u y (e 1) ∧
        IsOrderedPair E x y p ∧ IsOrderedPair E (e 3) p (e 0))) :=
    fo_or
      (fo_ex (fo_ex (fo_ex (fo_ex (fo_and (fo_orderedPair 6 3 0)
        (fo_and (fo_orderedPair 0 2 5) (fo_and (fo_orderedPair 3 2 1) (fo_orderedPair 6 1 4))))))))
      (fo_ex (fo_ex (fo_ex (fo_ex (fo_and (fo_orderedPair 7 3 0)
        (fo_and (fo_orderedPair 0 2 5) (fo_and (fo_orderedPair 3 2 1) (fo_orderedPair 7 1 4))))))))
  let lhs := zProd hM (zSum hM a b) c
  let rhs := zSum hM (zProd hM a c) (zProd hM b c)
  rcases zf_mkFunc hM ![zEmpty hM, zOne hM] lhs rhs hP
      (fun q hq => by
        rcases (mem_zProd hM _ _ q).mp hq with ⟨u, y, hu, hy, rfl⟩
        rcases (mem_zSum hM a b u).mp hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact ⟨zInl hM (zOPair hM x y), inl_mem_zSum hM ((opair_mem_zProd hM).mpr ⟨hx, hy⟩),
            Or.inl ⟨x, y, zOPair hM x y, zInl hM x, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _⟩⟩
        · exact ⟨zInr hM (zOPair hM x y), inr_mem_zSum hM ((opair_mem_zProd hM).mpr ⟨hx, hy⟩),
            Or.inr ⟨x, y, zOPair hM x y, zInr hM x, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _⟩⟩)
      (fun _ _ _ _ _ _ h1 h2 => by
        rcases h1 with ⟨x₁, y₁, p₁, u₁, hu1, hq1, hp1, hr1⟩ |
          ⟨x₁, y₁, p₁, u₁, hu1, hq1, hp1, hr1⟩ <;>
        rcases h2 with ⟨x₂, y₂, p₂, u₂, hu2, hq2, hp2, hr2⟩ |
          ⟨x₂, y₂, p₂, u₂, hu2, hq2, hp2, hr2⟩
        · rcases zOPair_inj hM ((eq_zOPair hM hq1).symm.trans (eq_zOPair hM hq2)) with ⟨rfl, rfl⟩
          have hx := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)); subst hx
          have hp := (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm; subst hp
          exact (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm
        · rcases zOPair_inj hM ((eq_zOPair hM hq1).symm.trans (eq_zOPair hM hq2)) with ⟨rfl, _⟩
          exact False.elim (zInl_ne_zInr hM x₁ x₂
            ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
        · rcases zOPair_inj hM ((eq_zOPair hM hq1).symm.trans (eq_zOPair hM hq2)) with ⟨rfl, _⟩
          exact False.elim (zInl_ne_zInr hM x₂ x₁
            ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
        · rcases zOPair_inj hM ((eq_zOPair hM hq1).symm.trans (eq_zOPair hM hq2)) with ⟨rfl, rfl⟩
          have hx := zInr_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)); subst hx
          have hp := (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm; subst hp
          exact (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm) with ⟨f, hf, hspec⟩
  refine ⟨f, ⟨hf, fun q₁ q₂ r hq1 hq2 h1 h2 => ?_⟩, fun r hr => ?_⟩
  · rcases ((hspec q₁ r hq1).mp h1).2 with ⟨x₁, y₁, p₁, u₁, hu1, hqq1, hp1, hr1⟩ |
      ⟨x₁, y₁, p₁, u₁, hu1, hqq1, hp1, hr1⟩ <;>
    rcases ((hspec q₂ r hq2).mp h2).2 with ⟨x₂, y₂, p₂, u₂, hu2, hqq2, hp2, hr2⟩ |
      ⟨x₂, y₂, p₂, u₂, hu2, hqq2, hp2, hr2⟩
    · have hp := zInl_inj hM ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)); subst hp
      rcases zOPair_inj hM ((eq_zOPair hM hp1).symm.trans (eq_zOPair hM hp2)) with ⟨rfl, rfl⟩
      have hu := (eq_zOPair hM hu1).trans (eq_zOPair hM hu2).symm; subst hu
      exact (eq_zOPair hM hqq1).trans (eq_zOPair hM hqq2).symm
    · exact False.elim (zInl_ne_zInr hM p₁ p₂ ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)))
    · exact False.elim (zInl_ne_zInr hM p₂ p₁ ((eq_zOPair hM hr2).symm.trans (eq_zOPair hM hr1)))
    · have hp := zInr_inj hM ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)); subst hp
      rcases zOPair_inj hM ((eq_zOPair hM hp1).symm.trans (eq_zOPair hM hp2)) with ⟨rfl, rfl⟩
      have hu := (eq_zOPair hM hu1).trans (eq_zOPair hM hu2).symm; subst hu
      exact (eq_zOPair hM hqq1).trans (eq_zOPair hM hqq2).symm
  · rcases (mem_zSum hM _ _ r).mp hr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rcases (mem_zProd hM a c p).mp hp with ⟨x, y, hx, hy, rfl⟩
      have hq : E (zOPair hM (zInl hM x) y) lhs :=
        (opair_mem_zProd hM).mpr ⟨inl_mem_zSum hM hx, hy⟩
      exact ⟨_, hq, (hspec _ _ hq).mpr ⟨hr, Or.inl ⟨x, y, _, _, isOrderedPair_zOPair hM _ _,
        isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _⟩⟩⟩
    · rcases (mem_zProd hM b c p).mp hp with ⟨x, y, hx, hy, rfl⟩
      have hq : E (zOPair hM (zInr hM x) y) lhs :=
        (opair_mem_zProd hM).mpr ⟨inr_mem_zSum hM hx, hy⟩
      exact ⟨_, hq, (hspec _ _ hq).mpr ⟨hr, Or.inr ⟨x, y, _, _, isOrderedPair_zOPair hM _ _,
        isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _⟩⟩⟩

lemma zPow_mono (hM : IsZFModel E) {a b : V} (hab : Embeds E a b) :
    Embeds E (zPow hM a) (zPow hM b) := by
  rcases hab with ⟨f, hf, hfinj⟩
  have hP : FODef E (k := 3) (fun e =>
      ∀ y : V, E y (e 0) ↔ ∃ x : V, E x (e 1) ∧ App E (e 2) x y) :=
    fo_all (fo_iff (fo_mem 0 1) (fo_ex (fo_and (fo_mem 0 3) (fo_app 4 0 1))))
  have hImg : ∀ s, E s (zPow hM a) →
      ∃ t, E t (zPow hM b) ∧ ∀ y, E y t ↔ ∃ x, E x s ∧ App E f x y := by
    intro s hs
    rcases zf_sep hM ![s, f] b (fo_ex (fo_and (fo_mem 0 2) (fo_app 3 0 1))) with ⟨t, ht⟩
    refine ⟨t, (mem_zPow hM b t).mpr fun y hy => ((ht y).mp hy).1, fun y => (ht y).trans ?_⟩
    exact ⟨fun h => h.2, fun ⟨x, hxs, hfxy⟩ =>
      ⟨(app_eq_zEval hf ((mem_zPow hM a s).mp hs x hxs) hfxy) ▸
        zEval_mem hf ((mem_zPow hM a s).mp hs x hxs), x, hxs, hfxy⟩⟩
  rcases zf_mkFunc hM ![f] (zPow hM a) (zPow hM b) hP hImg
      (fun _ _ t₁ t₂ _ _ h1 h2 => hM.ext t₁ t₂ fun y => (h1 y).trans (h2 y).symm)
    with ⟨g, hg, hspec⟩
  refine ⟨g, hg, fun s₁ s₂ t hs1 hs2 h1 h2 => hM.ext s₁ s₂ fun x => ?_⟩
  have ht1 := ((hspec s₁ t hs1).mp h1).2
  have ht2 := ((hspec s₂ t hs2).mp h2).2
  constructor
  · intro hx1
    have hxa : E x a := (mem_zPow hM a s₁).mp hs1 x hx1
    rcases (ht2 (zEval hf hxa)).mp ((ht1 _).mpr ⟨x, hx1, zEval_app hf hxa⟩) with ⟨x', hx'2, hfx'⟩
    have hxx : x' = x :=
      hfinj x' x _ ((mem_zPow hM a s₂).mp hs2 x' hx'2) hxa hfx' (zEval_app hf hxa)
    subst hxx; exact hx'2
  · intro hx2
    have hxa : E x a := (mem_zPow hM a s₂).mp hs2 x hx2
    rcases (ht1 (zEval hf hxa)).mp ((ht2 _).mpr ⟨x, hx2, zEval_app hf hxa⟩) with ⟨x', hx'1, hfx'⟩
    have hxx : x' = x :=
      hfinj x' x _ ((mem_zPow hM a s₁).mp hs1 x' hx'1) hxa hfx' (zEval_app hf hxa)
    subst hxx; exact hx'1

lemma zPow_congr (hM : IsZFModel E) {a b : V} (hab : Equinumerous E a b) :
    Equinumerous E (zPow hM a) (zPow hM b) :=
  cantor_bernstein hM (zPow_mono hM (embeds_of_equinum hab))
    (zPow_mono hM (embeds_of_equinum (equinum_symm hM hab)))

lemma zPow_zSum (hM : IsZFModel E) (a b : V) :
    Equinumerous E (zPow hM (zSum hM a b)) (zProd hM (zPow hM a) (zPow hM b)) := by
  have hP : FODef E (k := 6) (fun e =>
      ∃ u v : V, E u (e 2) ∧ E v (e 3) ∧ IsOrderedPair E u v (e 0) ∧
        (∀ x : V, E x u ↔ ∃ p, IsOrderedPair E (e 4) x p ∧ E p (e 1)) ∧
        (∀ y : V, E y v ↔ ∃ p, IsOrderedPair E (e 5) y p ∧ E p (e 1))) :=
    fo_ex (fo_ex (fo_and (fo_mem 1 4) (fo_and (fo_mem 0 5) (fo_and (fo_orderedPair 1 0 2)
      (fo_and
        (fo_all (fo_iff (fo_mem 0 2) (fo_ex (fo_and (fo_orderedPair 8 1 0) (fo_mem 0 5)))))
        (fo_all (fo_iff (fo_mem 0 1) (fo_ex (fo_and (fo_orderedPair 9 1 0) (fo_mem 0 5))))))))))
  have htot : ∀ s, E s (zPow hM (zSum hM a b)) →
      ∃ q, E q (zProd hM (zPow hM a) (zPow hM b)) ∧
        ∃ u v, E u (zPow hM a) ∧ E v (zPow hM b) ∧ IsOrderedPair E u v q ∧
          (∀ x, E x u ↔ ∃ p, IsOrderedPair E (zEmpty hM) x p ∧ E p s) ∧
          (∀ y, E y v ↔ ∃ p, IsOrderedPair E (zOne hM) y p ∧ E p s) := by
    intro s hs
    rcases zf_sep hM ![zEmpty hM, s] a
        (fo_ex (fo_and (fo_orderedPair 2 1 0) (fo_mem 0 3))) with ⟨u, hu⟩
    rcases zf_sep hM ![zOne hM, s] b
        (fo_ex (fo_and (fo_orderedPair 2 1 0) (fo_mem 0 3))) with ⟨v, hv⟩
    have hup : E u (zPow hM a) := (mem_zPow hM a u).mpr fun x hx => ((hu x).mp hx).1
    have hvp : E v (zPow hM b) := (mem_zPow hM b v).mpr fun y hy => ((hv y).mp hy).1
    have hu' : ∀ x, E x u ↔ ∃ p, IsOrderedPair E (zEmpty hM) x p ∧ E p s := by
      intro x; rw [hu]; refine ⟨fun h => h.2, fun ⟨p, hop, hps⟩ => ⟨?_, p, hop, hps⟩⟩
      have hp := eq_zOPair hM hop; subst hp
      rcases (mem_zSum hM a b _).mp ((mem_zPow hM _ s).mp hs _ hps) with
        ⟨x', hx', h1⟩ | ⟨y', _, h2⟩
      · exact zInl_inj hM h1 ▸ hx'
      · exact False.elim (zInl_ne_zInr hM x y' h2)
    have hv' : ∀ y, E y v ↔ ∃ p, IsOrderedPair E (zOne hM) y p ∧ E p s := by
      intro y; rw [hv]; refine ⟨fun h => h.2, fun ⟨p, hop, hps⟩ => ⟨?_, p, hop, hps⟩⟩
      have hp := eq_zOPair hM hop; subst hp
      rcases (mem_zSum hM a b _).mp ((mem_zPow hM _ s).mp hs _ hps) with
        ⟨x', _, h1⟩ | ⟨y', hy', h2⟩
      · exact False.elim (zInl_ne_zInr hM x' y h1.symm)
      · exact zInr_inj hM h2 ▸ hy'
    exact ⟨zOPair hM u v, (opair_mem_zProd hM).mpr ⟨hup, hvp⟩,
      u, v, hup, hvp, isOrderedPair_zOPair hM u v, hu', hv'⟩
  rcases zf_mkFunc hM ![zPow hM a, zPow hM b, zEmpty hM, zOne hM]
      (zPow hM (zSum hM a b)) (zProd hM (zPow hM a) (zPow hM b)) hP htot
      (fun _ _ _ _ _ _ ⟨u₁, v₁, _, _, hq1, hu1, hv1⟩ ⟨u₂, v₂, _, _, hq2, hu2, hv2⟩ => by
        have hu : u₁ = u₂ := hM.ext u₁ u₂ fun x => (hu1 x).trans (hu2 x).symm
        have hv : v₁ = v₂ := hM.ext v₁ v₂ fun y => (hv1 y).trans (hv2 y).symm
        subst hu; subst hv
        exact (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm) with ⟨f, hf, hspec⟩
  refine ⟨f, ⟨hf, fun s₁ s₂ q hs1 hs2 h1 h2 => hM.ext s₁ s₂ fun p => ?_⟩, fun q hq => ?_⟩
  · rcases ((hspec s₁ q hs1).mp h1).2 with ⟨u₁, v₁, _, _, hq1, hu1, hv1⟩
    rcases ((hspec s₂ q hs2).mp h2).2 with ⟨u₂, v₂, _, _, hq2, hu2, hv2⟩
    rcases zOPair_inj hM ((eq_zOPair hM hq1).symm.trans (eq_zOPair hM hq2)) with ⟨rfl, rfl⟩
    constructor
    · intro hp1
      rcases (mem_zSum hM a b p).mp ((mem_zPow hM _ s₁).mp hs1 p hp1) with
        ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
      · rcases (hu2 x).mp ((hu1 x).mpr ⟨_, isOrderedPair_zOPair hM _ _, hp1⟩) with ⟨p', hop, hp2⟩
        have hpeq := eq_zOPair hM hop; rw [hpeq] at hp2; exact hp2
      · rcases (hv2 y).mp ((hv1 y).mpr ⟨_, isOrderedPair_zOPair hM _ _, hp1⟩) with ⟨p', hop, hp2⟩
        have hpeq := eq_zOPair hM hop; rw [hpeq] at hp2; exact hp2
    · intro hp2
      rcases (mem_zSum hM a b p).mp ((mem_zPow hM _ s₂).mp hs2 p hp2) with
        ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
      · rcases (hu1 x).mp ((hu2 x).mpr ⟨_, isOrderedPair_zOPair hM _ _, hp2⟩) with ⟨p', hop, hp1⟩
        have hpeq := eq_zOPair hM hop; rw [hpeq] at hp1; exact hp1
      · rcases (hv1 y).mp ((hv2 y).mpr ⟨_, isOrderedPair_zOPair hM _ _, hp2⟩) with ⟨p', hop, hp1⟩
        have hpeq := eq_zOPair hM hop; rw [hpeq] at hp1; exact hp1
  · rcases (mem_zProd hM _ _ q).mp hq with ⟨u, v, hup, hvp, rfl⟩
    let s := zSum hM u v
    have hsp : E s (zPow hM (zSum hM a b)) := (mem_zPow hM _ s).mpr fun p hp => by
      rcases (mem_zSum hM u v p).mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact inl_mem_zSum hM ((mem_zPow hM a u).mp hup x hx)
      · exact inr_mem_zSum hM ((mem_zPow hM b v).mp hvp y hy)
    refine ⟨s, hsp, (hspec s _ hsp).mpr ⟨hq, u, v, hup, hvp, isOrderedPair_zOPair hM u v, ?_, ?_⟩⟩
    · intro x
      refine ⟨fun hx => ⟨zInl hM x, isOrderedPair_zOPair hM _ _, inl_mem_zSum hM hx⟩,
        fun ⟨p, hop, hps⟩ => ?_⟩
      have hp := eq_zOPair hM hop; subst hp
      rcases (mem_zSum hM u v _).mp hps with ⟨x', hx', h1⟩ | ⟨y', _, h2⟩
      · exact zInl_inj hM h1 ▸ hx'
      · exact False.elim (zInl_ne_zInr hM x y' h2)
    · intro y
      refine ⟨fun hy => ⟨zInr hM y, isOrderedPair_zOPair hM _ _, inr_mem_zSum hM hy⟩,
        fun ⟨p, hop, hps⟩ => ?_⟩
      have hp := eq_zOPair hM hop; subst hp
      rcases (mem_zSum hM u v _).mp hps with ⟨x', _, h1⟩ | ⟨y', hy', h2⟩
      · exact False.elim (zInl_ne_zInr hM x' y h1.symm)
      · exact zInr_inj hM h2 ▸ hy'

lemma zFuncSet_zTwo_equinum_zPow (hM : IsZFModel E) (a : V) :
    Equinumerous E (zFuncSet hM a (zTwo hM)) (zPow hM a) := by
  have hP : FODef E (k := 3) (fun e =>
      ∀ x : V, E x (e 0) ↔ App E (e 1) x (e 2)) :=
    fo_all (fo_iff (fo_mem 0 1) (fo_app 2 0 3))
  have htot : ∀ f, E f (zFuncSet hM a (zTwo hM)) →
      ∃ s, E s (zPow hM a) ∧ ∀ x, E x s ↔ App E f x (zOne hM) := by
    intro f hf
    have hff := (mem_zFuncSet hM a (zTwo hM) f).mp hf
    rcases zf_sep hM ![f, zOne hM] a (fo_app 1 0 2) with ⟨s, hs⟩
    refine ⟨s, (mem_zPow hM a s).mpr fun x hx => ((hs x).mp hx).1, fun x => (hs x).trans ?_⟩
    refine ⟨fun h => h.2, fun ⟨p, hp, hop⟩ => ⟨?_, p, hp, hop⟩⟩
    rcases hff.1 p hp with ⟨x', y', hx', _, hop'⟩
    exact (zOPair_inj hM ((eq_zOPair hM hop).symm.trans (eq_zOPair hM hop'))).1 ▸ hx'
  rcases zf_mkFunc hM ![zOne hM] (zFuncSet hM a (zTwo hM)) (zPow hM a) hP htot
      (fun _ _ s₁ s₂ _ _ h1 h2 => hM.ext s₁ s₂ fun x => (h1 x).trans (h2 x).symm)
    with ⟨g, hg, hspec⟩
  refine ⟨g, ⟨hg, fun f₁ f₂ s hf1 hf2 h1 h2 => ?_⟩, fun s hs => ?_⟩
  · have hff1 := (mem_zFuncSet hM a (zTwo hM) f₁).mp hf1
    have hff2 := (mem_zFuncSet hM a (zTwo hM) f₂).mp hf2
    refine func_ext hM hff1 hff2 fun x hx => ?_
    have hs1 := ((hspec f₁ s hf1).mp h1).2 x
    have hs2 := ((hspec f₂ s hf2).mp h2).2 x
    rcases (mem_zTwo hM (zEval hff1 hx)).mp (zEval_mem hff1 hx) with he1 | he1 <;>
    rcases (mem_zTwo hM (zEval hff2 hx)).mp (zEval_mem hff2 hx) with he2 | he2
    · exact he1.trans he2.symm
    · have : App E f₁ x (zOne hM) := hs1.mp (hs2.mpr (he2 ▸ zEval_app hff2 hx))
      exact False.elim (zZero_ne_zOne hM (he1.symm.trans (app_eq_zEval hff1 hx this).symm))
    · have : App E f₂ x (zOne hM) := hs2.mp (hs1.mpr (he1 ▸ zEval_app hff1 hx))
      exact False.elim (zZero_ne_zOne hM (he2.symm.trans (app_eq_zEval hff2 hx this).symm))
    · exact he1.trans he2.symm
  · have hInd : FODef E (k := 5) (fun e =>
        (E (e 1) (e 2) ∧ e 0 = e 4) ∨ (¬ E (e 1) (e 2) ∧ e 0 = e 3)) :=
      fo_or (fo_and (fo_mem 1 2) (fo_eq 0 4)) (fo_and (fo_not (fo_mem 1 2)) (fo_eq 0 3))
    rcases zf_mkFunc hM ![s, zEmpty hM, zOne hM] a (zTwo hM) hInd
        (fun x _ => by
          by_cases hxs : E x s
          · exact ⟨zOne hM, (mem_zTwo hM _).mpr (Or.inr rfl), Or.inl ⟨hxs, rfl⟩⟩
          · exact ⟨zEmpty hM, (mem_zTwo hM _).mpr (Or.inl rfl), Or.inr ⟨hxs, rfl⟩⟩)
        (fun _ _ _ _ _ _ h1 h2 => by
          rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
          · exact e1.trans e2.symm
          · exact False.elim (h2 h1)
          · exact False.elim (h1 h2)
          · exact e1.trans e2.symm) with ⟨f, hff, hfspec⟩
    have hfm : E f (zFuncSet hM a (zTwo hM)) := (mem_zFuncSet hM a (zTwo hM) f).mpr hff
    refine ⟨f, hfm, (hspec f s hfm).mpr ⟨hs, fun x => ?_⟩⟩
    constructor
    · intro hxs
      exact (hfspec x (zOne hM) ((mem_zPow hM a s).mp hs x hxs)).mpr
        ⟨(mem_zTwo hM _).mpr (Or.inr rfl), Or.inl ⟨hxs, rfl⟩⟩
    · intro hfx
      have hxa : E x a := by
        rcases hfx with ⟨p, hp, hop⟩
        rcases hff.1 p hp with ⟨x', _, hx', _, hop'⟩
        exact (zOPair_inj hM ((eq_zOPair hM hop).symm.trans (eq_zOPair hM hop'))).1 ▸ hx'
      rcases ((hfspec x (zOne hM) hxa).mp hfx).2 with ⟨hxs, _⟩ | ⟨_, heq⟩
      · exact hxs
      · exact False.elim (zZero_ne_zOne hM heq.symm)

lemma zSum_self_of_prod_self (hM : IsZFModel E) {x : V}
    (htwo : Embeds E (zTwo hM) x) (hprod : Equinumerous E (zProd hM x x) x) :
    Equinumerous E (zSum hM x x) x :=
  cantor_bernstein hM
    (embeds_trans hM (embeds_of_equinum (zSum_self_equinum_two_prod hM x))
      (embeds_trans hM (zProd_embeds hM htwo (embeds_refl hM x)) (embeds_of_equinum hprod)))
    (embeds_inl hM x x)

lemma zPow_prod_self_of_sum_self (hM : IsZFModel E) {z : V}
    (hz : Equinumerous E (zSum hM z z) z) :
    Equinumerous E (zProd hM (zPow hM z) (zPow hM z)) (zPow hM z) :=
  equinum_trans hM (equinum_symm hM (zPow_zSum hM z z)) (zPow_congr hM hz)

lemma embeds_zTwo_zPow (hM : IsZFModel E) {z z₀ : V} (hz : E z₀ z) :
    Embeds E (zTwo hM) (zPow hM z) := by
  have he : zEmpty hM ≠ z := fun h => mem_zEmpty hM z₀ (h ▸ hz)
  have hP : FODef E (k := 5) (fun e =>
      (e 1 = e 2 ∧ e 0 = e 2) ∨ (e 1 = e 3 ∧ e 0 = e 4)) :=
    fo_or (fo_and (fo_eq 1 2) (fo_eq 0 2)) (fo_and (fo_eq 1 3) (fo_eq 0 4))
  rcases zf_mkFunc hM ![zEmpty hM, zOne hM, z] (zTwo hM) (zPow hM z) hP
      (fun t ht => by
        rcases (mem_zTwo hM t).mp ht with rfl | rfl
        · exact ⟨zEmpty hM, (mem_zPow hM z _).mpr fun w hw => False.elim (mem_zEmpty hM w hw),
            Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨z, (mem_zPow hM z z).mpr fun _ h => h, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ _ _ _ _ h1 h2 => by
        rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨h2, e2⟩
        · exact e1.trans e2.symm
        · exact False.elim (zZero_ne_zOne hM (h1.symm.trans h2))
        · exact False.elim (zZero_ne_zOne hM (h2.symm.trans h1))
        · exact e1.trans e2.symm) with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun t₁ t₂ y ht1 ht2 h1 h2 => ?_⟩
  rcases ((hspec t₁ y ht1).mp h1).2 with ⟨et1, ey1⟩ | ⟨et1, ey1⟩ <;>
  rcases ((hspec t₂ y ht2).mp h2).2 with ⟨et2, ey2⟩ | ⟨et2, ey2⟩
  · exact et1.trans et2.symm
  · exact False.elim (he (ey1.symm.trans ey2))
  · exact False.elim (he (ey2.symm.trans ey1))
  · exact et1.trans et2.symm

end BasicSets

/-! ## Section 3: Ordinals, `ω`, and finite / infinite sets in `ZF` -/

section Ordinals

variable {V : Type u} {E : V → V → Prop}

lemma ord_mem_ord {α β : V} (hα : IsOrdinal E α) (hβ : E β α) : IsOrdinal E β :=
  ⟨hα.2 β hβ, fun γ hγ => hα.2 γ (hα.1 β γ hγ hβ)⟩

lemma ord_empty (hM : IsZFModel E) : IsOrdinal E (zEmpty hM) :=
  ⟨fun _ _ _ hy => False.elim (mem_zEmpty hM _ hy),
   fun _ hx => False.elim (mem_zEmpty hM _ hx)⟩

lemma ord_succ (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) : IsOrdinal E (zSucc hM α) := by
  refine ⟨fun y z hzy hy => ?_, fun x hx => ?_⟩
  · rcases (mem_zSucc hM α y).mp hy with hyα | rfl
    · exact (mem_zSucc hM α z).mpr (Or.inl (hα.1 y z hzy hyα))
    · exact (mem_zSucc hM y z).mpr (Or.inl hzy)
  · rcases (mem_zSucc hM α x).mp hx with hxα | rfl
    · exact hα.2 x hxα
    · exact hα.1

lemma ord_sUnion (hM : IsZFModel E) {s : V} (hs : ∀ α, E α s → IsOrdinal E α) :
    IsOrdinal E (zSUnion hM s) := by
  refine ⟨fun y z hzy hy => ?_, fun x hx => ?_⟩
  · rcases (mem_zSUnion hM s y).mp hy with ⟨α, hyα, hαs⟩
    exact (mem_zSUnion hM s z).mpr ⟨α, (hs α hαs).1 y z hzy hyα, hαs⟩
  · rcases (mem_zSUnion hM s x).mp hx with ⟨α, hxα, hαs⟩
    exact (hs α hαs).2 x hxα

/-- Trichotomy for von Neumann ordinals via Foundation. -/
lemma ord_trichotomy (hM : IsZFModel E) {α β : V}
    (hα : IsOrdinal E α) (hβ : IsOrdinal E β) : E α β ∨ α = β ∨ E β α := by
  have hssub : ∀ γ δ, IsOrdinal E γ → IsOrdinal E δ → IsSubset E γ δ → γ ≠ δ → E γ δ := by
    intro γ δ hγ hδ hsub hne
    rcases zf_sep hM ![γ] δ (fo_not (fo_mem 0 1)) with ⟨d, hd⟩
    have hne' : ∃ y, E y d := Classical.byContradiction fun h =>
      hne (hM.ext γ δ fun z => ⟨hsub z, fun hz =>
        Classical.byContradiction fun hzg => h ⟨z, (hd z).mpr ⟨hz, hzg⟩⟩⟩)
    rcases hM.foundation d hne' with ⟨m, hmd, hmin⟩
    have hmδ : E m δ := ((hd m).mp hmd).1
    have hmsub : IsSubset E m γ := fun z hzm =>
      Classical.byContradiction fun hzg => hmin z hzm ((hd z).mpr ⟨hδ.1 m z hzm hmδ, hzg⟩)
    by_cases hcomp : ∀ x y, E x δ → E y δ → E x y ∨ x = y ∨ E y x
    · have hmeq : m = γ := hM.ext m γ fun z => ⟨hmsub z, fun hzg => by
        rcases hcomp z m (hsub z hzg) hmδ with hzm | rfl | hmz
        · exact hzm
        · exact False.elim (((hd z).mp hmd).2 hzg)
        · exact False.elim (((hd m).mp hmd).2 (hγ.1 z m hmz hzg))⟩
      exact hmeq ▸ hmδ
    · exfalso
      have hF1 : FODef E (k := 2) (fun e =>
          ∃ y, E y (e 1) ∧ ¬ (E (e 0) y ∨ e 0 = y ∨ E y (e 0))) :=
        fo_ex (fo_and (fo_mem 0 2)
          (fo_not (fo_or (fo_mem 1 0) (fo_or (fo_eq 1 0) (fo_mem 0 1)))))
      rcases zf_sep hM ![δ] δ hF1 with ⟨b₁, hb₁⟩
      have hb₁ne : ∃ x, E x b₁ := Classical.byContradiction fun h =>
        hcomp fun x y hx hy => Classical.byContradiction fun hnc =>
          h ⟨x, (hb₁ x).mpr ⟨hx, y, hy, hnc⟩⟩
      rcases hM.foundation b₁ hb₁ne with ⟨x, hxb₁, hxmin⟩
      rcases (hb₁ x).mp hxb₁ with ⟨hxδ, y₀, hy₀δ, hnc₀⟩
      have hF2 : FODef E (k := 2) (fun e => ¬ (E (e 1) (e 0) ∨ e 1 = e 0 ∨ E (e 0) (e 1))) :=
        fo_not (fo_or (fo_mem 1 0) (fo_or (fo_eq 1 0) (fo_mem 0 1)))
      rcases zf_sep hM ![x] δ hF2 with ⟨b₂, hb₂⟩
      rcases hM.foundation b₂ ⟨y₀, (hb₂ y₀).mpr ⟨hy₀δ, hnc₀⟩⟩ with ⟨y, hyb₂, hymin⟩
      rcases (hb₂ y).mp hyb₂ with ⟨hyδ, hncy⟩
      have hxy : x = y := by
        refine hM.ext x y fun z => ⟨fun hzx => ?_, fun hzy => ?_⟩
        · have hzc : E z y ∨ z = y ∨ E y z := Classical.byContradiction fun hncz =>
            hxmin z hzx ((hb₁ z).mpr ⟨hδ.1 x z hzx hxδ, y, hyδ, hncz⟩)
          rcases hzc with hzy | hzy | hyz
          · exact hzy
          · exact False.elim (hncy (Or.inr (Or.inr (hzy ▸ hzx))))
          · exact False.elim (hncy (Or.inr (Or.inr ((hδ.2 x hxδ) z y hyz hzx))))
        · have hzc : E x z ∨ x = z ∨ E z x := Classical.byContradiction fun hncz =>
            hymin z hzy ((hb₂ z).mpr ⟨hδ.1 y z hzy hyδ, hncz⟩)
          rcases hzc with hxz | hxz | hzx
          · exact False.elim (hncy (Or.inl ((hδ.2 y hyδ) z x hxz hzy)))
          · exact False.elim (hncy (Or.inl (hxz.symm ▸ hzy)))
          · exact hzx
      exact hncy (Or.inr (Or.inl hxy))
  rcases zf_sep hM ![β] α (fo_mem 0 1) with ⟨γ, hγ⟩
  have hγord : IsOrdinal E γ :=
    ⟨fun y z hzy hy =>
      (hγ z).mpr ⟨hα.1 y z hzy ((hγ y).mp hy).1, hβ.1 y z hzy ((hγ y).mp hy).2⟩,
     fun x hx => hα.2 x ((hγ x).mp hx).1⟩
  have hγα : IsSubset E γ α := fun z hz => ((hγ z).mp hz).1
  have hγβ : IsSubset E γ β := fun z hz => ((hγ z).mp hz).2
  by_cases heα : γ = α
  · by_cases heβ : γ = β
    · exact Or.inr (Or.inl (heα.symm.trans heβ))
    · exact Or.inl (heα ▸ hssub γ β hγord hβ hγβ heβ)
  · by_cases heβ : γ = β
    · exact Or.inr (Or.inr (heβ ▸ hssub γ α hγord hα hγα heα))
    · exact False.elim (mem_irrefl hM γ
        ((hγ γ).mpr ⟨hssub γ α hγord hα hγα heα, hssub γ β hγord hβ hγβ heβ⟩))

lemma ord_le_iff_subset (hM : IsZFModel E) {α β : V}
    (hα : IsOrdinal E α) (hβ : IsOrdinal E β) :
    IsSubset E α β ↔ E α β ∨ α = β := by
  refine ⟨fun hsub => ?_, fun h => ?_⟩
  · rcases ord_trichotomy hM hα hβ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (mem_irrefl hM β (hsub β h))
  · rcases h with h | rfl
    · exact fun z hz => hβ.1 α z hz h
    · exact fun _ hz => hz

lemma ord_succ_le_of_mem (hM : IsZFModel E) {α β : V}
    (hα : IsOrdinal E α) (hβ : IsOrdinal E β) (h : E α β) :
    E (zSucc hM α) β ∨ zSucc hM α = β := by
  rw [← ord_le_iff_subset hM (ord_succ hM hα) hβ]
  intro z hz
  rcases (mem_zSucc hM α z).mp hz with hza | rfl
  · exact hβ.1 α z hza h
  · exact h

lemma ord_set_min (hM : IsZFModel E) {s : V}
    (hs : ∀ x, E x s → IsOrdinal E x) (hne : ∃ x, E x s) :
    ∃ m, E m s ∧ ∀ x, E x s → m = x ∨ E m x := by
  rcases hM.foundation s hne with ⟨m, hms, hmin⟩
  refine ⟨m, hms, fun x hxs => ?_⟩
  rcases ord_trichotomy hM (hs m hms) (hs x hxs) with hmx | hmx | hxm
  · exact Or.inr hmx
  · exact Or.inl hmx
  · exact False.elim (hmin x hxm hxs)

lemma ord_min_fo (hM : IsZFModel E) {k : ℕ} (env : Fin k → V)
    {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P)
    {α : V} (hα : IsOrdinal E α) (hαP : P (Fin.cons α env)) :
    ∃ m, IsOrdinal E m ∧ P (Fin.cons m env) ∧
      ∀ β, E β m → ¬ P (Fin.cons β env) := by
  rcases zf_sep hM env α hP with ⟨s, hs⟩
  by_cases hne : ∃ x, E x s
  · rcases ord_set_min hM (fun x hx => ord_mem_ord hα ((hs x).mp hx).1) hne with ⟨m, hms, hmin⟩
    rcases (hs m).mp hms with ⟨hmα, hmP⟩
    refine ⟨m, ord_mem_ord hα hmα, hmP, fun β hβm hβP => ?_⟩
    rcases hmin β ((hs β).mpr ⟨hα.1 m β hβm hmα, hβP⟩) with rfl | hmβ
    · exact mem_irrefl hM m hβm
    · exact mem_asymm hM hβm hmβ
  · exact ⟨α, hα, hαP, fun β hβα hβP => hne ⟨β, (hs β).mpr ⟨hβα, hβP⟩⟩⟩

/-- First-order transfinite induction over all ordinals in `(V, E)`. -/
lemma ord_ind_fo (hM : IsZFModel E) {k : ℕ} (env : Fin k → V)
    {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P)
    (hstep : ∀ α, IsOrdinal E α → (∀ β, E β α → P (Fin.cons β env)) → P (Fin.cons α env)) :
    ∀ α, IsOrdinal E α → P (Fin.cons α env) := by
  intro α hα
  by_contra hn
  rcases ord_min_fo hM env (fo_not hP) hα hn with ⟨m, hm, hnm, hmin⟩
  exact hnm (hstep m hm fun β hβm => Classical.byContradiction (hmin β hβm))

lemma ord_zero_mem_of_ne (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α)
    (hne : α ≠ zEmpty hM) : E (zEmpty hM) α := by
  rcases ord_trichotomy hM (ord_empty hM) hα with h | h | h
  · exact h
  · exact False.elim (hne h.symm)
  · exact False.elim (mem_zEmpty hM α h)

lemma not_isLimitOrdinal_zero (hM : IsZFModel E) : ¬ IsLimitOrdinal E (zEmpty hM) :=
  fun ⟨_, ⟨z, hz⟩, _⟩ => mem_zEmpty hM z hz

lemma not_isLimitOrdinal_succ (hM : IsZFModel E) (α : V) :
    ¬ IsLimitOrdinal E (zSucc hM α) := by
  rintro ⟨_, _, hcl⟩
  rcases hcl α ((mem_zSucc hM α α).mpr (Or.inr rfl)) with ⟨s, hs, hsm⟩
  rw [eq_zSucc hM hs] at hsm
  exact mem_irrefl hM (zSucc hM α) hsm

lemma isNatOrd_zero (hM : IsZFModel E) : IsNatOrdinal E (zEmpty hM) :=
  ⟨ord_empty hM, not_isLimitOrdinal_zero hM, fun _ h => False.elim (mem_zEmpty hM _ h)⟩

lemma isNatOrd_succ (hM : IsZFModel E) {n : V} (hn : IsNatOrdinal E n) :
    IsNatOrdinal E (zSucc hM n) :=
  ⟨ord_succ hM hn.1, not_isLimitOrdinal_succ hM n, fun β hβ => by
    rcases (mem_zSucc hM n β).mp hβ with hβn | rfl
    · exact hn.2.2 β hβn
    · exact hn.2.1⟩

lemma isNatOrd_of_mem {n m : V} (hn : IsNatOrdinal E n) (hm : E m n) : IsNatOrdinal E m :=
  ⟨ord_mem_ord hn.1 hm, hn.2.2 m hm, fun β hβ => hn.2.2 β (hn.1.1 m β hβ hm)⟩

lemma natOrd_cases (hM : IsZFModel E) {n : V} (hn : IsNatOrdinal E n) :
    n = zEmpty hM ∨ ∃ k, IsNatOrdinal E k ∧ n = zSucc hM k := by
  by_cases h0 : n = zEmpty hM
  · exact Or.inl h0
  · refine Or.inr ?_
    have hnotlim : ¬ ∀ x, E x n → ∃ s, IsSuccSet E x s ∧ E s n :=
      fun hcl => hn.2.1 ⟨hn.1, ⟨zEmpty hM, ord_zero_mem_of_ne hM hn.1 h0⟩, hcl⟩
    have hex : ∃ k, E k n ∧ ¬ E (zSucc hM k) n := Classical.byContradiction fun h =>
      hnotlim fun x hxn => ⟨zSucc hM x, isSuccSet_zSucc hM x,
        Classical.byContradiction fun hsn => h ⟨x, hxn, hsn⟩⟩
    rcases hex with ⟨k, hkn, hns⟩
    have hk := isNatOrd_of_mem hn hkn
    rcases ord_succ_le_of_mem hM hk.1 hn.1 hkn with hlt | heq
    · exact False.elim (hns hlt)
    · exact ⟨k, hk, heq.symm⟩

lemma isNatOrd_one (hM : IsZFModel E) : IsNatOrdinal E (zOne hM) :=
  isNatOrd_succ hM (isNatOrd_zero hM)

lemma isNatOrd_two (hM : IsZFModel E) : IsNatOrdinal E (zTwo hM) :=
  isNatOrd_succ hM (isNatOrd_one hM)

lemma zSucc_inj (hM : IsZFModel E) {α β : V}
    (h : zSucc hM α = zSucc hM β) : α = β := by
  have h1 : E α (zSucc hM β) := h ▸ (mem_zSucc hM α α).mpr (Or.inr rfl)
  have h2 : E β (zSucc hM α) := h.symm ▸ (mem_zSucc hM β β).mpr (Or.inr rfl)
  rcases (mem_zSucc hM β α).mp h1 with hαβ | heq
  · rcases (mem_zSucc hM α β).mp h2 with hβα | heq'
    · exact False.elim (mem_asymm hM hαβ hβα)
    · exact heq'.symm
  · exact heq

/-- The first infinite ordinal `ω`. -/
lemma exists_zOmega (hM : IsZFModel E) :
    ∃ ω : V, IsLimitOrdinal E ω ∧ ∀ n : V, E n ω ↔ IsNatOrdinal E n := by
  rcases hM.infinity with ⟨w, ⟨e, he, hew⟩, hwsucc⟩
  have he0 : e = zEmpty hM := eq_zEmpty hM he; subst he0
  rcases zf_sep hM ![] w (fo_natOrd 0) with ⟨ω, hω⟩
  have h0ω : E (zEmpty hM) ω := (hω _).mpr ⟨hew, isNatOrd_zero hM⟩
  have hsuccω : ∀ n, E n ω → E (zSucc hM n) ω := by
    intro n hn
    rcases (hω n).mp hn with ⟨hnw, hnnat⟩
    rcases hwsucc n hnw with ⟨s, hs, hsw⟩
    rw [eq_zSucc hM hs] at hsw
    exact (hω _).mpr ⟨hsw, isNatOrd_succ hM hnnat⟩
  have hall : ∀ n, IsNatOrdinal E n → E n ω := by
    intro n hn
    refine ord_ind_fo hM ![ω] (fo_imp (fo_natOrd 0) (fo_mem 0 1))
      (fun α _ ih hαnat => ?_) n hn.1 hn
    rcases natOrd_cases hM hαnat with rfl | ⟨k, hk, rfl⟩
    · exact h0ω
    · exact hsuccω k (ih k ((mem_zSucc hM k k).mpr (Or.inr rfl)) hk)
  have hmem : ∀ n, E n ω ↔ IsNatOrdinal E n :=
    fun n => ⟨fun h => ((hω n).mp h).2, hall n⟩
  have hord : IsOrdinal E ω :=
    ⟨fun y z hzy hy => (hmem z).mpr (isNatOrd_of_mem ((hmem y).mp hy) hzy),
     fun x hx => ((hmem x).mp hx).1.1⟩
  exact ⟨ω, ⟨hord, ⟨zEmpty hM, h0ω⟩,
    fun x hx => ⟨zSucc hM x, isSuccSet_zSucc hM x, hsuccω x hx⟩⟩, hmem⟩

noncomputable def zOmega (hM : IsZFModel E) : V :=
  Classical.choose (exists_zOmega hM)

lemma zOmega_limit (hM : IsZFModel E) : IsLimitOrdinal E (zOmega hM) :=
  (Classical.choose_spec (exists_zOmega hM)).1

lemma zOmega_ord (hM : IsZFModel E) : IsOrdinal E (zOmega hM) :=
  (zOmega_limit hM).1

lemma mem_zOmega (hM : IsZFModel E) (n : V) : E n (zOmega hM) ↔ IsNatOrdinal E n :=
  (Classical.choose_spec (exists_zOmega hM)).2 n

lemma nat_ind_fo (hM : IsZFModel E) {k : ℕ} (env : Fin k → V)
    {P : (Fin (k + 1) → V) → Prop} (hP : FODef E P)
    (h0 : P (Fin.cons (zEmpty hM) env))
    (hsucc : ∀ n, IsNatOrdinal E n → P (Fin.cons n env) → P (Fin.cons (zSucc hM n) env)) :
    ∀ n, IsNatOrdinal E n → P (Fin.cons n env) := by
  intro n hn
  refine ord_ind_fo hM env (fo_imp (fo_natOrd 0) hP) (fun α _ ih hαnat => ?_) n hn.1 hn
  rcases natOrd_cases hM hαnat with rfl | ⟨m, hm, rfl⟩
  · exact h0
  · exact hsucc m hm (ih m ((mem_zSucc hM m m).mpr (Or.inr rfl)) hm)

lemma restrict_inj_succ (hM : IsZFModel E) {a n x₀ s : V}
    (hf : Embeds E a (zSucc hM n)) (hx₀ : E x₀ a)
    (hs : ∀ x, E x s ↔ E x a ∧ x ≠ x₀) : Embeds E s n := by
  rcases hf with ⟨g, hg, hginj⟩
  let y₀ := zEval hg hx₀
  have hy₀ : E y₀ (zSucc hM n) := zEval_mem hg hx₀
  have hgy₀ : App E g x₀ y₀ := zEval_app hg hx₀
  rcases (mem_zSucc hM n y₀).mp hy₀ with hy₀n | hy₀eq
  · have hP : FODef E (k := 5) (fun e =>
        (App E (e 2) (e 1) (e 3) ∧ e 0 = e 4) ∨
        (¬ App E (e 2) (e 1) (e 3) ∧ App E (e 2) (e 1) (e 0))) :=
      fo_or (fo_and (fo_app 2 1 3) (fo_eq 0 4))
        (fo_and (fo_not (fo_app 2 1 3)) (fo_app 2 1 0))
    rcases zf_mkFunc hM ![g, n, y₀] s n hP
        (fun x hxs => by
          rcases (hs x).mp hxs with ⟨hxa, _⟩
          by_cases hgn : App E g x n
          · exact ⟨y₀, hy₀n, Or.inl ⟨hgn, rfl⟩⟩
          · rcases (mem_zSucc hM n (zEval hg hxa)).mp (zEval_mem hg hxa) with hyn | hyeq
            · exact ⟨zEval hg hxa, hyn, Or.inr ⟨hgn, zEval_app hg hxa⟩⟩
            · exact False.elim (hgn (hyeq ▸ zEval_app hg hxa)))
        (fun x hxs y₁ y₂ _ _ h1 h2 => by
          rcases h1 with ⟨ha1, e1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, e2⟩ | ⟨ha2, hb2⟩
          · exact e1.trans e2.symm
          · exact False.elim (ha2 ha1)
          · exact False.elim (ha1 ha2)
          · exact (hg.2 x ((hs x).mp hxs).1).2 y₁ y₂ hb1 hb2) with ⟨h, hh, hspec⟩
    refine ⟨h, hh, fun x₁ x₂ y hx1 hx2 h1 h2 => ?_⟩
    rcases (hs x₁).mp hx1 with ⟨hxa1, hne1⟩
    rcases (hs x₂).mp hx2 with ⟨hxa2, hne2⟩
    rcases ((hspec x₁ y hx1).mp h1).2 with ⟨ha1, e1⟩ | ⟨_, hb1⟩ <;>
    rcases ((hspec x₂ y hx2).mp h2).2 with ⟨ha2, e2⟩ | ⟨_, hb2⟩
    · exact hginj x₁ x₂ n hxa1 hxa2 ha1 ha2
    · change y = y₀ at e1
      exact False.elim (hne2 (hginj x₂ x₀ y₀ hxa2 hx₀ (e1 ▸ hb2) hgy₀))
    · change y = y₀ at e2
      exact False.elim (hne1 (hginj x₁ x₀ y₀ hxa1 hx₀ (e2 ▸ hb1) hgy₀))
    · exact hginj x₁ x₂ y hxa1 hxa2 hb1 hb2
  · have hgx0n : App E g x₀ n := hy₀eq ▸ hgy₀
    rcases zf_mkFunc hM ![g] s n (fo_app 2 1 0)
        (fun x hxs => by
          rcases (hs x).mp hxs with ⟨hxa, hne⟩
          rcases (mem_zSucc hM n (zEval hg hxa)).mp (zEval_mem hg hxa) with hyn | heq
          · exact ⟨zEval hg hxa, hyn, zEval_app hg hxa⟩
          · exact False.elim (hne (hginj x x₀ n hxa hx₀ (heq ▸ zEval_app hg hxa) hgx0n)))
        (fun x hxs y₁ y₂ _ _ h1 h2 => (hg.2 x ((hs x).mp hxs).1).2 y₁ y₂ h1 h2)
      with ⟨h, hh, hspec⟩
    refine ⟨h, hh, fun x₁ x₂ y hx1 hx2 h1 h2 =>
      hginj x₁ x₂ y ((hs x₁).mp hx1).1 ((hs x₂).mp hx2).1
        ((hspec x₁ y hx1).mp h1).2 ((hspec x₂ y hx2).mp h2).2⟩

lemma not_embeds_succ_self (hM : IsZFModel E) {n : V} (hn : IsNatOrdinal E n) :
    ¬ Embeds E (zSucc hM n) n := by
  have hP : FODef E (k := 1) (fun e => ∀ s, IsSuccSet E (e 0) s → ¬ Embeds E s (e 0)) :=
    fo_all (fo_imp (fo_succSet 1 0) (fo_not (fo_embeds 0 1)))
  refine nat_ind_fo hM ![] hP ?_ ?_ n hn (zSucc hM n) (isSuccSet_zSucc hM n)
  · intro s hs ⟨f, hf, _⟩
    exact mem_zEmpty hM _ (zEval_mem hf ((hs (zEmpty hM)).mpr (Or.inr rfl)))
  · intro k _ ih s hs hemb
    rw [eq_zSucc hM hs] at hemb
    let sk := zSucc hM k
    have hsk_mem : E sk (zSucc hM sk) := (mem_zSucc hM sk sk).mpr (Or.inr rfl)
    have hsk_iff : ∀ x, E x sk ↔ E x (zSucc hM sk) ∧ x ≠ sk := fun x => by
      rw [mem_zSucc hM sk x]
      exact ⟨fun h => ⟨Or.inl h, fun heq => mem_irrefl hM sk (heq ▸ h)⟩,
        fun ⟨h, hne⟩ => h.elim id fun heq => False.elim (hne heq)⟩
    exact ih sk (isSuccSet_zSucc hM k) (restrict_inj_succ hM hemb hsk_mem hsk_iff)

lemma isInfinite_zOmega (hM : IsZFModel E) : IsInfiniteSet E (zOmega hM) := by
  rintro ⟨n, hn, heq⟩
  have hsub : IsSubset E (zSucc hM n) (zOmega hM) := fun z hz =>
    (mem_zOmega hM z).mpr (isNatOrd_of_mem (isNatOrd_succ hM hn) hz)
  exact not_embeds_succ_self hM hn
    (embeds_trans hM (isInj_of_subset hM hsub) (embeds_of_equinum heq))

lemma isFinite_of_embeds_nat (hM : IsZFModel E) {n : V} (hn : IsNatOrdinal E n) :
    ∀ a, Embeds E a n → IsFiniteSet E a := by
  have hP : FODef E (k := 2) (fun e =>
      ∀ s, IsSubset E s (e 0) → ∃ m, E m (e 1) ∧ Equinumerous E s m) :=
    fo_all (fo_imp (fo_subset 0 1) (fo_ex (fo_and (fo_mem 0 3) (fo_equinum 1 0))))
  have hsub_fin : ∀ s, IsSubset E s n → ∃ m, E m (zOmega hM) ∧ Equinumerous E s m := by
    refine nat_ind_fo hM ![zOmega hM] hP ?_ ?_ n hn
    · intro s hs
      have hse : s = zEmpty hM := eq_zEmpty hM fun z hz => mem_zEmpty hM z (hs z hz)
      exact ⟨zEmpty hM, (mem_zOmega hM _).mpr (isNatOrd_zero hM),
        hse ▸ equinum_refl hM (zEmpty hM)⟩
    · intro k _ ih s hs
      by_cases hks : E k s
      · rcases zf_sep hM ![k] s (fo_not (fo_eq 0 1)) with ⟨s', hs'⟩
        have hs'sub : IsSubset E s' k := fun z hz => by
          rcases (hs' z).mp hz with ⟨hzs, hne⟩
          exact ((mem_zSucc hM k z).mp (hs z hzs)).elim id fun he => False.elim (hne he)
        rcases ih s' hs'sub with ⟨m, hmω, ⟨f, ⟨hf, hfinj⟩, hfsurj⟩⟩
        have hmnat := (mem_zOmega hM m).mp hmω
        have hExt : FODef E (k := 5) (fun e =>
            (e 1 = e 3 ∧ e 0 = e 4) ∨ (e 1 ≠ e 3 ∧ App E (e 2) (e 1) (e 0))) :=
          fo_or (fo_and (fo_eq 1 3) (fo_eq 0 4))
            (fo_and (fo_not (fo_eq 1 3)) (fo_app 2 1 0))
        rcases zf_mkFunc hM ![f, k, m] s (zSucc hM m) hExt
            (fun z hzs => by
              by_cases hzk : z = k
              · exact ⟨m, (mem_zSucc hM m m).mpr (Or.inr rfl), Or.inl ⟨hzk, rfl⟩⟩
              · have hzs' : E z s' := (hs' z).mpr ⟨hzs, hzk⟩
                exact ⟨zEval hf hzs', (mem_zSucc hM m _).mpr (Or.inl (zEval_mem hf hzs')),
                  Or.inr ⟨hzk, zEval_app hf hzs'⟩⟩)
            (fun z hzs y₁ y₂ _ _ h1 h2 => by
              rcases h1 with ⟨ez1, ey1⟩ | ⟨nz1, a1⟩ <;> rcases h2 with ⟨ez2, ey2⟩ | ⟨nz2, a2⟩
              · exact ey1.trans ey2.symm
              · exact False.elim (nz2 ez1)
              · exact False.elim (nz1 ez2)
              · exact (hf.2 z ((hs' z).mpr ⟨hzs, nz1⟩)).2 y₁ y₂ a1 a2)
          with ⟨g, hg, hspec⟩
        refine ⟨zSucc hM m, (mem_zOmega hM _).mpr (isNatOrd_succ hM hmnat), g,
          ⟨hg, fun z₁ z₂ y hz1 hz2 h1 h2 => ?_⟩, fun y hy => ?_⟩
        · rcases ((hspec z₁ y hz1).mp h1).2 with ⟨ez1, ey1⟩ | ⟨nz1, a1⟩ <;>
          rcases ((hspec z₂ y hz2).mp h2).2 with ⟨ez2, ey2⟩ | ⟨nz2, a2⟩
          · exact ez1.trans ez2.symm
          · have hzs2 : E z₂ s' := (hs' z₂).mpr ⟨hz2, nz2⟩
            have ey := app_eq_zEval hf hzs2 a2; change y = _ at ey
            have hym : E y m := ey ▸ zEval_mem hf hzs2
            change y = m at ey1
            exact False.elim (mem_irrefl hM m (ey1 ▸ hym))
          · have hzs1 : E z₁ s' := (hs' z₁).mpr ⟨hz1, nz1⟩
            have ey := app_eq_zEval hf hzs1 a1; change y = _ at ey
            have hym : E y m := ey ▸ zEval_mem hf hzs1
            change y = m at ey2
            exact False.elim (mem_irrefl hM m (ey2 ▸ hym))
          · exact hfinj z₁ z₂ y ((hs' z₁).mpr ⟨hz1, nz1⟩) ((hs' z₂).mpr ⟨hz2, nz2⟩) a1 a2
        · rcases (mem_zSucc hM m y).mp hy with hym | rfl
          · rcases hfsurj y hym with ⟨z, hzs', hfz⟩
            rcases (hs' z).mp hzs' with ⟨hzs, hnz⟩
            exact ⟨z, hzs, (hspec z y hzs).mpr ⟨hy, Or.inr ⟨hnz, hfz⟩⟩⟩
          · exact ⟨k, hks, (hspec k y hks).mpr ⟨hy, Or.inl ⟨rfl, rfl⟩⟩⟩
      · refine ih s fun z hzs =>
          ((mem_zSucc hM k z).mp (hs z hzs)).elim id fun he => False.elim (hks (he ▸ hzs))
  intro a ⟨f, hf, hfinj⟩
  rcases zf_sep hM ![a, f] n (fo_ex (fo_and (fo_mem 0 2) (fo_app 3 0 1))) with ⟨im, him⟩
  rcases hsub_fin im (fun y hy => ((him y).mp hy).1) with ⟨m, hmω, himeq⟩
  have ha_im : Equinumerous E a im := by
    rcases zf_mkFunc hM ![f] a im (fo_app 2 1 0)
        (fun x hxa => ⟨zEval hf hxa,
          (him _).mpr ⟨zEval_mem hf hxa, x, hxa, zEval_app hf hxa⟩, zEval_app hf hxa⟩)
        (fun x hxa y₁ y₂ _ _ h1 h2 => (hf.2 x hxa).2 y₁ y₂ h1 h2) with ⟨g, hg, hspec⟩
    refine ⟨g, ⟨hg, fun x₁ x₂ y hx1 hx2 h1 h2 =>
        hfinj x₁ x₂ y hx1 hx2 ((hspec x₁ y hx1).mp h1).2 ((hspec x₂ y hx2).mp h2).2⟩,
      fun y hy => ?_⟩
    rcases ((him y).mp hy).2 with ⟨x, hxa, hfxy⟩
    exact ⟨x, hxa, (hspec x y hxa).mpr ⟨hy, hfxy⟩⟩
  exact ⟨m, (mem_zOmega hM m).mp hmω, equinum_trans hM ha_im himeq⟩

lemma isFinite_of_embeds (hM : IsZFModel E) {a b : V}
    (hab : Embeds E a b) (hb : IsFiniteSet E b) : IsFiniteSet E a := by
  rcases hb with ⟨n, hn, hbn⟩
  exact isFinite_of_embeds_nat hM hn a (embeds_trans hM hab (embeds_of_equinum hbn))

lemma isInfinite_of_embeds (hM : IsZFModel E) {a b : V}
    (ha : IsInfiniteSet E a) (hab : Embeds E a b) : IsInfiniteSet E b :=
  fun hb => ha (isFinite_of_embeds hM hab hb)

lemma isInfinite_of_omega_embeds (hM : IsZFModel E) {a : V}
    (h : Embeds E (zOmega hM) a) : IsInfiniteSet E a :=
  isInfinite_of_embeds hM (isInfinite_zOmega hM) h

lemma omega_subset_of_infinite_ord (hM : IsZFModel E) {α : V}
    (hα : IsOrdinal E α) (hinf : IsInfiniteSet E α) : IsSubset E (zOmega hM) α := by
  rcases ord_trichotomy hM hα (zOmega_ord hM) with hlt | rfl | hgt
  · exact False.elim (hinf ⟨α, (mem_zOmega hM α).mp hlt, equinum_refl hM α⟩)
  · exact fun _ h => h
  · exact fun z hz => hα.1 (zOmega hM) z hz hgt

lemma omega_embeds_of_infinite_ord (hM : IsZFModel E) {α : V}
    (hα : IsOrdinal E α) (hinf : IsInfiniteSet E α) : Embeds E (zOmega hM) α :=
  isInj_of_subset hM (omega_subset_of_infinite_ord hM hα hinf)

lemma embeds_zTwo_of_omega (hM : IsZFModel E) {a : V}
    (ha : Embeds E (zOmega hM) a) : Embeds E (zTwo hM) a :=
  embeds_trans hM
    (isInj_of_subset hM fun z hz =>
      (mem_zOmega hM z).mpr (isNatOrd_of_mem (isNatOrd_two hM) hz))
    ha

lemma isFinite_zSum (hM : IsZFModel E) {a b : V}
    (ha : IsFiniteSet E a) (hb : IsFiniteSet E b) : IsFiniteSet E (zSum hM a b) := by
  rcases ha with ⟨m, hm, ham⟩
  rcases hb with ⟨n, hn, hbn⟩
  suffices hmn : ∀ k, IsNatOrdinal E k → IsFiniteSet E (zSum hM m k) from
    isFinite_of_embeds hM (embeds_of_equinum (zSum_congr hM ham hbn)) (hmn n hn)
  have hP : FODef E (k := 5) (fun e =>
      ∃ s l, (∀ z, E z s ↔
          (∃ x, E x (e 1) ∧ IsOrderedPair E (e 3) x z) ∨
          (∃ y, E y (e 0) ∧ IsOrderedPair E (e 4) y z)) ∧
        E l (e 2) ∧ Equinumerous E s l) :=
    fo_ex (fo_ex (fo_and
      (fo_all (fo_iff (fo_mem 0 2) (fo_or
        (fo_ex (fo_and (fo_mem 0 5) (fo_orderedPair 7 0 1)))
        (fo_ex (fo_and (fo_mem 0 4) (fo_orderedPair 8 0 1))))))
      (fo_and (fo_mem 0 4) (fo_equinum 1 0))))
  have hsum_eq : ∀ k s,
      (∀ z, E z s ↔
        (∃ x, E x m ∧ IsOrderedPair E (zEmpty hM) x z) ∨
        (∃ y, E y k ∧ IsOrderedPair E (zOne hM) y z)) ↔ s = zSum hM m k := by
    intro k s
    refine ⟨fun hs => hM.ext s (zSum hM m k) fun z => (hs z).trans ?_, fun hs => ?_⟩
    · rw [mem_zSum hM]
      exact or_congr
        (exists_congr fun x => and_congr_right fun _ =>
          ⟨eq_zOPair hM, fun h => h ▸ isOrderedPair_zOPair hM _ _⟩)
        (exists_congr fun y => and_congr_right fun _ =>
          ⟨eq_zOPair hM, fun h => h ▸ isOrderedPair_zOPair hM _ _⟩)
    · subst hs; intro z; rw [mem_zSum hM]
      exact or_congr
        (exists_congr fun x => and_congr_right fun _ =>
          ⟨fun h => h ▸ isOrderedPair_zOPair hM _ _, eq_zOPair hM⟩)
        (exists_congr fun y => and_congr_right fun _ =>
          ⟨fun h => h ▸ isOrderedPair_zOPair hM _ _, eq_zOPair hM⟩)
  intro k hk
  have hres := nat_ind_fo hM ![m, zOmega hM, zEmpty hM, zOne hM] hP
    (by
      refine ⟨zSum hM m (zEmpty hM), m, (hsum_eq (zEmpty hM) _).mpr rfl,
        (mem_zOmega hM m).mpr hm, equinum_symm hM ?_⟩
      rcases zf_mkFunc hM ![zEmpty hM] m (zSum hM m (zEmpty hM)) (fo_orderedPair 2 1 0)
          (fun x hx => ⟨zInl hM x, inl_mem_zSum hM hx, isOrderedPair_zOPair hM _ _⟩)
          (fun _ _ _ _ _ _ h1 h2 => (eq_zOPair hM h1).trans (eq_zOPair hM h2).symm)
        with ⟨f, hf, hspec⟩
      refine ⟨f, ⟨hf, fun x₁ x₂ z hx1 hx2 h1 h2 =>
          zInl_inj hM ((eq_zOPair hM ((hspec x₁ z hx1).mp h1).2).symm.trans
            (eq_zOPair hM ((hspec x₂ z hx2).mp h2).2))⟩, fun z hz => ?_⟩
      rcases (mem_zSum hM m (zEmpty hM) z).mp hz with ⟨x, hx, rfl⟩ | ⟨y, hy, _⟩
      · exact ⟨x, hx, (hspec x _ hx).mpr ⟨hz, isOrderedPair_zOPair hM _ _⟩⟩
      · exact False.elim (mem_zEmpty hM y hy))
    (fun j _ ih => by
      rcases ih with ⟨s, l, hs, hlω, ⟨f, ⟨hf, hfinj⟩, hfsurj⟩⟩
      have hseq : s = zSum hM m j := (hsum_eq j s).mp hs; subst hseq
      have hlnat := (mem_zOmega hM l).mp hlω
      let t := zSum hM m (zSucc hM j)
      let top := zInr hM j
      have hExt : FODef E (k := 5) (fun e =>
          (e 1 = e 3 ∧ e 0 = e 4) ∨ (e 1 ≠ e 3 ∧ App E (e 2) (e 1) (e 0))) :=
        fo_or (fo_and (fo_eq 1 3) (fo_eq 0 4))
          (fo_and (fo_not (fo_eq 1 3)) (fo_app 2 1 0))
      have hmem_s : ∀ z, E z t → z ≠ top → E z (zSum hM m j) := by
        intro z hzt hne
        rcases (mem_zSum hM m (zSucc hM j) z).mp hzt with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact inl_mem_zSum hM hx
        · rcases (mem_zSucc hM j y).mp hy with hyj | rfl
          · exact inr_mem_zSum hM hyj
          · exact False.elim (hne rfl)
      rcases zf_mkFunc hM ![f, top, l] t (zSucc hM l) hExt
          (fun z hzt => by
            by_cases hzt' : z = top
            · exact ⟨l, (mem_zSucc hM l l).mpr (Or.inr rfl), Or.inl ⟨hzt', rfl⟩⟩
            · have hzs := hmem_s z hzt hzt'
              exact ⟨zEval hf hzs, (mem_zSucc hM l _).mpr (Or.inl (zEval_mem hf hzs)),
                Or.inr ⟨hzt', zEval_app hf hzs⟩⟩)
          (fun z hzt y₁ y₂ _ _ h1 h2 => by
            rcases h1 with ⟨ez1, ey1⟩ | ⟨nz1, a1⟩ <;> rcases h2 with ⟨ez2, ey2⟩ | ⟨nz2, a2⟩
            · exact ey1.trans ey2.symm
            · exact False.elim (nz2 ez1)
            · exact False.elim (nz1 ez2)
            · exact (hf.2 z (hmem_s z hzt nz1)).2 y₁ y₂ a1 a2) with ⟨g, hg, hspec⟩
      refine ⟨t, zSucc hM l, (hsum_eq (zSucc hM j) t).mpr rfl,
        (mem_zOmega hM _).mpr (isNatOrd_succ hM hlnat), g,
        ⟨hg, fun z₁ z₂ y hz1 hz2 h1 h2 => ?_⟩, fun y hy => ?_⟩
      · rcases ((hspec z₁ y hz1).mp h1).2 with ⟨ez1, ey1⟩ | ⟨nz1, a1⟩ <;>
        rcases ((hspec z₂ y hz2).mp h2).2 with ⟨ez2, ey2⟩ | ⟨nz2, a2⟩
        · exact ez1.trans ez2.symm
        · have hzs2 := hmem_s z₂ hz2 nz2
          have ey := app_eq_zEval hf hzs2 a2; change y = _ at ey
          have hyl : E y l := ey ▸ zEval_mem hf hzs2
          change y = l at ey1
          exact False.elim (mem_irrefl hM l (ey1 ▸ hyl))
        · have hzs1 := hmem_s z₁ hz1 nz1
          have ey := app_eq_zEval hf hzs1 a1; change y = _ at ey
          have hyl : E y l := ey ▸ zEval_mem hf hzs1
          change y = l at ey2
          exact False.elim (mem_irrefl hM l (ey2 ▸ hyl))
        · exact hfinj z₁ z₂ y (hmem_s z₁ hz1 nz1) (hmem_s z₂ hz2 nz2) a1 a2
      · rcases (mem_zSucc hM l y).mp hy with hyl | rfl
        · rcases hfsurj y hyl with ⟨z, hzs, hfz⟩
          have ⟨hzt, hnz⟩ : E z t ∧ z ≠ top := by
            rcases (mem_zSum hM m j z).mp hzs with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
            · exact ⟨inl_mem_zSum hM hx, zInl_ne_zInr hM x j⟩
            · exact ⟨inr_mem_zSum hM ((mem_zSucc hM j w).mpr (Or.inl hw)),
                fun heq => mem_irrefl hM j (zInr_inj hM heq ▸ hw)⟩
          exact ⟨z, hzt, (hspec z y hzt).mpr ⟨hy, Or.inr ⟨hnz, hfz⟩⟩⟩
        · have htop : E top t := inr_mem_zSum hM ((mem_zSucc hM j j).mpr (Or.inr rfl))
          exact ⟨top, htop, (hspec top y htop).mpr ⟨hy, Or.inl ⟨rfl, rfl⟩⟩⟩)
    k hk
  rcases hres with ⟨s, l, hs, hlω, heq⟩
  exact ⟨l, (mem_zOmega hM l).mp hlω, (hsum_eq k s).mp hs ▸ heq⟩

lemma embeds_zSucc_zSum_zOne (hM : IsZFModel E) (m : V) :
    Embeds E (zSucc hM m) (zSum hM m (zOne hM)) := by
  have hSF : FODef E (k := 5) (fun e =>
      (E (e 1) (e 2) ∧ IsOrderedPair E (e 3) (e 1) (e 0)) ∨
      (e 1 = e 2 ∧ IsOrderedPair E (e 4) (e 3) (e 0))) :=
    fo_or (fo_and (fo_mem 1 2) (fo_orderedPair 3 1 0))
      (fo_and (fo_eq 1 2) (fo_orderedPair 4 3 0))
  rcases zf_mkFunc hM ![m, zEmpty hM, zOne hM] (zSucc hM m) (zSum hM m (zOne hM)) hSF
      (fun z hz => by
        rcases (mem_zSucc hM m z).mp hz with hzm | rfl
        · exact ⟨zInl hM z, inl_mem_zSum hM hzm, Or.inl ⟨hzm, isOrderedPair_zOPair hM _ _⟩⟩
        · exact ⟨zInr hM (zEmpty hM), inr_mem_zSum hM ((mem_zOne hM _).mpr rfl),
            Or.inr ⟨rfl, isOrderedPair_zOPair hM _ _⟩⟩)
      (fun z _ _ _ _ _ h1 h2 => by
        rcases h1 with ⟨hm1, hp1⟩ | ⟨he1, hp1⟩ <;> rcases h2 with ⟨hm2, hp2⟩ | ⟨he2, hp2⟩
        · exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm
        · have he2' : z = m := he2; exact False.elim (mem_irrefl hM m (he2' ▸ hm1))
        · have he1' : z = m := he1; exact False.elim (mem_irrefl hM m (he1' ▸ hm2))
        · exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm) with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun z₁ z₂ w hz1 hz2 h1 h2 => ?_⟩
  rcases ((hspec z₁ w hz1).mp h1).2 with ⟨_, hp1⟩ | ⟨he1, hp1⟩ <;>
  rcases ((hspec z₂ w hz2).mp h2).2 with ⟨_, hp2⟩ | ⟨he2, hp2⟩
  · exact zInl_inj hM ((eq_zOPair hM hp1).symm.trans (eq_zOPair hM hp2))
  · exact False.elim (zInl_ne_zInr hM z₁ (zEmpty hM)
      ((eq_zOPair hM hp1).symm.trans (eq_zOPair hM hp2)))
  · exact False.elim (zInl_ne_zInr hM z₂ (zEmpty hM)
      ((eq_zOPair hM hp2).symm.trans (eq_zOPair hM hp1)))
  · exact he1.trans he2.symm

lemma isFinite_nat_prod (hM : IsZFModel E) {m n : V}
    (hm : IsNatOrdinal E m) (hn : IsNatOrdinal E n) : IsFiniteSet E (zProd hM m n) := by
  have hP : FODef E (k := 3) (fun e =>
      ∃ p l, (∀ z, E z p ↔ ∃ x y, E x (e 1) ∧ E y (e 0) ∧ IsOrderedPair E x y z) ∧
        E l (e 2) ∧ Equinumerous E p l) :=
    fo_ex (fo_ex (fo_and
      (fo_all (fo_iff (fo_mem 0 2)
        (fo_ex (fo_ex (fo_and (fo_mem 1 6) (fo_and (fo_mem 0 5) (fo_orderedPair 1 0 2)))))))
      (fo_and (fo_mem 0 4) (fo_equinum 1 0))))
  have hprod_iff : ∀ k p,
      (∀ z, E z p ↔ ∃ x y, E x m ∧ E y k ∧ IsOrderedPair E x y z) ↔ p = zProd hM m k := by
    intro k p
    refine ⟨fun hp => hM.ext p (zProd hM m k) fun z => (hp z).trans ?_, fun hp => ?_⟩
    · rw [mem_zProd hM]
      exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
        and_congr_right fun _ => ⟨eq_zOPair hM, fun h => h ▸ isOrderedPair_zOPair hM x y⟩
    · subst hp; intro z; rw [mem_zProd hM]
      exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ =>
        and_congr_right fun _ => ⟨fun h => h ▸ isOrderedPair_zOPair hM x y, eq_zOPair hM⟩
  have hres := nat_ind_fo hM ![m, zOmega hM] hP
    (by
      have he : zProd hM m (zEmpty hM) = zEmpty hM := eq_zEmpty hM fun z hz => by
        rcases (mem_zProd hM m (zEmpty hM) z).mp hz with ⟨_, y, _, hy, _⟩
        exact mem_zEmpty hM y hy
      exact ⟨zProd hM m (zEmpty hM), zEmpty hM, (hprod_iff _ _).mpr rfl,
        (mem_zOmega hM _).mpr (isNatOrd_zero hM), he.symm ▸ equinum_refl hM (zEmpty hM)⟩)
    (fun k _ ih => by
      rcases ih with ⟨p, l, hp, hlω, hpeq⟩
      have hpe : p = zProd hM m k := (hprod_iff k p).mp hp; subst hpe
      have hfin_sum : IsFiniteSet E (zSum hM (zProd hM m k) m) :=
        isFinite_zSum hM ⟨l, (mem_zOmega hM l).mp hlω, hpeq⟩ ⟨m, hm, equinum_refl hM m⟩
      have hemb : Embeds E (zProd hM m (zSucc hM k)) (zSum hM (zProd hM m k) m) :=
        embeds_trans hM
          (embeds_trans hM
            (zProd_embeds hM (embeds_refl hM m) (embeds_zSucc_zSum_zOne hM k))
            (by
              -- Swap factors, distribute `(k ⊔ 1) × m`, and inject `1 × m ↪ m`.
              have hF : FODef E (k := 5) (fun e =>
                  (∃ x y q, IsOrderedPair E (e 3) y q ∧ IsOrderedPair E x q (e 1) ∧
                    ∃ r, IsOrderedPair E x y r ∧ IsOrderedPair E (e 3) r (e 0)) ∨
                  (∃ x q, IsOrderedPair E (e 4) (e 3) q ∧ IsOrderedPair E x q (e 1) ∧
                    IsOrderedPair E (e 4) x (e 0))) :=
                fo_or
                  (fo_ex (fo_ex (fo_ex (fo_and (fo_orderedPair 6 1 0)
                    (fo_and (fo_orderedPair 2 0 4)
                      (fo_ex (fo_and (fo_orderedPair 3 2 0) (fo_orderedPair 7 0 4))))))))
                  (fo_ex (fo_ex (fo_and (fo_orderedPair 6 5 0)
                    (fo_and (fo_orderedPair 1 0 3) (fo_orderedPair 6 1 2)))))
              rcases zf_mkFunc hM ![k, zEmpty hM, zOne hM]
                  (zProd hM m (zSum hM k (zOne hM))) (zSum hM (zProd hM m k) m) hF
                  (fun z hz => by
                    rcases (mem_zProd hM m _ z).mp hz with ⟨x, q, hx, hq, rfl⟩
                    rcases (mem_zSum hM k (zOne hM) q).mp hq with ⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩
                    · exact ⟨zInl hM (zOPair hM x y),
                        inl_mem_zSum hM ((opair_mem_zProd hM).mpr ⟨hx, hy⟩),
                        Or.inl ⟨x, y, _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
                          _, isOrderedPair_zOPair hM x y, isOrderedPair_zOPair hM _ _⟩⟩
                    · rw [(mem_zOne hM w).mp hw]
                      exact ⟨zInr hM x, inr_mem_zSum hM hx,
                        Or.inr ⟨x, _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
                          isOrderedPair_zOPair hM _ _⟩⟩)
                  (fun _ _ _ _ _ _ h1 h2 => by
                    rcases h1 with
                      ⟨x₁, y₁, q₁, hq1, hz1, r₁, hr1, hw1⟩ | ⟨x₁, q₁, hq1, hz1, hw1⟩ <;>
                    rcases h2 with ⟨x₂, y₂, q₂, hq2, hz2, r₂, hr2, hw2⟩ | ⟨x₂, q₂, hq2, hz2, hw2⟩
                    · rcases zOPair_inj hM ((eq_zOPair hM hz1).symm.trans (eq_zOPair hM hz2)) with
                        ⟨ex, eq'⟩
                      have ey := zInl_inj hM
                        ((eq_zOPair hM hq1).symm.trans (eq'.trans (eq_zOPair hM hq2)))
                      subst ex; subst ey
                      have er := (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm; subst er
                      exact (eq_zOPair hM hw1).trans (eq_zOPair hM hw2).symm
                    · have eq' := (zOPair_inj hM
                        ((eq_zOPair hM hz1).symm.trans (eq_zOPair hM hz2))).2
                      exact False.elim (zInl_ne_zInr hM y₁ (zEmpty hM)
                        ((eq_zOPair hM hq1).symm.trans (eq'.trans (eq_zOPair hM hq2))))
                    · have eq' := (zOPair_inj hM
                        ((eq_zOPair hM hz1).symm.trans (eq_zOPair hM hz2))).2
                      exact False.elim (zInl_ne_zInr hM y₂ (zEmpty hM)
                        ((eq_zOPair hM hq2).symm.trans (eq'.symm.trans (eq_zOPair hM hq1))))
                    · have ex := (zOPair_inj hM
                        ((eq_zOPair hM hz1).symm.trans (eq_zOPair hM hz2))).1
                      subst ex
                      exact (eq_zOPair hM hw1).trans (eq_zOPair hM hw2).symm)
                with ⟨f, hf, hspec⟩
              refine ⟨f, hf, fun z₁ z₂ w hz1 hz2 h1 h2 => ?_⟩
              rcases ((hspec z₁ w hz1).mp h1).2 with
                ⟨x₁, y₁, q₁, hq1, hp1, r₁, hr1, hw1⟩ | ⟨x₁, q₁, hq1, hp1, hw1⟩ <;>
              rcases ((hspec z₂ w hz2).mp h2).2 with
                ⟨x₂, y₂, q₂, hq2, hp2, r₂, hr2, hw2⟩ | ⟨x₂, q₂, hq2, hp2, hw2⟩
              · have er := zInl_inj hM ((eq_zOPair hM hw1).symm.trans (eq_zOPair hM hw2))
                rcases zOPair_inj hM
                  ((eq_zOPair hM hr1).symm.trans (er.trans (eq_zOPair hM hr2))) with ⟨rfl, rfl⟩
                have eq' := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eq'
                exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm
              · exact False.elim (zInl_ne_zInr hM r₁ x₂
                  ((eq_zOPair hM hw1).symm.trans (eq_zOPair hM hw2)))
              · exact False.elim (zInl_ne_zInr hM r₂ x₁
                  ((eq_zOPair hM hw2).symm.trans (eq_zOPair hM hw1)))
              · have ex := zInr_inj hM ((eq_zOPair hM hw1).symm.trans (eq_zOPair hM hw2))
                subst ex
                have eq' := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eq'
                exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm))
          (embeds_refl hM _)
      rcases isFinite_of_embeds hM hemb hfin_sum with ⟨l', hl'nat, hleq⟩
      exact ⟨zProd hM m (zSucc hM k), l', (hprod_iff _ _).mpr rfl,
        (mem_zOmega hM l').mpr hl'nat, hleq⟩)
    n hn
  rcases hres with ⟨p, l, hp, hlω, hpeq⟩
  exact ⟨l, (mem_zOmega hM l).mp hlω, (hprod_iff n p).mp hp ▸ hpeq⟩

/-- Dedekind-infinite absorption `a ⊔ 1 ≈ a` and `a ⊔ b ≤ a × b`. -/
lemma zSum_zOne_equinum (hM : IsZFModel E) {a : V} (ha : Embeds E (zOmega hM) a) :
    Equinumerous E (zSum hM a (zOne hM)) a := by
  refine cantor_bernstein hM ?_ (embeds_inl hM a (zOne hM))
  rcases ha with ⟨i, hi, hiinj⟩
  have hQ : FODef E (k := 6) (fun e =>
      (∃ z, IsOrderedPair E (e 5) z (e 1) ∧ App E (e 2) (e 4) (e 0)) ∨
      (∃ n s x, E n (e 3) ∧ App E (e 2) n x ∧ IsOrderedPair E (e 4) x (e 1) ∧
        IsSuccSet E n s ∧ App E (e 2) s (e 0)) ∨
      (∃ x, (¬ ∃ n, E n (e 3) ∧ App E (e 2) n x) ∧
        IsOrderedPair E (e 4) x (e 1) ∧ e 0 = x)) :=
    fo_or
      (fo_ex (fo_and (fo_orderedPair 6 0 2) (fo_app 3 5 1)))
      (fo_or
        (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 6) (fo_and (fo_app 5 2 0)
          (fo_and (fo_orderedPair 7 0 4) (fo_and (fo_succSet 2 1) (fo_app 5 1 3))))))))
        (fo_ex (fo_and (fo_not (fo_ex (fo_and (fo_mem 0 5) (fo_app 4 0 1))))
          (fo_and (fo_orderedPair 5 0 2) (fo_eq 1 0)))))
  have h0ω : E (zEmpty hM) (zOmega hM) := (mem_zOmega hM _).mpr (isNatOrd_zero hM)
  have hsω : ∀ n, E n (zOmega hM) → E (zSucc hM n) (zOmega hM) :=
    fun n hn => (mem_zOmega hM _).mpr (isNatOrd_succ hM ((mem_zOmega hM n).mp hn))
  rcases zf_mkFunc hM ![i, zOmega hM, zEmpty hM, zOne hM] (zSum hM a (zOne hM)) a hQ
      (fun u hu => by
        rcases (mem_zSum hM a (zOne hM) u).mp hu with ⟨x, hxa, rfl⟩ | ⟨z, _, rfl⟩
        · by_cases him : ∃ n, E n (zOmega hM) ∧ App E i n x
          · rcases him with ⟨n, hnω, hinx⟩
            exact ⟨zEval hi (hsω n hnω), zEval_mem hi (hsω n hnω),
              Or.inr (Or.inl ⟨n, zSucc hM n, x, hnω, hinx, isOrderedPair_zOPair hM _ _,
                isSuccSet_zSucc hM n, zEval_app hi (hsω n hnω)⟩)⟩
          · exact ⟨x, hxa, Or.inr (Or.inr ⟨x, him, isOrderedPair_zOPair hM _ _, rfl⟩)⟩
        · exact ⟨zEval hi h0ω, zEval_mem hi h0ω,
            Or.inl ⟨z, isOrderedPair_zOPair hM _ _, zEval_app hi h0ω⟩⟩)
      (fun _ _ y₁ y₂ _ _ h1 h2 => by
        rcases h1 with ⟨z₁, hu1, ha1⟩ | ⟨n₁, s₁, x₁, hn1, hix1, hu1, hs1, ha1⟩ |
          ⟨x₁, hni1, hu1, ey1⟩ <;>
        rcases h2 with ⟨z₂, hu2, ha2⟩ | ⟨n₂, s₂, x₂, hn2, hix2, hu2, hs2, ha2⟩ |
          ⟨x₂, hni2, hu2, ey2⟩
        · exact (hi.2 (zEmpty hM) h0ω).2 y₁ y₂ ha1 ha2
        · exact False.elim (zInl_ne_zInr hM x₂ z₁
            ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
        · exact False.elim (zInl_ne_zInr hM x₂ z₁
            ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
        · exact False.elim (zInl_ne_zInr hM x₁ z₂
            ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
        · have hx : x₁ = x₂ := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          subst hx
          have hn : n₁ = n₂ := hiinj n₁ n₂ x₁ hn1 hn2 hix1 hix2; subst hn
          rw [eq_zSucc hM hs1] at ha1; rw [eq_zSucc hM hs2] at ha2
          exact (hi.2 _ (hsω n₁ hn1)).2 y₁ y₂ ha1 ha2
        · have hx : x₁ = x₂ := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          exact False.elim (hni2 ⟨n₁, hn1, hx ▸ hix1⟩)
        · exact False.elim (zInl_ne_zInr hM x₁ z₂
            ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
        · have hx : x₁ = x₂ := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          exact False.elim (hni1 ⟨n₂, hn2, hx.symm ▸ hix2⟩)
        · have hx : x₁ = x₂ := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          exact ey1.trans (hx.trans ey2.symm)) with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun u₁ u₂ y hu1 hu2 h1 h2 => ?_⟩
  have zne_succ : ∀ n, zEmpty hM ≠ zSucc hM n :=
    fun n h => mem_zEmpty hM n (h ▸ (mem_zSucc hM n n).mpr (Or.inr rfl))
  rcases ((hspec u₁ y hu1).mp h1).2 with ⟨z₁, hp1, ha1⟩ |
    ⟨n₁, s₁, x₁, hn1, hix1, hp1, hs1, ha1⟩ | ⟨x₁, hni1, hp1, ey1⟩ <;>
  rcases ((hspec u₂ y hu2).mp h2).2 with ⟨z₂, hp2, ha2⟩ |
    ⟨n₂, s₂, x₂, hn2, hix2, hp2, hs2, ha2⟩ | ⟨x₂, hni2, hp2, ey2⟩
  · have hz1 : z₁ = zEmpty hM := by
      rcases (mem_zSum hM a (zOne hM) u₁).mp hu1 with ⟨x, _, e⟩ | ⟨z, hz, e⟩
      · exact False.elim (zInl_ne_zInr hM x z₁ (e.symm.trans (eq_zOPair hM hp1)))
      · exact (zInr_inj hM (e.symm.trans (eq_zOPair hM hp1))).symm.trans ((mem_zOne hM z).mp hz)
    have hz2 : z₂ = zEmpty hM := by
      rcases (mem_zSum hM a (zOne hM) u₂).mp hu2 with ⟨x, _, e⟩ | ⟨z, hz, e⟩
      · exact False.elim (zInl_ne_zInr hM x z₂ (e.symm.trans (eq_zOPair hM hp2)))
      · exact (zInr_inj hM (e.symm.trans (eq_zOPair hM hp2))).symm.trans ((mem_zOne hM z).mp hz)
    exact (eq_zOPair hM hp1).trans (by rw [hz1, ← hz2]; exact (eq_zOPair hM hp2).symm)
  · rw [eq_zSucc hM hs2] at ha2
    exact False.elim (zne_succ n₂ (hiinj (zEmpty hM) (zSucc hM n₂) y h0ω (hsω n₂ hn2) ha1 ha2))
  · exact False.elim (hni2 ⟨zEmpty hM, h0ω, ey2 ▸ ha1⟩)
  · rw [eq_zSucc hM hs1] at ha1
    exact False.elim (zne_succ n₁ (hiinj (zEmpty hM) (zSucc hM n₁) y h0ω (hsω n₁ hn1) ha2 ha1))
  · rw [eq_zSucc hM hs1] at ha1; rw [eq_zSucc hM hs2] at ha2
    have hn : n₁ = n₂ := zSucc_inj hM (hiinj _ _ y (hsω n₁ hn1) (hsω n₂ hn2) ha1 ha2)
    subst hn
    have hx : x₁ = x₂ := (hi.2 n₁ hn1).2 x₁ x₂ hix1 hix2; subst hx
    exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm
  · rw [eq_zSucc hM hs1] at ha1
    exact False.elim (hni2 ⟨zSucc hM n₁, hsω n₁ hn1, ey2 ▸ ha1⟩)
  · exact False.elim (hni1 ⟨zEmpty hM, h0ω, ey1 ▸ ha2⟩)
  · rw [eq_zSucc hM hs2] at ha2
    exact False.elim (hni1 ⟨zSucc hM n₂, hsω n₂ hn2, ey1 ▸ ha2⟩)
  · have hx : x₁ = x₂ := ey1.symm.trans ey2; subst hx
    exact (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm

lemma embeds_zSum_zProd (hM : IsZFModel E) {a b : V}
    (ha : Embeds E (zOmega hM) a) (hb : Embeds E (zOmega hM) b) :
    Embeds E (zSum hM a b) (zProd hM a b) := by
  suffices h : Embeds E (zSum hM a b) (zProd hM (zSum hM a (zOne hM)) (zSum hM b (zOne hM))) from
    embeds_trans hM h
      (embeds_of_equinum (zProd_congr hM (zSum_zOne_equinum hM ha) (zSum_zOne_equinum hM hb)))
  have hP : FODef E (k := 4) (fun e =>
      (∃ x r, IsOrderedPair E (e 2) x (e 1) ∧ IsOrderedPair E (e 3) (e 2) r ∧
        IsOrderedPair E (e 1) r (e 0)) ∨
      (∃ y l r, IsOrderedPair E (e 3) y (e 1) ∧ IsOrderedPair E (e 3) (e 2) l ∧
        IsOrderedPair E (e 2) y r ∧ IsOrderedPair E l r (e 0))) :=
    fo_or
      (fo_ex (fo_ex (fo_and (fo_orderedPair 4 1 3)
        (fo_and (fo_orderedPair 5 4 0) (fo_orderedPair 3 0 2)))))
      (fo_ex (fo_ex (fo_ex (fo_and (fo_orderedPair 6 2 4)
        (fo_and (fo_orderedPair 6 5 1) (fo_and (fo_orderedPair 5 2 0) (fo_orderedPair 1 0 3)))))))
  let tag := zInr hM (zEmpty hM)
  have htag_a : E tag (zSum hM a (zOne hM)) := inr_mem_zSum hM ((mem_zOne hM _).mpr rfl)
  have htag_b : E tag (zSum hM b (zOne hM)) := inr_mem_zSum hM ((mem_zOne hM _).mpr rfl)
  rcases zf_mkFunc hM ![zEmpty hM, zOne hM] (zSum hM a b)
      (zProd hM (zSum hM a (zOne hM)) (zSum hM b (zOne hM))) hP
      (fun u hu => by
        rcases (mem_zSum hM a b u).mp hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact ⟨zOPair hM (zInl hM x) tag,
            (opair_mem_zProd hM).mpr ⟨inl_mem_zSum hM hx, htag_b⟩,
            Or.inl ⟨x, tag, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _⟩⟩
        · exact ⟨zOPair hM tag (zInl hM y),
            (opair_mem_zProd hM).mpr ⟨htag_a, inl_mem_zSum hM hy⟩,
            Or.inr ⟨y, tag, zInl hM y, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
              isOrderedPair_zOPair hM _ _⟩⟩)
      (fun _ _ _ _ _ _ h1 h2 => by
        rcases h1 with ⟨x₁, r₁, hu1, hr1, hv1⟩ | ⟨y₁, l₁, r₁, hu1, hl1, hr1, hv1⟩ <;>
        rcases h2 with ⟨x₂, r₂, hu2, hr2, hv2⟩ | ⟨y₂, l₂, r₂, hu2, hl2, hr2, hv2⟩
        · have er : r₁ = r₂ := (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm; subst er
          exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm
        · exact False.elim (zInl_ne_zInr hM x₁ y₂
            ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
        · exact False.elim (zInl_ne_zInr hM x₂ y₁
            ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
        · have hy : y₁ = y₂ := zInr_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2))
          subst hy
          have el : l₁ = l₂ := (eq_zOPair hM hl1).trans (eq_zOPair hM hl2).symm; subst el
          have er : r₁ = r₂ := (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm; subst er
          exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm) with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun u₁ u₂ v hu1 hu2 h1 h2 => ?_⟩
  rcases ((hspec u₁ v hu1).mp h1).2 with
    ⟨x₁, _, hu1', _, hv1⟩ | ⟨y₁, l₁, r₁, hu1', hl1, hr1, hv1⟩ <;>
  rcases ((hspec u₂ v hu2).mp h2).2 with
    ⟨x₂, _, hu2', _, hv2⟩ | ⟨y₂, l₂, r₂, hu2', hl2, hr2, hv2⟩
  · exact (zOPair_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))).1
  · have e1 := (zOPair_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))).1
    exact False.elim (zInl_ne_zInr hM x₁ (zEmpty hM)
      ((eq_zOPair hM hu1').symm.trans (e1.trans (eq_zOPair hM hl2))))
  · have e1 := (zOPair_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))).1
    exact False.elim (zInl_ne_zInr hM x₂ (zEmpty hM)
      ((eq_zOPair hM hu2').symm.trans (e1.symm.trans (eq_zOPair hM hl1))))
  · have e2 := (zOPair_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2))).2
    have hy : y₁ = y₂ := zInl_inj hM
      ((eq_zOPair hM hr1).symm.trans (e2.trans (eq_zOPair hM hr2)))
    subst hy
    exact (eq_zOPair hM hu1').trans (eq_zOPair hM hu2').symm

end Ordinals

/-! ## Section 4: Well-orderings, Mostowski collapse, Hartogs ordinal, and Gödel pairing -/

section Hartogs

variable {V : Type u} {E : V → V → Prop}

/-- Reflexive well-ordering `r`: its domain `{u | (u, u) ∈ r}` is recovered directly from `r`,
yielding the sharp choice-free bound `Embeds (zHartogs x) (𝒫(𝒫(x × x)))`. -/
def IsReflWellOrder (E : V → V → Prop) (r : V) : Prop :=
  (∀ p, E p r → ∃ u v, IsOrderedPair E u v p ∧ App E r u u ∧ App E r v v) ∧
  (∀ u v, App E r u v → App E r v u → u = v) ∧
  (∀ u v w, App E r u v → App E r v w → App E r u w) ∧
  (∀ u v, App E r u u → App E r v v → App E r u v ∨ App E r v u) ∧
  (∀ s, (∃ u, E u s) → (∀ u, E u s → App E r u u) →
    ∃ m, E m s ∧ ∀ u, E u s → App E r m u)

def IsRWOIso (E : V → V → Prop) (r α f : V) : Prop :=
  IsOrdinal E α ∧
  (∀ p, E p f → ∃ u ξ, App E r u u ∧ E ξ α ∧ IsOrderedPair E u ξ p) ∧
  (∀ u, App E r u u → (∃ ξ, E ξ α ∧ App E f u ξ) ∧
    ∀ ξ₁ ξ₂, App E f u ξ₁ → App E f u ξ₂ → ξ₁ = ξ₂) ∧
  (∀ ξ, E ξ α → ∃ u, App E r u u ∧ App E f u ξ) ∧
  (∀ u v ξ η, App E r u u → App E r v v → App E f u ξ → App E f v η →
    (App E r u v ∧ u ≠ v ↔ E ξ η))

lemma fo_isRWO {k : ℕ} (r : Fin k) : FODef E (fun env => IsReflWellOrder E (env r)) :=
  fo_and
    (fo_all (fo_imp (fo_mem 0 r.succ) (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2)
      (fo_and (fo_app r.succ.succ.succ 1 1) (fo_app r.succ.succ.succ 0 0)))))))
    (fo_and
      (fo_all (fo_all (fo_imp (fo_app r.succ.succ 1 0)
        (fo_imp (fo_app r.succ.succ 0 1) (fo_eq 1 0)))))
      (fo_and
        (fo_all (fo_all (fo_all (fo_imp (fo_app r.succ.succ.succ 2 1)
          (fo_imp (fo_app r.succ.succ.succ 1 0) (fo_app r.succ.succ.succ 2 0))))))
        (fo_and
          (fo_all (fo_all (fo_imp (fo_app r.succ.succ 1 1) (fo_imp (fo_app r.succ.succ 0 0)
            (fo_or (fo_app r.succ.succ 1 0) (fo_app r.succ.succ 0 1))))))
          (fo_all (fo_imp (fo_ex (fo_mem 0 1))
            (fo_imp (fo_all (fo_imp (fo_mem 0 1) (fo_app r.succ.succ 0 0)))
              (fo_ex (fo_and (fo_mem 0 1)
                (fo_all (fo_imp (fo_mem 0 2) (fo_app r.succ.succ.succ 1 0)))))))))))

lemma fo_isRWOIso {k : ℕ} (r a f : Fin k) :
    FODef E (fun env => IsRWOIso E (env r) (env a) (env f)) :=
  fo_and (fo_ordinal a)
    (fo_and
      (fo_all (fo_imp (fo_mem 0 f.succ) (fo_ex (fo_ex (fo_and (fo_app r.succ.succ.succ 1 1)
        (fo_and (fo_mem 0 a.succ.succ.succ) (fo_orderedPair 1 0 2)))))))
      (fo_and
        (fo_all (fo_imp (fo_app r.succ 0 0) (fo_and
          (fo_ex (fo_and (fo_mem 0 a.succ.succ) (fo_app f.succ.succ 1 0)))
          (fo_all (fo_all (fo_imp (fo_app f.succ.succ.succ 2 1)
            (fo_imp (fo_app f.succ.succ.succ 2 0) (fo_eq 1 0))))))))
        (fo_and
          (fo_all (fo_imp (fo_mem 0 a.succ)
            (fo_ex (fo_and (fo_app r.succ.succ 0 0) (fo_app f.succ.succ 0 1)))))
          (fo_all (fo_all (fo_all (fo_all
            (fo_imp (fo_app r.succ.succ.succ.succ 3 3)
              (fo_imp (fo_app r.succ.succ.succ.succ 2 2)
                (fo_imp (fo_app f.succ.succ.succ.succ 3 1)
                  (fo_imp (fo_app f.succ.succ.succ.succ 2 0)
                    (fo_iff (fo_and (fo_app r.succ.succ.succ.succ 3 2) (fo_not (fo_eq 3 2)))
                      (fo_mem 1 0)))))))))))))

lemma rwo_dom (hM : IsZFModel E) (r : V) :
    ∃ d : V, ∀ u : V, E u d ↔ App E r u u := by
  rcases zf_sep hM ![r] (zSUnion hM (zSUnion hM r)) (fo_app 1 0 0) with ⟨d, hd⟩
  refine ⟨d, fun u => (hd u).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  refine (mem_zSUnion hM _ u).mpr ⟨zSng hM u, (mem_zSng hM u u).mpr rfl,
    (mem_zSUnion hM r _).mpr ⟨zOPair hM u u, ?_, (app_iff hM r u u).mp h⟩⟩
  rw [zOPair, mem_zPair hM]; exact Or.inl rfl

lemma rwoIso_isBij (hM : IsZFModel E) {r d α f : V}
    (hr : IsReflWellOrder E r) (hd : ∀ u, E u d ↔ App E r u u)
    (hiso : IsRWOIso E r α f) : IsBij E f d α := by
  rcases hiso with ⟨_, hgr, htot, hsurj, hord⟩
  refine ⟨⟨⟨fun p hp => ?_, fun u hu => htot u ((hd u).mp hu)⟩,
    fun u₁ u₂ ξ hu1 hu2 hf1 hf2 => ?_⟩,
    fun ξ hξ => by rcases hsurj ξ hξ with ⟨u, hu, hfu⟩; exact ⟨u, (hd u).mpr hu, hfu⟩⟩
  · rcases hgr p hp with ⟨u, ξ, hu, hξ, hop⟩
    exact ⟨u, ξ, (hd u).mpr hu, hξ, hop⟩
  · have hr1 := (hd u₁).mp hu1; have hr2 := (hd u₂).mp hu2
    by_contra hne
    rcases hr.2.2.2.1 u₁ u₂ hr1 hr2 with h12 | h21
    · exact mem_irrefl hM ξ ((hord u₁ u₂ ξ ξ hr1 hr2 hf1 hf2).mp ⟨h12, hne⟩)
    · exact mem_irrefl hM ξ ((hord u₂ u₁ ξ ξ hr2 hr1 hf2 hf1).mp ⟨h21, Ne.symm hne⟩)

lemma rwoIso_unique (hM : IsZFModel E) {r α₁ f₁ α₂ f₂ : V}
    (hr : IsReflWellOrder E r) (h1 : IsRWOIso E r α₁ f₁) (h2 : IsRWOIso E r α₂ f₂) :
    α₁ = α₂ ∧ f₁ = f₂ := by
  rcases rwo_dom hM r with ⟨d, hd⟩
  have hpoint : ∀ u, App E r u u → ∀ ξ₁ ξ₂, App E f₁ u ξ₁ → App E f₂ u ξ₂ → ξ₁ = ξ₂ := by
    intro u₀ hu₀ ξ₁₀ ξ₂₀ hf1₀ hf2₀
    by_contra hne₀
    have hBad : FODef E (k := 3) (fun e =>
        ∃ ξ₁ ξ₂, App E (e 1) (e 0) ξ₁ ∧ App E (e 2) (e 0) ξ₂ ∧ ξ₁ ≠ ξ₂) :=
      fo_ex (fo_ex (fo_and (fo_app 3 2 1) (fo_and (fo_app 4 2 0) (fo_not (fo_eq 1 0)))))
    rcases zf_sep hM ![f₁, f₂] d hBad with ⟨s, hs⟩
    have hne : ∃ u, E u s := ⟨u₀, (hs u₀).mpr ⟨(hd u₀).mpr hu₀, ξ₁₀, ξ₂₀, hf1₀, hf2₀, hne₀⟩⟩
    rcases hr.2.2.2.2 s hne (fun u hu => (hd u).mp ((hs u).mp hu).1) with ⟨m, hms, hmin⟩
    rcases (hs m).mp hms with ⟨hmd, ξ₁, ξ₂, hm1, hm2, hne⟩
    have hmr := (hd m).mp hmd
    have hξ1 : E ξ₁ α₁ := by
      rcases (h1.2.2.1 m hmr).1 with ⟨ξ', hξ', hm'⟩
      exact (h1.2.2.1 m hmr).2 ξ₁ ξ' hm1 hm' ▸ hξ'
    have hξ2 : E ξ₂ α₂ := by
      rcases (h2.2.2.1 m hmr).1 with ⟨ξ', hξ', hm'⟩
      exact (h2.2.2.1 m hmr).2 ξ₂ ξ' hm2 hm' ▸ hξ'
    refine hne (hM.ext ξ₁ ξ₂ fun ζ => ⟨fun hζ => ?_, fun hζ => ?_⟩)
    · rcases h1.2.2.2.1 ζ (h1.1.1 ξ₁ ζ hζ hξ1) with ⟨v, hvr, hv1⟩
      have hlt := (h1.2.2.2.2 v m ζ ξ₁ hvr hmr hv1 hm1).mpr hζ
      rcases (h2.2.2.1 v hvr).1 with ⟨ζ', _, hv2⟩
      have heq : ζ = ζ' := Classical.byContradiction fun hn =>
        hlt.2 (hr.2.1 v m hlt.1 (hmin v ((hs v).mpr ⟨(hd v).mpr hvr, ζ, ζ', hv1, hv2, hn⟩)))
      exact heq ▸ (h2.2.2.2.2 v m ζ' ξ₂ hvr hmr hv2 hm2).mp hlt
    · rcases h2.2.2.2.1 ζ (h2.1.1 ξ₂ ζ hζ hξ2) with ⟨v, hvr, hv2⟩
      have hlt := (h2.2.2.2.2 v m ζ ξ₂ hvr hmr hv2 hm2).mpr hζ
      rcases (h1.2.2.1 v hvr).1 with ⟨ζ', _, hv1⟩
      have heq : ζ' = ζ := Classical.byContradiction fun hn =>
        hlt.2 (hr.2.1 v m hlt.1 (hmin v ((hs v).mpr ⟨(hd v).mpr hvr, ζ', ζ, hv1, hv2, hn⟩)))
      exact heq ▸ (h1.2.2.2.2 v m ζ' ξ₁ hvr hmr hv1 hm1).mp hlt
  have hα : α₁ = α₂ := hM.ext α₁ α₂ fun ξ =>
    ⟨fun hξ => by
      rcases h1.2.2.2.1 ξ hξ with ⟨u, hur, hu1⟩
      rcases (h2.2.2.1 u hur).1 with ⟨ξ', hξ', hu2⟩
      exact (hpoint u hur ξ ξ' hu1 hu2).symm ▸ hξ',
     fun hξ => by
      rcases h2.2.2.2.1 ξ hξ with ⟨u, hur, hu2⟩
      rcases (h1.2.2.1 u hur).1 with ⟨ξ', hξ', hu1⟩
      exact hpoint u hur ξ' ξ hu1 hu2 ▸ hξ'⟩
  subst hα
  have hb1 := (rwoIso_isBij hM hr hd h1).1.1
  have hb2 := (rwoIso_isBij hM hr hd h2).1.1
  exact ⟨rfl, func_ext hM hb1 hb2 fun u hu =>
    hpoint u ((hd u).mp hu) _ _ (zEval_app hb1 hu) (zEval_app hb2 hu)⟩

def IsInitRWO (E : V → V → Prop) (r u r' : V) : Prop :=
  ∀ p, E p r' ↔ E p r ∧ ∃ v w, IsOrderedPair E v w p ∧
    App E r v u ∧ v ≠ u ∧ App E r w u ∧ w ≠ u

lemma fo_isInitRWO {k : ℕ} (r u r' : Fin k) :
    FODef E (fun env => IsInitRWO E (env r) (env u) (env r')) :=
  fo_all (fo_iff (fo_mem 0 r'.succ) (fo_and (fo_mem 0 r.succ)
    (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2)
      (fo_and (fo_app r.succ.succ.succ 1 u.succ.succ.succ)
        (fo_and (fo_not (fo_eq 1 u.succ.succ.succ))
          (fo_and (fo_app r.succ.succ.succ 0 u.succ.succ.succ)
            (fo_not (fo_eq 0 u.succ.succ.succ))))))))))

lemma exists_initRWO (hM : IsZFModel E) (r u : V) :
    ∃ r', IsInitRWO E r u r' ∧
      (∀ v w, App E r' v w ↔ App E r v w ∧ App E r v u ∧ v ≠ u ∧ App E r w u ∧ w ≠ u) := by
  have hF : FODef E (k := 3) (fun e =>
      ∃ v w, IsOrderedPair E v w (e 0) ∧
        App E (e 1) v (e 2) ∧ v ≠ e 2 ∧ App E (e 1) w (e 2) ∧ w ≠ e 2) :=
    fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2)
      (fo_and (fo_app 3 1 4) (fo_and (fo_not (fo_eq 1 4))
        (fo_and (fo_app 3 0 4) (fo_not (fo_eq 0 4)))))))
  rcases zf_sep hM ![r, u] r hF with ⟨r', hr'⟩
  refine ⟨r', hr', fun v w => ?_⟩
  rw [app_iff hM, hr', app_iff hM]
  constructor
  · rintro ⟨hvw, v', w', hop, h1, h2, h3, h4⟩
    rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
    exact ⟨hvw, h1, h2, h3, h4⟩
  · rintro ⟨hvw, h1, h2, h3, h4⟩
    exact ⟨hvw, v, w, isOrderedPair_zOPair hM v w, h1, h2, h3, h4⟩

lemma isRWO_initRWO (hM : IsZFModel E) {r u r' : V}
    (hr : IsReflWellOrder E r) (hr' : IsInitRWO E r u r') :
    IsReflWellOrder E r' := by
  have happ : ∀ v w, App E r' v w ↔
      App E r v w ∧ App E r v u ∧ v ≠ u ∧ App E r w u ∧ w ≠ u := by
    intro v w; rw [app_iff hM, hr', app_iff hM]
    constructor
    · rintro ⟨hvw, v', w', hop, h1, h2, h3, h4⟩
      rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
      exact ⟨hvw, h1, h2, h3, h4⟩
    · rintro ⟨hvw, h1, h2, h3, h4⟩
      exact ⟨hvw, v, w, isOrderedPair_zOPair hM v w, h1, h2, h3, h4⟩
  refine ⟨fun p hp => ?_,
    fun a b h1 h2 => hr.2.1 a b ((happ a b).mp h1).1 ((happ b a).mp h2).1,
    fun a b c h1 h2 => ?_, fun a b ha hb => ?_, fun s hne hdom => ?_⟩
  · rcases (hr' p).mp hp with ⟨hpr, a, b, hop, hau, han, hbu, hbn⟩
    rcases hr.1 p hpr with ⟨a', b', hop', haa, hbb⟩
    rcases zOPair_inj hM ((eq_zOPair hM hop).symm.trans (eq_zOPair hM hop')) with ⟨rfl, rfl⟩
    exact ⟨a, b, hop, (happ a a).mpr ⟨haa, hau, han, hau, han⟩,
      (happ b b).mpr ⟨hbb, hbu, hbn, hbu, hbn⟩⟩
  · rcases (happ a b).mp h1 with ⟨hab, hau, han, _, _⟩
    rcases (happ b c).mp h2 with ⟨hbc, _, _, hcu, hcn⟩
    exact (happ a c).mpr ⟨hr.2.2.1 a b c hab hbc, hau, han, hcu, hcn⟩
  · rcases (happ a a).mp ha with ⟨haa, hau, han, _, _⟩
    rcases (happ b b).mp hb with ⟨hbb, hbu, hbn, _, _⟩
    rcases hr.2.2.2.1 a b haa hbb with hab | hba
    · exact Or.inl ((happ a b).mpr ⟨hab, hau, han, hbu, hbn⟩)
    · exact Or.inr ((happ b a).mpr ⟨hba, hbu, hbn, hau, han⟩)
  · rcases hr.2.2.2.2 s hne (fun a ha => ((happ a a).mp (hdom a ha)).1) with ⟨m, hms, hmin⟩
    rcases (happ m m).mp (hdom m hms) with ⟨_, hmu, hmn, _, _⟩
    refine ⟨m, hms, fun a ha => ?_⟩
    rcases (happ a a).mp (hdom a ha) with ⟨_, hau, han, _, _⟩
    exact (happ m a).mpr ⟨hmin a ha, hmu, hmn, hau, han⟩

/-- Choice-free Mostowski collapse of any reflexive well-ordering onto a unique ordinal. -/
lemma rwo_exists_iso (hM : IsZFModel E) {r : V} (hr : IsReflWellOrder E r) :
    ∃ α f : V, IsRWOIso E r α f := by
  rcases rwo_dom hM r with ⟨d, hd⟩
  let InitOrd (u β : V) : Prop := ∃ r' f, IsInitRWO E r u r' ∧ IsRWOIso E r' β f
  have hInitF : FODef E (k := 3) (fun e =>
      ∃ r' f, IsInitRWO E (e 2) (e 1) r' ∧ IsRWOIso E r' (e 0) f) :=
    fo_ex (fo_ex (fo_and (fo_isInitRWO 4 3 1) (fo_isRWOIso 1 2 0)))
  have hInit_uniq : ∀ u β₁ β₂, InitOrd u β₁ → InitOrd u β₂ → β₁ = β₂ := by
    rintro u β₁ β₂ ⟨r₁, f₁, hr1, hi1⟩ ⟨r₂, f₂, hr2, hi2⟩
    have hreq : r₁ = r₂ := hM.ext r₁ r₂ fun p => (hr1 p).trans (hr2 p).symm; subst hreq
    exact (rwoIso_unique hM (isRWO_initRWO hM hr hr1) hi1 hi2).1
  have hlt_trans : ∀ a b c, App E r a b ∧ a ≠ b → App E r b c ∧ b ≠ c → App E r a c ∧ a ≠ c :=
    fun a b c ⟨hab, hanb⟩ ⟨hbc, _⟩ =>
      ⟨hr.2.2.1 a b c hab hbc, fun hac => hanb (hr.2.1 a b hab (hac ▸ hbc))⟩
  have hInit_step : ∀ u v β, App E r u u → App E r v v → InitOrd u β →
      (App E r v u ∧ v ≠ u → ∃ γ, E γ β ∧ InitOrd v γ) ∧
      (∀ γ, E γ β → ∃ w, App E r w u ∧ w ≠ u ∧ InitOrd w γ) := by
    rintro u v β _ hvr ⟨ru, fu, hru, hiu⟩
    have happ : ∀ a b, App E ru a b ↔
        App E r a b ∧ App E r a u ∧ a ≠ u ∧ App E r b u ∧ b ≠ u := by
      rcases exists_initRWO hM r u with ⟨ru', hru', ha'⟩
      have heq : ru = ru' := hM.ext ru ru' fun p => (hru p).trans (hru' p).symm
      exact heq ▸ ha'
    have hsub_iso : ∀ w γ, App E r w u ∧ w ≠ u → E γ β → App E fu w γ → InitOrd w γ := by
      intro w γ ⟨hwu, hwn⟩ hγβ hfwγ
      have hww : App E r w w := by
        rcases hr.1 _ ((app_iff hM r w u).mp hwu) with ⟨a, _, hop, haa, _⟩
        exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ haa
      have hwru : App E ru w w := (happ w w).mpr ⟨hww, hwu, hwn, hwu, hwn⟩
      rcases exists_initRWO hM r w with ⟨rw', hrw', hapw⟩
      have hww_iff : ∀ a, App E rw' a a ↔ App E ru a a ∧ App E r a w ∧ a ≠ w := by
        intro a; rw [hapw, happ]
        refine ⟨fun ⟨haa, haw, han, _, _⟩ => by
            have ⟨hau, haun⟩ := hlt_trans a w u ⟨haw, han⟩ ⟨hwu, hwn⟩
            exact ⟨⟨haa, hau, haun, hau, haun⟩, haw, han⟩,
          fun ⟨⟨haa, _, _, _, _⟩, haw, han⟩ => ⟨haa, haw, han, haw, han⟩⟩
      rcases zf_sep hM ![γ] fu
          (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2) (fo_mem 0 3)))) with ⟨fw, hfw⟩
      have hfw_app : ∀ a ξ, App E fw a ξ ↔ App E fu a ξ ∧ E ξ γ := by
        intro a ξ; rw [app_iff hM, hfw, app_iff hM]
        refine ⟨fun ⟨h, _, ξ', hop, hξ⟩ => ?_,
          fun ⟨h, hξ⟩ => ⟨h, a, ξ, isOrderedPair_zOPair hM a ξ, hξ⟩⟩
        have eξ : ξ' = ξ := (zOPair_inj hM (eq_zOPair hM hop).symm).2
        exact ⟨h, eξ ▸ hξ⟩
      refine ⟨rw', fw, hrw', ord_mem_ord hiu.1 hγβ, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (hfw p).mp hp with ⟨hpfu, a, ξ, hop, hξγ⟩
        rcases hiu.2.1 p hpfu with ⟨a', ξ', haru, _, hop'⟩
        rcases zOPair_inj hM ((eq_zOPair hM hop).symm.trans (eq_zOPair hM hop')) with ⟨rfl, rfl⟩
        have hlt := (hiu.2.2.2.2 a w ξ γ haru hwru ⟨p, hpfu, hop⟩ hfwγ).mpr hξγ
        exact ⟨a, ξ, (hww_iff a).mpr ⟨haru, ((happ a w).mp hlt.1).1, hlt.2⟩, hξγ, hop⟩
      · intro a ha
        rcases (hww_iff a).mp ha with ⟨haru, haw, han⟩
        rcases (hiu.2.2.1 a haru).1 with ⟨ξ, _, hfaξ⟩
        have hru_aw : App E ru a w :=
          (happ a w).mpr ⟨haw, ((happ a a).mp haru).2.1, ((happ a a).mp haru).2.2.1, hwu, hwn⟩
        have hξγ : E ξ γ := (hiu.2.2.2.2 a w ξ γ haru hwru hfaξ hfwγ).mp ⟨hru_aw, han⟩
        exact ⟨⟨ξ, hξγ, (hfw_app a ξ).mpr ⟨hfaξ, hξγ⟩⟩,
          fun ξ₁ ξ₂ h1 h2 => (hiu.2.2.1 a haru).2 ξ₁ ξ₂
            ((hfw_app a ξ₁).mp h1).1 ((hfw_app a ξ₂).mp h2).1⟩
      · intro ξ hξγ
        rcases hiu.2.2.2.1 ξ (hiu.1.1 γ ξ hξγ hγβ) with ⟨a, haru, hfaξ⟩
        have hlt := (hiu.2.2.2.2 a w ξ γ haru hwru hfaξ hfwγ).mpr hξγ
        exact ⟨a, (hww_iff a).mpr ⟨haru, ((happ a w).mp hlt.1).1, hlt.2⟩,
          (hfw_app a ξ).mpr ⟨hfaξ, hξγ⟩⟩
      · intro a b ξ η ha hb hfa hfb
        have haru := ((hww_iff a).mp ha).1; have hbru := ((hww_iff b).mp hb).1
        refine Iff.trans ?_
          (hiu.2.2.2.2 a b ξ η haru hbru ((hfw_app a ξ).mp hfa).1 ((hfw_app b η).mp hfb).1)
        refine and_congr_left fun _ => (hapw a b).trans ((and_iff_left ?_).trans ?_)
        · exact ⟨((hapw a a).mp ha).2.1, ((hapw a a).mp ha).2.2.1,
            ((hapw b b).mp hb).2.1, ((hapw b b).mp hb).2.2.1⟩
        · exact ((happ a b).trans (and_iff_left ⟨((happ a a).mp haru).2.1,
            ((happ a a).mp haru).2.2.1, ((happ b b).mp hbru).2.1,
            ((happ b b).mp hbru).2.2.1⟩)).symm
    refine ⟨fun ⟨hvu, hvn⟩ => ?_, fun γ hγβ => ?_⟩
    · have hvru : App E ru v v := (happ v v).mpr ⟨hvr, hvu, hvn, hvu, hvn⟩
      rcases (hiu.2.2.1 v hvru).1 with ⟨γ, hγβ, hfvγ⟩
      exact ⟨γ, hγβ, hsub_iso v γ ⟨hvu, hvn⟩ hγβ hfvγ⟩
    · rcases hiu.2.2.2.1 γ hγβ with ⟨w, hwru, hfwγ⟩
      have hwu := (happ w w).mp hwru
      exact ⟨w, hwu.2.1, hwu.2.2.1, hsub_iso w γ ⟨hwu.2.1, hwu.2.2.1⟩ hγβ hfwγ⟩
  have hBuild : ∀ (r₀ s : V),
      (∀ u, E u s ↔ App E r₀ u u) →
      (∀ u, E u s → E u d ∧ ∀ v, E v d → App E r v u → E v s) →
      (∀ u v, E u s → E v s → (App E r₀ u v ↔ App E r u v)) →
      (∀ u, E u s → ∃ β, InitOrd u β) →
      ∃ α f, IsRWOIso E r₀ α f := by
    intro r₀ s hs hdown hagree htot
    rcases zf_rep hM ![r] s hInitF (fun u _ β₁ β₂ h1 h2 => hInit_uniq u β₁ β₂ h1 h2)
      with ⟨α, hα⟩
    have hα_ord : IsOrdinal E α := by
      have hall_ord : ∀ β, E β α → IsOrdinal E β := by
        intro β hβ; rcases (hα β).mp hβ with ⟨_, _, _, _, _, hi⟩; exact hi.1
      refine ⟨fun β γ hγβ hβα => ?_, fun β hβ => (hall_ord β hβ).1⟩
      rcases (hα β).mp hβα with ⟨u, hus, hiu⟩
      have hur := (hd u).mp (hdown u hus).1
      rcases (hInit_step u u β hur hur hiu).2 γ hγβ with ⟨w, hwu, _, hiw⟩
      have hwr : App E r w w := by
        rcases hr.1 _ ((app_iff hM r w u).mp hwu) with ⟨a, _, hop, haa, _⟩
        exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ haa
      exact (hα γ).mpr ⟨w, (hdown u hus).2 w ((hd w).mpr hwr) hwu, hiw⟩
    rcases zf_mkFunc hM ![r] s α hInitF
        (fun u hus => by
          rcases htot u hus with ⟨β, hi⟩
          exact ⟨β, (hα β).mpr ⟨u, hus, hi⟩, hi⟩)
        (fun u _ β₁ β₂ _ _ h1 h2 => hInit_uniq u β₁ β₂ h1 h2)
      with ⟨f, hf, hspec⟩
    refine ⟨α, f, hα_ord, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases hf.1 p hp with ⟨u, β, hus, hβα, hop⟩
      exact ⟨u, β, (hs u).mp hus, hβα, hop⟩
    · exact fun u hu => hf.2 u ((hs u).mpr hu)
    · intro β hβα
      rcases (hα β).mp hβα with ⟨u, hus, hi⟩
      exact ⟨u, (hs u).mp hus, (hspec u β hus).mpr ⟨hβα, hi⟩⟩
    · intro u v ξ η hu hv hfu hfv
      have hus := (hs u).mpr hu; have hvs := (hs v).mpr hv
      have hur := (hd u).mp (hdown u hus).1; have hvr := (hd v).mp (hdown v hvs).1
      have hiu : InitOrd u ξ := ((hspec u ξ hus).mp hfu).2
      have hiv : InitOrd v η := ((hspec v η hvs).mp hfv).2
      rw [hagree u v hus hvs]
      refine ⟨fun hlt => ?_, fun hξη => ?_⟩
      · rcases (hInit_step v u η hvr hur hiv).1 hlt with ⟨γ, hγη, hiu'⟩
        exact hInit_uniq u ξ γ hiu hiu' ▸ hγη
      · rcases (hInit_step v v η hvr hvr hiv).2 ξ hξη with ⟨w, hwv, hwn, hiw⟩
        have hwr : App E r w w := by
          rcases hr.1 _ ((app_iff hM r w v).mp hwv) with ⟨a, _, hop, haa, _⟩
          exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ haa
        by_cases hwu : w = u
        · exact hwu ▸ ⟨hwv, hwn⟩
        · exfalso
          rcases hr.2.2.2.1 w u hwr hur with h1 | h2
          · rcases (hInit_step u w ξ hur hwr hiu).1 ⟨h1, hwu⟩ with ⟨γ, hγξ, hiw'⟩
            exact mem_irrefl hM ξ (hInit_uniq w ξ γ hiw hiw' ▸ hγξ)
          · rcases (hInit_step w u ξ hwr hur hiw).1 ⟨h2, Ne.symm hwu⟩ with ⟨γ, hγξ, hiu'⟩
            exact mem_irrefl hM ξ (hInit_uniq u ξ γ hiu hiu' ▸ hγξ)
  have hall : ∀ u, E u d → ∃ β, InitOrd u β := by
    intro u₀ hu₀
    by_contra hnot
    rcases zf_sep hM ![r] d
        (fo_not (fo_ex (fo_ex (fo_ex (fo_and (fo_isInitRWO 4 3 1) (fo_isRWOIso 1 2 0))))))
      with ⟨bad, hbad⟩
    have hbne : ∃ u, E u bad := ⟨u₀, (hbad u₀).mpr ⟨hu₀, fun ⟨β, r', f, h1, h2⟩ =>
      hnot ⟨β, r', f, h1, h2⟩⟩⟩
    rcases hr.2.2.2.2 bad hbne (fun u hu => (hd u).mp ((hbad u).mp hu).1) with ⟨m, hmb, hmin⟩
    rcases exists_initRWO hM r m with ⟨rm, hrm, hapm⟩
    rcases rwo_dom hM rm with ⟨sm, hsm⟩
    rcases hBuild rm sm hsm
      (fun u hus => by
        rcases (hapm u u).mp ((hsm u).mp hus) with ⟨huu, hum, hun, _, _⟩
        refine ⟨(hd u).mpr huu, fun v hvd hvu => (hsm v).mpr ((hapm v v).mpr ?_)⟩
        have hvm := hr.2.2.1 v u m hvu hum
        have hvn : v ≠ m := fun h => hun (hr.2.1 u m hum (h ▸ hvu))
        exact ⟨(hd v).mp hvd, hvm, hvn, hvm, hvn⟩)
      (fun u v hus hvs => by
        rcases (hapm u u).mp ((hsm u).mp hus) with ⟨_, hum, hun, _, _⟩
        rcases (hapm v v).mp ((hsm v).mp hvs) with ⟨_, hvm, hvn, _, _⟩
        exact (hapm u v).trans (and_iff_left ⟨hum, hun, hvm, hvn⟩))
      (fun u hus => by
        rcases (hapm u u).mp ((hsm u).mp hus) with ⟨huu, hum, hun, _, _⟩
        by_contra hnu
        exact hun (hr.2.1 u m hum (hmin u ((hbad u).mpr ⟨(hd u).mpr huu,
          fun ⟨β, r', f, h1, h2⟩ => hnu ⟨β, r', f, h1, h2⟩⟩))))
      with ⟨β, f, hif⟩
    exact ((hbad m).mp hmb).2 ⟨β, rm, f, hrm, hif⟩
  exact hBuild r d hd (fun u hu => ⟨hu, fun _ hv _ => hv⟩) (fun _ _ _ _ => Iff.rfl) hall

lemma ord_subset_equinum_ord (hM : IsZFModel E) {α s : V}
    (hα : IsOrdinal E α) (hs : IsSubset E s α) :
    ∃ β, IsOrdinal E β ∧ (E β α ∨ β = α) ∧ Equinumerous E s β := by
  have hF : FODef E (k := 1) (fun e =>
      ∃ u v, IsOrderedPair E u v (e 0) ∧ (E u v ∨ u = v)) :=
    fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2) (fo_or (fo_mem 1 0) (fo_eq 1 0))))
  rcases zf_sep hM ![] (zProd hM s s) hF with ⟨r, hr⟩
  have happ : ∀ u v, App E r u v ↔ E u s ∧ E v s ∧ (E u v ∨ u = v) := by
    intro u v; rw [app_iff hM, hr, opair_mem_zProd hM]
    constructor
    · rintro ⟨⟨hu, hv⟩, u', v', hop, hle⟩
      rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
      exact ⟨hu, hv, hle⟩
    · rintro ⟨hu, hv, hle⟩
      exact ⟨⟨hu, hv⟩, u, v, isOrderedPair_zOPair hM u v, hle⟩
  have hdom : ∀ u, E u s ↔ App E r u u :=
    fun u => ⟨fun hu => (happ u u).mpr ⟨hu, hu, Or.inr rfl⟩, fun h => ((happ u u).mp h).1⟩
  have hrwo : IsReflWellOrder E r := by
    refine ⟨fun p hp => ?_, fun u v h1 h2 => ?_, fun u v w h1 h2 => ?_,
      fun u v hu hv => ?_, fun t hne ht => ?_⟩
    · rcases (mem_zProd hM s s p).mp ((hr p).mp hp).1 with ⟨u, v, hu, hv, rfl⟩
      exact ⟨u, v, isOrderedPair_zOPair hM u v, (hdom u).mp hu, (hdom v).mp hv⟩
    · rcases ((happ u v).mp h1).2.2 with huv | h <;> rcases ((happ v u).mp h2).2.2 with hvu | h'
      · exact False.elim (mem_asymm hM huv hvu)
      · exact h'.symm
      · exact h
      · exact h
    · rcases (happ u v).mp h1 with ⟨hu, _, hle1⟩
      rcases (happ v w).mp h2 with ⟨_, hw, hle2⟩
      refine (happ u w).mpr ⟨hu, hw, ?_⟩
      rcases hle1 with huv | rfl
      · rcases hle2 with hvw | rfl
        · exact Or.inl ((ord_mem_ord hα (hs w hw)).1 v u huv hvw)
        · exact Or.inl huv
      · exact hle2
    · have hus := (hdom u).mpr hu; have hvs := (hdom v).mpr hv
      rcases ord_trichotomy hM (ord_mem_ord hα (hs u hus)) (ord_mem_ord hα (hs v hvs)) with
        h | h | h
      · exact Or.inl ((happ u v).mpr ⟨hus, hvs, Or.inl h⟩)
      · exact Or.inl ((happ u v).mpr ⟨hus, hvs, Or.inr h⟩)
      · exact Or.inr ((happ v u).mpr ⟨hvs, hus, Or.inl h⟩)
    · rcases ord_set_min hM (fun u hu => ord_mem_ord hα (hs u ((hdom u).mpr (ht u hu)))) hne
        with ⟨m, hmt, hmin⟩
      exact ⟨m, hmt, fun u hut => (happ m u).mpr
        ⟨(hdom m).mpr (ht m hmt), (hdom u).mpr (ht u hut), (hmin u hut).symm⟩⟩
  rcases rwo_exists_iso hM hrwo with ⟨β, f, hif⟩
  have hbij := rwoIso_isBij hM hrwo hdom hif
  have hge : ∀ ξ, IsOrdinal E ξ → E ξ β → ∀ u, App E r u u → App E f u ξ →
      E ξ u ∨ ξ = u := by
    have hQ : FODef E (k := 4) (fun e =>
        E (e 0) (e 1) → ∀ u, App E (e 2) u u → App E (e 3) u (e 0) → E (e 0) u ∨ e 0 = u) :=
      fo_imp (fo_mem 0 1) (fo_all (fo_imp (fo_app 3 0 0)
        (fo_imp (fo_app 4 0 1) (fo_or (fo_mem 1 0) (fo_eq 1 0)))))
    intro ξ hξ
    refine ord_ind_fo hM ![β, r, f] hQ (fun γ hγ ih hγβ u hur hfuγ => ?_) ξ hξ
    have huord : IsOrdinal E u := ord_mem_ord hα (hs u ((hdom u).mpr hur))
    change E γ u ∨ γ = u
    rw [← ord_le_iff_subset hM hγ huord]
    intro δ hδγ
    have hδβ : E δ β := hif.1.1 γ δ hδγ hγβ
    rcases hif.2.2.2.1 δ hδβ with ⟨v, hvr, hfvδ⟩
    have hvu : E v u := by
      rcases (hif.2.2.2.2 v u δ γ hvr hur hfvδ hfuγ).mpr hδγ with ⟨hrvu, hne⟩
      exact (((happ v u).mp hrvu).2.2).elim id fun he => False.elim (hne he)
    rcases ih δ hδγ hδβ v hvr hfvδ with hδv | rfl
    · exact huord.1 v δ hδv hvu
    · exact hvu
  have hβsub : IsSubset E β α := fun ξ hξβ => by
    rcases hif.2.2.2.1 ξ hξβ with ⟨u, hur, hfuξ⟩
    have huα : E u α := hs u ((hdom u).mpr hur)
    rcases hge ξ (ord_mem_ord hif.1 hξβ) hξβ u hur hfuξ with hξu | rfl
    · exact hα.1 u ξ hξu huα
    · exact huα
  exact ⟨β, hif.1, (ord_le_iff_subset hM hif.1 hα).mp hβsub, f, hbij⟩

lemma embeds_ord_equinum_ord (hM : IsZFModel E) {x α : V}
    (hα : IsOrdinal E α) (hx : Embeds E x α) :
    ∃ β, IsOrdinal E β ∧ (E β α ∨ β = α) ∧ Equinumerous E x β := by
  rcases hx with ⟨f, hf, hfinj⟩
  rcases zf_sep hM ![x, f] α (fo_ex (fo_and (fo_mem 0 2) (fo_app 3 0 1))) with ⟨s, hs⟩
  have hxs : Equinumerous E x s := by
    rcases zf_mkFunc hM ![f] x s (fo_app 2 1 0)
        (fun u hu => ⟨zEval hf hu, (hs _).mpr ⟨zEval_mem hf hu, u, hu, zEval_app hf hu⟩,
          zEval_app hf hu⟩)
        (fun u hu y₁ y₂ _ _ h1 h2 => (hf.2 u hu).2 y₁ y₂ h1 h2) with ⟨g, hg, hspec⟩
    refine ⟨g, ⟨hg, fun u₁ u₂ y hu1 hu2 h1 h2 =>
        hfinj u₁ u₂ y hu1 hu2 ((hspec u₁ y hu1).mp h1).2 ((hspec u₂ y hu2).mp h2).2⟩,
      fun y hy => ?_⟩
    rcases ((hs y).mp hy).2 with ⟨u, hu, hfu⟩
    exact ⟨u, hu, (hspec u y hu).mpr ⟨hy, hfu⟩⟩
  rcases ord_subset_equinum_ord hM hα (fun y hy => ((hs y).mp hy).1) with ⟨β, hβ, hle, hsβ⟩
  exact ⟨β, hβ, hle, equinum_trans hM hxs hsβ⟩

/-- Choice-free Hartogs ordinal `zHartogs hM x` and its power-set embedding into `𝒫(𝒫(x × x))`. -/
lemma exists_zHartogs (hM : IsZFModel E) (x : V) :
    ∃ h : V, IsOrdinal E h ∧
      (∀ β, IsOrdinal E β → (E β h ↔ Embeds E β x)) ∧
      ¬ Embeds E h x ∧
      Embeds E h (zPow hM (zPow hM (zProd hM x x))) := by
  let px2 := zPow hM (zProd hM x x)
  rcases zf_sep hM ![] px2 (fo_isRWO 0) with ⟨w, hw⟩
  rcases zf_rep hM ![] w (fo_ex (fo_isRWOIso 2 1 0))
      (fun r hrw β₁ β₂ ⟨_, h1⟩ ⟨_, h2⟩ => (rwoIso_unique hM ((hw r).mp hrw).2 h1 h2).1)
    with ⟨h, hh⟩
  have hiff : ∀ β, IsOrdinal E β → (E β h ↔ Embeds E β x) := by
    intro β hβ; rw [hh]
    constructor
    · rintro ⟨r, hrw, f, hif⟩
      rcases (hw r).mp hrw with ⟨hrp, hrwo⟩
      rcases rwo_dom hM r with ⟨d, hd⟩
      have hdsub : IsSubset E d x := fun u hu =>
        ((opair_mem_zProd hM).mp ((mem_zPow hM _ r).mp hrp _
          ((app_iff hM r u u).mp ((hd u).mp hu)))).1
      exact embeds_trans hM
        (embeds_of_equinum (equinum_symm hM ⟨f, rwoIso_isBij hM hrwo hd hif⟩))
        (isInj_of_subset hM hdsub)
    · rintro ⟨g, hg, hginj⟩
      have hR : FODef E (k := 3) (fun e =>
          ∃ ξ η u v, E ξ (e 1) ∧ E η (e 1) ∧ (E ξ η ∨ ξ = η) ∧
            App E (e 2) ξ u ∧ App E (e 2) η v ∧ IsOrderedPair E u v (e 0)) :=
        fo_ex (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 3 5) (fo_and (fo_mem 2 5)
          (fo_and (fo_or (fo_mem 3 2) (fo_eq 3 2))
            (fo_and (fo_app 6 3 1) (fo_and (fo_app 6 2 0) (fo_orderedPair 1 0 4)))))))))
      rcases zf_sep hM ![β, g] (zProd hM x x) hR with ⟨r, hr⟩
      have happ : ∀ u v, App E r u v ↔
          ∃ ξ η, E ξ β ∧ E η β ∧ (E ξ η ∨ ξ = η) ∧ App E g ξ u ∧ App E g η v := by
        intro u v; rw [app_iff hM, hr, opair_mem_zProd hM]
        constructor
        · rintro ⟨_, ξ, η, u', v', hξ, hη, hle, hgu, hgv, hop⟩
          rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
          exact ⟨ξ, η, hξ, hη, hle, hgu, hgv⟩
        · rintro ⟨ξ, η, hξ, hη, hle, hgu, hgv⟩
          exact ⟨⟨app_eq_zEval hg hξ hgu ▸ zEval_mem hg hξ,
            app_eq_zEval hg hη hgv ▸ zEval_mem hg hη⟩,
            ξ, η, u, v, hξ, hη, hle, hgu, hgv, isOrderedPair_zOPair hM u v⟩
      have hdom : ∀ u, App E r u u ↔ ∃ ξ, E ξ β ∧ App E g ξ u := fun u =>
        (happ u u).trans ⟨fun ⟨ξ, _, hξ, _, _, hgu, _⟩ => ⟨ξ, hξ, hgu⟩,
          fun ⟨ξ, hξ, hgu⟩ => ⟨ξ, ξ, hξ, hξ, Or.inr rfl, hgu, hgu⟩⟩
      have hrwo : IsReflWellOrder E r := by
        refine ⟨fun p hp => ?_, fun u v h1 h2 => ?_, fun u v c h1 h2 => ?_,
          fun u v hu hv => ?_, fun s hne hs => ?_⟩
        · rcases ((hr p).mp hp).2 with ⟨ξ, η, u, v, hξ, hη, _, hgu, hgv, hop⟩
          exact ⟨u, v, hop, (hdom u).mpr ⟨ξ, hξ, hgu⟩, (hdom v).mpr ⟨η, hη, hgv⟩⟩
        · rcases (happ u v).mp h1 with ⟨ξ, η, hξ, hη, hle1, hgu, hgv⟩
          rcases (happ v u).mp h2 with ⟨η', ξ', hη', hξ', hle2, hgv', hgu'⟩
          have e1 := hginj ξ ξ' u hξ hξ' hgu hgu'; subst e1
          have e2 := hginj η η' v hη hη' hgv hgv'; subst e2
          have hξη : ξ = η := by
            rcases hle1 with h1' | h1' <;> rcases hle2 with h2' | h2'
            · exact False.elim (mem_asymm hM h1' h2')
            · exact h2'.symm
            · exact h1'
            · exact h1'
          subst hξη; exact (hg.2 ξ hξ).2 u v hgu hgv
        · rcases (happ u v).mp h1 with ⟨ξ, η, hξ, hη, hle1, hgu, hgv⟩
          rcases (happ v c).mp h2 with ⟨η', ζ, hη', hζ, hle2, hgv', hgc⟩
          have e := hginj η η' v hη hη' hgv hgv'; subst e
          refine (happ u c).mpr ⟨ξ, ζ, hξ, hζ, ?_, hgu, hgc⟩
          rcases hle1 with h1' | rfl
          · rcases hle2 with h2' | rfl
              <;> [exact Or.inl ((ord_mem_ord hβ hζ).1 η ξ h1' h2'); exact Or.inl h1']
          · exact hle2
        · rcases (hdom u).mp hu with ⟨ξ, hξ, hgu⟩
          rcases (hdom v).mp hv with ⟨η, hη, hgv⟩
          rcases ord_trichotomy hM (ord_mem_ord hβ hξ) (ord_mem_ord hβ hη) with h' | h' | h'
          · exact Or.inl ((happ u v).mpr ⟨ξ, η, hξ, hη, Or.inl h', hgu, hgv⟩)
          · exact Or.inl ((happ u v).mpr ⟨ξ, η, hξ, hη, Or.inr h', hgu, hgv⟩)
          · exact Or.inr ((happ v u).mpr ⟨η, ξ, hη, hξ, Or.inl h', hgv, hgu⟩)
        · rcases zf_sep hM ![s, g] β (fo_ex (fo_and (fo_mem 0 2) (fo_app 3 1 0))) with ⟨t, ht⟩
          have htne : ∃ ξ, E ξ t := by
            rcases hne with ⟨u, hus⟩
            rcases (hdom u).mp (hs u hus) with ⟨ξ, hξ, hgu⟩
            exact ⟨ξ, (ht ξ).mpr ⟨hξ, u, hus, hgu⟩⟩
          rcases ord_set_min hM (fun ξ hξ => ord_mem_ord hβ ((ht ξ).mp hξ).1) htne
            with ⟨μ, hμt, hmin⟩
          rcases (ht μ).mp hμt with ⟨hμβ, m, hms, hgm⟩
          refine ⟨m, hms, fun u hus => ?_⟩
          rcases (hdom u).mp (hs u hus) with ⟨ξ, hξ, hgu⟩
          exact (happ m u).mpr ⟨μ, ξ, hμβ, hξ,
            (hmin ξ ((ht ξ).mpr ⟨hξ, u, hus, hgu⟩)).symm, hgm, hgu⟩
      have hrw : E r w := (hw r).mpr ⟨(mem_zPow hM _ r).mpr fun p hp => ((hr p).mp hp).1, hrwo⟩
      rcases zf_sep hM ![g] (zProd hM x β)
          (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2) (fo_app 3 0 1)))) with ⟨f, hf⟩
      have hfapp : ∀ u ξ, App E f u ξ ↔ E ξ β ∧ App E g ξ u := by
        intro u ξ; rw [app_iff hM, hf, opair_mem_zProd hM]
        constructor
        · rintro ⟨⟨_, hξ⟩, u', ξ', hop, hgu⟩
          rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨eu, eξ⟩
          have eu' : u' = u := eu; have eξ' : ξ' = ξ := eξ
          exact ⟨hξ, eu' ▸ eξ' ▸ hgu⟩
        · rintro ⟨hξ, hgu⟩
          exact ⟨⟨app_eq_zEval hg hξ hgu ▸ zEval_mem hg hξ, hξ⟩,
            u, ξ, isOrderedPair_zOPair hM u ξ, hgu⟩
      refine ⟨r, hrw, f, hβ, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (mem_zProd hM x β p).mp ((hf p).mp hp).1 with ⟨u, ξ, _, hξ, rfl⟩
        exact ⟨u, ξ, (hdom u).mpr ⟨ξ, hξ, ((hfapp u ξ).mp ((app_iff hM f u ξ).mpr hp)).2⟩,
          hξ, isOrderedPair_zOPair hM u ξ⟩
      · intro u hu
        rcases (hdom u).mp hu with ⟨ξ, hξ, hgu⟩
        exact ⟨⟨ξ, hξ, (hfapp u ξ).mpr ⟨hξ, hgu⟩⟩, fun ξ₁ ξ₂ h1 h2 =>
          hginj ξ₁ ξ₂ u ((hfapp u ξ₁).mp h1).1 ((hfapp u ξ₂).mp h2).1
            ((hfapp u ξ₁).mp h1).2 ((hfapp u ξ₂).mp h2).2⟩
      · exact fun ξ hξ => ⟨zEval hg hξ, (hdom _).mpr ⟨ξ, hξ, zEval_app hg hξ⟩,
          (hfapp _ ξ).mpr ⟨hξ, zEval_app hg hξ⟩⟩
      · intro u v ξ η _ _ hfu hfv
        rcases (hfapp u ξ).mp hfu with ⟨hξ, hgu⟩
        rcases (hfapp v η).mp hfv with ⟨hη, hgv⟩
        refine ⟨fun ⟨hruv, hne⟩ => ?_, fun hξη =>
          ⟨(happ u v).mpr ⟨ξ, η, hξ, hη, Or.inl hξη, hgu, hgv⟩,
            fun heq => mem_irrefl hM ξ (hginj ξ η u hξ hη hgu (heq ▸ hgv) ▸ hξη)⟩⟩
        rcases (happ u v).mp hruv with ⟨ξ', η', hξ', hη', hle, hgu', hgv'⟩
        have e1 := hginj ξ ξ' u hξ hξ' hgu hgu'; subst e1
        have e2 := hginj η η' v hη hη' hgv hgv'; subst e2
        exact hle.elim id fun heq => False.elim (hne ((hg.2 ξ hξ).2 u v hgu (heq ▸ hgv)))
  have hord : IsOrdinal E h := by
    have hall : ∀ β, E β h → IsOrdinal E β := by
      intro β hβ; rcases (hh β).mp hβ with ⟨_, _, _, hi⟩; exact hi.1
    refine ⟨fun β γ hγβ hβh => ?_, fun β hβ => (hall β hβ).1⟩
    have hβ := hall β hβh
    exact (hiff γ (ord_mem_ord hβ hγβ)).mpr
      (embeds_trans hM (isInj_of_subset hM fun z hz => hβ.1 γ z hz hγβ) ((hiff β hβ).mp hβh))
  have hnot : ¬ Embeds E h x := fun hemb => mem_irrefl hM h ((hiff h hord).mpr hemb)
  have hClass : FODef E (k := 3) (fun e =>
      ∀ r, E r (e 0) ↔ E r (e 2) ∧ ∃ f, IsRWOIso E r (e 1) f) :=
    fo_all (fo_iff (fo_mem 0 1) (fo_and (fo_mem 0 3) (fo_ex (fo_isRWOIso 1 3 0))))
  rcases zf_mkFunc hM ![w] h (zPow hM px2) hClass
      (fun β _ => by
        rcases zf_sep hM ![β] w (fo_ex (fo_isRWOIso 1 2 0)) with ⟨c, hc⟩
        exact ⟨c, (mem_zPow hM px2 c).mpr fun r hr => ((hw r).mp ((hc r).mp hr).1).1, hc⟩)
      (fun _ _ c₁ c₂ _ _ h1 h2 => hM.ext c₁ c₂ fun r => (h1 r).trans (h2 r).symm)
    with ⟨φ, hφ, hspec⟩
  refine ⟨h, hord, hiff, hnot, φ, hφ, fun β₁ β₂ c hβ1 hβ2 h1 h2 => ?_⟩
  rcases (hh β₁).mp hβ1 with ⟨r, hrw, f₁, hi1⟩
  have hrc : E r c := (((hspec β₁ c hβ1).mp h1).2 r).mpr ⟨hrw, f₁, hi1⟩
  rcases (((hspec β₂ c hβ2).mp h2).2 r).mp hrc with ⟨_, f₂, hi2⟩
  exact (rwoIso_unique hM ((hw r).mp hrw).2 hi1 hi2).1

noncomputable def zHartogs (hM : IsZFModel E) (x : V) : V :=
  Classical.choose (exists_zHartogs hM x)

lemma zHartogs_ord (hM : IsZFModel E) (x : V) : IsOrdinal E (zHartogs hM x) :=
  (Classical.choose_spec (exists_zHartogs hM x)).1

lemma mem_zHartogs (hM : IsZFModel E) (x : V) {β : V} (hβ : IsOrdinal E β) :
    E β (zHartogs hM x) ↔ Embeds E β x :=
  (Classical.choose_spec (exists_zHartogs hM x)).2.1 β hβ

lemma not_embeds_zHartogs (hM : IsZFModel E) (x : V) : ¬ Embeds E (zHartogs hM x) x :=
  (Classical.choose_spec (exists_zHartogs hM x)).2.2.1

lemma zHartogs_embeds_pow_pow_prod (hM : IsZFModel E) (x : V) :
    Embeds E (zHartogs hM x) (zPow hM (zPow hM (zProd hM x x))) :=
  (Classical.choose_spec (exists_zHartogs hM x)).2.2.2

lemma zHartogs_infinite (hM : IsZFModel E) {x : V} (hx : Embeds E (zOmega hM) x) :
    IsInfiniteSet E (zHartogs hM x) := by
  have hω : E (zOmega hM) (zHartogs hM x) := (mem_zHartogs hM x (zOmega_ord hM)).mpr hx
  exact isInfinite_of_omega_embeds hM
    (isInj_of_subset hM fun z hz => (zHartogs_ord hM x).1 (zOmega hM) z hz hω)

lemma ord_self_mem_zHartogs (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) :
    E α (zHartogs hM α) :=
  (mem_zHartogs hM α hα).mpr (embeds_refl hM α)

lemma embeds_zHartogs_self (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) :
    Embeds E α (zHartogs hM α) :=
  isInj_of_subset hM fun z hz => (zHartogs_ord hM α).1 α z hz (ord_self_mem_zHartogs hM hα)

def IsInitialOrd (E : V → V → Prop) (κ : V) : Prop :=
  IsOrdinal E κ ∧ ∀ β, E β κ → ¬ Embeds E κ β

lemma fo_isInitialOrd {k : ℕ} (i : Fin k) : FODef E (fun env => IsInitialOrd E (env i)) :=
  fo_and (fo_ordinal i) (fo_all (fo_imp (fo_mem 0 i.succ) (fo_not (fo_embeds i.succ 0))))

lemma exists_initialOrd_equinum (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) :
    ∃ κ, IsInitialOrd E κ ∧ (E κ α ∨ κ = α) ∧ Equinumerous E α κ := by
  rcases ord_min_fo hM ![α] (fo_equinum 1 0) hα (equinum_refl hM α) with ⟨κ, hκ, hακ, hmin⟩
  have hinit : IsInitialOrd E κ := ⟨hκ, fun β hβκ hκβ =>
    hmin β hβκ (equinum_trans hM hακ
      (cantor_bernstein hM hκβ (isInj_of_subset hM fun z hz => hκ.1 β z hz hβκ)))⟩
  have hle : E κ α ∨ κ = α := by
    rcases ord_trichotomy hM hκ hα with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hinit.2 α h (embeds_of_equinum (equinum_symm hM hακ)))
  exact ⟨κ, hinit, hle, hακ⟩

def GodelLe (E : V → V → Prop) (ξ₁ η₁ ξ₂ η₂ : V) : Prop :=
  (ξ₁ = ξ₂ ∧ η₁ = η₂) ∨
  ((E ξ₁ ξ₂ ∨ E ξ₁ η₂) ∧ (E η₁ ξ₂ ∨ E η₁ η₂)) ∨
  (¬ ((E ξ₁ ξ₂ ∨ E ξ₁ η₂) ∧ (E η₁ ξ₂ ∨ E η₁ η₂)) ∧
   ¬ ((E ξ₂ ξ₁ ∨ E ξ₂ η₁) ∧ (E η₂ ξ₁ ∨ E η₂ η₁)) ∧
   (E ξ₁ ξ₂ ∨ (ξ₁ = ξ₂ ∧ E η₁ η₂)))

lemma godelMax_lt (hM : IsZFModel E) {α ξ₁ η₁ ξ₂ η₂ : V}
    (hα : IsOrdinal E α) (hx1 : E ξ₁ α) (hy1 : E η₁ α) (hx2 : E ξ₂ α) (hy2 : E η₂ α) :
    ((E ξ₁ ξ₂ ∨ E ξ₁ η₂) ∧ (E η₁ ξ₂ ∨ E η₁ η₂)) ↔
      E (zBUnion hM ξ₁ η₁) (zBUnion hM ξ₂ η₂) := by
  have omax : ∀ a b, E a α → E b α →
      (zBUnion hM a b = a ∨ zBUnion hM a b = b) ∧ IsOrdinal E (zBUnion hM a b) := by
    intro a b ha hb
    have oa := ord_mem_ord hα ha; have ob := ord_mem_ord hα hb
    rcases ord_trichotomy hM oa ob with h | rfl | h
    · have heq : zBUnion hM a b = b := hM.ext _ _ fun z =>
        (mem_zBUnion hM a b z).trans ⟨fun r => r.elim (fun hza => ob.1 a z hza h) id, Or.inr⟩
      exact ⟨Or.inr heq, heq.symm ▸ ob⟩
    · have heq : zBUnion hM a a = a := hM.ext _ _ fun z =>
        (mem_zBUnion hM a a z).trans or_self_iff
      exact ⟨Or.inl heq, heq.symm ▸ oa⟩
    · have heq : zBUnion hM a b = a := hM.ext _ _ fun z =>
        (mem_zBUnion hM a b z).trans ⟨fun r => r.elim id (fun hzb => oa.1 b z hzb h), Or.inl⟩
      exact ⟨Or.inl heq, heq.symm ▸ oa⟩
  have ⟨hm1, om1⟩ := omax ξ₁ η₁ hx1 hy1
  have ⟨hm2, om2⟩ := omax ξ₂ η₂ hx2 hy2
  constructor
  · rintro ⟨h1, h2⟩
    rcases hm1 with e | e
    · rw [e]; exact h1.elim (fun h => (mem_zBUnion hM ξ₂ η₂ ξ₁).mpr (Or.inl h))
        (fun h => (mem_zBUnion hM ξ₂ η₂ ξ₁).mpr (Or.inr h))
    · rw [e]; exact h2.elim (fun h => (mem_zBUnion hM ξ₂ η₂ η₁).mpr (Or.inl h))
        (fun h => (mem_zBUnion hM ξ₂ η₂ η₁).mpr (Or.inr h))
  · intro hlt
    have hle : ∀ a, IsOrdinal E a → IsSubset E a (zBUnion hM ξ₁ η₁) → E a ξ₂ ∨ E a η₂ := by
      intro a oa has
      have ham2 : E a (zBUnion hM ξ₂ η₂) :=
        ((ord_le_iff_subset hM oa om1).mp has).elim (fun h => om2.1 _ a h hlt) (fun h => h ▸ hlt)
      exact hm2.elim (fun e => Or.inl (e ▸ ham2)) (fun e => Or.inr (e ▸ ham2))
    exact ⟨hle ξ₁ (ord_mem_ord hα hx1) fun z hz => (mem_zBUnion hM ξ₁ η₁ z).mpr (Or.inl hz),
      hle η₁ (ord_mem_ord hα hy1) fun z hz => (mem_zBUnion hM ξ₁ η₁ z).mpr (Or.inr hz)⟩

/-- Choice-free Gödel pairing: `α × α ≈ α` for every infinite ordinal `α`. -/
lemma inf_ord_zProd_self (hM : IsZFModel E) {α : V}
    (hα : IsOrdinal E α) (hinf : IsInfiniteSet E α) :
    Equinumerous E (zProd hM α α) α := by
  have hP : FODef E (k := 2) (fun e =>
      IsInitialOrd E (e 0) → IsSubset E (e 1) (e 0) →
        ∀ p, (∀ z, E z p ↔ ∃ x y, E x (e 0) ∧ E y (e 0) ∧ IsOrderedPair E x y z) →
          Equinumerous E p (e 0)) :=
    fo_imp (fo_isInitialOrd 0) (fo_imp (fo_subset 1 0)
      (fo_all (fo_imp
        (fo_all (fo_iff (fo_mem 0 1)
          (fo_ex (fo_ex (fo_and (fo_mem 1 4) (fo_and (fo_mem 0 4) (fo_orderedPair 1 0 2)))))))
        (fo_equinum 0 1))))
  have hprod_char : ∀ μ z, E z (zProd hM μ μ) ↔ ∃ x y, E x μ ∧ E y μ ∧ IsOrderedPair E x y z :=
    fun μ z => (mem_zProd hM μ μ z).trans (exists_congr fun x => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h => h ▸ isOrderedPair_zOPair hM x y, eq_zOPair hM⟩)
  have hinit_all : ∀ κ, IsOrdinal E κ → IsInitialOrd E κ → IsSubset E (zOmega hM) κ →
      Equinumerous E (zProd hM κ κ) κ := by
    intro κ hκ hki hωκ
    refine ord_ind_fo hM ![zOmega hM] hP (fun μ hμ ih hμi hωμ p hp => ?_) κ hκ hki hωκ
      (zProd hM κ κ) (hprod_char κ)
    have hpeq : p = zProd hM μ μ := hM.ext p _ fun z => (hp z).trans (hprod_char μ z).symm
    subst hpeq
    have h0μ : E (zEmpty hM) μ := hωμ _ ((mem_zOmega hM _).mpr (isNatOrd_zero hM))
    refine cantor_bernstein hM ?_ (embeds_prod_left hM μ h0μ)
    have hGF : FODef E (k := 1) (fun e =>
        ∃ p₁ p₂, IsOrderedPair E p₁ p₂ (e 0) ∧
          ∃ x₁ y₁, IsOrderedPair E x₁ y₁ p₁ ∧
            ∃ x₂ y₂, IsOrderedPair E x₂ y₂ p₂ ∧ GodelLe E x₁ y₁ x₂ y₂) := by
      have m12 : FODef E (k := 7) (fun e =>
          (E (e 3) (e 1) ∨ E (e 3) (e 0)) ∧ (E (e 2) (e 1) ∨ E (e 2) (e 0))) :=
        fo_and (fo_or (fo_mem 3 1) (fo_mem 3 0)) (fo_or (fo_mem 2 1) (fo_mem 2 0))
      have m21 : FODef E (k := 7) (fun e =>
          (E (e 1) (e 3) ∨ E (e 1) (e 2)) ∧ (E (e 0) (e 3) ∨ E (e 0) (e 2))) :=
        fo_and (fo_or (fo_mem 1 3) (fo_mem 1 2)) (fo_or (fo_mem 0 3) (fo_mem 0 2))
      have hgle : FODef E (k := 7) (fun e => GodelLe E (e 3) (e 2) (e 1) (e 0)) :=
        fo_or (fo_and (fo_eq 3 1) (fo_eq 2 0))
          (fo_or m12 (fo_and (fo_not m12) (fo_and (fo_not m21)
            (fo_or (fo_mem 3 1) (fo_and (fo_eq 3 1) (fo_mem 2 0))))))
      exact fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 2)
        (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 3)
          (fo_ex (fo_ex (fo_and (fo_orderedPair 1 0 4) hgle))))))))
    let dom := zProd hM μ μ
    rcases zf_sep hM ![] (zProd hM dom dom) hGF with ⟨r, hr⟩
    have happ : ∀ p₁ p₂, App E r p₁ p₂ ↔
        ∃ x₁ y₁ x₂ y₂, E x₁ μ ∧ E y₁ μ ∧ E x₂ μ ∧ E y₂ μ ∧
          p₁ = zOPair hM x₁ y₁ ∧ p₂ = zOPair hM x₂ y₂ ∧ GodelLe E x₁ y₁ x₂ y₂ := by
      intro p₁ p₂; rw [app_iff hM, hr, opair_mem_zProd hM]
      constructor
      · rintro ⟨⟨hd1, hd2⟩, p₁', p₂', hop, x₁, y₁, hp1, x₂, y₂, hp2, hgl⟩
        rcases zOPair_inj hM (eq_zOPair hM hop).symm with ⟨rfl, rfl⟩
        have e1 := eq_zOPair hM hp1; have e2 := eq_zOPair hM hp2
        rcases (opair_mem_zProd hM).mp (e1 ▸ hd1) with ⟨hx1, hy1⟩
        rcases (opair_mem_zProd hM).mp (e2 ▸ hd2) with ⟨hx2, hy2⟩
        exact ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, e1, e2, hgl⟩
      · rintro ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, rfl, rfl, hgl⟩
        exact ⟨⟨(opair_mem_zProd hM).mpr ⟨hx1, hy1⟩, (opair_mem_zProd hM).mpr ⟨hx2, hy2⟩⟩,
          _, _, isOrderedPair_zOPair hM _ _, x₁, y₁, isOrderedPair_zOPair hM _ _,
          x₂, y₂, isOrderedPair_zOPair hM _ _, hgl⟩
    have hdom : ∀ q, E q dom ↔ App E r q q := fun q =>
      ⟨fun hq => by
        rcases (mem_zProd hM μ μ q).mp hq with ⟨x, y, hx, hy, rfl⟩
        exact (happ _ _).mpr ⟨x, y, x, y, hx, hy, hx, hy, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩,
       fun hq => by
        rcases (happ q q).mp hq with ⟨x, y, _, _, hx, hy, _, _, rfl, _, _⟩
        exact (opair_mem_zProd hM).mpr ⟨hx, hy⟩⟩
    have hmax_mem : ∀ x y, E x μ → E y μ → E (zBUnion hM x y) μ := by
      intro x y hx hy
      rcases ord_trichotomy hM (ord_mem_ord hμ hx) (ord_mem_ord hμ hy) with h | rfl | h
      · have he : zBUnion hM x y = y := hM.ext _ _ fun z => (mem_zBUnion hM x y z).trans
          ⟨fun c => c.elim (fun hzx => (ord_mem_ord hμ hy).1 x z hzx h) id, Or.inr⟩
        exact he.symm ▸ hy
      · have he : zBUnion hM x x = x := hM.ext _ _ fun z =>
          (mem_zBUnion hM x x z).trans or_self_iff
        exact he.symm ▸ hx
      · have he : zBUnion hM x y = x := hM.ext _ _ fun z => (mem_zBUnion hM x y z).trans
          ⟨fun c => c.elim id (fun hzy => (ord_mem_ord hμ hx).1 y z hzy h), Or.inl⟩
        exact he.symm ▸ hx
    have hgl_iff : ∀ x₁ y₁ x₂ y₂, E x₁ μ → E y₁ μ → E x₂ μ → E y₂ μ →
        (GodelLe E x₁ y₁ x₂ y₂ ↔
          (x₁ = x₂ ∧ y₁ = y₂) ∨
          E (zBUnion hM x₁ y₁) (zBUnion hM x₂ y₂) ∨
          (zBUnion hM x₁ y₁ = zBUnion hM x₂ y₂ ∧ (E x₁ x₂ ∨ (x₁ = x₂ ∧ E y₁ y₂)))) := by
      intro x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2
      have om1 := ord_mem_ord hμ (hmax_mem x₁ y₁ hx1 hy1)
      have om2 := ord_mem_ord hμ (hmax_mem x₂ y₂ hx2 hy2)
      unfold GodelLe
      rw [godelMax_lt hM hμ hx1 hy1 hx2 hy2, godelMax_lt hM hμ hx2 hy2 hx1 hy1]
      refine or_congr_right (or_congr_right ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, h3⟩,
        fun ⟨he, h3⟩ => ⟨fun h => mem_irrefl hM _ (he ▸ h), fun h => mem_irrefl hM _ (he ▸ h), h3⟩⟩)
      rcases ord_trichotomy hM om1 om2 with h | h | h
      · exact False.elim (h1 h)
      · exact h
      · exact False.elim (h2 h)
    have hrwo : IsReflWellOrder E r := by
      refine ⟨fun q hq => ?_, fun p₁ p₂ h1 h2 => ?_, fun p₁ p₂ p₃ h1 h2 => ?_,
        fun p₁ p₂ h1 h2 => ?_, fun s hne hs => ?_⟩
      · rcases (mem_zProd hM dom dom q).mp ((hr q).mp hq).1 with ⟨p₁, p₂, hp1, hp2, rfl⟩
        exact ⟨p₁, p₂, isOrderedPair_zOPair hM p₁ p₂, (hdom p₁).mp hp1, (hdom p₂).mp hp2⟩
      · rcases (happ p₁ p₂).mp h1 with ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, rfl, rfl, hg1⟩
        rcases (happ _ _).mp h2 with ⟨x₂', y₂', x₁', y₁', _, _, _, _, e2, e1, hg2⟩
        rcases zOPair_inj hM e2 with ⟨rfl, rfl⟩; rcases zOPair_inj hM e1 with ⟨rfl, rfl⟩
        rcases (hgl_iff x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2).mp hg1 with ⟨rfl, rfl⟩ | hlt1
        · rfl
        · rcases (hgl_iff x₂ y₂ x₁ y₁ hx2 hy2 hx1 hy1).mp hg2 with ⟨rfl, rfl⟩ | hlt2
          · rfl
          · exfalso
            rcases hlt1 with hm1 | ⟨he1, hl1⟩ <;> rcases hlt2 with hm2 | ⟨he2, hl2⟩
            · exact mem_asymm hM hm1 hm2
            · exact mem_irrefl hM _ (he2 ▸ hm1)
            · exact mem_irrefl hM _ (he1 ▸ hm2)
            · rcases hl1 with hl1 | ⟨rfl, hl1⟩ <;> rcases hl2 with hl2 | ⟨heq, hl2⟩
              · exact mem_asymm hM hl1 hl2
              · exact mem_irrefl hM _ (heq ▸ hl1)
              · exact mem_irrefl hM _ hl2
              · exact mem_asymm hM hl1 hl2
      · rcases (happ p₁ p₂).mp h1 with ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, rfl, rfl, hg1⟩
        rcases (happ _ p₃).mp h2 with ⟨x₂', y₂', x₃, y₃, _, _, hx3, hy3, e2, rfl, hg2⟩
        rcases zOPair_inj hM e2 with ⟨rfl, rfl⟩
        refine (happ _ _).mpr ⟨x₁, y₁, x₃, y₃, hx1, hy1, hx3, hy3, rfl, rfl,
          (hgl_iff x₁ y₁ x₃ y₃ hx1 hy1 hx3 hy3).mpr ?_⟩
        rcases (hgl_iff x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2).mp hg1 with ⟨rfl, rfl⟩ | hlt1
        · exact (hgl_iff x₁ y₁ x₃ y₃ hx1 hy1 hx3 hy3).mp hg2
        · rcases (hgl_iff x₂ y₂ x₃ y₃ hx2 hy2 hx3 hy3).mp hg2 with ⟨rfl, rfl⟩ | hlt2
          · exact Or.inr hlt1
          · refine Or.inr ?_
            rcases hlt1 with hm1 | ⟨he1, hl1⟩ <;> rcases hlt2 with hm2 | ⟨he2, hl2⟩
            · exact Or.inl ((ord_mem_ord hμ (hmax_mem x₃ y₃ hx3 hy3)).1 _ _ hm1 hm2)
            · exact Or.inl (he2 ▸ hm1)
            · exact Or.inl (he1.symm ▸ hm2)
            · refine Or.inr ⟨he1.trans he2, ?_⟩
              rcases hl1 with h1' | ⟨rfl, h1'⟩ <;> rcases hl2 with h2' | ⟨rfl, h2'⟩
              · exact Or.inl ((ord_mem_ord hμ hx3).1 x₂ x₁ h1' h2')
              · exact Or.inl h1'
              · exact Or.inl h2'
              · exact Or.inr ⟨rfl, (ord_mem_ord hμ hy3).1 y₂ y₁ h1' h2'⟩
      · rcases (mem_zProd hM μ μ p₁).mp ((hdom p₁).mpr h1) with ⟨x₁, y₁, hx1, hy1, rfl⟩
        rcases (mem_zProd hM μ μ p₂).mp ((hdom p₂).mpr h2) with ⟨x₂, y₂, hx2, hy2, rfl⟩
        rcases ord_trichotomy hM (ord_mem_ord hμ (hmax_mem x₁ y₁ hx1 hy1))
            (ord_mem_ord hμ (hmax_mem x₂ y₂ hx2 hy2)) with hm | hm | hm
        · exact Or.inl ((happ _ _).mpr ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, rfl, rfl,
            (hgl_iff x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2).mpr (Or.inr (Or.inl hm))⟩)
        · rcases ord_trichotomy hM (ord_mem_ord hμ hx1) (ord_mem_ord hμ hx2) with hx | rfl | hx
          · exact Or.inl ((happ _ _).mpr ⟨x₁, y₁, x₂, y₂, hx1, hy1, hx2, hy2, rfl, rfl,
              (hgl_iff x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2).mpr (Or.inr (Or.inr ⟨hm, Or.inl hx⟩))⟩)
          · rcases ord_trichotomy hM (ord_mem_ord hμ hy1) (ord_mem_ord hμ hy2) with hy | rfl | hy
            · exact Or.inl ((happ _ _).mpr ⟨x₁, y₁, x₁, y₂, hx1, hy1, hx1, hy2, rfl, rfl,
                (hgl_iff x₁ y₁ x₁ y₂ hx1 hy1 hx1 hy2).mpr
                  (Or.inr (Or.inr ⟨hm, Or.inr ⟨rfl, hy⟩⟩))⟩)
            · exact Or.inl ((happ _ _).mpr ⟨x₁, y₁, x₁, y₁, hx1, hy1, hx1, hy1, rfl, rfl,
                Or.inl ⟨rfl, rfl⟩⟩)
            · exact Or.inr ((happ _ _).mpr ⟨x₁, y₂, x₁, y₁, hx1, hy2, hx1, hy1, rfl, rfl,
                (hgl_iff x₁ y₂ x₁ y₁ hx1 hy2 hx1 hy1).mpr
                  (Or.inr (Or.inr ⟨hm.symm, Or.inr ⟨rfl, hy⟩⟩))⟩)
          · exact Or.inr ((happ _ _).mpr ⟨x₂, y₂, x₁, y₁, hx2, hy2, hx1, hy1, rfl, rfl,
              (hgl_iff x₂ y₂ x₁ y₁ hx2 hy2 hx1 hy1).mpr (Or.inr (Or.inr ⟨hm.symm, Or.inl hx⟩))⟩)
        · exact Or.inr ((happ _ _).mpr ⟨x₂, y₂, x₁, y₁, hx2, hy2, hx1, hy1, rfl, rfl,
            (hgl_iff x₂ y₂ x₁ y₁ hx2 hy2 hx1 hy1).mpr (Or.inr (Or.inl hm))⟩)
      · rcases zf_sep hM ![s] μ (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 0 4)
            (fo_and (fo_orderedPair 2 1 0)
              (fo_all (fo_iff (fo_mem 0 4) (fo_or (fo_mem 0 3) (fo_mem 0 2)))))))))
          with ⟨sm, hsm⟩
        have hsm_ne : ∃ m, E m sm := by
          rcases hne with ⟨q, hqs⟩
          rcases (mem_zProd hM μ μ q).mp ((hdom q).mpr (hs q hqs)) with ⟨x, y, hx, hy, rfl⟩
          exact ⟨zBUnion hM x y, (hsm _).mpr ⟨hmax_mem x y hx hy, x, y, _, hqs,
            isOrderedPair_zOPair hM x y, mem_zBUnion hM x y⟩⟩
        rcases ord_set_min hM (fun m hm => ord_mem_ord hμ ((hsm m).mp hm).1) hsm_ne
          with ⟨m₀, hm₀, hm₀min⟩
        rcases zf_sep hM ![s, m₀] μ (fo_ex (fo_ex (fo_and (fo_mem 0 3)
            (fo_and (fo_orderedPair 2 1 0)
              (fo_all (fo_iff (fo_mem 0 5) (fo_or (fo_mem 0 3) (fo_mem 0 2))))))))
          with ⟨sx, hsx⟩
        have hsx_ne : ∃ x, E x sx := by
          rcases ((hsm m₀).mp hm₀).2 with ⟨x, y, q, hqs, hop, hbu⟩
          have hqd := (hdom q).mpr (hs q hqs)
          have eqq : q = zOPair hM x y := eq_zOPair hM hop; rw [eqq] at hqd
          rcases (opair_mem_zProd hM).mp hqd with ⟨hx, _⟩
          exact ⟨x, (hsx x).mpr ⟨hx, y, q, hqs, hop, hbu⟩⟩
        rcases ord_set_min hM (fun x hx => ord_mem_ord hμ ((hsx x).mp hx).1) hsx_ne
          with ⟨x₀, hx₀, hx₀min⟩
        rcases zf_sep hM ![s, m₀, x₀] μ (fo_ex (fo_and (fo_mem 0 2)
            (fo_and (fo_orderedPair 4 1 0)
              (fo_all (fo_iff (fo_mem 0 4) (fo_or (fo_mem 0 5) (fo_mem 0 2)))))))
          with ⟨sy, hsy⟩
        have hsy_ne : ∃ y, E y sy := by
          rcases ((hsx x₀).mp hx₀).2 with ⟨y, q, hqs, hop, hbu⟩
          have hqd := (hdom q).mpr (hs q hqs)
          have eqq : q = zOPair hM x₀ y := eq_zOPair hM hop; rw [eqq] at hqd
          rcases (opair_mem_zProd hM).mp hqd with ⟨_, hy⟩
          exact ⟨y, (hsy y).mpr ⟨hy, q, hqs, hop, hbu⟩⟩
        rcases ord_set_min hM (fun y hy => ord_mem_ord hμ ((hsy y).mp hy).1) hsy_ne
          with ⟨y₀, hy₀, hy₀min⟩
        rcases (hsy y₀).mp hy₀ with ⟨hy₀μ, q₀, hq₀s, hop₀, hbu₀⟩
        have hx₀μ : E x₀ μ := ((hsx x₀).mp hx₀).1
        have hq₀eq : q₀ = zOPair hM x₀ y₀ := eq_zOPair hM hop₀
        have hm₀eq : m₀ = zBUnion hM x₀ y₀ :=
          hM.ext m₀ _ fun z => (hbu₀ z).trans (mem_zBUnion hM x₀ y₀ z).symm
        refine ⟨q₀, hq₀s, fun q hqs => ?_⟩
        rcases (mem_zProd hM μ μ q).mp ((hdom q).mpr (hs q hqs)) with ⟨x, y, hx, hy, rfl⟩
        rw [hq₀eq]
        refine (happ _ _).mpr ⟨x₀, y₀, x, y, hx₀μ, hy₀μ, hx, hy, rfl, rfl,
          (hgl_iff x₀ y₀ x y hx₀μ hy₀μ hx hy).mpr ?_⟩
        rcases hm₀min _ ((hsm _).mpr ⟨hmax_mem x y hx hy, x, y, _, hqs,
            isOrderedPair_zOPair hM x y, mem_zBUnion hM x y⟩) with hme | hmlt
        · rcases hx₀min x ((hsx x).mpr ⟨hx, y, _, hqs, isOrderedPair_zOPair hM x y,
              fun z => hme ▸ mem_zBUnion hM x y z⟩) with rfl | hxlt
          · rcases hy₀min y ((hsy y).mpr ⟨hy, _, hqs, isOrderedPair_zOPair hM x₀ y,
                fun z => hme ▸ mem_zBUnion hM x₀ y z⟩) with rfl | hylt
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨hm₀eq.symm.trans hme, Or.inr ⟨rfl, hylt⟩⟩)
          · exact Or.inr (Or.inr ⟨hm₀eq.symm.trans hme, Or.inl hxlt⟩)
        · exact Or.inr (Or.inl (hm₀eq ▸ hmlt))
    rcases rwo_exists_iso hM hrwo with ⟨θ, f, hif⟩
    have hbij := rwoIso_isBij hM hrwo hdom hif
    rcases ord_trichotomy hM hif.1 hμ with hlt | rfl | hgt
    · exact embeds_trans hM (embeds_of_equinum ⟨f, hbij⟩)
        (isInj_of_subset hM fun z hz => hμ.1 θ z hz hlt)
    · exact embeds_of_equinum ⟨f, hbij⟩
    · exfalso
      rcases hif.2.2.2.1 μ hgt with ⟨q, hqr, hfqμ⟩
      rcases (mem_zProd hM μ μ q).mp ((hdom q).mpr hqr) with ⟨x, y, hx, hy, rfl⟩
      let m := zBUnion hM x y
      have hmμ : E m μ := hmax_mem x y hx hy
      have hγ_mem : ∀ ξ, E ξ μ → ∃ p', E p' (zProd hM (zSucc hM m) (zSucc hM m)) ∧
          App E f p' ξ := by
        intro ξ hξμ
        rcases hif.2.2.2.1 ξ (hif.1.1 μ ξ hξμ hgt) with ⟨p', hp'r, hfp'⟩
        rcases (mem_zProd hM μ μ p').mp ((hdom p').mpr hp'r) with ⟨u, v, hu, hv, rfl⟩
        have ⟨hlt, hne⟩ := (hif.2.2.2.2 _ _ ξ μ hp'r hqr hfp' hfqμ).mpr hξμ
        rcases (happ _ _).mp hlt with ⟨u', v', x', y', _, _, _, _, e1, e2, hgl⟩
        rcases zOPair_inj hM e1 with ⟨rfl, rfl⟩; rcases zOPair_inj hM e2 with ⟨rfl, rfl⟩
        have hmle : E (zBUnion hM u v) m ∨ zBUnion hM u v = m := by
          rcases (hgl_iff u v x y hu hv hx hy).mp hgl with ⟨rfl, rfl⟩ | h | ⟨he, _⟩
          · exact False.elim (hne rfl)
          · exact Or.inl h
          · exact Or.inr he
        have hmem_γ : ∀ w, IsOrdinal E w → IsSubset E w (zBUnion hM u v) → E w (zSucc hM m) := by
          intro w ow hsub
          rw [mem_zSucc hM]
          rcases (ord_le_iff_subset hM ow (ord_mem_ord hμ (hmax_mem u v hu hv))).mp hsub with
            h1 | rfl
          · exact hmle.elim (fun h2 => Or.inl ((ord_mem_ord hμ hmμ).1 _ w h1 h2))
              (fun h2 => Or.inl (h2 ▸ h1))
          · exact hmle
        exact ⟨_, (opair_mem_zProd hM).mpr
          ⟨hmem_γ u (ord_mem_ord hμ hu) fun z hz => (mem_zBUnion hM u v z).mpr (Or.inl hz),
           hmem_γ v (ord_mem_ord hμ hv) fun z hz => (mem_zBUnion hM u v z).mpr (Or.inr hz)⟩, hfp'⟩
      rcases zf_mkFunc hM ![f] μ (zProd hM (zSucc hM m) (zSucc hM m)) (fo_app 2 0 1) hγ_mem
          (fun ξ _ p₁ p₂ _ _ h1 h2 => by
            have hd1 : E p₁ dom := by
              rcases hif.2.1 _ ((app_iff hM f p₁ ξ).mp h1) with ⟨a, _, ha, _, hop⟩
              exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ (hdom a).mpr ha
            have hd2 : E p₂ dom := by
              rcases hif.2.1 _ ((app_iff hM f p₂ ξ).mp h2) with ⟨a, _, ha, _, hop⟩
              exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ (hdom a).mpr ha
            exact hbij.1.2 p₁ p₂ ξ hd1 hd2 h1 h2)
        with ⟨g, hg, hgspec⟩
      have hginj : Embeds E μ (zProd hM (zSucc hM m) (zSucc hM m)) :=
        ⟨g, hg, fun ξ₁ ξ₂ p' h1 h2 ha1 ha2 => by
          have hp1 := ((hgspec ξ₁ p' h1).mp ha1).2
          have hp2 := ((hgspec ξ₂ p' h2).mp ha2).2
          have hpr : App E r p' p' := by
            rcases hif.2.1 _ ((app_iff hM f p' ξ₁).mp hp1) with ⟨a, _, ha, _, hop⟩
            exact (zOPair_inj hM (eq_zOPair hM hop).symm).1 ▸ ha
          exact (hif.2.2.1 p' hpr).2 ξ₁ ξ₂ hp1 hp2⟩
      have hμinf : IsInfiniteSet E μ := isInfinite_of_omega_embeds hM (isInj_of_subset hM hωμ)
      by_cases hγfin : IsFiniteSet E (zSucc hM m)
      · rcases hγfin with ⟨n, hn, hγn⟩
        exact hμinf (isFinite_of_embeds hM
          (embeds_trans hM hginj (embeds_of_equinum (zProd_congr hM hγn hγn)))
          (isFinite_nat_prod hM hn hn))
      · have hγord : IsOrdinal E (zSucc hM m) := ord_succ hM (ord_mem_ord hμ hmμ)
        have hγμ : E (zSucc hM m) μ := by
          rcases ord_succ_le_of_mem hM (ord_mem_ord hμ hmμ) hμ hmμ with hlt | heq
          · exact hlt
          · exfalso
            have hm_inf : IsInfiniteSet E m := fun hmf =>
              hγfin (isFinite_of_embeds hM (embeds_zSucc_zSum_zOne hM m)
                (isFinite_zSum hM hmf ⟨zOne hM, isNatOrd_one hM, equinum_refl hM _⟩))
            exact hμi.2 m hmμ (heq ▸ embeds_trans hM (embeds_zSucc_zSum_zOne hM m)
              (embeds_of_equinum (zSum_zOne_equinum hM
                (omega_embeds_of_infinite_ord hM (ord_mem_ord hμ hmμ) hm_inf))))
        rcases exists_initialOrd_equinum hM hγord with ⟨ν, hνi, hνle, hγν⟩
        have hνμ : E ν μ := hνle.elim (fun h1 => hμ.1 _ ν h1 hγμ) (fun h1 => h1 ▸ hγμ)
        have hνinf : IsInfiniteSet E ν :=
          isInfinite_of_embeds hM hγfin (embeds_of_equinum hγν)
        have hνp : Equinumerous E (zProd hM ν ν) ν :=
          ih ν hνμ hνi (omega_subset_of_infinite_ord hM hνi.1 hνinf)
            (zProd hM ν ν) (hprod_char ν)
        exact hμi.2 ν hνμ (embeds_trans hM hginj
          (embeds_of_equinum (equinum_trans hM (zProd_congr hM hγν hγν) hνp)))
  rcases exists_initialOrd_equinum hM hα with ⟨κ, hκi, _, hακ⟩
  have hκinf : IsInfiniteSet E κ := isInfinite_of_embeds hM hinf (embeds_of_equinum hακ)
  exact equinum_trans hM (zProd_congr hM hακ hακ)
    (equinum_trans hM (hinit_all κ hκi.1 hκi (omega_subset_of_infinite_ord hM hκi.1 hκinf))
      (equinum_symm hM hακ))

lemma inf_ord_zSum_self (hM : IsZFModel E) {α : V}
    (hα : IsOrdinal E α) (hinf : IsInfiniteSet E α) :
    Equinumerous E (zSum hM α α) α :=
  zSum_self_of_prod_self hM
    (embeds_zTwo_of_omega hM (omega_embeds_of_infinite_ord hM hα hinf))
    (inf_ord_zProd_self hM hα hinf)

lemma inf_ord_zHartogs_embeds_pow_pow (hM : IsZFModel E) {α : V}
    (hα : IsOrdinal E α) (hinf : IsInfiniteSet E α) :
    Embeds E (zHartogs hM α) (zPow hM (zPow hM α)) :=
  embeds_trans hM (zHartogs_embeds_pow_pow_prod hM α)
    (embeds_of_equinum (zPow_congr hM (zPow_congr hM (inf_ord_zProd_self hM hα hinf))))

end Hartogs

/-! ## Section 5: Cumulative hierarchy `V_α`, rank, Scott's trick, and set-form exponential rule -/

section ScottTrick

variable {V : Type u} {E : V → V → Prop}

lemma vnStage_unique (hM : IsZFModel E) {α v₁ v₂ : V}
    (h1 : IsVonNeumannStage E α v₁) (h2 : IsVonNeumannStage E α v₂) : v₁ = v₂ := by
  have hα := h1.1
  rcases h1.2 with ⟨s₁, rng₁, g₁, hs₁, hg₁, ha₁, hrec₁⟩
  rcases h2.2 with ⟨s₂, rng₂, g₂, hs₂, hg₂, ha₂, hrec₂⟩
  have es1 := eq_zSucc hM hs₁; subst es1
  have es2 := eq_zSucc hM hs₂; subst es2
  have hagree : ∀ β, IsOrdinal E β → E β (zSucc hM α) →
      ∀ u₁ u₂, App E g₁ β u₁ → App E g₂ β u₂ → u₁ = u₂ := by
    have hQ : FODef E (k := 4) (fun e =>
        E (e 0) (e 1) → ∀ u₁ u₂, App E (e 2) (e 0) u₁ → App E (e 3) (e 0) u₂ → u₁ = u₂) :=
      fo_imp (fo_mem 0 1) (fo_all (fo_all (fo_imp (fo_app 4 2 1)
        (fo_imp (fo_app 5 2 0) (fo_eq 1 0)))))
    intro β hβ
    refine ord_ind_fo hM ![zSucc hM α, g₁, g₂] hQ (fun δ _ ih hδs u₁ u₂ hu₁ hu₂ => ?_) β hβ
    change E δ (zSucc hM α) at hδs
    change App E g₁ δ u₁ at hu₁; change App E g₂ δ u₂ at hu₂
    have hγs : ∀ γ, E γ δ → E γ (zSucc hM α) :=
      fun γ hγ => (ord_succ hM hα).1 δ γ hγ hδs
    refine hM.ext u₁ u₂ fun z => ?_
    rw [hrec₁ δ u₁ hδs hu₁ z, hrec₂ δ u₂ hδs hu₂ z]
    constructor
    · rintro ⟨γ, w₁, hγδ, hw₁, hsub⟩
      have hw₂ := zEval_app hg₂ (hγs γ hγδ)
      have heq : w₁ = zEval hg₂ (hγs γ hγδ) := ih γ hγδ (hγs γ hγδ) w₁ _ hw₁ hw₂
      exact ⟨γ, zEval hg₂ (hγs γ hγδ), hγδ, hw₂, heq ▸ hsub⟩
    · rintro ⟨γ, w₂, hγδ, hw₂, hsub⟩
      have hw₁ := zEval_app hg₁ (hγs γ hγδ)
      have heq : zEval hg₁ (hγs γ hγδ) = w₂ := ih γ hγδ (hγs γ hγδ) _ w₂ hw₁ hw₂
      exact ⟨γ, zEval hg₁ (hγs γ hγδ), hγδ, hw₁, heq.symm ▸ hsub⟩
  exact hagree α hα ((mem_zSucc hM α α).mpr (Or.inr rfl)) v₁ v₂ ha₁ ha₂

lemma vnStage_restrict (hM : IsZFModel E) {α s rng g β vb : V}
    (hα : IsOrdinal E α) (hs : IsSuccSet E α s) (hg : IsFunc E g s rng)
    (hrec : ∀ ξ vξ, E ξ s → App E g ξ vξ →
      ∀ z, E z vξ ↔ ∃ γ vg, E γ ξ ∧ App E g γ vg ∧ IsSubset E z vg)
    (hβ : E β α) (hgb : App E g β vb) : IsVonNeumannStage E β vb := by
  have oβ := ord_mem_ord hα hβ
  have hsub_s : IsSubset E (zSucc hM β) s := fun ξ hξ => (hs ξ).mpr (Or.inl
    (((mem_zSucc hM β ξ).mp hξ).elim (fun h => hα.1 β ξ h hβ) (fun h => h ▸ hβ)))
  rcases zf_mkFunc hM ![g] (zSucc hM β) rng (fo_app 2 1 0)
      (fun ξ hξ => ⟨zEval hg (hsub_s ξ hξ), zEval_mem hg (hsub_s ξ hξ),
        zEval_app hg (hsub_s ξ hξ)⟩)
      (fun ξ hξ u₁ u₂ _ _ h1 h2 => (hg.2 ξ (hsub_s ξ hξ)).2 u₁ u₂ h1 h2)
    with ⟨g', hg', hg's⟩
  have hβ' : E β (zSucc hM β) := (mem_zSucc hM β β).mpr (Or.inr rfl)
  have hvbm : E vb rng := app_eq_zEval hg (hsub_s β hβ') hgb ▸ zEval_mem hg (hsub_s β hβ')
  refine ⟨oβ, zSucc hM β, rng, g', isSuccSet_zSucc hM β, hg',
    (hg's β vb hβ').mpr ⟨hvbm, hgb⟩, fun ξ vξ hξ hgvξ w => ?_⟩
  refine (hrec ξ vξ (hsub_s ξ hξ) ((hg's ξ vξ hξ).mp hgvξ).2 w).trans
    (exists_congr fun ζ => exists_congr fun vζ => and_congr_right fun hζξ =>
      and_congr_left fun _ => ?_)
  have hζs : E ζ (zSucc hM β) := (ord_succ hM oβ).1 ξ ζ hζξ hξ
  refine ⟨fun h => ?_, fun h => ((hg's ζ vζ hζs).mp h).2⟩
  have hvζm : E vζ rng := app_eq_zEval hg (hsub_s ζ hζs) h ▸ zEval_mem hg (hsub_s ζ hζs)
  exact (hg's ζ vζ hζs).mpr ⟨hvζm, h⟩

lemma vnStage_exists (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) :
    ∃ v : V, IsVonNeumannStage E α v := by
  refine ord_ind_fo hM ![] (fo_ex (fo_vnStage 1 0)) (fun δ hδ ih => ?_) α hα
  have hih : ∀ γ, E γ δ → ∃ v, IsVonNeumannStage E γ v := ih
  rcases zf_rep hM ![] δ (fo_vnStage 1 0)
      (fun _ _ _ _ h1 h2 => vnStage_unique hM h1 h2) with ⟨prev, hprev⟩
  have hPowStage : FODef E (k := 2) (fun e =>
      ∃ vg, IsVonNeumannStage E (e 1) vg ∧ ∀ z, E z (e 0) ↔ IsSubset E z vg) :=
    fo_ex (fo_and (fo_vnStage 2 0) (fo_all (fo_iff (fo_mem 0 2) (fo_subset 0 1))))
  rcases zf_rep hM ![] δ hPowStage
      (fun _ _ p₁ p₂ ⟨w₁, hs1, hp1⟩ ⟨w₂, hs2, hp2⟩ => by
        have hw := vnStage_unique hM hs1 hs2; subst hw
        exact hM.ext p₁ p₂ fun z => (hp1 z).trans (hp2 z).symm)
    with ⟨pows, hpows⟩
  let vδ := zSUnion hM pows
  have hvδ : ∀ z, E z vδ ↔ ∃ γ vg, E γ δ ∧ IsVonNeumannStage E γ vg ∧ IsSubset E z vg := by
    intro z; rw [mem_zSUnion hM]
    constructor
    · rintro ⟨p, hzp, hpp⟩
      rcases (hpows p).mp hpp with ⟨γ, hγδ, vg, hvg, hp⟩
      exact ⟨γ, vg, hγδ, hvg, (hp z).mp hzp⟩
    · rintro ⟨γ, vg, hγδ, hvg, hsub⟩
      exact ⟨zPow hM vg, (mem_zPow hM vg z).mpr hsub,
        (hpows _).mpr ⟨γ, hγδ, vg, hvg, mem_zPow hM vg⟩⟩
  let s := zSucc hM δ
  let rng := zBUnion hM prev (zSng hM vδ)
  have hGF : FODef E (k := 4) (fun e =>
      (E (e 1) (e 2) ∧ IsVonNeumannStage E (e 1) (e 0)) ∨
      (e 1 = e 2 ∧ e 0 = e 3)) :=
    fo_or (fo_and (fo_mem 1 2) (fo_vnStage 1 0)) (fo_and (fo_eq 1 2) (fo_eq 0 3))
  rcases zf_mkFunc hM ![δ, vδ] s rng hGF
      (fun β hβs => by
        rcases (mem_zSucc hM δ β).mp hβs with hβδ | rfl
        · rcases hih β hβδ with ⟨vb, hvb⟩
          exact ⟨vb, (mem_zBUnion hM _ _ vb).mpr (Or.inl ((hprev vb).mpr ⟨β, hβδ, hvb⟩)),
            Or.inl ⟨hβδ, hvb⟩⟩
        · exact ⟨vδ, (mem_zBUnion hM _ _ vδ).mpr (Or.inr ((mem_zSng hM vδ vδ).mpr rfl)),
            Or.inr ⟨rfl, rfl⟩⟩)
      (fun γ _ u₁ u₂ _ _ h1 h2 => by
        rcases h1 with ⟨hm1, hv1⟩ | ⟨he1, eu1⟩ <;> rcases h2 with ⟨hm2, hv2⟩ | ⟨he2, eu2⟩
        · exact vnStage_unique hM hv1 hv2
        · have he2' : γ = δ := he2; exact False.elim (mem_irrefl hM δ (he2' ▸ hm1))
        · have he1' : γ = δ := he1; exact False.elim (mem_irrefl hM δ (he1' ▸ hm2))
        · exact eu1.trans eu2.symm)
    with ⟨g, hg, hgspec⟩
  have hg_lt : ∀ γ vg, E γ δ → (App E g γ vg ↔ IsVonNeumannStage E γ vg) := by
    intro γ vg hγδ
    have hγs : E γ s := (mem_zSucc hM δ γ).mpr (Or.inl hγδ)
    refine (hgspec γ vg hγs).trans ⟨fun ⟨_, h⟩ => ?_, fun hvg =>
      ⟨(mem_zBUnion hM _ _ vg).mpr (Or.inl ((hprev vg).mpr ⟨γ, hγδ, hvg⟩)), Or.inl ⟨hγδ, hvg⟩⟩⟩
    rcases h with ⟨_, hvg⟩ | ⟨he, _⟩
    · exact hvg
    · change γ = δ at he; exact False.elim (mem_irrefl hM δ (he ▸ hγδ))
  have hδs : E δ s := (mem_zSucc hM δ δ).mpr (Or.inr rfl)
  have hgvδ : App E g δ vδ := (hgspec δ vδ hδs).mpr
    ⟨(mem_zBUnion hM _ _ vδ).mpr (Or.inr ((mem_zSng hM vδ vδ).mpr rfl)), Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨vδ, hδ, s, rng, g, isSuccSet_zSucc hM δ, hg, hgvδ, fun β vb hβs hgb z => ?_⟩
  rcases (mem_zSucc hM δ β).mp hβs with hβδ | rfl
  · have hvb : IsVonNeumannStage E β vb := (hg_lt β vb hβδ).mp hgb
    rcases hvb.2 with ⟨sb, rngb, gb, hsb, hgb_fn, hab, hrecb⟩
    refine (hrecb β vb ((hsb β).mpr (Or.inr rfl)) hab z).trans
      (exists_congr fun γ => exists_congr fun vg => and_congr_right fun hγβ =>
        and_congr_left fun _ => ?_)
    have hγδ : E γ δ := hδ.1 β γ hγβ hβδ
    have oβ := ord_mem_ord hδ hβδ
    refine ⟨fun h => (hg_lt γ vg hγδ).mpr (vnStage_restrict hM oβ hsb hgb_fn hrecb hγβ h),
      fun h => ?_⟩
    have hgb' := zEval_app hgb_fn ((hsb γ).mpr (Or.inl hγβ))
    have heq := vnStage_unique hM ((hg_lt γ vg hγδ).mp h)
      (vnStage_restrict hM oβ hsb hgb_fn hrecb hγβ hgb')
    exact heq.symm ▸ hgb'
  · have hveq : vb = vδ := (hg.2 β hδs).2 vb vδ hgb hgvδ; subst hveq
    exact (hvδ z).trans (exists_congr fun γ => exists_congr fun vg =>
      and_congr_right fun hγδ => and_congr_left fun _ => (hg_lt γ vg hγδ).symm)

noncomputable def zVN (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) : V :=
  Classical.choose (vnStage_exists hM hα)

lemma zVN_spec (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) :
    IsVonNeumannStage E α (zVN hM hα) :=
  Classical.choose_spec (vnStage_exists hM hα)

lemma mem_zVN (hM : IsZFModel E) {α : V} (hα : IsOrdinal E α) (z : V) :
    E z (zVN hM hα) ↔ ∃ (β : V) (hβ : E β α), IsSubset E z (zVN hM (ord_mem_ord hα hβ)) := by
  rcases (zVN_spec hM hα).2 with ⟨s, rng, g, hs, hg, ha, hrec⟩
  rw [hrec α (zVN hM hα) ((hs α).mpr (Or.inr rfl)) ha z]
  constructor
  · rintro ⟨β, vb, hβ, hgb, hsub⟩
    have heq := vnStage_unique hM (vnStage_restrict hM hα hs hg hrec hβ hgb)
      (zVN_spec hM (ord_mem_ord hα hβ))
    exact ⟨β, hβ, heq ▸ hsub⟩
  · rintro ⟨β, hβ, hsub⟩
    have hgb := zEval_app hg ((hs β).mpr (Or.inl hβ))
    have heq := vnStage_unique hM (vnStage_restrict hM hα hs hg hrec hβ hgb)
      (zVN_spec hM (ord_mem_ord hα hβ))
    exact ⟨β, _, hβ, hgb, heq.symm ▸ hsub⟩

lemma zVN_mono (hM : IsZFModel E) {α β : V} (hα : IsOrdinal E α) (hβ : IsOrdinal E β)
    (h : E β α ∨ β = α) : IsSubset E (zVN hM hβ) (zVN hM hα) := by
  rcases h with hβα | rfl
  · intro z hz
    rcases (mem_zVN hM hβ z).mp hz with ⟨γ, hγβ, hsub⟩
    exact (mem_zVN hM hα z).mpr ⟨γ, hα.1 β γ hγβ hβα, hsub⟩
  · exact fun _ hz => hz

/-- Transitive closure `TC(x)` via finite iteration of union on `ω`. -/
def IsTCSeq (E : V → V → Prop) (x n g : V) : Prop :=
  ∃ s rng, IsSuccSet E n s ∧ IsFunc E g s rng ∧
    (∀ z, (∀ w, ¬ E w z) → App E g z x) ∧
    ∀ k sk uk usk, E k n → IsSuccSet E k sk → App E g k uk → App E g sk usk →
      ∀ w, E w usk ↔ ∃ y, E w y ∧ E y uk

lemma fo_isTCSeq {k : ℕ} (x n g : Fin k) :
    FODef E (fun env => IsTCSeq E (env x) (env n) (env g)) :=
  fo_ex (fo_ex (fo_and (fo_succSet n.succ.succ 1) (fo_and (fo_isFunc g.succ.succ 1 0)
    (fo_and
      (fo_all (fo_imp (fo_all (fo_not (fo_mem 0 1))) (fo_app g.succ.succ.succ 0 x.succ.succ.succ)))
      (fo_all (fo_all (fo_all (fo_all (fo_imp (fo_mem 3 n.succ.succ.succ.succ.succ.succ)
        (fo_imp (fo_succSet 3 2) (fo_imp (fo_app g.succ.succ.succ.succ.succ.succ 3 1)
          (fo_imp (fo_app g.succ.succ.succ.succ.succ.succ 2 0)
            (fo_all (fo_iff (fo_mem 0 1)
              (fo_ex (fo_and (fo_mem 1 0) (fo_mem 0 3)))))))))))))))))

lemma tcSeq_unique (hM : IsZFModel E) {x n₁ n₂ g₁ g₂ : V}
    (hn₁ : IsNatOrdinal E n₁) (hn₂ : IsNatOrdinal E n₂)
    (h1 : IsTCSeq E x n₁ g₁) (h2 : IsTCSeq E x n₂ g₂) :
    ∀ k, IsNatOrdinal E k → E k (zSucc hM n₁) → E k (zSucc hM n₂) →
      ∀ v₁ v₂, App E g₁ k v₁ → App E g₂ k v₂ → v₁ = v₂ := by
  rcases h1 with ⟨s₁, _, hs₁, hg₁, h0₁, hr₁⟩
  rcases h2 with ⟨s₂, _, hs₂, hg₂, h0₂, hr₂⟩
  have es1 := eq_zSucc hM hs₁; subst es1
  have es2 := eq_zSucc hM hs₂; subst es2
  have hP : FODef E (k := 5) (fun e =>
      E (e 0) (e 1) → E (e 0) (e 2) →
        ∀ v₁ v₂, App E (e 3) (e 0) v₁ → App E (e 4) (e 0) v₂ → v₁ = v₂) :=
    fo_imp (fo_mem 0 1) (fo_imp (fo_mem 0 2)
      (fo_all (fo_all (fo_imp (fo_app 5 2 1) (fo_imp (fo_app 6 2 0) (fo_eq 1 0))))))
  refine nat_ind_fo hM ![zSucc hM n₁, zSucc hM n₂, g₁, g₂] hP ?_ ?_
  · intro hm1 hm2 v₁ v₂ a1 a2
    change E (zEmpty hM) (zSucc hM n₁) at hm1
    change E (zEmpty hM) (zSucc hM n₂) at hm2
    exact ((hg₁.2 _ hm1).2 v₁ x a1 (h0₁ _ (mem_zEmpty hM))).trans
      ((hg₂.2 _ hm2).2 x v₂ (h0₂ _ (mem_zEmpty hM)) a2)
  · intro j _ ih hm1 hm2 v₁ v₂ a1 a2
    change E (zSucc hM j) (zSucc hM n₁) at hm1
    change E (zSucc hM j) (zSucc hM n₂) at hm2
    have hjn₁ : E j n₁ := ((mem_zSucc hM n₁ _).mp hm1).elim
      (fun h => hn₁.1.1 _ j ((mem_zSucc hM j j).mpr (Or.inr rfl)) h)
      (fun h => h ▸ (mem_zSucc hM j j).mpr (Or.inr rfl))
    have hjn₂ : E j n₂ := ((mem_zSucc hM n₂ _).mp hm2).elim
      (fun h => hn₂.1.1 _ j ((mem_zSucc hM j j).mpr (Or.inr rfl)) h)
      (fun h => h ▸ (mem_zSucc hM j j).mpr (Or.inr rfl))
    have hj1 : E j (zSucc hM n₁) := (mem_zSucc hM n₁ j).mpr (Or.inl hjn₁)
    have hj2 : E j (zSucc hM n₂) := (mem_zSucc hM n₂ j).mpr (Or.inl hjn₂)
    have eu : zEval hg₁ hj1 = zEval hg₂ hj2 :=
      ih hj1 hj2 _ _ (zEval_app hg₁ hj1) (zEval_app hg₂ hj2)
    refine hM.ext v₁ v₂ fun w => ?_
    rw [hr₁ j (zSucc hM j) _ v₁ hjn₁ (isSuccSet_zSucc hM j) (zEval_app hg₁ hj1) a1 w,
        hr₂ j (zSucc hM j) _ v₂ hjn₂ (isSuccSet_zSucc hM j) (zEval_app hg₂ hj2) a2 w, eu]

lemma tcSeq_exists (hM : IsZFModel E) (x : V) {n : V} (hn : IsNatOrdinal E n) :
    ∃ g : V, IsTCSeq E x n g := by
  refine nat_ind_fo hM ![x] (fo_ex (fo_isTCSeq 2 1 0)) ?_ ?_ n hn
  · rcases zf_mkFunc hM ![x] (zSucc hM (zEmpty hM)) (zSng hM x) (fo_eq 0 2)
        (fun _ _ => ⟨x, (mem_zSng hM x x).mpr rfl, rfl⟩)
        (fun _ _ _ _ _ _ e1 e2 => e1.trans e2.symm)
      with ⟨g, hg, hgs⟩
    refine ⟨g, zSucc hM (zEmpty hM), zSng hM x, isSuccSet_zSucc hM _, hg,
      fun z hz => by
        rw [eq_zEmpty hM hz]
        exact (hgs _ x ((mem_zSucc hM _ _).mpr (Or.inr rfl))).mpr
          ⟨(mem_zSng hM x x).mpr rfl, rfl⟩,
      fun k _ _ _ hk => False.elim (mem_zEmpty hM k hk)⟩
  · intro m _ ih
    rcases ih with ⟨g, s, rng, hs, hg, h0, hrec⟩
    have es := eq_zSucc hM hs; subst es
    have hms : E m (zSucc hM m) := (mem_zSucc hM m m).mpr (Or.inr rfl)
    let next := zSUnion hM (zEval hg hms)
    let s' := zSucc hM (zSucc hM m)
    let rng' := zBUnion hM rng (zSng hM next)
    have hExt : FODef E (k := 5) (fun e =>
        (E (e 1) (e 3) ∧ App E (e 2) (e 1) (e 0)) ∨
        (e 1 = e 3 ∧ e 0 = e 4)) :=
      fo_or (fo_and (fo_mem 1 3) (fo_app 2 1 0)) (fo_and (fo_eq 1 3) (fo_eq 0 4))
    rcases zf_mkFunc hM ![g, zSucc hM m, next] s' rng' hExt
        (fun k hk => by
          rcases (mem_zSucc hM (zSucc hM m) k).mp hk with hks | rfl
          · exact ⟨zEval hg hks, (mem_zBUnion hM _ _ _).mpr (Or.inl (zEval_mem hg hks)),
              Or.inl ⟨hks, zEval_app hg hks⟩⟩
          · exact ⟨next, (mem_zBUnion hM _ _ _).mpr (Or.inr ((mem_zSng hM _ _).mpr rfl)),
              Or.inr ⟨rfl, rfl⟩⟩)
        (fun k _ u₁ u₂ _ _ h1 h2 => by
          rcases h1 with ⟨hm1, a1⟩ | ⟨e1, eu1⟩ <;> rcases h2 with ⟨hm2, a2⟩ | ⟨e2, eu2⟩
          · exact (hg.2 k hm1).2 u₁ u₂ a1 a2
          · change k = zSucc hM m at e2; exact False.elim (mem_irrefl hM _ (e2 ▸ hm1))
          · change k = zSucc hM m at e1; exact False.elim (mem_irrefl hM _ (e1 ▸ hm2))
          · exact eu1.trans eu2.symm)
      with ⟨g', hg', hg's⟩
    have hg'_old : ∀ k u, E k (zSucc hM m) → (App E g' k u ↔ App E g k u) := by
      intro k u hks
      have hks' : E k s' := (mem_zSucc hM _ k).mpr (Or.inl hks)
      refine (hg's k u hks').trans ⟨fun ⟨_, h⟩ => ?_, fun ha =>
        ⟨(mem_zBUnion hM _ _ u).mpr (Or.inl (app_eq_zEval hg hks ha ▸ zEval_mem hg hks)),
          Or.inl ⟨hks, ha⟩⟩⟩
      rcases h with ⟨_, ha⟩ | ⟨he, _⟩
      · exact ha
      · change k = zSucc hM m at he; exact False.elim (mem_irrefl hM _ (he ▸ hks))
    have h0m : E (zEmpty hM) (zSucc hM m) :=
      ord_zero_mem_of_ne hM (ord_succ hM ‹IsNatOrdinal E m›.1)
        (fun h => mem_zEmpty hM m (h.symm ▸ hms))
    refine ⟨g', s', rng', isSuccSet_zSucc hM _, hg',
      fun z hz => by rw [eq_zEmpty hM hz]; exact (hg'_old _ x h0m).mpr (h0 _ (mem_zEmpty hM)),
      fun k sk uk usk hk hsk hak hask => ?_⟩
    have esk := eq_zSucc hM hsk; subst esk
    rcases (mem_zSucc hM m k).mp hk with hkm | rfl
    · have hsk_s : E (zSucc hM k) (zSucc hM m) := by
        rcases ord_succ_le_of_mem hM (isNatOrd_of_mem ‹IsNatOrdinal E m› hkm).1
            ‹IsNatOrdinal E m›.1 hkm with h | h
        · exact (mem_zSucc hM m _).mpr (Or.inl h)
        · exact (mem_zSucc hM m _).mpr (Or.inr h)
      exact hrec k (zSucc hM k) uk usk hkm (isSuccSet_zSucc hM k)
        ((hg'_old k uk hk).mp hak) ((hg'_old _ usk hsk_s).mp hask)
    · have euk : uk = zEval hg hms := app_eq_zEval hg hms ((hg'_old k uk hms).mp hak)
      have htop : E (zSucc hM k) s' := (mem_zSucc hM _ _).mpr (Or.inr rfl)
      have hgn : App E g' (zSucc hM k) next := (hg's _ next htop).mpr
        ⟨(mem_zBUnion hM _ _ _).mpr (Or.inr ((mem_zSng hM _ _).mpr rfl)), Or.inr ⟨rfl, rfl⟩⟩
      have eusk : usk = next := (hg'.2 _ htop).2 usk next hask hgn
      rw [euk, eusk]; exact mem_zSUnion hM _

lemma exists_transitive_superset (hM : IsZFModel E) (x : V) :
    ∃ t : V, E x t ∧ IsTransitiveSet E t := by
  let sx := zSng hM x
  have hF : FODef E (k := 3) (fun e => ∃ g, IsTCSeq E (e 2) (e 1) g ∧ App E g (e 1) (e 0)) :=
    fo_ex (fo_and (fo_isTCSeq 3 2 0) (fo_app 0 2 1))
  rcases zf_rep hM ![sx] (zOmega hM) hF
      (fun n hn v₁ v₂ ⟨g₁, h1, a1⟩ ⟨g₂, h2, a2⟩ => by
        have hnn := (mem_zOmega hM n).mp hn
        have hns := (mem_zSucc hM n n).mpr (Or.inr rfl)
        exact tcSeq_unique hM hnn hnn h1 h2 n hnn hns hns v₁ v₂ a1 a2)
    with ⟨iters, hiters⟩
  refine ⟨zSUnion hM iters, ?_, fun y z hzy hyt => ?_⟩
  · have h0 := isNatOrd_zero hM
    rcases tcSeq_exists hM sx h0 with ⟨g, hg⟩
    rcases hg with ⟨s, rng, hs, hgf, hg0, hgr⟩
    exact (mem_zSUnion hM iters x).mpr ⟨sx, (mem_zSng hM x x).mpr rfl,
      (hiters sx).mpr ⟨zEmpty hM, (mem_zOmega hM _).mpr h0, g,
        ⟨s, rng, hs, hgf, hg0, hgr⟩, hg0 _ (mem_zEmpty hM)⟩⟩
  · rcases (mem_zSUnion hM iters y).mp hyt with ⟨un, hyu, hun⟩
    rcases (hiters un).mp hun with ⟨n, hnω, g, hgn, hgun⟩
    have hn := (mem_zOmega hM n).mp hnω
    have hsn := isNatOrd_succ hM hn
    rcases tcSeq_exists hM sx hsn with ⟨g', hg'⟩
    rcases hg' with ⟨s', rng', hs', hg'f, hg'0, hg'r⟩
    have es' := eq_zSucc hM hs'
    have hns' : E n s' := es'.symm ▸ (mem_zSucc hM _ n).mpr
      (Or.inl ((mem_zSucc hM n n).mpr (Or.inr rfl)))
    have hsns' : E (zSucc hM n) s' := es'.symm ▸ (mem_zSucc hM _ _).mpr (Or.inr rfl)
    have hns : E n (zSucc hM n) := (mem_zSucc hM n n).mpr (Or.inr rfl)
    have hns2 : E n (zSucc hM (zSucc hM n)) := (mem_zSucc hM _ n).mpr (Or.inl hns)
    have eun : un = zEval hg'f hns' := tcSeq_unique hM hn hsn hgn
      ⟨s', rng', hs', hg'f, hg'0, hg'r⟩ n hn hns hns2 un _ hgun (zEval_app hg'f hns')
    let usn := zEval hg'f hsns'
    have hzusn : E z usn := (hg'r n (zSucc hM n) _ usn hns (isSuccSet_zSucc hM n)
      (zEval_app hg'f hns') (zEval_app hg'f hsns') z).mpr ⟨y, hzy, eun ▸ hyu⟩
    exact (mem_zSUnion hM iters z).mpr ⟨usn, hzusn, (hiters usn).mpr
      ⟨zSucc hM n, (mem_zOmega hM _).mpr hsn, g',
        ⟨s', rng', hs', hg'f, hg'0, hg'r⟩, zEval_app hg'f hsns'⟩⟩

lemma hasRank_unique (hM : IsZFModel E) {x α₁ α₂ : V}
    (h1 : HasRank E x α₁) (h2 : HasRank E x α₂) : α₁ = α₂ := by
  rcases ord_trichotomy hM h1.1 h2.1 with h | h | h
  · rcases h1.2.1 with ⟨v, hv, hsub⟩
    exact False.elim (h2.2.2 α₁ v h hv hsub)
  · exact h
  · rcases h2.2.1 with ⟨v, hv, hsub⟩
    exact False.elim (h1.2.2 α₂ v h hv hsub)

lemma hasRank_exists (hM : IsZFModel E) (x : V) : ∃ α : V, HasRank E x α := by
  suffices hcov : ∃ α, IsOrdinal E α ∧ ∃ v, IsVonNeumannStage E α v ∧ IsSubset E x v by
    rcases hcov with ⟨α, hα, hv⟩
    rcases ord_min_fo hM ![x] (fo_ex (fo_and (fo_vnStage 1 0) (fo_subset 2 0))) hα hv
      with ⟨m, hm, hmv, hmin⟩
    exact ⟨m, hm, hmv, fun β v hβm hbv hsub => hmin β hβm ⟨v, hbv, hsub⟩⟩
  by_contra hnot
  rcases exists_transitive_superset hM x with ⟨t, hxt, htrans⟩
  rcases zf_sep hM ![] t
      (fo_not (fo_ex (fo_and (fo_ordinal 0) (fo_ex (fo_and (fo_vnStage 1 0) (fo_subset 2 0))))))
    with ⟨bad, hbad⟩
  have hbne : ∃ y, E y bad := ⟨x, (hbad x).mpr ⟨hxt, hnot⟩⟩
  rcases hM.foundation bad hbne with ⟨y, hyb, hymin⟩
  rcases (hbad y).mp hyb with ⟨hyt, hynot⟩
  have hy_rk : ∀ z, E z y → ∃ α, HasRank E z α := by
    intro z hzy
    have hcov : ∃ α, IsOrdinal E α ∧ ∃ v, IsVonNeumannStage E α v ∧ IsSubset E z v :=
      Classical.byContradiction fun hnz =>
        hymin z hzy ((hbad z).mpr ⟨htrans y z hzy hyt, hnz⟩)
    rcases hcov with ⟨α, hα, hv⟩
    rcases ord_min_fo hM ![z] (fo_ex (fo_and (fo_vnStage 1 0) (fo_subset 2 0))) hα hv
      with ⟨m, hm, hmv, hmin⟩
    exact ⟨m, hm, hmv, fun β v hβm hbv hsub => hmin β hβm ⟨v, hbv, hsub⟩⟩
  have hSR : FODef E (k := 2) (fun e => ∃ α, HasRank E (e 1) α ∧ IsSuccSet E α (e 0)) :=
    fo_ex (fo_and (fo_hasRank 2 0) (fo_succSet 0 1))
  rcases zf_rep hM ![] y hSR
      (fun _ _ s₁ s₂ ⟨α₁, r1, hs1⟩ ⟨α₂, r2, hs2⟩ => by
        have e := hasRank_unique hM r1 r2; subst e
        exact (eq_zSucc hM hs1).trans (eq_zSucc hM hs2).symm)
    with ⟨succs, hsuccs⟩
  have hα : IsOrdinal E (zSUnion hM succs) := ord_sUnion hM fun s hs => by
    rcases (hsuccs s).mp hs with ⟨_, _, β, hrβ, hsb⟩
    have es : s = zSucc hM β := eq_zSucc hM hsb
    exact es.symm ▸ ord_succ hM hrβ.1
  refine hynot ⟨zSUnion hM succs, hα, zVN hM hα, zVN_spec hM hα, fun z hzy => ?_⟩
  rcases hy_rk z hzy with ⟨β, hrβ⟩
  have hβα : E β (zSUnion hM succs) := (mem_zSUnion hM succs β).mpr
    ⟨zSucc hM β, (mem_zSucc hM β β).mpr (Or.inr rfl),
      (hsuccs _).mpr ⟨z, hzy, β, hrβ, isSuccSet_zSucc hM β⟩⟩
  rcases hrβ.2.1 with ⟨vb, hvb, hsub⟩
  have evb := vnStage_unique hM hvb (zVN_spec hM (ord_mem_ord hα hβα))
  exact (mem_zVN hM hα z).mpr ⟨β, hβα, evb ▸ hsub⟩

/-- Scott's trick in `ZF`: every set `x` has a unique, nonempty Scott cardinal `|x|`. -/
lemma scottCard_exists (hM : IsZFModel E) (x : V) :
    ∃ κ : V, IsScottCardinalOf E x κ ∧ (∃ y, E y κ) := by
  rcases hasRank_exists hM x with ⟨α₀, hr₀⟩
  rcases ord_min_fo hM ![x] (fo_ex (fo_and (fo_equinum 0 2) (fo_hasRank 0 1)))
      hr₀.1 ⟨x, equinum_refl hM x, hr₀⟩
    with ⟨μ, hμ, ⟨x₀, hx₀eq, hx₀rk⟩, hmin⟩
  have hmin_le : ∀ z β, Equinumerous E z x → HasRank E z β → E μ β ∨ μ = β := by
    intro z β hzeq hzrk
    rcases ord_trichotomy hM hμ hzrk.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hmin β h ⟨z, hzeq, hzrk⟩)
  rcases zf_sep hM ![x, μ] (zPow hM (zVN hM hμ))
      (fo_and (fo_equinum 0 1) (fo_hasRank 0 2)) with ⟨κ, hκ⟩
  have his : IsScottCardinalOf E x κ := by
    intro y; rw [hκ]
    constructor
    · rintro ⟨_, hyeq, hyrk⟩
      exact ⟨hyeq, fun z α β hzeq hyα hzβ =>
        (hasRank_unique hM hyα hyrk).symm ▸ hmin_le z β hzeq hzβ⟩
    · rintro ⟨hyeq, hyle⟩
      rcases hasRank_exists hM y with ⟨α, hyα⟩
      have hαμ : α = μ := by
        rcases hyle x₀ α μ hx₀eq hyα hx₀rk with h1 | h1
        · rcases hmin_le y α hyeq hyα with h2 | h2
          · exact False.elim (mem_asymm hM h1 h2)
          · exact h2.symm
        · exact h1
      subst hαμ
      rcases hyα.2.1 with ⟨v, hv, hsub⟩
      have ev := vnStage_unique hM hv (zVN_spec hM hμ)
      exact ⟨(mem_zPow hM _ y).mpr (ev ▸ hsub), hyeq, hyα⟩
  exact ⟨κ, his, x₀, (his x₀).mpr ⟨hx₀eq, fun z α β hzeq hα hβ =>
    (hasRank_unique hM hα hx₀rk).symm ▸ hmin_le z β hzeq hβ⟩⟩

noncomputable def zScott (hM : IsZFModel E) (x : V) : V :=
  Classical.choose (scottCard_exists hM x)

lemma zScott_spec (hM : IsZFModel E) (x : V) : IsScottCardinalOf E x (zScott hM x) :=
  (Classical.choose_spec (scottCard_exists hM x)).1

lemma zScott_nonempty (hM : IsZFModel E) (x : V) : ∃ y, E y (zScott hM x) :=
  (Classical.choose_spec (scottCard_exists hM x)).2

lemma zScott_eq_iff (hM : IsZFModel E) (a b : V) :
    zScott hM a = zScott hM b ↔ Equinumerous E a b := by
  constructor
  · intro heq
    rcases zScott_nonempty hM a with ⟨y, hya⟩
    have hyb : E y (zScott hM b) := heq ▸ hya
    exact equinum_trans hM (equinum_symm hM ((zScott_spec hM a y).mp hya).1)
      ((zScott_spec hM b y).mp hyb).1
  · intro hab
    refine hM.ext _ _ fun y => (zScott_spec hM a y).trans (Iff.trans ?_ (zScott_spec hM b y).symm)
    exact ⟨fun ⟨h1, h2⟩ => ⟨equinum_trans hM h1 hab,
        fun z α β hzb => h2 z α β (equinum_trans hM hzb (equinum_symm hM hab))⟩,
      fun ⟨h1, h2⟩ => ⟨equinum_trans hM h1 (equinum_symm hM hab),
        fun z α β hza => h2 z α β (equinum_trans hM hza hab)⟩⟩

lemma scottLe_zScott_iff (hM : IsZFModel E) (a b : V) :
    ScottLe E (zScott hM a) (zScott hM b) ↔ Embeds E a b := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    exact (embeds_congr hM ((zScott_spec hM a x).mp hx).1 ((zScott_spec hM b y).mp hy).1).mp hxy
  · intro hab
    rcases zScott_nonempty hM a with ⟨x, hx⟩
    rcases zScott_nonempty hM b with ⟨y, hy⟩
    exact ⟨x, y, hx, hy,
      (embeds_congr hM ((zScott_spec hM a x).mp hx).1 ((zScott_spec hM b y).mp hy).1).mpr hab⟩

lemma isScottTwoPow_zPow (hM : IsZFModel E) (a : V) :
    IsScottTwoPow E (zScott hM a) (zScott hM (zPow hM a)) := by
  rcases zScott_nonempty hM a with ⟨x, hx⟩
  have hxa : Equinumerous E x a := ((zScott_spec hM a x).mp hx).1
  have hfn_pow : Equinumerous E (zFuncSet hM x (zTwo hM)) (zPow hM a) :=
    equinum_trans hM (zFuncSet_zTwo_equinum_zPow hM x) (zPow_congr hM hxa)
  have heq : zScott hM (zFuncSet hM x (zTwo hM)) = zScott hM (zPow hM a) :=
    (zScott_eq_iff hM _ _).mpr hfn_pow
  exact ⟨x, zTwo hM, zFuncSet hM x (zTwo hM), hx, isTwoOrdinal_zTwo hM,
    mem_zFuncSet hM x (zTwo hM), heq ▸ zScott_spec hM _⟩

/-- Set-level translation of `ScottExpRule`: for all infinite sets `a, b ∈ V`,
`𝒫(a) ≈ 𝒫(b) ↔ (a ≤ b < 𝒫(a) ∨ b ≤ a < 𝒫(b))`. -/
lemma zPow_exp_rule (hM : IsZFModel E) (hR : ScottExpRule E) {a b : V}
    (ha : IsInfiniteSet E a) (hb : IsInfiniteSet E b) :
    Equinumerous E (zPow hM a) (zPow hM b) ↔
      (Embeds E a b ∧ CardLt E b (zPow hM a)) ∨
      (Embeds E b a ∧ CardLt E a (zPow hM b)) := by
  have h := hR (zScott hM a) (zScott hM b) (zScott hM (zPow hM a)) (zScott hM (zPow hM b))
    ⟨a, ha, zScott_spec hM a⟩ ⟨b, hb, zScott_spec hM b⟩
    (isScottTwoPow_zPow hM a) (isScottTwoPow_zPow hM b)
  unfold ScottLt at h; unfold CardLt
  simp only [ne_eq, zScott_eq_iff hM, scottLe_zScott_iff hM] at h
  exact h

end ScottTrick

/-! ## Section 6: Proof that `ZF + ScottExpRule` implies the well-ordering theorem and `AC` -/

section MainProof

variable {V : Type u} {E : V → V → Prop}

def NotWellOrd (E : V → V → Prop) (u : V) : Prop :=
  ∀ δ : V, IsOrdinal E δ → ¬ Embeds E u δ

/-- Specker's choice-free dichotomy: if `β` is an infinite ordinal and `u × β ≤ u ⊔ β`,
then `β ≤ u` or `u ≤ β`. -/
lemma specker_dichotomy (hM : IsZFModel E) {u β : V}
    (hβ : IsOrdinal E β) (hβinf : IsInfiniteSet E β)
    (hemb : Embeds E (zProd hM u β) (zSum hM u β)) :
    Embeds E β u ∨ Embeds E u β := by
  rcases hemb with ⟨g, hg, hginj⟩
  by_cases hleft : ∃ x₀, E x₀ u ∧ ∀ η, E η β →
      ∃ x', E x' u ∧ ∃ p, IsOrderedPair E x₀ η p ∧
        ∃ q, IsOrderedPair E (zEmpty hM) x' q ∧ App E g p q
  · rcases hleft with ⟨x₀, _, hx₀⟩
    refine Or.inl ?_
    have hF : FODef E (k := 5) (fun e =>
        ∃ p q, IsOrderedPair E (e 2) (e 1) p ∧ IsOrderedPair E (e 3) (e 0) q ∧ App E (e 4) p q) :=
      fo_ex (fo_ex (fo_and (fo_orderedPair 4 3 1) (fo_and (fo_orderedPair 5 2 0) (fo_app 6 1 0))))
    rcases zf_mkFunc hM ![x₀, zEmpty hM, g] β u hF
        (fun η hη => let ⟨x', hx', p, hp, q, hq, ha⟩ := hx₀ η hη; ⟨x', hx', p, q, hp, hq, ha⟩)
        (fun η hη x₁ x₂ _ _ ⟨p₁, q₁, hp1, hq1, ha1⟩ ⟨p₂, q₂, hp2, hq2, ha2⟩ => by
          have ep : p₁ = p₂ := (eq_zOPair hM hp1).trans (eq_zOPair hM hp2).symm; subst ep
          have hpm : E p₁ (zProd hM u β) :=
            (eq_zOPair hM hp1).symm ▸ (opair_mem_zProd hM).mpr ⟨‹E x₀ u›, hη⟩
          have eqq := (hg.2 p₁ hpm).2 q₁ q₂ ha1 ha2
          exact zInl_inj hM ((eq_zOPair hM hq1).symm.trans (eqq.trans (eq_zOPair hM hq2))))
      with ⟨f, hf, hfs⟩
    refine ⟨f, hf, fun η₁ η₂ x hη1 hη2 h1 h2 => ?_⟩
    rcases ((hfs η₁ x hη1).mp h1).2 with ⟨p₁, q₁, hp1, hq1, ha1⟩
    rcases ((hfs η₂ x hη2).mp h2).2 with ⟨p₂, q₂, hp2, hq2, ha2⟩
    have eqq : q₁ = q₂ := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
    have epp := hginj p₁ p₂ q₁
      ((eq_zOPair hM hp1).symm ▸ (opair_mem_zProd hM).mpr ⟨‹E x₀ u›, hη1⟩)
      ((eq_zOPair hM hp2).symm ▸ (opair_mem_zProd hM).mpr ⟨‹E x₀ u›, hη2⟩) ha1 ha2
    exact (zOPair_inj hM ((eq_zOPair hM hp1).symm.trans (epp.trans (eq_zOPair hM hp2)))).2
  · refine Or.inr ?_
    have hall : ∀ x, E x u → ∃ η, E η β ∧ ∃ ζ, E ζ β ∧
        App E g (zOPair hM x η) (zInr hM ζ) := by
      intro x hxu
      by_contra hno
      refine hleft ⟨x, hxu, fun η hη => ?_⟩
      have hp : E (zOPair hM x η) (zProd hM u β) := (opair_mem_zProd hM).mpr ⟨hxu, hη⟩
      rcases (mem_zSum hM u β (zEval hg hp)).mp (zEval_mem hg hp) with
        ⟨x', hx', he⟩ | ⟨ζ, hζ, he⟩
      · have ha := zEval_app hg hp; rw [he] at ha
        exact ⟨x', hx', _, isOrderedPair_zOPair hM x η, _, isOrderedPair_zOPair hM _ x', ha⟩
      · have ha := zEval_app hg hp; rw [he] at ha
        exact False.elim (hno ⟨η, hη, ζ, hζ, ha⟩)
    -- Map each `x ∈ u` to `(η(x), ζ(x)) ∈ β × β` where `η(x) ∈ β` is least with `g(x, η) ∈ inr β`.
    have hHit : FODef E (k := 5) (fun e =>
        ∃ ζ p q, E ζ (e 2) ∧ IsOrderedPair E (e 1) (e 0) p ∧
          IsOrderedPair E (e 3) ζ q ∧ App E (e 4) p q) :=
      fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 5) (fo_and (fo_orderedPair 4 3 1)
        (fo_and (fo_orderedPair 6 2 0) (fo_app 7 1 0))))))
    have hPair : FODef E (k := 5) (fun e =>
        ∃ η ζ p q, E η (e 2) ∧ E ζ (e 2) ∧ IsOrderedPair E η ζ (e 0) ∧
          IsOrderedPair E (e 1) η p ∧ IsOrderedPair E (e 3) ζ q ∧ App E (e 4) p q ∧
          ∀ η', E η' η → ¬ ∃ ζ' p' q', E ζ' (e 2) ∧ IsOrderedPair E (e 1) η' p' ∧
            IsOrderedPair E (e 3) ζ' q' ∧ App E (e 4) p' q') :=
      fo_ex (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 3 6) (fo_and (fo_mem 2 6)
        (fo_and (fo_orderedPair 3 2 4) (fo_and (fo_orderedPair 5 3 1)
          (fo_and (fo_orderedPair 7 2 0) (fo_and (fo_app 8 1 0)
            (fo_all (fo_imp (fo_mem 0 4) (fo_not
              (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 10) (fo_and (fo_orderedPair 9 3 1)
                (fo_and (fo_orderedPair 11 2 0) (fo_app 12 1 0)))))))))))))))))))
    rcases zf_mkFunc hM ![β, zOne hM, g] u (zProd hM β β) hPair
        (fun x hxu => by
          rcases hall x hxu with ⟨η₀, hη₀, ζ₀, hζ₀, ha₀⟩
          rcases ord_min_fo hM ![x, β, zOne hM, g] hHit (ord_mem_ord hβ hη₀)
              ⟨ζ₀, _, _, hζ₀, isOrderedPair_zOPair hM x η₀, isOrderedPair_zOPair hM _ ζ₀, ha₀⟩
            with ⟨η, _, ⟨ζ, p, q, hζ, hp, hq, ha⟩, hmin⟩
          have hηβ : E η β := by
            rcases ord_trichotomy hM (ord_mem_ord hβ hη₀) ‹IsOrdinal E η› with h | rfl | h
            · exact False.elim (hmin η₀ h ⟨ζ₀, _, _, hζ₀, isOrderedPair_zOPair hM x η₀,
                isOrderedPair_zOPair hM _ ζ₀, ha₀⟩)
            · exact hη₀
            · exact hβ.1 η₀ η h hη₀
          exact ⟨zOPair hM η ζ, (opair_mem_zProd hM).mpr ⟨hηβ, hζ⟩,
            η, ζ, p, q, hηβ, hζ, isOrderedPair_zOPair hM η ζ, hp, hq, ha, hmin⟩)
        (fun x hxu r₁ r₂ _ _
            ⟨η₁, ζ₁, p₁, q₁, hη1, _, hr1, hp1, hq1, ha1, hm1⟩
            ⟨η₂, ζ₂, p₂, q₂, hη2, hζ2, hr2, hp2, hq2, ha2, hm2⟩ => by
          have eη : η₁ = η₂ := by
            rcases ord_trichotomy hM (ord_mem_ord hβ hη1) (ord_mem_ord hβ hη2) with h | h | h
            · exact False.elim (hm2 η₁ h ⟨ζ₁, p₁, q₁, ‹E ζ₁ β›, hp1, hq1, ha1⟩)
            · exact h
            · exact False.elim (hm1 η₂ h ⟨ζ₂, p₂, q₂, hζ2, hp2, hq2, ha2⟩)
          subst eη
          have ep1 := eq_zOPair hM hp1; have ep2 := eq_zOPair hM hp2
          rw [ep1] at ha1; rw [ep2] at ha2
          have eqq := (hg.2 _ ((opair_mem_zProd hM).mpr ⟨hxu, hη1⟩)).2 q₁ q₂ ha1 ha2
          have eζ : ζ₁ = ζ₂ := zInr_inj hM
            ((eq_zOPair hM hq1).symm.trans (eqq.trans (eq_zOPair hM hq2)))
          subst eζ
          exact (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm)
      with ⟨f, hf, hspec⟩
    have hfinj : Embeds E u (zProd hM β β) := ⟨f, hf, fun x₁ x₂ r hx1 hx2 h1 h2 => by
      rcases ((hspec x₁ r hx1).mp h1).2 with ⟨η₁, ζ₁, p₁, q₁, hη1, _, hr1, hp1, hq1, ha1, _⟩
      rcases ((hspec x₂ r hx2).mp h2).2 with ⟨η₂, ζ₂, p₂, q₂, hη2, _, hr2, hp2, hq2, ha2, _⟩
      rcases zOPair_inj hM ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)) with ⟨rfl, rfl⟩
      have eqq : q₁ = q₂ := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
      have epp := hginj p₁ p₂ q₁
        (eq_zOPair hM hp1 ▸ (opair_mem_zProd hM).mpr ⟨hx1, hη1⟩)
        (eq_zOPair hM hp2 ▸ (opair_mem_zProd hM).mpr ⟨hx2, hη2⟩) ha1 ha2
      exact (zOPair_inj hM ((eq_zOPair hM hp1).symm.trans (epp.trans (eq_zOPair hM hp2)))).1⟩
    exact embeds_trans hM hfinj (embeds_of_equinum (inf_ord_zProd_self hM hβ hβinf))

/-- Corollary of Specker's dichotomy: if `u` is not well-orderable with `u ⊔ u ≈ u`,
and `β` is an infinite ordinal with `β ≤ 𝒫(u)`, then `u ⊔ β < 𝒫(u)`. -/
lemma sum_ord_cardLt_pow (hM : IsZFModel E) {u β : V}
    (husum : Equinumerous E (zSum hM u u) u) (huω : Embeds E (zOmega hM) u)
    (hunw : NotWellOrd E u) (hβ : IsOrdinal E β) (hβinf : IsInfiniteSet E β)
    (hβp : Embeds E β (zPow hM u)) : CardLt E (zSum hM u β) (zPow hM u) := by
  have hp_prod : Equinumerous E (zProd hM (zPow hM u) (zPow hM u)) (zPow hM u) :=
    zPow_prod_self_of_sum_self hM husum
  have hp_sum : Equinumerous E (zSum hM (zPow hM u) (zPow hM u)) (zPow hM u) :=
    zSum_self_of_prod_self hM
      (embeds_zTwo_of_omega hM (embeds_trans hM huω (embeds_zPow hM u))) hp_prod
  refine ⟨embeds_trans hM (zSum_embeds hM (embeds_zPow hM u) hβp) (embeds_of_equinum hp_sum),
    fun heq => ?_⟩
  have hmul : Embeds E (zProd hM u β) (zSum hM u β) :=
    embeds_trans hM (zProd_embeds hM (embeds_inl hM u β) (embeds_inr hM u β))
      (embeds_of_equinum (equinum_trans hM (zProd_congr hM heq heq)
        (equinum_trans hM hp_prod (equinum_symm hM heq))))
  rcases specker_dichotomy hM hβ hβinf hmul with hβu | huβ
  · exact not_embeds_zPow_self hM u
      (embeds_trans hM (embeds_of_equinum (equinum_symm hM heq))
        (embeds_trans hM (zSum_embeds hM (embeds_refl hM u) hβu) (embeds_of_equinum husum)))
  · exact hunw β hβ huβ

/-- Choice-free disjoint-slice lemma: if `ω ≤ s` and `s × s ≈ s` and `𝒫(s) ≤ a ⊔ b`,
then either `𝒫(s) ≤ b` (impossible when `b = s`) or there is a family `(A_x)_{x ∈ s}` of pairwise
disjoint nonempty subsets of `a` (giving `s ≤ 𝒫(a)`, and `s ≤ a` whenever `a` is an ordinal). -/
lemma disjoint_slices_of_pow_embeds_sum (hM : IsZFModel E) {s a b : V}
    (hsω : Embeds E (zOmega hM) s) (hsprod : Equinumerous E (zProd hM s s) s)
    (hnb : ¬ Embeds E (zPow hM s) b) (hemb : Embeds E (zPow hM s) (zSum hM a b)) :
    Embeds E s (zPow hM a) ∧ (IsOrdinal E a → Embeds E s a) := by
  rcases hemb with ⟨f, hf, hfinj⟩
  have hpi : Equinumerous E (zProd hM s (zSum hM s (zOne hM))) s :=
    equinum_trans hM (zProd_congr hM (equinum_refl hM s) (zSum_zOne_equinum hM hsω)) hsprod
  rcases hpi with ⟨π, ⟨hπ, hπinj⟩, _⟩
  -- Tagged slice predicate: `InSlice(x, e)` means `e = {π(x, inr 0)} ∪ {π(x, inl y) | y ∈ t}`
  -- for some `t ∈ 𝒫(s)`.
  let InSlice (x e : V) : Prop :=
    ∃ t, E t (zPow hM s) ∧ ∀ w, E w e ↔
      (∃ r p, IsOrderedPair E (zOne hM) (zEmpty hM) r ∧
        IsOrderedPair E x r p ∧ App E π p w) ∨
      (∃ y r p, E y t ∧ IsOrderedPair E (zEmpty hM) y r ∧
        IsOrderedPair E x r p ∧ App E π p w)
  have hInSliceF : FODef E (k := 6) (fun env =>
      ∃ t, E t (env 2) ∧ ∀ w, E w (env 0) ↔
        (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
          IsOrderedPair E (env 1) r p ∧ App E (env 5) p w) ∨
        (∃ y r p, E y t ∧ IsOrderedPair E (env 3) y r ∧
          IsOrderedPair E (env 1) r p ∧ App E (env 5) p w)) :=
    fo_ex (fo_and (fo_mem 0 3) (fo_all (fo_iff (fo_mem 0 2) (fo_or
      (fo_ex (fo_ex (fo_and (fo_orderedPair 8 7 1) (fo_and (fo_orderedPair 5 1 0) (fo_app 9 0 2)))))
      (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 4) (fo_and (fo_orderedPair 8 2 1)
        (fo_and (fo_orderedPair 6 1 0) (fo_app 10 0 3)))))))))))
  let tag := zInr hM (zEmpty hM)
  have htag : E tag (zSum hM s (zOne hM)) := inr_mem_zSum hM ((mem_zOne hM _).mpr rfl)
  have hslice_mk : ∀ x t (hxs : E x s), E t (zPow hM s) →
      ∃ e, E e (zPow hM s) ∧ InSlice x e ∧
        (∀ w, E w e ↔ w = zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩) ∨
          ∃ (y : V) (hy : E y s), E y t ∧
            w = zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hy⟩)) := by
    intro x t hxs htp
    have hEF : FODef E (k := 6) (fun env =>
        (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
          IsOrderedPair E (env 1) r p ∧ App E (env 5) p (env 0)) ∨
        (∃ y r p, E y (env 2) ∧ IsOrderedPair E (env 3) y r ∧
          IsOrderedPair E (env 1) r p ∧ App E (env 5) p (env 0))) :=
      fo_or
        (fo_ex (fo_ex (fo_and (fo_orderedPair 6 5 1)
          (fo_and (fo_orderedPair 3 1 0) (fo_app 7 0 2)))))
        (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 5) (fo_and (fo_orderedPair 6 2 1)
          (fo_and (fo_orderedPair 4 1 0) (fo_app 8 0 3)))))))
    rcases zf_sep hM ![x, t, zEmpty hM, zOne hM, π] s hEF with ⟨e, he⟩
    have hiff : ∀ w, E w e ↔
        (∃ r p, IsOrderedPair E (zOne hM) (zEmpty hM) r ∧
          IsOrderedPair E x r p ∧ App E π p w) ∨
        (∃ y r p, E y t ∧ IsOrderedPair E (zEmpty hM) y r ∧
          IsOrderedPair E x r p ∧ App E π p w) := by
      intro w; rw [he]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with ⟨r, p, hr, hp, ha⟩ | ⟨y, r, p, hyt, hr, hp, ha⟩
      · have er := eq_zOPair hM hr; have ep := eq_zOPair hM hp
        rw [er] at ep; rw [ep] at ha
        have hpm : E (zOPair hM x tag) (zProd hM s (zSum hM s (zOne hM))) :=
          (opair_mem_zProd hM).mpr ⟨hxs, htag⟩
        exact app_eq_zEval hπ hpm ha ▸ zEval_mem hπ hpm
      · have er := eq_zOPair hM hr; have ep := eq_zOPair hM hp
        rw [er] at ep; rw [ep] at ha
        have hpm : E (zOPair hM x (zInl hM y)) (zProd hM s (zSum hM s (zOne hM))) :=
          (opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM ((mem_zPow hM s t).mp htp y hyt)⟩
        exact app_eq_zEval hπ hpm ha ▸ zEval_mem hπ hpm
    refine ⟨e, (mem_zPow hM s e).mpr fun w hw => ((he w).mp hw).1, ⟨t, htp, hiff⟩, fun w => ?_⟩
    rw [hiff]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨r, p, hr, hp, ha⟩
        have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
        exact app_eq_zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩) ha
      · rintro rfl
        exact ⟨tag, _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
          zEval_app hπ ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩)⟩
    · constructor
      · rintro ⟨y, r, p, hyt, hr, hp, ha⟩
        have hys : E y s := (mem_zPow hM s t).mp htp y hyt
        have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
        exact ⟨y, hys, hyt,
          app_eq_zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩) ha⟩
      · rintro ⟨y, hys, hyt, rfl⟩
        exact ⟨y, zInl hM y, _, hyt, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
          zEval_app hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩)⟩
  have hslice_disj : ∀ x₁ x₂ e, E x₁ s → E x₂ s → InSlice x₁ e → InSlice x₂ e → x₁ = x₂ := by
    rintro x₁ x₂ e hx1 hx2 ⟨_, _, hi1⟩ ⟨t₂, htp2, hi2⟩
    have hpm1 : E (zOPair hM x₁ tag) (zProd hM s (zSum hM s (zOne hM))) :=
      (opair_mem_zProd hM).mpr ⟨hx1, htag⟩
    let w := zEval hπ hpm1
    have hwe : E w e := (hi1 w).mpr (Or.inl ⟨tag, _, isOrderedPair_zOPair hM _ _,
      isOrderedPair_zOPair hM _ _, zEval_app hπ hpm1⟩)
    rcases (hi2 w).mp hwe with ⟨r, p, hr, hp, ha⟩ | ⟨y, r, p, hyt, hr, hp, ha⟩
    · have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
      exact (zOPair_inj hM (hπinj _ _ w hpm1 ((opair_mem_zProd hM).mpr ⟨hx2, htag⟩)
        (zEval_app hπ hpm1) ha)).1
    · have hys := (mem_zPow hM s t₂).mp htp2 y hyt
      have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
      have heq := (zOPair_inj hM (hπinj _ _ w hpm1
        ((opair_mem_zProd hM).mpr ⟨hx2, inl_mem_zSum hM hys⟩) (zEval_app hπ hpm1) ha)).2
      exact False.elim (zInl_ne_zInr hM y (zEmpty hM) heq.symm)
  -- For every `x ∈ s`, some `e ∈ 𝒫(s)` with `InSlice x e` maps into `inl a` under `f`.
  have hhit_a : ∀ x, E x s → ∃ e u, E e (zPow hM s) ∧ InSlice x e ∧ E u a ∧
      App E f e (zInl hM u) := by
    intro x hxs
    by_contra hno
    apply hnb
    -- Map `t ∈ 𝒫(s)` to `v ∈ b` with `f(e(x, t)) = inr v`.
    have hBF' : FODef E (k := 8) (fun env =>
        ∃ e q, E e (env 3) ∧
          (∀ w, E w e ↔
            (∃ r p, IsOrderedPair E (env 5) (env 4) r ∧
              IsOrderedPair E (env 2) r p ∧ App E (env 6) p w) ∨
            (∃ y r p, E y (env 1) ∧ IsOrderedPair E (env 4) y r ∧
              IsOrderedPair E (env 2) r p ∧ App E (env 6) p w)) ∧
          IsOrderedPair E (env 5) (env 0) q ∧ App E (env 7) e q) :=
      fo_ex (fo_ex (fo_and (fo_mem 1 5) (fo_and
        (fo_all (fo_iff (fo_mem 0 2) (fo_or
          (fo_ex (fo_ex (fo_and (fo_orderedPair 10 9 1)
            (fo_and (fo_orderedPair 7 1 0) (fo_app 11 0 2)))))
          (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 7) (fo_and (fo_orderedPair 10 2 1)
            (fo_and (fo_orderedPair 8 1 0) (fo_app 12 0 3))))))))))
        (fo_and (fo_orderedPair 7 2 0) (fo_app 9 1 0)))))
    rcases zf_mkFunc hM ![x, zPow hM s, zEmpty hM, zOne hM, π, f] (zPow hM s) b hBF'
        (fun t htp => by
          rcases hslice_mk x t hxs htp with ⟨e, hep, his, hchar⟩
          rcases (mem_zSum hM a b (zEval hf hep)).mp (zEval_mem hf hep) with
            ⟨u, hua, heq⟩ | ⟨v, hvb, heq⟩
          · exact False.elim (hno ⟨e, u, hep, his, hua, heq ▸ zEval_app hf hep⟩)
          · refine ⟨v, hvb, e, zInr hM v, hep, fun w => (hchar w).trans ?_,
              isOrderedPair_zOPair hM _ v, heq ▸ zEval_app hf hep⟩
            refine or_congr ?_ ?_
            · exact ⟨fun hw => ⟨tag, _, isOrderedPair_zOPair hM _ _, isOrderedPair_zOPair hM _ _,
                  hw ▸ zEval_app hπ ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩)⟩,
                fun ⟨r, p, hr, hp, ha⟩ => by
                  have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
                  exact app_eq_zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩) ha⟩
            · exact ⟨fun ⟨y, hys, hyt, hw⟩ => ⟨y, zInl hM y, _, hyt, isOrderedPair_zOPair hM _ _,
                  isOrderedPair_zOPair hM _ _,
                  hw ▸ zEval_app hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩)⟩,
                fun ⟨y, r, p, hyt, hr, hp, ha⟩ => by
                  have hys := (mem_zPow hM s t).mp htp y hyt
                  have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
                  exact ⟨y, hys, hyt,
                    app_eq_zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩) ha⟩⟩)
        (fun _ _ v₁ v₂ _ _ ⟨e₁, q₁, he1, hc1, hq1, ha1⟩ ⟨e₂, q₂, _, hc2, hq2, ha2⟩ => by
          have ee : e₁ = e₂ := hM.ext e₁ e₂ fun w => (hc1 w).trans (hc2 w).symm; subst ee
          have eqq := (hf.2 e₁ he1).2 q₁ q₂ ha1 ha2
          exact zInr_inj hM ((eq_zOPair hM hq1).symm.trans (eqq.trans (eq_zOPair hM hq2))))
      with ⟨g, hg, hgs⟩
    refine ⟨g, hg, fun t₁ t₂ v ht1 ht2 h1 h2 => hM.ext t₁ t₂ fun y => ?_⟩
    rcases ((hgs t₁ v ht1).mp h1).2 with ⟨e₁, q₁, he1, hc1, hq1, ha1⟩
    rcases ((hgs t₂ v ht2).mp h2).2 with ⟨e₂, q₂, he2, hc2, hq2, ha2⟩
    have eqq : q₁ = q₂ := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
    have ee : e₁ = e₂ := hfinj e₁ e₂ q₁ he1 he2 ha1 ha2; subst ee
    have hmem_t : ∀ t, E t (zPow hM s) →
        (∀ w, E w e₁ ↔
          (∃ r p, IsOrderedPair E (zOne hM) (zEmpty hM) r ∧
            IsOrderedPair E x r p ∧ App E π p w) ∨
          (∃ y' r p, E y' t ∧ IsOrderedPair E (zEmpty hM) y' r ∧
            IsOrderedPair E x r p ∧ App E π p w)) →
        (E y t ↔ ∃ (hys : E y s),
          E (zEval hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩)) e₁) := by
      intro t htp hc
      refine ⟨fun hyt => ?_, fun ⟨hys, hwe⟩ => ?_⟩
      · have hys := (mem_zPow hM s t).mp htp y hyt
        exact ⟨hys, (hc _).mpr (Or.inr ⟨y, zInl hM y, _, hyt, isOrderedPair_zOPair hM _ _,
          isOrderedPair_zOPair hM _ _,
          zEval_app hπ ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hys⟩)⟩)⟩
      · have hpm := (opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM (b := zOne hM) hys⟩
        rcases (hc _).mp hwe with ⟨r, p, hr, hp, ha⟩ | ⟨y', r, p, hy't, hr, hp, ha⟩
        · have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
          have heq := (zOPair_inj hM (hπinj _ _ _ hpm
            ((opair_mem_zProd hM).mpr ⟨hxs, htag⟩) (zEval_app hπ hpm) ha)).2
          exact False.elim (zInl_ne_zInr hM y (zEmpty hM) heq)
        · have hy's := (mem_zPow hM s t).mp htp y' hy't
          have ep := eq_zOPair hM hp; rw [eq_zOPair hM hr] at ep; rw [ep] at ha
          have heq := zInl_inj hM (zOPair_inj hM (hπinj _ _ _ hpm
            ((opair_mem_zProd hM).mpr ⟨hxs, inl_mem_zSum hM hy's⟩) (zEval_app hπ hpm) ha)).2
          exact heq.symm ▸ hy't
    exact (hmem_t t₁ ht1 hc1).trans (hmem_t t₂ ht2 hc2).symm
  -- First-order predicate `HitA(u, x)`: `∃ e ∈ 𝒫(s), InSlice x e ∧ App f e (inl u)`.
  let HitA (x u : V) : Prop :=
    ∃ e q, E e (zPow hM s) ∧ InSlice x e ∧ IsOrderedPair E (zEmpty hM) u q ∧ App E f e q
  have hHitAF : FODef E (k := 7) (fun env =>
      ∃ e q, E e (env 2) ∧
        (∃ t, E t (env 2) ∧ ∀ w, E w e ↔
          (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
            IsOrderedPair E (env 1) r p ∧ App E (env 5) p w) ∨
          (∃ y r p, E y t ∧ IsOrderedPair E (env 3) y r ∧
            IsOrderedPair E (env 1) r p ∧ App E (env 5) p w)) ∧
        IsOrderedPair E (env 3) (env 0) q ∧ App E (env 6) e q) :=
    fo_ex (fo_ex (fo_and (fo_mem 1 4) (fo_and
      (fo_ex (fo_and (fo_mem 0 5) (fo_all (fo_iff (fo_mem 0 3) (fo_or
        (fo_ex (fo_ex (fo_and (fo_orderedPair 10 9 1)
          (fo_and (fo_orderedPair 7 1 0) (fo_app 11 0 2)))))
        (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 4) (fo_and (fo_orderedPair 10 2 1)
          (fo_and (fo_orderedPair 8 1 0) (fo_app 12 0 3))))))))))))
      (fo_and (fo_orderedPair 5 2 0) (fo_app 8 1 0)))))
  let _ := hInSliceF
  have hHitA_disj : ∀ x₁ x₂ u, E x₁ s → E x₂ s → HitA x₁ u → HitA x₂ u → x₁ = x₂ := by
    rintro x₁ x₂ u hx1 hx2 ⟨e₁, q₁, he1, hi1, hq1, ha1⟩ ⟨e₂, q₂, he2, hi2, hq2, ha2⟩
    have eqq : q₁ = q₂ := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
    have ee : e₁ = e₂ := hfinj e₁ e₂ q₁ he1 he2 ha1 ha2; subst ee
    exact hslice_disj x₁ x₂ e₁ hx1 hx2 hi1 hi2
  -- Build `s ↪ 𝒫(a)` via `x ↦ {u ∈ a | HitA x u}` and (if `a` is an ordinal) `s ↪ a` via `min`.
  have hSetF : FODef E (k := 8) (fun env =>
      ∀ u, E u (env 0) ↔ E u (env 7) ∧
        ∃ e q, E e (env 2) ∧
          (∃ t, E t (env 2) ∧ ∀ w, E w e ↔
            (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w) ∨
            (∃ y r p, E y t ∧ IsOrderedPair E (env 3) y r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w)) ∧
          IsOrderedPair E (env 3) u q ∧ App E (env 6) e q) :=
    fo_all (fo_iff (fo_mem 0 1) (fo_and (fo_mem 0 8)
      (fo_ex (fo_ex (fo_and (fo_mem 1 5) (fo_and
        (fo_ex (fo_and (fo_mem 0 6) (fo_all (fo_iff (fo_mem 0 3) (fo_or
          (fo_ex (fo_ex (fo_and (fo_orderedPair 11 10 1)
            (fo_and (fo_orderedPair 8 1 0) (fo_app 12 0 2)))))
          (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 4) (fo_and (fo_orderedPair 11 2 1)
            (fo_and (fo_orderedPair 9 1 0) (fo_app 13 0 3))))))))))))
        (fo_and (fo_orderedPair 6 2 0) (fo_app 9 1 0))))))))
  have hset_ex : ∀ x, E x s → ∃ c, E c (zPow hM a) ∧ ∀ u, E u c ↔ E u a ∧ HitA x u := by
    intro x _
    rcases zf_sep hM ![x, zPow hM s, zEmpty hM, zOne hM, π, f] a hHitAF with ⟨c, hc⟩
    exact ⟨c, (mem_zPow hM a c).mpr fun u hu => ((hc u).mp hu).1, hc⟩
  refine ⟨?_, fun ha_ord => ?_⟩
  · rcases zf_mkFunc hM ![zPow hM s, zEmpty hM, zOne hM, π, f, a] s (zPow hM a) hSetF
        hset_ex
        (fun _ _ c₁ c₂ _ _ h1 h2 => hM.ext c₁ c₂ fun u => (h1 u).trans (h2 u).symm)
      with ⟨g, hg, hgs⟩
    refine ⟨g, hg, fun x₁ x₂ c hx1 hx2 h1 h2 => ?_⟩
    rcases hhit_a x₁ hx1 with ⟨e, u, hep, his, hua, hfe⟩
    have hhit1 : HitA x₁ u := ⟨e, zInl hM u, hep, his, isOrderedPair_zOPair hM _ u, hfe⟩
    have huc : E u c := (((hgs x₁ c hx1).mp h1).2 u).mpr ⟨hua, hhit1⟩
    exact hHitA_disj x₁ x₂ u hx1 hx2 hhit1 ((((hgs x₂ c hx2).mp h2).2 u).mp huc).2
  · -- When `a` is an ordinal, choose `u(x) = min {u ∈ a | HitA x u}` (choice-free!).
    have hMinF : FODef E (k := 7) (fun env =>
        (∃ e q, E e (env 2) ∧
          (∃ t, E t (env 2) ∧ ∀ w, E w e ↔
            (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w) ∨
            (∃ y r p, E y t ∧ IsOrderedPair E (env 3) y r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w)) ∧
          IsOrderedPair E (env 3) (env 0) q ∧ App E (env 6) e q) ∧
        ∀ u', E u' (env 0) → ¬ ∃ e q, E e (env 2) ∧
          (∃ t, E t (env 2) ∧ ∀ w, E w e ↔
            (∃ r p, IsOrderedPair E (env 4) (env 3) r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w) ∨
            (∃ y r p, E y t ∧ IsOrderedPair E (env 3) y r ∧
              IsOrderedPair E (env 1) r p ∧ App E (env 5) p w)) ∧
          IsOrderedPair E (env 3) u' q ∧ App E (env 6) e q) :=
      fo_and hHitAF (fo_all (fo_imp (fo_mem 0 1) (fo_not
        (fo_ex (fo_ex (fo_and (fo_mem 1 5) (fo_and
          (fo_ex (fo_and (fo_mem 0 6) (fo_all (fo_iff (fo_mem 0 3) (fo_or
            (fo_ex (fo_ex (fo_and (fo_orderedPair 11 10 1)
              (fo_and (fo_orderedPair 8 1 0) (fo_app 12 0 2)))))
            (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 4) (fo_and (fo_orderedPair 11 2 1)
              (fo_and (fo_orderedPair 9 1 0) (fo_app 13 0 3))))))))))))
          (fo_and (fo_orderedPair 6 2 0) (fo_app 9 1 0)))))))))
    rcases zf_mkFunc hM ![zPow hM s, zEmpty hM, zOne hM, π, f] s a hMinF
        (fun x hxs => by
          rcases hset_ex x hxs with ⟨c, hcp, hc⟩
          rcases hhit_a x hxs with ⟨e, u₀, hep, his, hu₀a, hfe⟩
          have hcne : ∃ u, E u c :=
            ⟨u₀, (hc u₀).mpr ⟨hu₀a, e, _, hep, his, isOrderedPair_zOPair hM _ u₀, hfe⟩⟩
          rcases ord_set_min hM (fun u hu => ord_mem_ord ha_ord ((hc u).mp hu).1) hcne
            with ⟨m, hmc, hmin⟩
          rcases (hc m).mp hmc with ⟨hma, hmh⟩
          refine ⟨m, hma, hmh, fun u' hu'm hu'h => ?_⟩
          rcases hmin u' ((hc u').mpr ⟨ha_ord.1 m u' hu'm hma, hu'h⟩) with rfl | hlt
          · exact mem_irrefl hM m hu'm
          · exact mem_asymm hM hu'm hlt)
        (fun _ _ u₁ u₂ hu1 hu2 ⟨hh1, hm1⟩ ⟨hh2, hm2⟩ => by
          rcases ord_trichotomy hM (ord_mem_ord ha_ord hu1) (ord_mem_ord ha_ord hu2) with h | h | h
          · exact False.elim (hm2 u₁ h hh1)
          · exact h
          · exact False.elim (hm1 u₂ h hh2))
      with ⟨g, hg, hgs⟩
    exact ⟨g, hg, fun x₁ x₂ u hx1 hx2 h1 h2 =>
      hHitA_disj x₁ x₂ u hx1 hx2 ((hgs x₁ u hx1).mp h1).2.1 ((hgs x₂ u hx2).mp h2).2.1⟩

/-- Key ordinal stepping lemma: under `ScottExpRule`, for every infinite ordinal `α`,
either `H(α) ≤ 𝒫(α)` or `H(H(α)) ≤ 𝒫(H(α))`. -/
lemma hartogs_step_exists (hM : IsZFModel E) (hR : ScottExpRule E) {α : V}
    (hα : IsOrdinal E α) (hαinf : IsInfiniteSet E α) :
    Embeds E (zHartogs hM α) (zPow hM α) ∨
      Embeds E (zHartogs hM (zHartogs hM α)) (zPow hM (zHartogs hM α)) := by
  by_contra hboth
  have hn1 : ¬ Embeds E (zHartogs hM α) (zPow hM α) := fun h => hboth (Or.inl h)
  have hn2 : ¬ Embeds E (zHartogs hM (zHartogs hM α)) (zPow hM (zHartogs hM α)) :=
    fun h => hboth (Or.inr h)
  let α₁ := zHartogs hM α
  let α₂ := zHartogs hM α₁
  have hαω : Embeds E (zOmega hM) α := omega_embeds_of_infinite_ord hM hα hαinf
  have oα₁ : IsOrdinal E α₁ := zHartogs_ord hM α
  have iα₁ : IsInfiniteSet E α₁ := zHartogs_infinite hM hαω
  have hα₁ω : Embeds E (zOmega hM) α₁ := omega_embeds_of_infinite_ord hM oα₁ iα₁
  have oα₂ : IsOrdinal E α₂ := zHartogs_ord hM α₁
  have iα₂ : IsInfiniteSet E α₂ := zHartogs_infinite hM hα₁ω
  let u := zPow hM α
  have huω : Embeds E (zOmega hM) u := embeds_trans hM hαω (embeds_zPow hM α)
  have huinf : IsInfiniteSet E u := isInfinite_of_omega_embeds hM huω
  have huprod : Equinumerous E (zProd hM u u) u :=
    zPow_prod_self_of_sum_self hM (inf_ord_zSum_self hM hα hαinf)
  have husum : Equinumerous E (zSum hM u u) u :=
    zSum_self_of_prod_self hM (embeds_zTwo_of_omega hM huω) huprod
  -- `u = 𝒫(α)` is not well-orderable because `α < u` and `α₁ = H(α) ≰ u`.
  have hunw : NotWellOrd E u := by
    intro δ hδ huδ
    rcases embeds_ord_equinum_ord hM hδ huδ with ⟨β, hβ, _, huβ⟩
    rcases ord_trichotomy hM hβ oα₁ with hlt | rfl | hgt
    · exact not_embeds_zPow_self hM α
        (embeds_trans hM (embeds_of_equinum huβ) ((mem_zHartogs hM α hβ).mp hlt))
    · exact hn1 (embeds_of_equinum (equinum_symm hM huβ))
    · exact hn1 (embeds_trans hM (isInj_of_subset hM fun z hz => hβ.1 α₁ z hz hgt)
        (embeds_of_equinum (equinum_symm hM huβ)))
  -- Step 1: `α₁ ≤ 𝒫(u)`, so `u ≤ u ⊔ α₁ < 𝒫(u)`, yielding `𝒫(α₁) < 𝒫(u)`.
  have hα₁_pu : Embeds E α₁ (zPow hM u) := inf_ord_zHartogs_embeds_pow_pow hM hα hαinf
  have hlt1 : CardLt E (zSum hM u α₁) (zPow hM u) :=
    sum_ord_cardLt_pow hM husum huω hunw oα₁ iα₁ hα₁_pu
  have hsum1_inf : IsInfiniteSet E (zSum hM u α₁) :=
    isInfinite_of_embeds hM huinf (embeds_inl hM u α₁)
  have heq1 : Equinumerous E (zPow hM u) (zPow hM (zSum hM u α₁)) :=
    (zPow_exp_rule hM hR huinf hsum1_inf).mpr (Or.inl ⟨embeds_inl hM u α₁, hlt1⟩)
  have h0pu : E (zEmpty hM) (zPow hM u) :=
    (mem_zPow hM u _).mpr fun z hz => False.elim (mem_zEmpty hM z hz)
  have hpα₁_le : Embeds E (zPow hM α₁) (zPow hM u) :=
    embeds_trans hM (embeds_prod_right hM h0pu (zPow hM α₁))
      (embeds_of_equinum (equinum_symm hM (equinum_trans hM heq1 (zPow_zSum hM u α₁))))
  have hpα₁_ne : ¬ Equinumerous E (zPow hM α₁) (zPow hM u) := by
    intro heq
    rcases (zPow_exp_rule hM hR iα₁ huinf).mp heq with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hn1 h1
    · exact hunw α₁ oα₁ h2
  -- Step 2: `u ≤ 𝒫(α₁) < 𝒫(u)`, yielding `𝒫(𝒫(α₁)) ≈ 𝒫(u)` and hence `α₂ ≤ 𝒫(u)`.
  have hu_pα₁ : Embeds E u (zPow hM α₁) := zPow_mono hM (embeds_zHartogs_self hM hα)
  have hpα₁_inf : IsInfiniteSet E (zPow hM α₁) := isInfinite_of_embeds hM huinf hu_pα₁
  have hppα₁ : Equinumerous E (zPow hM u) (zPow hM (zPow hM α₁)) :=
    (zPow_exp_rule hM hR huinf hpα₁_inf).mpr (Or.inl ⟨hu_pα₁, hpα₁_le, hpα₁_ne⟩)
  have hα₂_pu : Embeds E α₂ (zPow hM u) :=
    embeds_trans hM (inf_ord_zHartogs_embeds_pow_pow hM oα₁ iα₁)
      (embeds_of_equinum (equinum_symm hM hppα₁))
  -- Step 3: `u ≤ u ⊔ α₂ < 𝒫(u)`, so `𝒫(u ⊔ α₂) ≈ 𝒫(u) ≈ 𝒫(𝒫(α₁))`.
  have hlt2 : CardLt E (zSum hM u α₂) (zPow hM u) :=
    sum_ord_cardLt_pow hM husum huω hunw oα₂ iα₂ hα₂_pu
  have hsum2_inf : IsInfiniteSet E (zSum hM u α₂) :=
    isInfinite_of_embeds hM huinf (embeds_inl hM u α₂)
  have heq2 : Equinumerous E (zPow hM u) (zPow hM (zSum hM u α₂)) :=
    (zPow_exp_rule hM hR huinf hsum2_inf).mpr (Or.inl ⟨embeds_inl hM u α₂, hlt2⟩)
  have hcol : Equinumerous E (zPow hM (zPow hM α₁)) (zPow hM (zSum hM u α₂)) :=
    equinum_trans hM (equinum_symm hM hppα₁) heq2
  -- Step 4: By `ScottExpRule (→)`, `𝒫(α₁)` and `u ⊔ α₂` are comparable; both cases fail!
  rcases (zPow_exp_rule hM hR hpα₁_inf hsum2_inf).mp hcol with ⟨h1, _⟩ | ⟨h2, _⟩
  · -- `𝒫(α₁) ≤ u ⊔ α₂`: the right fiber is an ordinal `< α₂`, so `𝒫(α₁) ≤ u ⊔ α₁`,
    -- giving `u × α₁ ≤ 𝒫(α₁) ≤ u ⊔ α₁`, contradicting Specker's dichotomy!
    rcases h1 with ⟨f, hf, hfinj⟩
    have hRF' : FODef E (k := 4) (fun e =>
        ∃ y q, E y (e 1) ∧ IsOrderedPair E (e 2) (e 0) q ∧ App E (e 3) y q) :=
      fo_ex (fo_ex (fo_and (fo_mem 1 3) (fo_and (fo_orderedPair 4 2 0) (fo_app 5 1 0))))
    rcases zf_sep hM ![zPow hM α₁, zOne hM, f] α₂ hRF' with ⟨t, ht⟩
    rcases ord_subset_equinum_ord hM oα₂ (fun ξ hξ => ((ht ξ).mp hξ).1) with ⟨β, hβ, _, ⟨φ, hφ⟩⟩
    -- Embed `t ↪ 𝒫(α₁)` via `f⁻¹` to show `β < α₂`, hence `β ≤ α₁` and `t ≤ α₁`.
    rcases zf_mkFunc hM ![zOne hM, f] t (zPow hM α₁)
        (fo_ex (fo_and (fo_orderedPair 3 2 0) (fo_app 4 1 0)))
        (fun ξ hξ => by
          rcases ((ht ξ).mp hξ).2 with ⟨y, q, hy, hq, ha⟩
          exact ⟨y, hy, q, hq, ha⟩)
        (fun _ _ y₁ y₂ hy1 hy2 ⟨q₁, hq1, ha1⟩ ⟨q₂, hq2, ha2⟩ => by
          have eqq : q₁ = q₂ := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
          exact hfinj y₁ y₂ q₁ hy1 hy2 ha1 ha2)
      with ⟨inv, hinv, hinvs⟩
    have ht_emb : Embeds E t (zPow hM α₁) := ⟨inv, hinv, fun ξ₁ ξ₂ y hξ1 hξ2 h1 h2 => by
      rcases ((hinvs ξ₁ y hξ1).mp h1).2 with ⟨q₁, hq1, ha1⟩
      rcases ((hinvs ξ₂ y hξ2).mp h2).2 with ⟨q₂, hq2, ha2⟩
      have eqq := (hf.2 y ((hinvs ξ₁ y hξ1).mp h1).1).2 q₁ q₂ ha1 ha2
      exact zInr_inj hM ((eq_zOPair hM hq1).symm.trans (eqq.trans (eq_zOPair hM hq2)))⟩
    have hβ_α₁ : Embeds E β α₁ := by
      rcases ord_trichotomy hM hβ oα₂ with hlt | rfl | hgt
      · exact (mem_zHartogs hM α₁ hβ).mp hlt
      · exact False.elim (hn2 (embeds_trans hM
          (embeds_of_equinum (equinum_symm hM ⟨φ, hφ⟩)) ht_emb))
      · exact False.elim (hn2 (embeds_trans hM
          (isInj_of_subset hM fun z hz => hβ.1 α₂ z hz hgt)
          (embeds_trans hM (embeds_of_equinum (equinum_symm hM ⟨φ, hφ⟩)) ht_emb)))
    rcases embeds_trans hM ⟨φ, hφ.1⟩ hβ_α₁ with ⟨ψ, hψ, hψinj⟩
    -- Glue `f` (on the `inl u` part) with `ψ` (on the `inr t` part) to get `𝒫(α₁) ↪ u ⊔ α₁`.
    have hGlue' : FODef E (k := 8) (fun e =>
        (∃ x, E x (e 5) ∧ IsOrderedPair E (e 2) x (e 0) ∧ App E (e 4) (e 1) (e 0)) ∨
        (∃ ξ η q, E ξ (e 7) ∧ IsOrderedPair E (e 3) ξ q ∧ App E (e 4) (e 1) q ∧
          App E (e 6) ξ η ∧ IsOrderedPair E (e 3) η (e 0))) :=
      fo_or
        (fo_ex (fo_and (fo_mem 0 6) (fo_and (fo_orderedPair 3 0 1) (fo_app 5 2 1))))
        (fo_ex (fo_ex (fo_ex (fo_and (fo_mem 2 10) (fo_and (fo_orderedPair 6 2 0)
          (fo_and (fo_app 7 4 0) (fo_and (fo_app 9 2 1) (fo_orderedPair 6 1 3))))))))
    rcases zf_mkFunc hM ![zEmpty hM, zOne hM, f, u, ψ, t] (zPow hM α₁) (zSum hM u α₁) hGlue'
        (fun y hy => by
          rcases (mem_zSum hM u α₂ (zEval hf hy)).mp (zEval_mem hf hy) with
            ⟨x, hxu, he⟩ | ⟨ξ, hξ, he⟩
          · exact ⟨zInl hM x, inl_mem_zSum hM hxu,
              Or.inl ⟨x, hxu, isOrderedPair_zOPair hM _ x, he ▸ zEval_app hf hy⟩⟩
          · have hξt : E ξ t := (ht ξ).mpr
              ⟨hξ, y, zInr hM ξ, hy, isOrderedPair_zOPair hM _ ξ, he ▸ zEval_app hf hy⟩
            exact ⟨zInr hM (zEval hψ hξt), inr_mem_zSum hM (zEval_mem hψ hξt),
              Or.inr ⟨ξ, zEval hψ hξt, zInr hM ξ, hξt, isOrderedPair_zOPair hM _ ξ,
                he ▸ zEval_app hf hy, zEval_app hψ hξt, isOrderedPair_zOPair hM _ _⟩⟩)
        (fun y hy r₁ r₂ _ _ h1' h2' => by
          rcases h1' with ⟨x₁, _, hr1, ha1⟩ | ⟨ξ₁, η₁, q₁, hξ1, hq1, ha1, hp1, hr1⟩ <;>
          rcases h2' with ⟨x₂, _, hr2, ha2⟩ | ⟨ξ₂, η₂, q₂, _, hq2, ha2, hp2, hr2⟩
          · exact (hf.2 y hy).2 r₁ r₂ ha1 ha2
          · have eqq := (hf.2 y hy).2 r₁ q₂ ha1 ha2
            exact False.elim (zInl_ne_zInr hM x₁ ξ₂
              ((eq_zOPair hM hr1).symm.trans (eqq.trans (eq_zOPair hM hq2))))
          · have eqq := (hf.2 y hy).2 q₁ r₂ ha1 ha2
            exact False.elim (zInl_ne_zInr hM x₂ ξ₁
              ((eq_zOPair hM hr2).symm.trans (eqq.symm.trans (eq_zOPair hM hq1))))
          · have eqq := (hf.2 y hy).2 q₁ q₂ ha1 ha2
            have eξ := zInr_inj hM ((eq_zOPair hM hq1).symm.trans (eqq.trans (eq_zOPair hM hq2)))
            subst eξ
            have eη := (hψ.2 ξ₁ hξ1).2 η₁ η₂ hp1 hp2; subst eη
            exact (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm)
      with ⟨g, hg, hgs⟩
    have hpα₁_sum1 : Embeds E (zPow hM α₁) (zSum hM u α₁) :=
      ⟨g, hg, fun y₁ y₂ r hy1 hy2 h1' h2' => by
        rcases ((hgs y₁ r hy1).mp h1').2 with
          ⟨x₁, _, hr1, ha1⟩ | ⟨ξ₁, η₁, q₁, hξ1, hq1, ha1, hp1, hr1⟩ <;>
        rcases ((hgs y₂ r hy2).mp h2').2 with
          ⟨x₂, _, hr2, ha2⟩ | ⟨ξ₂, η₂, q₂, hξ2, hq2, ha2, hp2, hr2⟩
        · exact hfinj y₁ y₂ r hy1 hy2 ha1 ha2
        · exact False.elim (zInl_ne_zInr hM x₁ η₂
            ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)))
        · exact False.elim (zInl_ne_zInr hM x₂ η₁
            ((eq_zOPair hM hr2).symm.trans (eq_zOPair hM hr1)))
        · have eη := zInr_inj hM ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)); subst eη
          have eξ := hψinj ξ₁ ξ₂ η₁ hξ1 hξ2 hp1 hp2; subst eξ
          have eqq := (eq_zOPair hM hq1).trans (eq_zOPair hM hq2).symm; subst eqq
          exact hfinj y₁ y₂ q₁ hy1 hy2 ha1 ha2⟩
    have hmul : Embeds E (zProd hM u α₁) (zSum hM u α₁) :=
      embeds_trans hM (zProd_embeds hM hu_pα₁ (embeds_zPow hM α₁))
        (embeds_trans hM
          (embeds_of_equinum (zPow_prod_self_of_sum_self hM (inf_ord_zSum_self hM oα₁ iα₁)))
          hpα₁_sum1)
    rcases specker_dichotomy hM oα₁ iα₁ hmul with hα₁u | huα₁
    · exact hn1 hα₁u
    · exact hunw α₁ oα₁ huα₁
  · exact hn2 (embeds_trans hM (embeds_inr hM u α₂) h2)

/-- Well-ordering theorem in `ZF + ScottExpRule`: every set embeds into an ordinal. -/
lemma every_set_embeds_ord (hM : IsZFModel E) (hR : ScottExpRule E) (a : V) :
    ∃ δ : V, IsOrdinal E δ ∧ Embeds E a δ := by
  by_contra hna
  -- Set `s = ω × (a ⊔ 1)` (so `s ⊔ s ≈ s`) and `m = 𝒫(s)` (so `ω ≤ m`, `m × m ≈ m`, `a ≤ m`).
  let ω := zOmega hM
  have oω : IsOrdinal E ω := zOmega_ord hM
  have iω : IsInfiniteSet E ω := isInfinite_zOmega hM
  let s := zProd hM ω (zSum hM a (zOne hM))
  have ha_s : Embeds E a s := embeds_trans hM (embeds_inl hM a (zOne hM))
    (embeds_prod_right hM ((mem_zOmega hM _).mpr (isNatOrd_zero hM)) _)
  have hω_s : Embeds E ω s :=
    embeds_prod_left hM ω (inr_mem_zSum hM ((mem_zOne hM _).mpr rfl))
  have hs_sum : Equinumerous E (zSum hM s s) s :=
    equinum_trans hM (equinum_symm hM (zSum_mul_right hM ω ω (zSum hM a (zOne hM))))
      (zProd_congr hM (inf_ord_zSum_self hM oω iω) (equinum_refl hM _))
  let m := zPow hM s
  have ha_m : Embeds E a m := embeds_trans hM ha_s (embeds_zPow hM s)
  have hmω : Embeds E ω m := embeds_trans hM hω_s (embeds_zPow hM s)
  have hminf : IsInfiniteSet E m := isInfinite_of_omega_embeds hM hmω
  have hmprod : Equinumerous E (zProd hM m m) m := zPow_prod_self_of_sum_self hM hs_sum
  have hmnw : NotWellOrd E m := fun δ hδ hmδ => hna ⟨δ, hδ, embeds_trans hM ha_m hmδ⟩
  -- Pick `α = H(𝒫(𝒫(m)))` and `γ ∈ {α, H(α)}` with `γ₁ = H(γ) ≤ 𝒫(γ)`.
  let ppm := zPow hM (zPow hM m)
  have hppm_ω : Embeds E ω ppm :=
    embeds_trans hM hmω (embeds_trans hM (embeds_zPow hM m) (embeds_zPow hM (zPow hM m)))
  let α := zHartogs hM ppm
  have oα : IsOrdinal E α := zHartogs_ord hM ppm
  have iα : IsInfiniteSet E α := zHartogs_infinite hM hppm_ω
  have hγ_ex : ∃ γ, IsOrdinal E γ ∧ IsInfiniteSet E γ ∧
      Embeds E α γ ∧ Embeds E (zHartogs hM γ) (zPow hM γ) := by
    rcases hartogs_step_exists hM hR oα iα with h1 | h2
    · exact ⟨α, oα, iα, embeds_refl hM α, h1⟩
    · exact ⟨zHartogs hM α, zHartogs_ord hM α,
        zHartogs_infinite hM (omega_embeds_of_infinite_ord hM oα iα),
        embeds_zHartogs_self hM oα, h2⟩
  rcases hγ_ex with ⟨γ, oγ, iγ, hαγ, hγ₁_pγ⟩
  have hγω : Embeds E ω γ := omega_embeds_of_infinite_ord hM oγ iγ
  have hnγ_ppm : ¬ Embeds E γ ppm :=
    fun h => not_embeds_zHartogs hM ppm (embeds_trans hM hαγ h)
  have hnγ_pm : ¬ Embeds E γ (zPow hM m) :=
    fun h => hnγ_ppm (embeds_trans hM h (embeds_zPow hM (zPow hM m)))
  let γ₁ := zHartogs hM γ
  have oγ₁ : IsOrdinal E γ₁ := zHartogs_ord hM γ
  have hγ₁ω : Embeds E ω γ₁ := omega_embeds_of_infinite_ord hM oγ₁ (zHartogs_infinite hM hγω)
  -- Define `p = m ⊔ γ`, `l₁ = 𝒫(m) ⊔ γ`, `l₂ = m ⊔ γ₁`.
  let p := zSum hM m γ
  let l₁ := zSum hM (zPow hM m) γ
  let l₂ := zSum hM m γ₁
  have hpinf : IsInfiniteSet E p := isInfinite_of_embeds hM hminf (embeds_inl hM m γ)
  have hl₁inf : IsInfiniteSet E l₁ := isInfinite_of_embeds hM iγ (embeds_inr hM (zPow hM m) γ)
  have hl₂inf : IsInfiniteSet E l₂ := isInfinite_of_embeds hM hminf (embeds_inl hM m γ₁)
  have hpm_ω : Embeds E ω (zPow hM m) := embeds_trans hM hmω (embeds_zPow hM m)
  -- `p ≤ l₁ < 𝒫(p)` (via disjoint slices on `γ`), so `𝒫(p) ≈ 𝒫(l₁)`.
  have hp_l₁ : Embeds E p l₁ := zSum_embeds hM (embeds_zPow hM m) (embeds_refl hM γ)
  have hl₁_pp : Embeds E l₁ (zPow hM p) :=
    embeds_trans hM (embeds_zSum_zProd hM hpm_ω hγω)
      (embeds_trans hM (zProd_embeds hM (embeds_refl hM _) (embeds_zPow hM γ))
        (embeds_of_equinum (equinum_symm hM (zPow_zSum hM m γ))))
  have hl₁_ne : ¬ Equinumerous E l₁ (zPow hM p) := by
    intro heq
    have h0pm : E (zEmpty hM) (zPow hM m) :=
      (mem_zPow hM m _).mpr fun z hz => False.elim (mem_zEmpty hM z hz)
    have hpγ_l₁ : Embeds E (zPow hM γ) l₁ :=
      embeds_trans hM (embeds_prod_right hM h0pm (zPow hM γ))
        (embeds_of_equinum (equinum_trans hM (equinum_symm hM (zPow_zSum hM m γ))
          (equinum_symm hM heq)))
    exact hnγ_ppm (disjoint_slices_of_pow_embeds_sum hM hγω (inf_ord_zProd_self hM oγ iγ)
      (not_embeds_zPow_self hM γ) hpγ_l₁).1
  have heq_l₁ : Equinumerous E (zPow hM p) (zPow hM l₁) :=
    (zPow_exp_rule hM hR hpinf hl₁inf).mpr (Or.inl ⟨hp_l₁, hl₁_pp, hl₁_ne⟩)
  -- Disjoint slices on `m` refute `𝒫(m) ≤ m ⊔ γ₁ = l₂`.
  have hnpm_l₂ : ¬ Embeds E (zPow hM m) l₂ := fun hemb =>
    hmnw γ₁ oγ₁ (by
      have hswap : Embeds E (zSum hM m γ₁) (zSum hM γ₁ m) := by
        have hSF : FODef E (k := 4) (fun e =>
            (∃ x, IsOrderedPair E (e 2) x (e 1) ∧ IsOrderedPair E (e 3) x (e 0)) ∨
            (∃ y, IsOrderedPair E (e 3) y (e 1) ∧ IsOrderedPair E (e 2) y (e 0))) :=
          fo_or (fo_ex (fo_and (fo_orderedPair 3 0 2) (fo_orderedPair 4 0 1)))
            (fo_ex (fo_and (fo_orderedPair 4 0 2) (fo_orderedPair 3 0 1)))
        rcases zf_mkFunc hM ![zEmpty hM, zOne hM] (zSum hM m γ₁) (zSum hM γ₁ m) hSF
            (fun u hu => by
              rcases (mem_zSum hM m γ₁ u).mp hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
              · exact ⟨zInr hM x, inr_mem_zSum hM hx,
                  Or.inl ⟨x, isOrderedPair_zOPair hM _ x, isOrderedPair_zOPair hM _ x⟩⟩
              · exact ⟨zInl hM y, inl_mem_zSum hM hy,
                  Or.inr ⟨y, isOrderedPair_zOPair hM _ y, isOrderedPair_zOPair hM _ y⟩⟩)
            (fun _ _ _ _ _ _ h1 h2 => by
              rcases h1 with ⟨x₁, hu1, hv1⟩ | ⟨y₁, hu1, hv1⟩ <;>
              rcases h2 with ⟨x₂, hu2, hv2⟩ | ⟨y₂, hu2, hv2⟩
              · have ex := zInl_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)); subst ex
                exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm
              · exact False.elim (zInl_ne_zInr hM x₁ y₂
                  ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)))
              · exact False.elim (zInl_ne_zInr hM x₂ y₁
                  ((eq_zOPair hM hu2).symm.trans (eq_zOPair hM hu1)))
              · have ey := zInr_inj hM ((eq_zOPair hM hu1).symm.trans (eq_zOPair hM hu2)); subst ey
                exact (eq_zOPair hM hv1).trans (eq_zOPair hM hv2).symm)
          with ⟨g, hg, hgs⟩
        refine ⟨g, hg, fun u₁ u₂ v hu1 hu2 h1 h2 => ?_⟩
        rcases ((hgs u₁ v hu1).mp h1).2 with ⟨x₁, hu1', hv1⟩ | ⟨y₁, hu1', hv1⟩ <;>
        rcases ((hgs u₂ v hu2).mp h2).2 with ⟨x₂, hu2', hv2⟩ | ⟨y₂, hu2', hv2⟩
        · have ex := zInr_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2)); subst ex
          exact (eq_zOPair hM hu1').trans (eq_zOPair hM hu2').symm
        · exact False.elim (zInl_ne_zInr hM y₂ x₁
            ((eq_zOPair hM hv2).symm.trans (eq_zOPair hM hv1)))
        · exact False.elim (zInl_ne_zInr hM y₁ x₂
            ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2)))
        · have ey := zInl_inj hM ((eq_zOPair hM hv1).symm.trans (eq_zOPair hM hv2)); subst ey
          exact (eq_zOPair hM hu1').trans (eq_zOPair hM hu2').symm
      exact (disjoint_slices_of_pow_embeds_sum hM hmω hmprod (not_embeds_zPow_self hM m)
        (embeds_trans hM hemb hswap)).2 oγ₁)
  -- `p ≤ l₂ < 𝒫(p)`, so `𝒫(p) ≈ 𝒫(l₂)`, hence `𝒫(l₁) ≈ 𝒫(l₂)`.
  have hp_l₂ : Embeds E p l₂ := zSum_embeds hM (embeds_refl hM m) (embeds_zHartogs_self hM oγ)
  have hl₂_pp : Embeds E l₂ (zPow hM p) :=
    embeds_trans hM (embeds_zSum_zProd hM hmω hγ₁ω)
      (embeds_trans hM (zProd_embeds hM (embeds_zPow hM m) hγ₁_pγ)
        (embeds_of_equinum (equinum_symm hM (zPow_zSum hM m γ))))
  have hl₂_ne : ¬ Equinumerous E l₂ (zPow hM p) := by
    intro heq
    have h0pγ : E (zEmpty hM) (zPow hM γ) :=
      (mem_zPow hM γ _).mpr fun z hz => False.elim (mem_zEmpty hM z hz)
    exact hnpm_l₂ (embeds_trans hM (embeds_prod_left hM (zPow hM m) h0pγ)
      (embeds_of_equinum (equinum_trans hM (equinum_symm hM (zPow_zSum hM m γ))
        (equinum_symm hM heq))))
  have heq_l₂ : Equinumerous E (zPow hM p) (zPow hM l₂) :=
    (zPow_exp_rule hM hR hpinf hl₂inf).mpr (Or.inl ⟨hp_l₂, hl₂_pp, hl₂_ne⟩)
  -- Final collapse: `ScottExpRule (→)` compares `l₁` and `l₂`; both directions fail!
  rcases (zPow_exp_rule hM hR hl₁inf hl₂inf).mp
      (equinum_trans hM (equinum_symm hM heq_l₁) heq_l₂) with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hnpm_l₂ (embeds_trans hM (embeds_inl hM (zPow hM m) γ) h1)
  · -- `γ₁ ≤ l₂ ≤ l₁ = 𝒫(m) ⊔ γ`: split `γ₁ = q₁ ⊔ q₂`; `ot(q₁) ≤ 𝒫(m)` implies `ot(q₁) < γ`,
    -- and `q₂ ≤ γ`, so `γ₁ ≤ γ ⊔ γ ≈ γ`, contradicting `γ₁ = H(γ)`.
    rcases embeds_trans hM (embeds_inr hM m γ₁) h2 with ⟨h, hh, hhinj⟩
    have hLF : FODef E (k := 4) (fun e =>
        ∃ x q, E x (e 1) ∧ IsOrderedPair E (e 2) x q ∧ App E (e 3) (e 0) q) :=
      fo_ex (fo_ex (fo_and (fo_mem 1 3) (fo_and (fo_orderedPair 4 1 0) (fo_app 5 2 0))))
    rcases zf_sep hM ![zPow hM m, zEmpty hM, h] γ₁ hLF with ⟨q₁, hq₁⟩
    rcases ord_subset_equinum_ord hM oγ₁ (fun ξ hξ => ((hq₁ ξ).mp hξ).1) with ⟨β, hβ, _, ⟨φ, hφ⟩⟩
    rcases zf_mkFunc hM ![zEmpty hM, h] q₁ (zPow hM m)
        (fo_ex (fo_and (fo_orderedPair 3 1 0) (fo_app 4 2 0)))
        (fun ξ hξ => by
          rcases ((hq₁ ξ).mp hξ).2 with ⟨x, q, hx, hq, ha⟩
          exact ⟨x, hx, q, hq, ha⟩)
        (fun ξ hξ x₁ x₂ _ _ ⟨r₁, hr1, ha1⟩ ⟨r₂, hr2, ha2⟩ => by
          have err := (hh.2 ξ ((hq₁ ξ).mp hξ).1).2 r₁ r₂ ha1 ha2
          exact zInl_inj hM ((eq_zOPair hM hr1).symm.trans (err.trans (eq_zOPair hM hr2))))
      with ⟨g₁, hg₁, hg₁s⟩
    have hq₁_pm : Embeds E q₁ (zPow hM m) := ⟨g₁, hg₁, fun ξ₁ ξ₂ x hξ1 hξ2 h1 h2 => by
      rcases ((hg₁s ξ₁ x hξ1).mp h1).2 with ⟨r₁, hr1, ha1⟩
      rcases ((hg₁s ξ₂ x hξ2).mp h2).2 with ⟨r₂, hr2, ha2⟩
      have err : r₁ = r₂ := (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm; subst err
      exact hhinj ξ₁ ξ₂ r₁ ((hq₁ ξ₁).mp hξ1).1 ((hq₁ ξ₂).mp hξ2).1 ha1 ha2⟩
    have hβ_γ : Embeds E β γ := by
      rcases ord_trichotomy hM hβ oγ with hlt | rfl | hgt
      · exact isInj_of_subset hM fun z hz => oγ.1 β z hz hlt
      · exact embeds_refl hM β
      · exact False.elim (hnγ_pm (embeds_trans hM
          (isInj_of_subset hM fun z hz => hβ.1 γ z hz hgt)
          (embeds_trans hM (embeds_of_equinum (equinum_symm hM ⟨φ, hφ⟩)) hq₁_pm)))
    rcases embeds_trans hM ⟨φ, hφ.1⟩ hβ_γ with ⟨ψ, hψ, hψinj⟩
    have hComb' : FODef E (k := 7) (fun e =>
        (E (e 1) (e 2) ∧ ∃ η, App E (e 3) (e 1) η ∧ IsOrderedPair E (e 4) η (e 0)) ∨
        (¬ E (e 1) (e 2) ∧ ∃ η, IsOrderedPair E (e 5) η (e 0) ∧ App E (e 6) (e 1) (e 0))) :=
      fo_or
        (fo_and (fo_mem 1 2) (fo_ex (fo_and (fo_app 4 2 0) (fo_orderedPair 5 0 1))))
        (fo_and (fo_not (fo_mem 1 2)) (fo_ex (fo_and (fo_orderedPair 6 0 1) (fo_app 7 2 1))))
    rcases zf_mkFunc hM ![q₁, ψ, zEmpty hM, zOne hM, h] γ₁ (zSum hM γ γ) hComb'
        (fun ξ hξ => by
          by_cases hξq : E ξ q₁
          · exact ⟨zInl hM (zEval hψ hξq), inl_mem_zSum hM (zEval_mem hψ hξq),
              Or.inl ⟨hξq, zEval hψ hξq, zEval_app hψ hξq, isOrderedPair_zOPair hM _ _⟩⟩
          · rcases (mem_zSum hM (zPow hM m) γ (zEval hh hξ)).mp (zEval_mem hh hξ) with
              ⟨x, hx, he⟩ | ⟨η, hη, he⟩
            · exact False.elim (hξq ((hq₁ ξ).mpr
                ⟨hξ, x, zInl hM x, hx, isOrderedPair_zOPair hM _ x, he ▸ zEval_app hh hξ⟩))
            · exact ⟨zInr hM η, inr_mem_zSum hM hη,
                Or.inr ⟨hξq, η, isOrderedPair_zOPair hM _ η, he ▸ zEval_app hh hξ⟩⟩)
        (fun ξ hξ r₁ r₂ _ _ h1 h2 => by
          rcases h1 with ⟨hq, η₁, hp1, hr1⟩ | ⟨hnq, _, _, ha1⟩ <;>
          rcases h2 with ⟨hq', η₂, hp2, hr2⟩ | ⟨hnq', _, _, ha2⟩
          · have eη := (hψ.2 ξ hq).2 η₁ η₂ hp1 hp2; subst eη
            exact (eq_zOPair hM hr1).trans (eq_zOPair hM hr2).symm
          · exact False.elim (hnq' hq)
          · exact False.elim (hnq hq')
          · exact (hh.2 ξ hξ).2 r₁ r₂ ha1 ha2)
      with ⟨k, hk, hks⟩
    have hγ₁_sum : Embeds E γ₁ (zSum hM γ γ) := ⟨k, hk, fun ξ₁ ξ₂ r hξ1 hξ2 h1 h2 => by
      rcases ((hks ξ₁ r hξ1).mp h1).2 with ⟨hq1', η₁, hp1, hr1⟩ | ⟨_, η₁, hr1, ha1⟩ <;>
      rcases ((hks ξ₂ r hξ2).mp h2).2 with ⟨hq2', η₂, hp2, hr2⟩ | ⟨_, η₂, hr2, ha2⟩
      · have eη := zInl_inj hM ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)); subst eη
        exact hψinj ξ₁ ξ₂ η₁ hq1' hq2' hp1 hp2
      · exact False.elim (zInl_ne_zInr hM η₁ η₂ ((eq_zOPair hM hr1).symm.trans (eq_zOPair hM hr2)))
      · exact False.elim (zInl_ne_zInr hM η₂ η₁ ((eq_zOPair hM hr2).symm.trans (eq_zOPair hM hr1)))
      · exact hhinj ξ₁ ξ₂ r hξ1 hξ2 ha1 ha2⟩
    exact not_embeds_zHartogs hM γ
      (embeds_trans hM hγ₁_sum (embeds_of_equinum (inf_ord_zSum_self hM oγ iγ)))

/-- Well-ordering implies the axiom of choice in `ZF`. -/
lemma axiomOfChoice_of_scottExpRule (hM : IsZFModel E) (hR : ScottExpRule E) :
    AxiomOfChoice E := by
  intro x hne
  let u := zSUnion hM x
  have hu : ∀ z, E z u ↔ ∃ a, E a x ∧ E z a := fun z =>
    (mem_zSUnion hM x z).trans (exists_congr fun _ => and_comm)
  rcases every_set_embeds_ord hM hR u with ⟨δ, hδ, g, hg, hginj⟩
  -- For each `a ∈ x`, choose `y ∈ a` minimizing `g(y) ∈ δ`.
  have hCF : FODef E (k := 3) (fun e =>
      E (e 0) (e 1) ∧ ∃ ξ, App E (e 2) (e 0) ξ ∧
        ∀ y' ξ', E y' (e 1) → App E (e 2) y' ξ' → ¬ E ξ' ξ) :=
    fo_and (fo_mem 0 1) (fo_ex (fo_and (fo_app 3 1 0)
      (fo_all (fo_all (fo_imp (fo_mem 1 4) (fo_imp (fo_app 5 1 0) (fo_not (fo_mem 0 2))))))))
  rcases zf_mkFunc hM ![g] x u hCF
      (fun a hax => by
        rcases zf_sep hM ![a, g] δ (fo_ex (fo_and (fo_mem 0 2) (fo_app 3 0 1))) with ⟨s, hs⟩
        rcases hne a hax with ⟨y₀, hy₀a⟩
        have hy₀u : E y₀ u := (hu y₀).mpr ⟨a, hax, hy₀a⟩
        have hsne : ∃ ξ, E ξ s :=
          ⟨zEval hg hy₀u, (hs _).mpr ⟨zEval_mem hg hy₀u, y₀, hy₀a, zEval_app hg hy₀u⟩⟩
        rcases ord_set_min hM (fun ξ hξ => ord_mem_ord hδ ((hs ξ).mp hξ).1) hsne
          with ⟨μ, hμs, hmin⟩
        rcases ((hs μ).mp hμs).2 with ⟨y, hya, hgy⟩
        refine ⟨y, (hu y).mpr ⟨a, hax, hya⟩, hya, μ, hgy, fun y' ξ' hy'a hgy' hlt => ?_⟩
        have hy'u : E y' u := (hu y').mpr ⟨a, hax, hy'a⟩
        have hξ'δ : E ξ' δ := app_eq_zEval hg hy'u hgy' ▸ zEval_mem hg hy'u
        rcases hmin ξ' ((hs ξ').mpr ⟨hξ'δ, y', hy'a, hgy'⟩) with rfl | hm
        · exact mem_irrefl hM μ hlt
        · exact mem_asymm hM hlt hm)
      (fun _ _ y₁ y₂ hy1 hy2 ⟨ha1, ξ₁, hg1, hm1⟩ ⟨ha2, ξ₂, hg2, hm2⟩ => by
        have hξ1 : E ξ₁ δ := app_eq_zEval hg hy1 hg1 ▸ zEval_mem hg hy1
        have hξ2 : E ξ₂ δ := app_eq_zEval hg hy2 hg2 ▸ zEval_mem hg hy2
        have eξ : ξ₁ = ξ₂ := by
          rcases ord_trichotomy hM (ord_mem_ord hδ hξ1) (ord_mem_ord hδ hξ2) with h | h | h
          · exact False.elim (hm2 y₁ ξ₁ ha1 hg1 h)
          · exact h
          · exact False.elim (hm1 y₂ ξ₂ ha2 hg2 h)
        subst eξ
        exact hginj y₁ y₂ ξ₁ hy1 hy2 hg1 hg2)
    with ⟨f, hf, hfs⟩
  exact ⟨u, f, hu, hf, fun a y hax hfa => ((hfs a y hax).mp hfa).2.1⟩

end MainProof

end Mo472614Proof

theorem OMA.solution : type_of% @OMA.S_mo_472614.main :=
  fun _ _ hM hR => Mo472614Proof.axiomOfChoice_of_scottExpRule hM hR
