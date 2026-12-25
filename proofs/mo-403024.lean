import OMAStatements.S_mo_403024

open OMA.S_mo_403024

namespace OMA.P_mo_403024

/-! ## Section 1: Basic ZF Model Lemmas -/

lemma pair_eq_iff (M : ZFModel) (x1 y1 x2 y2 : M.Carrier) :
    M.pair x1 y1 = M.pair x2 y2 ↔ (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  constructor
  · intro h
    have hx1 : M.mem x1 (M.pair x2 y2) := h ▸ (M.pair_spec x1 x1 y1).mpr (Or.inl rfl)
    have hy1 : M.mem y1 (M.pair x2 y2) := h ▸ (M.pair_spec y1 x1 y1).mpr (Or.inr rfl)
    have hx2 : M.mem x2 (M.pair x1 y1) := h.symm ▸ (M.pair_spec x2 x2 y2).mpr (Or.inl rfl)
    have hy2 : M.mem y2 (M.pair x1 y1) := h.symm ▸ (M.pair_spec y2 x2 y2).mpr (Or.inr rfl)
    rw [M.pair_spec] at hx1 hy1 hx2 hy2
    rcases hx1 with h1 | h1 <;> rcases hy1 with h2 | h2
    · exact Or.inl ⟨h1, h2.trans (by rcases hy2 with h4 | h4; exact (h4.trans h1).symm; exact (h4.trans h2).symm)⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2.trans (by rcases hx2 with h3 | h3; exact (h3.trans h1).symm; exact (h3.trans h2).symm)⟩
  · intro h
    apply M.ext
    intro z
    simp only [M.pair_spec]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact or_comm

lemma pair_self_inj (M : ZFModel) {x y : M.Carrier} (h : M.pair x x = M.pair y y) : x = y := by
  rcases (pair_eq_iff M x x y y).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

lemma op_inj (M : ZFModel) {x1 y1 x2 y2 : M.Carrier}
    (h : op M x1 y1 = op M x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hp := (pair_eq_iff M (M.pair x1 x1) (M.pair x1 y1) (M.pair x2 x2) (M.pair x2 y2)).mp h
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : x1 = x2 := pair_self_inj M h1
    subst hx
    rcases (pair_eq_iff M x1 y1 x1 y2).mp h2 with ⟨_, hy⟩ | ⟨hy1, hy2⟩
    · exact ⟨rfl, hy⟩
    · exact ⟨rfl, hy2.trans hy1⟩
  · rcases (pair_eq_iff M x1 x1 x2 y2).mp h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases (pair_eq_iff M x1 y1 x2 x2).mp h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact ⟨h1a, h2b.trans (h1a.symm.trans h1b)⟩
    · exact ⟨h1a, h2b.trans (h1a.symm.trans h1b)⟩
    · exact ⟨h1b, h2b.trans (h1b.symm.trans h1a)⟩
    · exact ⟨h1b, h2b.trans (h1b.symm.trans h1a)⟩

def bUnion (M : ZFModel) (a b : M.Carrier) : M.Carrier :=
  M.union (M.pair a b)

lemma mem_bUnion_iff (M : ZFModel) (z a b : M.Carrier) :
    M.mem z (bUnion M a b) ↔ M.mem z a ∨ M.mem z b := by
  unfold bUnion
  rw [M.union_spec]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases (M.pair_spec y a b).mp hy with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (M.pair_spec _ _ _).mpr (Or.inl rfl), hz⟩
    · exact ⟨b, (M.pair_spec _ _ _).mpr (Or.inr rfl), hz⟩

def sing (M : ZFModel) (x : M.Carrier) : M.Carrier :=
  M.pair x x

lemma mem_sing_iff (M : ZFModel) (z x : M.Carrier) :
    M.mem z (sing M x) ↔ z = x := by
  unfold sing
  rw [M.pair_spec]
  exact ⟨fun h => h.elim id id, Or.inl⟩

lemma mem_vSucc_iff (M : ZFModel) (z x : M.Carrier) :
    M.mem z (vSucc M x) ↔ M.mem z x ∨ z = x := by
  unfold vSucc
  rw [M.union_spec]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases (M.pair_spec y x (M.pair x x)).mp hy with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr ((mem_sing_iff M z x).mp hz)
  · rintro (hz | rfl)
    · exact ⟨x, (M.pair_spec _ _ _).mpr (Or.inl rfl), hz⟩
    · exact ⟨M.pair z z, (M.pair_spec _ _ _).mpr (Or.inr rfl), (M.pair_spec _ _ _).mpr (Or.inl rfl)⟩

lemma mem_natCode_iff (M : ZFModel) (z : M.Carrier) :
    ∀ n : Nat, M.mem z (natCode M n) ↔ ∃ k : Nat, k < n ∧ z = natCode M k
  | 0 => by
    simp only [natCode, Nat.not_lt_zero, false_and, exists_false, iff_false]
    exact M.empty_spec z
  | n + 1 => by
    simp only [natCode, mem_vSucc_iff, mem_natCode_iff M z n]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, rfl⟩
      · exact Or.inr rfl

lemma natCode_not_mem_self (M : ZFModel) : ∀ n : Nat, ¬ M.mem (natCode M n) (natCode M n) := by
  have aux : ∀ n : Nat, (∀ a b : Nat, a < b → b ≤ n → natCode M a ≠ natCode M b) ∧
      ¬ M.mem (natCode M n) (natCode M n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ _ hab hb => absurd hab (by omega), M.empty_spec _⟩
    | succ n ih =>
      have hne_top : ∀ a : Nat, a ≤ n → natCode M a ≠ natCode M (n + 1) := by
        intro a ha heq
        have hm : M.mem (natCode M a) (natCode M (n + 1)) :=
          (mem_natCode_iff M _ _).mpr ⟨a, Nat.lt_succ_of_le ha, rfl⟩
        rw [← heq] at hm
        rcases (mem_natCode_iff M _ _).mp hm with ⟨k, hk, hka⟩
        exact ih.1 k a hk ha hka.symm
      have hlt_all : ∀ a b : Nat, a < b → b ≤ n + 1 → natCode M a ≠ natCode M b := by
        intro a b hab hb
        rcases Nat.eq_or_lt_of_le hb with rfl | hlt
        · exact hne_top a (Nat.lt_succ_iff.mp hab)
        · exact ih.1 a b hab (Nat.lt_succ_iff.mp hlt)
      refine ⟨hlt_all, fun hself => ?_⟩
      rcases (mem_natCode_iff M _ _).mp hself with ⟨k, hk, hkeq⟩
      exact hne_top k (Nat.lt_succ_iff.mp hk) hkeq.symm
  exact fun n => (aux n).2

lemma natCode_inj (M : ZFModel) {m n : Nat} (h : natCode M m = natCode M n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hm : M.mem (natCode M m) (natCode M n) := (mem_natCode_iff M _ _).mpr ⟨m, hlt, rfl⟩
    rw [h] at hm
    exact absurd hm (natCode_not_mem_self M n)
  · exact heq
  · have hm : M.mem (natCode M n) (natCode M m) := (mem_natCode_iff M _ _).mpr ⟨n, hgt, rfl⟩
    rw [h] at hm
    exact absurd hm (natCode_not_mem_self M n)

lemma vSucc_eq_natCode_iff (M : ZFModel) {k n : Nat} :
    vSucc M (natCode M k) = natCode M (n + 1) ↔ k = n := by
  constructor
  · intro h; exact Nat.succ.inj (natCode_inj M h)
  · rintro rfl; rfl

lemma natCode_succ_ne_zero (M : ZFModel) (n : Nat) : natCode M (n + 1) ≠ natCode M 0 :=
  fun h => absurd (natCode_inj M h) (Nat.succ_ne_zero n)

lemma vSucc_inj_of_mem_natCode (M : ZFModel) {j : M.Carrier} {n : Nat}
    (hmem : M.mem j (natCode M (n + 1))) (heq : natCode M (n + 1) = vSucc M j) :
    j = natCode M n := by
  rcases (mem_natCode_iff M j (n + 1)).mp hmem with ⟨k, _, rfl⟩
  rw [(vSucc_eq_natCode_iff M).mp heq.symm]

/-! ## Section 2: Renaming, Conjunction, Implication, and Negation -/

def liftRen (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => σ k + 1

lemma consEnv_comp_liftRen {M : Type} (x : M) (env : Nat → M) (σ : Nat → Nat) :
    consEnv x env ∘ liftRen σ = consEnv x (env ∘ σ) := by
  funext k; cases k <;> rfl

def renDelta0 (σ : Nat → Nat) : Delta0Form → Delta0Form
  | .mem i j => .mem (σ i) (σ j)
  | .eq i j => .eq (σ i) (σ j)
  | .bot => .bot
  | .imp φ ψ => .imp (renDelta0 σ φ) (renDelta0 σ ψ)
  | .bex b φ => .bex (σ b) (renDelta0 (liftRen σ) φ)

lemma evalDelta0_ren {M : Type} (mem : M → M → Prop) (σ : Nat → Nat)
    (env : Nat → M) (φ : Delta0Form) :
    evalDelta0 mem env (renDelta0 σ φ) ↔ evalDelta0 mem (env ∘ σ) φ := by
  induction φ generalizing σ env with
  | mem i j => rfl
  | eq i j => rfl
  | bot => rfl
  | imp φ ψ ih1 ih2 => simp only [renDelta0, evalDelta0, ih1, ih2]
  | bex b φ ih =>
    simp only [renDelta0, evalDelta0, ih, consEnv_comp_liftRen]
    rfl

mutual
  def renSigma (σ : Nat → Nat) : ∀ {n : Nat}, SigmaForm n → SigmaForm n
    | 0, .base φ => .base (renDelta0 σ φ)
    | _ + 1, .ofPi ψ => .ofPi (renPi σ ψ)
    | _ + 1, .ex φ => .ex (renSigma (liftRen σ) φ)

  def renPi (σ : Nat → Nat) : ∀ {n : Nat}, PiForm n → PiForm n
    | 0, .base φ => .base (renDelta0 σ φ)
    | _ + 1, .ofSigma φ => .ofSigma (renSigma σ φ)
    | _ + 1, .all ψ => .all (renPi (liftRen σ) ψ)
end

mutual
  lemma evalSigma_ren {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (σ : Nat → Nat) (env : Nat → M) (φ : SigmaForm n),
        evalSigma mem env (renSigma σ φ) ↔ evalSigma mem (env ∘ σ) φ
    | 0, σ, env, .base φ => evalDelta0_ren mem σ env φ
    | _ + 1, σ, env, .ofPi ψ => evalPi_ren mem σ env ψ
    | _ + 1, σ, env, .ex φ => by
      simp only [renSigma, evalSigma, evalSigma_ren mem (liftRen σ), consEnv_comp_liftRen]

  lemma evalPi_ren {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (σ : Nat → Nat) (env : Nat → M) (ψ : PiForm n),
        evalPi mem env (renPi σ ψ) ↔ evalPi mem (env ∘ σ) ψ
    | 0, σ, env, .base φ => evalDelta0_ren mem σ env φ
    | _ + 1, σ, env, .ofSigma φ => evalSigma_ren mem σ env φ
    | _ + 1, σ, env, .all ψ => by
      simp only [renPi, evalPi, evalPi_ren mem (liftRen σ), consEnv_comp_liftRen]
end

mutual
  def piAndD0 : ∀ {n : Nat}, Delta0Form → PiForm n → PiForm n
    | 0, δ, .base φ => .base (.imp (.imp δ (.imp φ .bot)) .bot)
    | _ + 1, δ, .ofSigma φ => .ofSigma (sigmaAndD0 δ φ)
    | _ + 1, δ, .all ψ => .all (piAndD0 (renDelta0 Nat.succ δ) ψ)

  def sigmaAndD0 : ∀ {n : Nat}, Delta0Form → SigmaForm n → SigmaForm n
    | 0, δ, .base φ => .base (.imp (.imp δ (.imp φ .bot)) .bot)
    | _ + 1, δ, .ofPi ψ => .ofPi (piAndD0 δ ψ)
    | _ + 1, δ, .ex φ => .ex (sigmaAndD0 (renDelta0 Nat.succ δ) φ)
end

mutual
  def piImpD0 : ∀ {n : Nat}, Delta0Form → PiForm n → PiForm n
    | 0, δ, .base φ => .base (.imp δ φ)
    | _ + 1, δ, .ofSigma φ => .ofSigma (sigmaImpD0 δ φ)
    | _ + 1, δ, .all ψ => .all (piImpD0 (renDelta0 Nat.succ δ) ψ)

  def sigmaImpD0 : ∀ {n : Nat}, Delta0Form → SigmaForm n → SigmaForm n
    | 0, δ, .base φ => .base (.imp δ φ)
    | _ + 1, δ, .ofPi ψ => .ofPi (piImpD0 δ ψ)
    | _ + 1, δ, .ex φ => .ex (sigmaImpD0 (renDelta0 Nat.succ δ) φ)
end

mutual
  lemma evalPi_piAndD0 {M : Type} (dflt : M) (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (δ : Delta0Form) (ψ : PiForm n),
        evalPi mem env (piAndD0 δ ψ) ↔ (evalDelta0 mem env δ ∧ evalPi mem env ψ)
    | 0, env, δ, .base φ => by
      simp only [piAndD0, evalPi, evalDelta0]
      exact ⟨fun h => ⟨Classical.byContradiction fun hδ => h fun h' => absurd h' hδ,
                       Classical.byContradiction fun hφ => h fun _ h' => absurd h' hφ⟩,
             fun ⟨hδ, hφ⟩ h => h hδ hφ⟩
    | _ + 1, env, δ, .ofSigma φ => evalSigma_sigmaAndD0 dflt mem env δ φ
    | _ + 1, env, δ, .all ψ => by
      simp only [piAndD0, evalPi, evalPi_piAndD0 dflt mem, evalDelta0_ren]
      have hc : ∀ x : M, consEnv x env ∘ Nat.succ = env := fun _ => funext fun _ => rfl
      simp only [hc]
      exact ⟨fun h => ⟨(h dflt).1, fun x => (h x).2⟩, fun ⟨hδ, hψ⟩ x => ⟨hδ, hψ x⟩⟩

  lemma evalSigma_sigmaAndD0 {M : Type} (dflt : M) (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (δ : Delta0Form) (φ : SigmaForm n),
        evalSigma mem env (sigmaAndD0 δ φ) ↔ (evalDelta0 mem env δ ∧ evalSigma mem env φ)
    | 0, env, δ, .base φ => by
      simp only [sigmaAndD0, evalSigma, evalDelta0]
      exact ⟨fun h => ⟨Classical.byContradiction fun hδ => h fun h' => absurd h' hδ,
                       Classical.byContradiction fun hφ => h fun _ h' => absurd h' hφ⟩,
             fun ⟨hδ, hφ⟩ h => h hδ hφ⟩
    | _ + 1, env, δ, .ofPi ψ => evalPi_piAndD0 dflt mem env δ ψ
    | _ + 1, env, δ, .ex φ => by
      simp only [sigmaAndD0, evalSigma, evalSigma_sigmaAndD0 dflt mem, evalDelta0_ren]
      have hc : ∀ x : M, consEnv x env ∘ Nat.succ = env := fun _ => funext fun _ => rfl
      simp only [hc]
      exact ⟨fun ⟨x, hδ, hφ⟩ => ⟨hδ, x, hφ⟩, fun ⟨hδ, x, hφ⟩ => ⟨x, hδ, hφ⟩⟩
end

mutual
  lemma evalPi_piImpD0 {M : Type} (dflt : M) (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (δ : Delta0Form) (ψ : PiForm n),
        evalPi mem env (piImpD0 δ ψ) ↔ (evalDelta0 mem env δ → evalPi mem env ψ)
    | 0, _, _, .base _ => Iff.rfl
    | _ + 1, env, δ, .ofSigma φ => evalSigma_sigmaImpD0 dflt mem env δ φ
    | _ + 1, env, δ, .all ψ => by
      simp only [piImpD0, evalPi, evalPi_piImpD0 dflt mem, evalDelta0_ren]
      have hc : ∀ x : M, consEnv x env ∘ Nat.succ = env := fun _ => funext fun _ => rfl
      simp only [hc]
      exact ⟨fun h hδ x => h x hδ, fun h x hδ => h hδ x⟩

  lemma evalSigma_sigmaImpD0 {M : Type} (dflt : M) (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (δ : Delta0Form) (φ : SigmaForm n),
        evalSigma mem env (sigmaImpD0 δ φ) ↔ (evalDelta0 mem env δ → evalSigma mem env φ)
    | 0, _, _, .base _ => Iff.rfl
    | _ + 1, env, δ, .ofPi ψ => evalPi_piImpD0 dflt mem env δ ψ
    | _ + 1, env, δ, .ex φ => by
      simp only [sigmaImpD0, evalSigma, evalSigma_sigmaImpD0 dflt mem, evalDelta0_ren]
      have hc : ∀ x : M, consEnv x env ∘ Nat.succ = env := fun _ => funext fun _ => rfl
      simp only [hc]
      constructor
      · intro ⟨x, h⟩ hδ; exact ⟨x, h hδ⟩
      · intro h
        by_cases hδ : evalDelta0 mem env δ
        · rcases h hδ with ⟨x, hx⟩; exact ⟨x, fun _ => hx⟩
        · exact ⟨dflt, fun h' => absurd h' hδ⟩
end

mutual
  def negSigma : ∀ {n : Nat}, SigmaForm n → PiForm n
    | 0, .base φ => .base (.imp φ .bot)
    | _ + 1, .ofPi ψ => .ofSigma (negPi ψ)
    | _ + 1, .ex φ => .all (negSigma φ)

  def negPi : ∀ {n : Nat}, PiForm n → SigmaForm n
    | 0, .base φ => .base (.imp φ .bot)
    | _ + 1, .ofSigma φ => .ofPi (negSigma φ)
    | _ + 1, .all ψ => .ex (negPi ψ)
end

mutual
  lemma evalPi_negSigma {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (φ : SigmaForm n),
        evalPi mem env (negSigma φ) ↔ ¬ evalSigma mem env φ
    | 0, _, .base _ => Iff.rfl
    | _ + 1, env, .ofPi ψ => evalSigma_negPi mem env ψ
    | _ + 1, env, .ex φ => by
      simp only [negSigma, evalPi, evalSigma, evalPi_negSigma mem]
      exact ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩

  lemma evalSigma_negPi {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (ψ : PiForm n),
        evalSigma mem env (negPi ψ) ↔ ¬ evalPi mem env ψ
    | 0, _, .base _ => Iff.rfl
    | _ + 1, env, .ofSigma φ => evalPi_negSigma mem env φ
    | _ + 1, env, .all ψ => by
      simp only [negPi, evalSigma, evalPi, evalSigma_negPi mem]
      exact ⟨fun ⟨x, hx⟩ h => hx (h x), fun h =>
        Classical.byContradiction fun hne =>
          h fun x => Classical.byContradiction fun hx => hne ⟨x, hx⟩⟩
end

/-! ## Section 3: Level-Indexed `Δ₀` Builder DSL -/

def stackEnv {M : Type} (vs : Nat → M) (d : Nat) : Nat → M :=
  fun k => vs (d - 1 - k)

def pushVar {M : Type} (vs : Nat → M) (d : Nat) (x : M) : Nat → M :=
  fun i => if i = d then x else vs i

@[simp] lemma pushVar_self {M : Type} (vs : Nat → M) (d : Nat) (x : M) :
    pushVar vs d x d = x := by simp [pushVar]

lemma pushVar_lt {M : Type} (vs : Nat → M) {d i : Nat} (x : M) (hi : i < d) :
    pushVar vs d x i = vs i := by simp [pushVar, Nat.ne_of_lt hi]

lemma stackEnv_pushVar {M : Type} (vs : Nat → M) {d : Nat} (hd : 0 < d) (x : M) :
    stackEnv (pushVar vs d x) (d + 1) = consEnv x (stackEnv vs d) := by
  funext k
  cases k with
  | zero => simp [stackEnv, consEnv, pushVar]
  | succ k =>
    have hidx : d + 1 - 1 - (k + 1) = d - 1 - k := by omega
    simp only [stackEnv, consEnv, hidx]
    have hne : d - 1 - k ≠ d := by omega
    simp [pushVar, hne]

lemma stackEnv_eval_var {M : Type} (vs : Nat → M) {d i : Nat} (hi : i < d) :
    stackEnv vs d (d - 1 - i) = vs i := by
  have : d - 1 - (d - 1 - i) = i := by omega
  simp [stackEnv, this]

abbrev D0 := Nat → Delta0Form

def dBot : D0 := fun _ => .bot
def dImp (a b : D0) : D0 := fun d => .imp (a d) (b d)
def dNot (a : D0) : D0 := dImp a dBot
def dTrue : D0 := dImp dBot dBot
def dAnd (a b : D0) : D0 := dNot (dImp a (dNot b))
def dOr (a b : D0) : D0 := dImp (dNot a) b
def dIff (a b : D0) : D0 := dAnd (dImp a b) (dImp b a)
def dMem (a b : Nat) : D0 := fun d => .mem (d - 1 - a) (d - 1 - b)
def dEq (a b : Nat) : D0 := fun d => .eq (d - 1 - a) (d - 1 - b)
def dNe (a b : Nat) : D0 := dNot (dEq a b)
def dBex (b : Nat) (body : Nat → D0) : D0 := fun d => .bex (d - 1 - b) (body d (d + 1))
def dBall (b : Nat) (body : Nat → D0) : D0 := dNot (dBex b (fun v => dNot (body v)))

def dEval {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (φ : D0) : Prop :=
  evalDelta0 mem (stackEnv vs d) (φ d)

@[simp] lemma dEval_bot {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) :
    dEval mem vs d dBot ↔ False := Iff.rfl

@[simp] lemma dEval_true {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) :
    dEval mem vs d dTrue ↔ True := by simp [dEval, dTrue, dImp, dBot, evalDelta0]

@[simp] lemma dEval_imp {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (a b : D0) :
    dEval mem vs d (dImp a b) ↔ (dEval mem vs d a → dEval mem vs d b) := Iff.rfl

@[simp] lemma dEval_not {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (a : D0) :
    dEval mem vs d (dNot a) ↔ ¬ dEval mem vs d a := Iff.rfl

@[simp] lemma dEval_and {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (a b : D0) :
    dEval mem vs d (dAnd a b) ↔ (dEval mem vs d a ∧ dEval mem vs d b) := by
  simp only [dAnd, dNot, dEval_imp, dEval_bot]
  exact ⟨fun h => ⟨Classical.byContradiction fun ha => h fun h' => absurd h' ha,
                   Classical.byContradiction fun hb => h fun _ h' => absurd h' hb⟩,
         fun ⟨ha, hb⟩ h => h ha hb⟩

@[simp] lemma dEval_or {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (a b : D0) :
    dEval mem vs d (dOr a b) ↔ (dEval mem vs d a ∨ dEval mem vs d b) := by
  simp only [dOr, dNot, dEval_imp, dEval_bot]
  constructor
  · intro h
    by_cases ha : dEval mem vs d a
    · exact Or.inl ha
    · exact Or.inr (h ha)
  · rintro (ha | hb) hna
    · exact absurd ha hna
    · exact hb

@[simp] lemma dEval_iff {M : Type} (mem : M → M → Prop) (vs : Nat → M) (d : Nat) (a b : D0) :
    dEval mem vs d (dIff a b) ↔ (dEval mem vs d a ↔ dEval mem vs d b) := by
  simp only [dIff, dEval_and, dEval_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

lemma dEval_mem {M : Type} (mem : M → M → Prop) (vs : Nat → M) {d a b : Nat}
    (ha : a < d) (hb : b < d) :
    dEval mem vs d (dMem a b) ↔ mem (vs a) (vs b) := by
  simp [dEval, dMem, evalDelta0, stackEnv_eval_var vs ha, stackEnv_eval_var vs hb]

lemma dEval_eq {M : Type} (mem : M → M → Prop) (vs : Nat → M) {d a b : Nat}
    (ha : a < d) (hb : b < d) :
    dEval mem vs d (dEq a b) ↔ vs a = vs b := by
  simp [dEval, dEq, evalDelta0, stackEnv_eval_var vs ha, stackEnv_eval_var vs hb]

lemma dEval_ne {M : Type} (mem : M → M → Prop) (vs : Nat → M) {d a b : Nat}
    (ha : a < d) (hb : b < d) :
    dEval mem vs d (dNe a b) ↔ vs a ≠ vs b := by
  simp [dNe, dEval_not, dEval_eq mem vs ha hb]

lemma dEval_bex {M : Type} (mem : M → M → Prop) (vs : Nat → M) {d b : Nat}
    (hb : b < d) (body : Nat → D0) :
    dEval mem vs d (dBex b body) ↔
      ∃ x : M, mem x (vs b) ∧ dEval mem (pushVar vs d x) (d + 1) (body d) := by
  simp only [dEval, dBex, evalDelta0, stackEnv_eval_var vs hb, stackEnv_pushVar vs (by omega : 0 < d)]

lemma dEval_ball {M : Type} (mem : M → M → Prop) (vs : Nat → M) {d b : Nat}
    (hb : b < d) (body : Nat → D0) :
    dEval mem vs d (dBall b body) ↔
      ∀ x : M, mem x (vs b) → dEval mem (pushVar vs d x) (d + 1) (body d) := by
  simp only [dBall, dEval_not, dEval_bex mem vs hb]
  exact ⟨fun h x hx => Classical.byContradiction fun hc => h ⟨x, hx, hc⟩,
         fun h ⟨x, hx, hc⟩ => hc (h x hx)⟩

/-! ## Section 4: `Δ₀` Set-Theory Predicates -/

def dIsEmpty (z : Nat) : D0 := dBall z (fun _ => dBot)

def dIsPair (z x y : Nat) : D0 :=
  dAnd (dMem x z) (dAnd (dMem y z) (dBall z (fun w => dOr (dEq w x) (dEq w y))))

def dIsSing (z x : Nat) : D0 := dIsPair z x x

def dIsOp (z x y : Nat) : D0 :=
  dBex z (fun u => dBex z (fun v =>
    dAnd (dIsSing u x) (dAnd (dIsPair v x y) (dIsPair z u v))))

def dWithOp (z : Nat) (body : Nat → Nat → D0) : D0 :=
  dBex z (fun u => dBex z (fun v =>
    dBex u (fun x => dBex v (fun y =>
      dAnd (dIsSing u x) (dAnd (dIsPair v x y) (dAnd (dIsPair z u v) (body x y)))))))

def dForOp (z : Nat) (body : Nat → Nat → D0) : D0 :=
  dBall z (fun u => dBall z (fun v =>
    dBall u (fun x => dBall v (fun y =>
      dImp (dIsSing u x) (dImp (dIsPair v x y) (dImp (dIsPair z u v) (body x y)))))))

def dIsOpPair (z : Nat) : D0 := dWithOp z (fun _ _ => dTrue)

def dIsVSucc (z x : Nat) : D0 :=
  dAnd (dMem x z) (dAnd (dBall x (fun w => dMem w z)) (dBall z (fun w => dOr (dMem w x) (dEq w x))))

def dIsNat : Nat → Nat → D0
  | 0, z => dIsEmpty z
  | k + 1, z => dBex z (fun x => dAnd (dIsNat k x) (dIsVSucc z x))

lemma dEval_isEmpty (M : ZFModel) (vs : Nat → M.Carrier) {d z : Nat} (hz : z < d) :
    dEval M.mem vs d (dIsEmpty z) ↔ vs z = M.empty := by
  rw [dIsEmpty, dEval_ball M.mem vs hz]
  simp only [dEval_bot]
  constructor
  · intro h; apply M.ext; intro w; exact ⟨fun hw => (h w hw).elim, fun hw => (M.empty_spec w hw).elim⟩
  · intro h w hw; rw [h] at hw; exact M.empty_spec w hw

lemma dEval_isPair (M : ZFModel) (vs : Nat → M.Carrier) {d z x y : Nat}
    (hz : z < d) (hx : x < d) (hy : y < d) :
    dEval M.mem vs d (dIsPair z x y) ↔ vs z = M.pair (vs x) (vs y) := by
  rw [dIsPair, dEval_and, dEval_and, dEval_mem M.mem vs hx hz, dEval_mem M.mem vs hy hz,
      dEval_ball M.mem vs hz]
  have hbody : ∀ w : M.Carrier,
      dEval M.mem (pushVar vs d w) (d + 1) (dOr (dEq d x) (dEq d y)) ↔ w = vs x ∨ w = vs y := by
    intro w
    rw [dEval_or, dEval_eq M.mem _ (by omega) (by omega), dEval_eq M.mem _ (by omega) (by omega),
        pushVar_self, pushVar_lt vs w hx, pushVar_lt vs w hy]
  simp only [hbody]
  constructor
  · rintro ⟨hxz, hyz, hall⟩
    apply M.ext; intro w; rw [M.pair_spec]
    exact ⟨hall w, fun hw => by rcases hw with rfl | rfl <;> assumption⟩
  · intro h
    rw [h]
    exact ⟨(M.pair_spec _ _ _).mpr (Or.inl rfl), (M.pair_spec _ _ _).mpr (Or.inr rfl),
           fun w hw => (M.pair_spec _ _ _).mp hw⟩

lemma dEval_isSing (M : ZFModel) (vs : Nat → M.Carrier) {d z x : Nat}
    (hz : z < d) (hx : x < d) :
    dEval M.mem vs d (dIsSing z x) ↔ vs z = M.pair (vs x) (vs x) :=
  dEval_isPair M vs hz hx hx

lemma dEval_isOp (M : ZFModel) (vs : Nat → M.Carrier) {d z x y : Nat}
    (hz : z < d) (hx : x < d) (hy : y < d) :
    dEval M.mem vs d (dIsOp z x y) ↔ vs z = op M (vs x) (vs y) := by
  rw [dIsOp, dEval_bex M.mem vs hz]
  constructor
  · rintro ⟨u, _, h1⟩
    rw [dEval_bex M.mem _ (by omega)] at h1
    rcases h1 with ⟨v, _, h2⟩
    rw [dEval_and, dEval_and,
        dEval_isSing M _ (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega)] at h2
    simp only [pushVar_self,
               pushVar_lt _ _ (show d < d + 1 by omega),
               pushVar_lt _ _ (show x < d + 1 by omega),
               pushVar_lt _ _ (show y < d + 1 by omega),
               pushVar_lt _ _ (show z < d + 1 by omega),
               pushVar_lt _ _ hx, pushVar_lt _ _ hy, pushVar_lt _ _ hz] at h2
    rw [h2.2.2, h2.1, h2.2.1]; rfl
  · rintro h
    refine ⟨M.pair (vs x) (vs x), by rw [h]; exact (M.pair_spec _ _ _).mpr (Or.inl rfl), ?_⟩
    rw [dEval_bex M.mem _ (by omega)]
    refine ⟨M.pair (vs x) (vs y), ?_, ?_⟩
    · rw [pushVar_lt _ _ hz, h]; exact (M.pair_spec _ _ _).mpr (Or.inr rfl)
    · rw [dEval_and, dEval_and,
          dEval_isSing M _ (by omega) (by omega),
          dEval_isPair M _ (by omega) (by omega) (by omega),
          dEval_isPair M _ (by omega) (by omega) (by omega)]
      simp only [pushVar_self,
                 pushVar_lt _ _ (show d < d + 1 by omega),
                 pushVar_lt _ _ (show x < d + 1 by omega),
                 pushVar_lt _ _ (show y < d + 1 by omega),
                 pushVar_lt _ _ (show z < d + 1 by omega),
                 pushVar_lt _ _ hx, pushVar_lt _ _ hy, pushVar_lt _ _ hz]
      exact ⟨trivial, trivial, h⟩

lemma dEval_withOp (M : ZFModel) (vs : Nat → M.Carrier) {d z : Nat} (hz : z < d)
    (body : Nat → Nat → D0) (P : M.Carrier → M.Carrier → Prop)
    (hbody : ∀ (vs' : Nat → M.Carrier) (d' xi yi : Nat),
      d ≤ d' → xi < d' → yi < d' →
      (∀ i, i < d → vs' i = vs i) →
      (dEval M.mem vs' d' (body xi yi) ↔ P (vs' xi) (vs' yi))) :
    dEval M.mem vs d (dWithOp z body) ↔ ∃ x y : M.Carrier, vs z = op M x y ∧ P x y := by
  rw [dWithOp, dEval_bex M.mem vs hz]
  constructor
  · rintro ⟨u, _, h1⟩
    rw [dEval_bex M.mem _ (by omega)] at h1
    rcases h1 with ⟨v, _, h2⟩
    rw [dEval_bex M.mem _ (by omega)] at h2
    rcases h2 with ⟨x, _, h3⟩
    rw [dEval_bex M.mem _ (by omega)] at h3
    rcases h3 with ⟨y, _, h4⟩
    rw [dEval_and, dEval_and, dEval_and,
        dEval_isSing M _ (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega)] at h4
    have hpre : ∀ i, i < d →
        pushVar (pushVar (pushVar (pushVar vs d u) (d + 1) v) (d + 2) x) (d + 3) y i = vs i := by
      intro i hi
      simp only [pushVar_lt _ _ (by omega : i < d + 3),
                 pushVar_lt _ _ (by omega : i < d + 2),
                 pushVar_lt _ _ (by omega : i < d + 1),
                 pushVar_lt _ _ hi]
    rw [hbody _ (d + 4) (d + 2) (d + 3) (by omega) (by omega) (by omega) hpre] at h4
    simp only [pushVar_self,
               pushVar_lt _ _ (show d + 2 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 3 by omega),
               pushVar_lt _ _ (show d < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 1 by omega),
               pushVar_lt _ _ (show z < d + 3 by omega),
               pushVar_lt _ _ (show z < d + 2 by omega),
               pushVar_lt _ _ (show z < d + 1 by omega),
               pushVar_lt _ _ hz] at h4
    exact ⟨x, y, by rw [h4.2.2.1, h4.1, h4.2.1]; rfl, h4.2.2.2⟩
  · rintro ⟨x, y, hop, hP⟩
    refine ⟨M.pair x x, by rw [hop]; exact (M.pair_spec _ _ _).mpr (Or.inl rfl), ?_⟩
    rw [dEval_bex M.mem _ (by omega)]
    refine ⟨M.pair x y, by simp only [pushVar_lt _ _ hz, hop]; exact (M.pair_spec _ _ _).mpr (Or.inr rfl), ?_⟩
    rw [dEval_bex M.mem _ (by omega)]
    refine ⟨x, by simp only [pushVar_lt _ _ (show d < d + 1 by omega), pushVar_self]; exact (M.pair_spec _ _ _).mpr (Or.inl rfl), ?_⟩
    rw [dEval_bex M.mem _ (by omega)]
    refine ⟨y, by simp only [pushVar_lt _ _ (show d + 1 < d + 2 by omega), pushVar_self]; exact (M.pair_spec _ _ _).mpr (Or.inr rfl), ?_⟩
    rw [dEval_and, dEval_and, dEval_and,
        dEval_isSing M _ (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega)]
    have hpre : ∀ i, i < d →
        pushVar (pushVar (pushVar (pushVar vs d (M.pair x x)) (d + 1) (M.pair x y)) (d + 2) x) (d + 3) y i = vs i := by
      intro i hi
      simp only [pushVar_lt _ _ (by omega : i < d + 3),
                 pushVar_lt _ _ (by omega : i < d + 2),
                 pushVar_lt _ _ (by omega : i < d + 1),
                 pushVar_lt _ _ hi]
    rw [hbody _ (d + 4) (d + 2) (d + 3) (by omega) (by omega) (by omega) hpre]
    simp only [pushVar_self,
               pushVar_lt _ _ (show d + 2 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 3 by omega),
               pushVar_lt _ _ (show d < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 1 by omega),
               pushVar_lt _ _ (show z < d + 3 by omega),
               pushVar_lt _ _ (show z < d + 2 by omega),
               pushVar_lt _ _ (show z < d + 1 by omega),
               pushVar_lt _ _ hz]
    exact ⟨trivial, trivial, hop, hP⟩

lemma dEval_forOp (M : ZFModel) (vs : Nat → M.Carrier) {d z : Nat} (hz : z < d)
    (body : Nat → Nat → D0) (P : M.Carrier → M.Carrier → Prop)
    (hbody : ∀ (vs' : Nat → M.Carrier) (d' xi yi : Nat),
      d ≤ d' → xi < d' → yi < d' →
      (∀ i, i < d → vs' i = vs i) →
      (dEval M.mem vs' d' (body xi yi) ↔ P (vs' xi) (vs' yi))) :
    dEval M.mem vs d (dForOp z body) ↔ ∀ x y : M.Carrier, vs z = op M x y → P x y := by
  rw [dForOp, dEval_ball M.mem vs hz]
  constructor
  · intro h x y hop
    have h1 := h (M.pair x x) (by rw [hop]; exact (M.pair_spec _ _ _).mpr (Or.inl rfl))
    rw [dEval_ball M.mem _ (by omega)] at h1
    have h2 := h1 (M.pair x y) (by simp only [pushVar_lt _ _ hz, hop]; exact (M.pair_spec _ _ _).mpr (Or.inr rfl))
    rw [dEval_ball M.mem _ (by omega)] at h2
    have h3 := h2 x (by simp only [pushVar_lt _ _ (show d < d + 1 by omega), pushVar_self]; exact (M.pair_spec _ _ _).mpr (Or.inl rfl))
    rw [dEval_ball M.mem _ (by omega)] at h3
    have h4 := h3 y (by simp only [pushVar_lt _ _ (show d + 1 < d + 2 by omega), pushVar_self]; exact (M.pair_spec _ _ _).mpr (Or.inr rfl))
    rw [dEval_imp, dEval_imp, dEval_imp,
        dEval_isSing M _ (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega)] at h4
    have hpre : ∀ i, i < d →
        pushVar (pushVar (pushVar (pushVar vs d (M.pair x x)) (d + 1) (M.pair x y)) (d + 2) x) (d + 3) y i = vs i := by
      intro i hi
      simp only [pushVar_lt _ _ (by omega : i < d + 3),
                 pushVar_lt _ _ (by omega : i < d + 2),
                 pushVar_lt _ _ (by omega : i < d + 1),
                 pushVar_lt _ _ hi]
    rw [hbody _ (d + 4) (d + 2) (d + 3) (by omega) (by omega) (by omega) hpre] at h4
    simp only [pushVar_self,
               pushVar_lt _ _ (show d + 2 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 3 by omega),
               pushVar_lt _ _ (show d < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 1 by omega),
               pushVar_lt _ _ (show z < d + 3 by omega),
               pushVar_lt _ _ (show z < d + 2 by omega),
               pushVar_lt _ _ (show z < d + 1 by omega),
               pushVar_lt _ _ hz] at h4
    exact h4 trivial trivial hop
  · intro h u _
    rw [dEval_ball M.mem _ (by omega)]; intro v _
    rw [dEval_ball M.mem _ (by omega)]; intro x _
    rw [dEval_ball M.mem _ (by omega)]; intro y _
    rw [dEval_imp, dEval_imp, dEval_imp,
        dEval_isSing M _ (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega),
        dEval_isPair M _ (by omega) (by omega) (by omega)]
    have hpre : ∀ i, i < d →
        pushVar (pushVar (pushVar (pushVar vs d u) (d + 1) v) (d + 2) x) (d + 3) y i = vs i := by
      intro i hi
      simp only [pushVar_lt _ _ (by omega : i < d + 3),
                 pushVar_lt _ _ (by omega : i < d + 2),
                 pushVar_lt _ _ (by omega : i < d + 1),
                 pushVar_lt _ _ hi]
    rw [hbody _ (d + 4) (d + 2) (d + 3) (by omega) (by omega) (by omega) hpre]
    simp only [pushVar_self,
               pushVar_lt _ _ (show d + 2 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 3 by omega),
               pushVar_lt _ _ (show d + 1 < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 3 by omega),
               pushVar_lt _ _ (show d < d + 2 by omega),
               pushVar_lt _ _ (show d < d + 1 by omega),
               pushVar_lt _ _ (show z < d + 3 by omega),
               pushVar_lt _ _ (show z < d + 2 by omega),
               pushVar_lt _ _ (show z < d + 1 by omega),
               pushVar_lt _ _ hz]
    intro hu hv hzop
    exact h x y (by rw [hzop, hu, hv]; rfl)

lemma dEval_isOpPair (M : ZFModel) (vs : Nat → M.Carrier) {d z : Nat} (hz : z < d) :
    dEval M.mem vs d (dIsOpPair z) ↔ ∃ x y : M.Carrier, vs z = op M x y := by
  unfold dIsOpPair
  simpa using dEval_withOp M vs hz (fun _ _ => dTrue) (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => dEval_true M.mem _ _)

lemma dEval_isVSucc (M : ZFModel) (vs : Nat → M.Carrier) {d z x : Nat}
    (hz : z < d) (hx : x < d) :
    dEval M.mem vs d (dIsVSucc z x) ↔ vs z = vSucc M (vs x) := by
  rw [dIsVSucc, dEval_and, dEval_and, dEval_mem M.mem vs hx hz,
      dEval_ball M.mem vs hx, dEval_ball M.mem vs hz]
  have hsub : ∀ w : M.Carrier,
      dEval M.mem (pushVar vs d w) (d + 1) (dMem d z) ↔ M.mem w (vs z) := fun w => by
    rw [dEval_mem M.mem _ (by omega) (by omega), pushVar_self, pushVar_lt vs w hz]
  have hsup : ∀ w : M.Carrier,
      dEval M.mem (pushVar vs d w) (d + 1) (dOr (dMem d x) (dEq d x)) ↔ M.mem w (vs x) ∨ w = vs x := fun w => by
    rw [dEval_or, dEval_mem M.mem _ (by omega) (by omega), dEval_eq M.mem _ (by omega) (by omega),
        pushVar_self, pushVar_lt vs w hx]
  simp only [hsub, hsup]
  constructor
  · rintro ⟨hxz, hsub', hsup'⟩
    apply M.ext; intro w; rw [mem_vSucc_iff]
    exact ⟨hsup' w, fun hw => hw.elim (hsub' w) (fun he => he ▸ hxz)⟩
  · intro h
    rw [h]
    exact ⟨(mem_vSucc_iff M _ _).mpr (Or.inr rfl),
           fun w hw => (mem_vSucc_iff M w _).mpr (Or.inl hw),
           fun w hw => (mem_vSucc_iff M w _).mp hw⟩

lemma dEval_isNat (M : ZFModel) :
    ∀ (k : Nat) (vs : Nat → M.Carrier) {d z : Nat}, z < d →
      (dEval M.mem vs d (dIsNat k z) ↔ vs z = natCode M k)
  | 0, vs, _, z, hz => dEval_isEmpty M vs hz
  | k + 1, vs, d, z, hz => by
    rw [dIsNat, dEval_bex M.mem vs hz]
    constructor
    · rintro ⟨x, _, h⟩
      rw [dEval_and, dEval_isNat M k _ (by omega), dEval_isVSucc M _ (by omega) (by omega)] at h
      simp only [pushVar_self, pushVar_lt vs x hz] at h
      rw [h.2, h.1]; rfl
    · rintro h
      refine ⟨natCode M k, by rw [h]; exact (mem_vSucc_iff M _ _).mpr (Or.inr rfl), ?_⟩
      rw [dEval_and, dEval_isNat M k _ (by omega), dEval_isVSucc M _ (by omega) (by omega)]
      simp only [pushVar_self, pushVar_lt vs _ hz]
      exact ⟨trivial, h⟩

/-! ## Section 5: Functions, Environments, Lookups, Shifts, Tables, Chains -/

def IsFunc (M : ZFModel) (f : M.Carrier) : Prop :=
  (∀ a, M.mem a f → ∃ k v, a = op M k v) ∧
  (∀ k v1 v2, M.mem (op M k v1) f → M.mem (op M k v2) f → v1 = v2)

def IsEnv (M : ZFModel) (e : M.Carrier) : Prop :=
  ∃ f p, e = op M f p ∧ IsFunc M f

def Lookup (M : ZFModel) (e i v : M.Carrier) : Prop :=
  ∃ f p, e = op M f p ∧
    (M.mem (op M i v) f ∨ ((∀ w, ¬ M.mem (op M i w) f) ∧ v = p))

def IsShiftEnv (M : ZFModel) (e' x e : M.Carrier) : Prop :=
  ∃ f' p' f p, e' = op M f' p' ∧ e = op M f p ∧
    IsFunc M f' ∧ IsFunc M f ∧ p' = p ∧
    M.mem (op M (natCode M 0) x) f' ∧
    (∀ k v, M.mem (op M k v) f → M.mem (op M (vSucc M k) v) f') ∧
    (∀ k' v', M.mem (op M k' v') f' →
      (k' = natCode M 0 ∧ v' = x) ∨
      (∃ k, M.mem k k' ∧ k' = vSucc M k ∧ M.mem (op M k v') f))

def Represents (M : ZFModel) (e : M.Carrier) (env : Nat → M.Carrier) : Prop :=
  ∃ f p, e = op M f p ∧ IsFunc M f ∧
    (∀ k v, M.mem (op M k v) f → ∃ i : Nat, k = natCode M i) ∧
    (∀ i : Nat, Lookup M e (natCode M i) (env i))

def IsTableEntryRule (M : ZFModel) (S c e b : M.Carrier) : Prop :=
  IsEnv M e ∧ (b = natCode M 0 ∨ b = natCode M 1) ∧
  ( (∃ i j, c = op M (natCode M 0) (op M i j) ∧
      (b = natCode M 1 ↔ ∃ vi vj, Lookup M e i vi ∧ Lookup M e j vj ∧ M.mem vi vj)) ∨
    (∃ i j, c = op M (natCode M 1) (op M i j) ∧
      (b = natCode M 1 ↔ ∃ vi vj, Lookup M e i vi ∧ Lookup M e j vj ∧ vi = vj)) ∨
    (c = op M (natCode M 2) (natCode M 0) ∧ b = natCode M 0) ∨
    (∃ c1 c2, c = op M (natCode M 3) (op M c1 c2) ∧
      ∃ b1 b2, M.mem (op M (op M c1 e) b1) S ∧ M.mem (op M (op M c2 e) b2) S ∧
        (b = natCode M 1 ↔ (b1 = natCode M 1 → b2 = natCode M 1))) ∨
    (∃ i c1, c = op M (natCode M 4) (op M i c1) ∧
      (b = natCode M 1 → ∃ v, Lookup M e i v ∧ ∃ x, M.mem x v ∧
        ∃ e1, IsShiftEnv M e1 x e ∧ M.mem (op M (op M c1 e1) (natCode M 1)) S) ∧
      (b = natCode M 0 → ∃ v, Lookup M e i v ∧ ∀ x, M.mem x v →
        ∃ e1, IsShiftEnv M e1 x e ∧ M.mem (op M (op M c1 e1) (natCode M 0)) S)) )

def IsDelta0Table (M : ZFModel) (S : M.Carrier) : Prop :=
  ∀ t, M.mem t S → ∃ c e b, t = op M (op M c e) b ∧ IsTableEntryRule M S c e b

def IsChain (M : ZFModel) (T k e eEnd : M.Carrier) : Prop :=
  IsFunc M T ∧
  M.mem (op M (natCode M 0) e) T ∧
  M.mem (op M k eEnd) T ∧
  (∀ j e', M.mem (op M j e') T →
    (j = natCode M 0 ∧ e' = e) ∨
    (∃ j0 e0 x, M.mem j0 j ∧ j = vSucc M j0 ∧ M.mem (op M j0 e0) T ∧ IsShiftEnv M e' x e0))

/-! ### `D0` encodings of the predicates -/

def dIsFunc (f : Nat) : D0 :=
  dAnd (dBall f (fun a => dIsOpPair a))
       (dBall f (fun a => dBall f (fun b =>
         dWithOp a (fun k1 v1 => dWithOp b (fun k2 v2 => dImp (dEq k1 k2) (dEq v1 v2))))))

def dIsEnv (e : Nat) : D0 := dWithOp e (fun f _ => dIsFunc f)

def dIsPairEnv (pe x p : Nat) : D0 :=
  dWithOp pe (fun s p' =>
    dAnd (dEq p' p)
      (dBex s (fun pr =>
        dAnd (dIsSing s pr)
          (dWithOp pr (fun k v => dAnd (dIsNat 0 k) (dEq v x))))))

def dMemInFunc (f k v : Nat) : D0 := dBex f (fun a => dIsOp a k v)

def dKeyInFunc (f k : Nat) : D0 := dBex f (fun a => dWithOp a (fun k' _ => dEq k' k))

def dWithLookup (e i : Nat) (body : Nat → D0) : D0 :=
  dWithOp e (fun f p =>
    dOr (dBex f (fun a => dWithOp a (fun k v => dAnd (dEq k i) (body v))))
        (dAnd (dNot (dKeyInFunc f i)) (body p)))

def dIsShiftEnv (e' x e : Nat) : D0 :=
  dWithOp e' (fun f' p' =>
    dWithOp e (fun f p =>
      dAnd (dIsFunc f') (dAnd (dIsFunc f) (dAnd (dEq p' p)
        (dAnd (dBex f' (fun a => dWithOp a (fun k v => dAnd (dIsNat 0 k) (dEq v x))))
          (dAnd
            (dBall f (fun a => dForOp a (fun k v =>
              dBex f' (fun a' => dWithOp a' (fun k' v' =>
                dAnd (dIsVSucc k' k) (dEq v' v))))))
            (dBall f' (fun a' => dForOp a' (fun k' v' =>
              dOr (dAnd (dIsNat 0 k') (dEq v' x))
                  (dBex k' (fun k => dAnd (dIsVSucc k' k) (dMemInFunc f k v'))))))))))))

def dHasEntryNat (S c e : Nat) (k : Nat) : D0 :=
  dBex S (fun t => dWithOp t (fun ce b => dAnd (dIsNat k b) (dIsOp ce c e)))

def dIsTableEntryRule (S c e b : Nat) : D0 :=
  dAnd (dIsEnv e) (dAnd (dOr (dIsNat 0 b) (dIsNat 1 b))
    (dWithOp c (fun tag arg =>
      dOr (dAnd (dIsNat 0 tag)
            (dWithOp arg (fun i j =>
              dIff (dIsNat 1 b) (dWithLookup e i (fun vi => dWithLookup e j (fun vj => dMem vi vj))))))
      (dOr (dAnd (dIsNat 1 tag)
            (dWithOp arg (fun i j =>
              dIff (dIsNat 1 b) (dWithLookup e i (fun vi => dWithLookup e j (fun vj => dEq vi vj))))))
      (dOr (dAnd (dIsNat 2 tag) (dAnd (dIsNat 0 arg) (dIsNat 0 b)))
      (dOr (dAnd (dIsNat 3 tag)
            (dWithOp arg (fun c1 c2 =>
              dBex S (fun t1 => dWithOp t1 (fun ce1 b1 => dAnd (dIsOp ce1 c1 e)
                (dBex S (fun t2 => dWithOp t2 (fun ce2 b2 => dAnd (dIsOp ce2 c2 e)
                  (dIff (dIsNat 1 b) (dImp (dIsNat 1 b1) (dIsNat 1 b2)))))))))))
           (dAnd (dIsNat 4 tag)
            (dWithOp arg (fun i c1 =>
              dAnd
                (dImp (dIsNat 1 b) (dWithLookup e i (fun v => dBex v (fun x =>
                  dBex S (fun t1 => dWithOp t1 (fun ce1 b1 =>
                    dWithOp ce1 (fun c1' e1 =>
                      dAnd (dEq c1' c1) (dAnd (dIsNat 1 b1) (dIsShiftEnv e1 x e)))))))))
                (dImp (dIsNat 0 b) (dWithLookup e i (fun v => dBall v (fun x =>
                  dBex S (fun t1 => dWithOp t1 (fun ce1 b1 =>
                    dWithOp ce1 (fun c1' e1 =>
                      dAnd (dEq c1' c1) (dAnd (dIsNat 0 b1) (dIsShiftEnv e1 x e))))))))))))))))))

def dIsDelta0Table (S : Nat) : D0 :=
  dBall S (fun t => dWithOp t (fun ce b => dWithOp ce (fun c e => dIsTableEntryRule S c e b)))

def dIsChain (T k e eEnd : Nat) : D0 :=
  dAnd (dIsFunc T)
    (dAnd (dBex T (fun a => dWithOp a (fun j e' => dAnd (dIsNat 0 j) (dEq e' e))))
      (dAnd (dMemInFunc T k eEnd)
        (dBall T (fun a => dForOp a (fun j e' =>
          dOr (dAnd (dIsNat 0 j) (dEq e' e))
              (dBex j (fun j0 => dAnd (dIsVSucc j j0)
                (dBex T (fun a0 => dWithOp a0 (fun j0' e0 =>
                  dAnd (dEq j0' j0)
                    (dWithOp e' (fun f' _ =>
                      dBex f' (fun pr => dWithOp pr (fun k0 x =>
                        dAnd (dIsNat 0 k0) (dIsShiftEnv e' x e0)))))))))))))))

/-! ### Generic `bexOp` / `ballOp` helpers -/

lemma dEval_bexOp (M : ZFModel) (vs : Nat → M.Carrier) {d s : Nat} (hs : s < d)
    (body : Nat → Nat → D0) (P : M.Carrier → M.Carrier → Prop)
    (hbody : ∀ (vs' : Nat → M.Carrier) (d' xi yi : Nat),
      d ≤ d' → xi < d' → yi < d' →
      (∀ i, i < d → vs' i = vs i) →
      (dEval M.mem vs' d' (body xi yi) ↔ P (vs' xi) (vs' yi))) :
    dEval M.mem vs d (dBex s (fun a => dWithOp a body)) ↔
      ∃ x y : M.Carrier, M.mem (op M x y) (vs s) ∧ P x y := by
  rw [dEval_bex M.mem vs hs]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [dEval_withOp M _ (by omega) _ P (fun vs' d' xi yi hd' hxi hyi hpre =>
          hbody vs' d' xi yi (by omega) hxi hyi (fun i hi => (hpre i (by omega)).trans (pushVar_lt vs a hi)))] at h
    rcases h with ⟨x, y, heq, hP⟩
    rw [pushVar_self] at heq
    exact ⟨x, y, heq ▸ ha, hP⟩
  · rintro ⟨x, y, hm, hP⟩
    refine ⟨op M x y, hm, ?_⟩
    rw [dEval_withOp M _ (by omega) _ P (fun vs' d' xi yi hd' hxi hyi hpre =>
          hbody vs' d' xi yi (by omega) hxi hyi (fun i hi => (hpre i (by omega)).trans (pushVar_lt vs _ hi)))]
    exact ⟨x, y, by rw [pushVar_self], hP⟩

lemma dEval_ballForOp (M : ZFModel) (vs : Nat → M.Carrier) {d s : Nat} (hs : s < d)
    (body : Nat → Nat → D0) (P : M.Carrier → M.Carrier → Prop)
    (hbody : ∀ (vs' : Nat → M.Carrier) (d' xi yi : Nat),
      d ≤ d' → xi < d' → yi < d' →
      (∀ i, i < d → vs' i = vs i) →
      (dEval M.mem vs' d' (body xi yi) ↔ P (vs' xi) (vs' yi))) :
    dEval M.mem vs d (dBall s (fun a => dForOp a body)) ↔
      ∀ x y : M.Carrier, M.mem (op M x y) (vs s) → P x y := by
  rw [dEval_ball M.mem vs hs]
  constructor
  · intro h x y hm
    have ha := h (op M x y) hm
    rw [dEval_forOp M _ (by omega) _ P (fun vs' d' xi yi hd' hxi hyi hpre =>
          hbody vs' d' xi yi (by omega) hxi hyi (fun i hi => (hpre i (by omega)).trans (pushVar_lt vs _ hi)))] at ha
    exact ha x y (by rw [pushVar_self])
  · intro h a ha
    rw [dEval_forOp M _ (by omega) _ P (fun vs' d' xi yi hd' hxi hyi hpre =>
          hbody vs' d' xi yi (by omega) hxi hyi (fun i hi => (hpre i (by omega)).trans (pushVar_lt vs a hi)))]
    intro x y heq
    rw [pushVar_self] at heq
    exact h x y (heq ▸ ha)

/-! ### Correctness lemmas for Section 5 `D0` predicates -/

lemma dEval_isFunc (M : ZFModel) (vs : Nat → M.Carrier) {d f : Nat} (hf : f < d) :
    dEval M.mem vs d (dIsFunc f) ↔ IsFunc M (vs f) := by
  rw [dIsFunc, dEval_and, dEval_ball M.mem vs hf, dEval_ball M.mem vs hf]
  have h1 : (∀ a, M.mem a (vs f) → dEval M.mem (pushVar vs d a) (d + 1) (dIsOpPair d)) ↔
      (∀ a, M.mem a (vs f) → ∃ k v, a = op M k v) := by
    constructor <;> intro h a ha
    · have := (dEval_isOpPair M (pushVar vs d a) (by omega)).mp (h a ha)
      simpa only [pushVar_self] using this
    · exact (dEval_isOpPair M (pushVar vs d a) (by omega)).mpr (by simpa only [pushVar_self] using h a ha)
  rw [h1]
  constructor
  · rintro ⟨hp, huniq⟩
    refine ⟨hp, fun k v1 v2 h1m h2m => ?_⟩
    have ha := huniq (op M k v1) h1m
    rw [dEval_ball M.mem _ (by omega)] at ha
    have hb := ha (op M k v2) (by rwa [pushVar_lt vs _ hf])
    rw [dEval_withOp M _ (by omega) _ (fun k1 v1' =>
          ∃ k2 v2', op M k v2 = op M k2 v2' ∧ (k1 = k2 → v1' = v2'))] at hb
    · rcases hb with ⟨k1, v1', heq1, k2, v2', heq2, himp⟩
      have heq1' : op M k v1 = op M k1 v1' := by
        simpa only [pushVar_lt _ _ (show d < d + 1 by omega), pushVar_self] using heq1
      have ⟨hk1, hv1⟩ := op_inj M heq1'
      have ⟨hk2, hv2⟩ := op_inj M heq2
      rw [hv1, hv2]; exact himp (hk1.symm.trans hk2)
    · intro vs' d' k1i v1i hd' hk1i hv1i hpre
      rw [dEval_withOp M _ (by omega) _ (fun k2 v2' => vs' k1i = k2 → vs' v1i = v2')]
      · have hslot : vs' (d + 1) = op M k v2 := by
          rw [hpre (d + 1) (by omega), pushVar_self]
        rw [hslot]
      · intro vs'' d'' k2i v2i hd'' hk2i hv2i hpre'
        rw [dEval_imp, dEval_eq M.mem _ (by omega) (by omega), dEval_eq M.mem _ (by omega) (by omega),
            hpre' k1i (by omega), hpre' v1i (by omega)]
  · rintro ⟨hp, huniq⟩
    refine ⟨hp, fun a ha => ?_⟩
    rw [dEval_ball M.mem _ (by omega)]
    intro b hb
    rw [pushVar_lt vs a hf] at hb
    rcases hp a ha with ⟨k1, v1, rfl⟩
    rcases hp b hb with ⟨k2, v2, rfl⟩
    rw [dEval_withOp M _ (by omega) _ (fun k1' v1' =>
          ∃ k2' v2', op M k2 v2 = op M k2' v2' ∧ (k1' = k2' → v1' = v2'))]
    · refine ⟨k1, v1, by simp only [pushVar_lt _ _ (show d < d + 1 by omega), pushVar_self],
              k2, v2, rfl, fun hkk => ?_⟩
      subst hkk; exact huniq k1 v1 v2 ha hb
    · intro vs' d' k1i v1i hd' hk1i hv1i hpre
      rw [dEval_withOp M _ (by omega) _ (fun k2' v2' => vs' k1i = k2' → vs' v1i = v2')]
      · have hslot : vs' (d + 1) = op M k2 v2 := by
          rw [hpre (d + 1) (by omega), pushVar_self]
        rw [hslot]
      · intro vs'' d'' k2i v2i hd'' hk2i hv2i hpre'
        rw [dEval_imp, dEval_eq M.mem _ (by omega) (by omega), dEval_eq M.mem _ (by omega) (by omega),
            hpre' k1i (by omega), hpre' v1i (by omega)]

lemma dEval_isEnv (M : ZFModel) (vs : Nat → M.Carrier) {d e : Nat} (he : e < d) :
    dEval M.mem vs d (dIsEnv e) ↔ IsEnv M (vs e) := by
  exact dEval_withOp M vs he (fun f _ => dIsFunc f) (fun f _ => IsFunc M f)
    (fun vs' d' fi _ _ hfi _ _ => dEval_isFunc M vs' hfi)

lemma dEval_isPairEnv (M : ZFModel) (vs : Nat → M.Carrier) {d pe x p : Nat}
    (hpe : pe < d) (hx : x < d) (hp : p < d) :
    dEval M.mem vs d (dIsPairEnv pe x p) ↔ vs pe = pairEnv M (vs x) (vs p) := by
  rw [dIsPairEnv, dEval_withOp M vs hpe _ (fun s p' => p' = vs p ∧ s = sing M (op M (natCode M 0) (vs x)))]
  · constructor
    · rintro ⟨s, p', heq, rfl, rfl⟩; exact heq
    · rintro h; exact ⟨sing M (op M (natCode M 0) (vs x)), vs p, h, rfl, rfl⟩
  · intro vs' d' si pi hd' hsi hpi hpre
    rw [dEval_and, dEval_eq M.mem _ hpi (by omega), hpre p hp, dEval_bex M.mem _ hsi]
    constructor
    · rintro ⟨hp', pr, _, h⟩
      rw [dEval_and, dEval_isSing M _ (by omega) (by omega),
          dEval_withOp M _ (by omega) _ (fun k v => k = natCode M 0 ∧ v = vs x)] at h
      · rcases h with ⟨hsing, k, v, hpr, rfl, rfl⟩
        rw [pushVar_self] at hpr
        rw [pushVar_lt vs' pr hsi, pushVar_self, hpr] at hsing
        exact ⟨hp', hsing⟩
      · intro vs'' d'' ki vi hd'' hki hvi hpre'
        rw [dEval_and, dEval_isNat M 0 vs'' hki, dEval_eq M.mem _ hvi (by omega),
            (hpre' x (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre x hx))]
    · rintro ⟨hp', hs⟩
      refine ⟨hp', op M (natCode M 0) (vs x), by rw [hs]; exact (mem_sing_iff M _ _).mpr rfl, ?_⟩
      rw [dEval_and, dEval_isSing M _ (by omega) (by omega),
          dEval_withOp M _ (by omega) _ (fun k v => k = natCode M 0 ∧ v = vs x)]
      · refine ⟨by rw [pushVar_lt vs' _ hsi, pushVar_self]; exact hs,
                natCode M 0, vs x, by rw [pushVar_self], rfl, rfl⟩
      · intro vs'' d'' ki vi hd'' hki hvi hpre'
        rw [dEval_and, dEval_isNat M 0 vs'' hki, dEval_eq M.mem _ hvi (by omega),
            (hpre' x (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre x hx))]

lemma dEval_memInFunc (M : ZFModel) (vs : Nat → M.Carrier) {d f k v : Nat}
    (hf : f < d) (hk : k < d) (hv : v < d) :
    dEval M.mem vs d (dMemInFunc f k v) ↔ M.mem (op M (vs k) (vs v)) (vs f) := by
  rw [dMemInFunc, dEval_bex M.mem vs hf]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [dEval_isOp M _ (by omega) (by omega) (by omega), pushVar_self,
        pushVar_lt vs a hk, pushVar_lt vs a hv] at h
    exact h ▸ ha
  · intro h
    refine ⟨op M (vs k) (vs v), h, ?_⟩
    rw [dEval_isOp M _ (by omega) (by omega) (by omega), pushVar_self,
        pushVar_lt vs _ hk, pushVar_lt vs _ hv]

lemma dEval_keyInFunc (M : ZFModel) (vs : Nat → M.Carrier) {d f k : Nat}
    (hf : f < d) (hk : k < d) :
    dEval M.mem vs d (dKeyInFunc f k) ↔ ∃ v : M.Carrier, M.mem (op M (vs k) v) (vs f) := by
  rw [dKeyInFunc, dEval_bex M.mem vs hf]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [dEval_withOp M _ (by omega) _ (fun k' _ => k' = vs k)] at h
    · rcases h with ⟨k', v, heq, rfl⟩
      rw [pushVar_self] at heq
      exact ⟨v, heq ▸ ha⟩
    · intro vs' d' k'i _ hd' hk'i _ hpre
      rw [dEval_eq M.mem _ hk'i (by omega), hpre k (by omega), pushVar_lt vs a hk]
  · rintro ⟨v, hv⟩
    refine ⟨op M (vs k) v, hv, ?_⟩
    rw [dEval_withOp M _ (by omega) _ (fun k' _ => k' = vs k)]
    · exact ⟨vs k, v, by rw [pushVar_self], rfl⟩
    · intro vs' d' k'i _ hd' hk'i _ hpre
      rw [dEval_eq M.mem _ hk'i (by omega), hpre k (by omega), pushVar_lt vs _ hk]

lemma dEval_withLookup (M : ZFModel) (vs : Nat → M.Carrier) {d e i : Nat}
    (he : e < d) (hi : i < d) (body : Nat → D0) (P : M.Carrier → Prop)
    (hbody : ∀ (vs' : Nat → M.Carrier) (d' vi : Nat),
      d ≤ d' → vi < d' → (∀ j, j < d → vs' j = vs j) →
      (dEval M.mem vs' d' (body vi) ↔ P (vs' vi))) :
    dEval M.mem vs d (dWithLookup e i body) ↔ ∃ v : M.Carrier, Lookup M (vs e) (vs i) v ∧ P v := by
  rw [dWithLookup, dEval_withOp M vs he _ (fun f p =>
        (∃ v, M.mem (op M (vs i) v) f ∧ P v) ∨ ((∀ w, ¬ M.mem (op M (vs i) w) f) ∧ P p))]
  · constructor
    · rintro ⟨f, p, hop, h⟩
      rcases h with ⟨v, hm, hP⟩ | ⟨hnone, hP⟩
      · exact ⟨v, ⟨f, p, hop, Or.inl hm⟩, hP⟩
      · exact ⟨p, ⟨f, p, hop, Or.inr ⟨hnone, rfl⟩⟩, hP⟩
    · rintro ⟨v, ⟨f, p, hop, hm | ⟨hnone, rfl⟩⟩, hP⟩
      · exact ⟨f, p, hop, Or.inl ⟨v, hm, hP⟩⟩
      · exact ⟨f, v, hop, Or.inr ⟨hnone, hP⟩⟩
  · intro vs' d' fi pi hd' hfi hpi hpre
    rw [dEval_or, dEval_bex M.mem _ hfi, dEval_and, dEval_not, dEval_keyInFunc M _ hfi (by omega),
        hpre i hi, hbody vs' d' pi hd' hpi hpre]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨hnone, hP⟩)
      · rw [dEval_withOp M _ (by omega) _ (fun k v => k = vs i ∧ P v)] at h
        · rcases h with ⟨k, v, heq, rfl, hP⟩
          rw [pushVar_self] at heq
          exact Or.inl ⟨v, heq ▸ ha, hP⟩
        · intro vs'' d'' ki vi hd'' hki hvi hpre'
          rw [dEval_and, dEval_eq M.mem _ hki (by omega),
              (hpre' i (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre i hi)),
              hbody vs'' d'' vi (by omega) hvi (fun j hj => (hpre' j (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre j hj)))]
      · exact Or.inr ⟨fun w hw => hnone ⟨w, hw⟩, hP⟩
    · rintro (⟨v, hv, hP⟩ | ⟨hnone, hP⟩)
      · refine Or.inl ⟨op M (vs i) v, hv, ?_⟩
        rw [dEval_withOp M _ (by omega) _ (fun k v' => k = vs i ∧ P v')]
        · exact ⟨vs i, v, by rw [pushVar_self], rfl, hP⟩
        · intro vs'' d'' ki vi hd'' hki hvi hpre'
          rw [dEval_and, dEval_eq M.mem _ hki (by omega),
              (hpre' i (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre i hi)),
              hbody vs'' d'' vi (by omega) hvi (fun j hj => (hpre' j (by omega)).trans ((pushVar_lt vs' _ (by omega)).trans (hpre j hj)))]
      · exact Or.inr ⟨fun ⟨w, hw⟩ => hnone w hw, hP⟩

lemma dEval_isShiftEnv (M : ZFModel) (vs : Nat → M.Carrier) {d e' x e : Nat}
    (he' : e' < d) (hx : x < d) (he : e < d) :
    dEval M.mem vs d (dIsShiftEnv e' x e) ↔ IsShiftEnv M (vs e') (vs x) (vs e) := by
  rw [dIsShiftEnv, dEval_withOp M vs he' _ (fun f' p' =>
        ∃ f p, vs e = op M f p ∧ IsFunc M f' ∧ IsFunc M f ∧ p' = p ∧
          M.mem (op M (natCode M 0) (vs x)) f' ∧
          (∀ k v, M.mem (op M k v) f → M.mem (op M (vSucc M k) v) f') ∧
          (∀ k' v', M.mem (op M k' v') f' →
            (k' = natCode M 0 ∧ v' = vs x) ∨
            (∃ k, M.mem k k' ∧ k' = vSucc M k ∧ M.mem (op M k v') f)))]
  · exact ⟨fun ⟨f', p', h1, f, p, h2, h3⟩ => ⟨f', p', f, p, h1, h2, h3⟩,
           fun ⟨f', p', f, p, h1, h2, h3⟩ => ⟨f', p', h1, f, p, h2, h3⟩⟩
  · intro vs1 d1 f'i p'i hd1 hf'i hp'i hpre1
    rw [dEval_withOp M vs1 (by omega) _ (fun f p =>
          IsFunc M (vs1 f'i) ∧ IsFunc M f ∧ vs1 p'i = p ∧
          M.mem (op M (natCode M 0) (vs x)) (vs1 f'i) ∧
          (∀ k v, M.mem (op M k v) f → M.mem (op M (vSucc M k) v) (vs1 f'i)) ∧
          (∀ k' v', M.mem (op M k' v') (vs1 f'i) →
            (k' = natCode M 0 ∧ v' = vs x) ∨
            (∃ k, M.mem k k' ∧ k' = vSucc M k ∧ M.mem (op M k v') f)))]
    · rw [hpre1 e he]
    · intro vs2 d2 fi pi hd2 hfi hpi hpre2
      have hxs : vs2 x = vs x := (hpre2 x (by omega)).trans (hpre1 x hx)
      have hf's : vs2 f'i = vs1 f'i := hpre2 f'i (by omega)
      have hp's : vs2 p'i = vs1 p'i := hpre2 p'i (by omega)
      rw [dEval_and, dEval_and, dEval_and, dEval_and, dEval_and,
          dEval_isFunc M vs2 (by omega), dEval_isFunc M vs2 hfi,
          dEval_eq M.mem vs2 (by omega) hpi, hf's, hp's]
      have hc4 : dEval M.mem vs2 d2 (dBex f'i (fun a => dWithOp a (fun k v => dAnd (dIsNat 0 k) (dEq v x)))) ↔
          M.mem (op M (natCode M 0) (vs x)) (vs1 f'i) := by
        rw [dEval_bexOp M vs2 (by omega) _ (fun k v => k = natCode M 0 ∧ v = vs x), hf's]
        · constructor
          · rintro ⟨_, _, hm, rfl, rfl⟩; exact hm
          · intro hm; exact ⟨natCode M 0, vs x, hm, rfl, rfl⟩
        · intro vs3 d3 ki vi hd3 hki hvi hpre3
          rw [dEval_and, dEval_isNat M 0 vs3 hki, dEval_eq M.mem vs3 hvi (by omega),
              hpre3 x (by omega), hxs]
      have hc5 : dEval M.mem vs2 d2 (dBall fi (fun a => dForOp a (fun k v =>
            dBex f'i (fun a' => dWithOp a' (fun k' v' => dAnd (dIsVSucc k' k) (dEq v' v)))))) ↔
          (∀ k v, M.mem (op M k v) (vs2 fi) → M.mem (op M (vSucc M k) v) (vs1 f'i)) := by
        rw [dEval_ballForOp M vs2 hfi _ (fun k v => M.mem (op M (vSucc M k) v) (vs1 f'i))]
        intro vs3 d3 ki vi hd3 hki hvi hpre3
        rw [dEval_bexOp M vs3 (by omega) _ (fun k' v' => k' = vSucc M (vs3 ki) ∧ v' = vs3 vi),
            hpre3 f'i (by omega), hf's]
        · constructor
          · rintro ⟨_, _, hm, rfl, rfl⟩; exact hm
          · intro hm; exact ⟨vSucc M (vs3 ki), vs3 vi, hm, rfl, rfl⟩
        · intro vs4 d4 k'i v'i hd4 hk'i hv'i hpre4
          rw [dEval_and, dEval_isVSucc M vs4 hk'i (by omega), dEval_eq M.mem vs4 hv'i (by omega),
              hpre4 ki (by omega), hpre4 vi (by omega)]
      have hc6 : dEval M.mem vs2 d2 (dBall f'i (fun a' => dForOp a' (fun k' v' =>
            dOr (dAnd (dIsNat 0 k') (dEq v' x))
                (dBex k' (fun k => dAnd (dIsVSucc k' k) (dMemInFunc fi k v')))))) ↔
          (∀ k' v', M.mem (op M k' v') (vs1 f'i) →
            (k' = natCode M 0 ∧ v' = vs x) ∨
            (∃ k, M.mem k k' ∧ k' = vSucc M k ∧ M.mem (op M k v') (vs2 fi))) := by
        rw [dEval_ballForOp M vs2 (by omega) _ (fun k' v' =>
              (k' = natCode M 0 ∧ v' = vs x) ∨
              (∃ k, M.mem k k' ∧ k' = vSucc M k ∧ M.mem (op M k v') (vs2 fi))), hf's]
        intro vs3 d3 k'i v'i hd3 hk'i hv'i hpre3
        rw [dEval_or, dEval_and, dEval_isNat M 0 vs3 hk'i, dEval_eq M.mem vs3 hv'i (by omega),
            hpre3 x (by omega), hxs, dEval_bex M.mem vs3 hk'i]
        refine or_congr Iff.rfl (exists_congr fun k => and_congr Iff.rfl ?_)
        rw [dEval_and, dEval_isVSucc M _ (by omega) (by omega),
            dEval_memInFunc M _ (by omega) (by omega) (by omega),
            pushVar_self, pushVar_lt vs3 k hk'i, pushVar_lt vs3 k hv'i,
            pushVar_lt vs3 k (by omega : fi < d3), hpre3 fi (by omega)]
      rw [hc4, hc5, hc6]

lemma dEval_hasEntryNat (M : ZFModel) (vs : Nat → M.Carrier) {d S c e : Nat} (k : Nat)
    (hS : S < d) (hc : c < d) (he : e < d) :
    dEval M.mem vs d (dHasEntryNat S c e k) ↔
      M.mem (op M (op M (vs c) (vs e)) (natCode M k)) (vs S) := by
  rw [dHasEntryNat, dEval_bexOp M vs hS _ (fun ce b => b = natCode M k ∧ ce = op M (vs c) (vs e))]
  · constructor
    · rintro ⟨_, _, hm, rfl, rfl⟩; exact hm
    · intro hm; exact ⟨op M (vs c) (vs e), natCode M k, hm, rfl, rfl⟩
  · intro vs' d' cei bi hd' hcei hbi hpre
    rw [dEval_and, dEval_isNat M k vs' hbi, dEval_isOp M vs' hcei (by omega) (by omega),
        hpre c (by omega), hpre e (by omega)]

lemma dEval_isTableEntryRule (M : ZFModel) (vs : Nat → M.Carrier) {d S c e b : Nat}
    (hS : S < d) (hc : c < d) (he : e < d) (hb : b < d) :
    dEval M.mem vs d (dIsTableEntryRule S c e b) ↔
      IsTableEntryRule M (vs S) (vs c) (vs e) (vs b) := by
  rw [dIsTableEntryRule, dEval_and, dEval_and, dEval_isEnv M vs he, dEval_or,
      dEval_isNat M 0 vs hb, dEval_isNat M 1 vs hb]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [dEval_withOp M vs hc _ (fun tag arg =>
    (tag = natCode M 0 ∧ ∃ i j, arg = op M i j ∧
      (vs b = natCode M 1 ↔ ∃ vi vj, Lookup M (vs e) i vi ∧ Lookup M (vs e) j vj ∧ M.mem vi vj)) ∨
    (tag = natCode M 1 ∧ ∃ i j, arg = op M i j ∧
      (vs b = natCode M 1 ↔ ∃ vi vj, Lookup M (vs e) i vi ∧ Lookup M (vs e) j vj ∧ vi = vj)) ∨
    (tag = natCode M 2 ∧ arg = natCode M 0 ∧ vs b = natCode M 0) ∨
    (tag = natCode M 3 ∧ ∃ c1 c2, arg = op M c1 c2 ∧
      ∃ b1 b2, M.mem (op M (op M c1 (vs e)) b1) (vs S) ∧ M.mem (op M (op M c2 (vs e)) b2) (vs S) ∧
        (vs b = natCode M 1 ↔ (b1 = natCode M 1 → b2 = natCode M 1))) ∨
    (tag = natCode M 4 ∧ ∃ i c1, arg = op M i c1 ∧
      (vs b = natCode M 1 → ∃ v, Lookup M (vs e) i v ∧ ∃ x, M.mem x v ∧
        ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M c1 e1) (natCode M 1)) (vs S)) ∧
      (vs b = natCode M 0 → ∃ v, Lookup M (vs e) i v ∧ ∀ x, M.mem x v →
        ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M c1 e1) (natCode M 0)) (vs S))))]
  · constructor
    · rintro ⟨tag, arg, htag, h⟩
      rcases h with ⟨rfl, i, j, rfl, h1⟩ | ⟨rfl, i, j, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ |
        ⟨rfl, c1, c2, rfl, h1⟩ | ⟨rfl, i, c1, rfl, h1⟩
      · exact Or.inl ⟨i, j, htag, h1⟩
      · exact Or.inr (Or.inl ⟨i, j, htag, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨htag, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, htag, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c1, htag, h1⟩)))
    · rintro (⟨i, j, htag, h1⟩ | ⟨i, j, htag, h1⟩ | ⟨htag, h1⟩ |
        ⟨c1, c2, htag, h1⟩ | ⟨i, c1, htag, h1⟩)
      · exact ⟨natCode M 0, op M i j, htag, Or.inl ⟨rfl, i, j, rfl, h1⟩⟩
      · exact ⟨natCode M 1, op M i j, htag, Or.inr (Or.inl ⟨rfl, i, j, rfl, h1⟩)⟩
      · exact ⟨natCode M 2, natCode M 0, htag, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))⟩
      · exact ⟨natCode M 3, op M c1 c2, htag, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c1, c2, rfl, h1⟩)))⟩
      · exact ⟨natCode M 4, op M i c1, htag, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, i, c1, rfl, h1⟩)))⟩
  · intro vs1 d1 tagi argi hd1 htagi hargi hpre1
    rw [dEval_or, dEval_or, dEval_or, dEval_or]
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
    · -- tag 0: mem
      rw [dEval_and, dEval_isNat M 0 vs1 htagi]
      refine and_congr Iff.rfl (dEval_withOp M vs1 hargi _ (fun i j =>
        vs b = natCode M 1 ↔ ∃ vi vj, Lookup M (vs e) i vi ∧ Lookup M (vs e) j vj ∧ M.mem vi vj) ?_)
      intro vs2 d2 ii ji hd2 hii hji hpre2
      rw [dEval_iff, dEval_isNat M 1 vs2 (by omega), (hpre2 b (by omega)).trans (hpre1 b hb)]
      refine iff_congr Iff.rfl ?_
      rw [dEval_withLookup M vs2 (by omega) hii _ (fun vi => ∃ vj, Lookup M (vs e) (vs2 ji) vj ∧ M.mem vi vj),
          (hpre2 e (by omega)).trans (hpre1 e he)]
      · exact ⟨fun ⟨vi, h1, vj, h2, h3⟩ => ⟨vi, vj, h1, h2, h3⟩,
               fun ⟨vi, vj, h1, h2, h3⟩ => ⟨vi, h1, vj, h2, h3⟩⟩
      · intro vs3 d3 vii hd3 hvii hpre3
        rw [dEval_withLookup M vs3 (by omega) (by omega) _ (fun vj => M.mem (vs3 vii) vj),
            (hpre3 e (by omega)).trans ((hpre2 e (by omega)).trans (hpre1 e he)),
            hpre3 ji (by omega)]
        intro vs4 d4 vji hd4 hvji hpre4
        rw [dEval_mem M.mem vs4 (by omega) hvji, hpre4 vii (by omega)]
    · -- tag 1: eq
      rw [dEval_and, dEval_isNat M 1 vs1 htagi]
      refine and_congr Iff.rfl (dEval_withOp M vs1 hargi _ (fun i j =>
        vs b = natCode M 1 ↔ ∃ vi vj, Lookup M (vs e) i vi ∧ Lookup M (vs e) j vj ∧ vi = vj) ?_)
      intro vs2 d2 ii ji hd2 hii hji hpre2
      rw [dEval_iff, dEval_isNat M 1 vs2 (by omega), (hpre2 b (by omega)).trans (hpre1 b hb)]
      refine iff_congr Iff.rfl ?_
      rw [dEval_withLookup M vs2 (by omega) hii _ (fun vi => ∃ vj, Lookup M (vs e) (vs2 ji) vj ∧ vi = vj),
          (hpre2 e (by omega)).trans (hpre1 e he)]
      · exact ⟨fun ⟨vi, h1, vj, h2, h3⟩ => ⟨vi, vj, h1, h2, h3⟩,
               fun ⟨vi, vj, h1, h2, h3⟩ => ⟨vi, h1, vj, h2, h3⟩⟩
      · intro vs3 d3 vii hd3 hvii hpre3
        rw [dEval_withLookup M vs3 (by omega) (by omega) _ (fun vj => vs3 vii = vj),
            (hpre3 e (by omega)).trans ((hpre2 e (by omega)).trans (hpre1 e he)),
            hpre3 ji (by omega)]
        intro vs4 d4 vji hd4 hvji hpre4
        rw [dEval_eq M.mem vs4 (by omega) hvji, hpre4 vii (by omega)]
    · -- tag 2: bot
      rw [dEval_and, dEval_and, dEval_isNat M 2 vs1 htagi, dEval_isNat M 0 vs1 hargi,
          dEval_isNat M 0 vs1 (by omega), hpre1 b hb]
    · -- tag 3: imp
      rw [dEval_and, dEval_isNat M 3 vs1 htagi]
      refine and_congr Iff.rfl (dEval_withOp M vs1 hargi _ (fun c1 c2 =>
        ∃ b1 b2, M.mem (op M (op M c1 (vs e)) b1) (vs S) ∧ M.mem (op M (op M c2 (vs e)) b2) (vs S) ∧
          (vs b = natCode M 1 ↔ (b1 = natCode M 1 → b2 = natCode M 1))) ?_)
      intro vs2 d2 c1i c2i hd2 hc1i hc2i hpre2
      rw [dEval_bexOp M vs2 (by omega) _ (fun ce1 b1 => ce1 = op M (vs2 c1i) (vs e) ∧
            ∃ b2, M.mem (op M (op M (vs2 c2i) (vs e)) b2) (vs S) ∧
              (vs b = natCode M 1 ↔ (b1 = natCode M 1 → b2 = natCode M 1))),
          (hpre2 S (by omega)).trans (hpre1 S hS)]
      · constructor
        · rintro ⟨_, b1, hm1, rfl, b2, hm2, hiff⟩; exact ⟨b1, b2, hm1, hm2, hiff⟩
        · rintro ⟨b1, b2, hm1, hm2, hiff⟩; exact ⟨op M (vs2 c1i) (vs e), b1, hm1, rfl, b2, hm2, hiff⟩
      · intro vs3 d3 ce1i b1i hd3 hce1i hb1i hpre3
        rw [dEval_and, dEval_isOp M vs3 hce1i (by omega) (by omega),
            hpre3 c1i (by omega), (hpre3 e (by omega)).trans ((hpre2 e (by omega)).trans (hpre1 e he))]
        refine and_congr Iff.rfl ?_
        rw [dEval_bexOp M vs3 (by omega) _ (fun ce2 b2 => ce2 = op M (vs2 c2i) (vs e) ∧
              (vs b = natCode M 1 ↔ (vs3 b1i = natCode M 1 → b2 = natCode M 1))),
            (hpre3 S (by omega)).trans ((hpre2 S (by omega)).trans (hpre1 S hS))]
        · constructor
          · rintro ⟨_, b2, hm2, rfl, hiff⟩; exact ⟨b2, hm2, hiff⟩
          · rintro ⟨b2, hm2, hiff⟩; exact ⟨op M (vs2 c2i) (vs e), b2, hm2, rfl, hiff⟩
        · intro vs4 d4 ce2i b2i hd4 hce2i hb2i hpre4
          rw [dEval_and, dEval_isOp M vs4 hce2i (by omega) (by omega),
              (hpre4 c2i (by omega)).trans (hpre3 c2i (by omega)),
              (hpre4 e (by omega)).trans ((hpre3 e (by omega)).trans ((hpre2 e (by omega)).trans (hpre1 e he))),
              dEval_iff, dEval_isNat M 1 vs4 (by omega),
              dEval_imp, dEval_isNat M 1 vs4 (by omega), dEval_isNat M 1 vs4 hb2i,
              (hpre4 b (by omega)).trans ((hpre3 b (by omega)).trans ((hpre2 b (by omega)).trans (hpre1 b hb))),
              hpre4 b1i (by omega)]
    · -- tag 4: bex
      rw [dEval_and, dEval_isNat M 4 vs1 htagi]
      refine and_congr Iff.rfl (dEval_withOp M vs1 hargi _ (fun i c1 =>
        (vs b = natCode M 1 → ∃ v, Lookup M (vs e) i v ∧ ∃ x, M.mem x v ∧
          ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M c1 e1) (natCode M 1)) (vs S)) ∧
        (vs b = natCode M 0 → ∃ v, Lookup M (vs e) i v ∧ ∀ x, M.mem x v →
          ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M c1 e1) (natCode M 0)) (vs S))) ?_)
      intro vs2 d2 ii c1i hd2 hii hc1i hpre2
      rw [dEval_and, dEval_imp, dEval_imp,
          dEval_isNat M 1 vs2 (by omega), dEval_isNat M 0 vs2 (by omega),
          (hpre2 b (by omega)).trans (hpre1 b hb)]
      have hsub : ∀ (k : Nat) (vs3 : Nat → M.Carrier) (d3 xi : Nat),
          d2 ≤ d3 → xi < d3 → (∀ j, j < d2 → vs3 j = vs2 j) →
          (dEval M.mem vs3 d3 (dBex S (fun t1 => dWithOp t1 (fun ce1 b1 =>
            dWithOp ce1 (fun c1' e1 =>
              dAnd (dEq c1' c1i) (dAnd (dIsNat k b1) (dIsShiftEnv e1 xi e)))))) ↔
            ∃ e1, IsShiftEnv M e1 (vs3 xi) (vs e) ∧ M.mem (op M (op M (vs2 c1i) e1) (natCode M k)) (vs S)) := by
        intro k vs3 d3 xi hd3 hxi hpre3
        rw [dEval_bexOp M vs3 (by omega) _ (fun ce1 b1 =>
              ∃ c1' e1, ce1 = op M c1' e1 ∧ c1' = vs2 c1i ∧ b1 = natCode M k ∧ IsShiftEnv M e1 (vs3 xi) (vs e)),
            (hpre3 S (by omega)).trans ((hpre2 S (by omega)).trans (hpre1 S hS))]
        · constructor
          · rintro ⟨_, _, hm, c1', e1, rfl, rfl, rfl, hsh⟩; exact ⟨e1, hsh, hm⟩
          · rintro ⟨e1, hsh, hm⟩; exact ⟨op M (vs2 c1i) e1, natCode M k, hm, vs2 c1i, e1, rfl, rfl, rfl, hsh⟩
        · intro vs4 d4 ce1i b1i hd4 hce1i hb1i hpre4
          exact dEval_withOp M vs4 hce1i _ (fun c1' e1 =>
            c1' = vs2 c1i ∧ vs4 b1i = natCode M k ∧ IsShiftEnv M e1 (vs3 xi) (vs e)) (by
              intro vs5 d5 c1'i e1i hd5 hc1'i he1i hpre5
              rw [dEval_and, dEval_and, dEval_eq M.mem vs5 hc1'i (by omega),
                  dEval_isNat M k vs5 (by omega), dEval_isShiftEnv M vs5 he1i (by omega) (by omega),
                  (hpre5 c1i (by omega)).trans ((hpre4 c1i (by omega)).trans (hpre3 c1i (by omega))),
                  hpre5 b1i (by omega),
                  (hpre5 xi (by omega)).trans (hpre4 xi (by omega)),
                  (hpre5 e (by omega)).trans ((hpre4 e (by omega)).trans ((hpre3 e (by omega)).trans ((hpre2 e (by omega)).trans (hpre1 e he))))])
      refine and_congr (imp_congr Iff.rfl ?_) (imp_congr Iff.rfl ?_)
      · rw [dEval_withLookup M vs2 (by omega) hii _ (fun v => ∃ x, M.mem x v ∧
              ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M (vs2 c1i) e1) (natCode M 1)) (vs S)),
            (hpre2 e (by omega)).trans (hpre1 e he)]
        intro vs3 d3 vi hd3 hvi hpre3
        rw [dEval_bex M.mem vs3 hvi]
        refine exists_congr fun x => and_congr Iff.rfl ?_
        simpa only [pushVar_self] using hsub 1 (pushVar vs3 d3 x) (d3 + 1) d3 (by omega) (by omega)
          (fun j hj => (pushVar_lt vs3 x (by omega)).trans (hpre3 j (by omega)))
      · rw [dEval_withLookup M vs2 (by omega) hii _ (fun v => ∀ x, M.mem x v →
              ∃ e1, IsShiftEnv M e1 x (vs e) ∧ M.mem (op M (op M (vs2 c1i) e1) (natCode M 0)) (vs S)),
            (hpre2 e (by omega)).trans (hpre1 e he)]
        intro vs3 d3 vi hd3 hvi hpre3
        rw [dEval_ball M.mem vs3 hvi]
        refine forall_congr' fun x => imp_congr Iff.rfl ?_
        simpa only [pushVar_self] using hsub 0 (pushVar vs3 d3 x) (d3 + 1) d3 (by omega) (by omega)
          (fun j hj => (pushVar_lt vs3 x (by omega)).trans (hpre3 j (by omega)))

lemma dEval_isDelta0Table (M : ZFModel) (vs : Nat → M.Carrier) {d S : Nat} (hS : S < d) :
    dEval M.mem vs d (dIsDelta0Table S) ↔ IsDelta0Table M (vs S) := by
  rw [dIsDelta0Table, dEval_ball M.mem vs hS]
  constructor
  · intro h t ht
    have h1 := h t ht
    rw [dEval_withOp M _ (by omega) _ (fun ce b =>
          ∃ c e, ce = op M c e ∧ IsTableEntryRule M (vs S) c e b)] at h1
    · rcases h1 with ⟨ce, b, hteq, c, e, rfl, hr⟩
      rw [pushVar_self] at hteq
      exact ⟨c, e, b, hteq, hr⟩
    · intro vs1 d1 cei bi hd1 hcei hbi hpre1
      refine dEval_withOp M vs1 hcei _ (fun c e => IsTableEntryRule M (vs S) c e (vs1 bi)) ?_
      intro vs2 d2 ci ei hd2 hci hei hpre2
      rw [dEval_isTableEntryRule M vs2 (by omega) hci hei (by omega),
          (hpre2 S (by omega)).trans ((hpre1 S (by omega)).trans (pushVar_lt vs t hS)),
          hpre2 bi (by omega)]
  · intro h t ht
    rcases h t ht with ⟨c, e, b, rfl, hr⟩
    rw [dEval_withOp M _ (by omega) _ (fun ce b' =>
          ∃ c' e', ce = op M c' e' ∧ IsTableEntryRule M (vs S) c' e' b')]
    · exact ⟨op M c e, b, by rw [pushVar_self], c, e, rfl, hr⟩
    · intro vs1 d1 cei bi hd1 hcei hbi hpre1
      refine dEval_withOp M vs1 hcei _ (fun c' e' => IsTableEntryRule M (vs S) c' e' (vs1 bi)) ?_
      intro vs2 d2 ci ei hd2 hci hei hpre2
      rw [dEval_isTableEntryRule M vs2 (by omega) hci hei (by omega),
          (hpre2 S (by omega)).trans ((hpre1 S (by omega)).trans (pushVar_lt vs _ hS)),
          hpre2 bi (by omega)]

lemma dEval_isChain (M : ZFModel) (vs : Nat → M.Carrier) {d T k e eEnd : Nat}
    (hT : T < d) (hk : k < d) (he : e < d) (heEnd : eEnd < d) :
    dEval M.mem vs d (dIsChain T k e eEnd) ↔ IsChain M (vs T) (vs k) (vs e) (vs eEnd) := by
  rw [dIsChain, dEval_and, dEval_and, dEval_and,
      dEval_isFunc M vs hT, dEval_memInFunc M vs hT hk heEnd]
  have hc2 : dEval M.mem vs d (dBex T (fun a => dWithOp a (fun j e' => dAnd (dIsNat 0 j) (dEq e' e)))) ↔
      M.mem (op M (natCode M 0) (vs e)) (vs T) := by
    rw [dEval_bexOp M vs hT _ (fun j e' => j = natCode M 0 ∧ e' = vs e)]
    · constructor
      · rintro ⟨_, _, hm, rfl, rfl⟩; exact hm
      · intro hm; exact ⟨natCode M 0, vs e, hm, rfl, rfl⟩
    · intro vs1 d1 ji e'i hd1 hji he'i hpre1
      rw [dEval_and, dEval_isNat M 0 vs1 hji, dEval_eq M.mem vs1 he'i (by omega), hpre1 e he]
  have hc4 : dEval M.mem vs d (dBall T (fun a => dForOp a (fun j e' =>
        dOr (dAnd (dIsNat 0 j) (dEq e' e))
            (dBex j (fun j0 => dAnd (dIsVSucc j j0)
              (dBex T (fun a0 => dWithOp a0 (fun j0' e0 =>
                dAnd (dEq j0' j0)
                  (dWithOp e' (fun f' _ =>
                    dBex f' (fun pr => dWithOp pr (fun k0 x =>
                      dAnd (dIsNat 0 k0) (dIsShiftEnv e' x e0))))))))))))) ↔
      (∀ j e', M.mem (op M j e') (vs T) →
        (j = natCode M 0 ∧ e' = vs e) ∨
        (∃ j0 e0 x, M.mem j0 j ∧ j = vSucc M j0 ∧ M.mem (op M j0 e0) (vs T) ∧ IsShiftEnv M e' x e0)) := by
    rw [dEval_ballForOp M vs hT _ (fun j e' =>
          (j = natCode M 0 ∧ e' = vs e) ∨
          (∃ j0 e0 x, M.mem j0 j ∧ j = vSucc M j0 ∧ M.mem (op M j0 e0) (vs T) ∧ IsShiftEnv M e' x e0))]
    intro vs1 d1 ji e'i hd1 hji he'i hpre1
    rw [dEval_or, dEval_and, dEval_isNat M 0 vs1 hji, dEval_eq M.mem vs1 he'i (by omega),
        hpre1 e he, dEval_bex M.mem vs1 hji]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨j0, hj0, h⟩
      rw [dEval_and, dEval_isVSucc M _ (by omega) (by omega), pushVar_self, pushVar_lt vs1 j0 hji] at h
      rw [dEval_bexOp M _ (by omega) _ (fun j0' e0 => j0' = j0 ∧ ∃ x, IsShiftEnv M (vs1 e'i) x e0)] at h
      · rcases h.2 with ⟨_, e0, hm, rfl, x, hsh⟩
        rw [pushVar_lt vs1 _ (by omega : T < d1), hpre1 T hT] at hm
        exact ⟨_, e0, x, hj0, h.1, hm, hsh⟩
      · intro vs2 d2 j0'i e0i hd2 hj0'i he0i hpre2
        rw [dEval_and, dEval_eq M.mem vs2 hj0'i (by omega),
            hpre2 d1 (by omega), pushVar_self]
        refine and_congr Iff.rfl ?_
        rw [dEval_withOp M vs2 (by omega) _ (fun f' _ =>
              ∃ x, M.mem (op M (natCode M 0) x) f' ∧ IsShiftEnv M (vs1 e'i) x (vs2 e0i)),
            (hpre2 e'i (by omega)).trans (pushVar_lt vs1 j0 he'i)]
        · constructor
          · rintro ⟨_, _, _, x, _, hsh⟩; exact ⟨x, hsh⟩
          · rintro ⟨x, hsh⟩
            rcases hsh with ⟨f', p', f, p, heq', hf, hf'f, hff, hp, h0x, hs1, hs2⟩
            exact ⟨f', p', heq', x, h0x, f', p', f, p, heq', hf, hf'f, hff, hp, h0x, hs1, hs2⟩
        · intro vs3 d3 f'i _ hd3 hf'i _ hpre3
          rw [dEval_bexOp M vs3 hf'i _ (fun k0 x => k0 = natCode M 0 ∧ IsShiftEnv M (vs1 e'i) x (vs2 e0i))]
          · constructor
            · rintro ⟨_, x, hm, rfl, hsh⟩; exact ⟨x, hm, hsh⟩
            · rintro ⟨x, hm, hsh⟩; exact ⟨natCode M 0, x, hm, rfl, hsh⟩
          · intro vs4 d4 k0i xi hd4 hk0i hxi hpre4
            rw [dEval_and, dEval_isNat M 0 vs4 hk0i, dEval_isShiftEnv M vs4 (by omega) hxi (by omega),
                (hpre4 e'i (by omega)).trans ((hpre3 e'i (by omega)).trans ((hpre2 e'i (by omega)).trans (pushVar_lt vs1 j0 he'i))),
                (hpre4 e0i (by omega)).trans (hpre3 e0i (by omega))]
    · rintro ⟨j0, e0, x, hj0, hjs, hm, hsh⟩
      refine ⟨j0, hj0, ?_⟩
      rw [dEval_and, dEval_isVSucc M _ (by omega) (by omega), pushVar_self, pushVar_lt vs1 j0 hji]
      refine ⟨hjs, ?_⟩
      rw [dEval_bexOp M _ (by omega) _ (fun j0' e0' => j0' = j0 ∧ ∃ x', IsShiftEnv M (vs1 e'i) x' e0')]
      · refine ⟨j0, e0, by rw [pushVar_lt vs1 j0 (by omega : T < d1), hpre1 T hT]; exact hm, rfl, x, hsh⟩
      · intro vs2 d2 j0'i e0i hd2 hj0'i he0i hpre2
        rw [dEval_and, dEval_eq M.mem vs2 hj0'i (by omega),
            hpre2 d1 (by omega), pushVar_self]
        refine and_congr Iff.rfl ?_
        rw [dEval_withOp M vs2 (by omega) _ (fun f' _ =>
              ∃ x', M.mem (op M (natCode M 0) x') f' ∧ IsShiftEnv M (vs1 e'i) x' (vs2 e0i)),
            (hpre2 e'i (by omega)).trans (pushVar_lt vs1 j0 he'i)]
        · constructor
          · rintro ⟨_, _, _, x', _, hsh'⟩; exact ⟨x', hsh'⟩
          · rintro ⟨x', hsh'⟩
            rcases hsh' with ⟨f', p', f, p, heq', hf, hf'f, hff, hp, h0x, hs1, hs2⟩
            exact ⟨f', p', heq', x', h0x, f', p', f, p, heq', hf, hf'f, hff, hp, h0x, hs1, hs2⟩
        · intro vs3 d3 f'i _ hd3 hf'i _ hpre3
          rw [dEval_bexOp M vs3 hf'i _ (fun k0 x' => k0 = natCode M 0 ∧ IsShiftEnv M (vs1 e'i) x' (vs2 e0i))]
          · constructor
            · rintro ⟨_, x', hm', rfl, hsh'⟩; exact ⟨x', hm', hsh'⟩
            · rintro ⟨x', hm', hsh'⟩; exact ⟨natCode M 0, x', hm', rfl, hsh'⟩
          · intro vs4 d4 k0i xi hd4 hk0i hxi hpre4
            rw [dEval_and, dEval_isNat M 0 vs4 hk0i, dEval_isShiftEnv M vs4 (by omega) hxi (by omega),
                (hpre4 e'i (by omega)).trans ((hpre3 e'i (by omega)).trans ((hpre2 e'i (by omega)).trans (pushVar_lt vs1 j0 he'i))),
                (hpre4 e0i (by omega)).trans (hpre3 e0i (by omega))]
  rw [hc2, hc4]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-! ## Section 6: Environment, Table, and Chain Theorems -/

lemma isEnv_of_represents (M : ZFModel) {e : M.Carrier} {env : Nat → M.Carrier}
    (h : Represents M e env) : IsEnv M e := by
  rcases h with ⟨f, p, rfl, hf, _, _⟩
  exact ⟨f, p, rfl, hf⟩

lemma lookup_unique (M : ZFModel) {e i v1 v2 : M.Carrier}
    (he : IsEnv M e) (h1 : Lookup M e i v1) (h2 : Lookup M e i v2) : v1 = v2 := by
  rcases he with ⟨f, p, rfl, _, huniq⟩
  rcases h1 with ⟨f1, p1, he1, hm1 | ⟨hn1, rfl⟩⟩ <;>
  rcases h2 with ⟨f2, p2, he2, hm2 | ⟨hn2, rfl⟩⟩
  · have ⟨rfl, rfl⟩ := op_inj M he1
    have ⟨rfl, rfl⟩ := op_inj M he2
    exact huniq i v1 v2 hm1 hm2
  · have ⟨rfl, rfl⟩ := op_inj M he1
    have ⟨rfl, rfl⟩ := op_inj M he2
    exact absurd hm1 (hn2 v1)
  · have ⟨rfl, rfl⟩ := op_inj M he1
    have ⟨rfl, rfl⟩ := op_inj M he2
    exact absurd hm2 (hn1 v2)
  · have ⟨rfl, rfl⟩ := op_inj M he1
    have ⟨rfl, rfl⟩ := op_inj M he2
    rfl

lemma lookup_eq_of_represents (M : ZFModel) {e : M.Carrier} {env : Nat → M.Carrier}
    (h : Represents M e env) {i : Nat} {v : M.Carrier}
    (hl : Lookup M e (natCode M i) v) : v = env i := by
  rcases h with ⟨f, p, rfl, hf, _, hlk⟩
  exact lookup_unique M ⟨f, p, rfl, hf⟩ hl (hlk i)

lemma represents_pairEnv (M : ZFModel) (x p : M.Carrier) :
    Represents M (pairEnv M x p) (consEnv x (fun _ => p)) := by
  let f := sing M (op M (natCode M 0) x)
  have hf : IsFunc M f := by
    refine ⟨fun a ha => ⟨natCode M 0, x, (mem_sing_iff M a _).mp ha⟩, fun k v1 v2 h1 h2 => ?_⟩
    have := (op_inj M ((mem_sing_iff M _ _).mp h1)).2
    have := (op_inj M ((mem_sing_iff M _ _).mp h2)).2
    exact (op_inj M ((mem_sing_iff M _ _).mp h1)).2.trans (op_inj M ((mem_sing_iff M _ _).mp h2)).2.symm
  refine ⟨f, p, rfl, hf, ?_, ?_⟩
  · intro k v hm
    exact ⟨0, (op_inj M ((mem_sing_iff M _ _).mp hm)).1⟩
  · intro i
    refine ⟨f, p, rfl, ?_⟩
    cases i with
    | zero => exact Or.inl ((mem_sing_iff M _ _).mpr rfl)
    | succ i =>
      refine Or.inr ⟨fun w hw => ?_, rfl⟩
      exact natCode_succ_ne_zero M i (op_inj M ((mem_sing_iff M _ _).mp hw)).1

lemma represents_of_isShiftEnv (M : ZFModel) {e' x e : M.Carrier} {env : Nat → M.Carrier}
    (hrep : Represents M e env) (hsh : IsShiftEnv M e' x e) :
    Represents M e' (consEnv x env) := by
  rcases hrep with ⟨f0, p0, rfl, _, hdom, hlk⟩
  rcases hsh with ⟨f', p', f, p, rfl, heq, hf', hf, rfl, h0x, hfwd, hbwd⟩
  have ⟨hf_eq, hp_eq⟩ := op_inj M heq
  rw [hf_eq, hp_eq] at hlk
  refine ⟨f', p', rfl, hf', ?_, ?_⟩
  · intro k' v' hm
    rcases hbwd k' v' hm with ⟨rfl, _⟩ | ⟨k, _, rfl, hmk⟩
    · exact ⟨0, rfl⟩
    · rcases hdom k v' (hf_eq ▸ hmk) with ⟨i, rfl⟩
      exact ⟨i + 1, rfl⟩
  · intro i
    refine ⟨f', p', rfl, ?_⟩
    cases i with
    | zero => exact Or.inl h0x
    | succ i =>
      rcases hlk i with ⟨f1, p1, he1, hm | ⟨hnone, hv⟩⟩
      · have ⟨rfl, rfl⟩ := op_inj M he1
        exact Or.inl (hfwd (natCode M i) (env i) hm)
      · have ⟨rfl, rfl⟩ := op_inj M he1
        refine Or.inr ⟨fun w hw => ?_, hv⟩
        rcases hbwd (natCode M (i + 1)) w hw with ⟨h0, _⟩ | ⟨k, hkm, hksucc, hmk⟩
        · exact absurd h0 (natCode_succ_ne_zero M i)
        · have hk := vSucc_inj_of_mem_natCode M hkm hksucc
          rw [hk] at hmk
          exact hnone w hmk

lemma exists_isShiftEnv (M : ZFModel) {e : M.Carrier} {env : Nat → M.Carrier}
    (hrep : Represents M e env) (x : M.Carrier) :
    ∃ e' : M.Carrier, IsShiftEnv M e' x e := by
  rcases hrep with ⟨f, p, rfl, hf, hdom, _⟩
  let φ_pair : Delta0Form :=
    renDelta0 (fun k => if k = 0 then 0 else 1)
      (dWithOp 0 (fun k v => dWithOp 1 (fun k' v' => dAnd (dIsVSucc k' k) (dEq v' v))) 2)
  have hpair_eval : ∀ (y a : M.Carrier) (e0 : Nat → M.Carrier),
      evalDelta0 M.mem (consEnv y (consEnv a e0)) φ_pair ↔
        ∃ k v, a = op M k v ∧ y = op M (vSucc M k) v := by
    intro y a e0
    rw [evalDelta0_ren]
    have hst : consEnv y (consEnv a e0) ∘ (fun k => if k = 0 then 0 else 1) =
        stackEnv (fun i => if i = 0 then a else y) 2 := by
      funext n; cases n with
      | zero => rfl
      | succ n => simp [consEnv, stackEnv]
    rw [hst]
    change dEval M.mem (fun i => if i = 0 then a else y) 2
      (dWithOp 0 (fun k v => dWithOp 1 (fun k' v' => dAnd (dIsVSucc k' k) (dEq v' v)))) ↔ _
    rw [dEval_withOp M _ (by omega) _ (fun k v => y = op M (vSucc M k) v)]
    · rfl
    · intro vs1 d1 ki vi hd1 hki hvi hpre1
      rw [dEval_withOp M vs1 (by omega) _ (fun k' v' => k' = vSucc M (vs1 ki) ∧ v' = vs1 vi)]
      · constructor
        · rintro ⟨_, _, heq, rfl, rfl⟩; rw [hpre1 1 (by omega)] at heq; exact heq
        · intro heq; exact ⟨vSucc M (vs1 ki), vs1 vi, by rw [hpre1 1 (by omega)]; exact heq, rfl, rfl⟩
      · intro vs2 d2 k'i v'i hd2 hk'i hv'i hpre2
        rw [dEval_and, dEval_isVSucc M vs2 hk'i (by omega), dEval_eq M.mem vs2 hv'i (by omega),
            hpre2 ki (by omega), hpre2 vi (by omega)]
  have hcol := M.collection (SigmaForm.base φ_pair) (fun _ => p) f (by
    intro a ha
    rcases hf.1 a ha with ⟨k, v, rfl⟩
    exact ⟨op M (vSucc M k) v, (hpair_eval _ _ _).mpr ⟨k, v, rfl, rfl⟩⟩)
  rcases hcol with ⟨B, hB⟩
  let φ_sep : Delta0Form :=
    dBex 0 (fun a => dWithOp a (fun k v => dWithOp 1 (fun k' v' => dAnd (dIsVSucc k' k) (dEq v' v)))) 2
  have hsep := M.sepDelta0 φ_sep (fun _ => f) B
  rcases hsep with ⟨f1, hf1⟩
  have hmem_f1 : ∀ y, M.mem y f1 ↔ ∃ k v, M.mem (op M k v) f ∧ y = op M (vSucc M k) v := by
    intro y
    rw [hf1]
    have hev : evalDelta0 M.mem (consEnv y (fun _ => f)) φ_sep ↔
        ∃ k v, M.mem (op M k v) f ∧ y = op M (vSucc M k) v := by
      have hst : consEnv y (fun _ => f) = stackEnv (fun i => if i = 0 then f else y) 2 := by
        funext n; cases n with | zero => rfl | succ n => simp [consEnv, stackEnv]
      rw [hst]
      change dEval M.mem (fun i => if i = 0 then f else y) 2
        (dBex 0 (fun a => dWithOp a (fun k v => dWithOp 1 (fun k' v' => dAnd (dIsVSucc k' k) (dEq v' v))))) ↔ _
      rw [dEval_bexOp M _ (by omega) _ (fun k v => y = op M (vSucc M k) v)]
      · rfl
      · intro vs1 d1 ki vi hd1 hki hvi hpre1
        rw [dEval_withOp M vs1 (by omega) _ (fun k' v' => k' = vSucc M (vs1 ki) ∧ v' = vs1 vi)]
        · constructor
          · rintro ⟨_, _, heq, rfl, rfl⟩; rw [hpre1 1 (by omega)] at heq; exact heq
          · intro heq; exact ⟨vSucc M (vs1 ki), vs1 vi, by rw [hpre1 1 (by omega)]; exact heq, rfl, rfl⟩
        · intro vs2 d2 k'i v'i hd2 hk'i hv'i hpre2
          rw [dEval_and, dEval_isVSucc M vs2 hk'i (by omega), dEval_eq M.mem vs2 hv'i (by omega),
              hpre2 ki (by omega), hpre2 vi (by omega)]
    rw [hev]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨k, v, hm, rfl⟩
      rcases hB (op M k v) hm with ⟨y', hy'B, hy'eq⟩
      rcases (hpair_eval y' (op M k v) _).mp hy'eq with ⟨k', v', hkeq, rfl⟩
      have ⟨rfl, rfl⟩ := op_inj M hkeq
      exact ⟨hy'B, k, v, hm, rfl⟩
  let f' := bUnion M (sing M (op M (natCode M 0) x)) f1
  have hf'_func : IsFunc M f' := by
    refine ⟨fun a ha => ?_, fun k v1 v2 h1 h2 => ?_⟩
    · rcases (mem_bUnion_iff M a _ _).mp ha with hs | h1
      · exact ⟨natCode M 0, x, (mem_sing_iff M a _).mp hs⟩
      · rcases (hmem_f1 a).mp h1 with ⟨k, v, _, rfl⟩
        exact ⟨vSucc M k, v, rfl⟩
    · rcases (mem_bUnion_iff M _ _ _).mp h1 with hs1 | hm1 <;>
      rcases (mem_bUnion_iff M _ _ _).mp h2 with hs2 | hm2
      · exact (op_inj M ((mem_sing_iff M _ _).mp hs1)).2.trans (op_inj M ((mem_sing_iff M _ _).mp hs2)).2.symm
      · rcases (hmem_f1 _).mp hm2 with ⟨k2, v2', hm2', heq2⟩
        rcases hdom k2 v2' hm2' with ⟨i2, rfl⟩
        have h0 := (op_inj M ((mem_sing_iff M _ _).mp hs1)).1
        have h2' := (op_inj M heq2).1
        exact absurd (h0.symm.trans h2') (natCode_succ_ne_zero M i2).symm
      · rcases (hmem_f1 _).mp hm1 with ⟨k1, v1', hm1', heq1⟩
        rcases hdom k1 v1' hm1' with ⟨i1, rfl⟩
        have h0 := (op_inj M ((mem_sing_iff M _ _).mp hs2)).1
        have h1' := (op_inj M heq1).1
        exact absurd (h0.symm.trans h1') (natCode_succ_ne_zero M i1).symm
      · rcases (hmem_f1 _).mp hm1 with ⟨k1, v1', hm1', heq1⟩
        rcases (hmem_f1 _).mp hm2 with ⟨k2, v2', hm2', heq2⟩
        rcases hdom k1 v1' hm1' with ⟨i1, rfl⟩
        rcases hdom k2 v2' hm2' with ⟨i2, rfl⟩
        have ⟨hk1, hv1⟩ := op_inj M heq1
        have ⟨hk2, hv2⟩ := op_inj M heq2
        have hi : i1 = i2 := Nat.succ.inj (natCode_inj M (hk1.symm.trans hk2))
        subst hi
        rw [hv1, hv2]
        exact hf.2 (natCode M i1) v1' v2' hm1' hm2'
  refine ⟨op M f' p, f', p, f, p, rfl, rfl, hf'_func, hf, rfl, ?_, ?_, ?_⟩
  · exact (mem_bUnion_iff M _ _ _).mpr (Or.inl ((mem_sing_iff M _ _).mpr rfl))
  · intro k v hm
    exact (mem_bUnion_iff M _ _ _).mpr (Or.inr ((hmem_f1 _).mpr ⟨k, v, hm, rfl⟩))
  · intro k' v' hm
    rcases (mem_bUnion_iff M _ _ _).mp hm with hs | h1
    · exact Or.inl (op_inj M ((mem_sing_iff M _ _).mp hs))
    · rcases (hmem_f1 _).mp h1 with ⟨k, v, hm', heq⟩
      rcases op_inj M heq with ⟨hk', hv'⟩
      rw [hk', hv']
      exact Or.inr ⟨k, (mem_vSucc_iff M k k).mpr (Or.inr rfl), rfl, hm'⟩

lemma isDelta0Table_sUnion (M : ZFModel) {B : M.Carrier}
    (hB : ∀ S, M.mem S B → IsDelta0Table M S) :
    IsDelta0Table M (M.union B) := by
  intro t ht
  rcases (M.union_spec t B).mp ht with ⟨S, hSB, htS⟩
  rcases hB S hSB t htS with ⟨c, e, b, rfl, h1, h2, hr⟩
  have hsub : ∀ x, M.mem x S → M.mem x (M.union B) := fun x hx => (M.union_spec x B).mpr ⟨S, hSB, hx⟩
  refine ⟨c, e, b, rfl, h1, h2, ?_⟩
  rcases hr with h | h | h | ⟨c1, c2, hceq, b1, b2, m1, m2, hi⟩ | ⟨i, c1, hceq, hp, hn⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, hceq, b1, b2, hsub _ m1, hsub _ m2, hi⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c1, hceq, fun hb1 => ?_, fun hb0 => ?_⟩)))
    · rcases hp hb1 with ⟨v, hlv, x, hxv, e1, hsh, hm1⟩
      exact ⟨v, hlv, x, hxv, e1, hsh, hsub _ hm1⟩
    · rcases hn hb0 with ⟨v, hlv, hall⟩
      exact ⟨v, hlv, fun x hxv => by
        rcases hall x hxv with ⟨e1, hsh, hm0⟩
        exact ⟨e1, hsh, hsub _ hm0⟩⟩

lemma isDelta0Table_bUnion (M : ZFModel) {S1 S2 : M.Carrier}
    (h1 : IsDelta0Table M S1) (h2 : IsDelta0Table M S2) :
    IsDelta0Table M (bUnion M S1 S2) :=
  isDelta0Table_sUnion M fun S hS => by
    rcases (M.pair_spec S S1 S2).mp hS with rfl | rfl <;> assumption

lemma isDelta0Table_extend (M : ZFModel) {S c e b : M.Carrier}
    (hS : IsDelta0Table M S) (hr : IsTableEntryRule M S c e b) :
    IsDelta0Table M (bUnion M S (sing M (op M (op M c e) b))) := by
  have hsub : ∀ x, M.mem x S → M.mem x (bUnion M S (sing M (op M (op M c e) b))) :=
    fun x hx => (mem_bUnion_iff M x _ _).mpr (Or.inl hx)
  intro t ht
  rcases (mem_bUnion_iff M t _ _).mp ht with htS | hts
  · rcases hS t htS with ⟨c', e', b', rfl, h1, h2, hr'⟩
    refine ⟨c', e', b', rfl, h1, h2, ?_⟩
    rcases hr' with h | h | h | ⟨c1, c2, hceq, b1, b2, m1, m2, hi⟩ | ⟨i, c1, hceq, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, hceq, b1, b2, hsub _ m1, hsub _ m2, hi⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c1, hceq, fun hb1 => ?_, fun hb0 => ?_⟩)))
      · rcases hp hb1 with ⟨v, hlv, x, hxv, e1, hsh, hm1⟩
        exact ⟨v, hlv, x, hxv, e1, hsh, hsub _ hm1⟩
      · rcases hn hb0 with ⟨v, hlv, hall⟩
        exact ⟨v, hlv, fun x hxv => by
          rcases hall x hxv with ⟨e1, hsh, hm0⟩
          exact ⟨e1, hsh, hsub _ hm0⟩⟩
  · rw [(mem_sing_iff M t _).mp hts]
    rcases hr with ⟨h1, h2, hr'⟩
    refine ⟨c, e, b, rfl, h1, h2, ?_⟩
    rcases hr' with h | h | h | ⟨c1, c2, hceq, b1, b2, m1, m2, hi⟩ | ⟨i, c1, hceq, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, hceq, b1, b2, hsub _ m1, hsub _ m2, hi⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, c1, hceq, fun hb1 => ?_, fun hb0 => ?_⟩)))
      · rcases hp hb1 with ⟨v, hlv, x, hxv, e1, hsh, hm1⟩
        exact ⟨v, hlv, x, hxv, e1, hsh, hsub _ hm1⟩
      · rcases hn hb0 with ⟨v, hlv, hall⟩
        exact ⟨v, hlv, fun x hxv => by
          rcases hall x hxv with ⟨e1, hsh, hm0⟩
          exact ⟨e1, hsh, hsub _ hm0⟩⟩

lemma delta0Table_sound (M : ZFModel) (S : M.Carrier) (hS : IsDelta0Table M S) :
    ∀ (φ : Delta0Form) (e : M.Carrier) (env : Nat → M.Carrier) (b : M.Carrier),
      Represents M e env →
      M.mem (op M (op M (codeDelta0 M φ) e) b) S →
      (b = natCode M 1 ↔ evalDelta0 M.mem env φ) := by
  intro φ
  induction φ with
  | mem i j =>
    intro e env b hrep hm
    rcases hS _ hm with ⟨c', e', b', heq, _, _, hr⟩
    have ⟨hce, rfl⟩ := op_inj M heq
    have ⟨rfl, rfl⟩ := op_inj M hce
    rcases hr with ⟨i', j', hceq, hiff⟩ | ⟨_, _, hceq, _⟩ | ⟨hceq, _⟩ | ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩
    · have ⟨_, hij⟩ := op_inj M hceq
      have ⟨rfl, rfl⟩ := op_inj M hij
      rw [hiff]
      constructor
      · rintro ⟨vi, vj, hli, hlj, hmem⟩
        rw [lookup_eq_of_represents M hrep hli, lookup_eq_of_represents M hrep hlj] at hmem
        exact hmem
      · intro hmem
        rcases hrep with ⟨f, p, rfl, hf, hdom, hlk⟩
        exact ⟨env i, env j, hlk i, hlk j, hmem⟩
    all_goals exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
  | eq i j =>
    intro e env b hrep hm
    rcases hS _ hm with ⟨c', e', b', heq, _, _, hr⟩
    have ⟨hce, rfl⟩ := op_inj M heq
    have ⟨rfl, rfl⟩ := op_inj M hce
    rcases hr with ⟨_, _, hceq, _⟩ | ⟨i', j', hceq, hiff⟩ | ⟨hceq, _⟩ | ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · have ⟨_, hij⟩ := op_inj M hceq
      have ⟨rfl, rfl⟩ := op_inj M hij
      rw [hiff]
      constructor
      · rintro ⟨vi, vj, hli, hlj, hveq⟩
        rw [lookup_eq_of_represents M hrep hli, lookup_eq_of_represents M hrep hlj] at hveq
        exact hveq
      · intro hveq
        rcases hrep with ⟨f, p, rfl, hf, hdom, hlk⟩
        exact ⟨env i, env j, hlk i, hlk j, hveq⟩
    all_goals exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
  | bot =>
    intro e env b _ hm
    rcases hS _ hm with ⟨c', e', b', heq, _, _, hr⟩
    have ⟨hce, rfl⟩ := op_inj M heq
    have ⟨rfl, rfl⟩ := op_inj M hce
    rcases hr with ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩ | ⟨_, hb0⟩ | ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact ⟨fun h1 => absurd (natCode_inj M (hb0.symm.trans h1)) (by decide), False.elim⟩
    all_goals exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
  | imp φ1 φ2 ih1 ih2 =>
    intro e env b hrep hm
    rcases hS _ hm with ⟨c', e', b', heq, _, _, hr⟩
    have ⟨hce, rfl⟩ := op_inj M heq
    have ⟨rfl, rfl⟩ := op_inj M hce
    rcases hr with ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩ | ⟨hceq, _⟩ |
      ⟨c1, c2, hceq, b1, b2, m1, m2, hiff⟩ | ⟨_, _, hceq, _⟩
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · have ⟨_, hcs⟩ := op_inj M hceq
      have ⟨rfl, rfl⟩ := op_inj M hcs
      rw [hiff, ih1 e env b1 hrep m1, ih2 e env b2 hrep m2]; rfl
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
  | bex i φ1 ih =>
    intro e env b hrep hm
    rcases hS _ hm with ⟨c', e', b', heq, _, hb01, hr⟩
    have ⟨hce, rfl⟩ := op_inj M heq
    have ⟨rfl, rfl⟩ := op_inj M hce
    rcases hr with ⟨_, _, hceq, _⟩ | ⟨_, _, hceq, _⟩ | ⟨hceq, _⟩ | ⟨_, _, hceq, _⟩ |
      ⟨i', c1, hceq, hp, hn⟩
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · exact absurd (natCode_inj M (op_inj M hceq).1) (by decide)
    · have ⟨_, hic⟩ := op_inj M hceq
      have ⟨rfl, rfl⟩ := op_inj M hic
      constructor
      · intro hb1
        rcases hp hb1 with ⟨v, hlv, x, hxv, e1, hsh, hm1⟩
        rw [lookup_eq_of_represents M hrep hlv] at hxv
        exact ⟨x, hxv, (ih e1 (consEnv x env) (natCode M 1) (represents_of_isShiftEnv M hrep hsh) hm1).mp rfl⟩
      · intro ⟨x, hxe, hsat⟩
        rcases hb01 with hb0 | hb1
        · rcases hn hb0 with ⟨v, hlv, hall⟩
          rw [lookup_eq_of_represents M hrep hlv] at hall
          rcases hall x hxe with ⟨e1, hsh, hm0⟩
          have h01 := (ih e1 (consEnv x env) (natCode M 0) (represents_of_isShiftEnv M hrep hsh) hm0).mpr hsat
          exact absurd (natCode_inj M h01) (by decide)
        · exact hb1

lemma delta0Table_complete (M : ZFModel) :
    ∀ (φ : Delta0Form) (e : M.Carrier) (env : Nat → M.Carrier),
      Represents M e env →
      ∃ S : M.Carrier, IsDelta0Table M S ∧
        ∃ b : M.Carrier, (b = natCode M 0 ∨ b = natCode M 1) ∧
          M.mem (op M (op M (codeDelta0 M φ) e) b) S ∧
          (b = natCode M 1 ↔ evalDelta0 M.mem env φ) := by
  intro φ
  induction φ with
  | mem i j =>
    intro e env hrep
    by_cases h : M.mem (env i) (env j)
    · let S := sing M (op M (op M (codeDelta0 M (.mem i j)) e) (natCode M 1))
      have hS : IsDelta0Table M S := by
        intro t ht; rw [(mem_sing_iff M t _).mp ht]
        refine ⟨_, e, natCode M 1, rfl, isEnv_of_represents M hrep, Or.inr rfl, Or.inl ⟨natCode M i, natCode M j, rfl, ?_⟩⟩
        rcases hrep with ⟨f, p, rfl, hf, hdom, hlk⟩
        exact ⟨fun _ => ⟨env i, env j, hlk i, hlk j, h⟩, fun _ => rfl⟩
      exact ⟨S, hS, natCode M 1, Or.inr rfl, (mem_sing_iff M _ _).mpr rfl, ⟨fun _ => h, fun _ => rfl⟩⟩
    · let S := sing M (op M (op M (codeDelta0 M (.mem i j)) e) (natCode M 0))
      have hS : IsDelta0Table M S := by
        intro t ht; rw [(mem_sing_iff M t _).mp ht]
        refine ⟨_, e, natCode M 0, rfl, isEnv_of_represents M hrep, Or.inl rfl, Or.inl ⟨natCode M i, natCode M j, rfl, ?_⟩⟩
        exact ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun ⟨vi, vj, hli, hlj, hm⟩ => by
          rw [lookup_eq_of_represents M hrep hli, lookup_eq_of_represents M hrep hlj] at hm
          exact absurd hm h⟩
      exact ⟨S, hS, natCode M 0, Or.inl rfl, (mem_sing_iff M _ _).mpr rfl,
             ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun hm => absurd hm h⟩⟩
  | eq i j =>
    intro e env hrep
    by_cases h : env i = env j
    · let S := sing M (op M (op M (codeDelta0 M (.eq i j)) e) (natCode M 1))
      have hS : IsDelta0Table M S := by
        intro t ht; rw [(mem_sing_iff M t _).mp ht]
        refine ⟨_, e, natCode M 1, rfl, isEnv_of_represents M hrep, Or.inr rfl, Or.inr (Or.inl ⟨natCode M i, natCode M j, rfl, ?_⟩)⟩
        rcases hrep with ⟨f, p, rfl, hf, hdom, hlk⟩
        exact ⟨fun _ => ⟨env i, env j, hlk i, hlk j, h⟩, fun _ => rfl⟩
      exact ⟨S, hS, natCode M 1, Or.inr rfl, (mem_sing_iff M _ _).mpr rfl, ⟨fun _ => h, fun _ => rfl⟩⟩
    · let S := sing M (op M (op M (codeDelta0 M (.eq i j)) e) (natCode M 0))
      have hS : IsDelta0Table M S := by
        intro t ht; rw [(mem_sing_iff M t _).mp ht]
        refine ⟨_, e, natCode M 0, rfl, isEnv_of_represents M hrep, Or.inl rfl, Or.inr (Or.inl ⟨natCode M i, natCode M j, rfl, ?_⟩)⟩
        exact ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun ⟨vi, vj, hli, hlj, heq⟩ => by
          rw [lookup_eq_of_represents M hrep hli, lookup_eq_of_represents M hrep hlj] at heq
          exact absurd heq h⟩
      exact ⟨S, hS, natCode M 0, Or.inl rfl, (mem_sing_iff M _ _).mpr rfl,
             ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun heq => absurd heq h⟩⟩
  | bot =>
    intro e env hrep
    let S := sing M (op M (op M (codeDelta0 M .bot) e) (natCode M 0))
    have hS : IsDelta0Table M S := by
      intro t ht; rw [(mem_sing_iff M t _).mp ht]
      exact ⟨_, e, natCode M 0, rfl, isEnv_of_represents M hrep, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    exact ⟨S, hS, natCode M 0, Or.inl rfl, (mem_sing_iff M _ _).mpr rfl,
           ⟨fun h01 => absurd (natCode_inj M h01) (by decide), False.elim⟩⟩
  | imp φ1 φ2 ih1 ih2 =>
    intro e env hrep
    rcases ih1 e env hrep with ⟨S1, hS1, b1, _, hm1, hiff1⟩
    rcases ih2 e env hrep with ⟨S2, hS2, b2, _, hm2, hiff2⟩
    let S12 := bUnion M S1 S2
    have hS12 : IsDelta0Table M S12 := isDelta0Table_bUnion M hS1 hS2
    have hm1' : M.mem (op M (op M (codeDelta0 M φ1) e) b1) S12 := (mem_bUnion_iff M _ _ _).mpr (Or.inl hm1)
    have hm2' : M.mem (op M (op M (codeDelta0 M φ2) e) b2) S12 := (mem_bUnion_iff M _ _ _).mpr (Or.inr hm2)
    by_cases h : evalDelta0 M.mem env (.imp φ1 φ2)
    · have hrule : IsTableEntryRule M S12 (codeDelta0 M (.imp φ1 φ2)) e (natCode M 1) :=
        ⟨isEnv_of_represents M hrep, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨codeDelta0 M φ1, codeDelta0 M φ2, rfl, b1, b2, hm1', hm2',
           ⟨fun _ hb1 => (hiff2.mpr (h (hiff1.mp hb1))), fun _ => rfl⟩⟩)))⟩
      exact ⟨bUnion M S12 (sing M _), isDelta0Table_extend M hS12 hrule, natCode M 1, Or.inr rfl,
             (mem_bUnion_iff M _ _ _).mpr (Or.inr ((mem_sing_iff M _ _).mpr rfl)),
             ⟨fun _ => h, fun _ => rfl⟩⟩
    · have hrule : IsTableEntryRule M S12 (codeDelta0 M (.imp φ1 φ2)) e (natCode M 0) :=
        ⟨isEnv_of_represents M hrep, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨codeDelta0 M φ1, codeDelta0 M φ2, rfl, b1, b2, hm1', hm2',
           ⟨fun h01 => absurd (natCode_inj M h01) (by decide),
            fun himp => absurd (fun hp => hiff2.mp (himp (hiff1.mpr hp))) h⟩⟩)))⟩
      exact ⟨bUnion M S12 (sing M _), isDelta0Table_extend M hS12 hrule, natCode M 0, Or.inl rfl,
             (mem_bUnion_iff M _ _ _).mpr (Or.inr ((mem_sing_iff M _ _).mpr rfl)),
             ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun h' => absurd h' h⟩⟩
  | bex i φ1 ih =>
    intro e env hrep
    let p_col := op M (codeDelta0 M φ1) e
    let dColl : D0 :=
      dAnd (dIsDelta0Table 2)
        (dWithOp 0 (fun c1 e0 =>
          dBex 2 (fun t => dWithOp t (fun ce b =>
            dWithOp ce (fun c1' e1 =>
              dAnd (dEq c1' c1) (dAnd (dOr (dIsNat 0 b) (dIsNat 1 b)) (dIsShiftEnv e1 1 e0)))))))
    have hcoll_eval : ∀ (S x : M.Carrier),
        evalDelta0 M.mem (consEnv S (consEnv x (fun _ => p_col))) (dColl 3) ↔
          IsDelta0Table M S ∧ ∃ e1 b1, (b1 = natCode M 0 ∨ b1 = natCode M 1) ∧
            IsShiftEnv M e1 x e ∧ M.mem (op M (op M (codeDelta0 M φ1) e1) b1) S := by
      intro S x
      have hst : consEnv S (consEnv x (fun _ => p_col)) =
          stackEnv (fun j => if j = 0 then p_col else if j = 1 then x else S) 3 := by
        funext k; cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => simp [consEnv, stackEnv]
      rw [hst]
      change dEval M.mem _ 3 (dAnd (dIsDelta0Table 2)
        (dWithOp 0 (fun c1 e0 =>
          dBex 2 (fun t => dWithOp t (fun ce b =>
            dWithOp ce (fun c1' e1 =>
              dAnd (dEq c1' c1) (dAnd (dOr (dIsNat 0 b) (dIsNat 1 b)) (dIsShiftEnv e1 1 e0)))))))) ↔ _
      rw [dEval_and, dEval_isDelta0Table M _ (by omega)]
      refine and_congr Iff.rfl ?_
      rw [dEval_withOp M _ (by omega) _ (fun c1 e0 =>
            ∃ e1 b1, (b1 = natCode M 0 ∨ b1 = natCode M 1) ∧
              IsShiftEnv M e1 x e0 ∧ M.mem (op M (op M c1 e1) b1) S)]
      · constructor
        · rintro ⟨c1, e0, hp, hr⟩
          have ⟨rfl, rfl⟩ := op_inj M hp
          exact hr
        · intro hr; exact ⟨codeDelta0 M φ1, e, rfl, hr⟩
      · intro vs1 d1 c1i e0i hd1 hc1i he0i hpre1
        rw [dEval_bexOp M vs1 (by omega) _ (fun ce b1 =>
              ∃ c1' e1, ce = op M c1' e1 ∧ c1' = vs1 c1i ∧
                (b1 = natCode M 0 ∨ b1 = natCode M 1) ∧ IsShiftEnv M e1 x (vs1 e0i)),
            hpre1 2 (by omega)]
        · constructor
          · rintro ⟨_, b1, hm, c1', e1, rfl, rfl, hb, hsh⟩; exact ⟨e1, b1, hb, hsh, hm⟩
          · rintro ⟨e1, b1, hb, hsh, hm⟩; exact ⟨op M (vs1 c1i) e1, b1, hm, vs1 c1i, e1, rfl, rfl, hb, hsh⟩
        · intro vs2 d2 cei bi hd2 hcei hbi hpre2
          refine dEval_withOp M vs2 hcei _ (fun c1' e1 =>
            c1' = vs1 c1i ∧ (vs2 bi = natCode M 0 ∨ vs2 bi = natCode M 1) ∧ IsShiftEnv M e1 x (vs1 e0i)) ?_
          intro vs3 d3 c1'i e1i hd3 hc1'i he1i hpre3
          rw [dEval_and, dEval_and, dEval_eq M.mem vs3 hc1'i (by omega),
              dEval_or, dEval_isNat M 0 vs3 (by omega), dEval_isNat M 1 vs3 (by omega),
              dEval_isShiftEnv M vs3 he1i (by omega) (by omega),
              (hpre3 c1i (by omega)).trans (hpre2 c1i (by omega)),
              hpre3 bi (by omega),
              (hpre3 1 (by omega)).trans ((hpre2 1 (by omega)).trans (hpre1 1 (by omega))),
              (hpre3 e0i (by omega)).trans (hpre2 e0i (by omega))]
          simp
    have hcol := M.collection (SigmaForm.base (dColl 3)) (fun _ => p_col) (env i) (by
      intro x _
      rcases exists_isShiftEnv M hrep x with ⟨e1, hsh⟩
      rcases ih e1 (consEnv x env) (represents_of_isShiftEnv M hrep hsh) with ⟨Sx, hSx, bx, hbx, hmx, _⟩
      exact ⟨Sx, (hcoll_eval Sx x).mpr ⟨hSx, e1, bx, hbx, hsh, hmx⟩⟩)
    rcases hcol with ⟨B, hB⟩
    have hsep := M.sepDelta0 (renDelta0 (fun _ => 0) (dIsDelta0Table 0 1)) (fun _ => p_col) B
    rcases hsep with ⟨Bgood, hBgood⟩
    have hgood_tab : ∀ S, M.mem S Bgood → IsDelta0Table M S := by
      intro S hS
      have h1 := ((hBgood S).mp hS).2
      rw [evalDelta0_ren] at h1
      exact (dEval_isDelta0Table M (fun _ => S) (by omega)).mp h1
    let Ssub := M.union Bgood
    have hSsub : IsDelta0Table M Ssub := isDelta0Table_sUnion M hgood_tab
    have hmem_Ssub : ∀ x, M.mem x (env i) →
        ∃ e1 b1, (b1 = natCode M 0 ∨ b1 = natCode M 1) ∧
          IsShiftEnv M e1 x e ∧ M.mem (op M (op M (codeDelta0 M φ1) e1) b1) Ssub := by
      intro x hx
      rcases hB x hx with ⟨Sx, hSxB, hSxe⟩
      rcases (hcoll_eval Sx x).mp hSxe with ⟨hSxT, e1, b1, hb1, hsh, hm⟩
      have hSxG : M.mem Sx Bgood := (hBgood Sx).mpr ⟨hSxB, by
        rw [evalDelta0_ren]
        exact (dEval_isDelta0Table M (fun _ => Sx) (by omega)).mpr hSxT⟩
      exact ⟨e1, b1, hb1, hsh, (M.union_spec _ Bgood).mpr ⟨Sx, hSxG, hm⟩⟩
    rcases hrep with ⟨f, p, rfl, hf, hdom, hlk⟩
    have hrep' : Represents M (op M f p) env := ⟨f, p, rfl, hf, hdom, hlk⟩
    by_cases h : evalDelta0 M.mem env (.bex i φ1)
    · rcases h with ⟨x, hxe, hsat⟩
      rcases hmem_Ssub x hxe with ⟨e1, b1, _, hsh, hm1⟩
      have hb1 : b1 = natCode M 1 := (delta0Table_sound M Ssub hSsub φ1 e1 (consEnv x env) b1
        (represents_of_isShiftEnv M hrep' hsh) hm1).mpr hsat
      subst hb1
      have hrule : IsTableEntryRule M Ssub (codeDelta0 M (.bex i φ1)) (op M f p) (natCode M 1) :=
        ⟨⟨f, p, rfl, hf⟩, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inr
          ⟨natCode M i, codeDelta0 M φ1, rfl,
           fun _ => ⟨env i, hlk i, x, hxe, e1, hsh, hm1⟩,
           fun h01 => absurd (natCode_inj M h01) (by decide)⟩)))⟩
      exact ⟨bUnion M Ssub (sing M _), isDelta0Table_extend M hSsub hrule, natCode M 1, Or.inr rfl,
             (mem_bUnion_iff M _ _ _).mpr (Or.inr ((mem_sing_iff M _ _).mpr rfl)),
             ⟨fun _ => ⟨x, hxe, hsat⟩, fun _ => rfl⟩⟩
    · have hall0 : ∀ x, M.mem x (env i) →
          ∃ e1, IsShiftEnv M e1 x (op M f p) ∧ M.mem (op M (op M (codeDelta0 M φ1) e1) (natCode M 0)) Ssub := by
        intro x hxe
        rcases hmem_Ssub x hxe with ⟨e1, b1, hb01, hsh, hm⟩
        rcases hb01 with rfl | rfl
        · exact ⟨e1, hsh, hm⟩
        · have hsat := (delta0Table_sound M Ssub hSsub φ1 e1 (consEnv x env) (natCode M 1)
            (represents_of_isShiftEnv M hrep' hsh) hm).mp rfl
          exact absurd ⟨x, hxe, hsat⟩ h
      have hrule : IsTableEntryRule M Ssub (codeDelta0 M (.bex i φ1)) (op M f p) (natCode M 0) :=
        ⟨⟨f, p, rfl, hf⟩, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr
          ⟨natCode M i, codeDelta0 M φ1, rfl,
           fun h01 => absurd (natCode_inj M h01) (by decide),
           fun _ => ⟨env i, hlk i, hall0⟩⟩)))⟩
      exact ⟨bUnion M Ssub (sing M _), isDelta0Table_extend M hSsub hrule, natCode M 0, Or.inl rfl,
             (mem_bUnion_iff M _ _ _).mpr (Or.inr ((mem_sing_iff M _ _).mpr rfl)),
             ⟨fun h01 => absurd (natCode_inj M h01) (by decide), fun h' => absurd h' h⟩⟩

/-! ### Prefix chains -/

inductive ExtendsBy {M : Type} : Nat → (Nat → M) → (Nat → M) → Prop where
  | zero (env : Nat → M) : ExtendsBy 0 env env
  | succ {k : Nat} {env env' : Nat → M} (x : M) :
      ExtendsBy k env env' → ExtendsBy (k + 1) env (consEnv x env')

lemma extendsBy_cons {M : Type} {k : Nat} {e1 e2 : Nat → M} (x : M)
    (h : ExtendsBy k (consEnv x e1) e2) : ExtendsBy (k + 1) e1 e2 := by
  induction k generalizing e2 with
  | zero => cases h; exact ExtendsBy.succ x (ExtendsBy.zero e1)
  | succ k ih =>
    cases h with
    | succ y h' => exact ExtendsBy.succ y (ih h')

lemma evalSigma_prefix {M : Type} (mem : M → M → Prop) :
    ∀ {n : Nat} (φ : SigmaForm (n + 1)) (env : Nat → M),
      evalSigma mem env φ ↔
        ∃ env' : Nat → M, ExtendsBy (numEx φ) env env' ∧ evalPi mem env' (matrixSigma φ)
  | _, .ofPi ψ, env => by
    simp only [numEx, matrixSigma, evalSigma]
    constructor
    · intro h; exact ⟨env, ExtendsBy.zero env, h⟩
    · rintro ⟨env', he, h⟩; cases he; exact h
  | n, .ex φ, env => by
    simp only [numEx, matrixSigma, evalSigma]
    constructor
    · rintro ⟨x, hx⟩
      rcases (evalSigma_prefix mem φ (consEnv x env)).mp hx with ⟨env', he, hp⟩
      exact ⟨env', extendsBy_cons x he, hp⟩
    · rintro ⟨env', he, hp⟩
      have aux : ∀ {k : Nat} {e1 e2 : Nat → M}, ExtendsBy (k + 1) e1 e2 →
          ∃ x : M, ExtendsBy k (consEnv x e1) e2 := by
        intro k e1 e2 h
        induction k generalizing e1 e2 with
        | zero =>
          cases h with
          | succ x h0 => cases h0; exact ⟨x, ExtendsBy.zero _⟩
        | succ k ih =>
          cases h with
          | succ y hk =>
            rcases ih hk with ⟨x, hx⟩
            exact ⟨x, ExtendsBy.succ y hx⟩
      rcases aux he with ⟨x, hx⟩
      exact ⟨x, (evalSigma_prefix mem φ (consEnv x env)).mpr ⟨env', hx, hp⟩⟩

lemma evalPi_prefix {M : Type} (mem : M → M → Prop) :
    ∀ {n : Nat} (ψ : PiForm (n + 1)) (env : Nat → M),
      evalPi mem env ψ ↔
        ∀ env' : Nat → M, ExtendsBy (numAll ψ) env env' → evalSigma mem env' (matrixPi ψ)
  | _, .ofSigma φ, env => by
    simp only [numAll, matrixPi, evalPi]
    constructor
    · intro h env' he; cases he; exact h
    · intro h; exact h env (ExtendsBy.zero env)
  | n, .all ψ, env => by
    simp only [numAll, matrixPi, evalPi]
    constructor
    · intro h env' he
      have aux : ∀ {k : Nat} {e1 e2 : Nat → M}, ExtendsBy (k + 1) e1 e2 →
          ∃ x : M, ExtendsBy k (consEnv x e1) e2 := by
        intro k e1 e2 h'
        induction k generalizing e1 e2 with
        | zero =>
          cases h' with
          | succ x h0 => cases h0; exact ⟨x, ExtendsBy.zero _⟩
        | succ k ih =>
          cases h' with
          | succ y hk =>
            rcases ih hk with ⟨x, hx⟩
            exact ⟨x, ExtendsBy.succ y hx⟩
      rcases aux he with ⟨x, hx⟩
      exact (evalPi_prefix mem ψ (consEnv x env)).mp (h x) env' hx
    · intro h x
      exact (evalPi_prefix mem ψ (consEnv x env)).mpr fun env' he => h env' (extendsBy_cons x he)

lemma chain_sound (M : ZFModel) {T k e eEnd : M.Carrier} {env : Nat → M.Carrier}
    (hrep : Represents M e env) (hc : IsChain M T k e eEnd) :
    ∀ (m : Nat) (em : M.Carrier), M.mem (op M (natCode M m) em) T →
      ∃ env' : Nat → M.Carrier, ExtendsBy m env env' ∧ Represents M em env' := by
  rcases hc with ⟨hT, h0, _, hstep⟩
  intro m
  induction m with
  | zero =>
    intro em hm
    have heq : em = e := hT.2 (natCode M 0) em e hm h0
    subst heq
    exact ⟨env, ExtendsBy.zero env, hrep⟩
  | succ m ih =>
    intro em hm
    rcases hstep (natCode M (m + 1)) em hm with ⟨h0', _⟩ | ⟨j0, e0, x, hjm, hjs, hm0, hsh⟩
    · exact absurd h0' (natCode_succ_ne_zero M m)
    · have hj0 := vSucc_inj_of_mem_natCode M hjm hjs
      rw [hj0] at hm0
      rcases ih e0 hm0 with ⟨env0, he0, hrep0⟩
      exact ⟨consEnv x env0, ExtendsBy.succ x he0, represents_of_isShiftEnv M hrep0 hsh⟩

lemma chain_complete (M : ZFModel) :
    ∀ (k : Nat) {e : M.Carrier} {env env' : Nat → M.Carrier},
      Represents M e env → ExtendsBy k env env' →
      ∃ T eEnd : M.Carrier,
        IsChain M T (natCode M k) e eEnd ∧ Represents M eEnd env' ∧
        (∀ j e', M.mem (op M j e') T → ∃ i : Nat, i ≤ k ∧ j = natCode M i) := by
  intro k
  induction k with
  | zero =>
    intro e env env' hrep he
    cases he
    let T := sing M (op M (natCode M 0) e)
    have hT : IsFunc M T :=
      ⟨fun a ha => ⟨natCode M 0, e, (mem_sing_iff M a _).mp ha⟩,
       fun _ v1 v2 h1 h2 => (op_inj M ((mem_sing_iff M _ _).mp h1)).2.trans
         (op_inj M ((mem_sing_iff M _ _).mp h2)).2.symm⟩
    refine ⟨T, e, ⟨hT, (mem_sing_iff M _ _).mpr rfl, (mem_sing_iff M _ _).mpr rfl, ?_⟩, hrep, ?_⟩
    · intro j e' hm
      exact Or.inl (op_inj M ((mem_sing_iff M _ _).mp hm))
    · intro j e' hm
      exact ⟨0, Nat.le_refl 0, (op_inj M ((mem_sing_iff M _ _).mp hm)).1⟩
  | succ k ih =>
    intro e env env' hrep he
    cases he with
    | succ x hk =>
      rcases ih hrep hk with ⟨Tk, ek, hck, hrepk, hdomk⟩
      rcases exists_isShiftEnv M hrepk x with ⟨e1, hsh⟩
      let T1 := bUnion M Tk (sing M (op M (natCode M (k + 1)) e1))
      have hT1 : IsFunc M T1 := by
        refine ⟨fun a ha => ?_, fun j v1 v2 h1 h2 => ?_⟩
        · rcases (mem_bUnion_iff M a _ _).mp ha with ha1 | ha2
          · exact hck.1.1 a ha1
          · exact ⟨natCode M (k + 1), e1, (mem_sing_iff M a _).mp ha2⟩
        · rcases (mem_bUnion_iff M _ _ _).mp h1 with h1a | h1b <;>
          rcases (mem_bUnion_iff M _ _ _).mp h2 with h2a | h2b
          · exact hck.1.2 j v1 v2 h1a h2a
          · rcases hdomk j v1 h1a with ⟨i, hi, rfl⟩
            have := natCode_inj M (op_inj M ((mem_sing_iff M _ _).mp h2b)).1
            omega
          · rcases hdomk j v2 h2a with ⟨i, hi, rfl⟩
            have := natCode_inj M (op_inj M ((mem_sing_iff M _ _).mp h1b)).1
            omega
          · exact (op_inj M ((mem_sing_iff M _ _).mp h1b)).2.trans
              (op_inj M ((mem_sing_iff M _ _).mp h2b)).2.symm
      refine ⟨T1, e1, ⟨hT1, (mem_bUnion_iff M _ _ _).mpr (Or.inl hck.2.1),
        (mem_bUnion_iff M _ _ _).mpr (Or.inr ((mem_sing_iff M _ _).mpr rfl)), ?_⟩,
        represents_of_isShiftEnv M hrepk hsh, ?_⟩
      · intro j e' hm
        rcases (mem_bUnion_iff M _ _ _).mp hm with h1 | h2
        · rcases hck.2.2.2 j e' h1 with h0 | ⟨j0, e0, y, hjm, hjs, hm0, hsh0⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j0, e0, y, hjm, hjs, (mem_bUnion_iff M _ _ _).mpr (Or.inl hm0), hsh0⟩
        · rcases op_inj M ((mem_sing_iff M _ _).mp h2) with ⟨hj, he'⟩
          rw [hj, he']
          exact Or.inr ⟨natCode M k, ek, x,
            (mem_vSucc_iff M _ _).mpr (Or.inr rfl), rfl,
            (mem_bUnion_iff M _ _ _).mpr (Or.inl hck.2.2.1), hsh⟩
      · intro j e' hm
        rcases (mem_bUnion_iff M _ _ _).mp hm with h1 | h2
        · rcases hdomk j e' h1 with ⟨i, hi, rfl⟩
          exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
        · exact ⟨k + 1, Nat.le_refl _, (op_inj M ((mem_sing_iff M _ _).mp h2)).1⟩

/-! ## Section 7: Universal Truth Formulas -/

def dSat0SBody : D0 :=
  dWithOp 0 (fun c e => dAnd (dIsDelta0Table 1) (dHasEntryNat 1 c e 1))

def dSat0PBody : D0 :=
  dForOp 0 (fun c e => dImp (dIsDelta0Table 1) (dNot (dHasEntryNat 1 c e 0)))

def sat0S : SigmaForm 1 := .ex (.ofPi (.base (dSat0SBody 2)))
def sat0P : PiForm 1 := .all (.ofSigma (.base (dSat0PBody 2)))

lemma sat0S_spec (M : ZFModel) (φ : Delta0Form) (e : M.Carrier) (env : Nat → M.Carrier)
    (hrep : Represents M e env) :
    evalSigma M.mem (fun _ => op M (codeDelta0 M φ) e) sat0S ↔ evalDelta0 M.mem env φ := by
  have hev : ∀ S : M.Carrier,
      evalDelta0 M.mem (consEnv S (fun _ => op M (codeDelta0 M φ) e)) (dSat0SBody 2) ↔
        IsDelta0Table M S ∧ M.mem (op M (op M (codeDelta0 M φ) e) (natCode M 1)) S := by
    intro S
    have hst : consEnv S (fun _ => op M (codeDelta0 M φ) e) =
        stackEnv (fun i => if i = 0 then op M (codeDelta0 M φ) e else S) 2 := by
      funext k; cases k with | zero => rfl | succ k => simp [consEnv, stackEnv]
    rw [hst]
    change dEval M.mem _ 2 dSat0SBody ↔ _
    rw [dSat0SBody, dEval_withOp M _ (by omega) _ (fun c e' =>
          IsDelta0Table M S ∧ M.mem (op M (op M c e') (natCode M 1)) S)]
    · constructor
      · rintro ⟨c, e', hop, h⟩; have ⟨rfl, rfl⟩ := op_inj M hop; exact h
      · intro h; exact ⟨codeDelta0 M φ, e, rfl, h⟩
    · intro vs1 d1 ci ei hd1 hci hei hpre1
      rw [dEval_and, dEval_isDelta0Table M vs1 (by omega), dEval_hasEntryNat M vs1 1 (by omega) hci hei,
          hpre1 1 (by omega)]
      simp
  simp only [sat0S, evalSigma, evalPi, hev]
  constructor
  · rintro ⟨S, hS, hm⟩
    exact (delta0Table_sound M S hS φ e env (natCode M 1) hrep hm).mp rfl
  · intro h
    rcases delta0Table_complete M φ e env hrep with ⟨S, hS, b, _, hm, hiff⟩
    have hb1 : b = natCode M 1 := hiff.mpr h
    subst hb1
    exact ⟨S, hS, hm⟩

lemma sat0P_spec (M : ZFModel) (φ : Delta0Form) (e : M.Carrier) (env : Nat → M.Carrier)
    (hrep : Represents M e env) :
    evalPi M.mem (fun _ => op M (codeDelta0 M φ) e) sat0P ↔ evalDelta0 M.mem env φ := by
  have hev : ∀ S : M.Carrier,
      evalDelta0 M.mem (consEnv S (fun _ => op M (codeDelta0 M φ) e)) (dSat0PBody 2) ↔
        (IsDelta0Table M S → ¬ M.mem (op M (op M (codeDelta0 M φ) e) (natCode M 0)) S) := by
    intro S
    have hst : consEnv S (fun _ => op M (codeDelta0 M φ) e) =
        stackEnv (fun i => if i = 0 then op M (codeDelta0 M φ) e else S) 2 := by
      funext k; cases k with | zero => rfl | succ k => simp [consEnv, stackEnv]
    rw [hst]
    change dEval M.mem _ 2 dSat0PBody ↔ _
    rw [dSat0PBody, dEval_forOp M _ (by omega) _ (fun c e' =>
          IsDelta0Table M S → ¬ M.mem (op M (op M c e') (natCode M 0)) S)]
    · constructor
      · intro h; exact h (codeDelta0 M φ) e rfl
      · intro h c e' hop; have ⟨rfl, rfl⟩ := op_inj M hop; exact h
    · intro vs1 d1 ci ei hd1 hci hei hpre1
      rw [dEval_imp, dEval_not, dEval_isDelta0Table M vs1 (by omega),
          dEval_hasEntryNat M vs1 0 (by omega) hci hei, hpre1 1 (by omega)]
      simp
  simp only [sat0P, evalPi, evalSigma, hev]
  constructor
  · intro h
    rcases delta0Table_complete M φ e env hrep with ⟨S, hS, b, hb01, hm, hiff⟩
    rcases hb01 with rfl | rfl
    · exact absurd hm (h S hS)
    · exact hiff.mp rfl
  · intro h S hS hm
    have h01 := (delta0Table_sound M S hS φ e env (natCode M 0) hrep hm).mpr h
    exact absurd (natCode_inj M h01) (by decide)

def dSatS0Body : D0 :=
  dWithOp 0 (fun kc e => dWithOp kc (fun k c =>
    dAnd (dIsChain 1 k e 2) (dAnd (dIsDelta0Table 3) (dHasEntryNat 3 c 2 1))))

def dSatP0Body : D0 :=
  dForOp 0 (fun kc e => dForOp kc (fun k c =>
    dImp (dIsChain 1 k e 2) (dImp (dIsDelta0Table 3) (dNot (dHasEntryNat 3 c 2 0)))))

def dSatStepBody : D0 :=
  dWithOp 0 (fun kc e => dWithOp kc (fun k c =>
    dAnd (dIsChain 1 k e 2) (dIsOp 3 c 2)))

def dSatStepBodyFor : D0 :=
  dForOp 0 (fun kc e => dForOp kc (fun k c =>
    dImp (dIsChain 1 k e 2) (dIsOp 3 c 2)))

def satPair : (n : Nat) → SigmaForm (n + 1) × PiForm (n + 1)
  | 0 =>
    (.ex (.ex (.ex (.ofPi (.base (dSatS0Body 4))))),
     .all (.all (.all (.ofSigma (.base (dSatP0Body 4))))))
  | n + 1 =>
    let sp := satPair n
    (.ex (.ex (.ex (.ofPi (piAndD0 (dSatStepBody 4) (renPi (fun _ => 0) sp.2))))),
     .all (.all (.all (.ofSigma (sigmaImpD0 (dSatStepBody 4) (renSigma (fun _ => 0) sp.1))))))

def satS (n : Nat) : SigmaForm (n + 1) := (satPair n).1
def satP (n : Nat) : PiForm (n + 1) := (satPair n).2

lemma satS_zero : satS 0 = .ex (.ex (.ex (.ofPi (.base (dSatS0Body 4))))) := rfl
lemma satP_zero : satP 0 = .all (.all (.all (.ofSigma (.base (dSatP0Body 4))))) := rfl
lemma satS_succ (n : Nat) :
    satS (n + 1) = .ex (.ex (.ex (.ofPi (piAndD0 (dSatStepBody 4) (renPi (fun _ => 0) (satP n)))))) := rfl
lemma satP_succ (n : Nat) :
    satP (n + 1) = .all (.all (.all (.ofSigma (sigmaImpD0 (dSatStepBody 4) (renSigma (fun _ => 0) (satS n)))))) := rfl

lemma stackEnv4 {M : Type} (z T eEnd w : M) :
    consEnv w (consEnv eEnd (consEnv T (fun _ => z))) =
      stackEnv (fun i => if i = 0 then z else if i = 1 then T else if i = 2 then eEnd else w) 4 := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => simp [consEnv, stackEnv]

lemma dEval_satS0Body (M : ZFModel) (k c e T eEnd S : M.Carrier) :
    evalDelta0 M.mem (consEnv S (consEnv eEnd (consEnv T (fun _ => op M (op M k c) e)))) (dSatS0Body 4) ↔
      IsChain M T k e eEnd ∧ IsDelta0Table M S ∧ M.mem (op M (op M c eEnd) (natCode M 1)) S := by
  rw [stackEnv4]
  change dEval M.mem _ 4 dSatS0Body ↔ _
  rw [dSatS0Body, dEval_withOp M _ (by omega) _ (fun kc e0 =>
        ∃ k0 c0, kc = op M k0 c0 ∧
          IsChain M T k0 e0 eEnd ∧ IsDelta0Table M S ∧ M.mem (op M (op M c0 eEnd) (natCode M 1)) S)]
  · constructor
    · rintro ⟨_, _, h1, _, _, h2, hr⟩
      have ⟨rfl, rfl⟩ := op_inj M h1
      have ⟨rfl, rfl⟩ := op_inj M h2
      exact hr
    · intro hr; exact ⟨op M k c, e, rfl, k, c, rfl, hr⟩
  · intro vs1 d1 kci e0i hd1 hkci he0i hpre1
    refine dEval_withOp M vs1 hkci _ (fun k0 c0 =>
      IsChain M T k0 (vs1 e0i) eEnd ∧ IsDelta0Table M S ∧ M.mem (op M (op M c0 eEnd) (natCode M 1)) S) ?_
    intro vs2 d2 k0i c0i hd2 hk0i hc0i hpre2
    rw [dEval_and, dEval_and,
        dEval_isChain M vs2 (by omega) hk0i (by omega) (by omega),
        dEval_isDelta0Table M vs2 (by omega),
        dEval_hasEntryNat M vs2 1 (by omega) hc0i (by omega),
        (hpre2 1 (by omega)).trans (hpre1 1 (by omega)),
        hpre2 e0i (by omega),
        (hpre2 2 (by omega)).trans (hpre1 2 (by omega)),
        (hpre2 3 (by omega)).trans (hpre1 3 (by omega))]
    simp

lemma dEval_satP0Body (M : ZFModel) (k c e T eEnd S : M.Carrier) :
    evalDelta0 M.mem (consEnv S (consEnv eEnd (consEnv T (fun _ => op M (op M k c) e)))) (dSatP0Body 4) ↔
      (IsChain M T k e eEnd → IsDelta0Table M S → ¬ M.mem (op M (op M c eEnd) (natCode M 0)) S) := by
  rw [stackEnv4]
  change dEval M.mem _ 4 dSatP0Body ↔ _
  rw [dSatP0Body, dEval_forOp M _ (by omega) _ (fun kc e0 =>
        ∀ k0 c0, kc = op M k0 c0 →
          IsChain M T k0 e0 eEnd → IsDelta0Table M S → ¬ M.mem (op M (op M c0 eEnd) (natCode M 0)) S)]
  · constructor
    · intro h; exact h (op M k c) e rfl k c rfl
    · intro h kc e0 h1 k0 c0 h2
      have ⟨rfl, rfl⟩ := op_inj M h1
      have ⟨rfl, rfl⟩ := op_inj M h2
      exact h
  · intro vs1 d1 kci e0i hd1 hkci he0i hpre1
    refine dEval_forOp M vs1 hkci _ (fun k0 c0 =>
      IsChain M T k0 (vs1 e0i) eEnd → IsDelta0Table M S → ¬ M.mem (op M (op M c0 eEnd) (natCode M 0)) S) ?_
    intro vs2 d2 k0i c0i hd2 hk0i hc0i hpre2
    rw [dEval_imp, dEval_imp, dEval_not,
        dEval_isChain M vs2 (by omega) hk0i (by omega) (by omega),
        dEval_isDelta0Table M vs2 (by omega),
        dEval_hasEntryNat M vs2 0 (by omega) hc0i (by omega),
        (hpre2 1 (by omega)).trans (hpre1 1 (by omega)),
        hpre2 e0i (by omega),
        (hpre2 2 (by omega)).trans (hpre1 2 (by omega)),
        (hpre2 3 (by omega)).trans (hpre1 3 (by omega))]
    simp

lemma dEval_satStepBody (M : ZFModel) (k c e T eEnd z' : M.Carrier) :
    evalDelta0 M.mem (consEnv z' (consEnv eEnd (consEnv T (fun _ => op M (op M k c) e)))) (dSatStepBody 4) ↔
      IsChain M T k e eEnd ∧ z' = op M c eEnd := by
  rw [stackEnv4]
  change dEval M.mem _ 4 dSatStepBody ↔ _
  rw [dSatStepBody, dEval_withOp M _ (by omega) _ (fun kc e0 =>
        ∃ k0 c0, kc = op M k0 c0 ∧ IsChain M T k0 e0 eEnd ∧ z' = op M c0 eEnd)]
  · constructor
    · rintro ⟨_, _, h1, _, _, h2, hr⟩
      have ⟨rfl, rfl⟩ := op_inj M h1
      have ⟨rfl, rfl⟩ := op_inj M h2
      exact hr
    · intro hr; exact ⟨op M k c, e, rfl, k, c, rfl, hr⟩
  · intro vs1 d1 kci e0i hd1 hkci he0i hpre1
    refine dEval_withOp M vs1 hkci _ (fun k0 c0 =>
      IsChain M T k0 (vs1 e0i) eEnd ∧ z' = op M c0 eEnd) ?_
    intro vs2 d2 k0i c0i hd2 hk0i hc0i hpre2
    rw [dEval_and,
        dEval_isChain M vs2 (by omega) hk0i (by omega) (by omega),
        dEval_isOp M vs2 (by omega) hc0i (by omega),
        (hpre2 1 (by omega)).trans (hpre1 1 (by omega)),
        hpre2 e0i (by omega),
        (hpre2 2 (by omega)).trans (hpre1 2 (by omega)),
        (hpre2 3 (by omega)).trans (hpre1 3 (by omega))]
    simp

lemma satPair_spec (M : ZFModel) (n : Nat) :
    (∀ (φ : SigmaForm (n + 1)) (e : M.Carrier) (env : Nat → M.Carrier),
      Represents M e env →
      (evalSigma M.mem (fun _ => op M (codeSigma M φ) e) (satS n) ↔ evalSigma M.mem env φ)) ∧
    (∀ (ψ : PiForm (n + 1)) (e : M.Carrier) (env : Nat → M.Carrier),
      Represents M e env →
      (evalPi M.mem (fun _ => op M (codePi M ψ) e) (satP n) ↔ evalPi M.mem env ψ)) := by
  induction n with
  | zero =>
    constructor
    · intro φ e env hrep
      rw [evalSigma_prefix M.mem φ env]
      cases hmat : matrixSigma φ with
      | base ψ =>
        rw [satS_zero, codeSigma, hmat, codePi]
        change (∃ T eEnd S, evalDelta0 M.mem (consEnv S (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numEx φ)) (codeDelta0 M ψ)) e)))) (dSatS0Body 4)) ↔ _
        simp only [dEval_satS0Body]
        constructor
        · rintro ⟨T, eEnd, S, hc, hS, hm⟩
          rcases chain_sound M hrep hc (numEx φ) eEnd hc.2.2.1 with ⟨env', he, hrep'⟩
          exact ⟨env', he, (delta0Table_sound M S hS ψ eEnd env' (natCode M 1) hrep' hm).mp rfl⟩
        · rintro ⟨env', he, hsat⟩
          rcases chain_complete M (numEx φ) hrep he with ⟨T, eEnd, hc, hrep', _⟩
          rcases delta0Table_complete M ψ eEnd env' hrep' with ⟨S, hS, b, _, hm, hiff⟩
          have hb1 : b = natCode M 1 := hiff.mpr hsat
          subst hb1
          exact ⟨T, eEnd, S, hc, hS, hm⟩
    · intro ψ e env hrep
      rw [evalPi_prefix M.mem ψ env]
      cases hmat : matrixPi ψ with
      | base φ =>
        rw [satP_zero, codePi, hmat, codeSigma]
        change (∀ T eEnd S, evalDelta0 M.mem (consEnv S (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numAll ψ)) (codeDelta0 M φ)) e)))) (dSatP0Body 4)) ↔ _
        simp only [dEval_satP0Body]
        constructor
        · intro h env' he
          rcases chain_complete M (numAll ψ) hrep he with ⟨T, eEnd, hc, hrep', _⟩
          rcases delta0Table_complete M φ eEnd env' hrep' with ⟨S, hS, b, hb01, hm, hiff⟩
          rcases hb01 with rfl | rfl
          · exact absurd hm (h T eEnd S hc hS)
          · exact hiff.mp rfl
        · intro h T eEnd S hc hS hm
          rcases chain_sound M hrep hc (numAll ψ) eEnd hc.2.2.1 with ⟨env', he, hrep'⟩
          have h01 := (delta0Table_sound M S hS φ eEnd env' (natCode M 0) hrep' hm).mpr (h env' he)
          exact absurd (natCode_inj M h01) (by decide)
  | succ n ih =>
    constructor
    · intro φ e env hrep
      rw [evalSigma_prefix M.mem φ env, satS_succ, codeSigma]
      change (∃ T eEnd z', evalPi M.mem (consEnv z' (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numEx φ)) (codePi M (matrixSigma φ))) e))))
        (piAndD0 (dSatStepBody 4) (renPi (fun _ => 0) (satP n)))) ↔ _
      simp only [evalPi_piAndD0 M.empty M.mem, dEval_satStepBody, evalPi_ren]
      constructor
      · rintro ⟨T, eEnd, z', ⟨hc, rfl⟩, hsat⟩
        rcases chain_sound M hrep hc (numEx φ) eEnd hc.2.2.1 with ⟨env', he, hrep'⟩
        have hcomp : consEnv (op M (codePi M (matrixSigma φ)) eEnd) (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numEx φ)) (codePi M (matrixSigma φ))) e))) ∘ (fun _ : Nat => 0) =
            (fun _ : Nat => op M (codePi M (matrixSigma φ)) eEnd) := rfl
        rw [hcomp] at hsat
        exact ⟨env', he, (ih.2 (matrixSigma φ) eEnd env' hrep').mp hsat⟩
      · rintro ⟨env', he, hsat⟩
        rcases chain_complete M (numEx φ) hrep he with ⟨T, eEnd, hc, hrep', _⟩
        refine ⟨T, eEnd, op M (codePi M (matrixSigma φ)) eEnd, ⟨hc, rfl⟩, ?_⟩
        have hcomp : consEnv (op M (codePi M (matrixSigma φ)) eEnd) (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numEx φ)) (codePi M (matrixSigma φ))) e))) ∘ (fun _ : Nat => 0) =
            (fun _ : Nat => op M (codePi M (matrixSigma φ)) eEnd) := rfl
        rw [hcomp]
        exact (ih.2 (matrixSigma φ) eEnd env' hrep').mpr hsat
    · intro ψ e env hrep
      rw [evalPi_prefix M.mem ψ env, satP_succ, codePi]
      change (∀ T eEnd z', evalSigma M.mem (consEnv z' (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numAll ψ)) (codeSigma M (matrixPi ψ))) e))))
        (sigmaImpD0 (dSatStepBody 4) (renSigma (fun _ => 0) (satS n)))) ↔ _
      simp only [evalSigma_sigmaImpD0 M.empty M.mem, dEval_satStepBody, evalSigma_ren]
      constructor
      · intro h env' he
        rcases chain_complete M (numAll ψ) hrep he with ⟨T, eEnd, hc, hrep', _⟩
        have h1 := h T eEnd (op M (codeSigma M (matrixPi ψ)) eEnd) ⟨hc, rfl⟩
        have hcomp : consEnv (op M (codeSigma M (matrixPi ψ)) eEnd) (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numAll ψ)) (codeSigma M (matrixPi ψ))) e))) ∘ (fun _ : Nat => 0) =
            (fun _ : Nat => op M (codeSigma M (matrixPi ψ)) eEnd) := rfl
        rw [hcomp] at h1
        exact (ih.1 (matrixPi ψ) eEnd env' hrep').mp h1
      · intro h T eEnd z' ⟨hc, hz'⟩
        subst hz'
        rcases chain_sound M hrep hc (numAll ψ) eEnd hc.2.2.1 with ⟨env', he, hrep'⟩
        have hcomp : consEnv (op M (codeSigma M (matrixPi ψ)) eEnd) (consEnv eEnd (consEnv T (fun _ => op M (op M (natCode M (numAll ψ)) (codeSigma M (matrixPi ψ))) e))) ∘ (fun _ : Nat => 0) =
            (fun _ : Nat => op M (codeSigma M (matrixPi ψ)) eEnd) := rfl
        rw [hcomp]
        exact (ih.1 (matrixPi ψ) eEnd env' hrep').mpr (h env' he)

lemma satS_spec (M : ZFModel) (n : Nat) (φ : SigmaForm (n + 1)) (e : M.Carrier) (env : Nat → M.Carrier)
    (hrep : Represents M e env) :
    evalSigma M.mem (fun _ => op M (codeSigma M φ) e) (satS n) ↔ evalSigma M.mem env φ :=
  (satPair_spec M n).1 φ e env hrep

lemma satP_spec (M : ZFModel) (n : Nat) (ψ : PiForm (n + 1)) (e : M.Carrier) (env : Nat → M.Carrier)
    (hrep : Represents M e env) :
    evalPi M.mem (fun _ => op M (codePi M ψ) e) (satP n) ↔ evalPi M.mem env ψ :=
  (satPair_spec M n).2 ψ e env hrep

/-! ## Section 8: Completeness, Hierarchy, Obstructions, and Main Theorem -/

lemma delta0_reduces_pair (M : ZFModel) (c p : M.Carrier) (A B : M.Carrier → Prop)
    (h : ∀ x : M.Carrier, A x ↔ B (op M c (pairEnv M x p))) :
    Delta0ManyOneReduces M A B := by
  let f : M.Carrier → M.Carrier := fun x => op M c (pairEnv M x p)
  let q := op M c p
  let G : Delta0Form :=
    dWithOp 0 (fun c0 p0 => dWithOp 2 (fun c1 pe => dAnd (dEq c1 c0) (dIsPairEnv pe 1 p0))) 3
  refine ⟨f, G, q, ?_, h⟩
  intro x y
  have hst : consEnv y (consEnv x (fun _ => q)) =
      stackEnv (fun i => if i = 0 then q else if i = 1 then x else y) 3 := by
    funext k; cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => simp [consEnv, stackEnv]
  rw [hst]
  change dEval M.mem _ 3
    (dWithOp 0 (fun c0 p0 => dWithOp 2 (fun c1 pe => dAnd (dEq c1 c0) (dIsPairEnv pe 1 p0)))) ↔ _
  rw [dEval_withOp M _ (by omega) _ (fun c0 p0 => y = op M c0 (pairEnv M x p0))]
  · constructor
    · rintro ⟨c0, p0, hq, hy⟩; have ⟨rfl, rfl⟩ := op_inj M hq; exact hy
    · intro hy; exact ⟨c, p, rfl, hy⟩
  · intro vs1 d1 c0i p0i hd1 hc0i hp0i hpre1
    rw [dEval_withOp M vs1 (by omega) _ (fun c1 pe => c1 = vs1 c0i ∧ pe = pairEnv M x (vs1 p0i)),
        hpre1 2 (by omega)]
    · constructor
      · rintro ⟨_, _, hy, rfl, rfl⟩; exact hy
      · intro hy; exact ⟨vs1 c0i, pairEnv M x (vs1 p0i), hy, rfl, rfl⟩
    · intro vs2 d2 c1i pei hd2 hc1i hpei hpre2
      rw [dEval_and, dEval_eq M.mem vs2 hc1i (by omega),
          dEval_isPairEnv M vs2 hpei (by omega) (by omega),
          hpre2 c0i (by omega),
          (hpre2 1 (by omega)).trans (hpre1 1 (by omega)),
          hpre2 p0i (by omega)]
      simp

lemma piDef_of_reduces (M : ZFModel) {m : Nat} {A B : M.Carrier → Prop}
    (hred : Delta0ManyOneReduces M A B) (hB : IsPiDef M (m + 1) B) : IsPiDef M (m + 1) A := by
  rcases hred with ⟨f, G, q, hG, hAB⟩
  rcases hB with ⟨ψ, p, hψ⟩
  let r := op M q p
  let σG : Nat → Nat := fun k => match k with | 0 => 2 | 1 => 3 | _ => 1
  let σψ : Nat → Nat := fun k => match k with | 0 => 2 | _ => 0
  refine ⟨.all (.all (.all (piImpD0 (.imp (.imp (dIsOp 0 3 4 5) (.imp (renDelta0 σG G) .bot)) .bot) (renPi σψ ψ)))), r, ?_⟩
  intro x
  rw [hAB x]
  simp only [evalPi, evalPi_piImpD0 M.empty M.mem, evalPi_ren, evalDelta0]
  have hst : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) =
        stackEnv (fun i => if i = 0 then r else if i = 1 then x else if i = 2 then y else if i = 3 then q0 else p0) 5 := by
    intro y q0 p0; funext k
    cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => simp [consEnv, stackEnv]
  have hG_comp : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) ∘ σG =
        consEnv y (consEnv x (fun _ => q0)) := by
    intro y q0 p0; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
  have hψ_comp : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) ∘ σψ =
        consEnv y (fun _ => p0) := by
    intro y q0 p0; funext k; cases k <;> rfl
  constructor
  · intro hBfx y q0 p0 hcond
    have hpair : r = op M q0 p0 := by
      have h1 : evalDelta0 M.mem (consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r))))) (dIsOp 0 3 4 5) :=
        Classical.byContradiction fun hn => hcond fun h' => absurd h' hn
      rw [hst] at h1
      exact (dEval_isOp M _ (by omega) (by omega) (by omega)).mp h1
    have hGy : evalDelta0 M.mem (consEnv y (consEnv x (fun _ => q0))) G := by
      rw [← hG_comp y q0 p0, ← evalDelta0_ren]
      exact Classical.byContradiction fun hn => hcond fun _ h' => absurd h' hn
    have ⟨rfl, rfl⟩ := op_inj M hpair
    have hyeq : y = f x := (hG x y).mp hGy
    rw [hψ_comp y q p, hyeq]
    exact (hψ (f x)).mp hBfx
  · intro hall
    have h := hall (f x) q p (fun hnot => hnot
      (by rw [hst]; exact (dEval_isOp M _ (by omega) (by omega) (by omega)).mpr rfl)
      (by rw [evalDelta0_ren, hG_comp]; exact (hG x (f x)).mpr rfl))
    rw [hψ_comp] at h
    exact (hψ (f x)).mpr h

lemma sigmaDef_of_reduces_succ (M : ZFModel) {n : Nat} {A B : M.Carrier → Prop}
    (hred : Delta0ManyOneReduces M A B) (hB : IsSigmaDef M (n + 1) B) : IsSigmaDef M (n + 1) A := by
  rcases hred with ⟨f, G, q, hG, hAB⟩
  rcases hB with ⟨φ, p, hφ⟩
  let r := op M q p
  let σG : Nat → Nat := fun k => match k with | 0 => 2 | 1 => 3 | _ => 1
  let σφ : Nat → Nat := fun k => match k with | 0 => 2 | _ => 0
  let dHead : Delta0Form := .imp (.imp (dIsOp 0 3 4 5) (.imp (renDelta0 σG G) .bot)) .bot
  refine ⟨.ex (.ex (.ex (sigmaAndD0 dHead (renSigma σφ φ)))), r, ?_⟩
  intro x
  rw [hAB x]
  simp only [evalSigma, evalSigma_sigmaAndD0 M.empty M.mem, evalSigma_ren]
  have hst : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) =
        stackEnv (fun i => if i = 0 then r else if i = 1 then x else if i = 2 then y else if i = 3 then q0 else p0) 5 := by
    intro y q0 p0; funext k
    cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => simp [consEnv, stackEnv]
  have hG_comp : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) ∘ σG =
        consEnv y (consEnv x (fun _ => q0)) := by
    intro y q0 p0; funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
  have hφ_comp : ∀ y q0 p0 : M.Carrier,
      consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r)))) ∘ σφ =
        consEnv y (fun _ => p0) := by
    intro y q0 p0; funext k; cases k <;> rfl
  constructor
  · intro hBfx
    refine ⟨f x, q, p, fun hnot => hnot
      (by rw [hst]; exact (dEval_isOp M _ (by omega) (by omega) (by omega)).mpr rfl)
      (by rw [evalDelta0_ren, hG_comp]; exact (hG x (f x)).mpr rfl), ?_⟩
    rw [hφ_comp]
    exact (hφ (f x)).mp hBfx
  · rintro ⟨y, q0, p0, hcond, hsat⟩
    have hpair : r = op M q0 p0 := by
      have h1 : evalDelta0 M.mem (consEnv p0 (consEnv q0 (consEnv y (consEnv x (fun _ => r))))) (dIsOp 0 3 4 5) :=
        Classical.byContradiction fun hn => hcond fun h' => absurd h' hn
      rw [hst] at h1
      exact (dEval_isOp M _ (by omega) (by omega) (by omega)).mp h1
    have hGy : evalDelta0 M.mem (consEnv y (consEnv x (fun _ => q0))) G := by
      rw [← hG_comp y q0 p0, ← evalDelta0_ren]
      exact Classical.byContradiction fun hn => hcond fun _ h' => absurd h' hn
    have ⟨rfl, rfl⟩ := op_inj M hpair
    have hyeq : y = f x := (hG x y).mp hGy
    rw [hφ_comp y q p, hyeq] at hsat
    exact (hφ (f x)).mpr hsat

lemma not_isPiDef_satS (M : ZFModel) (n : Nat) :
    ¬ IsPiDef M (n + 1) (fun z => evalSigma M.mem (fun _ => z) (satS n)) := by
  rintro ⟨θ, p, hθ⟩
  let dDiag : D0 :=
    dWithOp 1 (fun c q => dWithOp 2 (fun c' pe => dAnd (dEq c' c) (dIsPairEnv pe 1 q)))
  let D : M.Carrier → Prop := fun z =>
    ∃ w, (∃ c q, z = op M c q ∧ w = op M c (pairEnv M z q)) ∧
      evalSigma M.mem (consEnv w (fun _ => p)) (negPi θ)
  have hD_def : IsSigmaDef M (n + 1) D := by
    refine ⟨.ex (sigmaAndD0 (dDiag 3) (renSigma (fun k => match k with | 0 => 0 | _ => k + 1) (negPi θ))), p, ?_⟩
    intro z
    simp only [D, evalSigma, evalSigma_sigmaAndD0 M.empty M.mem, evalSigma_ren]
    refine exists_congr fun w => and_congr ?_ ?_
    · have hst : consEnv w (consEnv z (fun _ => p)) =
          stackEnv (fun i => if i = 0 then p else if i = 1 then z else w) 3 := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => simp [consEnv, stackEnv]
      rw [hst]
      change _ ↔ dEval M.mem _ 3 (dWithOp 1 (fun c q => dWithOp 2 (fun c' pe => dAnd (dEq c' c) (dIsPairEnv pe 1 q))))
      rw [dEval_withOp M _ (by omega) _ (fun c q => w = op M c (pairEnv M z q))]
      · rfl
      · intro vs1 d1 ci qi hd1 hci hqi hpre1
        rw [dEval_withOp M vs1 (by omega) _ (fun c' pe => c' = vs1 ci ∧ pe = pairEnv M z (vs1 qi)),
            hpre1 2 (by omega)]
        · constructor
          · rintro ⟨_, _, hw, rfl, rfl⟩; exact hw
          · intro hw; exact ⟨vs1 ci, pairEnv M z (vs1 qi), hw, rfl, rfl⟩
        · intro vs2 d2 c'i pei hd2 hc'i hpei hpre2
          rw [dEval_and, dEval_eq M.mem vs2 hc'i (by omega),
              dEval_isPairEnv M vs2 hpei (by omega) (by omega),
              hpre2 ci (by omega), (hpre2 1 (by omega)).trans (hpre1 1 (by omega)), hpre2 qi (by omega)]
          simp
    · have hcomp : consEnv w (consEnv z (fun _ => p)) ∘ (fun k => match k with | 0 => 0 | _ => k + 1) =
          consEnv w (fun _ => p) := by
        funext k; cases k <;> rfl
      rw [hcomp]
  rcases hD_def with ⟨φ, q, hφ⟩
  let z0 := op M (codeSigma M φ) q
  have h1 : D z0 ↔ evalSigma M.mem (consEnv z0 (fun _ => q)) φ := hφ z0
  have h2 : evalSigma M.mem (fun _ => op M (codeSigma M φ) (pairEnv M z0 q)) (satS n) ↔
      evalSigma M.mem (consEnv z0 (fun _ => q)) φ :=
    satS_spec M n φ (pairEnv M z0 q) (consEnv z0 (fun _ => q)) (represents_pairEnv M z0 q)
  have h3 : D z0 ↔ ¬ evalSigma M.mem (fun _ => op M (codeSigma M φ) (pairEnv M z0 q)) (satS n) := by
    simp only [D, evalSigma_negPi]
    constructor
    · rintro ⟨w, ⟨c, q', hz, hw⟩, hnθ⟩
      have ⟨rfl, rfl⟩ := op_inj M hz
      subst hw
      intro hs
      exact hnθ ((hθ _).mp hs)
    · intro hns
      exact ⟨op M (codeSigma M φ) (pairEnv M z0 q), ⟨codeSigma M φ, q, rfl, rfl⟩,
             fun hp => hns ((hθ _).mpr hp)⟩
  by_cases hd : D z0
  · exact (h3.mp hd) (h2.mpr (h1.mp hd))
  · exact hd (h3.mpr fun hs => hd (h1.mpr (h2.mp hs)))

lemma not_isSigmaDef_satP (M : ZFModel) (n : Nat) :
    ¬ IsSigmaDef M (n + 1) (fun z => evalPi M.mem (fun _ => z) (satP n)) := by
  rintro ⟨φ, p, hφ⟩
  let dDiag : D0 :=
    dWithOp 1 (fun c q => dWithOp 2 (fun c' pe => dAnd (dEq c' c) (dIsPairEnv pe 1 q)))
  let D : M.Carrier → Prop := fun z =>
    ∀ w, (∃ c q, z = op M c q ∧ w = op M c (pairEnv M z q)) →
      evalPi M.mem (consEnv w (fun _ => p)) (negSigma φ)
  have hD_def : IsPiDef M (n + 1) D := by
    refine ⟨.all (piImpD0 (dDiag 3) (renPi (fun k => match k with | 0 => 0 | _ => k + 1) (negSigma φ))), p, ?_⟩
    intro z
    simp only [D, evalPi, evalPi_piImpD0 M.empty M.mem, evalPi_ren]
    refine forall_congr' fun w => imp_congr ?_ ?_
    · have hst : consEnv w (consEnv z (fun _ => p)) =
          stackEnv (fun i => if i = 0 then p else if i = 1 then z else w) 3 := by
        funext k; cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => simp [consEnv, stackEnv]
      rw [hst]
      change _ ↔ dEval M.mem _ 3 (dWithOp 1 (fun c q => dWithOp 2 (fun c' pe => dAnd (dEq c' c) (dIsPairEnv pe 1 q))))
      rw [dEval_withOp M _ (by omega) _ (fun c q => w = op M c (pairEnv M z q))]
      · rfl
      · intro vs1 d1 ci qi hd1 hci hqi hpre1
        rw [dEval_withOp M vs1 (by omega) _ (fun c' pe => c' = vs1 ci ∧ pe = pairEnv M z (vs1 qi)),
            hpre1 2 (by omega)]
        · constructor
          · rintro ⟨_, _, hw, rfl, rfl⟩; exact hw
          · intro hw; exact ⟨vs1 ci, pairEnv M z (vs1 qi), hw, rfl, rfl⟩
        · intro vs2 d2 c'i pei hd2 hc'i hpei hpre2
          rw [dEval_and, dEval_eq M.mem vs2 hc'i (by omega),
              dEval_isPairEnv M vs2 hpei (by omega) (by omega),
              hpre2 ci (by omega), (hpre2 1 (by omega)).trans (hpre1 1 (by omega)), hpre2 qi (by omega)]
          simp
    · have hcomp : consEnv w (consEnv z (fun _ => p)) ∘ (fun k => match k with | 0 => 0 | _ => k + 1) =
          consEnv w (fun _ => p) := by
        funext k; cases k <;> rfl
      rw [hcomp]
  rcases hD_def with ⟨ψ, q, hψ⟩
  let z0 := op M (codePi M ψ) q
  have h1 : D z0 ↔ evalPi M.mem (consEnv z0 (fun _ => q)) ψ := hψ z0
  have h2 : evalPi M.mem (fun _ => op M (codePi M ψ) (pairEnv M z0 q)) (satP n) ↔
      evalPi M.mem (consEnv z0 (fun _ => q)) ψ :=
    satP_spec M n ψ (pairEnv M z0 q) (consEnv z0 (fun _ => q)) (represents_pairEnv M z0 q)
  have h3 : D z0 ↔ ¬ evalPi M.mem (fun _ => op M (codePi M ψ) (pairEnv M z0 q)) (satP n) := by
    simp only [D, evalPi_negSigma]
    constructor
    · intro hd hp
      exact hd (op M (codePi M ψ) (pairEnv M z0 q)) ⟨codePi M ψ, q, rfl, rfl⟩ ((hφ _).mp hp)
    · intro hnp w ⟨c, q', hz, hw⟩ hs
      have ⟨rfl, rfl⟩ := op_inj M hz
      subst hw
      exact hnp ((hφ _).mpr hs)
  by_cases hd : D z0
  · exact (h3.mp hd) (h2.mpr (h1.mp hd))
  · exact hd (h3.mpr fun hs => hd (h1.mpr (h2.mp hs)))

lemma satS_complete (M : ZFModel) (n : Nat) :
    IsSigmaComplete M (n + 1) (fun z => evalSigma M.mem (fun _ => z) (satS n)) := by
  refine ⟨⟨renSigma (fun _ => 0) (satS n), M.empty, fun z => ?_⟩, fun A hA => ?_⟩
  · rw [evalSigma_ren]; rfl
  · rcases hA with ⟨φ, p, hφ⟩
    exact delta0_reduces_pair M (codeSigma M φ) p A _ fun x =>
      (hφ x).trans (satS_spec M n φ (pairEnv M x p) (consEnv x (fun _ => p))
        (represents_pairEnv M x p)).symm

lemma satP_complete (M : ZFModel) (n : Nat) :
    IsPiComplete M (n + 1) (fun z => evalPi M.mem (fun _ => z) (satP n)) := by
  refine ⟨⟨renPi (fun _ => 0) (satP n), M.empty, fun z => ?_⟩, fun A hA => ?_⟩
  · rw [evalPi_ren]; rfl
  · rcases hA with ⟨ψ, p, hψ⟩
    exact delta0_reduces_pair M (codePi M ψ) p A _ fun x =>
      (hψ x).trans (satP_spec M n ψ (pairEnv M x p) (consEnv x (fun _ => p))
        (represents_pairEnv M x p)).symm

mutual
  def liftSigma : ∀ {n : Nat}, SigmaForm n → SigmaForm (n + 1)
    | 0, .base φ => .ofPi (.base φ)
    | _ + 1, .ofPi ψ => .ofPi (liftPi ψ)
    | _ + 1, .ex φ => .ex (liftSigma φ)

  def liftPi : ∀ {n : Nat}, PiForm n → PiForm (n + 1)
    | 0, .base φ => .ofSigma (.base φ)
    | _ + 1, .ofSigma φ => .ofSigma (liftSigma φ)
    | _ + 1, .all ψ => .all (liftPi ψ)
end

mutual
  lemma evalSigma_liftSigma {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (φ : SigmaForm n),
        evalSigma mem env (liftSigma φ) ↔ evalSigma mem env φ
    | 0, _, .base _ => Iff.rfl
    | _ + 1, env, .ofPi ψ => evalPi_liftPi mem env ψ
    | _ + 1, env, .ex φ => exists_congr fun x => evalSigma_liftSigma mem (consEnv x env) φ

  lemma evalPi_liftPi {M : Type} (mem : M → M → Prop) :
      ∀ {n : Nat} (env : Nat → M) (ψ : PiForm n),
        evalPi mem env (liftPi ψ) ↔ evalPi mem env ψ
    | 0, _, .base _ => Iff.rfl
    | _ + 1, env, .ofSigma φ => evalSigma_liftSigma mem env φ
    | _ + 1, env, .all ψ => forall_congr' fun x => evalPi_liftPi mem (consEnv x env) ψ
end

lemma isSigmaDef_mono (M : ZFModel) {n : Nat} {A : M.Carrier → Prop}
    (h : IsSigmaDef M n A) : IsSigmaDef M (n + 1) A := by
  rcases h with ⟨φ, p, hφ⟩
  exact ⟨liftSigma φ, p, fun x => (hφ x).trans (evalSigma_liftSigma M.mem _ φ).symm⟩

lemma isPiDef_to_sigma_succ (M : ZFModel) {n : Nat} {A : M.Carrier → Prop}
    (h : IsPiDef M n A) : IsSigmaDef M (n + 1) A := by
  rcases h with ⟨ψ, p, hψ⟩
  exact ⟨.ofPi ψ, p, hψ⟩

lemma isSigmaDef_to_pi_succ (M : ZFModel) {n : Nat} {A : M.Carrier → Prop}
    (h : IsSigmaDef M n A) : IsPiDef M (n + 1) A := by
  rcases h with ⟨φ, p, hφ⟩
  exact ⟨.ofSigma φ, p, hφ⟩

lemma isPiDef_mono (M : ZFModel) {n : Nat} {A : M.Carrier → Prop}
    (h : IsPiDef M n A) : IsPiDef M (n + 1) A := by
  rcases h with ⟨ψ, p, hψ⟩
  exact ⟨liftPi ψ, p, fun x => (hψ x).trans (evalPi_liftPi M.mem _ ψ).symm⟩

end OMA.P_mo_403024

theorem OMA.solution : type_of% @OMA.S_mo_403024.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Uniform model-independent Σ_{n+1}- and Π_{n+1}-complete truth predicates
    intro n
    refine ⟨OMA.P_mo_403024.satS n, OMA.P_mo_403024.satP n, fun M => ?_⟩
    refine ⟨fun φ x p => OMA.P_mo_403024.satS_spec M n φ (pairEnv M x p) (consEnv x (fun _ => p))
              (OMA.P_mo_403024.represents_pairEnv M x p),
            OMA.P_mo_403024.satS_complete M n,
            fun ψ x p => OMA.P_mo_403024.satP_spec M n ψ (pairEnv M x p) (consEnv x (fun _ => p))
              (OMA.P_mo_403024.represents_pairEnv M x p),
            OMA.P_mo_403024.satP_complete M n⟩
  · -- (2) Δ₀-truth is uniformly Δ₁
    exact ⟨OMA.P_mo_403024.sat0S, OMA.P_mo_403024.sat0P, fun M φ x p =>
      ⟨OMA.P_mo_403024.sat0S_spec M φ (pairEnv M x p) (consEnv x (fun _ => p))
          (OMA.P_mo_403024.represents_pairEnv M x p),
       OMA.P_mo_403024.sat0P_spec M φ (pairEnv M x p) (consEnv x (fun _ => p))
          (OMA.P_mo_403024.represents_pairEnv M x p)⟩⟩
  · -- (3) Strict Lévy hierarchy and non-collapse
    intro M n
    refine ⟨?_, ?_, fun _ => OMA.P_mo_403024.isSigmaDef_mono M, fun _ => OMA.P_mo_403024.isPiDef_to_sigma_succ M, ?_⟩
    · intro U hUc hUp
      have hsat_pi : IsPiDef M (n + 1) (fun z => evalSigma M.mem (fun _ => z) (OMA.P_mo_403024.satS n)) :=
        OMA.P_mo_403024.piDef_of_reduces M (hUc.2 _ (OMA.P_mo_403024.satS_complete M n).1) hUp
      exact OMA.P_mo_403024.not_isPiDef_satS M n hsat_pi
    · intro U hUc hUs
      have hsat_si : IsSigmaDef M (n + 1) (fun z => evalPi M.mem (fun _ => z) (OMA.P_mo_403024.satP n)) :=
        OMA.P_mo_403024.sigmaDef_of_reduces_succ M (hUc.2 _ (OMA.P_mo_403024.satP_complete M n).1) hUs
      exact OMA.P_mo_403024.not_isSigmaDef_satP M n hsat_si
    · exact ⟨fun z => evalSigma M.mem (fun _ => z) (OMA.P_mo_403024.satS n),
             (OMA.P_mo_403024.satS_complete M n).1,
             OMA.P_mo_403024.not_isPiDef_satS M n⟩
  · -- (4) No Δ₀-universal class at level 0
    intro M U ⟨⟨φ, p, hφ⟩, huniv⟩
    let A : M.Carrier → Prop := fun x => ¬ U x x
    have hA : IsDelta0Def M A := by
      refine ⟨.imp (OMA.P_mo_403024.renDelta0 (fun k => match k with | 0 => 0 | 1 => 0 | _ => 1) φ) .bot, p, fun x => ?_⟩
      simp only [A, evalDelta0, OMA.P_mo_403024.evalDelta0_ren, hφ]
      have hc : consEnv x (fun _ => p) ∘ (fun k => match k with | 0 => 0 | 1 => 0 | _ => 1) =
          consEnv x (consEnv x (fun _ => p)) := by
        funext k; cases k with | zero => rfl | succ k => cases k <;> rfl
      rw [hc]
    rcases huniv A hA with ⟨c, hc⟩
    have hcc : ¬ U c c ↔ U c c := hc c
    by_cases h : U c c
    · exact (hcc.mpr h) h
    · exact h (hcc.mp h)
  · -- (5) Tarski–Lévy / non-standard ω obstruction
    intro M U hhard m
    constructor
    · intro hms
      have hmp : IsPiDef M (m + 1) U := OMA.P_mo_403024.isSigmaDef_to_pi_succ M hms
      have hred := hhard m _ (OMA.P_mo_403024.satS_complete M m).1
      exact OMA.P_mo_403024.not_isPiDef_satS M m (OMA.P_mo_403024.piDef_of_reduces M hred hmp)
    · intro hmp
      have hmp1 : IsPiDef M (m + 1) U := OMA.P_mo_403024.isPiDef_mono M hmp
      have hred := hhard m _ (OMA.P_mo_403024.satS_complete M m).1
      exact OMA.P_mo_403024.not_isPiDef_satS M m (OMA.P_mo_403024.piDef_of_reduces M hred hmp1)

