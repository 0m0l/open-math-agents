import OMAReductions.R_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac_R1
import Mathlib

namespace HartogsH2

open OMA.S_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac

/-! ## Part 1: Renaming algebra, semantics, and Henkin completeness for `Derives` -/

private lemma liftRen_id {n : ℕ} : Formula.liftRen (id : Fin n → Fin n) = id := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · simp [Formula.liftRen]
  · intro i; simp [Formula.liftRen]

private lemma liftRen_comp {n m k : ℕ} (r : Fin m → Fin k) (s : Fin n → Fin m) :
    Formula.liftRen (r ∘ s) = Formula.liftRen r ∘ Formula.liftRen s := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · simp [Formula.liftRen]
  · intro i; simp [Formula.liftRen]

private lemma rename_id {n : ℕ} (φ : Formula n) : Formula.rename id φ = φ := by
  induction φ with
  | bot => rfl
  | mem x y => rfl
  | equal x y => rfl
  | imp p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | conj p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | disj p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | all p ih => simp [Formula.rename, liftRen_id, ih]
  | ex p ih => simp [Formula.rename, liftRen_id, ih]

private lemma rename_comp {n m k : ℕ} (r : Fin m → Fin k) (s : Fin n → Fin m) (φ : Formula n) :
    Formula.rename r (Formula.rename s φ) = Formula.rename (r ∘ s) φ := by
  induction φ generalizing m k with
  | bot => rfl
  | mem x y => rfl
  | equal x y => rfl
  | imp p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | conj p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | disj p q ihp ihq => simp [Formula.rename, ihp, ihq]
  | all p ih => simp [Formula.rename, liftRen_comp, ih]
  | ex p ih => simp [Formula.rename, liftRen_comp, ih]

private lemma lastCases_comp_liftRen {α : Sort*} {n m : ℕ} (a : α) (ρ : Fin m → α)
    (r : Fin n → Fin m) :
    Fin.lastCases a ρ ∘ Formula.liftRen r = Fin.lastCases a (ρ ∘ r) := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · simp [Formula.liftRen]
  · intro i; simp [Formula.liftRen]

/-- Tarski satisfaction of a `Formula n` in a structure `(M, E)`. -/
def Eval (M : Type) (E : M → M → Prop) : {n : ℕ} → (Fin n → M) → Formula n → Prop
  | _, _, .bot => False
  | _, ρ, .mem x y => E (ρ x) (ρ y)
  | _, ρ, .equal x y => ρ x = ρ y
  | _, ρ, .imp p q => Eval M E ρ p → Eval M E ρ q
  | _, ρ, .conj p q => Eval M E ρ p ∧ Eval M E ρ q
  | _, ρ, .disj p q => Eval M E ρ p ∨ Eval M E ρ q
  | _, ρ, .all p => ∀ a : M, Eval M E (Fin.lastCases a ρ) p
  | _, ρ, .ex p => ∃ a : M, Eval M E (Fin.lastCases a ρ) p

private lemma eval_rename {M : Type} {E : M → M → Prop} {n m : ℕ}
    (r : Fin n → Fin m) (ρ : Fin m → M) (φ : Formula n) :
    Eval M E ρ (Formula.rename r φ) ↔ Eval M E (ρ ∘ r) φ := by
  induction φ generalizing m with
  | bot => rfl
  | mem x y => rfl
  | equal x y => rfl
  | imp p q ihp ihq => simp [Eval, Formula.rename, ihp, ihq]
  | conj p q ihp ihq => simp [Eval, Formula.rename, ihp, ihq]
  | disj p q ihp ihq => simp [Eval, Formula.rename, ihp, ihq]
  | all p ih =>
    simp only [Eval, Formula.rename]
    constructor <;> intro h a
    · have h' := (ih _ _).mp (h a)
      rwa [lastCases_comp_liftRen] at h'
    · apply (ih _ _).mpr
      rw [lastCases_comp_liftRen]
      exact h a
  | ex p ih =>
    simp only [Eval, Formula.rename]
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
    · have h' := (ih _ _).mp ha
      rwa [lastCases_comp_liftRen] at h'
    · apply (ih _ _).mpr
      rw [lastCases_comp_liftRen]
      exact ha

private lemma eval_close {M : Type} {E : M → M → Prop} :
    ∀ {n : ℕ} (φ : Formula n),
      Eval M E Fin.elim0 (Formula.close φ) ↔ ∀ ρ : Fin n → M, Eval M E ρ φ
  | 0, φ => by
    simp only [Formula.close]
    constructor
    · intro h ρ; rwa [Subsingleton.elim ρ Fin.elim0]
    · intro h; exact h Fin.elim0
  | n + 1, φ => by
    rw [Formula.close, eval_close (.all φ)]
    simp only [Eval]
    constructor
    · intro h ρ
      have hρ : Fin.lastCases (ρ (Fin.last n)) (ρ ∘ Fin.castSucc) = ρ := by
        funext x
        refine Fin.lastCases ?_ ?_ x
        · simp
        · intro i; simp
      rw [← hρ]
      exact h (ρ ∘ Fin.castSucc) (ρ (Fin.last n))
    · intro h ρ a
      exact h (Fin.lastCases a ρ)

private def codeFormula : {n : ℕ} → Formula n → ℕ
  | _, .bot => 0
  | _, .mem x y => Nat.pair 0 (Nat.pair x.val y.val) + 1
  | _, .equal x y => Nat.pair 1 (Nat.pair x.val y.val) + 1
  | _, .imp p q => Nat.pair 2 (Nat.pair (codeFormula p) (codeFormula q)) + 1
  | _, .conj p q => Nat.pair 3 (Nat.pair (codeFormula p) (codeFormula q)) + 1
  | _, .disj p q => Nat.pair 4 (Nat.pair (codeFormula p) (codeFormula q)) + 1
  | _, .all p => Nat.pair 5 (codeFormula p) + 1
  | _, .ex p => Nat.pair 6 (codeFormula p) + 1

private lemma codeFormula_injective {n : ℕ} : Function.Injective (@codeFormula n) := by
  intro φ
  induction φ with
  | bot =>
    intro ψ h; cases ψ <;> simp [codeFormula] at h; rfl
  | mem x y =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  | equal x y =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  | imp p q ihp ihq =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [ihp h.1, ihq h.2]
  | conj p q ihp ihq =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [ihp h.1, ihq h.2]
  | disj p q ihp ihq =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [ihp h.1, ihq h.2]
  | all p ih =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [ih h]
  | ex p ih =>
    intro ψ h; cases ψ <;> simp [codeFormula, Nat.pair_eq_pair] at h
    rw [ih h]

private lemma countable_sigma_formula : Countable (Σ n : ℕ, Formula n) := by
  refine Function.Injective.countable
    (f := fun p : Σ n : ℕ, Formula n => Nat.pair p.1 (codeFormula p.2)) ?_
  intro a b h
  have h' := Nat.pair_eq_pair.mp h
  rcases a with ⟨n, φ⟩
  rcases b with ⟨m, ψ⟩
  simp only at h'
  rcases h' with ⟨rfl, hcode⟩
  exact congrArg (Sigma.mk n) (codeFormula_injective hcode)

private abbrev liftF {n m : ℕ} (h : n ≤ m) (φ : Formula n) : Formula m :=
  Formula.rename (Fin.castLE h) φ

private lemma liftF_liftF {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) (φ : Formula n) :
    liftF h2 (liftF h1 φ) = liftF (h1.trans h2) φ := by
  simp only [liftF, rename_comp]; rfl

private lemma liftF_refl {n : ℕ} (φ : Formula n) : liftF le_rfl φ = φ := by
  have h : Fin.castLE (le_refl n) = id := by funext x; exact Fin.ext rfl
  simp only [liftF, h, rename_id]

private lemma liftF_succ {n : ℕ} (φ : Formula n) : liftF (Nat.le_succ n) φ = φ.raise := by
  have h : Fin.castLE (Nat.le_succ n) = Fin.castSucc := by funext x; exact Fin.ext rfl
  simp only [liftF, Formula.raise, h]

private lemma derives_neg_all_to_ex_neg {n : ℕ} {Γ : Set (Formula n)} {φ : Formula (n + 1)}
    (h : Derives Γ (Formula.all φ).neg) : Derives Γ (Formula.ex φ.neg) := by
  apply Derives.classical
  have hAll : Derives (insert (Formula.ex φ.neg).neg Γ) (Formula.all φ) := by
    apply Derives.allI
    apply Derives.classical
    have hEx : Derives (insert φ.neg (Formula.raise '' insert (Formula.ex φ.neg).neg Γ))
        (Formula.ex φ.neg).raise := by
      have hInst : (Formula.rename (Formula.liftRen Fin.castSucc) φ.neg).instantiate (Fin.last n) = φ.neg := by
        simp only [Formula.instantiate, rename_comp]
        have hr : Fin.lastCases (Fin.last n) id ∘ Formula.liftRen (Fin.castSucc : Fin n → Fin (n + 1)) = id := by
          funext x
          refine Fin.lastCases ?_ ?_ x
          · simp [Formula.liftRen]
          · intro i; simp [Formula.liftRen]
        rw [hr, rename_id]
      change Derives _ (Formula.ex (Formula.rename (Formula.liftRen Fin.castSucc) φ.neg))
      apply Derives.exI (Fin.last n)
      rw [hInst]
      exact Derives.hyp (Set.mem_insert _ _)
    have hNegEx : Derives (insert φ.neg (Formula.raise '' insert (Formula.ex φ.neg).neg Γ))
        (Formula.ex φ.neg).raise.neg := by
      apply Derives.hyp
      right
      exact ⟨(Formula.ex φ.neg).neg, Set.mem_insert _ _, rfl⟩
    exact Derives.impE hNegEx hEx
  exact Derives.impE (Derives.weaken (Set.subset_insert _ _) h) hAll

private lemma consistent_lift {n m : ℕ} (hn : 0 < n) (h : n ≤ m) {Γ : Set (Formula n)}
    (hc : ¬ Derives Γ .bot) : ¬ Derives (liftF h '' Γ) .bot := by
  intro hd
  let ret : Fin m → Fin n := fun i => if hi : i.val < n then ⟨i.val, hi⟩ else ⟨0, hn⟩
  have hret : ret ∘ Fin.castLE h = id := by
    funext i; simp [ret, i.isLt]
  have hd' := Derives.rename ret hd
  have hset : Formula.rename ret '' (liftF h '' Γ) = Γ := by
    ext ψ
    simp only [Set.mem_image, liftF]
    constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      rw [rename_comp, hret, rename_id]; exact hφ
    · intro hψ
      refine ⟨Formula.rename (Fin.castLE h) ψ, ⟨ψ, hψ, rfl⟩, ?_⟩
      rw [rename_comp, hret, rename_id]
  rw [hset] at hd'
  exact hc hd'

private structure HenkinStage where
  dim : ℕ
  dim_pos : 0 < dim
  ctx : Set (Formula dim)
  cons : ¬ Derives ctx .bot

private def henkinAddPos {n : ℕ} (hn : 0 < n) (Γ : Set (Formula n)) :
    (φ : Formula n) → ¬ Derives (insert φ Γ) .bot → HenkinStage
  | .ex ψ, hc =>
    ⟨n + 1, Nat.succ_pos _, insert ψ (Formula.raise '' insert (.ex ψ) Γ),
      fun hbot => hc (Derives.exE (Derives.hyp (Set.mem_insert _ _)) hbot)⟩
  | .bot, hc => ⟨n, hn, insert .bot Γ, hc⟩
  | .mem x y, hc => ⟨n, hn, insert (.mem x y) Γ, hc⟩
  | .equal x y, hc => ⟨n, hn, insert (.equal x y) Γ, hc⟩
  | .imp p q, hc => ⟨n, hn, insert (.imp p q) Γ, hc⟩
  | .conj p q, hc => ⟨n, hn, insert (.conj p q) Γ, hc⟩
  | .disj p q, hc => ⟨n, hn, insert (.disj p q) Γ, hc⟩
  | .all p, hc => ⟨n, hn, insert (.all p) Γ, hc⟩

private lemma henkinAddPos_dim_le {n : ℕ} (hn : 0 < n) (Γ : Set (Formula n))
    (φ : Formula n) (hc : ¬ Derives (insert φ Γ) .bot) :
    n ≤ (henkinAddPos hn Γ φ hc).dim := by
  cases φ <;> simp [henkinAddPos]

private lemma henkinAddPos_ctx_mono {n : ℕ} (hn : 0 < n) (Γ : Set (Formula n))
    (φ : Formula n) (hc : ¬ Derives (insert φ Γ) .bot) :
    liftF (henkinAddPos_dim_le hn Γ φ hc) '' Γ ⊆ (henkinAddPos hn Γ φ hc).ctx := by
  cases φ with
  | ex ψ =>
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    simp only [henkinAddPos]
    right
    exact ⟨y, Or.inr hy, (liftF_succ y).symm⟩
  | bot | mem _ _ | equal _ _ | imp _ _ | conj _ _ | disj _ _ | all _ =>
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    simp only [henkinAddPos, liftF_refl]
    exact Set.mem_insert_of_mem _ hy

private lemma henkinAddPos_mem {n : ℕ} (hn : 0 < n) (Γ : Set (Formula n))
    (φ : Formula n) (hc : ¬ Derives (insert φ Γ) .bot) :
    liftF (henkinAddPos_dim_le hn Γ φ hc) φ ∈ (henkinAddPos hn Γ φ hc).ctx := by
  cases φ with
  | ex ψ =>
    simp only [henkinAddPos]
    right
    exact ⟨Formula.ex ψ, Or.inl rfl, (liftF_succ _).symm⟩
  | bot | mem _ _ | equal _ _ | imp _ _ | conj _ _ | disj _ _ | all _ =>
    simp only [henkinAddPos, liftF_refl]
    exact Set.mem_insert _ _

private noncomputable def henkinStepP (p : Σ m : ℕ, Formula m)
    (s : HenkinStage) : HenkinStage :=
  let m := p.1
  let φ := p.2
  let n' := max s.dim m
  have hn' : 0 < n' := lt_of_lt_of_le s.dim_pos (le_max_left _ _)
  let h1 : s.dim ≤ n' := le_max_left _ _
  let h2 : m ≤ n' := le_max_right _ _
  let Γ' : Set (Formula n') := liftF h1 '' s.ctx
  have hcons' : ¬ Derives Γ' .bot := consistent_lift s.dim_pos h1 s.cons
  let φ' : Formula n' := liftF h2 φ
  @dite _ (Derives (insert φ' Γ') .bot) (Classical.propDecidable _)
    (fun hc1 =>
      ⟨n', hn', insert φ'.neg Γ', fun hbot =>
        hcons' (Derives.impE (Derives.impI hc1) (Derives.classical hbot))⟩)
    (fun hc1 => henkinAddPos hn' Γ' φ' hc1)

private noncomputable abbrev henkinStep (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ)
    (s : HenkinStage) : HenkinStage :=
  henkinStepP (enum k) s

private lemma henkinStepP_dim_ge_max (p : Σ m : ℕ, Formula m) (s : HenkinStage) :
    max s.dim p.1 ≤ (henkinStepP p s).dim := by
  unfold henkinStepP
  dsimp only
  by_cases hc1 : Derives (insert (liftF (le_max_right s.dim p.1) p.2)
      (liftF (le_max_left s.dim p.1) '' s.ctx)) .bot
  · rw [dif_pos hc1]
  · rw [dif_neg hc1]
    exact henkinAddPos_dim_le _ _ _ hc1

private lemma henkinStep_dim_le (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ) (s : HenkinStage) :
    s.dim ≤ (henkinStep enum k s).dim :=
  le_trans (le_max_left _ _) (henkinStepP_dim_ge_max (enum k) s)

private lemma henkinStep_target_dim_le (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ) (s : HenkinStage) :
    (enum k).1 ≤ (henkinStep enum k s).dim :=
  le_trans (le_max_right _ _) (henkinStepP_dim_ge_max (enum k) s)

private lemma henkinStep_ctx_mono (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ) (s : HenkinStage) :
    liftF (henkinStep_dim_le enum k s) '' s.ctx ⊆ (henkinStep enum k s).ctx := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  let p := enum k
  have hle : s.dim ≤ (henkinStepP p s).dim := henkinStep_dim_le enum k s
  change liftF hle y ∈ (henkinStepP p s).ctx
  by_cases hc1 : Derives (insert (liftF (le_max_right s.dim p.1) p.2)
      (liftF (le_max_left s.dim p.1) '' s.ctx)) .bot
  · have hstep : henkinStepP p s =
        ⟨max s.dim p.1, lt_of_lt_of_le s.dim_pos (le_max_left _ _),
          insert (liftF (le_max_right s.dim p.1) p.2).neg
            (liftF (le_max_left s.dim p.1) '' s.ctx),
          fun hbot => consistent_lift s.dim_pos (le_max_left _ _) s.cons
            (Derives.impE (Derives.impI hc1) (Derives.classical hbot))⟩ := by
      unfold henkinStepP; dsimp only; exact dif_pos hc1
    revert hle; rw [hstep]; intro hle
    exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩
  · have hstep : henkinStepP p s =
        henkinAddPos (lt_of_lt_of_le s.dim_pos (le_max_left _ _))
          (liftF (le_max_left s.dim p.1) '' s.ctx)
          (liftF (le_max_right s.dim p.1) p.2) hc1 := by
      unfold henkinStepP; dsimp only; exact dif_neg hc1
    revert hle; rw [hstep]; intro hle
    have h := henkinAddPos_ctx_mono (lt_of_lt_of_le s.dim_pos (le_max_left _ _))
      (liftF (le_max_left s.dim p.1) '' s.ctx)
      (liftF (le_max_right s.dim p.1) p.2) hc1
    have hy' := h ⟨liftF (le_max_left s.dim p.1) y, ⟨y, hy, rfl⟩, rfl⟩
    rwa [liftF_liftF] at hy'

private lemma henkinStepP_decides (p : Σ m : ℕ, Formula m) (s : HenkinStage) :
    ∃ h : p.1 ≤ (henkinStepP p s).dim,
      liftF h p.2 ∈ (henkinStepP p s).ctx ∨ liftF h p.2.neg ∈ (henkinStepP p s).ctx := by
  refine ⟨le_trans (le_max_right _ _) (henkinStepP_dim_ge_max p s), ?_⟩
  generalize le_trans (le_max_right s.dim p.1) (henkinStepP_dim_ge_max p s) = hle
  by_cases hc1 : Derives (insert (liftF (le_max_right s.dim p.1) p.2)
      (liftF (le_max_left s.dim p.1) '' s.ctx)) .bot
  · right
    have hstep : henkinStepP p s =
        ⟨max s.dim p.1, lt_of_lt_of_le s.dim_pos (le_max_left _ _),
          insert (liftF (le_max_right s.dim p.1) p.2).neg
            (liftF (le_max_left s.dim p.1) '' s.ctx),
          fun hbot => consistent_lift s.dim_pos (le_max_left _ _) s.cons
            (Derives.impE (Derives.impI hc1) (Derives.classical hbot))⟩ := by
      unfold henkinStepP; dsimp only; exact dif_pos hc1
    revert hle; rw [hstep]; intro hle
    exact Set.mem_insert _ _
  · left
    have hstep : henkinStepP p s =
        henkinAddPos (lt_of_lt_of_le s.dim_pos (le_max_left _ _))
          (liftF (le_max_left s.dim p.1) '' s.ctx)
          (liftF (le_max_right s.dim p.1) p.2) hc1 := by
      unfold henkinStepP; dsimp only; exact dif_neg hc1
    revert hle; rw [hstep]; intro hle
    have h := henkinAddPos_mem (lt_of_lt_of_le s.dim_pos (le_max_left _ _))
      (liftF (le_max_left s.dim p.1) '' s.ctx)
      (liftF (le_max_right s.dim p.1) p.2) hc1
    rwa [liftF_liftF] at h

private lemma henkinStep_decides_eq (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ) (s : HenkinStage)
    {m : ℕ} {φ : Formula m} (heq : enum k = ⟨m, φ⟩) :
    ∃ h : m ≤ (henkinStep enum k s).dim,
      liftF h φ ∈ (henkinStep enum k s).ctx ∨ liftF h φ.neg ∈ (henkinStep enum k s).ctx := by
  unfold henkinStep
  rw [heq]
  exact henkinStepP_decides ⟨m, φ⟩ s

private lemma henkinStep_witness_ex (enum : ℕ → Σ m : ℕ, Formula m) (k : ℕ) (s : HenkinStage)
    {m : ℕ} {φ : Formula (m + 1)} (heq : enum k = ⟨m, Formula.ex φ⟩)
    (hcons : ¬ Derives (insert (liftF (le_max_right s.dim m) (Formula.ex φ))
      (liftF (le_max_left s.dim m) '' s.ctx)) .bot) :
    ∃ (n' : ℕ) (h2 : m ≤ n') (heqDim : (henkinStep enum k s).dim = n' + 1),
      Formula.rename (Fin.cast heqDim.symm)
        (Formula.rename (Formula.liftRen (Fin.castLE h2)) φ) ∈ (henkinStep enum k s).ctx := by
  unfold henkinStep
  rw [heq]
  let n' := max s.dim m
  have h2 : m ≤ n' := le_max_right s.dim m
  have hstep : henkinStepP ⟨m, Formula.ex φ⟩ s =
      henkinAddPos (lt_of_lt_of_le s.dim_pos (le_max_left _ _))
        (liftF (le_max_left s.dim m) '' s.ctx)
        (liftF h2 (Formula.ex φ)) hcons := by
    unfold henkinStepP
    dsimp only
    exact dif_neg hcons
  have hdim : (henkinStepP ⟨m, Formula.ex φ⟩ s).dim = n' + 1 := by
    rw [hstep]; rfl
  refine ⟨n', h2, hdim, ?_⟩
  generalize hdim = hdim''
  revert hdim''
  rw [hstep]
  intro hdim''
  dsimp only [liftF, Formula.rename, henkinAddPos] at hdim'' ⊢
  have hid : Fin.cast hdim''.symm = id := by funext x; exact Fin.ext rfl
  rw [hid, rename_id]
  exact Set.mem_insert _ _

private theorem model_existence (T : Theory)
    (hEx : Derives T (Formula.ex (SetLanguage.empty 0)))
    (hcons : ¬ Derives T .bot) :
    ∃ (M : Type) (E : M → M → Prop), Nonempty M ∧ ∀ ψ ∈ T, Eval M E Fin.elim0 ψ := by
  classical
  obtain ⟨enum, henum⟩ := @exists_surjective_nat (Σ n : ℕ, Formula n) ⟨⟨0, .bot⟩⟩ countable_sigma_formula
  have hcons0 : ¬ Derives (Formula.raise '' T) .bot := by
    intro hd
    exact hcons (Derives.exE hEx (Derives.weaken (Set.subset_insert _ _) hd))
  let s0 : HenkinStage := ⟨1, Nat.zero_lt_one, Formula.raise '' T, hcons0⟩
  let chain : ℕ → HenkinStage := fun k => Nat.rec s0 (henkinStep enum) k
  have hdim_succ : ∀ k, (chain k).dim ≤ (chain (k + 1)).dim := fun k =>
    henkinStep_dim_le enum k (chain k)
  have hdim_mono : ∀ {k1 k2}, k1 ≤ k2 → (chain k1).dim ≤ (chain k2).dim := by
    intro k1 k2 h
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hdim_succ _)
  have hctx_mono : ∀ {k1 k2} (h : k1 ≤ k2),
      liftF (hdim_mono h) '' (chain k1).ctx ⊆ (chain k2).ctx := by
    intro k1 k2 h
    induction h with
    | refl =>
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [liftF_refl] using hy
    | @step m hm ih =>
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      have h1 := henkinStep_ctx_mono enum m (chain m)
      have hy' : liftF (hdim_mono hm) y ∈ (chain m).ctx := ih ⟨y, hy, rfl⟩
      have h2 := h1 ⟨liftF (hdim_mono hm) y, hy', rfl⟩
      rwa [liftF_liftF] at h2
  have hstage_ge : ∀ m : ℕ, ∃ k, m ≤ (chain k).dim := by
    intro m
    obtain ⟨k, hk⟩ := henum ⟨m, .bot⟩
    refine ⟨k + 1, ?_⟩
    have h := henkinStep_target_dim_le enum k (chain k)
    rw [hk] at h
    exact h
  let InLim : ∀ (m : ℕ), Formula m → Prop := fun m φ =>
    ∃ (k : ℕ) (h : m ≤ (chain k).dim), Derives (chain k).ctx (liftF h φ)
  have hDerives_lift : ∀ {k1 k2} (h12 : k1 ≤ k2) {m : ℕ} {h1 : m ≤ (chain k1).dim} {φ : Formula m},
      Derives (chain k1).ctx (liftF h1 φ) →
      Derives (chain k2).ctx (liftF (le_trans h1 (hdim_mono h12)) φ) := by
    intro k1 k2 h12 m h1 φ hd
    have hd' := Derives.rename (Fin.castLE (hdim_mono h12)) hd
    have hd'' := Derives.weaken (hctx_mono h12) hd'
    change Derives (chain k2).ctx (liftF (hdim_mono h12) (liftF h1 φ)) at hd''
    rwa [liftF_liftF] at hd''
  have hInLim_bot : ∀ {m}, ¬ InLim m .bot := by
    rintro m ⟨k, h, hd⟩
    exact (chain k).cons hd
  have hInLim_complete : ∀ (m : ℕ) (φ : Formula m), InLim m φ ∨ InLim m φ.neg := by
    intro m φ
    obtain ⟨k, hk⟩ := henum ⟨m, φ⟩
    obtain ⟨hdim, hpos | hneg⟩ := henkinStep_decides_eq enum k (chain k) hk
    · exact Or.inl ⟨k + 1, hdim, Derives.hyp hpos⟩
    · exact Or.inr ⟨k + 1, hdim, Derives.hyp hneg⟩
  have hInLim_neg : ∀ {m} {φ : Formula m}, InLim m φ.neg ↔ ¬ InLim m φ := by
    intro m φ
    constructor
    · rintro ⟨k1, h1, hd1⟩ ⟨k2, h2, hd2⟩
      let K := max k1 k2
      have d1 := hDerives_lift (le_max_left k1 k2) hd1
      have d2 := hDerives_lift (le_max_right k1 k2) hd2
      exact (chain K).cons (Derives.impE d1 d2)
    · intro h
      exact (hInLim_complete m φ).resolve_left h
  have hInLim_imp : ∀ {m} {φ ψ : Formula m}, InLim m (φ.imp ψ) ↔ (InLim m φ → InLim m ψ) := by
    intro m φ ψ
    constructor
    · rintro ⟨k1, h1, hd1⟩ ⟨k2, h2, hd2⟩
      let K := max k1 k2
      exact ⟨K, le_trans h1 (hdim_mono (le_max_left k1 k2)),
        Derives.impE (hDerives_lift (le_max_left k1 k2) hd1) (hDerives_lift (le_max_right k1 k2) hd2)⟩
    · intro h
      by_cases hφ : InLim m φ
      · rcases h hφ with ⟨k, hk, hd⟩
        exact ⟨k, hk, Derives.impI (Derives.weaken (Set.subset_insert _ _) hd)⟩
      · rcases hInLim_neg.mpr hφ with ⟨k, hk, hd⟩
        exact ⟨k, hk, Derives.impI (Derives.botE (Derives.impE (Derives.weaken (Set.subset_insert _ _) hd)
          (Derives.hyp (Set.mem_insert _ _))))⟩
  have hInLim_conj : ∀ {m} {φ ψ : Formula m}, InLim m (φ.conj ψ) ↔ (InLim m φ ∧ InLim m ψ) := by
    intro m φ ψ
    constructor
    · rintro ⟨k, hk, hd⟩
      exact ⟨⟨k, hk, Derives.conjL hd⟩, ⟨k, hk, Derives.conjR hd⟩⟩
    · rintro ⟨⟨k1, h1, hd1⟩, ⟨k2, h2, hd2⟩⟩
      let K := max k1 k2
      exact ⟨K, le_trans h1 (hdim_mono (le_max_left k1 k2)),
        Derives.conjI (hDerives_lift (le_max_left k1 k2) hd1) (hDerives_lift (le_max_right k1 k2) hd2)⟩
  have hInLim_disj : ∀ {m} {φ ψ : Formula m}, InLim m (φ.disj ψ) ↔ (InLim m φ ∨ InLim m ψ) := by
    intro m φ ψ
    constructor
    · rintro ⟨k, hk, hd⟩
      by_contra h
      push Not at h
      rcases hInLim_neg.mpr h.1 with ⟨k1, h1, hd1⟩
      rcases hInLim_neg.mpr h.2 with ⟨k2, h2, hd2⟩
      let K := max k (max k1 k2)
      have d := hDerives_lift (le_max_left k (max k1 k2)) hd
      have d1 := hDerives_lift (le_trans (le_max_left k1 k2) (le_max_right k (max k1 k2))) hd1
      have d2 := hDerives_lift (le_trans (le_max_right k1 k2) (le_max_right k (max k1 k2))) hd2
      have hbot : Derives (chain K).ctx .bot :=
        Derives.disjE d
          (Derives.impE (Derives.weaken (Set.subset_insert _ _) d1) (Derives.hyp (Set.mem_insert _ _)))
          (Derives.impE (Derives.weaken (Set.subset_insert _ _) d2) (Derives.hyp (Set.mem_insert _ _)))
      exact (chain K).cons hbot
    · rintro (⟨k, hk, hd⟩ | ⟨k, hk, hd⟩)
      · exact ⟨k, hk, Derives.disjL hd⟩
      · exact ⟨k, hk, Derives.disjR hd⟩
  have hInLim_lift : ∀ {m m'} (h : m ≤ m') (φ : Formula m), InLim m' (liftF h φ) ↔ InLim m φ := by
    intro m m' h φ
    have hback : ∀ (ψ : Formula m), InLim m ψ → InLim m' (liftF h ψ) := by
      rintro ψ ⟨k1, h1, hd1⟩
      obtain ⟨k2, h2⟩ := hstage_ge m'
      let K := max k1 k2
      have hK : m' ≤ (chain K).dim := le_trans h2 (hdim_mono (le_max_right k1 k2))
      have d := hDerives_lift (le_max_left k1 k2) hd1
      refine ⟨K, hK, ?_⟩
      rwa [liftF_liftF]
    constructor
    · intro h'
      by_contra hn
      have hneg := hback φ.neg (hInLim_neg.mpr hn)
      exact hInLim_neg.mp hneg h'
    · exact hback φ
  -- Satisfaction for assignments into `ℕ`
  let Sat : ∀ {m : ℕ}, (Fin m → ℕ) → Formula m → Prop := fun {m} ρ φ =>
    ∃ (N : ℕ) (r : Fin m → Fin N), (∀ i, (r i).val = ρ i) ∧ InLim N (Formula.rename r φ)
  have hSat_iff : ∀ {m N : ℕ} (ρ : Fin m → ℕ) (r : Fin m → Fin N),
      (∀ i, (r i).val = ρ i) → ∀ (φ : Formula m), Sat ρ φ ↔ InLim N (Formula.rename r φ) := by
    intro m N ρ r hr φ
    constructor
    · rintro ⟨N', r', hr', hlim⟩
      have hcomp : Fin.castLE (le_max_left N N') ∘ r = Fin.castLE (le_max_right N N') ∘ r' := by
        funext i
        apply Fin.ext
        simp [hr i, hr' i]
      have h1 : InLim (max N N') (liftF (le_max_right N N') (Formula.rename r' φ)) :=
        (hInLim_lift (le_max_right N N') (Formula.rename r' φ)).mpr hlim
      have h2 : liftF (le_max_right N N') (Formula.rename r' φ) =
          liftF (le_max_left N N') (Formula.rename r φ) := by
        simp only [liftF, rename_comp, hcomp]
      rw [h2] at h1
      exact (hInLim_lift (le_max_left N N') (Formula.rename r φ)).mp h1
    · intro hlim
      exact ⟨N, r, hr, hlim⟩
  have hexists_rep : ∀ {m : ℕ} (ρ : Fin m → ℕ), ∃ (N : ℕ) (r : Fin m → Fin N), ∀ i, (r i).val = ρ i := by
    intro m ρ
    let N := (Finset.univ.sup ρ) + 1
    refine ⟨N, fun i => ⟨ρ i, Nat.lt_succ_of_le (Finset.le_sup (f := ρ) (Finset.mem_univ i))⟩, fun _ => rfl⟩
  have hSat_rename : ∀ {n m : ℕ} (f : Fin n → Fin m) (ρ : Fin m → ℕ) (φ : Formula n),
      Sat ρ (Formula.rename f φ) ↔ Sat (ρ ∘ f) φ := by
    intro n m f ρ φ
    obtain ⟨N, r, hr⟩ := hexists_rep ρ
    rw [hSat_iff ρ r hr, hSat_iff (ρ ∘ f) (r ∘ f) (fun i => hr (f i)), rename_comp]
  have hSat_bot : ∀ {m} (ρ : Fin m → ℕ), ¬ Sat ρ .bot := by
    intro m ρ
    obtain ⟨N, r, hr⟩ := hexists_rep ρ
    rw [hSat_iff ρ r hr]
    exact hInLim_bot
  have hSat_imp : ∀ {m} (ρ : Fin m → ℕ) (p q : Formula m), Sat ρ (p.imp q) ↔ (Sat ρ p → Sat ρ q) := by
    intro m ρ p q
    obtain ⟨N, r, hr⟩ := hexists_rep ρ
    rw [hSat_iff ρ r hr (p.imp q), hSat_iff ρ r hr p, hSat_iff ρ r hr q]
    exact hInLim_imp
  have hSat_conj : ∀ {m} (ρ : Fin m → ℕ) (p q : Formula m), Sat ρ (p.conj q) ↔ (Sat ρ p ∧ Sat ρ q) := by
    intro m ρ p q
    obtain ⟨N, r, hr⟩ := hexists_rep ρ
    rw [hSat_iff ρ r hr (p.conj q), hSat_iff ρ r hr p, hSat_iff ρ r hr q]
    exact hInLim_conj
  have hSat_disj : ∀ {m} (ρ : Fin m → ℕ) (p q : Formula m), Sat ρ (p.disj q) ↔ (Sat ρ p ∨ Sat ρ q) := by
    intro m ρ p q
    obtain ⟨N, r, hr⟩ := hexists_rep ρ
    rw [hSat_iff ρ r hr (p.disj q), hSat_iff ρ r hr p, hSat_iff ρ r hr q]
    exact hInLim_disj
  have hSat_ex : ∀ {m} (ρ : Fin m → ℕ) (φ : Formula (m + 1)),
      Sat ρ (Formula.ex φ) ↔ ∃ w : ℕ, Sat (Fin.lastCases w ρ) φ := by
    intro m ρ φ
    constructor
    · intro h
      obtain ⟨N, r, hr⟩ := hexists_rep ρ
      have hlim : InLim N (Formula.ex (Formula.rename (Formula.liftRen r) φ)) :=
        (hSat_iff ρ r hr (Formula.ex φ)).mp h
      obtain ⟨k, hk⟩ := henum ⟨N, Formula.ex (Formula.rename (Formula.liftRen r) φ)⟩
      have hcons_ins : ¬ Derives (insert (liftF (le_max_right (chain k).dim N)
            (Formula.ex (Formula.rename (Formula.liftRen r) φ)))
          (liftF (le_max_left (chain k).dim N) '' (chain k).ctx)) .bot := by
        intro hbot
        have hneg : Derives (liftF (le_max_left (chain k).dim N) '' (chain k).ctx)
            (liftF (le_max_right (chain k).dim N) (Formula.ex (Formula.rename (Formula.liftRen r) φ))).neg :=
          Derives.impI hbot
        rcases hlim with ⟨k0, h0, hd0⟩
        let K := max k k0
        have hdimK : max (chain k).dim N ≤ (chain K).dim :=
          max_le (hdim_mono (le_max_left k k0)) (le_trans h0 (hdim_mono (le_max_right k k0)))
        have hsub : liftF hdimK '' (liftF (le_max_left (chain k).dim N) '' (chain k).ctx) ⊆ (chain K).ctx := by
          intro x hx
          rcases hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rw [liftF_liftF]
          exact hctx_mono (le_max_left k k0) ⟨y, hy, rfl⟩
        have dneg : Derives (chain K).ctx
            (liftF (le_trans (le_max_right (chain k).dim N) hdimK)
              (Formula.ex (Formula.rename (Formula.liftRen r) φ))).neg := by
          have := Derives.weaken hsub (Derives.rename (Fin.castLE hdimK) hneg)
          change Derives (chain K).ctx (liftF hdimK (liftF (le_max_right (chain k).dim N) _)).neg at this
          rwa [liftF_liftF] at this
        have dpos := hDerives_lift (le_max_right k k0) hd0
        exact (chain K).cons (Derives.impE dneg dpos)
      obtain ⟨n', h2, heqDim, hmem⟩ := henkinStep_witness_ex enum k (chain k) hk hcons_ins
      refine ⟨n', (chain (k + 1)).dim, Fin.cast heqDim.symm ∘ Formula.liftRen (Fin.castLE h2 ∘ r), ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [Formula.liftRen]
        · intro j; simp [Formula.liftRen, hr j]
      · refine ⟨k + 1, le_rfl, ?_⟩
        rw [liftF_refl]
        have hren : Formula.rename (Fin.cast heqDim.symm ∘ Formula.liftRen (Fin.castLE h2 ∘ r)) φ =
            Formula.rename (Fin.cast heqDim.symm)
              (Formula.rename (Formula.liftRen (Fin.castLE h2))
                (Formula.rename (Formula.liftRen r) φ)) := by
          simp [rename_comp, liftRen_comp]
        rw [hren]
        exact Derives.hyp hmem
    · rintro ⟨w, hw⟩
      obtain ⟨N, r', hr'⟩ := hexists_rep (Fin.lastCases w ρ)
      have hlim : InLim N (Formula.rename r' φ) := (hSat_iff _ r' hr' φ).mp hw
      let r : Fin m → Fin N := r' ∘ Fin.castSucc
      let t : Fin N := r' (Fin.last m)
      have hr : ∀ i, (r i).val = ρ i := fun i => by simpa [r] using hr' i.castSucc
      have hr'_eq : r' = Fin.lastCases t id ∘ Formula.liftRen r := by
        funext x
        refine Fin.lastCases ?_ ?_ x
        · simp [Formula.liftRen, t]
        · intro i; simp [Formula.liftRen, r]
      rw [hSat_iff ρ r hr]
      rcases hlim with ⟨k, hk, hd⟩
      refine ⟨k, hk, ?_⟩
      have hinst : (Formula.rename (Formula.liftRen (Fin.castLE hk ∘ r)) φ).instantiate (Fin.castLE hk t) =
          liftF hk (Formula.rename r' φ) := by
        simp only [Formula.instantiate, liftF, rename_comp]
        congr 1
        funext x
        refine Fin.lastCases ?_ ?_ x
        · simp only [Function.comp_apply, Formula.liftRen, Fin.lastCases_last, t]
        · intro i
          simp only [Function.comp_apply, Formula.liftRen, Fin.lastCases_castSucc, id, r]
      have hgoal : liftF hk (Formula.rename r (Formula.ex φ)) =
          Formula.ex (Formula.rename (Formula.liftRen (Fin.castLE hk ∘ r)) φ) := by
        simp only [liftF, Formula.rename, rename_comp, liftRen_comp]
      rw [hgoal]
      apply Derives.exI (Fin.castLE hk t)
      rw [hinst]
      exact hd
  have hSat_all : ∀ {m} (ρ : Fin m → ℕ) (φ : Formula (m + 1)),
      Sat ρ (Formula.all φ) ↔ ∀ w : ℕ, Sat (Fin.lastCases w ρ) φ := by
    intro m ρ φ
    constructor
    · intro h w
      obtain ⟨N, r', hr'⟩ := hexists_rep (Fin.lastCases w ρ)
      let r : Fin m → Fin N := r' ∘ Fin.castSucc
      let t : Fin N := r' (Fin.last m)
      have hr : ∀ i, (r i).val = ρ i := fun i => by simpa [r] using hr' i.castSucc
      have hlim : InLim N (Formula.rename r (Formula.all φ)) := (hSat_iff ρ r hr _).mp h
      rw [hSat_iff _ r' hr' φ]
      rcases hlim with ⟨k, hk, hd⟩
      refine ⟨k, hk, ?_⟩
      have hd' : Derives (chain k).ctx (Formula.all (Formula.rename (Formula.liftRen (Fin.castLE hk ∘ r)) φ)) := by
        have hrew : liftF hk (Formula.rename r (Formula.all φ)) =
            Formula.all (Formula.rename (Formula.liftRen (Fin.castLE hk ∘ r)) φ) := by
          simp only [liftF, Formula.rename, rename_comp, liftRen_comp]
        rwa [hrew] at hd
      have hE := Derives.allE (Fin.castLE hk t) hd'
      have hinst : (Formula.rename (Formula.liftRen (Fin.castLE hk ∘ r)) φ).instantiate (Fin.castLE hk t) =
          liftF hk (Formula.rename r' φ) := by
        simp only [Formula.instantiate, liftF, rename_comp]
        congr 1
        funext x
        refine Fin.lastCases ?_ ?_ x
        · simp only [Function.comp_apply, Formula.liftRen, Fin.lastCases_last, t]
        · intro i
          simp only [Function.comp_apply, Formula.liftRen, Fin.lastCases_castSucc, id, r]
      rwa [hinst] at hE
    · intro hall
      by_contra hnot
      obtain ⟨N, r, hr⟩ := hexists_rep ρ
      have hneg : InLim N (Formula.all (Formula.rename (Formula.liftRen r) φ)).neg :=
        hInLim_neg.mpr (mt (hSat_iff ρ r hr (Formula.all φ)).mpr hnot)
      have hex : InLim N (Formula.ex (Formula.rename (Formula.liftRen r) φ).neg) := by
        rcases hneg with ⟨k, hk, hd⟩
        refine ⟨k, hk, derives_neg_all_to_ex_neg ?_⟩
        exact hd
      have hex' : Sat ρ (Formula.ex φ.neg) := (hSat_iff ρ r hr _).mpr hex
      obtain ⟨w, hw⟩ := (hSat_ex ρ φ.neg).mp hex'
      exact hSat_bot (Fin.lastCases w ρ) ((hSat_imp _ _ _).mp hw (hall w))
  -- Quotient construction
  let Eqv : ℕ → ℕ → Prop := fun a b => Sat ![a, b] (.equal 0 1)
  have hEqv_refl : ∀ a, Eqv a a := by
    intro a
    refine ⟨a + 1, ![⟨a, Nat.lt_succ_self a⟩, ⟨a, Nat.lt_succ_self a⟩], ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · obtain ⟨k, hk⟩ := hstage_ge (a + 1)
      exact ⟨k, hk, Derives.eqRefl _⟩
  have hEqv_symm : ∀ {a b}, Eqv a b → Eqv b a := by
    intro a b hab
    let N := max a b + 1
    let fa : Fin N := ⟨a, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let fb : Fin N := ⟨b, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have h1 : InLim N (.equal fa fb) :=
      (hSat_iff ![a, b] ![fa, fb] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mp hab
    apply (hSat_iff ![b, a] ![fb, fa] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mpr
    rcases h1 with ⟨k, hk, hd⟩
    refine ⟨k, hk, ?_⟩
    let a' : Fin (chain k).dim := Fin.castLE hk fa
    let b' : Fin (chain k).dim := Fin.castLE hk fb
    have hinst1 : (Formula.equal (Fin.last (chain k).dim) a'.castSucc).instantiate a' = .equal a' a' := by
      simp [Formula.instantiate, Formula.rename]
    have hinst2 : (Formula.equal (Fin.last (chain k).dim) a'.castSucc).instantiate b' = .equal b' a' := by
      simp [Formula.instantiate, Formula.rename]
    have hsub := Derives.eqSubst (Formula.equal (Fin.last (chain k).dim) a'.castSucc) hd
      (hinst1.symm ▸ Derives.eqRefl a')
    rwa [hinst2] at hsub
  have hEqv_trans : ∀ {a b c}, Eqv a b → Eqv b c → Eqv a c := by
    intro a b c hab hbc
    let N := max a (max b c) + 1
    let fa : Fin N := ⟨a, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let fb : Fin N := ⟨b, Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    let fc : Fin N := ⟨c, Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have h1 : InLim N (.equal fa fb) :=
      (hSat_iff ![a, b] ![fa, fb] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mp hab
    have h2 : InLim N (.equal fb fc) :=
      (hSat_iff ![b, c] ![fb, fc] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mp hbc
    apply (hSat_iff ![a, c] ![fa, fc] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mpr
    rcases h1 with ⟨k1, hk1, hd1⟩
    rcases h2 with ⟨k2, hk2, hd2⟩
    let K := max k1 k2
    have hK : N ≤ (chain K).dim := le_trans hk1 (hdim_mono (le_max_left k1 k2))
    have d1 := hDerives_lift (le_max_left k1 k2) hd1
    have d2 := hDerives_lift (le_max_right k1 k2) hd2
    refine ⟨K, hK, ?_⟩
    let a' : Fin (chain K).dim := Fin.castLE hK fa
    let b' : Fin (chain K).dim := Fin.castLE hK fb
    let c' : Fin (chain K).dim := Fin.castLE hK fc
    have hinst1 : (Formula.equal a'.castSucc (Fin.last (chain K).dim)).instantiate b' = .equal a' b' := by
      simp [Formula.instantiate, Formula.rename]
    have hinst2 : (Formula.equal a'.castSucc (Fin.last (chain K).dim)).instantiate c' = .equal a' c' := by
      simp [Formula.instantiate, Formula.rename]
    have hsub := Derives.eqSubst (Formula.equal a'.castSucc (Fin.last (chain K).dim)) d2
      (hinst1.symm ▸ d1)
    rwa [hinst2] at hsub
  let setoidM : Setoid ℕ := ⟨Eqv, ⟨hEqv_refl, hEqv_symm, hEqv_trans⟩⟩
  let M : Type := Quotient setoidM
  let Mem : ℕ → ℕ → Prop := fun a b => Sat ![a, b] (.mem 0 1)
  have hMem_resp : ∀ a1 b1 a2 b2, Eqv a1 a2 → Eqv b1 b2 → (Mem a1 b1 = Mem a2 b2) := by
    have hstep : ∀ a1 b1 a2 b2, Eqv a1 a2 → Eqv b1 b2 → Mem a1 b1 → Mem a2 b2 := by
      intro a1 b1 a2 b2 ha hb hmem
      let N := max (max a1 b1) (max a2 b2) + 1
      let f1 : Fin N := ⟨a1, Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_left _ _))⟩
      let g1 : Fin N := ⟨b1, Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))⟩
      let f2 : Fin N := ⟨a2, Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))⟩
      let g2 : Fin N := ⟨b2, Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))⟩
      have ha' : InLim N (.equal f1 f2) :=
        (hSat_iff ![a1, a2] ![f1, f2] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mp ha
      have hb' : InLim N (.equal g1 g2) :=
        (hSat_iff ![b1, b2] ![g1, g2] (fun i => by fin_cases i <;> rfl) (.equal 0 1)).mp hb
      have hm' : InLim N (.mem f1 g1) :=
        (hSat_iff ![a1, b1] ![f1, g1] (fun i => by fin_cases i <;> rfl) (.mem 0 1)).mp hmem
      apply (hSat_iff ![a2, b2] ![f2, g2] (fun i => by fin_cases i <;> rfl) (.mem 0 1)).mpr
      rcases ha' with ⟨k1, hk1, hd1⟩
      rcases hb' with ⟨k2, hk2, hd2⟩
      rcases hm' with ⟨k3, hk3, hd3⟩
      let K := max k1 (max k2 k3)
      have hK : N ≤ (chain K).dim := le_trans hk1 (hdim_mono (le_max_left k1 _))
      have d1 := hDerives_lift (le_max_left k1 (max k2 k3)) hd1
      have d2 := hDerives_lift (le_trans (le_max_left k2 k3) (le_max_right k1 (max k2 k3))) hd2
      have d3 := hDerives_lift (le_trans (le_max_right k2 k3) (le_max_right k1 (max k2 k3))) hd3
      refine ⟨K, hK, ?_⟩
      let a1' : Fin (chain K).dim := Fin.castLE hK f1
      let b1' : Fin (chain K).dim := Fin.castLE hK g1
      let a2' : Fin (chain K).dim := Fin.castLE hK f2
      let b2' : Fin (chain K).dim := Fin.castLE hK g2
      have hi1 : (Formula.mem (Fin.last (chain K).dim) b1'.castSucc).instantiate a1' = .mem a1' b1' := by
        simp [Formula.instantiate, Formula.rename]
      have hi2 : (Formula.mem (Fin.last (chain K).dim) b1'.castSucc).instantiate a2' = .mem a2' b1' := by
        simp [Formula.instantiate, Formula.rename]
      have hmid : Derives (chain K).ctx (.mem a2' b1') := by
        have h := Derives.eqSubst (Formula.mem (Fin.last (chain K).dim) b1'.castSucc) d1 (hi1.symm ▸ d3)
        rwa [hi2] at h
      have hi3 : (Formula.mem a2'.castSucc (Fin.last (chain K).dim)).instantiate b1' = .mem a2' b1' := by
        simp [Formula.instantiate, Formula.rename]
      have hi4 : (Formula.mem a2'.castSucc (Fin.last (chain K).dim)).instantiate b2' = .mem a2' b2' := by
        simp [Formula.instantiate, Formula.rename]
      have hfin := Derives.eqSubst (Formula.mem a2'.castSucc (Fin.last (chain K).dim)) d2 (hi3.symm ▸ hmid)
      rwa [hi4] at hfin
    intro a1 b1 a2 b2 ha hb
    exact propext ⟨hstep a1 b1 a2 b2 ha hb, hstep a2 b2 a1 b1 (hEqv_symm ha) (hEqv_symm hb)⟩
  let E : M → M → Prop := Quotient.lift₂ Mem hMem_resp
  -- Truth Lemma
  have hTruth : ∀ {m : ℕ} (φ : Formula m) (ρ : Fin m → ℕ),
      Eval M E (fun i => Quotient.mk setoidM (ρ i)) φ ↔ Sat ρ φ := by
    intro m φ
    induction φ with
    | bot =>
      intro ρ; exact ⟨False.elim, hSat_bot ρ⟩
    | mem x y =>
      intro ρ
      change Mem (ρ x) (ρ y) ↔ Sat ρ (.mem x y)
      have h := hSat_rename ![x, y] ρ (.mem 0 1)
      have hcomp : ρ ∘ ![x, y] = ![ρ x, ρ y] := by funext i; fin_cases i <;> rfl
      rw [hcomp] at h
      exact h.symm
    | equal x y =>
      intro ρ
      change Quotient.mk setoidM (ρ x) = Quotient.mk setoidM (ρ y) ↔ Sat ρ (.equal x y)
      rw [Quotient.eq (r := setoidM)]
      change Eqv (ρ x) (ρ y) ↔ Sat ρ (.equal x y)
      have h := hSat_rename ![x, y] ρ (.equal 0 1)
      have hcomp : ρ ∘ ![x, y] = ![ρ x, ρ y] := by funext i; fin_cases i <;> rfl
      rw [hcomp] at h
      exact h.symm
    | imp p q ihp ihq =>
      intro ρ; simp only [Eval, ihp, ihq, hSat_imp]
    | conj p q ihp ihq =>
      intro ρ; simp only [Eval, ihp, ihq, hSat_conj]
    | disj p q ihp ihq =>
      intro ρ; simp only [Eval, ihp, ihq, hSat_disj]
    | all p ih =>
      intro ρ
      rw [Eval, hSat_all ρ p]
      constructor
      · intro h w
        have hw := h (Quotient.mk setoidM w)
        have heq : Fin.lastCases (Quotient.mk setoidM w) (fun i => Quotient.mk setoidM (ρ i)) =
            (fun i => Quotient.mk setoidM (Fin.lastCases w ρ i)) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rw [heq] at hw
        exact (ih (Fin.lastCases w ρ)).mp hw
      · intro h a
        refine Quotient.inductionOn a (fun w => ?_)
        have heq : Fin.lastCases (Quotient.mk setoidM w) (fun i => Quotient.mk setoidM (ρ i)) =
            (fun i => Quotient.mk setoidM (Fin.lastCases w ρ i)) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rw [heq]
        exact (ih (Fin.lastCases w ρ)).mpr (h w)
    | ex p ih =>
      intro ρ
      rw [Eval, hSat_ex ρ p]
      constructor
      · rintro ⟨a, ha⟩
        refine Quotient.inductionOn a (fun w hw => ?_) ha
        have heq : Fin.lastCases (Quotient.mk setoidM w) (fun i => Quotient.mk setoidM (ρ i)) =
            (fun i => Quotient.mk setoidM (Fin.lastCases w ρ i)) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rw [heq] at hw
        exact ⟨w, (ih (Fin.lastCases w ρ)).mp hw⟩
      · rintro ⟨w, hw⟩
        refine ⟨Quotient.mk setoidM w, ?_⟩
        have heq : Fin.lastCases (Quotient.mk setoidM w) (fun i => Quotient.mk setoidM (ρ i)) =
            (fun i => Quotient.mk setoidM (Fin.lastCases w ρ i)) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rw [heq]
        exact (ih (Fin.lastCases w ρ)).mpr hw
  refine ⟨M, E, ⟨Quotient.mk setoidM 0⟩, ?_⟩
  intro ψ hψ
  have heq : (Fin.elim0 : Fin 0 → M) = (fun i => Quotient.mk setoidM (Fin.elim0 i)) := by
    funext i; exact i.elim0
  rw [heq, hTruth ψ Fin.elim0]
  refine ⟨1, Fin.elim0, fun i => i.elim0, 0, le_rfl, ?_⟩
  have hren : liftF (le_refl 1) (Formula.rename Fin.elim0 ψ) = Formula.raise ψ := by
    rw [liftF_refl]
    congr 1
    funext i; exact i.elim0
  rw [hren]
  exact Derives.hyp ⟨ψ, hψ, rfl⟩

/-! ## Part 2: Semantic characterizations of `SetLanguage` in `(M, E)` -/

section ModelZF

@[local simp]
private lemma lastCases_apply {α : Sort*} {n : ℕ} (a : α) (ρ : Fin n → α) (i : Fin (n + 1)) :
    Fin.lastCases a ρ i = if h : i.val < n then ρ ⟨i.val, h⟩ else a := by
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp [j.isLt]

variable {M : Type} (E : M → M → Prop)

private def SubS (a b : M) : Prop := ∀ z, E z a → E z b
private def EmptyS (a : M) : Prop := ∀ z, ¬ E z a
private def NonemptyS (a : M) : Prop := ∃ z, E z a
private def UPairS (p x y : M) : Prop := ∀ z, E z p ↔ z = x ∨ z = y
private def OPairS (p x y : M) : Prop := ∃ u v, UPairS E u x x ∧ UPairS E v x y ∧ UPairS E p u v
private def EdgeS (f x y : M) : Prop := ∃ p, E p f ∧ OPairS E p x y
private def FunOnS (f d : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x d ∧ OPairS E p x y) ∧
  (∀ x, E x d → ∃ y, EdgeS E f x y ∧ ∀ y', EdgeS E f x y' → y' = y)
private def MapsToS (f d r : M) : Prop :=
  FunOnS E f d ∧ ∀ x y, E x d → EdgeS E f x y → E y r
private def SurjS (f d r : M) : Prop :=
  MapsToS E f d r ∧ ∀ y, E y r → ∃ x, E x d ∧ EdgeS E f x y
private def InjS (f d r : M) : Prop :=
  MapsToS E f d r ∧ ∀ x y z, E x d → E y d → EdgeS E f x z → EdgeS E f y z → x = y
private def TransS (a : M) : Prop := ∀ x, E x a → ∀ y, E y x → E y a
private def OrdS (a : M) : Prop := TransS E a ∧ ∀ x, E x a → TransS E x
private def ChoiceOnS (c A : M) : Prop :=
  FunOnS E c A ∧ ∀ x, E x A → ∃ y, EdgeS E c x y ∧ E y x
private def OrderIsoS (f α S R : M) : Prop :=
  (InjS E f α S ∧ SurjS E f α S) ∧
  ∀ x y u v, E x α → E y α → EdgeS E f x u → EdgeS E f y v → (E x y ↔ EdgeS E R u v)
private def HasOrdIsoS (p α : M) : Prop :=
  OrdS E α ∧ ∃ S R, OPairS E p S R ∧ ∃ f, OrderIsoS E f α S R

private lemma eval_subset {n} (ρ : Fin n → M) (a b : Fin n) :
    Eval M E ρ (SetLanguage.subset a b) ↔ SubS E (ρ a) (ρ b) := by
  simp [SetLanguage.subset, eval_rename, Eval, SubS]

private lemma eval_empty {n} (ρ : Fin n → M) (a : Fin n) :
    Eval M E ρ (SetLanguage.empty a) ↔ EmptyS E (ρ a) := by
  simp [SetLanguage.empty, eval_rename, Eval, Formula.neg, EmptyS]

private lemma eval_nonempty {n} (ρ : Fin n → M) (a : Fin n) :
    Eval M E ρ (SetLanguage.nonempty a) ↔ NonemptyS E (ρ a) := by
  simp [SetLanguage.nonempty, eval_rename, Eval, NonemptyS]

private lemma eval_unorderedPair {n} (ρ : Fin n → M) (p x y : Fin n) :
    Eval M E ρ (SetLanguage.unorderedPair p x y) ↔ UPairS E (ρ p) (ρ x) (ρ y) := by
  simp [SetLanguage.unorderedPair, eval_rename, Eval, Formula.iff, UPairS, iff_iff_implies_and_implies]

private lemma eval_orderedPair {n} (ρ : Fin n → M) (p x y : Fin n) :
    Eval M E ρ (SetLanguage.orderedPair p x y) ↔ OPairS E (ρ p) (ρ x) (ρ y) := by
  simp [SetLanguage.orderedPair, eval_rename, Eval, eval_unorderedPair, OPairS]

private lemma eval_edge {n} (ρ : Fin n → M) (f x y : Fin n) :
    Eval M E ρ (SetLanguage.edge f x y) ↔ EdgeS E (ρ f) (ρ x) (ρ y) := by
  simp [SetLanguage.edge, eval_rename, Eval, eval_orderedPair, EdgeS]

private lemma eval_functionOn {n} (ρ : Fin n → M) (f d : Fin n) :
    Eval M E ρ (SetLanguage.functionOn f d) ↔ FunOnS E (ρ f) (ρ d) := by
  simp [SetLanguage.functionOn, eval_rename, Eval, eval_orderedPair, eval_edge, FunOnS]

private lemma eval_mapsTo {n} (ρ : Fin n → M) (f d r : Fin n) :
    Eval M E ρ (SetLanguage.mapsTo f d r) ↔ MapsToS E (ρ f) (ρ d) (ρ r) := by
  simp [SetLanguage.mapsTo, eval_rename, Eval, eval_functionOn, eval_edge, MapsToS]

private lemma eval_surjection {n} (ρ : Fin n → M) (f d r : Fin n) :
    Eval M E ρ (SetLanguage.surjection f d r) ↔ SurjS E (ρ f) (ρ d) (ρ r) := by
  simp [SetLanguage.surjection, eval_rename, Eval, eval_mapsTo, eval_edge, SurjS]

private lemma eval_injection {n} (ρ : Fin n → M) (f d r : Fin n) :
    Eval M E ρ (SetLanguage.injection f d r) ↔ InjS E (ρ f) (ρ d) (ρ r) := by
  simp [SetLanguage.injection, eval_rename, Eval, eval_mapsTo, eval_edge, InjS]

private lemma eval_transitiveSet {n} (ρ : Fin n → M) (a : Fin n) :
    Eval M E ρ (SetLanguage.transitiveSet a) ↔ TransS E (ρ a) := by
  simp only [SetLanguage.transitiveSet, eval_rename, Eval, TransS, Function.comp_apply,
    lastCases_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [Nat.lt_succ_self, Nat.not_lt.mpr (le_refl 1),
    Nat.not_lt.mpr (le_refl 2), ↓reduceDIte]
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

private lemma eval_choiceOn {n} (ρ : Fin n → M) (c A : Fin n) :
    Eval M E ρ (SetLanguage.choiceOn c A) ↔ ChoiceOnS E (ρ c) (ρ A) := by
  simp [SetLanguage.choiceOn, eval_rename, Eval, eval_functionOn, eval_edge, ChoiceOnS]

private def isOrdF {n} (a : Fin n) : Formula n :=
  Formula.rename ![a]
    ((SetLanguage.transitiveSet 0).conj
      (Formula.all ((Formula.mem 1 0).imp (SetLanguage.transitiveSet 1))) : Formula 1)

private lemma eval_isOrdF {n} (ρ : Fin n → M) (a : Fin n) :
    Eval M E ρ (isOrdF a) ↔ OrdS E (ρ a) := by
  simp [isOrdF, eval_rename, Eval, eval_transitiveSet, OrdS]

private def isOrderIsoF {n} (f α S R : Fin n) : Formula n :=
  Formula.rename ![f, α, S, R]
    (((SetLanguage.injection 0 1 2).conj (SetLanguage.surjection 0 1 2)).conj
      (Formula.all (Formula.all (Formula.all (Formula.all
        ((Formula.mem 4 1).imp ((Formula.mem 5 1).imp
          ((SetLanguage.edge 0 4 6).imp ((SetLanguage.edge 0 5 7).imp
            ((Formula.mem 4 5).iff (SetLanguage.edge 3 6 7)))))))))) : Formula 4)

private lemma eval_isOrderIsoF {n} (ρ : Fin n → M) (f α S R : Fin n) :
    Eval M E ρ (isOrderIsoF f α S R) ↔ OrderIsoS E (ρ f) (ρ α) (ρ S) (ρ R) := by
  simp [isOrderIsoF, eval_rename, Eval, eval_injection, eval_surjection, eval_edge,
    Formula.iff, OrderIsoS, iff_iff_implies_and_implies]

private def hasOrdIsoF {n} (p α : Fin n) : Formula n :=
  Formula.rename ![p, α]
    ((isOrdF 1).conj
      (Formula.ex (Formula.ex
        ((SetLanguage.orderedPair 0 2 3).conj
          (Formula.ex (isOrderIsoF 4 1 2 3))))) : Formula 2)

private lemma eval_hasOrdIsoF {n} (ρ : Fin n → M) (p α : Fin n) :
    Eval M E ρ (hasOrdIsoF p α) ↔ HasOrdIsoS E (ρ p) (ρ α) := by
  simp [hasOrdIsoF, eval_rename, Eval, eval_isOrdF, eval_orderedPair, eval_isOrderIsoF, HasOrdIsoS]

/-! ## Part 3: ZF consequences and Hartogs' Theorem inside `(M, E)` -/

private structure ZFModel (M : Type) (E : M → M → Prop) : Prop where
  sat : ∀ ψ ∈ SetLanguage.ZF, Eval M E Fin.elim0 ψ

private lemma zf_ext {E : M → M → Prop} (hZF : ZFModel M E) {x y : M}
    (h : ∀ z, E z x ↔ E z y) : x = y := by
  have h1 := hZF.sat SetLanguage.extensionality SetLanguage.IsZFAxiom.extensionality
  simp only [SetLanguage.extensionality, Eval, Formula.iff] at h1
  exact h1 x y (fun z => ⟨(h z).mp, (h z).mpr⟩)

private lemma zf_empty {E : M → M → Prop} (hZF : ZFModel M E) : ∃ e : M, EmptyS E e := by
  have h1 := hZF.sat SetLanguage.emptySet SetLanguage.IsZFAxiom.emptySet
  simp only [SetLanguage.emptySet, Eval, eval_empty] at h1
  exact h1

private lemma zf_pairing {E : M → M → Prop} (hZF : ZFModel M E) (x y : M) :
    ∃ p : M, UPairS E p x y := by
  have h1 := hZF.sat SetLanguage.pairing SetLanguage.IsZFAxiom.pairing
  simp only [SetLanguage.pairing, Eval, eval_unorderedPair] at h1
  exact h1 x y

private lemma zf_union {E : M → M → Prop} (hZF : ZFModel M E) (A : M) :
    ∃ U : M, ∀ z, E z U ↔ ∃ x, E x A ∧ E z x := by
  have h1 := hZF.sat SetLanguage.union SetLanguage.IsZFAxiom.union
  simp only [SetLanguage.union, Eval, Formula.iff] at h1
  obtain ⟨U, hU⟩ := h1 A
  exact ⟨U, fun z => iff_iff_implies_and_implies.mpr (hU z)⟩

private lemma zf_powerSet {E : M → M → Prop} (hZF : ZFModel M E) (A : M) :
    ∃ P : M, ∀ z, E z P ↔ SubS E z A := by
  have h1 := hZF.sat SetLanguage.powerSet SetLanguage.IsZFAxiom.powerSet
  simp only [SetLanguage.powerSet, Eval, Formula.iff, eval_subset] at h1
  obtain ⟨P, hP⟩ := h1 A
  exact ⟨P, fun z => iff_iff_implies_and_implies.mpr (hP z)⟩

private lemma zf_foundation {E : M → M → Prop} (hZF : ZFModel M E) {A : M}
    (hne : NonemptyS E A) : ∃ x, E x A ∧ ∀ y, E y x → ¬ E y A := by
  have h1 := hZF.sat SetLanguage.foundation SetLanguage.IsZFAxiom.foundation
  simp only [SetLanguage.foundation, Eval, eval_nonempty, Formula.neg] at h1
  exact h1 A hne

private lemma zf_separation {E : M → M → Prop} (hZF : ZFModel M E) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → M) (A : M) :
    ∃ B : M, ∀ x, E x B ↔ E x A ∧ Eval M E (Fin.lastCases x params) p := by
  have h1 := hZF.sat (SetLanguage.separation p) (SetLanguage.IsZFAxiom.separation p)
  rw [SetLanguage.separation, eval_close] at h1
  have h2 := h1 params
  simp only [Eval, eval_rename] at h2
  obtain ⟨B, hB⟩ := h2 A
  refine ⟨B, fun x => ?_⟩
  have hx := iff_iff_implies_and_implies.mpr (hB x)
  have hcomp :
      Fin.lastCases x (Fin.lastCases B (Fin.lastCases A params)) ∘
        Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
      Fin.lastCases x params := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Function.comp_apply, Fin.lastCases_last]
    · intro j
      simp only [Function.comp_apply, Fin.lastCases_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hcomp] at hx
  exact hx

private lemma zf_replacement {E : M → M → Prop} (hZF : ZFModel M E) {n : ℕ}
    (p : Formula (n + 2)) (params : Fin n → M) (A : M)
    (htot : ∀ x, E x A → ∃ y, Eval M E (Fin.lastCases y (Fin.lastCases x params)) p ∧
      ∀ y', Eval M E (Fin.lastCases y' (Fin.lastCases x params)) p → y' = y) :
    ∃ B : M, ∀ y, E y B ↔ ∃ x, E x A ∧ Eval M E (Fin.lastCases y (Fin.lastCases x params)) p := by
  have h1 := hZF.sat (SetLanguage.replacement p) (SetLanguage.IsZFAxiom.replacement p)
  rw [SetLanguage.replacement, eval_close] at h1
  have h2 := h1 params
  simp only [Eval, SetLanguage.relation, eval_rename] at h2
  have hcomp1 : ∀ (x y : M),
      Fin.lastCases y (Fin.lastCases x (Fin.lastCases A params)) ∘
        Fin.lastCases (Fin.last (n + 2))
          (Fin.lastCases (Fin.last (n + 1)).castSucc (fun i : Fin n => i.castSucc.castSucc.castSucc)) =
      Fin.lastCases y (Fin.lastCases x params) := by
    intro x y; funext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ ?_) i
    · simp only [Function.comp_apply, Fin.lastCases_last]
    · simp only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    · intro j; simp only [Function.comp_apply, Fin.lastCases_castSucc]
  have hcomp2 : ∀ (x y y' : M),
      Fin.lastCases y' (Fin.lastCases y (Fin.lastCases x (Fin.lastCases A params))) ∘
        Fin.lastCases (Fin.last (n + 3))
          (Fin.lastCases (Fin.last (n + 1)).castSucc.castSucc
            (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)) =
      Fin.lastCases y' (Fin.lastCases x params) := by
    intro x y y'; funext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ ?_) i
    · simp only [Function.comp_apply, Fin.lastCases_last]
    · simp only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    · intro j; simp only [Function.comp_apply, Fin.lastCases_castSucc]
  have hcomp3 : ∀ (B y x : M),
      Fin.lastCases x (Fin.lastCases y (Fin.lastCases B (Fin.lastCases A params))) ∘
        Fin.lastCases (Fin.last (n + 2)).castSucc
          (Fin.lastCases (Fin.last (n + 3))
            (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)) =
      Fin.lastCases y (Fin.lastCases x params) := by
    intro B y x; funext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ ?_) i
    · simp only [Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · simp only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    · intro j; simp only [Function.comp_apply, Fin.lastCases_castSucc]
  have himg := h2 A (by
    intro x hx
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hx
    obtain ⟨y, hy, huniq⟩ := htot x hx
    refine ⟨y, ?_, ?_⟩
    · rwa [hcomp1]
    · intro y' hy'
      rw [hcomp2] at hy'
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact huniq y' hy')
  obtain ⟨B, hB⟩ := himg
  refine ⟨B, fun y => ?_⟩
  have hy := iff_iff_implies_and_implies.mpr (hB y)
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hcomp3] at hy
  exact hy

/-! ### Basic set-theoretic lemmas in `(M, E)` -/

private lemma zf_no_self_mem {E : M → M → Prop} (hZF : ZFModel M E) (x : M) : ¬ E x x := by
  intro hxx
  obtain ⟨s, hs⟩ := zf_pairing hZF x x
  obtain ⟨m, hm, hmin⟩ := zf_foundation hZF (A := s) ⟨x, (hs x).mpr (Or.inl rfl)⟩
  have hmx : m = x := by
    rcases (hs m).mp hm with rfl | rfl <;> rfl
  subst hmx
  exact hmin m hxx hm

private lemma upair_eq_iff {E : M → M → Prop} {p1 p2 x1 y1 x2 y2 : M}
    (h1 : UPairS E p1 x1 y1) (h2 : UPairS E p2 x2 y2) (heq : p1 = p2) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  subst heq
  have hx1 : x1 = x2 ∨ x1 = y2 := (h2 x1).mp ((h1 x1).mpr (Or.inl rfl))
  have hy1 : y1 = x2 ∨ y1 = y2 := (h2 y1).mp ((h1 y1).mpr (Or.inr rfl))
  have hx2 : x2 = x1 ∨ x2 = y1 := (h1 x2).mp ((h2 x2).mpr (Or.inl rfl))
  have hy2 : y2 = x1 ∨ y2 = y1 := (h1 y2).mp ((h2 y2).mpr (Or.inr rfl))
  rcases hx1 with rfl | rfl
  · rcases hy1 with rfl | rfl
    · rcases hy2 with rfl | rfl <;> simp
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hy1 with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hx2 with rfl | rfl <;> simp

private lemma kuratowski_inj {E : M → M → Prop} {p x1 y1 x2 y2 : M}
    (h1 : OPairS E p x1 y1) (h2 : OPairS E p x2 y2) : x1 = x2 ∧ y1 = y2 := by
  rcases h1 with ⟨u1, v1, hu1, hv1, hp1⟩
  rcases h2 with ⟨u2, v2, hu2, hv2, hp2⟩
  rcases upair_eq_iff hp1 hp2 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases upair_eq_iff hu1 hu2 rfl with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases upair_eq_iff hv1 hv2 rfl with ⟨_, rfl⟩ | ⟨hxy, hyx⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, by rw [hyx, hxy]⟩
    · rcases upair_eq_iff hv1 hv2 rfl with ⟨_, rfl⟩ | ⟨hxy, hyx⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, by rw [hyx, hxy]⟩
  · have hx1 : x1 = x2 ∧ x1 = y2 := by
      rcases upair_eq_iff hu1 hv2 rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    have hx2 : x2 = x1 ∧ x2 = y1 := by
      rcases upair_eq_iff hu2 hv1 rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    exact ⟨hx1.1, by rw [← hx2.2, ← hx1.1, hx1.2]⟩

private lemma exists_opair {E : M → M → Prop} (hZF : ZFModel M E) (x y : M) :
    ∃ p : M, OPairS E p x y := by
  obtain ⟨u, hu⟩ := zf_pairing hZF x x
  obtain ⟨v, hv⟩ := zf_pairing hZF x y
  obtain ⟨p, hp⟩ := zf_pairing hZF u v
  exact ⟨p, u, v, hu, hv, hp⟩

private lemma opair_unique {E : M → M → Prop} (hZF : ZFModel M E) {p1 p2 x y : M}
    (h1 : OPairS E p1 x y) (h2 : OPairS E p2 x y) : p1 = p2 := by
  rcases h1 with ⟨u1, v1, hu1, hv1, hp1⟩
  rcases h2 with ⟨u2, v2, hu2, hv2, hp2⟩
  have hu : u1 = u2 := zf_ext hZF (fun z => (hu1 z).trans (hu2 z).symm)
  have hv : v1 = v2 := zf_ext hZF (fun z => (hv1 z).trans (hv2 z).symm)
  subst hu; subst hv
  exact zf_ext hZF (fun z => (hp1 z).trans (hp2 z).symm)

private lemma exists_binUnion {E : M → M → Prop} (hZF : ZFModel M E) (A B : M) :
    ∃ C : M, ∀ z, E z C ↔ E z A ∨ E z B := by
  obtain ⟨p, hp⟩ := zf_pairing hZF A B
  obtain ⟨C, hC⟩ := zf_union hZF p
  refine ⟨C, fun z => ?_⟩
  rw [hC]
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  · rintro (hzA | hzB)
    · exact ⟨A, (hp A).mpr (Or.inl rfl), hzA⟩
    · exact ⟨B, (hp B).mpr (Or.inr rfl), hzB⟩

private lemma exists_succ {E : M → M → Prop} (hZF : ZFModel M E) (a : M) :
    ∃ b : M, ∀ z, E z b ↔ E z a ∨ z = a := by
  obtain ⟨s, hs⟩ := zf_pairing hZF a a
  obtain ⟨b, hb⟩ := exists_binUnion hZF a s
  refine ⟨b, fun z => ?_⟩
  rw [hb, hs]
  simp

private def prodF : Formula 3 :=
  Formula.ex ((Formula.mem 3 0).conj
    (Formula.ex ((Formula.mem 4 1).conj (SetLanguage.orderedPair 2 3 4))))

private lemma exists_prod {E : M → M → Prop} (hZF : ZFModel M E) (A B : M) :
    ∃ P : M, ∀ p, E p P ↔ ∃ x y, E x A ∧ E y B ∧ OPairS E p x y := by
  obtain ⟨U, hU⟩ := exists_binUnion hZF A B
  obtain ⟨PU, hPU⟩ := zf_powerSet hZF U
  obtain ⟨PPU, hPPU⟩ := zf_powerSet hZF PU
  obtain ⟨P, hP⟩ := zf_separation hZF prodF ![A, B] PPU
  refine ⟨P, fun p => ?_⟩
  rw [hP]
  simp only [prodF, Eval, eval_orderedPair]
  constructor
  · rintro ⟨_, x, hx, y, hy, hpair⟩
    exact ⟨x, y, hx, hy, hpair⟩
  · rintro ⟨x, y, hx, hy, hpair⟩
    refine ⟨?_, x, hx, y, hy, hpair⟩
    rw [hPPU]
    intro w hw
    rcases hpair with ⟨u, v, hu, hv, hp⟩
    rw [hPU]
    rcases (hp w).mp hw with rfl | rfl
    · intro z hz
      rw [hU]
      rcases (hu z).mp hz with rfl | rfl <;> exact Or.inl hx
    · intro z hz
      rw [hU]
      rcases (hv z).mp hz with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy

/-! ### Ordinals in `(M, E)` -/

private lemma ord_mem_ord {E : M → M → Prop} {α x : M} (hα : OrdS E α) (hx : E x α) :
    OrdS E x :=
  ⟨hα.2 x hx, fun y hy => hα.2 y (hα.1 x hx y hy)⟩

private lemma ord_succ {E : M → M → Prop} {α α' : M} (hα : OrdS E α)
    (hα' : ∀ z, E z α' ↔ E z α ∨ z = α) : OrdS E α' := by
  constructor
  · intro x hx y hy
    rw [hα'] at hx ⊢
    rcases hx with hxα | rfl
    · exact Or.inl (hα.1 x hxα y hy)
    · exact Or.inl hy
  · intro x hx
    rcases (hα' x).mp hx with hxα | rfl
    · exact hα.2 x hxα
    · exact hα.1

private def ordBad1F : Formula 2 :=
  Formula.ex ((Formula.mem 2 0).conj
    ((Formula.mem 1 2).disj ((Formula.equal 1 2).disj (Formula.mem 2 1))).neg)

private def ordBad2F : Formula 2 :=
  ((Formula.mem 0 1).disj ((Formula.equal 0 1).disj (Formula.mem 1 0))).neg

private lemma ord_trichotomy {E : M → M → Prop} (hZF : ZFModel M E) {α β : M}
    (hα : OrdS E α) (hβ : OrdS E β) : E α β ∨ α = β ∨ E β α := by
  by_contra hnot
  obtain ⟨α', hα'⟩ := exists_succ hZF α
  obtain ⟨β', hβ'⟩ := exists_succ hZF β
  have hOrdα' : OrdS E α' := ord_succ hα hα'
  have hOrdβ' : OrdS E β' := ord_succ hβ hβ'
  obtain ⟨B1, hB1⟩ := zf_separation hZF ordBad1F ![β'] α'
  have hB1_iff : ∀ x, E x B1 ↔ E x α' ∧ ∃ y, E y β' ∧ ¬ (E x y ∨ x = y ∨ E y x) := by
    intro x; rw [hB1]; simp [ordBad1F, Eval, Formula.neg]
  have hαB1 : E α B1 := (hB1_iff α).mpr ⟨(hα' α).mpr (Or.inr rfl), β, (hβ' β).mpr (Or.inr rfl), hnot⟩
  obtain ⟨x0, hx0B1, hx0min⟩ := zf_foundation hZF (A := B1) ⟨α, hαB1⟩
  rcases (hB1_iff x0).mp hx0B1 with ⟨hx0α', ⟨y1, hy1β', hnot1⟩⟩
  obtain ⟨B2, hB2⟩ := zf_separation hZF ordBad2F ![x0] β'
  have hB2_iff : ∀ y, E y B2 ↔ E y β' ∧ ¬ (E x0 y ∨ x0 = y ∨ E y x0) := by
    intro y; rw [hB2]; simp [ordBad2F, Eval, Formula.neg]
  have hy1B2 : E y1 B2 := (hB2_iff y1).mpr ⟨hy1β', hnot1⟩
  obtain ⟨y0, hy0B2, hy0min⟩ := zf_foundation hZF (A := B2) ⟨y1, hy1B2⟩
  rcases (hB2_iff y0).mp hy0B2 with ⟨hy0β', hnot0⟩
  have hOrdx0 : OrdS E x0 := ord_mem_ord hOrdα' hx0α'
  have hOrdy0 : OrdS E y0 := ord_mem_ord hOrdβ' hy0β'
  have hxy : x0 = y0 := by
    apply zf_ext hZF
    intro z
    constructor
    · intro hzx0
      have hzα' : E z α' := hOrdα'.1 x0 hx0α' z hzx0
      have hznotB1 : ¬ E z B1 := hx0min z hzx0
      have hcomp : E z y0 ∨ z = y0 ∨ E y0 z := by
        by_contra hc
        exact hznotB1 ((hB1_iff z).mpr ⟨hzα', y0, hy0β', hc⟩)
      rcases hcomp with h | rfl | h
      · exact h
      · exact False.elim (hnot0 (Or.inr (Or.inr hzx0)))
      · exact False.elim (hnot0 (Or.inr (Or.inr (hOrdx0.1 z hzx0 y0 h))))
    · intro hzy0
      have hzβ' : E z β' := hOrdβ'.1 y0 hy0β' z hzy0
      have hznotB2 : ¬ E z B2 := hy0min z hzy0
      have hcomp : E x0 z ∨ x0 = z ∨ E z x0 := by
        by_contra hc
        exact hznotB2 ((hB2_iff z).mpr ⟨hzβ', hc⟩)
      rcases hcomp with h | rfl | h
      · exact False.elim (hnot0 (Or.inl (hOrdy0.1 z hzy0 x0 h)))
      · exact False.elim (hnot0 (Or.inl hzy0))
      · exact h
  exact hnot0 (Or.inr (Or.inl hxy))

/-! ### Uniqueness of ordinal order-isomorphic to `(S, R)` -/

private def isoDiffF : Formula 4 :=
  ((Formula.mem 3 0).conj
    (Formula.ex ((SetLanguage.edge 1 3 4).conj (SetLanguage.edge 2 3 4)))).neg

private lemma orderIso_ord_unique {E : M → M → Prop} (hZF : ZFModel M E)
    {α β S R f g : M} (hα : OrdS E α) (hβ : OrdS E β)
    (hf : OrderIsoS E f α S R) (hg : OrderIsoS E g β S R) : α = β := by
  by_contra hne
  obtain ⟨D, hD⟩ := zf_separation hZF isoDiffF ![β, f, g] α
  have hD_iff : ∀ x, E x D ↔ E x α ∧ ¬ (E x β ∧ ∃ s, EdgeS E f x s ∧ EdgeS E g x s) := by
    intro x; rw [hD]; simp [isoDiffF, Eval, Formula.neg, eval_edge]
  by_cases hDne : NonemptyS E D
  · obtain ⟨x0, hx0D, hx0min⟩ := zf_foundation hZF hDne
    rcases (hD_iff x0).mp hx0D with ⟨hx0α, hx0bad⟩
    obtain ⟨s0, hfx0s0, _⟩ := hf.1.1.1.1.2 x0 hx0α
    have hs0S : E s0 S := hf.1.1.1.2 x0 s0 hx0α hfx0s0
    obtain ⟨y0, hy0β, hgy0s0⟩ := hg.1.2.2 s0 hs0S
    have hx0y0 : x0 = y0 := by
      apply zf_ext hZF
      intro z
      constructor
      · intro hzx0
        have hzα : E z α := hα.1 x0 hx0α z hzx0
        have hznotD : ¬ E z D := hx0min z hzx0
        have hzok : E z β ∧ ∃ s, EdgeS E f z s ∧ EdgeS E g z s := by
          by_contra hc; exact hznotD ((hD_iff z).mpr ⟨hzα, hc⟩)
        rcases hzok with ⟨hzβ, s, hfzs, hgzs⟩
        have hR : EdgeS E R s s0 := (hf.2 z x0 s s0 hzα hx0α hfzs hfx0s0).mp hzx0
        exact (hg.2 z y0 s s0 hzβ hy0β hgzs hgy0s0).mpr hR
      · intro hzy0
        have hzβ : E z β := hβ.1 y0 hy0β z hzy0
        obtain ⟨s, hgzs, _⟩ := hg.1.1.1.1.2 z hzβ
        have hsS : E s S := hg.1.1.1.2 z s hzβ hgzs
        have hR : EdgeS E R s s0 := (hg.2 z y0 s s0 hzβ hy0β hgzs hgy0s0).mp hzy0
        obtain ⟨x, hxα, hfxs⟩ := hf.1.2.2 s hsS
        have hxx0 : E x x0 := (hf.2 x x0 s s0 hxα hx0α hfxs hfx0s0).mpr hR
        have hxnotD : ¬ E x D := hx0min x hxx0
        have hxok : E x β ∧ ∃ s', EdgeS E f x s' ∧ EdgeS E g x s' := by
          by_contra hc; exact hxnotD ((hD_iff x).mpr ⟨hxα, hc⟩)
        rcases hxok with ⟨hxβ, s', hfxs', hgxs'⟩
        have hss' : s' = s := by
          obtain ⟨y, hy, huniq⟩ := hf.1.1.1.1.2 x hxα
          rw [huniq s' hfxs', huniq s hfxs]
        subst hss'
        have hxz : x = z := hg.1.1.2 x z s' hxβ hzβ hgxs' hgzs
        rwa [← hxz]
    subst hx0y0
    exact hx0bad ⟨hy0β, s0, hfx0s0, hgy0s0⟩
  · have hall : ∀ x, E x α → E x β ∧ ∃ s, EdgeS E f x s ∧ EdgeS E g x s := by
      intro x hxα
      by_contra hc
      exact hDne ⟨x, (hD_iff x).mpr ⟨hxα, hc⟩⟩
    rcases ord_trichotomy hZF hα hβ with hαβ | hEq | hβα
    · obtain ⟨s0, hgαs0, _⟩ := hg.1.1.1.1.2 α hαβ
      have hs0S : E s0 S := hg.1.1.1.2 α s0 hαβ hgαs0
      obtain ⟨x, hxα, hfxs0⟩ := hf.1.2.2 s0 hs0S
      rcases hall x hxα with ⟨hxβ, s', hfxs', hgxs'⟩
      have hss' : s' = s0 := by
        obtain ⟨y, hy, huniq⟩ := hf.1.1.1.1.2 x hxα
        rw [huniq s' hfxs', huniq s0 hfxs0]
      subst hss'
      have hαx : α = x := hg.1.1.2 α x s' hαβ hxβ hgαs0 hgxs'
      subst hαx
      exact zf_no_self_mem hZF α hxα
    · exact hne hEq
    · exact zf_no_self_mem hZF β (hall β hβα).1

/-! ### Hartogs ordinal `H(U)` and non-injection into `U` -/

private def hartogsRelF : Formula 2 :=
  (hasOrdIsoF 0 1).disj
    (((Formula.ex (hasOrdIsoF 0 2)).neg).conj (SetLanguage.empty 1))

private def hartogsSetF : Formula 2 :=
  (isOrdF 1).conj (Formula.ex (SetLanguage.injection 2 1 0))

private def imgSetF : Formula 3 :=
  Formula.ex ((Formula.mem 3 0).conj (SetLanguage.edge 1 3 2))

private def pushRelF : Formula 3 :=
  Formula.ex (Formula.ex
    (((Formula.mem 3 0).conj ((Formula.mem 4 0).conj (Formula.mem 3 4))).conj
      (Formula.ex (Formula.ex
        ((SetLanguage.edge 1 3 5).conj
          ((SetLanguage.edge 1 4 6).conj (SetLanguage.orderedPair 2 5 6)))))))

private def restrictFnF : Formula 2 :=
  Formula.ex ((Formula.mem 2 0).conj (Formula.ex (SetLanguage.orderedPair 1 2 3)))

private lemma exists_hartogs {E : M → M → Prop} (hZF : ZFModel M E) (U : M) :
    ∃ H : M, OrdS E H ∧ ¬ ∃ g : M, InjS E g H U := by
  obtain ⟨PU, hPU⟩ := zf_powerSet hZF U
  obtain ⟨UU, hUU⟩ := exists_prod hZF U U
  obtain ⟨PUU, hPUU⟩ := zf_powerSet hZF UU
  obtain ⟨A, hA⟩ := exists_prod hZF PU PUU
  have hrel_iff : ∀ p y,
      Eval M E (Fin.lastCases y (Fin.lastCases p Fin.elim0)) hartogsRelF ↔
        HasOrdIsoS E p y ∨ ((¬ ∃ α, HasOrdIsoS E p α) ∧ EmptyS E y) := by
    intro p y
    simp [hartogsRelF, Eval, eval_hasOrdIsoF, Formula.neg, eval_empty]
  obtain ⟨e, he⟩ := zf_empty hZF
  have htot : ∀ p, E p A → ∃ y,
      Eval M E (Fin.lastCases y (Fin.lastCases p Fin.elim0)) hartogsRelF ∧
      ∀ y', Eval M E (Fin.lastCases y' (Fin.lastCases p Fin.elim0)) hartogsRelF → y' = y := by
    intro p _
    by_cases hex : ∃ α, HasOrdIsoS E p α
    · rcases hex with ⟨α, hα⟩
      refine ⟨α, (hrel_iff p α).mpr (Or.inl hα), ?_⟩
      intro y' hy'
      rcases (hrel_iff p y').mp hy' with hy'iso | ⟨hno, _⟩
      · rcases hα with ⟨hOrdα, S1, R1, hp1, f1, hf1⟩
        rcases hy'iso with ⟨hOrdy', S2, R2, hp2, f2, hf2⟩
        rcases kuratowski_inj hp1 hp2 with ⟨rfl, rfl⟩
        exact orderIso_ord_unique hZF hOrdy' hOrdα hf2 hf1
      · exact False.elim (hno ⟨α, hα⟩)
    · refine ⟨e, (hrel_iff p e).mpr (Or.inr ⟨hex, he⟩), ?_⟩
      intro y' hy'
      rcases (hrel_iff p y').mp hy' with hy'iso | ⟨_, hy'e⟩
      · exact False.elim (hex ⟨y', hy'iso⟩)
      · exact zf_ext hZF (fun z => ⟨fun hz => False.elim (hy'e z hz), fun hz => False.elim (he z hz)⟩)
  obtain ⟨B, hB⟩ := zf_replacement hZF hartogsRelF Fin.elim0 A htot
  obtain ⟨H, hH⟩ := zf_separation hZF hartogsSetF ![U] B
  have hH_iff : ∀ α, E α H ↔ E α B ∧ OrdS E α ∧ ∃ f, InjS E f α U := by
    intro α; rw [hH]; simp [hartogsSetF, Eval, eval_isOrdF, eval_injection]
  -- Every ordinal injecting into U belongs to H
  have hmemH : ∀ α f, OrdS E α → InjS E f α U → E α H := by
    intro α f hOrdα hf
    obtain ⟨S, hS⟩ := zf_separation hZF imgSetF ![α, f] U
    have hS_iff : ∀ u, E u S ↔ E u U ∧ ∃ x, E x α ∧ EdgeS E f x u := by
      intro u; rw [hS]; simp [imgSetF, Eval, eval_edge]
    obtain ⟨R, hR⟩ := zf_separation hZF pushRelF ![α, f] UU
    have hR_iff : ∀ q, E q R ↔ E q UU ∧ ∃ x y, (E x α ∧ E y α ∧ E x y) ∧
        ∃ u v, EdgeS E f x u ∧ EdgeS E f y v ∧ OPairS E q u v := by
      intro q; rw [hR]; simp [pushRelF, Eval, eval_edge, eval_orderedPair]
    obtain ⟨p, hp⟩ := exists_opair hZF S R
    have hSA : E S PU := (hPU S).mpr (fun u hu => ((hS_iff u).mp hu).1)
    have hRA : E R PUU := (hPUU R).mpr (fun q hq => ((hR_iff q).mp hq).1)
    have hpA : E p A := (hA p).mpr ⟨S, R, hSA, hRA, hp⟩
    have hmaps : MapsToS E f α S :=
      ⟨hf.1.1, fun x u hx hfxu => (hS_iff u).mpr ⟨hf.1.2 x u hx hfxu, x, hx, hfxu⟩⟩
    have hiso : OrderIsoS E f α S R := by
      refine ⟨⟨⟨hmaps, hf.2⟩, ⟨hmaps, fun u hu => ((hS_iff u).mp hu).2⟩⟩, ?_⟩
      intro x y u v hx hy hfxu hfyv
      constructor
      · intro hxy
        obtain ⟨q, hq⟩ := exists_opair hZF u v
        have hqUU : E q UU := (hUU q).mpr ⟨u, v, hf.1.2 x u hx hfxu, hf.1.2 y v hy hfyv, hq⟩
        have hqR : E q R := (hR_iff q).mpr ⟨hqUU, x, y, ⟨hx, hy, hxy⟩, u, v, hfxu, hfyv, hq⟩
        exact ⟨q, hqR, hq⟩
      · rintro ⟨q, hqR, hquv⟩
        rcases (hR_iff q).mp hqR with ⟨_, x', y', ⟨hx', hy', hx'y'⟩, u', v', hfx'u', hfy'v', hqu'v'⟩
        rcases kuratowski_inj hquv hqu'v' with ⟨rfl, rfl⟩
        have hxx' : x = x' := hf.2 x x' u hx hx' hfxu hfx'u'
        have hyy' : y = y' := hf.2 y y' v hy hy' hfyv hfy'v'
        rwa [hxx', hyy']
    have hαB : E α B := (hB α).mpr ⟨p, hpA, (hrel_iff p α).mpr (Or.inl ⟨hOrdα, S, R, hp, f, hiso⟩)⟩
    exact (hH_iff α).mpr ⟨hαB, hOrdα, f, hf⟩
  -- H is an ordinal
  have hOrdH : OrdS E H := by
    refine ⟨?_, fun α hαH => ((hH_iff α).mp hαH).2.1.1⟩
    intro α hαH β hβα
    rcases (hH_iff α).mp hαH with ⟨_, hOrdα, f, hf⟩
    have hOrdβ : OrdS E β := ord_mem_ord hOrdα hβα
    have hβα_sub : SubS E β α := fun x hx => hOrdα.1 β hβα x hx
    obtain ⟨f', hf'⟩ := zf_separation hZF restrictFnF ![β] f
    have hf'_iff : ∀ q, E q f' ↔ E q f ∧ ∃ x, E x β ∧ ∃ u, OPairS E q x u := by
      intro q; rw [hf']; simp [restrictFnF, Eval, eval_orderedPair]
    have hedge_f' : ∀ x u, EdgeS E f' x u ↔ E x β ∧ EdgeS E f x u := by
      intro x u
      constructor
      · rintro ⟨q, hqf', hqxu⟩
        rcases (hf'_iff q).mp hqf' with ⟨hqf, x', hx'β, u', hqx'u'⟩
        rcases kuratowski_inj hqxu hqx'u' with ⟨rfl, rfl⟩
        exact ⟨hx'β, q, hqf, hqxu⟩
      · rintro ⟨hxβ, q, hqf, hqxu⟩
        exact ⟨q, (hf'_iff q).mpr ⟨hqf, x, hxβ, u, hqxu⟩, hqxu⟩
    have hInjf' : InjS E f' β U := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro q hqf'
        rcases (hf'_iff q).mp hqf' with ⟨_, x, hxβ, u, hqxu⟩
        exact ⟨x, u, hxβ, hqxu⟩
      · intro x hxβ
        obtain ⟨u, hfxu, huniq⟩ := hf.1.1.2 x (hβα_sub x hxβ)
        exact ⟨u, (hedge_f' x u).mpr ⟨hxβ, hfxu⟩,
          fun u' hu' => huniq u' ((hedge_f' x u').mp hu').2⟩
      · intro x u hxβ hfxu
        exact hf.1.2 x u (hβα_sub x hxβ) ((hedge_f' x u).mp hfxu).2
      · intro x y u hxβ hyβ hfxu hfyu
        exact hf.2 x y u (hβα_sub x hxβ) (hβα_sub y hyβ)
          ((hedge_f' x u).mp hfxu).2 ((hedge_f' y u).mp hfyu).2
    exact hmemH β f' hOrdβ hInjf'
  refine ⟨H, hOrdH, ?_⟩
  rintro ⟨g, hg⟩
  exact zf_no_self_mem hZF H (hmemH H g hOrdH hg)

/-! ### Part 4: Cardinal Comparability implies Choice in `(M, E)` -/

private def choiceFnF : Formula 2 :=
  Formula.ex (Formula.ex
    ((SetLanguage.orderedPair 1 2 3).conj
      ((Formula.mem 3 2).conj
        (Formula.all ((Formula.mem 4 2).imp
          (Formula.all (Formula.all
            ((SetLanguage.edge 0 3 5).imp
              ((SetLanguage.edge 0 4 6).imp (Formula.mem 6 5).neg)))))))))

private theorem zf_cc_implies_ac {E : M → M → Prop} (hZF : ZFModel M E)
    (hCC : ∀ X Y : M, (∃ f, InjS E f X Y) ∨ (∃ g, InjS E g Y X))
    (A : M) (hne : ∀ x, E x A → NonemptyS E x) :
    ∃ c : M, ChoiceOnS E c A := by
  obtain ⟨U, hU⟩ := zf_union hZF A
  obtain ⟨H, hOrdH, hnoInj⟩ := exists_hartogs hZF U
  have hInjUH : ∃ f, InjS E f U H := (hCC U H).resolve_right hnoInj
  obtain ⟨f, hf⟩ := hInjUH
  obtain ⟨AU, hAU⟩ := exists_prod hZF A U
  obtain ⟨c, hc⟩ := zf_separation hZF choiceFnF ![f] AU
  have hc_iff : ∀ p, E p c ↔ E p AU ∧ ∃ x y, OPairS E p x y ∧ E y x ∧
      ∀ z, E z x → ∀ α β, EdgeS E f y α → EdgeS E f z β → ¬ E β α := by
    intro p; rw [hc]; simp [choiceFnF, Eval, eval_orderedPair, eval_edge, Formula.neg]
  have hedge_c : ∀ x y, EdgeS E c x y ↔
      E x A ∧ E y x ∧ ∀ z, E z x → ∀ α β, EdgeS E f y α → EdgeS E f z β → ¬ E β α := by
    intro x y
    constructor
    · rintro ⟨p, hpc, hpxy⟩
      rcases (hc_iff p).mp hpc with ⟨hpAU, x', y', hpx'y', hy'x', hmin⟩
      rcases kuratowski_inj hpxy hpx'y' with ⟨rfl, rfl⟩
      rcases (hAU p).mp hpAU with ⟨x'', y'', hx''A, _, hpx''y''⟩
      rcases kuratowski_inj hpxy hpx''y'' with ⟨rfl, rfl⟩
      exact ⟨hx''A, hy'x', hmin⟩
    · rintro ⟨hxA, hyx, hmin⟩
      obtain ⟨p, hpxy⟩ := exists_opair hZF x y
      have hyU : E y U := (hU y).mpr ⟨x, hxA, hyx⟩
      have hpAU : E p AU := (hAU p).mpr ⟨x, y, hxA, hyU, hpxy⟩
      exact ⟨p, (hc_iff p).mpr ⟨hpAU, x, y, hpxy, hyx, hmin⟩, hpxy⟩
  have hchoice_ex : ∀ x, E x A → ∃ y, EdgeS E c x y ∧ E y x := by
    intro x hxA
    obtain ⟨img, himg⟩ := zf_separation hZF imgSetF ![x, f] H
    have himg_iff : ∀ α, E α img ↔ E α H ∧ ∃ z, E z x ∧ EdgeS E f z α := by
      intro α; rw [himg]; simp [imgSetF, Eval, eval_edge]
    obtain ⟨y0, hy0x⟩ := hne x hxA
    have hy0U : E y0 U := (hU y0).mpr ⟨x, hxA, hy0x⟩
    obtain ⟨α0, hfy0α0, _⟩ := hf.1.1.2 y0 hy0U
    have hα0H : E α0 H := hf.1.2 y0 α0 hy0U hfy0α0
    obtain ⟨α, hαimg, hαmin⟩ := zf_foundation hZF (A := img) ⟨α0, (himg_iff α0).mpr ⟨hα0H, y0, hy0x, hfy0α0⟩⟩
    rcases (himg_iff α).mp hαimg with ⟨_, y, hyx, hfyα⟩
    have hyU : E y U := (hU y).mpr ⟨x, hxA, hyx⟩
    refine ⟨y, (hedge_c x y).mpr ⟨hxA, hyx, ?_⟩, hyx⟩
    intro z hzx α' β hfyα' hfzβ hβα'
    have hα'α : α' = α := by
      obtain ⟨w, _, huniq⟩ := hf.1.1.2 y hyU
      rw [huniq α' hfyα', huniq α hfyα]
    subst hα'α
    have hzU : E z U := (hU z).mpr ⟨x, hxA, hzx⟩
    have hβH : E β H := hf.1.2 z β hzU hfzβ
    exact hαmin β hβα' ((himg_iff β).mpr ⟨hβH, z, hzx, hfzβ⟩)
  refine ⟨c, ⟨?_, ?_⟩, hchoice_ex⟩
  · intro p hpc
    rcases (hAU p).mp ((hc_iff p).mp hpc).1 with ⟨x, y, hxA, _, hpxy⟩
    exact ⟨x, y, hxA, hpxy⟩
  · intro x hxA
    obtain ⟨y, hcxy, hyx⟩ := hchoice_ex x hxA
    refine ⟨y, hcxy, ?_⟩
    intro y' hcxy'
    rcases (hedge_c x y).mp hcxy with ⟨_, _, hmin1⟩
    rcases (hedge_c x y').mp hcxy' with ⟨_, hy'x, hmin2⟩
    have hyU : E y U := (hU y).mpr ⟨x, hxA, hyx⟩
    have hy'U : E y' U := (hU y').mpr ⟨x, hxA, hy'x⟩
    obtain ⟨α, hfyα, _⟩ := hf.1.1.2 y hyU
    obtain ⟨β, hfy'β, _⟩ := hf.1.1.2 y' hy'U
    have hOrdα : OrdS E α := ord_mem_ord hOrdH (hf.1.2 y α hyU hfyα)
    have hOrdβ : OrdS E β := ord_mem_ord hOrdH (hf.1.2 y' β hy'U hfy'β)
    rcases ord_trichotomy hZF hOrdα hOrdβ with hαβ | hαβ | hβα
    · exact False.elim (hmin2 y hyx β α hfy'β hfyα hαβ)
    · subst hαβ
      exact hf.2 y' y α hy'U hyU hfy'β hfyα
    · exact False.elim (hmin1 y' hy'x α β hfyα hfy'β hβα)

end ModelZF

end HartogsH2

theorem OMA.solution : OMA.R_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac_R1.H2 := by
  open OMA.S_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac in
  unfold OMA.R_wp_does_the_partition_principle_pp_imply_the_axiom_of_choice_ac_R1.H2
  apply Derives.impI
  apply Derives.classical
  by_contra hcons
  let CC : Sentence :=
    Formula.all (Formula.all
      ((Formula.ex (SetLanguage.injection 2 0 1)).disj
        (Formula.ex (SetLanguage.injection 2 1 0))))
  let T : Theory := insert SetLanguage.AC.neg (insert CC SetLanguage.ZF)
  have hEx : Derives T (Formula.ex (SetLanguage.empty 0)) :=
    Derives.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ SetLanguage.IsZFAxiom.emptySet))
  obtain ⟨M, E, _, hsat⟩ := HartogsH2.model_existence T hEx hcons
  have hZF : HartogsH2.ZFModel M E :=
    ⟨fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hψ))⟩
  have hCC_raw := hsat CC (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hCC : ∀ X Y : M, (∃ f, HartogsH2.InjS E f X Y) ∨ (∃ g, HartogsH2.InjS E g Y X) := by
    intro X Y
    have h := hCC_raw X Y
    simp only [HartogsH2.Eval, HartogsH2.eval_injection] at h
    exact h
  have hAC : HartogsH2.Eval M E Fin.elim0 SetLanguage.AC := by
    simp only [SetLanguage.AC, HartogsH2.Eval, HartogsH2.eval_nonempty, HartogsH2.eval_choiceOn]
    intro A hne
    exact HartogsH2.zf_cc_implies_ac hZF hCC A hne
  have hNotAC := hsat SetLanguage.AC.neg (Set.mem_insert _ _)
  exact hNotAC hAC
