import OMAStatements.S_mo_507586
import Mathlib

open OMA.S_mo_507586

namespace OMA507586

universe u

lemma L_zero : L (0 : Ordinal.{u}) = ∅ := by
  simp [L]

lemma L_succ (α : Ordinal.{u}) : L (Order.succ α) = Def (L α) := by
  simp [L]

lemma L_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    L α = ZFSet.sUnion (ZFSet.range fun β : Set.Iio α => L β.1) := by
  unfold L
  rw [Ordinal.limitRecOn_limit _ _ _ _ hα]

lemma mem_Def_iff {M s : ZFSet.{u}} : s ∈ Def M ↔ s ⊆ M ∧ IsDefinableOver M s := by
  simp [Def, ZFSet.mem_sep, ZFSet.mem_powerset]

lemma isDefinableOver_of_mem {M x : ZFSet.{u}} (hM : M.IsTransitive) (hx : x ∈ M) :
    IsDefinableOver M x := by
  refine ⟨1, .mem 0 1, fun _ => x, fun _ => hx, ?_⟩
  ext y
  simp only [ZFSet.mem_sep, sat, Fin.cons_zero, Fin.cons_one]
  exact ⟨fun hy => ⟨hM x hx hy, hy⟩, fun h => h.2⟩

lemma subset_Def {M : ZFSet.{u}} (hM : M.IsTransitive) : M ⊆ Def M := by
  intro x hx
  exact mem_Def_iff.mpr ⟨hM x hx, isDefinableOver_of_mem hM hx⟩

lemma mem_Def_self {M : ZFSet.{u}} : M ∈ Def M := by
  refine mem_Def_iff.mpr ⟨fun _ h => h, ⟨0, .eq 0 0, Fin.elim0, fun i => i.elim0, ?_⟩⟩
  ext y; simp [sat]

lemma Def_isTransitive {M : ZFSet.{u}} (hM : M.IsTransitive) : (Def M).IsTransitive := by
  intro s hs y hy
  exact subset_Def hM ((mem_Def_iff.mp hs).1 hy)

lemma L_isTransitive (α : Ordinal.{u}) : (L α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [L_zero]; exact ZFSet.isTransitive_empty
  | add_one β ih => rw [← Order.succ_eq_add_one, L_succ]; exact Def_isTransitive ih
  | limit o ho ih =>
    rw [L_limit ho]
    intro s hs y hy
    rw [ZFSet.mem_sUnion] at hs ⊢
    obtain ⟨t, ht, hst⟩ := hs
    rw [ZFSet.mem_range] at ht
    obtain ⟨⟨β, hβ⟩, rfl⟩ := ht
    exact ⟨L β, ZFSet.mem_range.mpr ⟨⟨β, hβ⟩, rfl⟩, ih β hβ s hst hy⟩

lemma L_mono {α β : Ordinal.{u}} (h : α ≤ β) : L α ⊆ L β := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    have : α = 0 := le_antisymm h bot_le
    subst this; exact fun _ h => h
  | add_one γ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ h => h
    · have hle : α ≤ γ := Order.le_of_lt_succ (by rwa [Order.succ_eq_add_one])
      rw [← Order.succ_eq_add_one, L_succ]
      exact (ih hle).trans (subset_Def (L_isTransitive γ))
  | limit o ho ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact fun _ h => h
    · rw [L_limit ho]
      intro x hx
      rw [ZFSet.mem_sUnion]
      exact ⟨L α, ZFSet.mem_range.mpr ⟨⟨α, hlt⟩, rfl⟩, hx⟩

lemma L_mem_of_lt {α β : Ordinal.{u}} (h : α < β) : L α ∈ L β := by
  have h1 : Order.succ α ≤ β := Order.succ_le_of_lt h
  have hmem : L α ∈ L (Order.succ α) := by rw [L_succ]; exact mem_Def_self
  exact L_mono h1 hmem

lemma mem_L_limit_iff {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) {x : ZFSet.{u}} :
    x ∈ L α ↔ ∃ β < α, x ∈ L β := by
  rw [L_limit hα, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [ZFSet.mem_range] at ht
    obtain ⟨⟨β, hβ⟩, rfl⟩ := ht
    exact ⟨β, hβ, hxt⟩
  · rintro ⟨β, hβ, hxt⟩
    exact ⟨L β, ZFSet.mem_range.mpr ⟨⟨β, hβ⟩, rfl⟩, hxt⟩

/-- `Δ_0` absoluteness: satisfaction of a `Δ_0` formula is invariant across transitive sets containing the environment. -/
lemma sat_delta0_abs {M N : ZFSet.{u}} (hM : M.IsTransitive) (hMN : M ⊆ N)
    {n : ℕ} {φ : SetFormula n} (hφ : IsDelta0 φ) {env : Fin n → ZFSet.{u}}
    (henv : ∀ i, env i ∈ M) :
    sat M φ env ↔ sat N φ env := by
  induction hφ with
  | eq i j => rfl
  | mem i j => rfl
  | neg _ ih => simp only [sat]; exact not_congr (ih henv)
  | conj _ _ ih1 ih2 => simp only [sat]; exact and_congr (ih1 henv) (ih2 henv)
  | bex b _ ih =>
    simp only [sat, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨x, hxM, hxb, hsat⟩
      refine ⟨x, hMN hxM, hxb, (ih ?_).mp hsat⟩
      intro i; refine Fin.cases hxM henv i
    · rintro ⟨x, _, hxb, hsat⟩
      have hxM : x ∈ M := hM (env b) (henv b) hxb
      refine ⟨x, hxM, hxb, (ih ?_).mpr hsat⟩
      intro i; refine Fin.cases hxM henv i

/-- Lift a `Δ_0` formula to `ZFSet` truth (`∀ x` unbounded, i.e., `sat_delta0_univ`). -/
def satU : ∀ {n : ℕ}, SetFormula n → (Fin n → ZFSet.{u}) → Prop
  | _, .eq i j, env => env i = env j
  | _, .mem i j, env => env i ∈ env j
  | _, .neg φ, env => ¬ satU φ env
  | _, .conj φ ψ, env => satU φ env ∧ satU ψ env
  | _, .ex φ, env => ∃ x : ZFSet.{u}, satU φ (Fin.cons x env)

lemma sat_delta0_iff_satU {M : ZFSet.{u}} (hM : M.IsTransitive)
    {n : ℕ} {φ : SetFormula n} (hφ : IsDelta0 φ) {env : Fin n → ZFSet.{u}}
    (henv : ∀ i, env i ∈ M) :
    sat M φ env ↔ satU φ env := by
  induction hφ with
  | eq i j => rfl
  | mem i j => rfl
  | neg _ ih => simp only [sat, satU]; exact not_congr (ih henv)
  | conj _ _ ih1 ih2 => simp only [sat, satU]; exact and_congr (ih1 henv) (ih2 henv)
  | bex b _ ih =>
    simp only [sat, satU, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨x, hxM, hxb, hsat⟩
      exact ⟨x, hxb, (ih (fun i => Fin.cases hxM henv i)).mp hsat⟩
    · rintro ⟨x, hxb, hsat⟩
      have hxM : x ∈ M := hM (env b) (henv b) hxb
      exact ⟨x, hxM, hxb, (ih (fun i => Fin.cases hxM henv i)).mpr hsat⟩

/-- Helper: `Δ_0` formula `∀ x ∈ a, x ⊆ a` (i.e. `IsTransitive a`). -/
def formAll {n} (b : Fin n) (φ : SetFormula (n + 1)) : SetFormula n :=
  .neg (.ex (.conj (.mem 0 b.succ) (.neg φ)))

lemma isDelta0_formAll {n} (b : Fin n) {φ : SetFormula (n + 1)} (hφ : IsDelta0 φ) :
    IsDelta0 (formAll b φ) :=
  .neg (.bex b (.neg hφ))

lemma sat_formAll {M : ZFSet.{u}} {n} (b : Fin n) (φ : SetFormula (n + 1)) (env : Fin n → ZFSet.{u}) :
    sat M (formAll b φ) env ↔ ∀ x ∈ M, x ∈ env b → sat M φ (Fin.cons x env) := by
  simp [formAll, sat]

def formIsTrans : SetFormula 1 :=
  formAll 0 (formAll 0 (.neg (.conj (.mem 0 1) (.neg (.mem 0 2)))))

-- Actually simpler: `∀ y ∈ a, ∀ z ∈ y, z ∈ a`.
def formIsTrans' : SetFormula 1 :=
  formAll 0 (formAll 0 (.mem 0 2))

lemma isDelta0_formIsTrans' : IsDelta0 formIsTrans' :=
  isDelta0_formAll 0 (isDelta0_formAll 0 (.mem 0 2))

lemma satU_formIsTrans' (x : ZFSet.{u}) :
    satU formIsTrans' (Fin.cons x Fin.elim0) ↔ x.IsTransitive := by
  simp only [formIsTrans', formAll, satU, Fin.cons_zero, Fin.cons_succ]
  push Not
  rfl

/-- `Δ_0` formula asserting `x.IsOrdinal`: `x` is transitive and every `y ∈ x` is transitive. -/
def formIsOrd : SetFormula 1 :=
  .conj formIsTrans' (formAll 0 (formAll 0 (formAll 0 (.mem 0 2))))

-- Check `satU_formIsOrd`!
lemma satU_formIsOrd (x : ZFSet.{u}) :
    satU formIsOrd (Fin.cons x Fin.elim0) ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  simp only [formIsOrd, formIsTrans', formAll, satU, Fin.cons_zero, Fin.cons_succ]
  push Not
  rfl

lemma isDelta0_formIsOrd : IsDelta0 formIsOrd :=
  .conj isDelta0_formIsTrans' (isDelta0_formAll 0 (isDelta0_formAll 0 (isDelta0_formAll 0 (.mem 0 2))))

/-- `L_α` contains `β.toZFSet` for all `β < α`, and every ordinal in `L_α` has rank `< α`. -/
lemma rank_lt_of_mem_L {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ L α) : x.rank < α := by
  induction α using Ordinal.limitRecOn generalizing x with
  | zero => rw [L_zero] at hx; exact absurd hx (ZFSet.notMem_empty x)
  | add_one β ih =>
    rw [← Order.succ_eq_add_one, L_succ] at hx
    have hsub : x ⊆ L β := (mem_Def_iff.mp hx).1
    have hle : x.rank ≤ β := by
      rw [ZFSet.rank_le_iff]
      intro y hy
      exact ih (hsub hy)
    exact lt_of_le_of_lt hle (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ β)
  | limit o ho ih =>
    obtain ⟨β, hβ, hxβ⟩ := (mem_L_limit_iff ho).mp hx
    exact lt_trans (ih β hβ hxβ) hβ

lemma toZFSet_mem_L {α β : Ordinal.{u}} (hβα : β < α) : β.toZFSet ∈ L α := by
  have hstep : ∀ o : Ordinal.{u}, o.toZFSet ∈ L (Order.succ o) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      rw [L_succ, mem_Def_iff]
      have hsub : o.toZFSet ⊆ L o := by
        intro x hx
        rw [Ordinal.mem_toZFSet_iff] at hx
        obtain ⟨γ, hγ, rfl⟩ := hx
        exact L_mono (Order.succ_le_of_lt hγ) (ih γ hγ)
      refine ⟨hsub, ⟨0, formIsOrd, Fin.elim0, fun i => i.elim0, ?_⟩⟩
      ext x
      simp only [ZFSet.mem_sep]
      constructor
      · intro hx
        have hxL : x ∈ L o := hsub hx
        have hxO : x.IsOrdinal :=
          (ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mp (ZFSet.isOrdinal_toZFSet o)).2 x hx
        refine ⟨hxL, ?_⟩
        rw [sat_delta0_iff_satU (L_isTransitive o) isDelta0_formIsOrd
          (fun i => Fin.cases hxL (fun j => j.elim0) i)]
        exact (satU_formIsOrd x).mpr hxO
      · rintro ⟨hxL, hsat⟩
        rw [sat_delta0_iff_satU (L_isTransitive o) isDelta0_formIsOrd
          (fun i => Fin.cases hxL (fun j => j.elim0) i)] at hsat
        have hxO : x.IsOrdinal := (satU_formIsOrd x).mp hsat
        have hrank : x.rank < o := rank_lt_of_mem_L hxL
        rw [Ordinal.mem_toZFSet_iff]
        exact ⟨x.rank, hrank, hxO.toZFSet_rank_eq⟩
  exact L_mono (Order.succ_le_of_lt hβα) (hstep β)

lemma L_ord_iff (α : Ordinal.{u}) (_hα : Order.IsSuccLimit α) (x : ZFSet.{u}) :
    x ∈ L α ∧ x.IsOrdinal ↔ ∃ β < α, x = β.toZFSet := by
  constructor
  · rintro ⟨hxL, hxO⟩
    refine ⟨x.rank, rank_lt_of_mem_L hxL, ?_⟩
    exact hxO.toZFSet_rank_eq.symm
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨toZFSet_mem_L hβ, ZFSet.isOrdinal_toZFSet β⟩

lemma L_limit_pair {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    ∀ x ∈ L α, ∀ y ∈ L α, ({x, y} : ZFSet.{u}) ∈ L α := by
  intro x hx y hy
  obtain ⟨β₁, hβ₁, hx₁⟩ := (mem_L_limit_iff hα).mp hx
  obtain ⟨β₂, hβ₂, hy₂⟩ := (mem_L_limit_iff hα).mp hy
  let β := max β₁ β₂
  have hβα : β < α := max_lt hβ₁ hβ₂
  have hxβ : x ∈ L β := L_mono (le_max_left _ _) hx₁
  have hyβ : y ∈ L β := L_mono (le_max_right _ _) hy₂
  have hmem : ({x, y} : ZFSet.{u}) ∈ L (Order.succ β) := by
    rw [L_succ, mem_Def_iff]
    constructor
    · intro z hz
      simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · refine ⟨2, .neg (.conj (.neg (.eq 0 1)) (.neg (.eq 0 2))), ![x, y],
        fun i => by fin_cases i <;> assumption, ?_⟩
      ext z
      simp only [ZFSet.mem_sep, ZFSet.mem_insert_iff, ZFSet.mem_singleton, sat, Fin.cons_zero]
      constructor
      · intro hz; rcases hz with rfl | rfl
        · exact ⟨hxβ, by simp⟩
        · exact ⟨hyβ, by simp⟩
      · rintro ⟨_, hz⟩; tauto
  exact L_mono (Order.succ_le_of_lt hβα) hmem

lemma L_limit_sUnion {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    ∀ u ∈ L α, ZFSet.sUnion u ∈ L α := by
  intro u hu
  obtain ⟨β, hβ, huβ⟩ := (mem_L_limit_iff hα).mp hu
  have hmem : ZFSet.sUnion u ∈ L (Order.succ β) := by
    rw [L_succ, mem_Def_iff]
    constructor
    · intro y hy
      rw [ZFSet.mem_sUnion] at hy
      obtain ⟨z, hzu, hyz⟩ := hy
      exact L_isTransitive β z (L_isTransitive β u huβ hzu) hyz
    · refine ⟨1, .ex (.conj (.mem 0 2) (.mem 1 0)), fun _ => u, fun _ => huβ, ?_⟩
      ext y
      simp only [ZFSet.mem_sep, ZFSet.mem_sUnion, sat, Fin.cons_zero, Fin.cons_one]
      constructor
      · rintro ⟨z, hzu, hyz⟩
        have hzβ : z ∈ L β := L_isTransitive β u huβ hzu
        exact ⟨L_isTransitive β z hzβ hyz, z, hzβ, hzu, hyz⟩
      · rintro ⟨_, z, _, hzu, hyz⟩; exact ⟨z, hzu, hyz⟩
  exact L_mono (Order.succ_le_of_lt hβ) hmem

lemma L_limit_inter {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    ∀ u ∈ L α, ∀ v ∈ L α, u ∩ v ∈ L α := by
  intro u hu v hv
  obtain ⟨β₁, hβ₁, hu₁⟩ := (mem_L_limit_iff hα).mp hu
  obtain ⟨β₂, hβ₂, hv₂⟩ := (mem_L_limit_iff hα).mp hv
  let β := max β₁ β₂
  have hβα : β < α := max_lt hβ₁ hβ₂
  have huβ : u ∈ L β := L_mono (le_max_left _ _) hu₁
  have hvβ : v ∈ L β := L_mono (le_max_right _ _) hv₂
  have hmem : u ∩ v ∈ L (Order.succ β) := by
    rw [L_succ, mem_Def_iff]
    constructor
    · intro z hz; exact L_isTransitive β u huβ (ZFSet.mem_inter.mp hz).1
    · refine ⟨2, .conj (.mem 0 1) (.mem 0 2), ![u, v],
        fun i => by fin_cases i <;> assumption, ?_⟩
      ext z
      simp only [ZFSet.mem_sep, ZFSet.mem_inter, sat, Fin.cons_zero]
      exact ⟨fun ⟨h1, h2⟩ => ⟨L_isTransitive β u huβ h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  exact L_mono (Order.succ_le_of_lt hβα) hmem

def renameForm : ∀ {m n : ℕ}, (Fin m → Fin n) → SetFormula m → SetFormula n
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .neg φ => .neg (renameForm f φ)
  | _, _, f, .conj φ ψ => .conj (renameForm f φ) (renameForm f ψ)
  | _, _, f, .ex φ => .ex (renameForm (Fin.cons 0 (fun i => (f i).succ)) φ)

lemma sat_renameForm {M : ZFSet.{u}} {m n : ℕ} (f : Fin m → Fin n) (φ : SetFormula m)
    (env : Fin n → ZFSet.{u}) :
    sat M (renameForm f φ) env ↔ sat M φ (env ∘ f) := by
  induction φ generalizing n with
  | eq i j => rfl
  | mem i j => rfl
  | neg φ ih => simp only [renameForm, sat]; exact not_congr (ih f env)
  | conj φ ψ ih1 ih2 => simp only [renameForm, sat]; exact and_congr (ih1 f env) (ih2 f env)
  | ex φ ih =>
    simp only [renameForm, sat]
    constructor
    · rintro ⟨x, hx, hs⟩
      refine ⟨x, hx, ?_⟩
      have h := (ih (Fin.cons 0 (fun i => (f i).succ)) (Fin.cons x env)).mp hs
      have hcomp : Fin.cons x env ∘ Fin.cons 0 (fun i => (f i).succ) = Fin.cons x (env ∘ f) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      rwa [hcomp] at h
    · rintro ⟨x, hx, hs⟩
      refine ⟨x, hx, ?_⟩
      have hcomp : Fin.cons x env ∘ Fin.cons 0 (fun i => (f i).succ) = Fin.cons x (env ∘ f) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      exact (ih (Fin.cons 0 (fun i => (f i).succ)) (Fin.cons x env)).mpr (by rwa [hcomp])

lemma L_limit_sep_delta0 {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    ∀ (k : ℕ) (φ : SetFormula (k + 1)) (p : Fin k → ZFSet.{u}) (u : ZFSet.{u}),
      IsDelta0 φ → (∀ i, p i ∈ L α) → u ∈ L α →
      ZFSet.sep (fun x => sat (L α) φ (Fin.cons x p)) u ∈ L α := by
  intro k φ p u hφ hp hu
  have hbound : ∃ β < α, u ∈ L β ∧ ∀ i : Fin k, p i ∈ L β := by
    obtain ⟨βu, hβu, huβ⟩ := (mem_L_limit_iff hα).mp hu
    have hp_ex : ∀ i : Fin k, ∃ β < α, p i ∈ L β := fun i => (mem_L_limit_iff hα).mp (hp i)
    choose βp hβp hpβ using hp_ex
    let β := max βu (Finset.univ.sup βp)
    have hsup_lt : Finset.univ.sup βp < α := by
      have hbot : (0 : Ordinal.{u}) < α := by
        rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{u}) ≤ α) with h | h
        · exact absurd (h ▸ hα) Order.not_isSuccLimit_bot
        · exact h
      refine (Finset.sup_lt_iff hbot).mpr fun i _ => hβp i
    refine ⟨β, max_lt hβu hsup_lt, L_mono (le_max_left _ _) huβ, fun i => ?_⟩
    exact L_mono ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) (hpβ i)
  obtain ⟨β, hβα, huβ, hpβ⟩ := hbound
  have hmem : ZFSet.sep (fun x => sat (L α) φ (Fin.cons x p)) u ∈ L (Order.succ β) := by
    rw [L_succ, mem_Def_iff]
    constructor
    · intro x hx
      exact L_isTransitive β u huβ (ZFSet.mem_sep.mp hx).1
    · refine ⟨k + 1, .conj (.mem 0 ⟨k + 1, Nat.lt_succ_self _⟩) (renameForm Fin.castSucc φ),
        Fin.snoc p u, fun i => Fin.lastCases (by simpa using huβ) (fun j => by simpa using hpβ j) i, ?_⟩
      ext x
      simp only [ZFSet.mem_sep, sat, Fin.cons_zero]
      have hlast : (Fin.cons x (Fin.snoc p u) : Fin (k + 2) → ZFSet.{u}) ⟨k + 1, Nat.lt_succ_self _⟩ = u := by
        change (Fin.cons x (Fin.snoc p u) : Fin (k + 2) → ZFSet.{u}) (Fin.last k).succ = u
        rw [Fin.cons_succ, Fin.snoc_last]
      have hcomp : Fin.cons x (Fin.snoc p u) ∘ Fin.castSucc = Fin.cons x p :=
        funext fun i => Fin.cases rfl (fun j => by simp [Fin.cons_succ, Fin.snoc_castSucc]) i
      rw [hlast, sat_renameForm, hcomp]
      constructor
      · rintro ⟨hxu, hsat⟩
        have hxβ : x ∈ L β := L_isTransitive β u huβ hxu
        refine ⟨hxβ, hxu, (sat_delta0_abs (L_isTransitive β) (L_mono hβα.le) hφ
          (fun i => Fin.cases hxβ hpβ i)).mpr hsat⟩
      · rintro ⟨hxβ, hxu, hsat⟩
        exact ⟨hxu, (sat_delta0_abs (L_isTransitive β) (L_mono hβα.le) hφ
          (fun i => Fin.cases hxβ hpβ i)).mp hsat⟩
  exact L_mono (Order.succ_le_of_lt hβα) hmem

lemma L_nat_finite (n : ℕ) : Set.Finite { x : ZFSet.{u} | x ∈ L (n : Ordinal.{u}) } := by
  induction n with
  | zero =>
    rw [show ((0 : ℕ) : Ordinal.{u}) = 0 by simp, L_zero]
    simp
  | succ n ih =>
    have hs : ((n + 1 : ℕ) : Ordinal.{u}) = Order.succ (n : Ordinal.{u}) := by
      simp [Order.succ_eq_add_one]
    rw [hs, L_succ]
    have hsub : { x : ZFSet.{u} | x ∈ Def (L (n : Ordinal.{u})) } ⊆
        { x : ZFSet.{u} | x ⊆ L (n : Ordinal.{u}) } :=
      fun _ hx => (mem_Def_iff.mp hx).1
    refine Set.Finite.subset ?_ hsub
    have hpow : Set.Finite (Set.powerset { x : ZFSet.{u} | x ∈ L (n : Ordinal.{u}) }) :=
      ih.powerset
    refine Set.Finite.of_finite_image (f := fun x : ZFSet.{u} => { y : ZFSet.{u} | y ∈ x }) ?_ ?_
    · exact hpow.subset fun S hS => by
        rcases hS with ⟨x, hx, rfl⟩; exact hx
    · intro x _ y _ hxy; ext z; exact Set.ext_iff.mp hxy z

lemma isAdmissible_omega0 : IsAdmissible (Ordinal.omega0 : Ordinal.{u}) := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{u}) := Ordinal.isSuccLimit_omega0
  refine ⟨hlim, ?_⟩
  intro k φ p a _ _ ha htot
  obtain ⟨β, hβα, haβ⟩ := (mem_L_limit_iff hlim).mp ha
  obtain ⟨n₀, rfl⟩ := Ordinal.lt_omega0.mp hβα
  have ha_fin : Set.Finite { x : ZFSet.{u} | x ∈ a } :=
    (L_nat_finite n₀).subset fun x hx => L_isTransitive (n₀ : Ordinal.{u}) a haβ hx
  have hex_nat : ∀ x ∈ a, ∃ n : ℕ, ∃ y ∈ L (n : Ordinal.{u}),
      sat (L Ordinal.omega0) φ (Fin.cons x (Fin.cons y p)) := by
    intro x hx
    obtain ⟨y, hy, hs⟩ := htot x hx
    obtain ⟨γ, hγ, hyγ⟩ := (mem_L_limit_iff hlim).mp hy
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ
    exact ⟨n, y, hyγ, hs⟩
  classical
  let f : ZFSet.{u} → ℕ := fun x => if h : x ∈ a then (hex_nat x h).choose else 0
  let N : ℕ := ha_fin.toFinset.sup f
  have hNL : L (N : Ordinal.{u}) ∈ L Ordinal.omega0 :=
    L_mem_of_lt (Ordinal.natCast_lt_omega0 N)
  refine ⟨L (N : Ordinal.{u}), hNL, ?_⟩
  intro x hx
  have hle : f x ≤ N := Finset.le_sup (ha_fin.mem_toFinset.mpr hx)
  have hspec := (hex_nat x hx).choose_spec
  obtain ⟨y, hy, hs⟩ := hspec
  have hyN : y ∈ L (N : Ordinal.{u}) := by
    have hch : (hex_nat x hx).choose ≤ N := by simpa [f, hx] using hle
    exact L_mono (Nat.cast_le.mpr hch) hy
  exact ⟨y, hyN, hs⟩

theorem main_aux_1 :
    ∀ (α : Ordinal.{u}), IsAdmissible α → ∀ A : ZFSet.{u}, A ⊆ α.toZFSet →
      (AlphaRegular α A ↔ Amenable α A) ∧
      (Amenable α A ↔ ∀ U : ZFSet.{u}, AlphaFinite α U → AlphaFinite α (A ∩ U)) := by
  intro α ⟨hlim, _⟩ A hA
  have h1 : AlphaRegular α A ↔ Amenable α A := by
    constructor
    · intro hreg U hUL
      -- V = { x ∈ U | x.IsOrdinal } ∈ L α by Δ_0 separation.
      let V := ZFSet.sep (fun x => sat (L α) formIsOrd (Fin.cons x Fin.elim0)) U
      have hVL : V ∈ L α :=
        L_limit_sep_delta0 hlim 0 formIsOrd Fin.elim0 U isDelta0_formIsOrd (fun i => i.elim0) hUL
      have hV_ord : ∀ x ∈ V, x.IsOrdinal := by
        intro x hx
        have hsat := (ZFSet.mem_sep.mp hx).2
        have hxL : x ∈ L α := L_isTransitive α U hUL (ZFSet.mem_sep.mp hx).1
        rw [sat_delta0_iff_satU (L_isTransitive α) isDelta0_formIsOrd
          (fun i => Fin.cases hxL (fun j => j.elim0) i)] at hsat
        exact (satU_formIsOrd x).mp hsat
      let W := ZFSet.sUnion V
      have hWL : W ∈ L α := L_limit_sUnion hlim V hVL
      have hW_ord : W.IsOrdinal := by
        rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
        refine ⟨?_, ?_⟩
        · intro x hx y hy
          rw [ZFSet.mem_sUnion] at hx ⊢
          obtain ⟨z, hzV, hxz⟩ := hx
          exact ⟨z, hzV, (hV_ord z hzV).subset_of_mem hxz hy⟩
        · intro x hx
          rw [ZFSet.mem_sUnion] at hx
          obtain ⟨z, hzV, hxz⟩ := hx
          exact (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (hV_ord z hzV)).2 x hxz
      obtain ⟨β, hβα, hWβ⟩ := (L_ord_iff α hlim W).mp ⟨hWL, hW_ord⟩
      let γ := Order.succ β
      have hγα : γ < α := hlim.succ_lt hβα
      have hEq : A ∩ U = (A ∩ γ.toZFSet) ∩ U := by
        ext x
        simp only [ZFSet.mem_inter]
        constructor
        · rintro ⟨hxA, hxU⟩
          have hxα : x ∈ α.toZFSet := hA hxA
          have hxOrd : x.IsOrdinal :=
            (ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mp (ZFSet.isOrdinal_toZFSet α)).2 x hxα
          have hxV : x ∈ V := by
            refine ZFSet.mem_sep.mpr ⟨hxU, ?_⟩
            rw [sat_delta0_iff_satU (L_isTransitive α) isDelta0_formIsOrd
              (fun i => Fin.cases (L_isTransitive α U hUL hxU) (fun j => j.elim0) i)]
            exact (satU_formIsOrd x).mpr hxOrd
          have hxsub : x ⊆ β.toZFSet := by
            rw [← hWβ]; intro y hy; exact ZFSet.mem_sUnion.mpr ⟨x, hxV, hy⟩
          have hxγ : x ∈ γ.toZFSet := by
            rw [show γ = β + 1 from Order.succ_eq_add_one β, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff]
            exact (ZFSet.IsOrdinal.subset_iff_eq_or_mem hxOrd (ZFSet.isOrdinal_toZFSet β)).mp hxsub
          exact ⟨⟨hxA, hxγ⟩, hxU⟩
        · rintro ⟨⟨hxA, _⟩, hxU⟩; exact ⟨hxA, hxU⟩
      rw [hEq]
      exact L_limit_inter hlim _ (hreg γ hγα).1 U hUL
    · intro ham γ hγα
      exact ⟨ham γ.toZFSet ((L_ord_iff α hlim _).mpr ⟨γ, hγα, rfl⟩).1,
        ⟨γ, hγα, fun _ hx => (ZFSet.mem_inter.mp hx).2⟩⟩
  have h2 : Amenable α A ↔ ∀ U : ZFSet.{u}, AlphaFinite α U → AlphaFinite α (A ∩ U) := by
    constructor
    · intro ham U ⟨hUL, γ, hγα, hUγ⟩
      exact ⟨ham U hUL, γ, hγα, fun _ hx => hUγ (ZFSet.mem_inter.mp hx).2⟩
    · intro hfin
      rw [← h1]
      intro γ hγα
      exact hfin γ.toZFSet ⟨((L_ord_iff α hlim _).mpr ⟨γ, hγα, rfl⟩).1, γ, hγα, fun _ h => h⟩
  exact ⟨h1, h2⟩

end OMA507586

theorem OMA.solution : type_of% @OMA.S_mo_507586.main :=
  ⟨OMA507586.L_isTransitive,
   OMA507586.L_ord_iff,
   fun _ hlim => ⟨OMA507586.L_limit_pair hlim, OMA507586.L_limit_sUnion hlim,
     OMA507586.L_limit_inter hlim, OMA507586.L_limit_sep_delta0 hlim⟩,
   OMA507586.main_aux_1,
   OMA507586.isAdmissible_omega0⟩
