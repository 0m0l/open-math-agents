import OMAReductions.R_arxiv_2107_09838_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Four independent fair bits, any nonempty family of lower events

Preserving the total intersection while enlarging a lower event decreases
the score. This follows by induction from the insertion recurrence. Assign
each minimal point outside the total intersection to one event missing it.
Replace each event by the complement of the upper closure of its assigned
points. The new family has the same intersection. Drop universal events and
check only masks with mutually compatible minimal excluded points.

The recurrence and mask helpers are adapted from the two upstream
reductions credited below. The fixed-intersection argument, assignment,
recursive integer evaluator and compatibility certificate are new here.
-/

/-!
The orbit identities, permutation insertion and reindexing below are adapted
from the upstream reduction arxiv-2107.09838.R1.H1.R1.H2.R1 (lines 24-349).
See Lieb and Sahi, On the extension of the FKG inequality to n functions,
Proposition 3.3. The new argument begins after indic.
-/
namespace SahiCertificate
open Equiv Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem preserves_cycle {α β : Type} [Finite α] (σ : Perm α) (τ : Perm β) (f : α → β)
    (hstep : ∀ a, τ.SameCycle (f a) (f (σ a))) {x y : α} (h : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp [Perm.SameCycle.rfl]
  | succ k hk =>
    rw [pow_succ', Perm.mul_apply]
    exact hk.trans (hstep ((σ ^ k) x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem next_cycle {β : Type} (τ : Perm β) (x : β) : τ.SameCycle x (τ x) :=
  Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem insert_apply_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
    (Equiv.swap none (some i) * σ.optionCongr) none = some i := by
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem insert_apply_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
    (Equiv.swap none (some i) * σ.optionCongr) (some a) = if σ a = i then none else some (σ a) := by
  by_cases h : σ a = i <;> simp [h, Equiv.swap_apply_of_ne_of_ne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem same_cycle_insert_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a b : α) :
    (Equiv.swap none (some i) * σ.optionCongr).SameCycle (some a) (some b) ↔ σ.SameCycle a b := by
  let τ := Equiv.swap none (some i) * σ.optionCongr
  let forget : Option α → α := fun a => a.getD i
  change τ.SameCycle (some a) (some b) ↔ σ.SameCycle a b
  constructor
  · intro h
    have hstep (x : Option α) : σ.SameCycle (forget x) (forget (τ x)) := by
      cases x with
      | none =>
        rw [insert_apply_none σ i]
        exact Perm.SameCycle.rfl
      | some x =>
        rw [insert_apply_some σ i x]
        split
        · rename_i hxi
          change σ.SameCycle x i
          rw [← hxi]
          exact next_cycle σ x
        · change σ.SameCycle x (σ x)
          exact next_cycle σ x
    exact preserves_cycle τ σ forget hstep h
  · intro h
    apply preserves_cycle σ τ some _ h
    intro x
    by_cases hxi : σ x = i
    · have h₁ : τ (some x) = none := by rw [insert_apply_some σ i x, if_pos hxi]
      have h₂ : τ none = some (σ x) := by rw [insert_apply_none σ i, hxi]
      have h₃ : τ.SameCycle (some x) none := h₁ ▸ next_cycle τ (some x)
      have h₄ : τ.SameCycle none (some (σ x)) := h₂ ▸ next_cycle τ none
      exact h₃.trans h₄
    · have hx : τ (some x) = some (σ x) := by rw [insert_apply_some σ i x, if_neg hxi]
      rw [← hx]
      exact next_cycle τ (some x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem same_cycle_insert_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
    (Equiv.swap none (some i) * σ.optionCongr).SameCycle (some a) none ↔ σ.SameCycle a i := by
  rw [← Perm.sameCycle_apply_right (y := (none : Option α)), insert_apply_none, same_cycle_insert_some]

def orbit {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (a : α) : Finset α := by
  classical
  exact univ.filter (σ.SameCycle a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem mem_orbit {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (a b : α) : b ∈ orbit σ a ↔ σ.SameCycle a b := by
  classical
  simp [orbit]

def cycles {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : Finset (Finset α) :=
  univ.image (orbit σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem mem_cycles {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (c : Finset α) : c ∈ cycles σ ↔ ∃ a, orbit σ a = c := by
  simp [cycles]

def liftSome {α : Type} [Fintype α] [DecidableEq α] : Finset α ↪ Finset (Option α) :=
  (Finset.mapEmbedding Function.Embedding.some).toEmbedding

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_none {α : Type} (c : Finset α) : (none : Option α) ∉ c.map Function.Embedding.some := by
  rw [Finset.mem_map]
  rintro ⟨x, _, hx⟩
  exact Option.some_ne_none x hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem mem_map_some {α : Type} (c : Finset α) (a : α) :
    some a ∈ c.map Function.Embedding.some ↔ a ∈ c := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxa⟩
    exact (Option.some.inj hxa) ▸ hx
  · intro ha
    exact ⟨a, ha, rfl⟩

def augment {α : Type} [Fintype α] [DecidableEq α] (i : α) : Finset α ↪ Finset (Option α) :=
  { toFun := fun c => if i ∈ c then c.insertNone else liftSome c
    inj' := by
      intro c e h
      have hErase (d : Finset α) : (if i ∈ d then d.insertNone else liftSome d).eraseNone = d := by
        split
        · exact Finset.eraseNone_insertNone d
        · exact Finset.eraseNone_map_some d
      exact (hErase c).symm.trans ((congrArg Finset.eraseNone h).trans (hErase e)) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem orbit_insert_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
    orbit (Equiv.swap none (some i) * σ.optionCongr) (some a) = augment i (orbit σ a) := by
  ext x
  cases x with
  | none =>
    rw [mem_orbit, same_cycle_insert_none, ← mem_orbit σ a i]
    change i ∈ orbit σ a ↔ none ∈
      (if i ∈ orbit σ a then (orbit σ a).insertNone else (orbit σ a).map Function.Embedding.some)
    by_cases h : i ∈ orbit σ a
    · rw [if_pos h]
      exact iff_of_true h Finset.none_mem_insertNone
    · rw [if_neg h]
      exact iff_of_false h (no_none (orbit σ a))
  | some x =>
    rw [mem_orbit, same_cycle_insert_some, ← mem_orbit σ a x]
    change x ∈ orbit σ a ↔ some x ∈
      (if i ∈ orbit σ a then (orbit σ a).insertNone else (orbit σ a).map Function.Embedding.some)
    by_cases h : i ∈ orbit σ a
    · rw [if_pos h]
      exact Finset.some_mem_insertNone.symm
    · rw [if_neg h]
      exact (mem_map_some (orbit σ a) x).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem orbit_insert_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
    orbit (Equiv.swap none (some i) * σ.optionCongr) none = augment i (orbit σ i) := by
  let τ := Equiv.swap none (some i) * σ.optionCongr
  have h : orbit τ none = orbit τ (some i) := by
    ext b
    have hτ : τ none = some i := insert_apply_none σ i
    rw [mem_orbit, mem_orbit, ← hτ]
    exact Perm.sameCycle_apply_left.symm
  exact h.trans (orbit_insert_some σ i i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cycles_insert {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
    cycles (Equiv.swap none (some i) * σ.optionCongr) = (cycles σ).map (augment i) := by
  ext c
  rw [mem_cycles, Finset.mem_map]
  constructor
  · rintro ⟨x, hx⟩
    cases x with
    | none => exact ⟨orbit σ i, (mem_cycles σ _).2 ⟨i, rfl⟩, (orbit_insert_none σ i).symm.trans hx⟩
    | some a => exact ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩, (orbit_insert_some σ i a).symm.trans hx⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
    exact ⟨some a, orbit_insert_some σ i a⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem optionCongr_same_cycle_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] (a b : α) :
    Perm.SameCycle σ.optionCongr (some a) (some b) ↔ σ.SameCycle a b := by
  let project : Option α → α := fun a => a.getD (Classical.choice ‹Nonempty α›)
  constructor
  · intro h
    apply preserves_cycle σ.optionCongr σ project _ h
    intro x
    cases x with
    | none => exact Perm.SameCycle.rfl
    | some x => exact next_cycle σ x
  · exact preserves_cycle σ σ.optionCongr some (fun x => next_cycle σ.optionCongr (some x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem orbit_optionCongr_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : orbit σ.optionCongr none = {none} := by
  ext x
  rw [mem_orbit, Finset.mem_singleton]
  have hfix : σ.optionCongr (none : Option α) = none := rfl
  exact ⟨fun h => (h.eq_of_left hfix).symm, fun h => h.symm.sameCycle _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem orbit_optionCongr_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] (a : α) :
    orbit σ.optionCongr (some a) = liftSome (orbit σ a) := by
  ext x
  cases x with
  | none =>
    have hfix : σ.optionCongr (none : Option α) = none := rfl
    have h : ¬ Perm.SameCycle σ.optionCongr (some a) none := fun h =>
      Option.some_ne_none a (h.eq_of_right hfix)
    rw [mem_orbit]
    exact iff_of_false h (no_none (orbit σ a))
  | some x =>
    rw [mem_orbit, optionCongr_same_cycle_some, ← mem_orbit σ a x]
    exact (mem_map_some (orbit σ a) x).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cycles_optionCongr {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] :
    cycles σ.optionCongr = insert {none} ((cycles σ).map liftSome) := by
  ext c
  rw [mem_cycles, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨x, hx⟩
    cases x with
    | none => exact Or.inl (hx.symm.trans (orbit_optionCongr_none σ))
    | some a => exact Or.inr ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩,
        (orbit_optionCongr_some σ a).symm.trans hx⟩
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact ⟨none, orbit_optionCongr_none σ⟩
    · obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
      exact ⟨some a, orbit_optionCongr_some σ a⟩

def term {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (σ : Perm α) (f : α → β → ℝ) : ℝ :=
  (-1) ^ ((cycles σ).card - 1) * ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / M

def correlation {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (f : α → β → ℝ) : ℝ :=
  ∑ σ : Perm α, term M σ f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem prod_augment {α : Type} [Fintype α] [DecidableEq α] {β : Type} (i : α) (c : Finset α) (f : Option α → β → ℝ) (b : β) :
    (∏ j ∈ augment i c, f j b) = ∏ j ∈ c, f (some j) b * (if j = i then f none b else 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  change (∏ j ∈ (if i ∈ c then c.insertNone else c.map Function.Embedding.some), f j b) =
    (∏ j ∈ c, f (some j) b) * (if i ∈ c then f none b else 1)
  by_cases h : i ∈ c
  · rw [if_pos h, if_pos h]
    change (∏ j ∈ Finset.cons none (c.map Function.Embedding.some) (no_none c), f j b) = _
    rw [Finset.prod_cons, Finset.prod_map, mul_comm]
    simp only [Function.Embedding.some_apply]
  · simp only [if_neg h, Finset.prod_map, Function.Embedding.some_apply, mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem term_insert {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (σ : Perm α) (i : α)
    (f : Option α → β → ℝ) :
    term M (Equiv.swap none (some i) * σ.optionCongr) f =
      term M σ (fun j b => f (some j) b * (if j = i then f none b else 1)) := by
  unfold term
  rw [cycles_insert, Finset.card_map, Finset.prod_map]
  simp_rw [prod_augment]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem term_optionCongr {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [Nonempty α] (M : ℝ) (σ : Perm α)
    (f : Option α → β → ℝ) :
    term M σ.optionCongr f = -((∑ b, f none b) / M) * term M σ (fun j => f (some j)) := by
  have hnot : ({none} : Finset (Option α)) ∉ (cycles σ).map liftSome := by
    intro h
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp h
    have hn : none ∈ liftSome c := hc.symm ▸ Finset.mem_singleton_self none
    exact no_none c hn
  let a := Classical.choice ‹Nonempty α›
  have hcard : 1 ≤ (cycles σ).card := Finset.card_pos.mpr
    ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩⟩
  have hsign : (-1 : ℝ)^(cycles σ).card = -((-1 : ℝ)^((cycles σ).card - 1)) := by
    have h : (cycles σ).card = (cycles σ).card - 1 + 1 := by omega
    conv_lhs => rw [h, pow_succ]
    ring
  unfold term
  rw [cycles_optionCongr, Finset.card_insert_of_notMem hnot, Finset.card_map,
    Nat.add_sub_cancel, hsign, Finset.prod_insert hnot, Finset.prod_map]
  change -((-1 : ℝ) ^ ((cycles σ).card - 1)) *
      (((∑ b, ∏ i ∈ ({none} : Finset (Option α)), f i b) / M) *
        ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c.map Function.Embedding.some, f i b) / M) = _
  simp only [Finset.prod_singleton, Finset.prod_map, Function.Embedding.some_apply]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem recur {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [Nonempty α] (M : ℝ) (f : Option α → β → ℝ) :
    correlation M f =
      (∑ i : α, correlation M (fun j b => f (some j) b * (if j = i then f none b else 1))) -
        ((∑ b, f none b) / M) * correlation M (fun j : α => f (some j)) := by
  have hsum : ∑ σ : Perm (Option α), term M σ f =
      ∑ q : Option α × Perm α, term M (Perm.decomposeOption.symm q) f :=
    Fintype.sum_equiv Perm.decomposeOption _ _ (by intro σ; simp)
  have hNone (σ : Perm α) : term M (Perm.decomposeOption.symm (none, σ)) f =
      -((∑ b, f none b) / M) * term M σ (fun j => f (some j)) := by
    have he : Perm.decomposeOption.symm (none, σ) = σ.optionCongr :=
      Equiv.ext (fun x => Equiv.Perm.decomposeOption_symm_of_none_apply σ x)
    rw [he, term_optionCongr]
  have hSome (i : α) (σ : Perm α) : term M (Perm.decomposeOption.symm (some i, σ)) f =
      term M σ (fun j b => f (some j) b * (if j = i then f none b else 1)) :=
    term_insert M σ i f
  unfold correlation
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [hNone, hSome, ← Finset.mul_sum]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem same_cycle_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] (e : α ≃ γ) (σ : Perm α) (a b : α) :
    (e.permCongr σ).SameCycle (e a) (e b) ↔ σ.SameCycle a b := by
  let τ := e.permCongr σ
  constructor
  · intro h
    have hstep (x : γ) : σ.SameCycle (e.symm x) (e.symm (τ x)) := by
      change σ.SameCycle (e.symm x) (e.symm (e (σ (e.symm x))))
      rw [e.symm_apply_apply]
      exact next_cycle σ (e.symm x)
    simpa using preserves_cycle τ σ e.symm hstep h
  · intro h
    apply preserves_cycle σ τ e _ h
    intro x
    change τ.SameCycle (e x) (e (σ x))
    have happ : τ (e x) = e (σ x) := by
      change e (σ (e.symm (e x))) = _
      simp
    rw [← happ]
    exact next_cycle τ (e x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem orbit_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (σ : Perm α) (a : α) :
    orbit (e.permCongr σ) (e a) = (orbit σ a).map e.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_orbit, same_cycle_congr, ← mem_orbit σ a x, Finset.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    exact (e.injective hzx) ▸ hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cycles_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (σ : Perm α) :
    cycles (e.permCongr σ) = (cycles σ).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  ext c
  rw [mem_cycles, Finset.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := e.surjective y
    exact ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩, (orbit_congr e σ a).symm.trans hy⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
    exact ⟨e a, orbit_congr e σ a⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem correlation_congr {α : Type} [Fintype α] [DecidableEq α] {γ β : Type} [Fintype γ] [DecidableEq γ] [Fintype β]
    (e : α ≃ γ) (M : ℝ) (f : α → β → ℝ) :
    correlation M (f ∘ e.symm) = correlation M f := by
  unfold correlation
  symm
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  unfold term
  rw [cycles_congr, Finset.card_map, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  change (∑ b, ∏ i ∈ c, f i b) / M =
    (∑ b, ∏ i ∈ c.map e.toEmbedding, f (e.symm i) b) / M
  simp only [Finset.prod_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

def indic {α : Type} [Fintype α] [DecidableEq α] {β : Type} (A : α → Set β) (i : α) (b : β) : ℝ :=
  (A i).indicator (fun _ => 1) b
end
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [PartialOrder X]
variable {I : Type} [Fintype I] [DecidableEq I]

def score (A : I → Set X) := correlation (Fintype.card X) (indic A)
def mergeAt (A : I → Set X) (i : I) (U : Set X) (k : I) : Set X :=
  if k = i then A k ∩ U else A k
def mass (U : Set X) : ℝ := (∑ x : X, U.indicator (fun _ => (1:ℝ)) x) / Fintype.card X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem relabel {J : Type} [Fintype J] [DecidableEq J] (e : I ≃ J) (A : I → Set X) :
    score (A ∘ e.symm) = score A :=
  correlation_congr e _ (indic A)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem insert_id [Nonempty I] (A : Option I → Set X) :
    score A = (∑ i : I, score (mergeAt (A ∘ some) i (A none))) -
      mass (A none) * score (A ∘ some) := by
  unfold score
  rw [recur]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext k x
  by_cases hk : k = i
  · subst k
    simp [mergeAt, indic, Set.indicator, apply_ite]
    split_ifs <;> simp_all <;> tauto
  · simp [indic,mergeAt,hk]

def Pos (X : Type) [Fintype X] [PartialOrder X] (n : ℕ) :=
  ∀ A : Fin n → Set X, (∀ i, IsLowerSet (A i)) → 0 ≤ score A

def Shrink (X : Type) [Fintype X] [PartialOrder X] (n : ℕ) :=
  ∀ A B : Fin n → Set X, (∀ i, IsLowerSet (A i)) → (∀ i, IsLowerSet (B i)) →
    (∀ i, A i ⊆ B i) → (∀ x, (∀ i, x ∈ B i) → ∀ i, x ∈ A i) → score B ≤ score A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem mass_mono {U V : Set X} (h : U ⊆ V) : mass U ≤ mass V := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun x _ => by
    by_cases hx : x ∈ U
    · simp [hx,h hx]
    · simp [hx]; exact Set.indicator_nonneg (by simp) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem shrink_step {n : ℕ} [NeZero n] (hn : Pos X n) (hm : Shrink X n)
    (A B : Option (Fin n) → Set X)
    (ha : ∀ i, IsLowerSet (A i)) (hb : ∀ i, IsLowerSet (B i))
    (ht : A ∘ some = B ∘ some) (hs : A none ⊆ B none)
    (hc : ∀ x, (∀ i, x ∈ B i) → ∀ i, x ∈ A i) : score B ≤ score A := by
  rw [insert_id,insert_id,← ht]
  apply sub_le_sub
  · apply Finset.sum_le_sum
    intro i _
    apply hm
    · intro k; unfold mergeAt; split
      · exact (ha _).inter (ha _)
      · exact ha _
    · intro k; unfold mergeAt; split
      · exact (ha _).inter (hb _)
      · exact ha _
    · intro k; unfold mergeAt; split
      · exact Set.inter_subset_inter_right _ hs
      · exact Set.Subset.rfl
    · intro x hx k
      have aux (l : Fin n) : x ∈ A (some l) := by
        specialize hx l
        unfold mergeAt at hx
        split at hx
        · exact hx.1
        · exact hx
      have hB : ∀ t, x ∈ B t := by
        rintro (_|l)
        · exact ((show x ∈ A (some i) ∩ B none by simpa [mergeAt] using hx i)).2
        · change x ∈ (B ∘ some) l
          rw [← ht]; exact aux l
      unfold mergeAt; split
      · exact ⟨aux k,hc x hB none⟩
      · exact aux k
  · exact mul_le_mul_of_nonneg_right (mass_mono hs) (hn _ fun i => ha (some i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem shrink_succ {n : ℕ} [NeZero n] (hn : Pos X n) (hm : Shrink X n) :
    Shrink X (n+1) := by
  intro A B ha hb hs hc
  suffices hh : ∀ S : Finset (Fin (n+1)),
      score (fun i => if i ∈ S then B i else A i) ≤ score A by
    simpa using hh univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    refine le_trans ?_ ih
    let e := finSuccEquiv' j
    have e0 : e.symm none = j := e.symm_apply_eq.mpr (finSuccEquiv'_at j).symm
    rw [← relabel e,← relabel e (fun i => if i ∈ S then B i else A i)]
    apply shrink_step hn hm
    · intro i; simp only [Function.comp_apply]; split <;> first | apply ha | apply hb
    · intro i; simp only [Function.comp_apply]; split <;> first | apply ha | apply hb
    · funext i
      have ne : e.symm (some i) ≠ j := by rw [← e0]; exact e.symm.injective.ne (by simp)
      simp [ne]
    · simpa [e0,hj] using hs j
    · intro x hx i
      have ht : ∀ k, x ∈ B k := by
        intro k
        have h := hx (e k)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
        split at h
        · exact h
        · exact hs k h
      simp only [Function.comp_apply]
      split
      · exact ht _
      · exact hc x ht _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem drop_univ {n : ℕ} [NeZero n] (hn : Pos X n)
    (A : Fin (n+1) → Set X) (ha : ∀ i, IsLowerSet (A i))
    (j : Fin (n+1)) (hj : A j = Set.univ) : 0 ≤ score A := by
  let e := finSuccEquiv' j
  let B := A ∘ e.symm
  have he : B none = Set.univ := by
    have e0 : e.symm none = j := e.symm_apply_eq.mpr (finSuccEquiv'_at j).symm
    simp [B,e0,hj]
  have hb : 0 ≤ score (B ∘ some) := hn _ (fun i => ha _)
  have hc : mass (Set.univ : Set X) ≤ 1 := by
    simp only [mass,Set.indicator_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact div_self_le_one _
  have ht (i : Fin n) : mergeAt (B ∘ some) i Set.univ = B ∘ some := by
    funext k; simp [mergeAt]
  rw [← relabel e]
  change 0 ≤ score B
  rw [insert_id,he]
  simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hc.trans hnn) hb)

def boundary (A : I → Set X) : Set X :=
  {x | (¬ ∀ i, x ∈ A i) ∧ ∀ y, y < x → ∀ i, y ∈ A i}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem generate (A : I → Set X) (ha : ∀ i, IsLowerSet (A i)) :
    ∃ B : I → Set X, (∀ i, IsLowerSet (B i)) ∧ (∀ i, A i ⊆ B i) ∧
      (∀ x, (∀ i, x ∈ B i) → ∀ i, x ∈ A i) ∧
      ∃ own : X → Option I,
        (∀ x, own x ≠ none ↔ x ∈ boundary A) ∧
        ∀ i x, x ∈ B i ↔ ∀ y, y ≤ x → own y ≠ some i := by
  classical
  have hmiss (y : X) (hy : y ∈ boundary A) : ∃ i, y ∉ A i := not_forall.mp hy.1
  let f (y : X) : Option I := if h : y ∈ boundary A then some (hmiss y h).choose else none
  have hmem (y : X) : f y ≠ none ↔ y ∈ boundary A := by simp [f]
  let B (i : I) := {x : X | ∀ y, y ≤ x → f y ≠ some i}
  refine ⟨B, ?_, ?_, ?_, f, hmem, fun _ _ => Iff.rfl⟩
  · intro i x y hxy h y' hy'
    exact h y' (hy'.trans hxy)
  · intro i x hx y hy he
    have h : y ∈ boundary A := (hmem y).mp (by simp [he])
    simp [f,h] at he
    exact (hmiss y h).choose_spec (by rw [he]; exact ha _ hy hx)
  · intro x hx
    by_contra h
    let T := {y : X | y ≤ x ∧ ¬ ∀ i, y ∈ A i}
    obtain ⟨y,hy⟩ := (Set.toFinite T).isPWO.exists_minimal ⟨x,le_rfl,h⟩
    have h' : y ∈ boundary A := by
      refine ⟨hy.1.2,?_⟩
      intro z hz
      by_contra hn
      exact hz.not_ge (hy.2 (show z ∈ T from ⟨hz.le.trans hy.1.1,hn⟩) hz.le)
    exact hx (hmiss y h').choose y hy.1.1 (by simp [f,h'])
end
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical
-- Four-bit masks, their counts and sorted indexing are adapted from
-- SahiFourBits by TheBeems, upstream reduction arxiv-2107.09838.R1.H1.R1.H2.R1.H2.R1.

def word3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

def word4 (x : Fin 4 → Bool) : ℕ :=
  word3 (Fin.tail x) + (if x 0 then 8 else 0)

def index4 (x : Fin 4 → Bool) : Fin 16 :=
  ⟨word4 x, by
    unfold word4 word3
    split <;> split <;> split <;> split <;> decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma index4_injective : ∀ x y, index4 x = index4 y → x = y := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma index4_surjective : ∀ i, ∃ x, index4 x = i := by
  decide +kernel

noncomputable def points : (Fin 4 → Bool) ≃ Fin 16 :=
  Equiv.ofBijective index4 ⟨index4_injective, index4_surjective⟩

def maskSet3 (m : ℕ) : Finset (Fin 3 → Bool) :=
  univ.filter (fun x => m.testBit (word3 x))

def masks3 : Fin 20 → ℕ :=
  ![0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51, 55, 63, 85, 87, 95, 119, 127, 255]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma enumerate3 : ∀ s : Finset (Fin 3 → Bool),
    (∀ a b, (∀ i : Fin 3, a i ≤ b i) → b ∈ s → a ∈ s) →
    ∃ i : Fin 20, s = maskSet3 (masks3 i) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma subset3 : ∀ a b : Fin 20,
    (masks3 a &&& masks3 b) = masks3 a ↔ maskSet3 (masks3 a) ⊆ maskSet3 (masks3 b) := by
  decide +kernel

def maskSet4 (m : ℕ) : Finset (Fin 4 → Bool) :=
  univ.filter (fun x => m.testBit (word4 x))

/- The lower slice of each mask is in masks3, and its upper slice is a subset
of the lower slice. -/
def masks4 : List ℕ :=
  [0, 1, 3, 5, 7, 15, 17, 19, 21, 23, 31, 51,
  55, 63, 85, 87, 95, 119, 127, 255, 257, 259, 261, 263,
  271, 273, 275, 277, 279, 287, 307, 311, 319, 341, 343, 351,
  375, 383, 511, 771, 775, 783, 787, 791, 799, 819, 823, 831,
  855, 863, 887, 895, 1023, 1285, 1287, 1295, 1301, 1303, 1311, 1335,
  1343, 1365, 1367, 1375, 1399, 1407, 1535, 1799, 1807, 1815, 1823, 1847,
  1855, 1879, 1887, 1911, 1919, 2047, 3855, 3871, 3903, 3935, 3967, 4095,
  4369, 4371, 4373, 4375, 4383, 4403, 4407, 4415, 4437, 4439, 4447, 4471,
  4479, 4607, 4883, 4887, 4895, 4915, 4919, 4927, 4951, 4959, 4983, 4991,
  5119, 5397, 5399, 5407, 5431, 5439, 5461, 5463, 5471, 5495, 5503, 5631,
  5911, 5919, 5943, 5951, 5975, 5983, 6007, 6015, 6143, 7967, 7999, 8031,
  8063, 8191, 13107, 13111, 13119, 13175, 13183, 13311, 14135, 14143, 14199, 14207,
  14335, 16191, 16255, 16383, 21845, 21847, 21855, 21879, 21887, 22015, 22359, 22367,
  22391, 22399, 22527, 24415, 24447, 24575, 30583, 30591, 30719, 32639, 32767, 65535]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma combined_mem : ∀ a b : Fin 20,
    masks3 b &&& masks3 a = masks3 b → masks3 a + 256 * masks3 b ∈ masks4 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma combined_bit : ∀ (a b : Fin 20) (x : Fin 4 → Bool),
    (masks3 a + 256 * masks3 b).testBit (word4 x) =
      (if x 0 then (masks3 b).testBit (word3 (Fin.tail x))
      else (masks3 a).testBit (word3 (Fin.tail x))) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma enumerate4 (A : Set (Fin 4 → Bool)) (hA : IsLowerSet A) :
    ∃ m ∈ masks4, A = (maskSet4 m : Set (Fin 4 → Bool)) := by
  classical
  let slice (z : Bool) : Finset (Fin 3 → Bool) := univ.filter (fun x => Fin.cons z x ∈ A)
  have hslice (z : Bool) (x : Fin 3 → Bool) : x ∈ slice z ↔ Fin.cons z x ∈ A := by
    simp [slice]
  have hlow (z : Bool) (x y : Fin 3 → Bool) (hxy : x ≤ y) (hy : y ∈ slice z) :
      x ∈ slice z :=
    (hslice z x).mpr (hA (Fin.cons_le_cons.mpr ⟨le_rfl, hxy⟩) ((hslice z y).mp hy))
  obtain ⟨a, ha⟩ := enumerate3 (slice false) (hlow false)
  obtain ⟨b, hb⟩ := enumerate3 (slice true) (hlow true)
  have hab : slice true ⊆ slice false := by
    intro x hx
    exact (hslice false x).mpr
      (hA (Fin.cons_le_cons.mpr ⟨by decide, le_rfl⟩) ((hslice true x).mp hx))
  rw [ha, hb] at hab
  refine ⟨_, combined_mem a b ((subset3 b a).mpr hab), ?_⟩
  ext x
  have hh (z : Bool) : x 0 = z → (x ∈ A ↔ Fin.tail x ∈ slice z) := by
    intro h
    rw [hslice, ← h, Fin.cons_self_tail]
  change x ∈ A ↔ x ∈ maskSet4 _
  rw [maskSet4, mem_filter]
  simp only [mem_univ, true_and, combined_bit]
  cases hx : x 0
  · rw [hh false hx, ha]
    simp [maskSet3, hx]
  · rw [hh true hx, hb]
    simp [maskSet3, hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma maskSet4_land (a b : ℕ) :
    (maskSet4 (a &&& b)) = maskSet4 a ∩ maskSet4 b := by
  ext x
  simp [maskSet4, Nat.testBit_and]

def countByte (x : ℕ) : ℕ :=
  let x := x - ((x >>> 1) &&& 85)
  let x := (x &&& 51) + ((x >>> 2) &&& 51)
  (x + (x >>> 4)) &&& 15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma countByte_spec : ∀ x : Fin 256, countByte x =
    ∑ i : Fin 8, (if (x : ℕ).testBit i then 1 else 0 : ℕ) := by
  decide +kernel

def countMask (x : ℕ) : ℕ :=
  countByte (x % 256) + countByte ((x >>> 8) % 256)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma countMask_spec (x : ℕ) : countMask x = (maskSet4 x).card := by
  have hs (m : ℕ) : countByte (m % 256) =
      ∑ i : Fin 8, (if m.testBit i then 1 else 0 : ℕ) := by
    rw [countByte_spec ⟨m % 256, Nat.mod_lt _ (by decide)⟩]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < 8 := i.isLt
    have hh := Nat.testBit_mod_two_pow m 8 (i : ℕ)
    simpa [hi] using congrArg (fun b : Bool => if b then (1 : ℕ) else 0) hh
  have hcard : (maskSet4 x).card = ∑ b : Fin 4 → Bool,
      (if x.testBit (word4 b) then 1 else 0 : ℕ) := by
    rw [maskSet4, Finset.card_filter]
  rw [countMask, hs, hs, hcard]
  have he : (∑ b : Fin 4 → Bool, (if x.testBit (word4 b) then 1 else 0 : ℕ)) =
      ∑ i : Fin 16, (if x.testBit i then 1 else 0 : ℕ) :=
    Fintype.sum_equiv points _ _ (by intro b; rfl)
  rw [he, Fin.sum_univ_add (a := 8) (b := 8)]
  congr 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma sort_masks {n : ℕ} (A : Fin n → Set (Fin 4 → Bool))
    (hA : ∀ i, IsLowerSet (A i)) (hInc : ∀ i j, i ≠ j → ¬ A i ⊆ A j) :
    ∃ (e : Perm (Fin n)) (m : Fin n → ℕ),
      StrictMono m ∧ (∀ i, m i ∈ masks4) ∧ (∀ i, A (e.symm i) = (maskSet4 (m i) : Set _)) := by
  classical
  choose code hc hset using (fun i => enumerate4 (A i) (hA i))
  have hinj : Function.Injective code := by
    intro i j h
    by_contra hne
    exact hInc i j hne (by rw [hset i, hset j, h])
  let S := univ.image code
  have hcard : S.card = n := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let byIndex (i : Fin n) : S := ⟨code i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hbi : Function.Bijective byIndex := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact ⟨i, Subtype.ext hi⟩
  let order := S.orderIsoOfFin hcard
  let e := (Equiv.ofBijective byIndex hbi).trans order.symm.toEquiv
  let m (i : Fin n) : ℕ := order i
  have hm (i : Fin n) : code (e.symm i) = m i := by
    change (byIndex (e.symm i)).val = (order i).val
    have h := e.apply_symm_apply i
    change order.symm (byIndex (e.symm i)) = i at h
    exact congrArg Subtype.val (order.symm.injective (h.trans (order.symm_apply_apply i).symm))
  refine ⟨e, m, fun _ _ h => order.strictMono h, ?_, ?_⟩
  · intro i
    rw [← hm i]
    exact hc (e.symm i)
  · intro i
    rw [← hm i]
    exact hset (e.symm i)

abbrev X4 := Fin 4 → Bool
def front (a : ℕ) : ℕ :=
  let v := 65535 - a
  v &&& (65535 - (((v <<< 1) &&& 43690) ||| ((v <<< 2) &&& 52428) |||
                    ((v <<< 4) &&& 61680) ||| ((v <<< 8) &&& 65280)))

def okPair (a b : ℕ) : Bool :=
  ((front a &&& b) == front a) && ((front b &&& a) == front b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem front_valid : ∀ a ∈ masks4, front a < 65536 ∧
    ∀ x : X4, (front a).testBit (word4 x) = true →
      a.testBit (word4 x) = false ∧ ∀ y : X4, (∀ i, y i ≤ x i) → y ≠ x → a.testBit (word4 y) = true := by
  decide +kernel
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical
abbrev decode4 (a : ℕ) : Set X4 := maskSet4 a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma cover_front {a b : ℕ} (h : a ∈ masks4)
    (hc : ∀ x : X4, x ∉ decode4 a → (∀ y, y < x → y ∈ decode4 a) → x ∈ decode4 b) :
    front a &&& b = front a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 16
  · obtain ⟨x,hx⟩ := index4_surjective ⟨i,hi⟩
    have e : word4 x = i := congrArg Fin.val hx
    subst i
    cases hf : (front a).testBit (word4 x) with
    | false => rfl
    | true =>
      obtain ⟨h₁,h₂⟩ := (front_valid a h).2 x hf
      have hh := hc x (by simp [decode4,maskSet4,h₁])
        (by intro y hy; simp [decode4,maskSet4,h₂ y hy.le hy.ne])
      simpa [decode4,maskSet4] using hh
  · have hh : front a < 2 ^ i := lt_of_lt_of_le (front_valid a h).1
      (show 2^16 ≤ (2:ℕ)^i from Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hh];rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem private_point {I : Type} (B : I → Set X4) (f : X4 → Option I)
    (hf : ∀ i x, x ∈ B i ↔ ∀ y, y ≤ x → f y ≠ some i)
    (hs : ∀ x y, f x ≠ none → f y ≠ none → x ≤ y → x = y)
    (i j : I) (hn : i ≠ j) (x : X4)
    (hx : x ∉ B i) (hmin : ∀ y, y < x → y ∈ B i) : x ∈ B j := by
  rw [hf] at hx ⊢
  push Not at hx
  obtain ⟨z,hz,hf'⟩ := hx
  have ez : z = x := by
    by_contra he
    exact (hf i z).mp (hmin z (lt_of_le_of_ne hz he)) z le_rfl hf'
  subst z
  intro y hy he
  have ey := hs y x (by simp [he]) (by simp [hf']) hy
  subst y
  exact hn (Option.some.inj (hf'.symm.trans he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem incomparable {I : Type} (B : I → Set X4) (f : X4 → Option I)
    (hf : ∀ i x, x ∈ B i ↔ ∀ y, y ≤ x → f y ≠ some i)
    (hs : ∀ x y, f x ≠ none → f y ≠ none → x ≤ y → x = y)
    (hu : ∀ i, B i ≠ Set.univ) (i j : I) (hne : i ≠ j) : ¬ B i ⊆ B j := by
  intro hij
  obtain ⟨x,hx⟩ : ∃ x, x ∉ B j := by
    by_contra! h; exact hu j (Set.eq_univ_of_forall h)
  rw [hf] at hx
  push Not at hx
  obtain ⟨y,_,he⟩ := hx
  have h : y ∈ B i := by
    rw [hf]
    intro z hz h'
    have ez := hs z y (by simp [h']) (by simp [he]) hz
    subst z
    exact hne (Option.some.inj (h'.symm.trans he))
  exact (hf j y).mp (hij h) y le_rfl he
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
def fs : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + fs n (fun i => f i.succ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem fs_eq (n : ℕ) (f : Fin n → ℤ) : fs n f = ∑ i, f i := by
  induction n with
  | zero => simp [fs]
  | succ n ih => rw [fs, Fin.sum_univ_succ, ih]

def adjoin {k : ℕ} (a : Fin (k+1) → ℕ) (i j : Fin k) : ℕ :=
  if j = i then a j.succ &&& a 0 else a j.succ

def ev : (k : ℕ) → (Fin (k+1) → ℕ) → ℤ
  | 0, a => countMask (a 0)
  | k+1, a =>
    16 * fs (k+1) (fun i => ev k (adjoin a i)) -
      countMask (a 0) * ev k (fun j => a j.succ)

def valid (l : List ℕ) : Bool :=
  match l.length with
  | 0 => true
  | k+1 => decide (0 ≤ ev k (fun i => l[i.val]?.getD 0))

def walk : ℕ → List ℕ → List ℕ → Bool
  | 0, C, L => C.isEmpty && valid L
  | k+1, C, L => valid L && C.all (fun a =>
       walk k (C.filter (fun b => decide (a < b) && okPair a b)) (L ++ [a]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem all_cases : walk 6 (masks4.filter (· != 65535)) [] = true := by decide +kernel
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical
abbrev dec (a : ℕ) : Set X4 := maskSet4 a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma mass_dec (a : ℕ) : mass (dec a) = (countMask a : ℝ) / 16 := by
  rw [countMask_spec, mass]
  have hcard : Fintype.card X4 = 16 := by simp [X4]
  rw [hcard]
  simp [dec,Set.indicator]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma singleton_score {X : Type} [Fintype X] (A : Fin 1 → Set X) :
    score A = mass (A 0) := by
  have he : (univ : Finset (Perm (Fin 1))) = {1} := by ext σ; simp [Subsingleton.elim σ 1]
  have hc : cycles (1 : Perm (Fin 1)) = {({0} : Finset (Fin 1))} := by
    have hu : (univ : Finset (Fin 1)) = {0} := by decide
    have ho : orbit (1 : Perm (Fin 1)) 0 = {0} := by ext x; simp [mem_orbit,Perm.sameCycle_one,eq_comm]
    unfold cycles;rw [hu, Finset.image_singleton, ho]
  unfold score correlation
  rw [he,sum_singleton]
  simp [term,hc,mass,indic]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem score_id {n : ℕ} [NeZero n] (A : Fin (n+1) → Set X4) :
    score A = (∑ i : Fin n, score (mergeAt (fun j => A j.succ) i (A 0))) -
      mass (A 0) * score (fun j : Fin n => A j.succ) := by
  rw [← relabel (finSuccEquiv n) A, insert_id]
  simp [Function.comp_def]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem ev_score (k : ℕ) (a : Fin (k+1) → ℕ) :
    (ev k a : ℝ) = 16^(k+1) * score (dec ∘ a) := by
  induction k with
  | zero =>
    rw [ev,singleton_score,Function.comp_apply,mass_dec];push_cast;ring
  | succ k ih =>
    rw [ev,fs_eq,score_id]
    push_cast
    simp only [ih,Function.comp_apply,mass_dec]
    have hx (i : Fin (k+1)) :
        dec ∘ adjoin a i = mergeAt (fun j => dec (a j.succ)) i (dec (a 0)) := by
      funext j
      by_cases h : j = i <;> simp [h,dec,adjoin,mergeAt,maskSet4_land]
    simp only [hx,← Finset.mul_sum,Function.comp_def]
    ring
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem walk_ok (k : ℕ) (C L R : List ℕ)
    (h : walk k C L = true) (hc : ∀ a ∈ R, a ∈ C)
    (hr : R.Pairwise (fun a b => a < b ∧ okPair a b = true)) :
    valid (L ++ R) = true := by
  induction k generalizing L C R with
  | zero =>
    simp [walk] at h
    obtain ⟨rfl,h⟩ := h
    cases R with
    | nil => simpa
    | cons a t => have := hc a (by simp); simp at this
  | succ k ih =>
    rw [walk,Bool.and_eq_true,List.all_eq_true] at h
    cases R with
    | nil => simpa using h.1
    | cons a t =>
      rw [List.pairwise_cons] at hr
      have h' := h.2 a (hc a (by simp))
      rw [← List.singleton_append, ← List.append_assoc]
      apply ih _ _ _ h' _ hr.2
      intro b hb
      exact List.mem_filter.mpr ⟨hc b (by simp [hb]),
        by simp [(hr.1 b hb).1,(hr.1 b hb).2]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem ordered {n : ℕ} (a : Fin n → ℕ) (h : StrictMono a)
    (ho : ∀ i j, i ≠ j → okPair (a i) (a j) = true) :
    (List.ofFn a).Pairwise (fun x y => x < y ∧ okPair x y = true) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact ⟨h (Fin.mk_lt_mk.mpr hij), ho _ _ (Fin.ne_of_val_ne hij.ne)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem valid_ev (k : ℕ) (a : Fin (k+1) → ℕ) (h : valid (List.ofFn a) = true) :
    0 ≤ ev k a := by
  unfold valid at h
  rw [List.length_ofFn] at h
  simp only [decide_eq_true_eq] at h
  have he : (fun i : Fin (k+1) => (List.ofFn a)[i.val]?.getD 0) = a := by
    funext i
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [Option.getD_some,List.getElem_ofFn]
  simpa only [he] using h
end SahiCertificate

namespace SahiCertificate
open Equiv Finset
open scoped Classical
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem compatible_positive (hc : walk 6 (masks4.filter (· != 65535)) [] = true)
    {k : ℕ} (B : Fin (k+1) → Set X4) (hB : ∀ i, IsLowerSet (B i))
    (f : X4 → Option (Fin (k+1)))
    (hf : ∀ i x, x ∈ B i ↔ ∀ y, y ≤ x → f y ≠ some i)
    (hs : ∀ x y, f x ≠ none → f y ≠ none → x ≤ y → x = y)
    (hu : ∀ i, B i ≠ Set.univ) : 0 ≤ score B := by
  obtain ⟨e,m,hm,hm',he⟩ := sort_masks B hB (incomparable B f hf hs hu)
  have cond (i j : Fin (k+1)) (h : i ≠ j) : front (m i) &&& m j = front (m i) := by
    apply cover_front (hm' i)
    unfold decode4
    rw [← he i, ← he j]
    exact private_point B f hf hs _ _ (e.symm.injective.ne h)
  have edges (i j : Fin (k+1)) (h : i ≠ j) : okPair (m i) (m j) = true := by
    simp [okPair,cond i j h,cond j i h.symm]
  have hfull : (maskSet4 65535 : Set X4) = Set.univ := by
    have hh : ∀ x : X4, (65535:ℕ).testBit (word4 x) = true := by decide +kernel
    ext x; simp [maskSet4,hh]
  have hl : ∀ a ∈ List.ofFn m, a ∈ masks4.filter (· != 65535) := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    apply List.mem_filter.mpr
    refine ⟨hm' i,?_⟩
    have hne : m i ≠ 65535 := fun eq => hu _ (by rw [he i,eq,hfull])
    simp [hne]
  have hv := valid_ev k m (walk_ok _ _ _ _ hc hl (ordered m hm edges))
  have hz : (0 : ℝ) ≤ (ev k m : ℝ) := by exact_mod_cast hv
  rw [ev_score] at hz
  have ee : B ∘ e.symm = dec ∘ m := funext he
  rw [← relabel e, ee]
  exact nonneg_of_mul_nonneg_right hz (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem all_pos (hc : walk 6 (masks4.filter (· != 65535)) [] = true)
    (k : ℕ) : Pos X4 (k+1) ∧ Shrink X4 (k+1) := by
  induction k with
  | zero =>
    constructor
    · intro A _
      rw [singleton_score]
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun x _ => Set.indicator_nonneg (by simp) _
    · intro A B _ _ h h'
      have e : A = B := by
        funext i
        refine Set.Subset.antisymm (h i) fun x hx => h' x ?_ i
        intro j; rwa [show j = i from Fin.ext (by omega)]
      exact le_of_eq (by rw [e])
  | succ k ih =>
    have sh := shrink_succ ih.1 ih.2
    refine ⟨?_,sh⟩
    intro A ha
    obtain ⟨B,hb,hsub,hint,f,hd,hf⟩ := generate A ha
    refine le_trans ?_ (sh A B ha hb hsub hint)
    by_cases h : ∃ j, B j = Set.univ
    · obtain ⟨j,hj⟩ := h
      exact drop_univ ih.1 B hb j hj
    apply compatible_positive hc B hb f hf _ (not_exists.mp h)
    intro x y hx hy he
    by_contra hn
    exact ((hd x).mp hx).1 (((hd y).mp hy).2 x (lt_of_le_of_ne he hn))

end SahiCertificate

open SahiCertificate in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n A hn _ ha _
  cases n with
  | zero => omega
  | succ k =>
    have h := (all_pos all_cases k).1 A ha
    have hc (σ : Equiv.Perm (Fin (k+1))) :
        SahiCertificate.cycles σ = OMA.S_arxiv_2107_09838.cycles σ := by
      have ho (i : Fin (k+1)) :
          SahiCertificate.orbit σ i = Finset.univ.filter (σ.SameCycle i) := by
        ext j
        simp [SahiCertificate.mem_orbit]
      exact congrArg (fun z => Finset.univ.image z) (funext ho)
    have hcard : (Fintype.card X4 : ℝ) = 2^4 := by norm_num [X4]
    simpa only [score, correlation, term, indic, hc, hcard] using h
